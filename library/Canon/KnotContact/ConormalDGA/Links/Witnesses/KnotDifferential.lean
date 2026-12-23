/-
The Legendrian algebra of a link with one component is that of the knot.
-/
import Canon.KnotContact.ConormalDGA.Links.Witnesses.OneComponent

/-!
# Links with one component

Weights of discs of a link with one component are those of the knot, and so is its Legendrian
algebra.

## Main definitions

* `KnotContact.Links.toArcDisc`: the discs with the classes of their boundary arcs.
* `KnotContact.Links.toLink`: the algebra of the knot as that of the link.

## Main results

* `KnotContact.Links.isConormalDifferential_iff`: the differentials are the same.
-/

noncomputable section

namespace KnotContact

open scoped Manifold

namespace Links

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)
  (cap : ∀ c : Chord (n := 1) K, CappingOperator J c)

/-- A Seifert normal field of the one component is one of the knot. -/
theorem isSeifertNormal_component {N : ℝ → Space} (j : Fin 1) :
    IsSeifertNormal (Knot.Link.component K j) N ↔ IsSeifertNormal K N := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨fun h => ⟨h.contDiff, h.periodic, h.norm_eq_one, h.inner_deriv, h.lk_eq_zero⟩,
    fun h => ⟨h.contDiff, h.periodic, h.norm_eq_one, h.inner_deriv, h.lk_eq_zero⟩⟩

/-- The endpoint paths of a chord are the same. -/
def pathEquiv (b : ∀ j : Fin 1, unitConormal (Knot.Link.component K j)) (c : ReebChord K) :
    CappingPath b (chordEquiv K c) ≃ KnotContact.CappingPath (K := K) (b 0) c where
  toFun p := ⟨p.start, p.finish⟩
  invFun p := ⟨p.start, p.finish⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {N : Fin 1 → ℝ → Space} (hN : ∀ j, IsSeifertNormal (Knot.Link.component K j) (N j))
  {b : ∀ j : Fin 1, unitConormal (Knot.Link.component K j)}
  (path : ∀ c : Chord (n := 1) K, CappingPath b c)

/-- The endpoint paths of the chords of a knot. -/
def knotPath (c : ReebChord K) : KnotContact.CappingPath (K := K) (b 0) c :=
  pathEquiv b c (path (chordEquiv K c))

/-- The boundary arcs represent the same classes. -/
theorem hasArcClasses_discEquiv (A : Fin (D.arity + 1) → Fin 2 → ℤ) :
    (discEquiv D).HasArcClasses hN path A ↔
      D.HasArcClasses ((isSeifertNormal_component 0).1 (hN 0)) (knotPath path) A := by
  refine exists_congr fun lift => exists_congr fun top => exists_congr fun bot =>
    exists_congr fun left => exists_congr fun right => ?_
  refine Iff.trans ?_ (surjective_comp_chordEquiv (K := K) fun _ => Fin 2 → ℝ).exists.symm
  refine exists_congr fun start => ?_
  refine Iff.trans ?_ (surjective_comp_chordEquiv (K := K) fun _ => Fin 2 → ℝ).exists.symm
  refine exists_congr fun finish => ?_
  refine and_congr (forall₂_congr fun s _ => and_congr_right fun _ => ?_) ?_
  · exact ⟨fun ⟨j, hj⟩ => by obtain rfl : j = 0 := Subsingleton.elim _ _; exact hj,
      fun h => ⟨0, h⟩⟩
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact and_congr (chordEquiv K).surjective.forall Iff.rfl

/-- The same fields are dual to the fibre sphere. -/
theorem isDualField_iff (w : Space → Space) :
    IsDualField (n := 1) K w ↔ KnotContact.IsDualField K w :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr Unique.forall_iff <|
    and_congr (chordEquiv K).surjective.forall <| exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => Unique.forall_iff

/-- A disc of a knot, with the classes of its boundary arcs, as a disc of the link. -/
def toArcDisc : ArcDisc J hN path :=
  have h := (D.existsUnique_hasArcClasses ((isSeifertNormal_component 0).1 (hN 0))
    (knotPath path)).exists
  ⟨discEquiv D, h.choose, (hasArcClasses_discEquiv D hN path _).2 h.choose_spec⟩

/-- The classes of the boundary arcs. -/
theorem arcClass_toArcDisc {A : Fin (D.arity + 1) → Fin 2 → ℤ}
    (h : D.HasArcClasses ((isSeifertNormal_component 0).1 (hN 0)) (knotPath path) A) :
    (toArcDisc D hN path).arcClass = A :=
  (D.existsUnique_hasArcClasses _ (knotPath path)).unique
    ((hasArcClasses_discEquiv D hN path _).1 (toArcDisc D hN path).hasArcClasses) h

/-- Every disc of the link is one of the knot. -/
theorem surjective_toArcDisc :
    Function.Surjective fun D : ConeDisc K J => toArcDisc D hN path := by
  rintro ⟨D, A, h⟩
  obtain ⟨D, rfl⟩ := discEquiv.surjective D
  refine ⟨D, ?_⟩
  obtain rfl := arcClass_toArcDisc D hN path ((hasArcClasses_discEquiv D hN path A).1 h)
  rfl

/-- The weights of the discs are the same. -/
theorem hasWeight_toArcDisc {q₀ : ReebChord K} {q : List (ReebChord K)} {A : List (Fin 2 → ℤ)}
    (x : PuncturedDisc J ((isSeifertNormal_component 0).1 (hN 0)) (knotPath path) q₀ q A)
    {w : Space → Space} (hw : IsDualField (n := 1) K w) (m : Fin 3 → ℤ) :
    x.HasWeight ((isDualField_iff w).1 hw) m ↔
      ∀ D ∈ Supplements.discs x, (toArcDisc D hN path).HasWeight hw m := by
  have key : ∀ D ∈ Supplements.discs x, (A.sum = ![m 0, m 1] ↔ ∀ (j : Fin 1) l,
      m (torusIndex j l) = ∑ i, if (toArcDisc D hN path).side i = j then
        (toArcDisc D hN path).arcClass i l else 0) := by
    rintro D ⟨⟨-, -, B, hB, rfl⟩, -⟩
    rw [Unique.forall_iff, arcClass_toArcDisc D hN path hB, List.sum_ofFn, funext_iff]
    refine forall_congr' fun l => ?_
    have e : torusIndex (default : Fin 1) l = l.castSucc := Fin.ext (by simp [torusIndex])
    simp only [eq_iff_true_of_subsingleton, if_true, e, Finset.sum_apply]
    fin_cases l <;> exact eq_comm
  obtain ⟨D₀, hD₀⟩ := Supplements.nonempty_discs x
  exact ⟨fun h D hD => ⟨(key D hD).1 h.1, h.2 D hD⟩,
    fun h => ⟨(key D₀ hD₀).2 (h D₀ hD₀).1, fun D hD => (h D hD).2⟩⟩

/-- The same discs are equal up to automorphisms and translation. -/
theorem isSame_discEquiv (D' : ConeDisc K J) :
    (discEquiv D).IsSame (discEquiv D') ↔ D.IsSame D' := by
  simp only [Disc.IsSame, ConeDisc.IsSame]
  refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun h => and_congr (chordEquiv K).injective.eq_iff <|
      and_congr (forall_congr' fun i => and_congr (chordEquiv K).injective.eq_iff Iff.rfl) Iff.rfl

/-- The genericity of the chords is the same. -/
theorem hasNondegenerateChords_iff :
    HasNondegenerateChords (n := 1) K ↔ KnotContact.HasNondegenerateChords K := by
  have e : ⋃ i : Fin 1, unitConormal (Knot.Link.component K i) = unitConormal K :=
    iSup_unique _
  exact ⟨fun h => ⟨fun x => e ▸ h.encard_le_two x, fun c => h.det_ne_zero (chordEquiv K c)⟩,
    fun h => ⟨fun x => e.symm ▸ h.encard_le_two x,
      (chordEquiv K).surjective.forall.2 h.det_ne_zero⟩⟩

/-- The same data are generic. -/
theorem isRegularStructure_iff :
    IsRegularStructure (n := 1) K J ↔ KnotContact.IsRegularStructure K J := by
  have h : (∀ D : Disc (n := 1) K J, D.IsRegular) ↔ AllDiscsRegular K J :=
    discEquiv.surjective.forall.trans (forall_congr' isRegular_discEquiv)
  exact ⟨fun H => ⟨⟨hasNondegenerateChords_iff.1 H.nondegenerate, h.1 H.regular⟩, H.cylindrical,
      H.standard⟩,
    fun H => ⟨hasNondegenerateChords_iff.2 H.transverse.1, h.2 H.transverse.2, H.cylindrical,
      H.standard⟩⟩

/-- The algebra of a knot as that of the link with this one component. -/
def toLink : FreeAlgebra KnotContact.Coefficient (ReebChord K) →ₐ[KnotContact.Coefficient]
    FreeAlgebra (Coefficient 1) (Chord (n := 1) K) :=
  FreeAlgebra.lift _ fun c => FreeAlgebra.ι _ (chordEquiv K c)

/-- The algebra of the knot embeds in that of the link. -/
theorem injective_toLink : Function.Injective (toLink (K := K)) := by
  let g : FreeAlgebra (Coefficient 1) (Chord (n := 1) K) →ₐ[KnotContact.Coefficient]
      FreeAlgebra KnotContact.Coefficient (ReebChord K) :=
    FreeAlgebra.lift _ fun c => FreeAlgebra.ι _ ((chordEquiv K).symm c)
  have h : g.comp toLink = AlgHom.id _ _ := by
    ext c
    simp [g, toLink]
  exact Function.LeftInverse.injective fun x => DFunLike.congr_fun h x

/-- The words of the discs are the same. -/
theorem toLink_word (D : ConeDisc K J) : toLink
    ((List.ofFn D.negative).reverse.map (FreeAlgebra.ι KnotContact.Coefficient)).prod =
      boundaryWord (discEquiv D).negative := by
  rw [boundaryWord, List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse,
    map_list_prod, List.map_map, List.map_map, List.map_map]
  congr 2
  funext i
  exact FreeAlgebra.lift_ι_apply _ _

/-- The sums over the rigid discs positive at a chord are the same. -/
theorem isSumOverClasses_iff (h : HasMorseChords K) {w : Space → Space}
    (hw : IsDualField (n := 1) K w) (c : ReebChord K)
    (x : FreeAlgebra KnotContact.Coefficient (ReebChord K)) :
    IsSumOverClasses
      (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) ConeDisc.IsSame
      (fun D σ m => D.HasSign (knotCap cap) σ ∧ (toArcDisc D hN path).HasWeight hw m)
      (fun D => ((List.ofFn D.negative).reverse.map (FreeAlgebra.ι _)).prod) x ↔
    ∃ (k : ℕ) (D : Fin k → ArcDisc J hN path) (σ : Fin k → ℤˣ) (m : Fin k → Fin 3 → ℤ),
      (∀ i, (D i).positive = chordEquiv K c ∧ (D i).IsRigid ∧ (D i).HasSign cap (σ i) ∧
        (D i).HasWeight hw (m i)) ∧
      (∀ i j, (D i).IsSame (D j).toDisc → i = j) ∧
      (∀ E : ArcDisc J hN path, E.positive = chordEquiv K c → E.IsRigid →
        ∃ i, (D i).IsSame E.toDisc ∧ E.HasSign cap (σ i) ∧ E.HasWeight hw (m i)) ∧
      toLink x = ∑ i, (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (m i)) ((σ i : ℤ)) :
        Coefficient 1) • boundaryWord (D i).negative := by
  refine exists_congr fun k => ?_
  refine Iff.trans ?_ ((surjective_toArcDisc hN path).comp_left (α := Fin k)).exists.symm
  refine exists_congr fun D => exists_congr fun σ => exists_congr fun m => ?_
  refine and_congr (forall_congr' fun i => ?_) (and_congr ?_ (and_congr ?_ ?_))
  · exact and_assoc.trans <| and_congr (chordEquiv K).injective.eq_iff.symm <|
      and_congr Iff.rfl <| and_congr (hasSign_discEquiv _ cap h _).symm Iff.rfl
  · exact forall₂_congr fun i j => imp_congr (isSame_discEquiv _ _).symm Iff.rfl
  · refine Iff.trans ?_ (surjective_toArcDisc hN path).forall.symm
    refine forall_congr' fun E => and_imp.trans ?_
    exact imp_congr (chordEquiv K).injective.eq_iff.symm <| imp_congr Iff.rfl <|
      exists_congr fun i => and_congr (isSame_discEquiv _ _).symm <|
        and_congr (hasSign_discEquiv _ cap h _).symm Iff.rfl
  · rw [← injective_toLink.eq_iff, map_sum]
    simp only [map_smul, toLink_word]
    rfl

/-- All capping operators of the knot come from the link. -/
theorem surjective_knotCap : Function.Surjective (knotCap (K := K) (J := J)) := fun cap =>
  let ⟨f, h⟩ := surjective_comp_chordEquiv (K := K) (fun c => CappingOperator J c)
    fun c => (capEquiv c).symm (cap c)
  ⟨f, funext fun c => congrArg (capEquiv c) (congrFun h c)⟩

/-- All endpoint paths of the knot come from the link. -/
theorem surjective_knotPath : Function.Surjective (knotPath (K := K) (b := b)) := fun path =>
  let ⟨f, h⟩ := surjective_comp_chordEquiv (K := K) (fun c => CappingPath b c)
    fun c => (pathEquiv b c).symm (path c)
  ⟨f, funext fun c => congrArg (pathEquiv b c) (congrFun h c)⟩

/-- The values `d` are those of the differential of a knot if and only if they are so for the link
with this one component. -/
theorem isConormalDifferential_iff
    (d : ReebChord K → FreeAlgebra KnotContact.Coefficient (ReebChord K)) :
    KnotContact.IsConormalDifferential K J d ↔
      IsConormalDifferential K J fun c => toLink (d ((chordEquiv K).symm c)) := by
  refine (and_congr_left' isRegularStructure_iff.symm).trans (and_congr_right fun hJ => ?_)
  have h := (isRegularStructure_iff.1 hJ).transverse.1.hasMorseChords
  have key {N : Fin 1 → ℝ → Space} (hN : ∀ j, IsSeifertNormal (Knot.Link.component K j) (N j))
      {b : ∀ j : Fin 1, unitConormal (Knot.Link.component K j)}
      (path : ∀ c : Chord (n := 1) K, CappingPath b c)
      (cap : ∀ c : Chord (n := 1) K, CappingOperator J c) {w : Space → Space}
      (hw : IsDualField (n := 1) K w) (c : ReebChord K) :=
    (Supplements.exists_sum_rigidDisc_iff ((isSeifertNormal_component 0).1 (hN 0))
      (knotPath path) c (v := d c) (value := fun D σ m => D.HasSign (knotCap cap) σ ∧
        (toArcDisc D hN path).HasWeight hw m)).trans
      (isSumOverClasses_iff cap hN path h hw c (d c))
  constructor
  · rintro ⟨N, hN, cap, b, path, w, hw, H⟩
    have hN' (j : Fin 1) := (isSeifertNormal_component (K := K) j).2 hN
    let b' (j : Fin 1) : unitConormal (Knot.Link.component K j) :=
      ⟨b, by obtain rfl : j = 0 := Subsingleton.elim _ _; exact b.2⟩
    obtain ⟨cap, rfl⟩ := surjective_knotCap cap
    obtain ⟨path, rfl⟩ := surjective_knotPath (b := b') path
    refine ⟨fun _ => N, hN', cap, b', path, w, (isDualField_iff w).2 hw,
      (chordEquiv K).surjective.forall.2 fun c =>
        (key hN' path cap ((isDualField_iff w).2 hw) c).1 ?_⟩
    obtain ⟨_, σ, m, h1, h2⟩ := H c
    exact ⟨_, σ, m, fun x D hD => ⟨(h1 x).1 D hD,
      (hasWeight_toArcDisc hN' path _ ((isDualField_iff w).2 hw) _).1 (h1 x).2 D hD⟩, h2⟩
  · rintro ⟨N, hN, cap, b, path, w, hw, H⟩
    refine ⟨N 0, (isSeifertNormal_component 0).1 (hN 0), knotCap cap, b 0, knotPath path, w,
      (isDualField_iff w).1 hw, fun c => ?_⟩
    obtain ⟨_, σ, m, h1, h2⟩ := (key hN path cap hw c).2 (H (chordEquiv K c))
    exact ⟨_, σ, m, fun x => ⟨fun D hD => (h1 x D hD).1,
      (hasWeight_toArcDisc hN path _ hw _).2 fun D hD => (h1 x D hD).2⟩, h2⟩

end Links

end KnotContact

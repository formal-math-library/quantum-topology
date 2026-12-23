/-
Tests for the operation of a planar arc diagram on complexes bounded above.
-/
import Canon.BarNatan.DottedOperationAbove
import Canon.BarNatan.BoundedAboveOperation.Sanity
import Canon.Khovanov.ColouredHomology.CrossingComplex.Sanity
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Khovanov.JonesWenzlProjector.Stacking.Sanity
import Canon.Lemmas.BarNatan.JonesWenzl.AboveCompose
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.DottedBracketOperation
import Canon.Lemmas.BarNatan.PlanarRadial

/-!
# Tests for planar arc diagrams on complexes bounded above

On complexes of finite length the operation is that of formal complexes.  The summands are the
glued smoothings with the shifts added, homotopy equivalent complexes in the holes give homotopy
equivalent results, and the radial diagram makes a summand in every degree out of a complex
with a summand in every degree `p ≤ 0`, which has no finite length.  The radial diagram is a unit,
substituting diagrams composes the operations, the stacking diagram gives the stack of two
complexes, and in a product of two complexes of two terms the second hole carries the sign of
the degree in the first.  Chain maps in the holes induce chain maps functorially.  On the
stacking diagram a turnback kills the categorified projector and the projector is idempotent.
-/

namespace BarNatan

namespace DottedOperationAboveSanity

open CategoryTheory

variable {R : Type} [CommRing R]

/-- **On complexes of finite length it is the operation on formal complexes.** -/
theorem nonempty_iso_dottedComplexOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    Nonempty (D.aboveComplexOp hD (Or.inl rfl) (fun i => (Ω i).obj)
        (BoundedAboveOperationSanity.boundedAbove_kom Ω) ≅ (D.dottedComplexOp hD Ω).obj) :=
  BoundedAboveOperationSanity.nonempty_iso_complexOperation
    (ArcDiagram.isSlotAdditive_shiftedDotOp R D hD) Ω

/-- **The summands**: in degree `r` one for every choice of a summand in each hole with degrees
adding up to `r`, the glued smoothing with the sum of the shifts. -/
theorem exists_summand :
    ∀ (k : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] (ks : ι → ℕ) (D : ArcDiagram ι ks k)
      (hD : D.IsDrawable) (c : ComplexShape ℤ) (hc : StepsByOne c)
      (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted ℤ (ks i))) c)
      (hΩ : ∀ i, boundedAbove (Ω i)) (r : ℤ) (p : ι → ℤ) (z : ∀ i, ((Ω i).X (p i)).ι),
      ∑ i, p i = r → (∀ i, ¬ Limits.IsZero ((Ω i).X (p i))) →
        ∃ x : ((D.aboveComplexOp hD hc Ω hΩ).X r).ι, ((D.aboveComplexOp hD hc Ω hΩ).X r).X x =
          ShiftedDotted.of ℤ
            (D.smoothing fun i => Cob3Dotl.smoothing ℤ (((Ω i).X (p i)).X (z i)).obj.obj)
            (∑ i, (((Ω i).X (p i)).X (z i)).obj.shift) :=
  fun _ _ _ _ _ _ _ _ _ Ω _ r p z hp hz =>
    ⟨(⟨fun i => ⟨⟨p i, hz i⟩, z i⟩, hp⟩ : AboveIndex Ω r), rfl⟩

/-- **Homotopy equivalent complexes in the holes give homotopy equivalent results.** -/
theorem nonempty_homotopyEquiv :
    ∀ (k : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] (ks : ι → ℕ) (D : ArcDiagram ι ks k)
      (hD : D.IsDrawable) (c : ComplexShape ℤ) (hc : StepsByOne c)
      (Ω Ω' : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted ℤ (ks i))) c)
      (hΩ : ∀ i, boundedAbove (Ω i)) (hΩ' : ∀ i, boundedAbove (Ω' i)),
      (∀ i, Nonempty (HomotopyEquiv (Ω i) (Ω' i))) →
        Nonempty (HomotopyEquiv (D.aboveComplexOp hD hc Ω hΩ) (D.aboveComplexOp hD hc Ω' hΩ')) :=
  fun _ _ _ _ _ D hD _ hc _ _ _ _ h => nonempty_homotopyEquiv_boundedAboveOperation _ _
    (ArcDiagram.isSlotAdditive_shiftedDotOp ℤ D hD) hc h

/-- A smoothing in every degree `p ≤ 0`, with shift `p`. -/
noncomputable def ray (k : ℕ) (O : Smoothing k) : CochainComplex (Mat_ (ShiftedDotted ℤ k)) ℤ where
  X p := ⟨{_u : Unit // p ≤ 0}, fun _ => ShiftedDotted.of ℤ O p⟩
  d _ _ := 0

theorem boundedAbove_ray (k : ℕ) (O : Smoothing k) : boundedAbove (ray k O) :=
  ⟨0, fun p hp => by
    have : IsEmpty ((ray k O).X p).ι := ⟨fun x => absurd x.2 (not_le.2 hp)⟩
    exact isZero_mat_of_isEmpty _⟩

/-- **Beyond finite length**: the radial diagram makes of the ray a complex with the smoothing,
shifted by `r`, in every degree `r ≤ 0`. -/
theorem exists_summand_radial (k : ℕ) (O : Smoothing k) (r : ℤ) (hr : r ≤ 0) :
    ∃ x : (((ArcDiagram.radial k).aboveComplexOp (ArcDiagram.isDrawable_radial k) (Or.inl rfl)
        (fun _ => ray k O) (fun _ => boundedAbove_ray k O)).X r).ι,
      ((((ArcDiagram.radial k).aboveComplexOp (ArcDiagram.isDrawable_radial k) (Or.inl rfl)
        (fun _ => ray k O) (fun _ => boundedAbove_ray k O)).X r).X x).obj.shift = r := by
  obtain ⟨x, hx⟩ := exists_summand k (Fin 1) (fun _ => k) (ArcDiagram.radial k)
    (ArcDiagram.isDrawable_radial k) _ (Or.inl rfl) (fun _ => ray k O)
    (fun _ => boundedAbove_ray k O) r
    (fun _ => r) (fun _ => ⟨(), hr⟩) (by simp)
    fun _ hz => (isEmpty_of_isZero hz).false ⟨(), hr⟩
  exact ⟨x, (congrArg (fun X => X.obj.shift) hx).trans (Fin.sum_univ_one fun _ => r)⟩

/-- **The radial diagram gives the complex back.** -/
theorem nonempty_iso_radial {c : ComplexShape ℤ} (hc : StepsByOne c) {m : ℕ}
    (K : HomologicalComplex (Mat_ (ShiftedDotted R m)) c) (hK : boundedAbove K) :
    Nonempty ((ArcDiagram.radial m).aboveComplexOp (ArcDiagram.isDrawable_radial m) hc
      (fun _ => K) (fun _ => hK) ≅ K) :=
  ArcDiagram.nonempty_boundedAboveOperation_radial (ArcDiagram.isDrawable_radial m) hc K hK

/-- **Substituting diagrams composes the operations.** -/
theorem nonempty_iso_subst {c : ComplexShape ℤ} (hc : StepsByOne c) {k : ℕ} {ι : Type} [Fintype ι]
    [LinearOrder ι] {ks : ι → ℕ} {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
    {ls : ∀ i, κ i → ℕ} {ι' : Type} [Fintype ι'] [LinearOrder ι'] {ks' : ι' → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (hE : ∀ i, (E i).IsDrawable) (f : (Σ i, κ i) ≃ ι')
    (h : ∀ l, ls (f.symm l).1 (f.symm l).2 = ks' l) (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (ArcDiagram.joinEnd f h x) = ArcDiagram.joinEnd f h ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops)
    (Ω : ∀ i j, HomologicalComplex (Mat_ (ShiftedDotted R (ls i j))) c)
    (hΩ : ∀ i j, boundedAbove (Ω i j))
    (Ω' : ∀ l, HomologicalComplex (Mat_ (ShiftedDotted R (ks' l))) c)
    (hΩ' : ∀ l, boundedAbove (Ω' l)) (hh : ∀ l, HEq (Ω (f.symm l).1 (f.symm l).2) (Ω' l))
    (hb : ∀ i, boundedAbove ((E i).aboveComplexOp (hE i) hc (Ω i) (hΩ i))) :
    Nonempty (T.aboveComplexOp hT hc Ω' hΩ' ≅
      D.aboveComplexOp hD hc (fun i => (E i).aboveComplexOp (hE i) hc (Ω i) (hΩ i)) hb) :=
  ArcDiagram.nonempty_boundedAboveOperation_compose D hD E hE f h T hT hp hl hc Ω hΩ Ω' hΩ' hh

/-- **The stacking diagram gives the stack.** -/
theorem aboveComplexOp_stackArcs {c : ComplexShape ℤ} (hc : StepsByOne c) {a b d : ℕ}
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (b + d))) c)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) c) (hX : boundedAbove X)
    (hY : boundedAbove Y) :
    (stackArcs a b d).aboveComplexOp (isDrawable_stackArcs a b d) hc (stackFamily X Y)
      (boundedAbove_stackFamily hX hY) = stackComplex hc X Y hX hY :=
  rfl

/-- **Induced maps**: chain maps in the holes give a chain map of the results, the identities
the identity and composites the composite. -/
theorem exists_induced_maps {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {c : ComplexShape ℤ} (hc : StepsByOne c) :
    ∃ F : ∀ (Ω Ω' : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) c)
        (hΩ : ∀ i, boundedAbove (Ω i)) (hΩ' : ∀ i, boundedAbove (Ω' i)),
        (∀ i, Ω i ⟶ Ω' i) → (D.aboveComplexOp hD hc Ω hΩ ⟶ D.aboveComplexOp hD hc Ω' hΩ'),
      (∀ Ω hΩ, F Ω Ω hΩ hΩ (fun i => 𝟙 (Ω i)) = 𝟙 _) ∧
      ∀ Ω Ω' Ω'' hΩ hΩ' hΩ'' (f : ∀ i, Ω i ⟶ Ω' i) (g : ∀ i, Ω' i ⟶ Ω'' i),
        F Ω Ω' hΩ hΩ' f ≫ F Ω' Ω'' hΩ' hΩ'' g = F Ω Ω'' hΩ hΩ'' fun i => f i ≫ g i :=
  ⟨fun _ _ hΩ hΩ' f => boundedAboveMap (ArcDiagram.isSlotAdditive_shiftedDotOp R D hD) hc hΩ hΩ' f,
    fun _ hΩ => boundedAboveMap_id hΩ _ hc,
    fun _ _ _ hΩ hΩ' hΩ'' f g => boundedAboveMap_comp hΩ hΩ' hΩ'' _ hc f g⟩

/-- **A turnback on a projector**: the stacking diagram applied to a turnback and the projector
gives a contractible complex, in either order. -/
theorem stackArcs_turnback_projector {c : ComplexShape ℤ} (hc : StepsByOne c) (n i : ℕ)
    (h : i + 1 < n) :
    IsContractibleComplex ((stackArcs n n n).aboveComplexOp (isDrawable_stackArcs n n n) hc
        (stackFamily (turnbackComplex R c i h) (categorifiedProjector R hc n))
        (boundedAbove_stackFamily (boundedAbove_turnbackComplex c i h)
          (boundedAbove_categorifiedProjector R hc n))) ∧
      IsContractibleComplex ((stackArcs n n n).aboveComplexOp (isDrawable_stackArcs n n n) hc
        (stackFamily (categorifiedProjector R hc n) (turnbackComplex R c i h))
        (boundedAbove_stackFamily (boundedAbove_categorifiedProjector R hc n)
          (boundedAbove_turnbackComplex c i h))) :=
  (isCategorifiedProjector_categorifiedProjector R hc n).turnback_contractible i h

/-- **Idempotence**: the stacking diagram applied to two copies of the projector gives the
projector, up to homotopy equivalence. -/
theorem stackArcs_projector_projector {c : ComplexShape ℤ} (hc : StepsByOne c) (n : ℕ) :
    Nonempty (HomotopyEquiv ((stackArcs n n n).aboveComplexOp (isDrawable_stackArcs n n n) hc
        (stackFamily (categorifiedProjector R hc n) (categorifiedProjector R hc n))
        (boundedAbove_stackFamily (boundedAbove_categorifiedProjector R hc n)
          (boundedAbove_categorifiedProjector R hc n))) (categorifiedProjector R hc n)) :=
  (isCategorifiedProjector_categorifiedProjector R hc n).idempotent

/-- **The sign**: in the product of `A → A` and `B → B`, both by identities in the degrees `-1`
and `0`, an entry out of degree `-2` has the sign of the degree it reaches in the first hole. -/
theorem d_stackArcs_twoTerm :
    ∀ (a b d : ℕ) (A : ShiftedDotted ℚ (b + d)) (B : ShiftedDotted ℚ (a + b)),
      let T := (stackArcs a b d).aboveComplexOp (isDrawable_stackArcs a b d) (Or.inl rfl)
        (stackFamily (twoTerm (𝟙 A)) (twoTerm (𝟙 B)))
        (boundedAbove_stackFamily (boundedAbove_twoTerm _) (boundedAbove_twoTerm _))
      ∀ (z : (T.X (-2)).ι) (w : (T.X (-1)).ι) (p : ℤ), ((w.1 0).1 : ℤ) = p →
        ∃ h : (T.X (-2)).X z = (T.X (-1)).X w,
          T.d (-2) (-1) z w = (p.negOnePow : ℤ) • eqToHom h := by
  intro a b d A B T z w p hp
  subst hp
  exact StackingSanity.stackComplex_twoTerm_bottom (A := A) (B := B) z w

/-- **The bracket of a composite diagram**: for oriented tangle diagrams `T i` placed into the
holes of an oriented diagram `D`, the Khovanov complex of the result is `D` applied to the
Khovanov complexes of the `T i`, with saddles for differentials. -/
theorem nonempty_dottedKhovanovComplex_iso {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hO : D.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty ((dottedKhovanovComplex R (D.wireActOriented hD hO T) lo so).obj ≅
      D.aboveComplexOp hD (Or.inl rfl)
        (fun i => (dottedKhovanovComplex R (T i) (lo' i) (so' i)).obj)
        (BoundedAboveOperationSanity.boundedAbove_kom fun i =>
          dottedKhovanovComplex R (T i) (lo' i) (so' i))) := by
  obtain ⟨e⟩ := D.nonempty_dottedKhovanovComplex_wireActOriented_iso R hD hO T lo so lo' so'
  obtain ⟨e'⟩ := nonempty_iso_dottedComplexOp D hD
    fun i => dottedKhovanovComplex R (T i) (lo' i) (so' i)
  exact ⟨(ObjectProperty.ι _).mapIso e ≪≫ e'.symm⟩

section Entries

variable {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {D : ArcDiagram ι ks k}
  {hD : D.IsDrawable} {c : ComplexShape ℤ} {hc : StepsByOne c}
  {Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) c} {hΩ : ∀ i, boundedAbove (Ω i)}

/-- **One differential at a time, with its sign**: between two choices of summands that differ in
the hole `i` the entry is `D` applied to the differential there and to identities elsewhere,
with the sign of the sum of the degrees in the holes before `i`. -/
theorem d_apply_of_eq_off {r s : ℤ} (h : c.Rel r s) (z : ((D.aboveComplexOp hD hc Ω hΩ).X r).ι)
    (w : ((D.aboveComplexOp hD hc Ω hΩ).X s).ι) (i : ι) (hi : z.1 i ≠ w.1 i) :
    (D.aboveComplexOp hD hc Ω hΩ).d r s z w =
      ((∑ l ∈ Finset.univ.filter (· < i), ((z.1 l).1 : ℤ)).negOnePow : ℤ) •
        (D.shiftedDotOp hD).map (fun l => if l = i then summandD (Ω l) (z.1 l) (w.1 l)
          else summandId (Ω l) (z.1 l) (w.1 l)) := by
  classical
  rw [show (D.aboveComplexOp hD hc Ω hΩ).d r s = aboveD (D.shiftedDotOp hD) Ω hΩ r s from
    if_pos h]
  refine (Finset.sum_eq_single i (fun l _ hl => ?_) fun h' => absurd (Finset.mem_univ i) h').trans
    (congrArg (· • _) (operationSign_eq_negOnePow _ i))
  exact (congrArg (_ • ·) ((ArcDiagram.isSlotAdditive_shiftedDotOp R D hD).map_eq_zero _ i
    ((if_neg (Ne.symm hl)).trans (dif_neg hi)))).trans (zsmul_zero _)

/-- **Never two at a time**: between choices that differ in two holes the entry is zero. -/
theorem d_apply_of_two_ne {r s : ℤ} (h : c.Rel r s) (z : ((D.aboveComplexOp hD hc Ω hΩ).X r).ι)
    (w : ((D.aboveComplexOp hD hc Ω hΩ).X s).ι) (i j : ι) (hij : i ≠ j) (hi : z.1 i ≠ w.1 i)
    (hj : z.1 j ≠ w.1 j) : (D.aboveComplexOp hD hc Ω hΩ).d r s z w = 0 := by
  classical
  rw [show (D.aboveComplexOp hD hc Ω hΩ).d r s = aboveD (D.shiftedDotOp hD) Ω hΩ r s from
    if_pos h]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l = i
  · exact (congrArg (_ • ·) ((ArcDiagram.isSlotAdditive_shiftedDotOp R D hD).map_eq_zero _ j
      ((if_neg fun e => hij (e.trans hl).symm).trans (dif_neg hj)))).trans (zsmul_zero _)
  · exact (congrArg (_ • ·) ((ArcDiagram.isSlotAdditive_shiftedDotOp R D hD).map_eq_zero _ i
      ((if_neg (Ne.symm hl)).trans (dif_neg hi)))).trans (zsmul_zero _)

end Entries

/-- A matrix with one entry between objects of one summand each. -/
theorem heq_entry {C : Type*} [Category C] [Preadditive C] {M N : Mat_ C} {A B : C}
    (hM : M = (Mat_.embedding C).obj A) (hN : N = (Mat_.embedding C).obj B) (f : A ⟶ B) (x : M.ι)
    (y : N.ι) :
    HEq ((eqToHom hM ≫ (Mat_.embedding C).map f ≫ eqToHom hN.symm : Mat_.Hom M N) x y) f := by
  subst hM hN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

open CrossingBracketSanity in
/-- **A saddle**: the crossing placed into the disk that closes it to a kink has a differential
that is not zero, the saddle glued into the disk. -/
theorem curlArcs_d_ne_zero (ov : Bool) :
    let T := curlArcs.aboveComplexOp curlArcs_isDrawable (Or.inl rfl)
      (fun _ => crossingBracket ℚ ov) fun _ => boundedAbove_crossingBracket ℚ ov
    ∀ (z : (T.X 0).ι) (w : (T.X 1).ι), T.d 0 1 z w ≠ 0 := by
  intro T z w h
  have hz : ((z.1 0).1 : ℤ) = 0 := (Fin.sum_univ_one _).symm.trans z.2
  have hw : ((w.1 0).1 : ℤ) = 1 := (Fin.sum_univ_one _).symm.trans w.2
  have hne : z.1 0 ≠ w.1 0 := fun e => by rw [e] at hz; omega
  have hd := (d_apply_of_eq_off (hc := Or.inl rfl) (by simp) z w 0 hne).symm.trans h
  rw [show Finset.univ.filter (fun l : Fin 1 => l < 0) = ∅ by decide, Finset.sum_empty] at hd
  replace hd := (one_zsmul _).symm.trans hd
  have key : ∀ o, ∃ S S',
      (curlArcs.map fun _ => crossingCob o false true).khovanovEntry S S' ≠ 0 := by
    decide +kernel
  refine (DotlOperationSanity.homMk_ne_neg _ (key ov)).1 ?_
  rw [← DottedPlanarSanity.dotMap_ofCobordism, ← ArcDiagram.dotlMap_homMk ℚ curlArcs
    curlArcs_isDrawable]
  let A : Fin 1 → ShiftedDotted ℚ 4 := fun _ =>
    ShiftedDotted.of ℚ (crossingSmoothing ov false) 0
  let B : Fin 1 → ShiftedDotted ℚ 4 := fun _ =>
    ShiftedDotted.of ℚ (crossingSmoothing ov true) 1
  let ψ : A ⟶ B := fun _ => bracketSaddle ℚ ov
  have main : ∀ (F G : Fin 1 → ShiftedDotted ℚ 4) (φ : F ⟶ G), F = A → G = B →
      (∀ l, HEq (φ l) (ψ l)) → (curlArcs.shiftedDotOp curlArcs_isDrawable).map φ = 0 →
      (curlArcs.shiftedDotOp curlArcs_isDrawable).map ψ = 0 := by
    rintro F G φ rfl rfl hφ h0
    rwa [show φ = ψ from funext fun l => eq_of_heq (hφ l)] at h0
  refine congrArg InducedWideCategory.Hom.hom (main _ _ _ ?_ ?_ (fun l => ?_) hd)
  · funext l
    obtain rfl : l = 0 := Subsingleton.elim _ _
    generalize z.1 0 = x at hz
    obtain ⟨⟨p, hp⟩, i⟩ := x
    obtain rfl : p = 0 := hz
    exact (nonempty_and_forall_eq (crossingBracket_X_zero ov)).2 i
  · funext l
    obtain rfl : l = 0 := Subsingleton.elim _ _
    generalize w.1 0 = x at hw
    obtain ⟨⟨p, hp⟩, i⟩ := x
    obtain rfl : p = 1 := hw
    exact (nonempty_and_forall_eq (crossingBracket_X_one ov)).2 i
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    simp only [if_true]
    generalize z.1 0 = x at hz
    generalize w.1 0 = y at hw
    obtain ⟨⟨p, hp⟩, i⟩ := x
    obtain ⟨⟨q, hq⟩, j⟩ := y
    obtain rfl : p = 0 := hz
    obtain rfl : q = 1 := hw
    show HEq ((crossingBracket ℚ ov).d 0 1 i j) _
    unfold crossingBracket
    rw [HomologicalComplex.double_d _ _ (by decide : (0 : ℤ) ≠ 1)]
    exact heq_entry (crossingBracket_X_zero ov) (crossingBracket_X_one ov) _ i j

end DottedOperationAboveSanity

end BarNatan

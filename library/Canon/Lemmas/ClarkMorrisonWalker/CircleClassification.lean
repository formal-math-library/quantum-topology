/-
Disoriented circles with other disorientation numbers are not isomorphic.
-/
import Canon.Lemmas.ClarkMorrisonWalker.BesideSurface
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.ClarkMorrisonWalker.ConnectedSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.Discs
import Canon.Lemmas.ClarkMorrisonWalker.WindingObstruction
import Canon.Lemmas.ClarkMorrisonWalker.Winding

/-!
# Circles with other disorientation numbers

A circle `S` and its mirror bound the product of `S`, bent, from either side.  The two glue to a
closed connected surface of degree zero with a colouring, which is no torsion element.  Were `S`
isomorphic to a circle `T`, it would factor through `T` and the mirror of `S`; but no surface from
nothing to these can be coloured unless the numbers of `S` and `T` agree up to sign.  This is the
converse of the isomorphisms between circles of one disorientation number.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSmoothing.mirror`: sources and sinks exchanged.
* `ClarkMorrisonWalker.DisorientedSurface.bentUp`, `bentDown`: a product bent.
* `ClarkMorrisonWalker.DisCob.isEmpty_iso_of_natAbs_windingDifference_ne`: the converse.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function Relation DisorientationNumber

/-- A smoothing with the intervals reversed: the sources are the sinks. -/
def DisorientedSmoothing.mirror (S : DisorientedSmoothing) : DisorientedSmoothing where
  Circle := S.Circle
  Source := S.Sink
  Sink := S.Source
  interval := S.interval.symm

/-- The interval of the mirror beside anything leads back along that of the smoothing. -/
theorem DisorientedSmoothing.interval_disjointUnion_mirror (T S : DisorientedSmoothing)
    (x : S.Source × Bool) :
    (T.disjointUnion S.mirror).interval (inr (S.interval x).1, (S.interval x).2) =
      (inr x.1, x.2) :=
  congrArg (fun y : S.Source × Bool => ((inr y.1 : T.Sink ⊕ S.Source), y.2))
    (S.interval.symm_apply_apply x)

namespace DisorientedSurface

variable {A B S : DisorientedSmoothing}

/-- A product whose ends are distributed anew, entries staying entries. -/
def bentProduct (eM : EndMark A B ≃ EndMark S S) (hM : ∀ m, (eM m).isEntry = m.isEntry)
    (eP : BoundaryPiece A B S.Mark ≃ BoundaryPiece S S S.Mark)
    (h₁ : ∀ p q, IntervalStep (Sum.elim id id ∘ eM) p q →
      IntervalStep (Sum.elim id id) (eP p) (eP q) ∨ IntervalStep (Sum.elim id id) (eP q) (eP p))
    (h₂ : ∀ p q, IntervalStep (Sum.elim id id) (eP p) (eP q) →
      IntervalStep (Sum.elim id id ∘ eM) p q ∨ IntervalStep (Sum.elim id id ∘ eM) q p) :
    DisorientedSurface A B where
  Seam := S.Mark
  Region := S.Circle ⊕ S.Source × Bool
  seamOf := Sum.elim id id ∘ eM
  regionOf := productRegionOf S ∘ eP
  regionOf_step p q h := (h₁ p q h).elim (productRegionOf_step _ _)
    fun h => (productRegionOf_step _ _ h).symm
  euler := (product S).euler
  dots := (product S).dots
  seam_ends z := by
    rcases (product S).seam_ends z with h | ⟨a, b, ha, hb, h⟩
    · exact .inl fun m => h (eM m)
    · refine .inr ⟨eM.symm a, eM.symm b,
        by rw [← hM, Equiv.apply_symm_apply]; exact ha,
        by rw [← hM, Equiv.apply_symm_apply]; exact hb, fun m => ?_⟩
      simp only [Equiv.eq_symm_apply]
      exact h (eM m)
  exists_genus r := by
    obtain ⟨g, hg⟩ := (product S).exists_genus r
    refine ⟨g, hg.trans ?_⟩
    congr 2
    refine (natCard_quot_equiv (eP.subtypeEquiv fun p => Iff.rfl) ?_ ?_).symm
    · exact fun a a' h => h₁ a.1 a'.1 h
    · exact fun a a' h => h₂ a.1 a'.1 h

/-- A bent product has degree zero. -/
theorem degree_bentProduct (eM : EndMark A B ≃ EndMark S S)
    (hM : ∀ m, (eM m).isEntry = m.isEntry) (eP : BoundaryPiece A B S.Mark ≃ BoundaryPiece S S S.Mark)
    (h₁ h₂) : (bentProduct eM hM eP h₁ h₂).degree = 0 := by
  have h := degree_product S
  have hc : Nat.card {m : EndMark A B // m.isEntry = true} =
      Nat.card {m : EndMark S S // m.isEntry = true} :=
    Nat.card_congr (eM.subtypeEquiv fun m => by rw [hM])
  simp only [degree, eulerChar] at h ⊢
  rw [hc]
  exact h

variable (S)

/-- The product of `S` bent up: from nothing to `S` and its mirror. -/
def bentUp : DisorientedSurface DisorientedSmoothing.empty (S.disjointUnion S.mirror) :=
  bentProduct
    { toFun := fun
        | inl (inl s) => PEmpty.elim s
        | inl (inr t) => PEmpty.elim t
        | inr (inl (inl s)) => inr (inl s)
        | inr (inr (inl t)) => inr (inr t)
        | inr (inl (inr t)) => inl (inr t)
        | inr (inr (inr s)) => inl (inl s)
      invFun := fun
        | inr (inl s) => inr (inl (inl s))
        | inr (inr t) => inr (inr (inl t))
        | inl (inr t) => inr (inl (inr t))
        | inl (inl s) => inr (inr (inr s))
      left_inv := by rintro ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ((s | t) | (t | s))) <;> rfl
      right_inv := by rintro ((s | t) | (s | t)) <;> rfl }
    (by rintro ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ((s | t) | (t | s))) <;> rfl)
    { toFun := fun
        | inr (inl (inl c)) => inr (inl c)
        | inr (inl (inr c)) => inl c
        | inr (inr z) => inr (inr z)
      invFun := fun
        | inr (inl c) => inr (inl (inl c))
        | inl c => inr (inl (inr c))
        | inr (inr z) => inr (inr z)
      left_inv := by rintro (⟨⟨⟩⟩ | (c | c) | z) <;> rfl
      right_inv := by rintro (c | c | z) <;> rfl }
    (by
      rintro p q (⟨⟨⟨⟨⟩⟩, _⟩, -⟩ | ⟨⟨s | t, b⟩, rfl, rfl⟩)
      · exact .inl (.inr ⟨(s, b), rfl, rfl⟩)
      · refine .inr (.inl ⟨S.interval.symm (t, b), rfl, ?_⟩)
        simp only [Equiv.apply_symm_apply]
        rfl)
    (by
      rintro p q (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
      · obtain rfl := (Equiv.eq_symm_apply _).2 hp
        obtain rfl := (Equiv.eq_symm_apply _).2 hq
        refine .inr (.inr ⟨(inr (S.interval x).1, (S.interval x).2), rfl, ?_⟩)
        rw [DisorientedSmoothing.interval_disjointUnion_mirror]
        rfl
      · obtain rfl := (Equiv.eq_symm_apply _).2 hp
        obtain rfl := (Equiv.eq_symm_apply _).2 hq
        exact .inl (.inr ⟨(inl x.1, x.2), rfl, rfl⟩))

/-- The product of `S` bent down: from `S` and its mirror to nothing. -/
def bentDown : DisorientedSurface (S.disjointUnion S.mirror) DisorientedSmoothing.empty :=
  bentProduct
    { toFun := fun
        | inr (inl s) => PEmpty.elim s
        | inr (inr t) => PEmpty.elim t
        | inl (inl (inl s)) => inl (inl s)
        | inl (inr (inl t)) => inl (inr t)
        | inl (inl (inr t)) => inr (inr t)
        | inl (inr (inr s)) => inr (inl s)
      invFun := fun
        | inl (inl s) => inl (inl (inl s))
        | inl (inr t) => inl (inr (inl t))
        | inr (inr t) => inl (inl (inr t))
        | inr (inl s) => inl (inr (inr s))
      left_inv := by rintro (((s | t) | (t | s)) | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) <;> rfl
      right_inv := by rintro ((s | t) | (s | t)) <;> rfl }
    (by rintro (((s | t) | (t | s)) | (⟨⟨⟩⟩ | ⟨⟨⟩⟩)) <;> rfl)
    { toFun := fun
        | inl (inl c) => inl c
        | inl (inr c) => inr (inl c)
        | inr (inr z) => inr (inr z)
      invFun := fun
        | inl c => inl (inl c)
        | inr (inl c) => inl (inr c)
        | inr (inr z) => inr (inr z)
      left_inv := by rintro ((c | c) | ⟨⟨⟩⟩ | z) <;> rfl
      right_inv := by rintro (c | c | z) <;> rfl }
    (by
      rintro p q (⟨⟨s | t, b⟩, rfl, rfl⟩ | ⟨⟨⟨⟨⟩⟩, _⟩, -⟩)
      · exact .inl (.inl ⟨(s, b), rfl, rfl⟩)
      · refine .inr (.inr ⟨S.interval.symm (t, b), rfl, ?_⟩)
        simp only [Equiv.apply_symm_apply]
        rfl)
    (by
      rintro p q (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
      · obtain rfl := (Equiv.eq_symm_apply _).2 hp
        obtain rfl := (Equiv.eq_symm_apply _).2 hq
        exact .inl (.inl ⟨(inl x.1, x.2), rfl, rfl⟩)
      · obtain rfl := (Equiv.eq_symm_apply _).2 hp
        obtain rfl := (Equiv.eq_symm_apply _).2 hq
        refine .inr (.inl ⟨(inr (S.interval x).1, (S.interval x).2), rfl, ?_⟩)
        rw [DisorientedSmoothing.interval_disjointUnion_mirror]
        rfl)

/-- The two bent products glue to a surface of degree zero. -/
theorem degree_bent_comp : ((bentUp S).comp (bentDown S)).degree = 0 :=
  (Discs.degree_comp (DisorientedCobordism.mk (bentUp S))
    (DisorientedCobordism.mk (bentDown S))).trans
      (by
        show (bentUp S).degree + (bentDown S).degree = 0
        rw [bentUp, bentDown, degree_bentProduct, degree_bentProduct, add_zero])

variable {S}

/-- The bent products of a circle glue to a connected surface. -/
theorem subsingleton_component_bent (hS : IsCircle S) :
    Subsingleton ((bentUp S).comp (bentDown S)).Component ∧
      Nonempty ((bentUp S).comp (bentDown S)).Component := by
  let Y := (bentUp S).comp (bentDown S)
  let K : S.Mark → Y.Component := fun m => Y.seamComp (Quot.mk _ (inl m))
  let strip : S.Circle ⊕ S.Source × Bool → Y.Component := fun r => Y.compOf (Quot.mk _ (inl r))
  have hsrc : ∀ x, strip (inr x) = K (inl x.1) := fun x =>
    Y.compOf_side (Quot.mk _ (inl (inl x.1))) x.2
  have hsnk : ∀ x, strip (inr x) = K (inr (S.interval x).1) := fun x => by
    refine Eq.trans ?_ (Y.compOf_side (Quot.mk _ (inl (inr (S.interval x).1))) (S.interval x).2)
    refine congrArg (fun r => Y.compOf (Quot.mk _ (inl r))) ?_
    show inr x = inr (S.interval.symm (S.interval x))
    rw [Equiv.symm_apply_apply]
  have all : ∀ k : Y.Component, ∃ r, k = strip r := Quot.ind (Quot.ind fun r => by
    rcases r with r | r
    · exact ⟨r, rfl⟩
    · refine ⟨r, congrArg Y.compOf (Eq.symm ?_)⟩
      rcases r with c | x
      exacts [Quot.sound (.inl ⟨inl c, rfl, rfl⟩),
        Quot.sound (.inr ⟨inl (inl x.1), x.2, rfl, rfl⟩)])
  obtain ⟨hempty, hcard⟩ | ⟨hcirc, ⟨m₀⟩, hconn⟩ := hS
  · obtain ⟨hsub, ⟨c₀⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
    refine ⟨⟨fun a b => ?_⟩, ⟨strip (inl c₀)⟩⟩
    obtain ⟨ra, rfl⟩ := all a
    obtain ⟨rb, rfl⟩ := all b
    rcases ra with ca | xa <;> rcases rb with cb | xb
    · rw [Subsingleton.elim ca cb]
    · exact hempty.elim (inl xb.1)
    all_goals exact hempty.elim (inl xa.1)
  · have hK : ∀ m m', EqvGen DisorientationNumber.Adjacent m m' → K m = K m' := fun m m' h => by
      induction h with
      | rel a b hab =>
        obtain ⟨x, rfl, rfl⟩ := hab
        exact (hsrc x).symm.trans (hsnk x)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    refine ⟨⟨fun a b => ?_⟩, ⟨K m₀⟩⟩
    obtain ⟨ra, rfl⟩ := all a
    obtain ⟨rb, rfl⟩ := all b
    rcases ra with ca | xa <;> rcases rb with cb | xb
    · exact hcirc.elim ca
    · exact hcirc.elim ca
    · exact hcirc.elim cb
    · rw [hsrc, hsrc, hK _ _ (hconn (inl xa.1) (inl xb.1))]

/-- An orientation of `S` colours its bent products. -/
def bentColouring {β : S.Mark × Bool → Bool} (hβ : DisorientationNumber.IsColouring β) :
    ((bentUp S).comp (bentDown S)).Colouring := by
  let c : S.Circle ⊕ S.Source × Bool → Bool :=
    Sum.elim (fun _ => true) fun x => β (inl x.1, x.2)
  have hc : ∀ m b, c (productRegionOf S (inr (inr (m, b)))) = β (m, b) := by
    rintro (s | t) b
    · rfl
    · show β (inl (S.interval.symm (t, b)).1, (S.interval.symm (t, b)).2) = _
      rw [hβ.2, Equiv.apply_symm_apply]
  refine ⟨Quot.lift (Sum.elim c c) ?_, ?_⟩
  · rintro _ _ (⟨z | z, rfl, rfl⟩ | ⟨(m | m) | (m | m), i, rfl, rfl⟩) <;> rfl
  · refine Quot.ind ?_
    rintro (m | m)
    all_goals
      exact (hc m false).trans ((hβ.1 m).trans (congrArg not (hc m true).symm))

/-- Nothing from nothing to a circle and the mirror of another of a different number can be
coloured. -/
theorem isEmpty_colouring_disjointUnion_mirror {T : DisorientedSmoothing} (hS : IsCircle S)
    (hT : IsCircle T) {β : S.Mark × Bool → Bool} {β' : T.Mark × Bool → Bool}
    (hβ : DisorientationNumber.IsColouring β) (hβ' : DisorientationNumber.IsColouring β')
    (h : (windingDifference β).natAbs ≠ (windingDifference β').natAbs)
    (A : DisorientedSurface DisorientedSmoothing.empty (T.disjointUnion S.mirror)) :
    IsEmpty A.Colouring := by
  refine isEmpty_colouring_of_winding (fun γ h₁ h₂ he => h ?_) A
  let δ : S.Mark × Bool → Bool := fun q => γ (Sum.elim (inr ∘ inr) (inl ∘ inr) q.1, q.2)
  let ε : T.Mark × Bool → Bool := fun q => γ (Sum.map inl inl q.1, q.2)
  have hδ : DisorientationNumber.IsColouring δ := by
    refine ⟨fun m => h₁ _, fun x => ?_⟩
    have := h₂ (inr (S.interval x).1, (S.interval x).2)
    show γ (inr (inr x.1), x.2) = γ (inl (inr (S.interval x).1), (S.interval x).2)
    rw [DisorientedSmoothing.interval_disjointUnion_mirror] at this
    exact this.symm
  have hε : DisorientationNumber.IsColouring ε :=
    ⟨fun m => h₁ _, fun x => h₂ (inl x.1, x.2)⟩
  have hs : Nat.card {s : T.Source ⊕ S.Sink // γ (inl s, true) = true} =
      Nat.card {s : T.Source // ε (inl s, true) = true} +
        Nat.card {t : S.Sink // δ (inr t, true) = true} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr Equiv.subtypeSum
  have ht : Nat.card {t : T.Sink ⊕ S.Source // γ (inr t, true) = true} =
      Nat.card {t : T.Sink // ε (inr t, true) = true} +
        Nat.card {s : S.Source // δ (inl s, true) = true} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr Equiv.subtypeSum
  have he' := (hs.symm.trans (he.trans ht))
  have e₁ := natAbs_windingDifference_eq hS hβ hδ
  have e₂ := natAbs_windingDifference_eq hT hβ' hε
  simp only [windingDifference] at e₁ e₂ ⊢
  omega

end DisorientedSurface

namespace DisCob

open DisorientedSurface

/-- **Circles whose disorientation numbers differ up to sign are not isomorphic** over the Gaussian
integers at `ω = i`. -/
theorem isEmpty_iso_of_natAbs_windingDifference_ne {S T : DisorientedSmoothing} (hS : IsCircle S)
    (hT : IsCircle T) {β : S.Mark × Bool → Bool} {β' : T.Mark × Bool → Bool}
    (hβ : DisorientationNumber.IsColouring β) (hβ' : DisorientationNumber.IsColouring β')
    (h : (windingDifference β).natAbs ≠ (windingDifference β').natAbs) :
    IsEmpty ((of S : DisCob GaussianInt gaussianI) ≅ of T) := by
  refine ⟨fun e => ?_⟩
  let F := classFunctor GaussianInt gaussianI
  have : (classFunctor GaussianInt gaussianI).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (relationRel gaussianI)).Full
  obtain ⟨p, hp⟩ := F.map_surjective (X := Free.of GaussianInt S) (Y := Free.of GaussianInt T) e.hom
  obtain ⟨q, hq⟩ := F.map_surjective (X := Free.of GaussianInt T) (Y := Free.of GaussianInt S) e.inv
  let W := S.mirror
  have hid : F.map (besideMap W p ≫ besideMap W q) = 𝟙 _ := by
    have hpq : F.map (p ≫ q) = F.map (𝟙 _) :=
      (F.map_comp p q).trans ((congrArg₂ (· ≫ ·) hp hq).trans
        (e.hom_inv_id.trans (F.map_id _).symm))
    have hz : p ≫ q - 𝟙 _ ∈ relationSpan _ _ _ :=
      (CategoryTheory.Quotient.functor_map_eq_iff (relationRel gaussianI) _ _).1 hpq
    have hz' := besideMap_mem_relationSpan W hz
    rw [map_sub, besideMap_comp, besideMap_id] at hz'
    exact ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel gaussianI) _ _).2 hz').trans
      (F.map_id _)
  let Y := (bentUp S).comp (bentDown S)
  obtain ⟨c, hc⟩ := exists_eq_smul_id
    (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
  let x : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶
      of (T.disjointUnion W) := ofSurface (bentUp S) ≫ F.map (besideMap W p)
  let y : (of (T.disjointUnion W) : DisCob GaussianInt gaussianI) ⟶
      of DisorientedSmoothing.empty := F.map (besideMap W q) ≫ ofSurface (bentDown S)
  have hxy : x ≫ y = c • 𝟙 _ := by
    rw [← hc]
    show (ofSurface (bentUp S) ≫ F.map (besideMap W p)) ≫
      F.map (besideMap W q) ≫ ofSurface (bentDown S) = _
    have hmid : F.map (besideMap W p) ≫ F.map (besideMap W q) ≫ ofSurface (bentDown S) =
        ofSurface (bentDown S) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((F.map_comp _ _).symm.trans hid)).trans (Category.id_comp _))
    exact (Category.assoc _ _ _).trans
      ((congrArg (ofSurface (bentUp S) ≫ ·) hmid).trans (ofCobordism_comp _ _))
  have hc0 := eq_zero_of_factor
    (isEmpty_colouring_disjointUnion_mirror hS hT hβ hβ' h) x y hxy
  obtain ⟨hsub, hne⟩ := subsingleton_component_bent hS
  have := (smul_ofSurface_closed_eq_zero_iff Y (degree_bent_comp S) (bentColouring hβ) 1).1
    (by rw [one_smul, hc, hc0, zero_smul])
  exact one_ne_zero this

end DisCob

end ClarkMorrisonWalker

end

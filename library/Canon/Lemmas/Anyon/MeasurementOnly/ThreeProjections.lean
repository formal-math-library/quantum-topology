import Canon.Anyon.MeasurementOnly.Layout
import Canon.Lemmas.Anyon.DualDimension
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Anyon.MeasurementOnly.FourPoints
import Canon.Lemmas.TensorCat.Measurement.HalfTwist
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.TensorCat.Measurement.Reach
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Three vacuum projections on four anyons in convex position

For a simple charge `a` let an ancillary pair stand in the row `a, ā, a, a`, on the places `1` and
`j`. The vacuum projection of these places is `F j† ≫ F j`, where `F j` creates the pair there. The
overlaps of the three `F j` are scalars times powers of the half twist of the two other anyons, so
the products of the three projections in the two cyclic orders are multiples of the half twist and
of its inverse. Two unitary duals differ by a unitary of the dual, so these scalars depend on the
category and the charge alone.

## Main results

* `Anyon.segmentProj_eq`: the vacuum projector of a segment from the place `1`.
* `Anyon.exists_overlap_scalar`: the overlap scalar, common to all unitary duals.
* `Anyon.pairInRow_overlaps`: the overlaps of the three pairs.
* `Anyon.exists_pairInRow_cycle`: the products of three projections.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

open Measurement (atFirst pairFirst)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The three pairs as cups: in front of the two other anyons, between them, and there with its `a`
moved clockwise past the second one. -/
theorem pairInRow_values (p : UnitaryDual a) :
    pairInRow p 0 = pairFirst p.unitPair (a ⊗ (a ⊗ 𝟙_ C)) ∧
      pairInRow p 2 = a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) ∧
        pairInRow p 3 = (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)) ≫
          a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C) := by
  have h2 : pairInRow p 2 = a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C) := by
    change a ◁ ((a ◁ 𝟙 (𝟙_ C)) ≫ _) = _
    rw [MonoidalCategory.whiskerLeft_id]
    exact congrArg (a ◁ ·) (Category.id_comp _)
  refine ⟨?_, h2, ?_⟩
  · change (a ◁ a ◁ 𝟙 (𝟙_ C)) ≫ _ = _
    rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
    exact Category.id_comp _
  · have hs : segmentBraid 4 1 3 = (Braid.BraidGroup.σ (2 : Fin 3))⁻¹ := by simp [segmentBraid]
    have h : ∀ i, rowCharges p (Braid.BraidGroup.toPerm 4 (Braid.BraidGroup.σ (2 : Fin 3)) i) =
        rowCharges p i := fun i => by
      rw [Braid.BraidGroup.toPerm_σ_eq_swap]; fin_cases i <;> rfl
    refine congrArg₂ (· ≫ ·) h2 ?_
    rw [braidMor_congr hs]
    exact (braidMor_last p h _).2

omit [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- A composite of two isometries is an isometry. -/
theorem isometry_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ dagger f = 𝟙 X)
    (hg : g ≫ dagger g = 𝟙 Y) : (f ≫ g) ≫ dagger (f ≫ g) = 𝟙 X := by
  rw [dagger_comp, Category.assoc, reassoc_of% hg, hf]

omit [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- A product of three rank-one projections applied to the last vector. -/
theorem comp_three_projections {X Y : C} {u v w : X ⟶ Y} {M₁ M₂ M₃ : X ⟶ X}
    (h₁ : u ≫ dagger v = M₁) (h₂ : v ≫ dagger w = M₂) (h₃ : w ≫ dagger u = M₃) :
    u ≫ (dagger v ≫ v) ≫ (dagger w ≫ w) ≫ dagger u ≫ u = (M₁ ≫ M₂ ≫ M₃) ≫ u := by
  subst h₁ h₂ h₃
  simp only [Category.assoc]

variable [IsUnitaryBraidedFusion C]

/-- The vacuum projector of the segment from the place `1` to the place `x` is the projector on the
pair created there. -/
theorem segmentProj_eq (p : UnitaryDual a) {x : Fin 4} (hx : x ≠ 1) :
    segmentProj (SimpleClass.unit ℂ C) (rowCharges p) 1 x =
      dagger (pairInRow p x) ≫ pairInRow p x := by
  obtain ⟨v0, v2, v3⟩ := pairInRow_values p
  have hone : ∀ j : Fin 3, curveProj (SimpleClass.unit ℂ C) ((1, j) : PairCurve 4) (rowCharges p) =
      adjacentProj (SimpleClass.unit ℂ C) j.val (List.ofFn (rowCharges p)) := fun j => by
    rw [curveProj_of_fix _ _ _ _ (fun i => by simp) (fun i => by simp), braidMor_one,
      braidMor_congr (g' := 1) inv_one, braidMor_one, Category.comp_id, Category.id_comp]
  have h0 : adjacentProj (SimpleClass.unit ℂ C) 0 (List.ofFn (rowCharges p)) =
      dagger (pairInRow p 0) ≫ pairInRow p 0 := by
    rw [v0]
    refine Eq.trans ?_ (dagger_pairFirst_comp p.unitPair (a ⊗ (a ⊗ 𝟙_ C))).symm
    exact congrArg (atFirst · (a ⊗ (a ⊗ 𝟙_ C)))
      (chargeProj_unit_eq p.exactPairing p.unitPair_isometry)
  have h2 : adjacentProj (SimpleClass.unit ℂ C) 1 (List.ofFn (rowCharges p)) =
      dagger (pairInRow p 2) ≫ pairInRow p 2 := v2 ▸ adjacentProj_eq p
  fin_cases x
  · refine Eq.trans ?_ ((hone 0).trans h0)
    simp [segmentProj, segmentBraid]
  · exact absurd rfl hx
  · refine Eq.trans ?_ ((hone 1).trans h2)
    simp [segmentProj, segmentBraid]
  · refine Eq.trans ?_ ((curveProj_eq_crossedPair p).trans
      (congrArg (fun f => dagger f ≫ f) v3.symm))
    simp [segmentProj, segmentBraid]

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  [IsUnitaryBraidedFusion C] in
/-- The exchange of two equal charges, and its inverse. -/
theorem exchange_values (a : C) :
    exchange a true = atFirst (β_ a a).hom (𝟙_ C) ∧
      exchange a false = atFirst (β_ a a).inv (𝟙_ C) := by
  set x : Fin 2 → C := fun _ => a
  obtain ⟨e, he⟩ := braidMor_σ (0 : Fin 1) x x fun _ => rfl
  have h1 : exchange a true = atFirst (β_ a a).hom (𝟙_ C) :=
    he.trans (Category.comp_id _)
  refine ⟨h1, ?_⟩
  have h2 : exchange a false ≫ exchange a true = 𝟙 _ :=
    braidMor_inv_comp (Braid.BraidGroup.σ (n := 2) (0 : Fin 1)) x x (fun _ => rfl) (fun _ => rfl)
  rw [h1] at h2
  refine ((Category.comp_id _).symm.trans (congrArg (exchange a false ≫ ·)
    ((Measurement.atFirst_comp _ _ _).trans ((congrArg (atFirst · (𝟙_ C))
      (β_ a a).hom_inv_id).trans (Measurement.atFirst_id a a (𝟙_ C)))).symm)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ atFirst (β_ a a).inv (𝟙_ C)) h2).trans (Category.id_comp _))

omit [BraidedCategory C] [IsUnitaryBraidedFusion C] in
/-- The unit pairs of two unitary duals of `a` differ by an isometry of the duals. -/
theorem exists_isometry_unitPair' (p p' : UnitaryDual a) :
    ∃ g : p.dual ⟶ p'.dual, g ≫ dagger g = 𝟙 p.dual ∧
      p'.unitPair' = p.unitPair' ≫ g ▷ a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  let q₀ := p.exactPairing
  have : Simple p.dual := IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  let q : ExactPairing p.dual a := daggerExactPairing a p.dual
  set c : ℂ := (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_ne_zero'.2 p.dim_pos)
  let g₀ : p.dual ⟶ p'.dual :=
    (λ_ p.dual).inv ≫ (tensorRightHomEquiv (𝟙_ C) p.dual a p'.dual).symm p'.unitPair'
  have hg₀ : p.coev' ≫ g₀ ▷ a = p'.unitPair' := by
    have hcoev : η_ p.dual a = p.coev' := dagger_dagger p.coev'
    rw [← hcoev]
    apply (tensorRightHomEquiv (𝟙_ C) p.dual a p'.dual).symm.injective
    rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc]
  have hgw : p'.unitPair' = p.unitPair' ≫ (c⁻¹ • g₀) ▷ a := by
    rw [show p.unitPair' = c • p.coev' from rfl, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      Linear.smul_comp, smul_smul, inv_mul_cancel₀ hc0, one_smul, hg₀]
  refine ⟨c⁻¹ • g₀, ?_, hgw⟩
  set g := c⁻¹ • g₀
  have hk := comp_dagger_eq_daggerInner_smul g g
  have h1 : daggerInner g g • 𝟙 (𝟙_ C) = (1 : ℂ) • 𝟙 (𝟙_ C) := by
    have h := p'.unitPair'_isometry
    rw [hgw, dagger_comp, IsUnitaryFusion.dagger_whiskerRight, Category.assoc,
      ← comp_whiskerRight_assoc, hk, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, p.unitPair'_isometry] at h
    rw [one_smul]; exact h
  rw [hk, smul_id_injective ℂ (id_nonzero (𝟙_ C)) h1, one_smul]

/-- The overlap of a vacuum pair with itself after the crossing behind it is one nonzero scalar
for all unitary duals of `a`. -/
theorem exists_overlap_scalar (a : C) [Simple a] :
    ∃ τ : ℂ, τ ≠ 0 ∧ ∀ (p : UnitaryDual a) (R : C),
      pairFirst p.unitPair' (a ⊗ R) ≫ p.dual ◁ atFirst (β_ a a).inv R ≫
          dagger (pairFirst p.unitPair' (a ⊗ R)) = starRingEnd ℂ τ • 𝟙 (a ⊗ R) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  obtain ⟨p₀⟩ := nonempty_unitaryDual a
  obtain ⟨τ, hτ, hov⟩ :=
    Measurement.exists_overlap_first p₀.exactPairing p₀.unitPair'_isometry
  refine ⟨τ, hτ, fun p R => ?_⟩
  obtain ⟨g, hg, hgw⟩ := exists_isometry_unitPair' p₀ p
  rw [hgw, Measurement.overlap_whiskerRight hg]
  exact hov R

/-- **The overlaps of the three pairs.** The pairs in front of the two other anyons and between them
overlap by `1/d`; moving the `a` of the second one behind the last anyon gives the half twist in the
overlap with the first, and the scalar `τ` in that with the second. -/
theorem pairInRow_overlaps (p : UnitaryDual a) {τ : ℂ}
    (hτ : ∀ R : C, pairFirst p.unitPair' (a ⊗ R) ≫ p.dual ◁ atFirst (β_ a a).inv R ≫
      dagger (pairFirst p.unitPair' (a ⊗ R)) = starRingEnd ℂ τ • 𝟙 (a ⊗ R)) :
    pairInRow p 0 ≫ dagger (pairInRow p 2) = ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 _ ∧
      pairInRow p 0 ≫ dagger (pairInRow p 3) = ((p.dim⁻¹ : ℝ) : ℂ) • exchange a true ∧
        pairInRow p 3 ≫ dagger (pairInRow p 2) = starRingEnd ℂ τ • 𝟙 _ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨v0, v2, v3⟩ := pairInRow_values p
  let F₀ := pairFirst p.unitPair (a ⊗ (a ⊗ 𝟙_ C))
  let F₂ := a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)
  let S := a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C)
  have h02 : F₀ ≫ dagger F₂ = ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 (a ⊗ (a ⊗ 𝟙_ C)) :=
    frontPair_comp_dagger_middlePair p
  have hS : dagger S = a ◁ p.dual ◁ atFirst (β_ a a).hom (𝟙_ C) := by
    simp only [S]
    rw [IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerLeft,
      Measurement.dagger_atFirst, IsUnitaryBraidedFusion.dagger_braiding_inv]
  have h03 : F₀ ≫ dagger (F₂ ≫ S) =
      ((p.dim⁻¹ : ℝ) : ℂ) • atFirst (β_ a a).hom (𝟙_ C) := by
    rw [dagger_comp, hS, ← Category.assoc]
    simp only [F₀]
    rw [← Measurement.pairFirst_naturality, Category.assoc, h02, Linear.comp_smul, Category.comp_id]
  have h32 : (F₂ ≫ S) ≫ dagger F₂ = starRingEnd ℂ τ • 𝟙 (a ⊗ (a ⊗ 𝟙_ C)) := by
    simp only [F₂, S]
    rw [IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, Category.assoc, hτ, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id]
  refine ⟨?_, ?_, ?_⟩
  · rw [v0, v2]; exact h02
  · rw [v0, v3, (exchange_values a).1]; exact h03
  · rw [v2, v3]; exact h32

/-- The creation of the pair in the row is an isometry. -/
theorem pairInRow_isometry (p : UnitaryDual a) (j : Fin 4) :
    pairInRow p j ≫ dagger (pairInRow p j) = 𝟙 _ := by
  obtain ⟨v0, v2, v3⟩ := pairInRow_values p
  have h2 : (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)) ≫
      dagger (a ◁ pairFirst p.unitPair' (a ⊗ 𝟙_ C)) = 𝟙 _ :=
    Measurement.whiskerLeft_comp_dagger (Measurement.pairFirst_comp_dagger p.unitPair'_isometry _)
  have hS : (a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C)) ≫
      dagger (a ◁ p.dual ◁ atFirst (β_ a a).inv (𝟙_ C)) = 𝟙 _ :=
    Measurement.whiskerLeft_comp_dagger (Measurement.whiskerLeft_comp_dagger
      (Measurement.atFirst_comp_dagger
        (by rw [IsUnitaryBraidedFusion.dagger_braiding_inv, Iso.inv_hom_id]) _))
  fin_cases j
  · exact v0 ▸ Measurement.pairFirst_comp_dagger p.unitPair_isometry _
  · exact v2 ▸ h2
  · exact v2 ▸ h2
  · exact v3 ▸ isometry_comp h2 hS

/-- The pair is in the vacuum of its segment. -/
theorem pairInRow_comp_segmentProj (p : UnitaryDual a) {j : Fin 4} (hj : j ≠ 1) :
    pairInRow p j ≫ segmentProj (SimpleClass.unit ℂ C) (rowCharges p) 1 j = pairInRow p j := by
  rw [segmentProj_eq p hj, ← Category.assoc, pairInRow_isometry, Category.id_comp]

/-- The places of the segments measured for the half twist (`ε = true`) or for its inverse, when the
pair has the places `1` and `k`. For `k = 2` these are the source's `12`, `24`, `23` and `24`, `12`,
`23`. -/
def placesFor (ε : Bool) (k : Fin 4) : List (Fin 4) :=
  if ε then (if k = 0 then [3, 2, 0] else if k = 3 then [2, 0, 3] else [0, 3, 2])
  else if k = 0 then [2, 3, 0] else if k = 3 then [0, 2, 3] else [3, 0, 2]

/-- Three vacuum projections, first onto the two computational places and last onto the pair,
give a multiple of the half twist or of its inverse, with a scalar that depends neither on the
unitary dual nor on the place of the pair. -/
theorem exists_pairInRow_cycle (a : C) [Simple a] (ε : Bool) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p : UnitaryDual a, ∀ k : Fin 4, k ≠ 1 → ∀ x y : Fin 4,
      placesFor ε k = [x, y, k] →
      pairInRow p k ≫ (dagger (pairInRow p x) ≫ pairInRow p x) ≫
          (dagger (pairInRow p y) ≫ pairInRow p y) ≫ dagger (pairInRow p k) ≫ pairInRow p k =
        μ • (exchange a ε ≫ pairInRow p k) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨τ, hτ, hov⟩ := exists_overlap_scalar a
  have hd : ∀ p : UnitaryDual a, ((p.dim⁻¹ : ℝ) : ℂ) = (((FPdim a)⁻¹ : ℝ) : ℂ) := fun p => by
    rw [p.dim_eq_fpDim]
  set r : ℂ := (((FPdim a)⁻¹ : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    obtain ⟨p⟩ := nonempty_unitaryDual a
    rw [← hd p, Complex.ofReal_ne_zero]
    exact inv_ne_zero p.dim_pos.ne'
  have hc : starRingEnd ℂ τ ≠ 0 := fun h => hτ ((map_eq_zero (starRingEnd ℂ)).1 h)
  have hdag : dagger (exchange a true) = exchange a false := dagger_braidMor _ _ _ _ _
  refine ⟨r * r * if ε then starRingEnd ℂ τ else τ, mul_ne_zero (mul_ne_zero hr0 hr0)
    (by cases ε <;> simp [hτ, hc]), fun p k hk x y hxy => ?_⟩
  obtain ⟨m02, m03, m32⟩ := pairInRow_overlaps p (hov p)
  rw [hd p] at m02 m03
  have m20 : pairInRow p 2 ≫ dagger (pairInRow p 0) = r • 𝟙 _ := by
    have h := congrArg dagger m02
    rwa [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_ofReal] at h
  have m30 : pairInRow p 3 ≫ dagger (pairInRow p 0) = r • exchange a false := by
    have h := congrArg dagger m03
    rwa [dagger_comp, dagger_dagger, dagger_smul, hdag, Complex.conj_ofReal] at h
  have m23 : pairInRow p 2 ≫ dagger (pairInRow p 3) = τ • 𝟙 _ := by
    have h := congrArg dagger m32
    rwa [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_conj] at h
  have key : ∀ {u v w : chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (rowCharges p)}
      {M₁ M₂ M₃ N : chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (fun _ : Fin 2 => a)} {μ : ℂ},
      u ≫ dagger v = M₁ → v ≫ dagger w = M₂ → w ≫ dagger u = M₃ → M₁ ≫ M₂ ≫ M₃ = μ • N →
      u ≫ (dagger v ≫ v) ≫ (dagger w ≫ w) ≫ dagger u ≫ u = μ • (N ≫ u) := by
    intro u v w M₁ M₂ M₃ N μ h₁ h₂ h₃ h
    rw [comp_three_projections h₁ h₂ h₃, h, Linear.smul_comp]
  cases ε <;> fin_cases k <;> first
    | exact absurd rfl hk
    | (simp only [placesFor, Fin.isValue, Fin.reduceEq, Fin.reduceFinMk, ↓reduceIte,
        Bool.false_eq_true, List.cons.injEq, and_true] at hxy
       obtain ⟨rfl, rfl⟩ := hxy)
  · refine key m02 m23 m30 ?_
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Bool.false_eq_true, if_false]
    module
  · refine key m23 m30 m02 ?_
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id,
      Bool.false_eq_true, if_false]
    module
  · refine key m30 m02 m23 ?_
    simp only [Linear.comp_smul, Category.comp_id, Bool.false_eq_true, if_false]
    module
  · refine key m03 m32 m20 ?_
    simp only [Linear.comp_smul, Category.comp_id, if_true]
    module
  · refine key m20 m03 m32 ?_
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id, if_true]
    module
  · refine key m32 m20 m03 ?_
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, if_true]
    module

end Anyon

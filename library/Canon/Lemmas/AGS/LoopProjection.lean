import Canon.Lemmas.Pivotal.NormalizedLoop
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Loops in a modular category and the projection on the invariant part

The loops coloured by simple objects act on every object by scalars on its simple summands.
They multiply by the fusion rules, and the loop coloured by the combination `D⁻² ∑ d(a) a`
is the projection on the summands isomorphic to the unit object.

## Main results

* `AGS.loop_comp_loop`: the fusion rules.
* `AGS.exists_loopProjection`: the properties of the projection.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

universe w v u

namespace AGS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The loop coloured `a` around `W`, closed by the twist `θ`. -/
abbrev loopAround (θ : 𝟭 C ≅ 𝟭 C) (a W : C) : W ⟶ W :=
  @Pivotal.encircle C _ _ _ a (aᘁ : C) _ (twistedPairing θ a) W

variable [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- A simple object has only scalar endomorphisms. -/
theorem exists_eq_smul_id (a : SimpleClass C) (f : a.out ⟶ a.out) :
    ∃ c : k, f = c • 𝟙 a.out :=
  (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k a.out) f).imp fun _ h => h.symm

/-- A loop around a simple object is the scalar `s_{x,a} / d(x)`. -/
theorem loopAround_simple (hθ : IsTwist θ) (x a : SimpleClass C) :
    loopAround θ a.out x.out =
      (sMatrix k θ x a / ribbonScalarDim k θ x.out) • 𝟙 x.out := by
  obtain ⟨m, hm⟩ := exists_eq_smul_id (k := k) x (loopAround θ a.out x.out)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have h : sMatrix k θ x a = m * ribbonScalarDim k θ x.out := by
    simp only [loopAround] at hm
    rw [sMatrix, sPairing_eq_ribbonTrace_encircle hθ, hm, ribbonTrace_smul,
      endScalar_smul hunit]
    rfl
  rw [hm, h, mul_div_assoc, div_self (ribbonScalarDim_ne_zero k θ x.out), mul_one]

/-- A loop acts on the simple summands of an object by scalars. -/
theorem loopAround_eq_sum (hθ : IsTwist θ) {W : C}
    (D : Decomposition (fun a : SimpleClass C => a.out) W) (a : SimpleClass C) :
    loopAround θ a.out W = ∑ j, (sMatrix k θ (D.idx j) a / ribbonScalarDim k θ (D.idx j).out) •
      (D.π j ≫ D.ι j) :=
  @Pivotal.encircle_eq_sum_smul_of_decomposition k _ C _ _ _ _ _ a.out (a.outᘁ : C) _
    (twistedPairing θ a.out) _ _ _ D _ fun j => loopAround_simple hθ (D.idx j) a

omit [IsAlgClosed k] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] [MonoidalLinear k C] [IsFusion k C] in
/-- Combinations of the projections on distinct summands multiply termwise. -/
theorem sum_smul_comp_sum_smul {I : Type*} {S : I → C} {W : C} (D : Decomposition S W)
    (c c' : Fin D.n → k) :
    (∑ j, c j • (D.π j ≫ D.ι j)) ≫ (∑ j, c' j • (D.π j ≫ D.ι j)) =
      ∑ j, (c j * c' j) • (D.π j ≫ D.ι j) := by
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, ← Category.assoc (D.ι j),
      D.ι_π, Category.id_comp]
  · intro j' _ hj
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc (D.ι j),
      D.ι_π_ne j j' (Ne.symm hj), Limits.zero_comp, Limits.comp_zero, smul_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

variable [Fintype (SimpleClass C)]

/-- **The loops multiply by the fusion rules.** -/
theorem loop_comp_loop (hθ : IsTwist θ) (a b : SimpleClass C) (W : C) :
    loopAround θ b.out W ≫ loopAround θ a.out W =
      ∑ c : SimpleClass C, (fusionCoeff k a.out b.out c.out : k) • loopAround θ c.out W := by
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) W
  simp only [loopAround_eq_sum (k := k) hθ D, sum_smul_comp_sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hd := ribbonScalarDim_ne_zero k θ (D.idx j).out
  have h := sMatrix_mul_sMatrix k θ hθ (D.idx j) a b
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  field_simp
  linear_combination h

/-- The loop of the Kirby colour, normalised. -/
noncomputable abbrev loopProjection (k : Type w) [Field k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C) (W : C) :
    W ⟶ W :=
  (premodularDim k θ)⁻¹ •
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out • loopAround θ a.out W

/-- The projection is the sum of the projections on the summands of the unit class. -/
theorem loopProjection_eq_sum (h : IsModular k θ) [DecidableEq (SimpleClass C)] {W : C}
    (D : Decomposition (fun a : SimpleClass C => a.out) W) :
    loopProjection k θ W =
      ∑ j, (if D.idx j = SimpleClass.unit k C then (1 : k) else 0) • (D.π j ≫ D.ι j) := by
  simp only [loopProjection, loopAround_eq_sum (k := k) h.1.2.1 D, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hk := h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k) (D.idx j)
  have hne : premodularDim k θ ≠ 0 :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp h).1
  simp only [div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_assoc (premodularDim k θ)⁻¹, ← Finset.mul_sum,
    sMatrix_symm k θ (D.idx j), hk]
  split_ifs with hj
  · simp [hj, ribbonScalarDim_unit_out k θ h.1.2.1, hne]
  · simp

/-- **The projection on the invariant part.** It is natural, the loop coloured `a` acts on it by
`d(a)`, it fixes the maps out of the unit object, and it is a combination of maps through
the unit object. -/
theorem exists_loopProjection (h : IsModular k θ) (W : C) :
    (∀ T : W ⟶ W, T ≫ loopProjection k θ W = loopProjection k θ W ≫ T) ∧
    (∀ a : SimpleClass C, loopProjection k θ W ≫ loopAround θ a.out W =
      ribbonScalarDim k θ a.out • loopProjection k θ W) ∧
    loopProjection k θ W ≫ loopProjection k θ W = loopProjection k θ W ∧
    (∀ f : 𝟙_ C ⟶ W, f ≫ loopProjection k θ W = f) ∧
    ∃ (n : ℕ) (p : Fin n → (W ⟶ 𝟙_ C)) (q : Fin n → (𝟙_ C ⟶ W)),
      loopProjection k θ W = ∑ i, p i ≫ q i := by
  classical
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) W
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  refine ⟨fun T => ?_, fun a => ?_, ?_, fun f => ?_, ?_⟩
  · simp only [loopProjection, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
      Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [@Pivotal.encircle_naturality C _ _ _ a.out (a.outᘁ : C) _ (twistedPairing θ a.out) W W T]
  · rw [loopProjection_eq_sum h D, loopAround_eq_sum (k := k) h.1.2.1 D, sum_smul_comp_sum_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    split_ifs with hj
    · rw [hj, sMatrix_unit_left, ribbonScalarDim_unit_out k θ h.1.2.1]
      simp
    · simp
  · rw [loopProjection_eq_sum h D, sum_smul_comp_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · rw [loopProjection_eq_sum h D, Preadditive.comp_sum]
    conv_rhs => rw [← D.comp_total f]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [one_smul, Category.assoc]
    · have hz : f ≫ D.π j = 0 := by
        rw [← cancel_epi e.hom, Limits.comp_zero]
        exact SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hj) _
      rw [zero_smul, Limits.comp_zero, hz, Limits.zero_comp]
  · refine ⟨D.n, fun j => if hj : D.idx j = SimpleClass.unit k C then
        D.π j ≫ eqToHom (congrArg SimpleClass.out hj) ≫ e.hom else 0,
      fun j => if hj : D.idx j = SimpleClass.unit k C then
        e.inv ≫ eqToHom (congrArg SimpleClass.out hj.symm) ≫ D.ι j else 0, ?_⟩
    rw [loopProjection_eq_sum h D]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · simp [hj]
    · simp [hj]

end AGS

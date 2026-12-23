/-
From a representation of `SL(2, F)` and translations to a representation of similitudes.
-/
import Canon.Lemmas.ComplementaryLemmas.Weil.Generators
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Weil representation on similitudes

Let `r` be a representation of `SL(2, F)` on a space `V` on which a group `H` with a norm
`ν : H → Fˣ` acts by `ρ`, so that `ρ h` carries `r g` to `r (d g d⁻¹)` for `d = diag(ν h, 1)`.  With
a representation `Ω` of `H` on `U` and a character `c` of `H`, the operator
`c h (ρ h ⊗ Ω h) (r (d⁻¹ g) ⊗ 1)` belongs to the pair of `g ∈ GL(2, F)` and `h ∈ H` with
`det g = ν h`.  These operators multiply as the pairs do.  On the vectors that are fixed by all
`ρ h ⊗ Ω h` with `ν h = 1` they depend on `g` alone, so that they make these vectors a
representation of the matrices whose determinant is a norm.

## Main definitions

* `ComplementaryLemmas.Weil.conjDiag a`: conjugation of `SL(2, F)` by `diag(a, 1)`.
* `ComplementaryLemmas.Weil.specialPart g`: the matrix `diag(det g, 1)⁻¹ g`.
* `ComplementaryLemmas.Weil.pairOperator r ρ Ω c h g`: the operator of the pair of `g` and `h`.

## Main results

* `ComplementaryLemmas.Weil.commutation_of_generators`: the assumption on `r` and `ρ` needs to be checked
  for the generators of `SL(2, F)` alone.
* `ComplementaryLemmas.Weil.pairOperator_mul`: the operators multiply as the pairs do.
* `ComplementaryLemmas.Weil.pairOperator_apply_eq`: independence of `h` on the fixed vectors.
* `ComplementaryLemmas.Weil.pairOperator_mem`: the operators keep the fixed vectors.
* `ComplementaryLemmas.Weil.existsUnique_representation`: the representation on the fixed vectors.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace ComplementaryLemmas.Weil

variable {F : Type*} [Field F]

/-- Conjugation of `SL(2, F)` by `diag(a, 1)`. -/
def conjDiag (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![g 0 0, a * g 0 1; (a⁻¹ : Fˣ) * g 1 0, g 1 1], by
    have h : (g : Matrix (Fin 2) (Fin 2) F).det = 1 := g.2
    rw [det_fin_two] at h
    rw [det_fin_two_of]
    linear_combination h - (g 0 1 * g 1 0) * a.mul_inv⟩

theorem conjDiag_conjDiag_inv (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    conjDiag a (conjDiag a⁻¹ g) = g := by
  refine Subtype.ext ((congrArg₂ (fun x y => !![g 0 0, x; y, g 1 1]) ?_ ?_).trans
    (eta_fin_two _).symm)
  · exact a.mul_inv_cancel_left (g 0 1)
  · exact (congrArg (((a⁻¹ : Fˣ) : F) * ·) (congrArg (· * g 1 0) (congrArg Units.val
      (inv_inv a)))).trans (a.inv_mul_cancel_left (g 1 0))

theorem conjDiag_mul (a : Fˣ) (g g' : SpecialLinearGroup (Fin 2) F) :
    conjDiag a (g * g') = conjDiag a g * conjDiag a g' := by
  refine SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [conjDiag, Fin.zero_eta, Fin.mk_one, SpecialLinearGroup.coe_mul, mul_apply,
      Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Units.val_inv_eq_inv_val] <;>
    field_simp

/-- The matrix `diag(det g, 1)⁻¹ g` of determinant one. -/
def specialPart (g : GL (Fin 2) F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![((GeneralLinearGroup.det g)⁻¹ : Fˣ) * g 0 0, ((GeneralLinearGroup.det g)⁻¹ : Fˣ) * g 0 1;
    g 1 0, g 1 1], by
    have h : (GeneralLinearGroup.det g : F) = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
      rw [GeneralLinearGroup.val_det_apply, det_fin_two]
    rw [det_fin_two_of]
    linear_combination (GeneralLinearGroup.det g).inv_mul -
      ((GeneralLinearGroup.det g)⁻¹ : Fˣ) * h⟩

theorem specialPart_one : specialPart (1 : GL (Fin 2) F) = 1 := by
  refine Subtype.ext (Eq.trans ?_ (eta_fin_two _).symm)
  simp [specialPart]

/-- The parts of determinant one multiply with a conjugation in between. -/
theorem specialPart_mul (g g' : GL (Fin 2) F) :
    specialPart (g * g') =
      conjDiag (GeneralLinearGroup.det g')⁻¹ (specialPart g) * specialPart g' := by
  have h : (g' : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := (GeneralLinearGroup.det g').ne_zero
  refine SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [specialPart, conjDiag, Fin.zero_eta, Fin.mk_one, map_mul, Units.val_mul, mul_inv,
      mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, inv_inv, GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val] <;>
    field_simp

variable {k H V U : Type*} [CommRing k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup U]
  [Module k U] (r : Representation k (SpecialLinearGroup (Fin 2) F) V) (ρ : Representation k H V)
  (Ω : Representation k H U) (c : H →* kˣ)

/-- The operator of the pair of `g` and `h`, to be used where `det g` is the norm of `h`. -/
def pairOperator (h : H) (g : GL (Fin 2) F) : Module.End k (V ⊗[k] U) :=
  (c h : k) • (TensorProduct.map (ρ h) (Ω h) ∘ₗ TensorProduct.map (r (specialPart g)) LinearMap.id)

variable {r ρ Ω c} {ν : H →* Fˣ}

/-- The action of `H` carries `r g` to the operator of the conjugate by `diag(ν h, 1)` if it does so
for the generators of `SL(2, F)`. -/
theorem commutation_of_generators
    (hu : ∀ h x, ρ h * r (upper x) = r (upper (ν h * x)) * ρ h)
    (ht : ∀ h a, ρ h * r (torus a) = r (torus a) * ρ h)
    (hw : ∀ h, ρ h * r (weyl F) = r (torus (ν h)) * r (weyl F) * ρ h) (h : H) (g) :
    ρ h * r g = r (conjDiag (ν h) g) * ρ h := by
  induction g using generator_induction with
  | hu x =>
    rw [hu]
    congr 2
    refine SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [upper, conjDiag]
  | ht a =>
    rw [ht]
    congr 2
    refine SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [torus, conjDiag]
  | hw =>
    rw [hw, ← map_mul]
    congr 2
    refine SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [weyl, torus, conjDiag]
  | hm g g' e e' => rw [map_mul, ← mul_assoc, e, mul_assoc, e', ← mul_assoc, ← map_mul, conjDiag_mul]

/-- **The operators of pairs multiply as the pairs do**, if the action of `H` carries `r g` to the
operator of the conjugate by `diag(ν h, 1)`. -/
theorem pairOperator_mul (hr : ∀ h g, ρ h * r g = r (conjDiag (ν h) g) * ρ h) (h : H) {h' : H}
    (g : GL (Fin 2) F) {g' : GL (Fin 2) F} (hg' : GeneralLinearGroup.det g' = ν h') :
    pairOperator r ρ Ω c (h * h') (g * g') =
      pairOperator r ρ Ω c h g * pairOperator r ρ Ω c h' g' := by
  have key : ρ h' * r (conjDiag (GeneralLinearGroup.det g')⁻¹ (specialPart g)) =
      r (specialPart g) * ρ h' := by
    rw [hr, hg', conjDiag_conjDiag_inv]
  have key' := fun w => LinearMap.congr_fun key w
  simp only [Module.End.mul_apply] at key'
  refine TensorProduct.ext' fun v u => ?_
  simp only [pairOperator, specialPart_mul, map_mul, Units.val_mul, LinearMap.smul_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, Module.End.mul_apply, key',
    map_smul, smul_smul, mul_comm (c h' : k)]

variable (ρ Ω ν) in
/-- The vectors of `V ⊗ U` that all `ρ h ⊗ Ω h` with `h` of norm one fix. -/
def normOneVectors : Submodule k (V ⊗[k] U) where
  carrier := {Φ | ∀ h ∈ ν.ker, TensorProduct.map (ρ h) (Ω h) Φ = Φ}
  zero_mem' _ _ := map_zero _
  add_mem' hΦ hΨ h hh := by rw [map_add, hΦ h hh, hΨ h hh]
  smul_mem' a _ hΦ h hh := by rw [map_smul, hΦ h hh]

theorem pairOperator_one {h : H} (hc : c h = 1) :
    pairOperator r ρ Ω c h 1 = TensorProduct.map (ρ h) (Ω h) := by
  rw [pairOperator, hc, Units.val_one, one_smul, specialPart_one, map_one]
  exact (congrArg _ TensorProduct.map_id).trans (LinearMap.comp_id _)

/-- **On the fixed vectors the operator depends on the matrix alone.** -/
theorem pairOperator_apply_eq (hr : ∀ h g, ρ h * r g = r (conjDiag (ν h) g) * ρ h)
    (hc : ∀ h ∈ ν.ker, c h = 1) {h h' : H} (hh : ν h = ν h') (g : GL (Fin 2) F) {Φ : V ⊗[k] U}
    (hΦ : Φ ∈ normOneVectors ρ Ω ν) :
    pairOperator r ρ Ω c h g Φ = pairOperator r ρ Ω c h' g Φ := by
  have hk : h⁻¹ * h' ∈ ν.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hh, inv_mul_cancel]
  have := LinearMap.congr_fun (pairOperator_mul (Ω := Ω) (c := c) hr h g
    (h' := h⁻¹ * h') (g' := 1) ((map_one _).trans (MonoidHom.mem_ker.1 hk).symm)) Φ
  rw [mul_inv_cancel_left, mul_one, Module.End.mul_apply, pairOperator_one (hc _ hk),
    hΦ _ hk] at this
  exact this.symm

/-- **The operators keep the fixed vectors.** -/
theorem pairOperator_mem (hr : ∀ h g, ρ h * r g = r (conjDiag (ν h) g) * ρ h)
    (hc : ∀ h ∈ ν.ker, c h = 1) {h : H} {g : GL (Fin 2) F}
    (hg : GeneralLinearGroup.det g = ν h) {Φ : V ⊗[k] U} (hΦ : Φ ∈ normOneVectors ρ Ω ν) :
    pairOperator r ρ Ω c h g Φ ∈ normOneVectors ρ Ω ν := fun l hl => by
  have := LinearMap.congr_fun (pairOperator_mul (Ω := Ω) (c := c) hr l 1 hg) Φ
  rw [one_mul, Module.End.mul_apply, pairOperator_one (hc _ hl)] at this
  rw [← this]
  exact pairOperator_apply_eq hr hc (by rw [map_mul, MonoidHom.mem_ker.1 hl, one_mul]) g hΦ

/-- **The representation of the matrices whose determinant is a norm** on the fixed vectors. -/
theorem existsUnique_representation (hr : ∀ h g, ρ h * r g = r (conjDiag (ν h) g) * ρ h)
    (hc : ∀ h ∈ ν.ker, c h = 1) :
    ∃! R : Representation k (ν.range.comap (GeneralLinearGroup.det (n := Fin 2) (R := F)))
      (normOneVectors ρ Ω ν), ∀ (h : H) g, GeneralLinearGroup.det g.1 = ν h →
        ∀ Φ, (R g Φ : V ⊗[k] U) = pairOperator r ρ Ω c h g.1 Φ := by
  choose f hf using fun g : ν.range.comap (GeneralLinearGroup.det (n := Fin 2) (R := F)) => g.2
  refine ⟨⟨⟨fun g => (pairOperator r ρ Ω c (f g) g.1).restrict fun Φ hΦ =>
    pairOperator_mem hr hc (hf g).symm hΦ, ?_⟩, fun g g' => ?_⟩, fun h g hg Φ => ?_, fun R hR => ?_⟩
  · refine LinearMap.ext fun Φ => Subtype.ext ?_
    change pairOperator r ρ Ω c (f 1) 1 Φ = Φ
    rw [pairOperator_apply_eq hr hc (h' := 1) (by rw [hf, map_one]; exact map_one _) 1 Φ.2,
      pairOperator_one (map_one _), map_one, map_one]
    exact LinearMap.congr_fun TensorProduct.map_id _
  · refine LinearMap.ext fun Φ => Subtype.ext ?_
    change pairOperator r ρ Ω c (f (g * g')) (g.1 * g'.1) Φ =
      pairOperator r ρ Ω c (f g) g.1 (pairOperator r ρ Ω c (f g') g'.1 Φ)
    rw [← Module.End.mul_apply, ← pairOperator_mul hr _ _ (hf g').symm]
    exact pairOperator_apply_eq hr hc (by rw [hf, map_mul, hf, hf]; exact map_mul _ _ _) _ Φ.2
  · exact pairOperator_apply_eq hr hc ((hf g).trans hg) g.1 Φ.2
  · refine MonoidHom.ext fun g => LinearMap.ext fun Φ => Subtype.ext ?_
    exact hR (f g) g (hf g).symm Φ

end ComplementaryLemmas.Weil

end

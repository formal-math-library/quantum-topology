/-
Equivariant derivations of torsor algebras.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Canon.Lemmas.AffineGroup.TorsorLifting.Thickening
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Equivariant derivations of torsor algebras

Over an affine base a connection in a coordinate is an equivariant derivation of the algebra of
the torsor over the coordinate derivation of the base. For a smooth group with a normalised
integral one exists over every derivation of the base, and the derivations over one derivation
form a torsor under the adjoint forms: they correspond to maps of the torsor to its trivial
deformation over the dual numbers.

## Main results

* `HopfAlgebra.AffineTorsor.exists_equivariant_derivation`: existence.
* `HopfAlgebra.AffineTorsor.exists_derivation_add_form`: a form can be added.
* `HopfAlgebra.AffineTorsor.existsUnique_form_sub`: two differ by exactly one form.
-/

noncomputable section

open TensorProduct TrivSqZeroExt RightComodule RightComodule.IsAlgebraCoaction

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  (T : AffineTorsor k H B)

/-- The trivial deformation of a torsor over the dual numbers. -/
def dualTarget : AffineTorsor k H (DualNumber B) :=
  T.baseChange (inlAlgHom k B B)

/-- The map of a torsor to its trivial deformation. -/
def dualHom : Hom (inlAlgHom k B B) T T.dualTarget :=
  T.baseChangeHom _

/-- The retraction of the trivial deformation. -/
def dualRetract : Hom (fstHom k B B) T.dualTarget T :=
  (T.dualHom.existsUnique_extend (χ := fstHom k B B) (χ' := AlgHom.id k B)
    (fun b ↦ (fst_inl B b).symm) (Hom.id T)).exists.choose

/-- The retraction is one. -/
theorem dualRetract_dualHom (a : T.A) : T.dualRetract.toAlgHom (T.dualHom.toAlgHom a) = a :=
  DFunLike.congr_fun (T.dualHom.existsUnique_extend (χ := fstHom k B B) (χ' := AlgHom.id k B)
    (fun b ↦ (fst_inl B b).symm) (Hom.id T)).exists.choose_spec a

/-- The coefficient of `ε` on the base, as a map linear over it. -/
theorem snd_inl_mul (y : B) (x : DualNumber B) :
    ((sndHom B B).restrictScalars k) (inlAlgHom k B B y * x) =
      y * ((sndHom B B).restrictScalars k) x := by
  simp [TrivSqZeroExt.snd_mul]

/-- The coefficient of `ε`. -/
def dualPart : T.dualTarget.A →ₗ[k] T.A :=
  (T.dualHom.exists_component _ (snd_inl_mul (k := k))).choose

/-- Its value on the generators. -/
theorem dualPart_mul (x : DualNumber B) (a : T.A) :
    T.dualPart (algebraMap _ T.dualTarget.A x * T.dualHom.toAlgHom a) =
      algebraMap B T.A x.snd * a :=
  (T.dualHom.exists_component _ (snd_inl_mul (k := k))).choose_spec.1 x a

/-- It is equivariant. -/
theorem coact_dualPart (z : T.dualTarget.A) :
    T.coaction.coact (T.dualPart z) = T.dualPart.rTensor H (T.dualTarget.coaction.coact z) :=
  (T.dualHom.exists_component _ (snd_inl_mul (k := k))).choose_spec.2 z

/-- An element is its value at `ε = 0` and its coefficient of `ε`. -/
theorem dual_decomp (z : T.dualTarget.A) :
    z = T.dualHom.toAlgHom (T.dualRetract.toAlgHom z) +
      algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * T.dualHom.toAlgHom (T.dualPart z) := by
  induction z using T.dualHom.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add]
    rw [add_add_add_comm, ← hx, ← hy]
  | mul x a =>
    rw [T.dualPart_mul, map_mul T.dualRetract.toAlgHom, T.dualRetract_dualHom,
      T.dualRetract.map_algebraMap, map_mul T.dualHom.toAlgHom, map_mul T.dualHom.toAlgHom,
      T.dualHom.map_algebraMap, T.dualHom.map_algebraMap, ← mul_assoc, ← add_mul, ← map_mul,
      ← map_add]
    congr 2
    ext <;> simp [TrivSqZeroExt.snd_mul]

/-- The coefficient of `ε` of an element constant in `ε`. -/
theorem dualPart_dualHom (a : T.A) : T.dualPart (T.dualHom.toAlgHom a) = 0 := by
  simpa using T.dualPart_mul 1 a

/-- The coefficient of `ε` of a multiple of `ε`. -/
theorem dualPart_eps_mul (a : T.A) :
    T.dualPart (algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * T.dualHom.toAlgHom a) = a := by
  simpa using T.dualPart_mul (inr 1 : DualNumber B) a

variable {T}

/-- A lift of the identity to the trivial deformation over `b ↦ b + d b ε` is given by an
equivariant derivation over `d`. -/
theorem exists_derivation_of_dualHom {d : B → B} {v : B →ₐ[k] DualNumber B}
    (hv : ∀ b, v b = inl b + inr (d b)) (f : Hom v T T.dualTarget)
    (hf : ∀ a, T.dualRetract.toAlgHom (f.toAlgHom a) = a) :
    ∃ δ : Derivation k T.A T.A, T.coaction.IsEquivariant T.coaction δ.toLinearMap ∧
      (∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b)) ∧
      ∀ a, δ a = T.dualPart (f.toAlgHom a) := by
  have key : ∀ a, f.toAlgHom a = T.dualHom.toAlgHom a +
      algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * T.dualHom.toAlgHom (T.dualPart (f.toAlgHom a)) :=
    fun a ↦ (T.dual_decomp _).trans (by rw [hf])
  have hε : algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) *
      algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) = 0 := by
    rw [← map_mul, inr_mul_inr, map_zero]
  refine ⟨Derivation.mk' (T.dualPart ∘ₗ f.toAlgHom.toLinearMap) fun a b ↦ ?_, ?_, fun b ↦ ?_,
    fun _ ↦ rfl⟩
  · show T.dualPart (f.toAlgHom (a * b)) = _
    have : f.toAlgHom (a * b) = T.dualHom.toAlgHom (a * b) +
        algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * T.dualHom.toAlgHom
          (a * T.dualPart (f.toAlgHom b) + b * T.dualPart (f.toAlgHom a)) := by
      rw [map_mul f.toAlgHom, map_add, map_mul, map_mul, map_mul]
      linear_combination (f.toAlgHom b) * key a +
        (T.dualHom.toAlgHom a + algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) *
          T.dualHom.toAlgHom (T.dualPart (f.toAlgHom a))) * key b +
        (T.dualHom.toAlgHom (T.dualPart (f.toAlgHom a)) *
          T.dualHom.toAlgHom (T.dualPart (f.toAlgHom b))) * hε
    rw [this, map_add, T.dualPart_dualHom, T.dualPart_eps_mul, zero_add]
    rfl
  · refine LinearMap.ext fun a ↦ ?_
    show (T.dualPart ∘ₗ f.toAlgHom.toLinearMap).rTensor H (T.coaction.coact a) =
      T.coaction.coact (T.dualPart (f.toAlgHom a))
    rw [LinearMap.rTensor_comp_apply, f.isEquivariant.apply, T.coact_dualPart]
    rfl
  · show T.dualPart (f.toAlgHom (algebraMap B T.A b)) = _
    rw [f.map_algebraMap, hv, ← mul_one (algebraMap _ T.dualTarget.A _), ← map_one T.dualHom.toAlgHom,
      T.dualPart_mul, mul_one, snd_add, snd_inl, snd_inr, zero_add]

/-- The map to the trivial deformation of an equivariant derivation. -/
theorem exists_dualHom_of_derivation {d : B → B} {v : B →ₐ[k] DualNumber B}
    (hv : ∀ b, v b = inl b + inr (d b)) (δ : Derivation k T.A T.A)
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap)
    (hd : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b)) :
    ∃ f : Hom v T T.dualTarget, ∀ a, f.toAlgHom a = T.dualHom.toAlgHom a +
      algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * T.dualHom.toAlgHom (δ a) := by
  have hε : algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) *
      algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) = 0 := by
    rw [← map_mul, inr_mul_inr, map_zero]
  let L : T.A →ₗ[k] T.dualTarget.A := T.dualHom.toAlgHom.toLinearMap +
    LinearMap.mulLeft k (algebraMap _ T.dualTarget.A (inr 1 : DualNumber B)) ∘ₗ
      T.dualHom.toAlgHom.toLinearMap ∘ₗ δ.toLinearMap
  refine ⟨⟨AlgHom.ofLinearMap L (by simp [L]) fun a b ↦ ?_, ?_, fun b ↦ ?_⟩, fun a ↦ rfl⟩
  · simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
      map_mul]
    linear_combination -(T.dualHom.toAlgHom (δ a) * T.dualHom.toAlgHom (δ b)) * hε
  · refine LinearMap.ext fun a ↦ ?_
    show L.rTensor H (T.coaction.coact a) = T.dualTarget.coaction.coact (L a)
    have h := (T.dualTarget.isAlgebraCoaction.isEquivariant_mulLeft
      (T.dualTarget.isTorsor.isInvariantOver (inr 1 : DualNumber B))).apply (T.dualHom.toAlgHom (δ a))
    simp only [L, LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.rTensor_comp_apply, map_add, AlgHom.toLinearMap_apply, Derivation.coeFn_coe]
    refine congrArg₂ (· + ·) (T.dualHom.isEquivariant.apply a) ?_
    refine Eq.trans ?_ h
    refine congrArg _ ?_
    refine Eq.trans ?_ (T.dualHom.isEquivariant.apply (δ a))
    exact congrArg _ (hδ.apply a)
  · show L (algebraMap B T.A b) = _
    simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, Derivation.coeFn_coe, hd, T.dualHom.map_algebraMap, hv, map_add,
      ← map_mul]
    congr 2
    ext <;> simp [TrivSqZeroExt.snd_mul]

variable (T)

/-- **An equivariant derivation exists over every derivation of the base.** -/
theorem exists_equivariant_derivation [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (d : Derivation k B B) :
    ∃ δ : Derivation k T.A T.A, T.coaction.IsEquivariant T.coaction δ.toLinearMap ∧
      ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b) := by
  let v : B →ₐ[k] DualNumber B :=
    AlgHom.ofLinearMap ((inlAlgHom k B B).toLinearMap +
      (inrHom B B).restrictScalars k ∘ₗ d.toLinearMap) (by ext <;> simp)
      fun a b ↦ by ext <;> simp [mul_comm]
  have hsq : RingHom.ker (fstHom k B B).toRingHom ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy
    rw [Ideal.mem_bot]
    ext
    · simp [show x.fst = 0 from hx]
    · simp [show x.fst = 0 from hx, show y.fst = 0 from hy, TrivSqZeroExt.snd_mul]
  obtain ⟨f, hf⟩ := Hom.exists_lift hμ T.dualRetract (fun b ↦ ⟨inl b, by simp⟩) hsq
    (χ := v) (χ₀ := AlgHom.id k B) (fun b ↦ by simp [v]) (Hom.id T)
  obtain ⟨δ, hδ, hd, -⟩ := exists_derivation_of_dualHom (d := d) (v := v) (fun b ↦ rfl) f hf
  exact ⟨δ, hδ, hd⟩

/-- The trivial deformation has a kernel of square zero. -/
theorem dualRetract_ker_sq : T.dualRetract.ker ^ 2 = ⊥ := by
  refine T.dualRetract.ker_sq_eq_bot (fun b ↦ ⟨inl b, by simp⟩) ?_
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [RingHom.mem_ker] at hx hy
  rw [Ideal.mem_bot]
  ext
  · simp [show x.fst = 0 from hx]
  · simp [show x.fst = 0 from hx, show y.fst = 0 from hy, TrivSqZeroExt.snd_mul]

/-- The form `ε η`. -/
def epsForm (η : adjointForms T.coaction ⊤) :
    adjointForms T.dualTarget.coaction T.dualRetract.ker :=
  T.dualHom.scaledForms (inr 1 : DualNumber B) (show T.dualRetract.toAlgHom _ = 0 by
    rw [T.dualRetract.map_algebraMap]; simp) η

variable {T}

/-- The coefficient of `ε` of a twist by `ε η`. -/
theorem dualPart_twist {v : B →ₐ[k] DualNumber B} (f : Hom v T T.dualTarget)
    (hf : ∀ a, T.dualRetract.toAlgHom (f.toAlgHom a) = a) (η : adjointForms T.coaction ⊤)
    (a : T.A) :
    T.dualPart ((f.twist T.dualRetract_ker_sq (T.epsForm η)).toAlgHom a) =
      T.dualPart (f.toAlgHom a) + formPairing η.1 (T.coaction.coact a) := by
  have hε : algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) *
      algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) = 0 := by
    rw [← map_mul, inr_mul_inr, map_zero]
  have hmul : ∀ a, algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) * f.toAlgHom a =
      algebraMap (DualNumber B) T.dualTarget.A (inr 1 : DualNumber B) * T.dualHom.toAlgHom a := fun a ↦ by
    rw [T.dual_decomp (f.toAlgHom a), hf]
    linear_combination T.dualHom.toAlgHom (T.dualPart (f.toAlgHom a)) * hε
  have key : ∀ z : T.A ⊗[k] H, Algebra.TensorProduct.lift f.toAlgHom
      (formPoint T.dualRetract_ker_sq (T.epsForm η)).ofConv (fun _ _ ↦ Commute.all _ _) z =
      f.toAlgHom (TensorProduct.rid k T.A ((Coalgebra.counit (R := k)).lTensor T.A z)) +
        algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * T.dualHom.toAlgHom (formPairing η.1 z) := fun z ↦ by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]; abel
    | tmul a h =>
      simp only [Algebra.TensorProduct.lift_tmul, formPoint_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, formPairing_tmul, map_mul, AlgHom.commutes, epsForm, Hom.scaledForms,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, Algebra.smul_def]
      linear_combination T.dualHom.toAlgHom (η.1 h) * hmul a
  have : (f.twist T.dualRetract_ker_sq (T.epsForm η)).toAlgHom a = f.toAlgHom a +
      algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) *
        T.dualHom.toAlgHom (formPairing η.1 (T.coaction.coact a)) := by
    refine (key (T.coaction.coact a)).trans ?_
    rw [T.coaction.rid_lTensor_counit_coact]
  rw [this, map_add, T.dualPart_eps_mul]

/-- **An adjoint form can be added to an equivariant derivation.** -/
theorem exists_derivation_add_form (δ : Derivation k T.A T.A)
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap) {d : Derivation k B B}
    (hd : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b))
    (η : adjointForms T.coaction ⊤) :
    ∃ δ' : Derivation k T.A T.A, T.coaction.IsEquivariant T.coaction δ'.toLinearMap ∧
      (∀ b, δ' (algebraMap B T.A b) = algebraMap B T.A (d b)) ∧
      ∀ a, δ' a = δ a + formPairing η.1 (T.coaction.coact a) := by
  let v : B →ₐ[k] DualNumber B :=
    AlgHom.ofLinearMap ((inlAlgHom k B B).toLinearMap +
      (inrHom B B).restrictScalars k ∘ₗ d.toLinearMap) (by ext <;> simp)
      fun a b ↦ by ext <;> simp [mul_comm]
  obtain ⟨f, hf⟩ := exists_dualHom_of_derivation (d := d) (v := v) (fun b ↦ rfl) δ hδ hd
  have hzero : ∀ y, T.dualRetract.toAlgHom (algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * y) = 0 :=
    fun y ↦ by rw [map_mul, T.dualRetract.map_algebraMap]; simp
  have hret : ∀ a, T.dualRetract.toAlgHom (f.toAlgHom a) = a := fun a ↦ by
    rw [hf, map_add, T.dualRetract_dualHom, hzero, add_zero]
  have hret' : ∀ a, T.dualRetract.toAlgHom
      ((f.twist T.dualRetract_ker_sq (T.epsForm η)).toAlgHom a) = a := fun a ↦ by
    have h := Hom.twist_apply_sub_mem T.dualRetract_ker_sq f (T.epsForm η) a
    rw [show (_ ∈ T.dualRetract.ker) = (T.dualRetract.toAlgHom _ = 0) from rfl, map_sub, hret,
      sub_eq_zero] at h
    exact h
  obtain ⟨δ', h₁, h₂, h₃⟩ := exists_derivation_of_dualHom (d := d) (v := v) (fun b ↦ rfl) _ hret'
  refine ⟨δ', h₁, h₂, fun a ↦ ?_⟩
  rw [h₃, dualPart_twist f hret, hf, map_add, T.dualPart_dualHom, T.dualPart_eps_mul, zero_add]

/-- **Two equivariant derivations over one derivation of the base differ by exactly one adjoint
form.** -/
theorem existsUnique_form_sub (δ δ' : Derivation k T.A T.A)
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap)
    (hδ' : T.coaction.IsEquivariant T.coaction δ'.toLinearMap) {d : Derivation k B B}
    (hd : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b))
    (hd' : ∀ b, δ' (algebraMap B T.A b) = algebraMap B T.A (d b)) :
    ∃! η : adjointForms T.coaction ⊤,
      ∀ a, δ' a = δ a + formPairing η.1 (T.coaction.coact a) := by
  classical
  let v : B →ₐ[k] DualNumber B :=
    AlgHom.ofLinearMap ((inlAlgHom k B B).toLinearMap +
      (inrHom B B).restrictScalars k ∘ₗ d.toLinearMap) (by ext <;> simp)
      fun a b ↦ by ext <;> simp [mul_comm]
  obtain ⟨f, hf⟩ := exists_dualHom_of_derivation (d := d) (v := v) (fun b ↦ rfl) δ hδ hd
  obtain ⟨g, hg⟩ := exists_dualHom_of_derivation (d := d) (v := v) (fun b ↦ rfl) δ' hδ' hd'
  have hzero : ∀ y, T.dualRetract.toAlgHom (algebraMap _ T.dualTarget.A (inr 1 : DualNumber B) * y) = 0 :=
    fun y ↦ by rw [map_mul, T.dualRetract.map_algebraMap]; simp
  have hret : ∀ a, T.dualRetract.toAlgHom (f.toAlgHom a) = a := fun a ↦ by
    rw [hf, map_add, T.dualRetract_dualHom, hzero, add_zero]
  obtain ⟨ξ, hξ, huniq⟩ := Hom.existsUnique_twist T.dualRetract_ker_sq f g fun a ↦ by
    show T.dualRetract.toAlgHom _ = 0
    rw [map_sub, hret, hg, map_add, T.dualRetract_dualHom, hzero, add_zero, sub_self]
  let ν : k →ₗ[k] DualNumber B := LinearMap.toSpanSingleton k _ (inr 1 : DualNumber B)
  have hν : ∀ m, fstHom k B B (ν m) = 0 := fun m ↦ by simp [ν]
  have hbij := Hom.bijective_splitForms (q := T.dualRetract) (ν := ν) (hν := hν) T.dualHom
    T.dualRetract_dualHom (Module.Basis.singleton (Fin 1) k)
    (fun _ ↦ (sndHom B B).restrictScalars k) (fun _ y x ↦ snd_inl_mul (k := k) y x)
    (fun i j ↦ by simp [ν, Subsingleton.elim i j]) fun x ↦ by ext <;> simp [ν]
  obtain ⟨t, ht⟩ := hbij.2 ξ
  obtain ⟨η, rfl⟩ : ∃ η, (1 : k) ⊗ₜ[k] η = t := ⟨TensorProduct.lid k _ t,
    (TensorProduct.lid_symm_apply _).symm.trans (LinearEquiv.symm_apply_apply _ _)⟩
  have heps : ∀ η', T.dualHom.splitForms T.dualRetract ν hν ((1 : k) ⊗ₜ[k] η') = T.epsForm η' :=
    fun η' ↦ Subtype.ext (LinearMap.ext fun h ↦ by simp [epsForm, Hom.scaledForms, ν])
  rw [heps] at ht
  refine ⟨η, fun a ↦ ?_, fun η' hη' ↦ ?_⟩
  · have := congrArg (fun e : Hom v T T.dualTarget ↦ T.dualPart (e.toAlgHom a)) hξ
    rw [← ht, dualPart_twist f hret, hf, hg] at this
    simp only [map_add, T.dualPart_dualHom, T.dualPart_eps_mul, zero_add] at this
    exact this.symm
  · have h' : f.twist T.dualRetract_ker_sq (T.epsForm η') = g := by
      refine Hom.ext (AlgHom.ext fun a ↦ ?_)
      have hr : T.dualRetract.toAlgHom
          ((f.twist T.dualRetract_ker_sq (T.epsForm η')).toAlgHom a) = a := by
        have h := Hom.twist_apply_sub_mem T.dualRetract_ker_sq f (T.epsForm η') a
        rw [show (_ ∈ T.dualRetract.ker) = (T.dualRetract.toAlgHom _ = 0) from rfl, map_sub, hret,
          sub_eq_zero] at h
        exact h
      refine ((T.dual_decomp _).trans ?_).trans (hg a).symm
      rw [hr, dualPart_twist f hret, hf]
      simp only [map_add, T.dualPart_dualHom, T.dualPart_eps_mul, map_zero, zero_add, hη' a]
    have h := (huniq _ h').trans ht.symm
    rw [← heps η', ← heps η] at h
    have := congrArg (TensorProduct.lid k _) (hbij.1 h)
    simpa using this

end HopfAlgebra.AffineTorsor

end

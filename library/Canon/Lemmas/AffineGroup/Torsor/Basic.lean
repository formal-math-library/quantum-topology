/-
Affine torsors as comodule algebras.
-/
import Canon.Lemmas.AffineGroup.Torsor.Action
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Affine torsors

Let `H` be a commutative Hopf algebra over `k` and `R → A` an algebra map of commutative
`k`-algebras, with a coaction of `H` on `A` fixing `R`.  Then `Spec A → Spec R` is a torsor under
`G = Spec H` when `A` is faithfully flat over `R` and the shear map `A ⊗[R] A → A ⊗ H`,
`a ⊗ b ↦ (a ⊗ 1) ρ(b)`, is bijective.

* `RightComodule.IsInvariantOver`, `RightComodule.IsAlgebraCoaction.IsTorsor`: the hypotheses.
* `RightComodule.IsAlgebraCoaction.IsTorsor.translation`: two points of a torsor over the same
  point of the base differ by exactly one element of the group.
* `RightComodule.IsAlgebraCoaction.IsTorsor.bijective_of_isEquivariant`: an equivariant map of
  torsors over the same base is an isomorphism.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace RightComodule

/-- The coaction fixes the image of the base ring. -/
def IsInvariantOver {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing A]
    [Algebra k A] (P : RightComodule k H A) (R : Type*) [CommRing R] [Algebra R A] : Prop :=
  ∀ r : R, algebraMap R A r ∈ P.invariants

namespace IsAlgebraCoaction

variable {k H R A A' T : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [CommRing A'] [Algebra k A'] [Algebra R A'] [IsScalarTower k R A']
  [CommRing T] [Algebra k T]
  {P : RightComodule k H A} {P' : RightComodule k H A'}

/-- The coaction as a map of algebras over a fixed ring. -/
def relAlgHom (hP : P.IsAlgebraCoaction) (hR : P.IsInvariantOver R) : A →ₐ[R] A ⊗[k] H :=
  { hP.algHom.toRingHom with
    commutes' := fun r ↦ mem_invariants.mp (hR r) }

/-- The relative coaction is the coaction. -/
@[simp]
theorem relAlgHom_apply (hP : P.IsAlgebraCoaction) (hR : P.IsInvariantOver R) (a : A) :
    hP.relAlgHom hR a = P.coact a :=
  rfl

/-- The shear map `A ⊗[R] A → A ⊗ H` of an action over `R`. -/
def relShear (hP : P.IsAlgebraCoaction) (hR : P.IsInvariantOver R) :
    A ⊗[R] A →ₐ[R] A ⊗[k] H :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (hP.relAlgHom hR)
    fun _ _ ↦ Commute.all _ _

/-- The value of the shear map on a pure tensor. -/
@[simp]
theorem relShear_tmul (hP : P.IsAlgebraCoaction) (hR : P.IsInvariantOver R) (a b : A) :
    hP.relShear hR (a ⊗ₜ b) = (a ⊗ₜ[k] (1 : H)) * P.coact b :=
  Algebra.TensorProduct.lift_tmul ..

omit [Algebra k R] [IsScalarTower k R A] in
/-- Acting on a point does not move its image in the base. -/
theorem act_algebraMap (hP : P.IsAlgebraCoaction) (hR : P.IsInvariantOver R) (x : A →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) (r : R) :
    hP.act x g (algebraMap R A r) = x (algebraMap R A r) :=
  hP.act_apply_of_mem_invariants x g (hR r)

/-- `Spec A → Spec R` is a torsor: the coaction fixes `R`, `A` is faithfully flat over `R` and
the shear map is bijective. -/
structure IsTorsor (hP : P.IsAlgebraCoaction) (R : Type*) [CommRing R] [Algebra k R]
    [Algebra R A] [IsScalarTower k R A] : Prop where
  /-- The base is fixed. -/
  isInvariantOver : P.IsInvariantOver R
  /-- The torsor covers its base. -/
  faithfullyFlat : Module.FaithfullyFlat R A
  /-- The action is simply transitive. -/
  bijective_relShear : Function.Bijective (hP.relShear isInvariantOver)

namespace IsTorsor

variable {hP : P.IsAlgebraCoaction} {hP' : P'.IsAlgebraCoaction}

/-- The inverse of the shear map. -/
def shearInv (h : hP.IsTorsor R) : A ⊗[k] H →ₐ[R] A ⊗[R] A :=
  (AlgEquiv.ofBijective _ h.bijective_relShear).symm.toAlgHom

/-- The shear map undoes its inverse. -/
theorem relShear_shearInv (h : hP.IsTorsor R) (z : A ⊗[k] H) :
    hP.relShear h.isInvariantOver (h.shearInv z) = z :=
  (AlgEquiv.ofBijective _ h.bijective_relShear).apply_symm_apply z

/-- The inverse undoes the shear map. -/
theorem shearInv_relShear (h : hP.IsTorsor R) (z : A ⊗[R] A) :
    h.shearInv (hP.relShear h.isInvariantOver z) = z :=
  (AlgEquiv.ofBijective _ h.bijective_relShear).symm_apply_apply z

/-- Two points of a torsor over the same point of the base differ by exactly one element of the
group. -/
theorem existsUnique_act_eq (h : hP.IsTorsor R) (x y : A →ₐ[k] T)
    (hxy : ∀ r : R, x (algebraMap R A r) = y (algebraMap R A r)) :
    ∃! g : WithConv (H →ₐ[k] T), hP.act x g = y := by
  let _ : Algebra R T := (x.toRingHom.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower k R T := .of_algebraMap_eq fun c ↦ by
    show algebraMap k T c = x (algebraMap R A (algebraMap k R c))
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  let xR : A →ₐ[R] T := { x.toRingHom with commutes' := fun _ ↦ rfl }
  let yR : A →ₐ[R] T := { y.toRingHom with commutes' := fun r ↦ (hxy r).symm }
  let L : A ⊗[R] A →ₐ[R] T := Algebra.TensorProduct.lift xR yR fun _ _ ↦ Commute.all _ _
  refine ⟨toConv (((L.comp h.shearInv).restrictScalars k).comp
    Algebra.TensorProduct.includeRight), ?_, ?_⟩
  · refine AlgHom.ext fun a ↦ ?_
    have hφ : Algebra.TensorProduct.lift x
        (((L.comp h.shearInv).restrictScalars k).comp Algebra.TensorProduct.includeRight)
        (fun _ _ ↦ Commute.all _ _) = (L.comp h.shearInv).restrictScalars k := by
      refine Algebra.TensorProduct.ext' fun b c ↦ ?_
      have hb : (b ⊗ₜ[k] c : A ⊗[k] H) = hP.relShear h.isInvariantOver (b ⊗ₜ 1) * (1 ⊗ₜ c) := by
        rw [relShear_tmul, hP.coact_one, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul]
      conv_rhs => rw [hb, AlgHom.restrictScalars_apply, map_mul, AlgHom.comp_apply,
        h.shearInv_relShear]
      simp [L, xR]
    refine (DFunLike.congr_fun hφ (P.coact a)).trans ?_
    have ha : P.coact a = hP.relShear h.isInvariantOver (1 ⊗ₜ a) := by
      rw [relShear_tmul, ← Algebra.TensorProduct.one_def, one_mul]
    show L (h.shearInv (P.coact a)) = y a
    rw [ha, h.shearInv_relShear]
    simp [L, yR]
  · intro g hg
    refine WithConv.ofConv_injective (AlgHom.ext fun c ↦ ?_)
    have hg' : ∀ z : A ⊗[R] A, Algebra.TensorProduct.lift x g.ofConv (fun _ _ ↦ Commute.all _ _)
        (hP.relShear h.isInvariantOver z) = L z := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b b' =>
        rw [relShear_tmul, map_mul, ← hP.act_apply, hg]
        simp [L, xR, yR]
    show g.ofConv c = L (h.shearInv (1 ⊗ₜ c))
    rw [← hg', h.relShear_shearInv]
    simp

/-- The element of the group carrying one point of a torsor to another over the same point of
the base. -/
def translation (h : hP.IsTorsor R) (x y : A →ₐ[k] T)
    (hxy : ∀ r : R, x (algebraMap R A r) = y (algebraMap R A r)) : WithConv (H →ₐ[k] T) :=
  (h.existsUnique_act_eq x y hxy).exists.choose

/-- The translation carries the first point to the second. -/
@[simp]
theorem act_translation (h : hP.IsTorsor R) (x y : A →ₐ[k] T)
    (hxy : ∀ r : R, x (algebraMap R A r) = y (algebraMap R A r)) :
    hP.act x (h.translation x y hxy) = y :=
  (h.existsUnique_act_eq x y hxy).exists.choose_spec

/-- An element carrying the first point to the second is the translation. -/
theorem eq_translation (h : hP.IsTorsor R) {x y : A →ₐ[k] T}
    (hxy : ∀ r : R, x (algebraMap R A r) = y (algebraMap R A r)) {g : WithConv (H →ₐ[k] T)}
    (hg : hP.act x g = y) : g = h.translation x y hxy :=
  (h.existsUnique_act_eq x y hxy).unique hg (h.act_translation x y hxy)

/-- An equivariant algebra map between torsors over the same base is bijective. -/
theorem bijective_of_isEquivariant (h : hP.IsTorsor R) (h' : hP'.IsTorsor R) (f : A →ₐ[R] A')
    (hf : P.IsEquivariant P' (f.restrictScalars k).toLinearMap) : Function.Bijective f := by
  let x₀ : A' →ₐ[k] A' ⊗[R] A := (Algebra.TensorProduct.includeLeft (S := R)).restrictScalars k
  let y₀ : A →ₐ[k] A' ⊗[R] A :=
    (Algebra.TensorProduct.includeRight (R := R) (A := A')).restrictScalars k
  let fk : A →ₐ[k] A' := f.restrictScalars k
  have hxy : ∀ r : R, (x₀.comp fk) (algebraMap R A r) = y₀ (algebraMap R A r) := fun r ↦ by
    simp [x₀, y₀, fk, Algebra.TensorProduct.algebraMap_apply]
  let g₀ := h.translation (x₀.comp fk) y₀ hxy
  let v : A' →ₐ[R] A' ⊗[R] A :=
    { (hP'.act x₀ g₀).toRingHom with
      commutes' := fun r ↦ (hP'.act_algebraMap h'.isInvariantOver x₀ g₀ r).trans (by simp [x₀]) }
  have hv : ∀ a, v (f a) = y₀ a := fun a ↦ by
    have := DFunLike.congr_fun (hP.act_comp_of_isEquivariant hP' hf x₀ g₀) a
    rw [h.act_translation] at this
    exact this
  let φ : A' ⊗[R] A →ₐ[R] A' ⊗[R] A' := Algebra.TensorProduct.map (AlgHom.id R A') f
  let ψ : A' ⊗[R] A' →ₐ[R] A' ⊗[R] A :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft v fun _ _ ↦ Commute.all _ _
  let x₁ : A' →ₐ[k] A' ⊗[R] A' := (Algebra.TensorProduct.includeLeft (S := R)).restrictScalars k
  let y₁ : A' →ₐ[k] A' ⊗[R] A' :=
    (Algebra.TensorProduct.includeRight (R := R) (A := A')).restrictScalars k
  have hxy₁ : ∀ r : R, x₁ (algebraMap R A' r) = y₁ (algebraMap R A' r) := fun r ↦ by
    simp [x₁, y₁, Algebra.TensorProduct.algebraMap_apply]
  have hφv : (φ.restrictScalars k).comp (hP'.act x₀ g₀) = y₁ := by
    have e₁ : (φ.restrictScalars k).comp x₀ = x₁ := AlgHom.ext fun a ↦ by simp [φ, x₀, x₁]
    have e₂ : (φ.restrictScalars k).comp y₀ = y₁.comp fk :=
      AlgHom.ext fun a ↦ by simp [φ, y₀, y₁, fk]
    have hxy₂ : ∀ r : R,
        (x₁.comp fk) (algebraMap R A r) = (y₁.comp fk) (algebraMap R A r) := fun r ↦ by
      simpa [fk] using hxy₁ r
    have hg₁ : toConv ((φ.restrictScalars k).comp g₀.ofConv) = h'.translation x₁ y₁ hxy₁ := by
      rw [h.eq_translation hxy₂ (g := toConv ((φ.restrictScalars k).comp g₀.ofConv)) (by
        rw [← e₁, AlgHom.comp_assoc, ← hP.comp_act, h.act_translation, e₂])]
      refine (h.eq_translation hxy₂ ?_).symm
      rw [← hP.act_comp_of_isEquivariant hP' hf, h'.act_translation]
    rw [hP'.comp_act, e₁, hg₁, h'.act_translation]
  have hbij : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ, fun z ↦ ?_, fun z ↦ ?_⟩
    · induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a' a =>
        simp only [φ, ψ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.lift_tmul, hv]
        simp [y₀]
    · induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a' b' =>
        have hb : φ (v b') = y₁ b' := DFunLike.congr_fun hφv b'
        simp only [ψ, Algebra.TensorProduct.lift_tmul, map_mul, hb]
        simp [φ, y₁]
  have := h'.faithfullyFlat
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := R) (M := A')
    f.toLinearMap).mp hbij

end IsTorsor

end IsAlgebraCoaction

end RightComodule

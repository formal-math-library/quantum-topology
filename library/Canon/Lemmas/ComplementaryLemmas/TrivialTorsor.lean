/-
The trivial torsor of an affine group scheme over an affine scheme.
-/
import Canon.RepresentationTheory.GeometricLanglands.Oper.Algebroid
import Canon.RingTheory.HopfAlgebra.Points

/-!
# The trivial torsor

Let `Spec H` be an affine group scheme over `k`, flat over `k`, and `Spec A` an affine scheme over
`k`.  The functions on the trivial torsor over `Spec A` are `A ⊗[k] H`, and the group acts by
translation.  A closed subgroup defines a reduction of the trivial torsor.

## Main definitions

* `ComplementaryLemmas.TrivialTorsor.torsor`: the trivial torsor.
* `ComplementaryLemmas.TrivialTorsor.reduction`: its reduction to a closed subgroup.
-/

noncomputable section

open TensorProduct Coalgebra WithConv

namespace ComplementaryLemmas.TrivialTorsor

variable (k A H : Type*) [CommRing k] [CommRing A] [Algebra k A] [CommRing H] [HopfAlgebra k H]

/-- The action of a group on its trivial torsor over `Spec A` by translation. -/
def coaction : A ⊗[k] H →ₐ[A] (A ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k A A H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id A A) (Bialgebra.comulAlgHom k H))

variable {k A H}

theorem coaction_tmul (a : A) (h : H) :
    coaction k A H (a ⊗ₜ h) = (TensorProduct.mk k A H a).rTensor H (comul h) := by
  change (TensorProduct.assoc k A H H).symm (a ⊗ₜ comul h) = _
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  | tmul x y => simp

variable (k A H) in
/-- The translation of the trivial torsor is simply transitive. -/
theorem bijective_shear : Function.Bijective
    (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (coaction k A H) fun _ _ ↦
      Commute.all _ _ : (A ⊗[k] H) ⊗[A] (A ⊗[k] H) →ₐ[A] (A ⊗[k] H) ⊗[k] H) := by
  let ι : H →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeRight
  let L : A ⊗[k] H →ₐ[k] (A ⊗[k] H) ⊗[A] (A ⊗[k] H) :=
    (Algebra.TensorProduct.includeLeft : _ →ₐ[A] _).restrictScalars k
  let R : A ⊗[k] H →ₐ[k] (A ⊗[k] H) ⊗[A] (A ⊗[k] H) :=
    (Algebra.TensorProduct.includeRight : _ →ₐ[A] _).restrictScalars k
  let L' : A ⊗[k] H →ₐ[k] (A ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.includeLeft
  let R' : H →ₐ[k] (A ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.includeRight
  let Φ : (A ⊗[k] H) ⊗[A] (A ⊗[k] H) →ₐ[A] (A ⊗[k] H) ⊗[k] H :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (coaction k A H) fun _ _ ↦
      Commute.all _ _
  have hΦL : (Φ.restrictScalars k).comp L = L' := AlgHom.ext fun x ↦ by simp [Φ, L, L']
  have hΦR : HopfAlgebra.Points.ofAlgHom k H (((Φ.restrictScalars k).comp R).comp ι) =
      HopfAlgebra.Points.ofAlgHom k H (L'.comp ι) * HopfAlgebra.Points.ofAlgHom k H R' := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_))
    change Φ (1 ⊗ₜ (1 ⊗ₜ h)) = (toConv (L'.comp ι) * toConv R').ofConv h
    rw [AlgHom.convMul_apply]
    simp only [Φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [coaction_tmul]
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y => simp [L', R', ι]
  let g : HopfAlgebra.Points k H ((A ⊗[k] H) ⊗[A] (A ⊗[k] H)) :=
    (HopfAlgebra.Points.ofAlgHom k H (L.comp ι))⁻¹ * HopfAlgebra.Points.ofAlgHom k H (R.comp ι)
  let Ψ : (A ⊗[k] H) ⊗[k] H →ₐ[A] (A ⊗[k] H) ⊗[A] (A ⊗[k] H) :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft g.1.ofConv fun _ _ ↦
      Commute.all _ _
  have hmap {B C : Type _} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (f : B →ₐ[k] C)
      (e : H →ₐ[k] B) : HopfAlgebra.pointsMap k H f (HopfAlgebra.Points.ofAlgHom k H e) =
        HopfAlgebra.Points.ofAlgHom k H (f.comp e) := rfl
  have hinj {B : Type _} [CommRing B] [Algebra k B] {e f : H →ₐ[k] B}
      (h : HopfAlgebra.Points.ofAlgHom k H e = HopfAlgebra.Points.ofAlgHom k H f) : e = f :=
    congrArg (fun u : HopfAlgebra.Points k H B ↦ u.1.ofConv) h
  have hΨL : (Ψ.restrictScalars k).comp L' = L := AlgHom.ext fun x ↦ by simp [Ψ, L, L']
  have hΨR : HopfAlgebra.Points.ofAlgHom k H ((Ψ.restrictScalars k).comp R') = g := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
    simp [Ψ, R', HopfAlgebra.Points.ofAlgHom, HopfAlgebra.pointsMap, HopfAlgebra.universalPoint]
  have h₁ : (Φ.restrictScalars k).comp (Ψ.restrictScalars k) = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (by
      change ((Φ.restrictScalars k).comp (Ψ.restrictScalars k)).comp L' = (AlgHom.id k _).comp L'
      rw [AlgHom.comp_assoc, hΨL, hΦL, AlgHom.id_comp]) (hinj ?_)
    change HopfAlgebra.Points.ofAlgHom k H
      ((Φ.restrictScalars k).comp ((Ψ.restrictScalars k).comp R')) = _
    rw [← hmap, hΨR, map_mul, map_inv, hmap, hmap, ← AlgHom.comp_assoc, hΦL, ← AlgHom.comp_assoc,
      hΦR, inv_mul_cancel_left]
    rfl
  have h₂ : Ψ.comp Φ = AlgHom.id A _ := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x ↦ DFunLike.congr_fun
      (show (Ψ.restrictScalars k).comp ((Φ.restrictScalars k).comp L) = L by rw [hΦL, hΨL]) x) ?_
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (hinj ?_)
    change HopfAlgebra.Points.ofAlgHom k H
      ((Ψ.restrictScalars k).comp (((Φ.restrictScalars k).comp R).comp ι)) =
        HopfAlgebra.Points.ofAlgHom k H (R.comp ι)
    rw [← hmap, hΦR, map_mul, hmap, hmap, ← AlgHom.comp_assoc, hΨL, hΨR, mul_inv_cancel_left]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨Ψ, fun z ↦ DFunLike.congr_fun h₂ z, fun z ↦ DFunLike.congr_fun h₁ z⟩

theorem lTensor_rTensor {M N P Q : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q] (f : M →ₗ[k] N)
    (g : P →ₗ[k] Q) (z : M ⊗[k] P) :
    g.lTensor N (f.rTensor P z) = f.rTensor Q (g.lTensor M z) := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply]

variable (k A H) in
/-- The trivial torsor over `Spec A`. -/
def torsor [Module.FaithfullyFlat k H] : AlgebraicGeometry.AffineTorsor k A (A ⊗[k] H) H where
  coaction := coaction k A H
  coaction_counit := by
    ext a h
    simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.restrictScalars_self,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', coaction_tmul]
    rw [lTensor_rTensor, Coalgebra.lTensor_counit_comul]
    simp
  coaction_coassoc := by
    ext a h
    simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.restrictScalars_self,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', coaction_tmul]
    rw [lTensor_rTensor, ← Coalgebra.coassoc_apply]
    generalize comul (R := k) h = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.mk_apply, AlgHom.toLinearMap_apply,
        AlgHom.coe_restrictScalars', coaction_tmul, LinearEquiv.coe_coe]
      generalize comul (R := k) x = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
      | tmul u v => simp
  bijective := bijective_shear k A H
  faithfullyFlat := inferInstance

variable {HB : Type*} [CommRing HB] [HopfAlgebra k HB]

variable (A) in
/-- The reduction of the trivial torsor to a closed subgroup. -/
def reduction [Module.FaithfullyFlat k H] [Module.FaithfullyFlat k HB] (π : H →ₐc[k] HB)
    (hπ : Function.Surjective π) : (torsor k A H).Reduction (A ⊗[k] HB) HB where
  q := Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB)
  q_surjective := LinearMap.lTensor_surjective A (g := ((π : H →ₐ[k] HB) : H →ₗ[k] HB)) hπ
  π := π
  π_surjective := hπ
  torsor := torsor k A HB
  coaction_q p := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h =>
      change coaction k A HB (a ⊗ₜ π h) = TensorProduct.map _ _ (coaction k A H (a ⊗ₜ h))
      rw [coaction_tmul, coaction_tmul, ← CoalgHomClass.map_comp_comul_apply]
      generalize comul (R := k) h = z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl

end ComplementaryLemmas.TrivialTorsor

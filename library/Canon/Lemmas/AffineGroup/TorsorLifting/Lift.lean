/-
Lifting affine torsors along nilpotent thickenings of the base.
-/
import Canon.Lemmas.AffineGroup.Torsor.Isom
import Canon.Lemmas.AffineGroup.TorsorLifting.Frame

/-!
# Deformations of affine torsors

Torsors under a smooth linearly reductive group over an affine base are unobstructed: they lift
along nilpotent thickenings of the base, and so do equivariant maps between them.  One lifts the
classifying point of a frame in the smooth quotient of the scheme of frames.

## Main results

* `RightComodule.IsAlgebraCoaction.IsTorsor.exists_lift`: existence.
* `RightComodule.IsAlgebraCoaction.IsTorsor.exists_equivariant_lift`: equivariant maps lift.
-/

noncomputable section

open TensorProduct Coalgebra

universe u

namespace RightComodule.IsAlgebraCoaction.IsTorsor

open HopfAlgebra

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction} {μ : H →ₗ[k] k}

/-- If `f` and `f'` agree pointwise and `f` is equivariant then so is `f'`. -/
theorem isEquivariant_congr {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] {P₁ : RightComodule k H M} {P₂ : RightComodule k H N} {f f' : M →ₗ[k] N}
    (hf : P₁.IsEquivariant P₂ f) (e : ∀ x, f' x = f x) : P₁.IsEquivariant P₂ f' :=
  (LinearMap.ext e : f' = f) ▸ hf

/-- A torsor receiving an equivariant map from a torsor over `C` lifts along a thickening `R'` of
its base as soon as the map `C → R` lifts to `R'`. -/
theorem exists_lift_of_isEquivariant (h : hP.IsTorsor R) {C F : Type u} [CommRing C]
    [Algebra k C] [CommRing F] [Algebra k F] [Algebra C F] [IsScalarTower k C F]
    {PF : RightComodule k H F} {hF : PF.IsAlgebraCoaction} (hT : hF.IsTorsor C)
    [Algebra C R] [IsScalarTower k C R] (θ : F →ₐ[k] A)
    (hθ : PF.IsEquivariant P θ.toLinearMap)
    (hbase : ∀ c, θ (algebraMap C F c) = algebraMap R A (algebraMap C R c))
    {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra C R'] [IsScalarTower k C R']
    (π : R' →ₐ[k] R) (hπ : Function.Surjective π)
    (hπC : ∀ c, π (algebraMap C R' c) = algebraMap C R c) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra k A') (_ : Algebra R' A')
      (_ : IsScalarTower k R' A') (P' : RightComodule k H A') (hP' : P'.IsAlgebraCoaction)
      (f : A' →ₐ[k] A), hP'.IsTorsor R' ∧ Function.Surjective f ∧
        P'.IsEquivariant P f.toLinearMap ∧
        (∀ r, f (algebraMap R' A' r) = algebraMap R A (π r)) ∧
        RingHom.ker f.toRingHom = (RingHom.ker π.toRingHom).map (algebraMap R' A') := by
  let _ : Algebra C A := ((algebraMap R A).comp (algebraMap C R)).toAlgebra
  have : IsScalarTower C R A := .of_algebraMap_eq fun _ ↦ rfl
  let θC : F →ₐ[C] A := { θ.toRingHom with commutes' := hbase }
  let g : R ⊗[C] F →ₐ[R] A :=
    Algebra.TensorProduct.lift (Algebra.ofId R A) θC fun _ _ ↦ Commute.all _ _
  have htriv : ∀ {S : Type u} [CommRing S] [Algebra k S] (ψ : S →ₐ[k] R),
      (trivialAlgebra k H S).IsEquivariant P
        ((IsScalarTower.toAlgHom k R A).comp ψ).toLinearMap := fun ψ ↦
    LinearMap.ext fun s ↦ (h.isInvariantOver (ψ s)).symm
  have hgbij : Function.Bijective g :=
    (hT.baseChange R).bijective_of_isEquivariant h g
      (isEquivariant_of_relTensor isAlgebraCoaction_trivialAlgebra
        (isInvariantOver_trivialAlgebra k H C R) hF hT.isInvariantOver hP (g.restrictScalars k)
        (isEquivariant_congr (htriv (AlgHom.id k R)) fun r ↦ by simp [g])
        (isEquivariant_congr hθ fun x ↦ by simp [g, θC]))
  let πC : R' →ₐ[C] R := { π.toRingHom with commutes' := hπC }
  let m : R' ⊗[C] F →ₐ[C] R ⊗[C] F := Algebra.TensorProduct.map πC (AlgHom.id C F)
  let f : R' ⊗[C] F →ₐ[k] A := (g.restrictScalars k).comp (m.restrictScalars k)
  have hm : Function.Surjective m :=
    TensorProduct.map_surjective (g := πC.toLinearMap) (g' := LinearMap.id) hπ
      Function.surjective_id
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, _, _, f,
    hT.baseChange R', hgbij.2.comp hm,
    isEquivariant_of_relTensor isAlgebraCoaction_trivialAlgebra
      (isInvariantOver_trivialAlgebra k H C R') hF hT.isInvariantOver hP f
      (isEquivariant_congr (htriv π) fun r ↦ by simp [f, g, m, πC])
      (isEquivariant_congr hθ fun x ↦ by simp [f, g, m, θC]),
    fun r ↦ by simp [f, g, m, πC, Algebra.TensorProduct.algebraMap_apply], ?_⟩
  have hker : RingHom.ker f.toRingHom = RingHom.ker m := by
    ext x
    exact ⟨fun hx ↦ hgbij.1 (hx.trans (map_zero g).symm), fun hx ↦ by
      show g (m x) = 0
      rw [show m x = 0 from hx, map_zero]⟩
  rw [hker]
  exact Algebra.TensorProduct.rTensor_ker (R := C) (A := R') (B := R) πC hπ

/-- A torsor over an affine base lifts along every nilpotent thickening of the base. -/
theorem exists_lift (h : hP.IsTorsor R) [Algebra.Smooth k H] (hμ : IsNormalizedIntegral μ)
    {R' : Type u} [CommRing R'] [Algebra k R'] (π : R' →ₐ[k] R) (hπ : Function.Surjective π)
    (hI : IsNilpotent (RingHom.ker π.toRingHom)) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra k A') (_ : Algebra R' A')
      (_ : IsScalarTower k R' A') (P' : RightComodule k H A') (hP' : P'.IsAlgebraCoaction)
      (f : A' →ₐ[k] A), hP'.IsTorsor R' ∧ Function.Surjective f ∧
        P'.IsEquivariant P f.toLinearMap ∧
        (∀ r, f (algebraMap R' A' r) = algebraMap R A (π r)) ∧
        RingHom.ker f.toRingHom = (RingHom.ker π.toRingHom).map (algebraMap R' A') := by
  obtain ⟨n, c, hc, htop⟩ := exists_comatrix_adjoin_eq_top k H
  obtain ⟨N, θ, hθ⟩ := h.exists_frame hμ hc
  let hF := FrameRing.isAlgebraCoaction (N := N) hc
  have hT := FrameRing.isTorsor (N := N) hc hμ htop
  have := FrameRing.smooth_invariants (N := N) hc hμ htop
  have := h.faithfullyFlat
  have hinj : Function.Injective (IsScalarTower.toAlgHom k R A) :=
    FaithfulSMul.algebraMap_injective R A
  let φ : hF.invariantSubalgebra →ₐ[k] R :=
    (AlgEquiv.ofInjective (IsScalarTower.toAlgHom k R A) hinj).symm.toAlgHom.comp
      ((θ.comp hF.invariantSubalgebra.val).codRestrict _
        fun b ↦ h.mem_range_algebraMap (hθ.map_mem_invariants b.2))
  have hφ : ∀ b, algebraMap R A (φ b) = θ b := fun b ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom k R A) hinj).apply_symm_apply
      _)
  let φ' : hF.invariantSubalgebra →ₐ[k] R' :=
    Algebra.FormallySmooth.liftOfSurjective φ π hπ hI
  let _ : Algebra hF.invariantSubalgebra R := φ.toAlgebra
  let _ : Algebra hF.invariantSubalgebra R' := φ'.toAlgebra
  have : IsScalarTower k hF.invariantSubalgebra R := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : IsScalarTower k hF.invariantSubalgebra R' :=
    .of_algebraMap_eq fun x ↦ (φ'.commutes x).symm
  exact h.exists_lift_of_isEquivariant hT θ hθ (fun b ↦ (hφ b).symm) π hπ fun b ↦
    AlgHom.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _) b

variable {B B' : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [CommRing B'] [Algebra k B'] [Algebra R B'] [IsScalarTower k R B']
  {Q : RightComodule k H B} {Q' : RightComodule k H B'}

/-- An equivariant map out of a torsor lifts along a square-zero surjection of comodule algebras
over the base. -/
theorem exists_equivariant_lift (h : hP.IsTorsor R) [Algebra.Smooth k H]
    (hμ : IsNormalizedIntegral μ) (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R)
    (π : B →ₐ[R] B') (hπ : Function.Surjective π)
    (hπeq : Q.IsEquivariant Q' (π.restrictScalars k).toLinearMap)
    (hsq : RingHom.ker π.toRingHom ^ 2 = ⊥) (g : A →ₐ[R] B')
    (hg : P.IsEquivariant Q' (g.restrictScalars k).toLinearMap) :
    ∃ f : A →ₐ[R] B, P.IsEquivariant Q (f.restrictScalars k).toLinearMap ∧ π.comp f = g := by
  have := h.smooth
  let f₀ : A →ₐ[R] B := Algebra.FormallySmooth.liftOfSurjective g π hπ ⟨2, hsq⟩
  have hf₀ : π.comp f₀ = g := Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  obtain ⟨f, hf, hπf⟩ := hP.exists_equivariant_algHom_of_lift hQ hμ h.isInvariantOver hQR π hπeq
    hsq f₀ (hf₀ ▸ hg)
  exact ⟨f, hf, hπf.trans hf₀⟩

end RightComodule.IsAlgebraCoaction.IsTorsor

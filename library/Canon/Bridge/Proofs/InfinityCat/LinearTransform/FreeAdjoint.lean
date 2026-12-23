import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctor
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.TensorComm

/-!
# Right adjoints of free linear functors

Let `g : A ⟶ C` be a monoidal functor into a symmetric monoidal infinity-category whose functor of
underlying infinity-categories has a right adjoint `g_*`, and let `n` be dualisable in `C`.  The
functor underlying a free linear functor at `n`, `a ↦ g a ⊗ n`, has as right adjoint
`w ↦ g_* (n^∨ ⊗ w)` (Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*,
proof of Theorem 4.7).

## Main results

* `InfinityCat.exists_underlying_rightAdjoint_free`: the right adjoint and its formula.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- A tensor product with a fixed right factor, transported along an isomorphism. -/
private theorem lift_comp_tensorValue {W V U : SSet.{u}} (a : W ⟶ V) (c : V _⦋0⦌) (e : V ⟶ U)
    [IsIso e] (T : U ⊗ U ⟶ U) :
    (lift a (SSet.const c) ≫ (e ⊗ₘ e) ≫ T ≫ inv e) ≫ e =
      (a ≫ e) ≫ lift (𝟙 U) (SSet.const (e.app _ c)) ≫ T := by
  rw [lift_map_assoc, comp_lift_assoc, comp_const, Category.comp_id]
  simp

variable {C : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {g : A ⟶ associativeMonoidalTotal C.proj}

open leftModuleOfFunctor in
/-- **The right adjoint of a free functor.**  A linear functor whose underlying functor is
`a ↦ g a ⊗ c`, for `c` dualisable, has on underlying infinity-categories a right adjoint, which
is `w ↦ g_* (c^∨ ⊗ w)`. -/
theorem exists_underlying_rightAdjoint_free (hp : IsDeltaMonoidal 1 p)
    (hg : IsMonoidalFunctor p (associativeMonoidal C.proj) g)
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hT : C.IsTensorProduct T)
    [hA₀ : Quasicategory (deltaUnderlying 1 p : SSet.{u})]
    [hM₀ : Quasicategory (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u})]
    [hN₀ : Quasicategory
      (tensoredUnderlying p (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})]
    {gs : C.underlyingQCat ⟶ (⟨_, hA₀⟩ : QCat.{u})}
    (adjg : InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap g hg.1 (NDelta.corolla 1) ≫ associativeUnderlying C.proj) :
        (⟨_, hA₀⟩ : QCat.{u}) ⟶ C.underlyingQCat) gs)
    {c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (hc : IsDualisable C.proj ((associativeUnderlying C.proj).app _ c))
    {F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor (associativeMonoidal C.proj) g}
    (hF : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra (associativeMonoidal C.proj) g) F)
    (hFc : ∀ {T₂ : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⊗
          (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⟶
          (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})},
      IsMonoidalProduct (associativeMonoidal C.proj) T₂ →
        AreNaturallyEquivalent (hF.underlying ≫ fibreSource hg.1 0)
          (lift (fibreSource (IsMonoidalFunctor.id p).1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1))
            (SSet.const c) ≫ T₂)) :
    ∃ (c' : (underlying C.proj : SSet.{u}) _⦋0⦌) (G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩),
      IsDualPair (homotopyIndex C.proj)
          (Truncated.HomotopyCategory.mk ((associativeUnderlying C.proj).app _ c).1)
          (Truncated.HomotopyCategory.mk c'.1) ∧
        Nonempty (InfinityCat.Adjunction
          (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) G) ∧
        AreNaturallyEquivalent (G.hom ≫ fibreSource (IsMonoidalFunctor.id p).1 0)
          ((fibreSource hg.1 0 ≫ associativeUnderlying C.proj) ≫
            (lift (SSet.const c') (𝟙 _) ≫ T) ≫ gs.hom) := by
  have := C.isSymmetricMonoidal
  have hC := isDeltaMonoidal_associativeMonoidal C.proj
  have := hC.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := quasicategory_nDelta_one
  have := quasicategory_fibre (associativeMonoidal C.proj) (NDelta.corolla.{u} 1)
  have : Quasicategory (underlying C.proj : SSet.{u}) := C.underlyingQCat.property
  have := isIso_associativeUnderlying C.proj
  obtain ⟨R, c', hcc', hR, ⟨adjR⟩⟩ := Operators.exists_rightAdjoint_tensorRight hT hc
  obtain ⟨adj⟩ := Adjunction.nonempty_comp adjg adjR
  let ΦC : (⟨_, hM₀⟩ : QCat.{u}) ⟶ (⟨_, hA₀⟩ : QCat.{u}) :=
    ObjectProperty.homMk (fibreSource (IsMonoidalFunctor.id p).1 0)
  let ΦD : (⟨_, hN₀⟩ : QCat.{u}) ⟶ C.underlyingQCat :=
    ObjectProperty.homMk (fibreSource hg.1 0 ≫ associativeUnderlying C.proj)
  have hΦC : IsEquivalence ΦC.hom := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hp (IsMonoidalFunctor.id p))
  have hΦD : IsEquivalence ΦD.hom := IsEquivalence.comp
    ((isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hC hg))
    (@isEquivalence_of_isIso _ _ _ (isIso_associativeUnderlying C.proj) inferInstance)
  have hsq : AreNaturallyEquivalent (hF.underlying ≫ ΦD.hom)
      (ΦC.hom ≫ ((fibreMap g hg.1 (NDelta.corolla 1) ≫ associativeUnderlying C.proj) ≫ R.hom)) := by
    have h := (hFc (SymmetricMonoidalInfinityCategory.IsTensorProduct.isMonoidalProduct
      hT)).comp_right (associativeUnderlying C.proj)
    exact ((congrArg (AreNaturallyEquivalent _) (lift_comp_tensorValue _ c _ T)).mp h).trans
      ((hR.symm).comp_left ((fibreSource (IsMonoidalFunctor.id p).1 0 ≫
        fibreMap g hg.1 (NDelta.corolla.{u} 1)) ≫ associativeUnderlying C.proj))
  obtain ⟨G, ⟨adjG⟩, hG⟩ := exists_rightAdjoint_square
    (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) adj hΦC hΦD hsq
  exact ⟨c', G, hcc', ⟨adjG⟩, hG⟩

end InfinityCat

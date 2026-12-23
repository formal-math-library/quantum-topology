import Canon.Bridge.Proofs.SpinModular.Plumbing.UnitaryInvariant
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.Lemmas.ChernSimons.UnitaryCategory.Existence

/-!
# The invariant of `U(N)` of plumbed manifolds

For every `N ≥ 1` and every level `k` there is a modular category whose simple objects are the
colours of `U(N)`, with their twists, dimensions and S-matrix, and in every such category the
invariant of a plumbed rational homology sphere is `ChernSimons.unitaryPlumbingValue`.

## Main results

* `ChernSimons.isStabilisedValue_plumbing_iff`
* `ChernSimons.exists_isStabilisedSpinValue_plumbing_iff`
* `ChernSimons.exists_isStabilisedValue_plumbing_iff`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff ComplexConjugate

namespace ChernSimons

universe v u

variable {N k : ℕ} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The invariant of `U(N)` of a plumbed manifold.**  In a modular category whose simple objects
are the colours of `U(N)` at level `k`, with their twists, dimensions and S-matrix, it is
`unitaryPlumbingValue`: for even `k` the invariant of the spin structure of the characteristic
sublink, for odd `k` the invariant of the manifold. -/
theorem isStabilisedValue_plumbing_iff (hC : TensorCat.IsModular ℂ θ)
    (e : TensorCat.SimpleClass C ≃ ↥(⋃ t, unitaryColours N k t))
    (htwist : ∀ a, TensorCat.twistScalar ℂ θ a.out = unitaryTwist N k (e a))
    (hdim : ∀ a, TensorCat.ribbonScalarDim ℂ θ a.out = unitaryDimension N k (e a))
    (hS : ∀ a b, TensorCat.sMatrix ℂ θ a b = conj (unitarySMatrix N k (e a) (e b) /
      unitarySMatrix N k (weylVector N) (weylVector N)))
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {Γ : Plumbing.Graph m}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : Γ.IsPlumbingPresentation T o φ)
    (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin m → ℤ)
    (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    (0 < N → Even k → ∀ deg : TensorCat.SimpleClass C → ℤˣ,
      (∀ a t, (e a : Fin N → ℝ) ∈ unitaryColours N k t → deg a = (-1) ^ t) →
      ∀ (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀),
        (∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ φ T i
          ((-1) ^ c i)) →
        ∀ z, ReshetikhinTuraev.IsStabilisedSpinValue ℂ θ deg σ z ↔
          z = unitaryPlumbingValue N k Γ hΓ hdet c hc) ∧
    (Odd k → ∀ z, ReshetikhinTuraev.IsStabilisedValue ℂ θ o z ↔
      z = unitaryPlumbingValue N k Γ hΓ hdet c hc) := by
  classical
  have hF : TensorCat.IsFusion ℂ C := hC.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hC.1.2
  have : Canon.IsModularCategory ℂ C := hC.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  let e' : Canon.SimpleClass C ≃ ↥(⋃ t, unitaryColours N k t) :=
    TensorCat.otherSimpleClassEquiv.trans e
  have hdim' : ∀ s, Canon.qdim ℂ s.rep = unitaryDimension N k (e' s) := fun s =>
    (TensorCat.qdim_eq_ribbonScalarDim ℂ hC.1.2 _).trans (hdim _)
  have htwist' : ∀ s, Canon.twistScalar ℂ s.rep = unitaryTwist N k (e' s) := fun s =>
    (TensorCat.otherTwistScalar_eq ℂ hC.1.2 _).trans (htwist _)
  have hS' : ∀ s t, conj (Canon.sMatrix ℂ C s t) = unitarySMatrix N k (e' s) (e' t) /
      unitarySMatrix N k (weylVector N) (weylVector N) := fun s t =>
    (congrArg conj (congrFun (congrFun (TensorCat.otherSMatrix_eq (k := ℂ) hC.1.2) s) t)).trans
      ((congrArg conj (hS _ _)).trans (Complex.conj_conj _))
  rw [← show TensorCat.otherTwist C = θ from Iso.ext (NatTrans.ext rfl)]
  exact ⟨fun hN hk deg hdeg p₀ σ hσ z =>
      Canon.SpinModular.isStabilisedSpinValue_iff_eq_unitaryPlumbingValue hdim' htwist' hS' h hΓ
        hdet hc hN hk (fun s => hdeg _) hσ,
    fun hk z => Canon.SpinModular.isStabilisedValue_iff_eq_unitaryPlumbingValue hdim' htwist' hS' h
      hΓ hdet hc hk⟩

/-- **The spin invariant of `U(N)`.**  For every `N ≥ 1` and every even `k` there is a modular
category whose simple objects are the colours of `U(N)` at level `k`, with their twists and
S-matrix, graded by the degrees of the colours, and its spin invariant of a plumbed manifold is
`unitaryPlumbingValue`. -/
theorem exists_isStabilisedSpinValue_plumbing_iff (hN : 0 < N) (hk : Even k) :
    ∃ (D : TensorCat.LinearRibbonCat.{1, 0} ℂ)
      (e : TensorCat.SimpleClass D.Obj ≃ ↥(⋃ t, unitaryColours N k t))
      (deg : TensorCat.SimpleClass D.Obj → ℤˣ),
      TensorCat.IsModularTensorCategory ℂ D.twist ∧
      (∀ a, TensorCat.twistScalar ℂ D.twist a.out = unitaryTwist N k (e a)) ∧
      (∀ a b, TensorCat.sMatrix ℂ D.twist a b = conj (unitarySMatrix N k (e a) (e b) /
        unitarySMatrix N k (weylVector N) (weylVector N))) ∧
      (∀ a t, (e a : Fin N → ℝ) ∈ unitaryColours N k t → deg a = (-1) ^ t) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {Γ : Plumbing.Graph m}
        {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
        {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M},
        Γ.IsPlumbingPresentation T o φ → ∀ (hΓ : Γ.graph.IsAcyclic)
          (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin m → ℤ)
          (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2])
          (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀),
          (∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ φ T i
            ((-1) ^ c i)) →
          ∀ z, ReshetikhinTuraev.IsStabilisedSpinValue ℂ D.twist deg σ z ↔
            z = unitaryPlumbingValue N k Γ hΓ hdet c hc := by
  obtain ⟨D, e, hD, htwist, hdim, hS⟩ := exists_isModularTensorCategory_unitary N k hN
  choose d hd using fun a => Set.mem_iUnion.1 (e a).2
  have hdeg : ∀ a t, (e a : Fin N → ℝ) ∈ unitaryColours N k t → (-1 : ℤˣ) ^ d a = (-1) ^ t :=
    fun a t ht => (Int.negOnePow_eq_iff _ _).2 (even_sub_of_mem_unitaryColours hN hk (hd a) ht)
  exact ⟨D, e, fun a => (-1) ^ d a, hD, htwist, hS, hdeg, fun h hΓ hdet c hc p₀ σ hσ z =>
    (isStabilisedValue_plumbing_iff ((TensorCat.isModularTensorCategory_iff ℂ).1 hD) e htwist hdim
      hS h hΓ hdet c hc).1 hN hk _ hdeg p₀ σ hσ z⟩

/-- **The invariant of `U(N)` at odd level.**  For every `N ≥ 1` and every odd `k` there is a
modular category whose simple objects are the colours of `U(N)` at level `k`, with their twists and
S-matrix, and its invariant of a plumbed manifold is `unitaryPlumbingValue`. -/
theorem exists_isStabilisedValue_plumbing_iff (hN : 0 < N) (hk : Odd k) :
    ∃ (D : TensorCat.LinearRibbonCat.{1, 0} ℂ)
      (e : TensorCat.SimpleClass D.Obj ≃ ↥(⋃ t, unitaryColours N k t)),
      TensorCat.IsModularTensorCategory ℂ D.twist ∧
      (∀ a, TensorCat.twistScalar ℂ D.twist a.out = unitaryTwist N k (e a)) ∧
      (∀ a b, TensorCat.sMatrix ℂ D.twist a b = conj (unitarySMatrix N k (e a) (e b) /
        unitarySMatrix N k (weylVector N) (weylVector N))) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {Γ : Plumbing.Graph m}
        {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
        {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M},
        Γ.IsPlumbingPresentation T o φ → ∀ (hΓ : Γ.graph.IsAcyclic)
          (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin m → ℤ)
          (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) (z : ℂ),
          ReshetikhinTuraev.IsStabilisedValue ℂ D.twist o z ↔
            z = unitaryPlumbingValue N k Γ hΓ hdet c hc := by
  obtain ⟨D, e, hD, htwist, hdim, hS⟩ := exists_isModularTensorCategory_unitary N k hN
  exact ⟨D, e, hD, htwist, hS, fun h hΓ hdet c hc => (isStabilisedValue_plumbing_iff
    ((TensorCat.isModularTensorCategory_iff ℂ).1 hD) e htwist hdim hS h hΓ hdet c hc).2 hk⟩

end ChernSimons

end

/-
The lattice of the four-torus as a gauge group.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.Manifold.FlatTorusBundle
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Manifold.FundamentalCycle
import Canon.Topology.ClassifyingMap

/-!
# A level of `ℤ⁴` which is the class of no form

The group `ℤ⁴` has the classifying space `T⁴` and the zero Lie algebra, so every invariant form has
Chern–Weil periods zero, while `H⁴(T⁴; ℤ)` has a class of value one on the torus.

## Main results

* `ChernSimons.LatticeGroup.exists_level_periods_ne`
-/

open Bundle MulOpposite CategoryTheory AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.LatticeGroup

/-- The lattice of the four-torus, written multiplicatively. -/
abbrev Lattice : Type := Multiplicative (FlatTorus.projHom 4).ker

/-- The lattice is discrete. -/
instance : DiscreteTopology Lattice := FlatTorus.discreteTopology_ker_projHom 4

/-- The charts of the lattice. -/
@[instance_reducible]
def charts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Lattice := ChartedSpace.ofDiscreteTopology

attribute [local instance] charts

/-- The lattice is a Lie group. -/
theorem lieGroup : LieGroup (𝓡 0) ∞ Lattice :=
  have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞ (M := Lattice)
  { contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

attribute [local instance] lieGroup

/-- The right action of the lattice on `ℝ⁴` is the inverse of its translations. -/
@[instance_reducible]
def rightAction : MulAction Latticeᵐᵒᵖ (EuclideanSpace ℝ (Fin 4)) :=
  MulAction.compHom _ (MulEquiv.inv' Lattice).symm.toMonoidHom

/-- The covering of the torus as a principal bundle of the lattice. -/
abbrev bundle : PrincipalBundle.{0} Lattice (FlatTorus 4) where
  E := EuclideanSpace ℝ (Fin 4)
  mulAction := rightAction
  continuousSMul :=
    have := (FlatTorus.isPrincipalBundle_proj 4).continuousSMul
    @ContinuousSMul.mk _ _ rightAction.toSMul _ _
      ((continuous_inv.comp (continuous_unop.comp continuous_fst)).smul continuous_snd)
  proj := FlatTorus.proj
  proj_smul g p := (FlatTorus.isPrincipalBundle_proj 4).map_smul (unop g)⁻¹ p
  exists_trivialization b := by
    obtain ⟨e, hb, he⟩ := FlatTorus.isPrincipalBundle_proj 4 b
    refine ⟨e, hb, fun p hp g => ?_⟩
    show (e (g⁻¹ • p)).2 = _
    rw [(he p hp g⁻¹).2, inv_inv]

/-- The bundle is smooth. -/
theorem isSmooth : bundle.IsSmooth (𝓡 4) (𝓡 0) (𝓡 4) where
  contMDiff_proj := (FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff
  exists_trivialization b := by
    obtain ⟨e, hb, he⟩ := FlatTorus.isPrincipalBundle_proj 4 b
    refine ⟨e, hb, fun p hp g => by show (e (g⁻¹ • p)).2 = _; rw [(he p hp g⁻¹).2, inv_inv],
      fun p hp => ?_, fun y hy => ?_⟩
    · have hc : ContinuousAt (fun q => (e q).2) p :=
        continuous_snd.continuousAt.comp ((e.toOpenPartialHomeomorph.continuousOn p hp).continuousAt (e.open_source.mem_nhds hp))
      refine (((FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff p).prodMk
        ((contMDiffAt_const (c := (e p).2)).congr_of_eventuallyEq
          (hc.preimage_mem_nhds ((isOpen_discrete {(e p).2}).mem_nhds rfl)))).congr_of_eventuallyEq
        ?_ |>.contMDiffWithinAt
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      exact (e.mk_proj_snd hq).symm
    · obtain ⟨Φ, hΦ, heq⟩ := FlatTorus.isLocalDiffeomorph_proj ∞
        (e.toOpenPartialHomeomorph.symm y)
      have hc : ContinuousAt e.toOpenPartialHomeomorph.symm y :=
        e.toOpenPartialHomeomorph.continuousAt_symm hy
      have h1 : y.1 ∈ Φ.target := by
        rw [← e.proj_symm_apply hy, heq hΦ]
        exact Φ.map_source hΦ
      refine (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h1)).comp y
        contMDiffAt_fst).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hc.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ),
        e.open_target.mem_nhds hy] with z hz hzt
      show e.toOpenPartialHomeomorph.symm z = Φ.symm z.1
      rw [← e.proj_symm_apply hzt, heq hz]
      exact (Φ.left_inv hz).symm
  contMDiff_smul := fun x => by
    have h : ContMDiffAt ((𝓡 4).prod (𝓡 0)) (𝓡 4) ∞
        (fun z : EuclideanSpace ℝ (Fin 4) × Lattice =>
          ((Multiplicative.toAdd x.2⁻¹ : (FlatTorus.projHom 4).ker) : EuclideanSpace ℝ (Fin 4))
            + z.1) x :=
      contMDiffAt_const.add contMDiffAt_fst
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.continuousAt (x := x)).preimage_mem_nhds
      ((isOpen_discrete {x.2}).mem_nhds rfl)] with z hz
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [← hz]
    rfl

/-- The zero form is its connection. -/
theorem isConnection : bundle.IsConnection (𝓡 0) (𝓡 4) isSmooth 0 where
  contMDiff := contMDiff_of_subsingleton
  equivariant _ _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  vertical _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- The torus is connected. -/
theorem connectedSpace : ConnectedSpace (FlatTorus 4) :=
  Function.Surjective.connectedSpace (fun q => ⟨_, FlatTorus.proj_lift q⟩)
    (FlatTorus.isLocalDiffeomorph_proj (d := 4) ∞).contMDiff.continuous

/-- An integral cocycle takes the value one on a fundamental cycle of the torus. -/
theorem exists_cocycle_eq_one {z : singularChain (FlatTorus 4) 4}
    (hz : IsFundamentalCycle (FlatTorus.orientation 4) z) :
    ∃ α : singularCocyclesB ℤ (FlatTorus 4) ℤ 4,
      Finsupp.linearCombination ℤ (α : singularCochain (FlatTorus 4) ℤ 4) z = 1 := by
  have := connectedSpace
  have h0 : ∀ {k : ℕ} (x : singularChain (FlatTorus 4) k),
      x ∈ singularChainsIn (FlatTorus 4) ∅ k → x = 0 := fun x hx =>
    eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set _))) hx hx
  have hcyc : ∀ c : relativeCycles (FlatTorus 4) (∅ : Set (FlatTorus 4)) 4, ∃ k : ℤ, ∃ w,
      singularChainBoundary (FlatTorus 4) 5 w = c.1 - k • z :=
    fun c => hz.exists_boundary_eq_sub_zsmul (h0 _ c.2)
  choose deg W hW using hcyc
  have huniq : ∀ (c : relativeCycles (FlatTorus 4) (∅ : Set (FlatTorus 4)) 4) (k : ℤ) w,
      singularChainBoundary (FlatTorus 4) 5 w = c.1 - k • z → deg c = k := fun c k w hw => by
    by_contra hne
    refine hz.zsmul_ne_boundary (sub_ne_zero.2 hne) (w - W c) ?_
    rw [map_sub, hw, hW c, sub_smul]
    abel
  obtain ⟨α, hα, hev⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' deg fun c c' => huniq _ _ (W c + W c')
      (by rw [map_add, hW, hW, Submodule.coe_add, add_smul]; abel)).toIntLinearMap
    (fun c hc => huniq c 0 0 (by rw [map_zero, h0 _ hc, zero_smul, sub_zero]))
    (fun w c hc => huniq c 0 w (by rw [hc, zero_smul, sub_zero]))
  refine ⟨⟨α, hα.2⟩, ?_⟩
  have hzc : z ∈ relativeCycles (FlatTorus 4) (∅ : Set (FlatTorus 4)) 4 := by
    rw [mem_relativeCycles, hz.boundary_eq_zero]
    exact Submodule.zero_mem _
  exact (hev ⟨z, hzc⟩).trans (huniq ⟨z, hzc⟩ 1 0 (by rw [map_zero, one_smul, sub_self]))

/-- The Chern–Weil form of every invariant form of the lattice is zero. -/
theorem chernWeilForm_eq_zero {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (pol : LieGroup.invariantForms (𝓡 0) Lattice 2)
    (Θ : ∀ x : X, TangentSpace IX x →L[ℝ] GroupLieAlgebra (𝓡 0) Lattice) :
    LieGroup.invariantForms.chernWeilForm (𝓡 0) IX pol Θ = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : LieGroup.chernWeilProduct (𝓡 0) IX pol Θ x = 0 := by
    ext w
    show (LieGroup.chernWeilProduct (𝓡 0) IX pol Θ x).1 w = 0
    exact pol.1.map_coord_zero (0 : Fin 2) (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  show ((2 ^ 2 : ℝ)⁻¹ • MultilinearMap.alternatization
    (LieGroup.chernWeilProduct (𝓡 0) IX pol Θ x).1) v = 0
  rw [h]
  simp

/-- A form on the base whose pullback is a Chern–Weil form of the lattice is zero. -/
theorem eq_zero_of_pullback {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] {EP HP : Type}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Lattice X} [ChartedSpace HP P.E]
    [IsManifold IP ∞ P.E] (hP : P.IsSmooth (𝓡 4) (𝓡 0) IP)
    {pol : LieGroup.invariantForms (𝓡 0) Lattice 2}
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra (𝓡 0) Lattice}
    {Ω : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP (𝓡 4) P.proj Ω =
      LieGroup.invariantForms.chernWeilForm (𝓡 0) IP pol Θ) : Ω = 0 :=
  Manifold.eq_zero_of_pullback_eq_zero P.surjective_proj
    (fun p => hP.surjective_mfderiv_proj p) (hΩ.trans (chernWeilForm_eq_zero IP pol Θ))

/-- A class of degree four of the classifying space `T⁴` has, on the classifying map of the
covering, the value one, where every invariant form has the period zero. -/
theorem exists_level_periods_ne :
    ∃ (lam : singularCohomologyB ℤ (FlatTorus 4) ℤ 4) (α : singularCocyclesB ℤ (FlatTorus 4) ℤ 4)
      (z : SmoothSimplex (𝓡 4) (FlatTorus 4) 4 →₀ ℤ),
      Submodule.Quotient.mk α = lam ∧
      IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 z) ∧
      (z.sum fun σ m => m * singularCochainMap ℤ ℤ 4 (ContinuousMap.id (FlatTorus 4))
        α.1 σ.toSingular) = 1 := by
  have : Nonempty (FlatTorus 4) := ⟨0⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ :=
    exists_smooth_retraction (n := 4) (M := FlatTorus 4)
  obtain ⟨z, -, hz⟩ := exists_isFundamentalCycle_toSingularChain hι hU hr hmem hrι
    (FlatTorus.orientation 4) (n := 3) (by simp)
  obtain ⟨α, hα⟩ := exists_cocycle_eq_one hz
  refine ⟨_, α, z, rfl, hz, ?_⟩
  rw [← hα, toSingularChain, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply]
  rfl

/-- The identity of the torus classifies the covering. -/
theorem isClassifyingMap :
    @IsPrincipalBundle.IsClassifyingMap Lattice _ _ _ (EuclideanSpace ℝ (Fin 4)) (FlatTorus 4) _ _
      inferInstance FlatTorus.proj (EuclideanSpace ℝ (Fin 4)) (FlatTorus 4) _ _
      (@MulAction.compHom _ _ _ _ rightAction _ (MulEquiv.inv' Lattice).toMonoidHom)
      bundle.proj (ContinuousMap.id (FlatTorus 4)) := by
  refine ⟨FlatTorus.isUniversalPrincipalBundle_proj 4, fun b => ?_, ContinuousMap.id _,
    fun g p => ?_, fun _ => rfl⟩
  · obtain ⟨e, hb, he⟩ := FlatTorus.isPrincipalBundle_proj 4 b
    refine ⟨e, hb, fun p hp g => ?_⟩
    show (g⁻¹⁻¹ • p : EuclideanSpace ℝ (Fin 4)) ∈ e.source ∧ e (g⁻¹⁻¹ • p) = _
    rw [inv_inv]
    exact he p hp g
  · show (g⁻¹⁻¹ • p : EuclideanSpace ℝ (Fin 4)) = g • p
    rw [inv_inv]

end ChernSimons.LatticeGroup

end

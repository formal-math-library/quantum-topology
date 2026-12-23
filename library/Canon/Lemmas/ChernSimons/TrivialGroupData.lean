/-
Universal data for the trivial group.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.TrivialGroup
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Universal data for the trivial group

For the trivial group the bundle `ℝ → ℝ` is universal, and for a real number `a` the cochain
`σ ↦ a (σ(v₁) - σ(v₀))`, extended linearly to chains of dimension three, refines the level zero.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup

/-- The segment between two smooth real functions is smooth in the parameter and the point. -/
theorem contMDiff_segment {EN HN N : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {f g : N → ℝ} (hf : ContMDiff IN 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff IN 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × N => (1 - z.1) * f z.2 + z.1 * g z.2 :=
  ((contMDiff_const.sub contMDiff_fst).mul (hf.comp contMDiff_snd)).add
    (contMDiff_fst.mul (hg.comp contMDiff_snd))

/-- The cochain `σ ↦ a (σ(v₁) - σ(v₀))` on three-chains of the line. -/
def edgeCochain (a : ℝ) : (Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 →₀ ℤ) →+ ℝ :=
  (Finsupp.linearCombination ℤ fun σ : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 =>
    a * (σ.1 (stdSimplex.vertex 1) - σ.1 (stdSimplex.vertex 0))).toAddMonoidHom

/-- The edge cochain is a cocycle. -/
theorem edgeCochain_chainBoundary (a : ℝ) (C : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 4 →₀ ℤ) :
    edgeCochain a (Manifold.chainBoundary 3 C) = 0 := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, add_zero]
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_zsmul,
      Manifold.chainBoundary_single]
    have hv : ∀ (i : Fin 5) (v : Fin 4), (σ.comap i.succAbove).1 (stdSimplex.vertex v) =
        σ.1 (stdSimplex.vertex (i.succAbove v)) := fun i v =>
      congrArg σ.1 (stdSimplex.map_vertex _ _)
    simp only [edgeCochain, map_sum, map_zsmul, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single, one_smul, hv]
    simp [Fin.succAbove, Fin.sum_univ_succ]
    ring

/-- The Chern–Weil form of the zero invariant form is zero. -/
theorem chernWeilForm_zero {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (Θ : ∀ x : X, TangentSpace IX x →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) :
    LieGroup.invariantForms.chernWeilForm (𝓡 0) IX
      (0 : LieGroup.invariantForms (𝓡 0) Unit 2) Θ = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : LieGroup.chernWeilProduct (𝓡 0) IX (0 : LieGroup.invariantForms (𝓡 0) Unit 2) Θ x =
      0 := by
    ext w
    rfl
  show ((2 ^ 2 : ℝ)⁻¹ • MultilinearMap.alternatization
    (LieGroup.chernWeilProduct (𝓡 0) IX (0 : LieGroup.invariantForms (𝓡 0) Unit 2) Θ x).1) v = 0
  rw [h]
  simp

/-- The identity of a point is universal for the trivial group. -/
theorem isUniversalPrincipalBundle [MulAction Unit Unit] :
    IsUniversalPrincipalBundle Unit (id : Unit → Unit) := by
  refine ⟨⟨PUnit, ⟨fun _ => 1, locallyFinite_of_finite _, fun _ _ => zero_le_one,
    fun x _ => finsum_unique _, fun x => by rw [finsum_unique]; exact le_rfl⟩,
    fun _ => trivialization Unit, fun _ => ⟨Set.subset_univ _, fun y _ g =>
      ⟨trivial, Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩⟩,
    fun _ _ _ => rfl, fun y y' => ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩,
    (Homeomorph.refl Unit).isQuotientMap, inferInstance⟩

/-- A fundamental cycle of a manifold without boundary has no boundary. -/
theorem hzero {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    [IsManifold (𝓡 4) ∞ X] {o : Manifold.Orientation (𝓡 4) X}
    {z : AlgebraicTopology.singularChain X 4} (hz : Manifold.IsFundamentalCycle o z) :
    AlgebraicTopology.singularChainBoundary X 4 z = 0 := by
  obtain ⟨c, hc⟩ := hz.2.1
  have hc0 : c = 0 := Finsupp.ext fun τ => by
    have h := (TopCat.toSSetObjEquiv _ _ τ (stdSimplex.vertex 0)).2
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  rw [← hc, hc0, map_zero]

/-- The universal data of the trivial group at level zero with the edge cochain. -/
@[reducible] def data (a : ℝ) [MulAction Unit Unit] :
    UniversalData (𝓡 0) Unit (id : Unit → Unit) 0 where
  EB := ℝ
  HB := ℝ
  IB := 𝓘(ℝ, ℝ)
  B := ℝ
  bundle := bundle ℝ
  EP := ℝ
  HP := ℝ
  IP := 𝓘(ℝ, ℝ)
  isSmooth := isSmooth ℝ 𝓘(ℝ, ℝ)
  connection := 0
  isConnection := isConnection ℝ 𝓘(ℝ, ℝ)
  exists_connectionMap := by
    intros
    exact ⟨fun _ => (0 : ℝ), contMDiff_const, fun _ _ => rfl,
      fun q => ContinuousLinearMap.ext fun v => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  exists_homotopy := by
    intros
    rename_i F₀ h₀ F₁ h₁
    refine ⟨fun z => (1 - z.1) * F₀ z.2 + z.1 * F₁ z.2, ⟨?_, fun g t q => ?_, fun z => ?_⟩,
      fun q => ?_, fun q => ?_⟩
    · exact contMDiff_segment h₀.1 h₁.1
    · simp only [h₀.2.1, h₁.2.1]
      rfl
    · exact ContinuousLinearMap.ext fun v => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    · simp
    · simp
  form := 0
  isFormOfLevel := by
    refine ⟨isUniversalPrincipalBundle, ?_⟩
    intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ _ Ω hΩ γ _ z hz α hα
    have h0 : Ω = 0 := Manifold.eq_zero_of_pullback_eq_zero P.surjective_proj
      (fun p => hP.surjective_mfderiv_proj p) (hΩ.trans (chernWeilForm_zero IP Θ))
    obtain ⟨β, hβ⟩ : α.1 ∈ AlgebraicTopology.singularCoboundariesB ℤ Unit ℤ 4 :=
      (Submodule.Quotient.mk_eq_zero ((AlgebraicTopology.singularCoboundariesB ℤ Unit ℤ 4).submoduleOf
        (AlgebraicTopology.singularCocyclesB ℤ Unit ℤ 4))).1 hα
    have hz' := hzero hz
    rw [h0, Manifold.chainIntegral_zero]
    have hsum : (z.sum fun σ m => m * α.1 ((TopCat.toSSet.map (TopCat.ofHom γ)).app _ σ.toSingular))
        = Finsupp.linearCombination ℤ (fun τ => β ((TopCat.toSSet.map (TopCat.ofHom γ)).app _ τ))
          (AlgebraicTopology.singularChainBoundary X 4 (Manifold.toSingularChain 4 z)) := by
      rw [← hβ]
      clear hz hz'
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd =>
        rw [Finsupp.sum_add_index' (by simp) (by intros; ring), hc, hd, map_add, map_add, map_add]
      | single σ n =>
        simp [Finsupp.sum_single_index, Manifold.toSingularChain_single,
          AlgebraicTopology.singularChainBoundary, AlgebraicTopology.singularCoboundary,
          map_sum, Finset.mul_sum, SSet.δ_naturality_apply]
        ring_nf
    rw [hz', map_zero] at hsum
    simp only [AlgebraicTopology.singularCochainMap, LinearMap.funLeft_apply]
    rw [hsum, Int.cast_zero]
  chernWeilForm := 0
  isSmoothForm := Manifold.isSmoothForm_zero
  pullback_chernWeilForm :=
    (Manifold.pullback_zero _).trans (chernWeilForm_zero 𝓘(ℝ, ℝ) 0).symm
  cocycle := 0
  cocycle_class := by
    refine ⟨ContinuousMap.const ℝ (), ⟨isUniversalPrincipalBundle, fun x => ⟨trivialization ℝ,
      trivial, fun y _ g => ⟨trivial, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩,
      ContinuousMap.const ℝ (), fun _ _ => rfl, fun _ => rfl⟩, 0, rfl, ?_⟩
    convert Submodule.zero_mem _
    ext
    simp
  cochain := edgeCochain a
  cochain_boundary C := by
    simp [edgeCochain_chainBoundary, Manifold.chainIntegral_zero]

/-- The edge of the line from nought to one, as a degenerate three-simplex. -/
def edge : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 :=
  ⟨fun x => x.1 1, Set.univ, fun x => x 1, isOpen_univ, Set.subset_univ _,
    (contDiff_apply ℝ ℝ (1 : Fin 4)).contMDiff.contMDiffOn, fun _ => rfl⟩

/-- The edge cochain takes the value `a` on the edge. -/
theorem edgeCochain_edge (a : ℝ) : edgeCochain a (Finsupp.single edge 1) = a := by
  simp only [edgeCochain, LinearMap.toAddMonoidHom_coe]
  erw [Finsupp.linearCombination_single]
  simp [edge, stdSimplex.vertex]

end ChernSimons.TrivialGroup

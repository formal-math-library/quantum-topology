/-
A level of a finite group and universal data refining it.
-/
import Canon.Lemmas.ChernSimons.CircleLevel.CyclePairing
import Canon.Lemmas.ChernSimons.FiniteLevel.Model
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.MilnorJoin.Cohomology
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.Topology.ClassifyingMap
import Canon.Lemmas.Topology.NumerableBundle
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A level of `(ℤ / 4) ^ 3`

The group cocycle `(a, b, c) ↦ -a₀ b₁ c₂` with values in `ℤ / 4`, read on Milnor's classifying
space through a path transport, has an integral lift `u`; then `-δu / 4` is an integral cocycle,
whose class is the level, and `u / 4` pulled back to the base refines it.

## Main results

* `ChernSimons.FiniteLevel.level`: the level.
* `ChernSimons.FiniteLevel.data`: universal data at the level.
-/

open Bundle MulOpposite CategoryTheory Simplicial AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.FiniteLevel

attribute [local instance] charts lieGroup

/-- Milnor's classifying space of the group. -/
abbrev classifyingSpace : Type := MilnorJoin.Base Gauge

/-- Milnor's bundle is universal. -/
theorem isUniversal : IsUniversalPrincipalBundle Gauge (MilnorJoin.proj Gauge) := by
  obtain ⟨ρ, e, he⟩ := MilnorJoin.exists_partitionOfUnity_trivialization (G := Gauge)
  exact ⟨⟨_, ρ, e, he⟩, fun g x => MilnorJoin.eq_one_of_smul_eq,
    fun x y => MilnorJoin.proj_eq_proj_iff.trans
      ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
        fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩,
    MilnorJoin.isPrincipalBundle_proj.isOpenQuotientMap.isQuotientMap, inferInstance⟩

/-- The point chosen over each point of the classifying space. -/
def chosen (x : classifyingSpace) : MilnorJoin.proj Gauge ⁻¹' {x} :=
  ⟨(MilnorJoin.surjective_proj x).choose, (MilnorJoin.surjective_proj x).choose_spec⟩

/-- The transport of Milnor's bundle relative to these points. -/
def transport : PathTransport classifyingSpace Gauge :=
  (MilnorJoin.isQuotientCoveringMap_proj Gauge).pathTransport chosen

/-- The group cocycle `(a, b, c) ↦ -a₀ b₁ c₂`. -/
def groupCocycle (a b c : Gauge) : Multiplicative (ZMod 4) :=
  Multiplicative.ofAdd (-(Multiplicative.toAdd a 0 * Multiplicative.toAdd b 1 *
    Multiplicative.toAdd c 2))

theorem groupCocycle_law (a b c d : Gauge) :
    groupCocycle (a * b) c d * groupCocycle a b (c * d) =
      groupCocycle a b c * groupCocycle a (b * c) d * groupCocycle b c d := by
  simp only [groupCocycle, ← ofAdd_add, toAdd_mul, Pi.add_apply]
  congr 1
  ring

/-- An integral lift of the cochain of the group cocycle. -/
def liftCochain : singularCochain classifyingSpace ℤ 3 := fun s =>
  ((Multiplicative.toAdd (Additive.toMul (transport.cochain₃ groupCocycle s))).val : ℤ)

theorem four_dvd (s : (TopCat.toSSet.obj (TopCat.of classifyingSpace)) _⦋4⦌) :
    (4 : ℤ) ∣ singularCoboundary ℤ classifyingSpace ℤ 3 liftCochain s := by
  have h := congrFun
    (mem_singularCocycles_iff.1 (transport.cochain₃_mem_singularCocycles groupCocycle_law)) s
  rw [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h
  have h' := congrArg (fun z : Additive (Multiplicative (ZMod 4)) =>
    Multiplicative.toAdd (Additive.toMul z)) h
  simp only [toMul_sum, toAdd_prod, toMul_zsmul, toAdd_zpow, toMul_zero, toAdd_one] at h'
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 ?_
  rw [singularCoboundary_apply_eq_sum, Int.cast_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  simp [liftCochain]

/-- The integral cocycle `-δu / 4`. -/
def levelCocycle : singularCocyclesB ℤ classifyingSpace ℤ 4 :=
  ⟨fun s => -(singularCoboundary ℤ classifyingSpace ℤ 3 liftCochain s / 4), by
    rw [mem_singularCocycles_iff]
    refine smul_right_injective _ (show (4 : ℤ) ≠ 0 by norm_num) ?_
    simp only [smul_zero]
    rw [← map_smul, show (4 : ℤ) • (fun s => -(singularCoboundary ℤ classifyingSpace ℤ 3
      liftCochain s / 4)) = -singularCoboundary ℤ classifyingSpace ℤ 3 liftCochain from
        funext fun s => by
          simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, mul_neg]
          rw [Int.mul_ediv_cancel' (four_dvd s)], map_neg]
    have := LinearMap.congr_fun
      (singularCoboundary_comp_singularCoboundary (R := ℤ) (X := classifyingSpace) (A := ℤ) 3)
      liftCochain
    rw [LinearMap.comp_apply] at this
    rw [this]
    simp⟩

theorem four_mul_levelCocycle (s : (TopCat.toSSet.obj (TopCat.of classifyingSpace)) _⦋4⦌) :
    4 * levelCocycle.1 s = -singularCoboundary ℤ classifyingSpace ℤ 3 liftCochain s := by
  show 4 * -(_ / 4) = _
  rw [mul_neg, Int.mul_ediv_cancel' (four_dvd s)]

/-- The level. -/
def level : singularCohomologyB ℤ classifyingSpace ℤ 4 := Submodule.Quotient.mk levelCocycle

/-- The Chern–Weil form of every invariant form of the group is zero. -/
theorem chernWeilForm_eq_zero {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (pol : LieGroup.invariantForms (𝓡 0) Gauge 2)
    (Θ : ∀ x : X, TangentSpace IX x →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge) :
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

/-- Every invariant form is the form of the level, all its periods being zero. -/
theorem isFormOfLevel (pol : LieGroup.invariantForms (𝓡 0) Gauge 2) :
    IsFormOfLevel (𝓡 0) Gauge (MilnorJoin.proj Gauge) level pol := by
  refine ⟨isUniversal, ?_⟩
  intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ _ Ω hΩ γ _ z hz α hα
  rw [show Ω = 0 from Manifold.eq_zero_of_pullback_eq_zero P.surjective_proj
      hP.surjective_mfderiv_proj (hΩ.trans (chernWeilForm_eq_zero pol Θ)),
    Manifold.chainIntegral_zero]
  have hz0 := CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle hz
  obtain ⟨β, hβ⟩ : α.1 - levelCocycle.1 ∈ singularCoboundariesB ℤ classifyingSpace ℤ 4 :=
    (Submodule.Quotient.eq ((singularCoboundariesB ℤ classifyingSpace ℤ 4).submoduleOf
      (singularCocyclesB ℤ classifyingSpace ℤ 4))).1 hα
  have h4 : (4 : ℤ) • (z.sum fun σ m =>
      m * singularCochainMap ℤ ℤ 4 γ α.1 σ.toSingular) = 0 := by
    rw [smul_eq_mul, Finsupp.mul_sum]
    have e : ∀ (σ : SmoothSimplex (𝓡 4) X 4) (m : ℤ),
        4 * (m * singularCochainMap ℤ ℤ 4 γ α.1 σ.toSingular) = m * singularCochainMap ℤ ℤ 4 γ
          (singularCoboundary ℤ classifyingSpace ℤ 3 ((4 : ℤ) • β - liftCochain)) σ.toSingular := by
      intro σ m
      rw [map_sub, map_smul, hβ]
      simp only [singularCochainMap_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_sub 4, four_mul_levelCocycle]
      ring
    simp only [e]
    exact CircleLevel.sum_singularCochainMap_coboundary γ _ hz0
  exact_mod_cast ((smul_eq_zero.1 h4).resolve_left (by norm_num)).symm

section Pullback

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]

/-- An integral cochain of the base of a map, as a cochain of smooth chains. -/
def pullChain {k : ℕ} (γ : C(X, classifyingSpace)) (φ : singularCochain classifyingSpace ℤ k) :
    (SmoothSimplex IX X k →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun σ => singularCochainMap ℤ ℤ k γ φ σ.toSingular

theorem pullChain_coboundary {k : ℕ} (γ : C(X, classifyingSpace))
    (φ : singularCochain classifyingSpace ℤ k) (C : SmoothSimplex IX X (k + 1) →₀ ℤ) :
    pullChain γ φ (chainBoundary k C) =
      pullChain γ (singularCoboundary ℤ classifyingSpace ℤ k φ) C := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single σ n =>
    rw [← Finsupp.smul_single_one σ n, map_smul, map_smul, map_smul, chainBoundary_single, map_sum]
    congr 1
    simp only [pullChain, map_zsmul, Finsupp.linearCombination_single, one_smul]
    rw [singularCochainMap_singularCoboundary, singularCoboundary_apply_eq_sum]
    simp only [SmoothSimplex.δ_toSingular]

omit [IsManifold IX ∞ X] in
theorem pullChain_coboundary_liftCochain (γ : C(X, classifyingSpace))
    (C : SmoothSimplex IX X 4 →₀ ℤ) :
    pullChain γ (singularCoboundary ℤ classifyingSpace ℤ 3 liftCochain) C =
      -(4 * pullChain γ levelCocycle.1 C) := by
  simp only [pullChain, Finsupp.linearCombination_apply, Finsupp.mul_sum, ← Finsupp.sum_neg]
  refine Finsupp.sum_congr fun σ _ => ?_
  simp only [singularCochainMap_apply, smul_eq_mul, mul_left_comm (4 : ℤ)]
  rw [four_mul_levelCocycle]
  ring

end Pullback

instance : RegularSpace Total := inferInstanceAs (RegularSpace total)

instance : RegularSpace Base := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x W hW => ?_
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_proj.surjective x
  obtain ⟨C, hC, hCc, hCW⟩ := exists_mem_nhds_isClosed_subset
    (isOpenQuotientMap_proj.continuous.continuousAt.preimage_mem_nhds hW)
  refine ⟨proj '' C, isOpenQuotientMap_proj.isOpenMap.image_mem_nhds hC, ?_,
    Set.image_subset_iff.2 hCW⟩
  rw [← isOpenQuotientMap_proj.isQuotientMap.isClosed_preimage]
  have h : proj ⁻¹' (proj '' C) = ⋃ g : Gaugeᵐᵒᵖ, (g • ·) ⁻¹' C := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨c, hc, hcw⟩ => ?_,
      fun ⟨g, hg⟩ => ⟨g • w, hg, isQuotientCoveringMap_proj.map_smul g⟩⟩
    obtain ⟨g, hg⟩ := isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 hcw
    refine ⟨g, ?_⟩
    have hg' : g • w = c := hg
    rw [hg']
    exact hc
  rw [h]
  exact isClosed_iUnion_of_finite fun g => hCc.preimage (continuous_const_smul g)

/-- The bundle is principal for the left action through inverses. -/
theorem isPrincipalBundle_left :
    letI : MulAction Gauge bundle.E := MulAction.compHom bundle.E (MulEquiv.inv' Gauge).toMonoidHom
    IsPrincipalBundle Gauge bundle.proj := by
  intro b
  obtain ⟨e, hb, he⟩ := bundle.exists_trivialization b
  refine ⟨e, hb, fun p hp g => ?_⟩
  have hsrc : op g⁻¹ • p ∈ e.source := by
    rw [e.mem_source, bundle.proj_smul]
    exact e.mem_source.1 hp
  refine ⟨hsrc, Prod.ext ?_ (he p hp g⁻¹)⟩
  show (e (op g⁻¹ • p)).1 = (e p).1
  rw [e.coe_fst hsrc, e.coe_fst hp, bundle.proj_smul]

theorem exists_classifying : ∃ γ : C(Base, classifyingSpace),
    letI : MulAction Gauge bundle.E := MulAction.compHom bundle.E (MulEquiv.inv' Gauge).toMonoidHom
    IsPrincipalBundle.IsClassifyingMap Gauge (MilnorJoin.proj Gauge) bundle.proj γ :=
  letI : MulAction Gauge bundle.E := MulAction.compHom bundle.E (MulEquiv.inv' Gauge).toMonoidHom
  letI := TopologicalSpace.metrizableSpaceMetric Base
  isUniversal.exists_isClassifyingMap isPrincipalBundle_left

/-- A classifying map of the bundle. -/
def classifying : C(Base, classifyingSpace) := exists_classifying.choose

/-- The universal data at the level. -/
@[reducible] def data : UniversalData (𝓡 0) Gauge (MilnorJoin.proj Gauge) level where
  EB := Slots
  HB := Slots
  IB := 𝓘(ℝ, Slots)
  B := Base
  bundle := bundle
  EP := Slots
  HP := Slots
  IP := 𝓘(ℝ, Slots)
  isSmooth := isSmooth
  connection := 0
  isConnection := isConnection
  exists_connectionMap := by
    intros
    rename_i hQ A _
    obtain ⟨F, hF, hFg⟩ := exists_map hQ
    exact ⟨F, hF, hFg, fun q => ContinuousLinearMap.ext fun v =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  exists_homotopy := by
    intros
    rename_i F₀ h₀ F₁ h₁
    obtain ⟨K, hK, hKg, hK0, hK1⟩ := exists_path h₀.1 h₁.1 h₀.2.1 h₁.2.1
    exact ⟨K, ⟨hK, hKg, fun z => ContinuousLinearMap.ext fun v =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, hK0, hK1⟩
  form := 0
  isFormOfLevel := isFormOfLevel 0
  chernWeilForm := 0
  isSmoothForm := Manifold.isSmoothForm_zero
  pullback_chernWeilForm :=
    (Manifold.pullback_zero _).trans (chernWeilForm_eq_zero 0 0).symm
  cocycle := ⟨pullChain classifying levelCocycle.1, LinearMap.mem_ker.2 (LinearMap.ext fun C => by
    show pullChain classifying levelCocycle.1 (chainBoundary 4 C) = 0
    rw [pullChain_coboundary, mem_singularCocycles_iff.1 levelCocycle.2]
    simp [pullChain, Finsupp.linearCombination_apply, map_zero])⟩
  cocycle_class := by
    refine ⟨classifying, exists_classifying.choose_spec, levelCocycle, rfl, ?_⟩
    convert Submodule.zero_mem _
    exact sub_self _
  cochain :=
    { toFun := fun C => (pullChain classifying liftCochain C : ℝ) / 4
      map_zero' := by simp
      map_add' := fun C D => by simp [add_div] }
  cochain_boundary C := by
    show (pullChain classifying liftCochain (chainBoundary 3 C) : ℝ) / 4 = _
    rw [pullChain_coboundary, Manifold.chainIntegral_zero, zero_sub,
      pullChain_coboundary_liftCochain]
    push_cast
    ring

end ChernSimons.FiniteLevel

end

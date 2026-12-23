import Canon.Algebra.Vertex.FreeBoson.TwistedState
import Canon.Algebra.Vertex.Orbifold.Basic.Sanity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section

open Complex Set TopologicalRecursion ConformalFieldTheory MeasureTheory
open scoped Real ContDiff Manifold Topology

namespace RiemannSurface

variable {X H : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [AddCommGroup H]

/-- Along a constant loop every form has period `0`. -/
theorem integralAlong_const_loop (η : X → ℂ) (x₀ : X) : integralAlong η (fun _ => x₀) = 0 := by
  simp only [integralAlong, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, Function.comp_def, deriv_const', mul_zero,
      intervalIntegral.integral_zero]

/-- The zero form is a `dg_C` exactly for the cycles `C` with `#(D, C) = 0` for every `D`. -/
theorem isCycleForm_zero_iff (Q : X) (ι : H →+ H →+ ℤ) (loop : H → ℝ → X) (C : H →₀ ℂ) :
    IsCycleForm Q ι loop C 0 ↔ ∀ D, (C.sum fun k a => a * (ι D k : ℂ)) = 0 := by
  have hc (p : X) : chartCoeff (0 : X → ℂ) p = fun _ => 0 := by funext z; simp only [chartCoeff,
      Pi.zero_apply, extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, PartialHomeomorph.coe_toPartialEquiv_symm,
      OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, zero_mul]
  refine ⟨fun h D => ?_, fun h => ⟨fun p => ?_, fun p _ => ?_, fun D => ?_⟩⟩
  · rw [← h.2.2 D]; simp only [integralAlong, Pi.zero_apply, extChartAt,
      OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
      PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph, zero_mul,
      intervalIntegral.integral_zero]
  · rw [hc]; exact analyticAt_const.meromorphicAt
  · rw [hc, meromorphicOrderAt_const]; simp only [↓reduceIte, le_top]
  · rw [h D]; simp only [integralAlong, Pi.zero_apply, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, zero_mul, intervalIntegral.integral_zero]

/-- If some `D` meets `C` (`#(D, C) ≠ 0`) and every loop is constant, no form is a `dg_C`. -/
theorem not_isCycleForm_of_const_loop (Q x₀ : X) (ι : H →+ H →+ ℤ) (C : H →₀ ℂ)
    (hC : ∃ D, (C.sum fun k a => a * (ι D k : ℂ)) ≠ 0) (η : X → ℂ) :
    ¬ IsCycleForm Q ι (fun _ _ => x₀) C η := by
  rintro ⟨-, -, h⟩
  obtain ⟨D, hD⟩ := hC
  exact hD ((h D).symm.trans (integralAlong_const_loop η x₀))

/-- On `ℂ` the coefficient of `dz` in every chart is `1`. -/
theorem chartCoeff_one (p : ℂ) : chartCoeff (fun _ : ℂ => (1 : ℂ)) p = fun _ => 1 := by
  funext z
  simp only [chartCoeff, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, deriv_id, mul_one]

/-- The derivative of the straight path `t ↦ t v`. -/
theorem deriv_ofReal_mul (v : ℂ) (t : ℝ) : deriv (fun t : ℝ => (t : ℂ) * v) t = v := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const v).deriv
  simp only [id, ofReal_one, one_mul] at h
  exact h

/-- Orientation of (7.104): on `ℂ`, `dz` is a `dg_{C₀}` for loops whose `D`-period is `#(D, C₀)`:
`∮_D dg_C = #(D, C)`, not `#(C, D)`. -/
theorem isCycleForm_dz (Q : ℂ) (ι : H →+ H →+ ℤ) (C₀ : H) :
    IsCycleForm Q ι (fun D t => (t : ℂ) * (ι D C₀ : ℂ)) (Finsupp.single C₀ 1) fun _ => 1 := by
  refine ⟨fun p => ?_, fun p _ => ?_, fun D => ?_⟩
  · rw [chartCoeff_one]; exact analyticAt_const.meromorphicAt
  · rw [chartCoeff_one, meromorphicOrderAt_const]; simp only [one_ne_zero, ↓reduceIte, Std.le_refl]
  · rw [Finsupp.sum_single_index (by simp only [zero_mul])]
    simp only [integralAlong, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, one_mul, deriv_ofReal_mul, intervalIntegral.integral_const, sub_zero,
      one_smul]

/-- The zero mode is a mode of the zero cycle. -/
theorem zero_mem_cycleModes (c : BoundaryCoordinates X 1) (ι : H →+ H →+ ℤ) (loop : H → ℝ → X) :
    (0 : LaurentSeries ℂ) ∈ cycleModes c ι loop 0 := by
  refine ⟨0, (isCycleForm_zero_iff _ ι loop 0).2 fun D => by simp only [Finsupp.sum_zero_index], 0,
      by simp only [CharP.cast_eq_zero, neg_zero, map_zero, HahnSeries.coeff_zero, implies_true],
    Filter.Eventually.of_forall fun w => ?_⟩
  simp only [map_zero, CharP.cast_eq_zero, sub_zero, HahnSeries.coeff_zero, zpow_natCast, zero_mul,
      Pi.zero_apply, extChartAt, OpenPartialHomeomorph.extend, Fin.isValue,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, hasSum_zero]

/-- With constant loops, a cycle meeting some `D` has no mode. -/
theorem cycleModes_eq_empty_of_const_loop (c : BoundaryCoordinates X 1) (x₀ : X)
    (ι : H →+ H →+ ℤ) (C : H →₀ ℂ) (hC : ∃ D, (C.sum fun k a => a * (ι D k : ℂ)) ≠ 0) :
    cycleModes c ι (fun _ _ => x₀) C = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨η, hη, _⟩ =>
    not_isCycleForm_of_const_loop _ x₀ ι C hC η hη

/-- The zero mode is an integral mode of the zero cycle (`u = 1 = exp(2πi · 0)`). -/
theorem zero_mem_integralCycleModes (c : BoundaryCoordinates X 1) (ι : H →+ H →+ ℤ)
    (loop : H → ℝ → X) : (0 : LaurentSeries ℂ) ∈ integralCycleModes c ι loop 0 := by
  refine ⟨fun _ => 1, fun _ => 0, fun p _ => ⟨one_ne_zero, mdifferentiableAt_const⟩, ?_, ?_, ?_⟩
  rotate_left
  · exact ⟨0, by simp only [CharP.cast_eq_zero, neg_zero, HahnSeries.coeff_zero, implies_true],
      Filter.Eventually.of_forall fun w => by simp only [CharP.cast_eq_zero, sub_zero,
      HahnSeries.coeff_zero, zpow_natCast, zero_mul, hasSum_zero]⟩
  · exact Filter.Eventually.of_forall fun w => by simp only [mul_zero, exp_zero]
  have h0 : (fun p : X => deriv ((fun _ : X => (1 : ℂ)) ∘ (extChartAt 𝓘(ℂ) p).symm)
      (extChartAt 𝓘(ℂ) p p) / (2 * π * I * 1)) = 0 := by
    funext p; simp only [extChartAt, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
        PartialHomeomorph.coe_toPartialEquiv_symm,
        OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, Function.comp_def,
        PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph,
        deriv_const', mul_one, zero_div, Pi.zero_apply]
  rw [h0, isCycleForm_zero_iff]
  intro D
  rw [Finsupp.sum_single_index (by simp only [map_zero, Int.cast_zero,
      mul_zero])]; simp only [map_zero, Int.cast_zero, mul_zero]

/-- With constant loops, an integral cycle meeting some `D` has no integral mode. -/
theorem integralCycleModes_eq_empty_of_const_loop (c : BoundaryCoordinates X 1) (x₀ : X)
    (ι : H →+ H →+ ℤ) (C : H) (hC : ∃ D, ι D C ≠ 0) :
    integralCycleModes c ι (fun _ _ => x₀) C = ∅ := by
  obtain ⟨D, hD⟩ := hC
  refine eq_empty_of_forall_notMem fun G hG => ?_
  obtain ⟨u, g, -, hη, -⟩ := hG
  exact not_isCycleForm_of_const_loop _ x₀ ι _
    ⟨D, by rw [Finsupp.sum_single_index (by simp only [zero_mul])]; simpa only [one_mul, ne_eq,
        Int.cast_eq_zero] using hD⟩ _ hη

end RiemannSurface

namespace VertexOperator

variable {V X H : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [AddCommGroup H] {g : ℕ} {J : VertexOperator ℂ V}
  {c : BoundaryCoordinates X 1} {ι : H →+ H →+ ℤ} {loop : H → ℝ → X}

/-- In genus zero there are no loop momenta: the chiral states are the vacuum states. -/
theorem chiralStates_genus_zero (A : Fin 0 → H) (p : Fin 0 → ℂ) :
    chiralStates J c ι loop A p = vacuumSpace J c := by
  simp only [chiralStates, le_iInf_iff, IsEmpty.forall_iff, inf_of_le_left]

/-- (7.108): `a[g_i]` acts on a chiral state by its loop momentum `p_i`. -/
theorem apply_smear_of_mem_chiralStates {A : Fin g → H} {p : Fin g → ℂ} {s : Module.Dual ℂ V}
    (hs : s ∈ chiralStates J c ι loop A p) {i : Fin g} {G : LaurentSeries ℂ}
    (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i)) (v : V) :
    s (smear J G v) = p i * s v := by
  have h := (Submodule.mem_inf.1 hs).2
  simp only [Submodule.mem_iInf] at h
  simpa only [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (· v) (Module.End.mem_eigenspace_iff.1 (h i G hG))

/-- Chiral states of different loop momenta around a cycle with a mode are independent. -/
theorem chiralStates_inf_eq_bot {A : Fin g → H} {p p' : Fin g → ℂ} {i : Fin g}
    {G : LaurentSeries ℂ} (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i))
    (hp : p i ≠ p' i) : chiralStates J c ι loop A p ⊓ chiralStates J c ι loop A p' = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hs
  rw [Submodule.mem_bot]
  ext v
  have e : (p i - p' i) * s v = 0 := by
    rw [sub_mul, ← apply_smear_of_mem_chiralStates h1 hG, ← apply_smear_of_mem_chiralStates h2 hG,
      sub_self]
  simpa only [LinearMap.zero_apply, mul_eq_zero, sub_ne_zero.2 hp, false_or] using e

end VertexOperator

namespace FreeBoson

section ChiralFamily

variable {V' X H : Type*} [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [AddCommGroup H] {g : ℕ} {Jb : VertexOperator ℂ V'}
  {c : BoundaryCoordinates X 1} {ι : H →+ H →+ ℤ} {loop : H → ℝ → X}

/-- `ā[ḡ_i]` acts on an antiholomorphic chiral state by its loop momentum `p̄_i`, through the
conjugate mode `ḡ_i` (coefficients conjugated), not through `g_i`. -/
theorem apply_smear_conj_of_mem_antichiralStates {A : Fin g → H} {p : Fin g → ℂ}
    {s : Module.Dual ℂ V'} (hs : s ∈ VertexOperator.antichiralStates Jb c ι loop A p) {i : Fin g}
    {G : LaurentSeries ℂ} (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i)) (v : V') :
    s (VertexOperator.smear Jb (G.map (starRingEnd ℂ)) v) = p i * s v := by
  have h := (Submodule.mem_inf.1 hs).2
  simp only [Submodule.mem_iInf] at h
  simpa only [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (· v) (Module.End.mem_eigenspace_iff.1 (h i G hG))

/-- Antiholomorphic chiral states of different loop momenta around a cycle with a mode are
independent. -/
theorem antichiralStates_inf_eq_bot {A : Fin g → H} {p p' : Fin g → ℂ} {i : Fin g}
    {G : LaurentSeries ℂ} (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i))
    (hp : p i ≠ p' i) :
    VertexOperator.antichiralStates Jb c ι loop A p ⊓
      VertexOperator.antichiralStates Jb c ι loop A p' = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hs
  rw [Submodule.mem_bot]
  ext v
  have e : (p i - p' i) * s v = 0 := by
    rw [sub_mul, ← apply_smear_conj_of_mem_antichiralStates h1 hG,
      ← apply_smear_conj_of_mem_antichiralStates h2 hG, sub_self]
  simpa only [LinearMap.zero_apply, mul_eq_zero, sub_ne_zero.2 hp, false_or] using e

/-- In genus zero the antiholomorphic chiral states are the states annihilated by every
`ā[f̄_-]`, `f_- ∈ H⁰(Σ - Q)`. -/
theorem antichiralStates_genus_zero (A : Fin 0 → H) (p : Fin 0 → ℂ) :
    VertexOperator.antichiralStates Jb c ι loop A p =
      ⨅ f ∈ RiemannSurface.laurentSubspace c,
        LinearMap.ker (VertexOperator.smear Jb (f.map (starRingEnd ℂ))).dualMap := by
  simp only [VertexOperator.antichiralStates, le_iInf_iff, IsEmpty.forall_iff, inf_of_le_left]

end ChiralFamily

variable {ι : Type} {X : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Restricting to all configurations changes nothing. -/
theorem restrictPathIntegral_univ (P : PathIntegral ι X) : restrictPathIntegral P univ = P := by
  cases P; simp only [restrictPathIntegral, Measure.restrict_univ]

/-- The `n`-point functions of a restricted path integral are integrals over `S`. -/
theorem nPointFunction_restrictPathIntegral (P : PathIntegral ι X) (S : Set P.Config) {n : ℕ}
    (q : Fin n → ι) (z : Fin n → X) : nPointFunction (restrictPathIntegral P S) q z =
      ∫ φ, ∏ i, P.vertex (q i) (z i) φ ∂(P.measure.restrict S) :=
  rfl

/-- Configurations that do not occur contribute nothing. -/
theorem nPointFunction_restrictPathIntegral_empty (P : PathIntegral ι X) {n : ℕ} (q : Fin n → ι)
    (z : Fin n → X) : nPointFunction (restrictPathIntegral P ∅) q z = 0 := by
  rw [nPointFunction_restrictPathIntegral, Measure.restrict_empty, integral_zero_measure]

/-- In genus zero there is one twist structure, carried by every configuration. -/
theorem restrictPathIntegral_genus_zero (P : PathIntegral ι X)
    (twist : P.Config → TwistStructure 0) (s : TwistStructure 0) :
    restrictPathIntegral P (twist ⁻¹' {s}) = P := by
  rw [show twist ⁻¹' {s} = univ from eq_univ_of_forall fun φ => Subsingleton.elim (twist φ) s,
    restrictPathIntegral_univ]

/-- In genus zero the twist-structure states are the states of the whole theory. -/
theorem nonempty_twistStructureStates_genus_zero [TopologicalSpace X] [ChartedSpace ℂ X]
    (P : PathIntegral ι X)
    (twist : P.Config → TwistStructure 0) (c : BoundaryCoordinates X 1)
    (R : CFT.RadialQuantization ι K) :
    Nonempty (TwistStructureStates P twist c R) ↔ Nonempty (CFT.SurfaceState P c R) := by
  constructor
  · rintro ⟨S⟩; exact ⟨restrictPathIntegral_genus_zero P twist default ▸ S default⟩
  · rintro ⟨T⟩; exact ⟨fun s => (restrictPathIntegral_genus_zero P twist s).symm ▸ T⟩

/-- In genus zero `|Σ⟩` is its single twist-structure state. -/
theorem TwistStructureStates.total_genus_zero [TopologicalSpace X] [ChartedSpace ℂ X]
    {P : PathIntegral ι X}
    {twist : P.Config → TwistStructure 0} {c : BoundaryCoordinates X 1}
    {R : CFT.RadialQuantization ι K} (S : TwistStructureStates P twist c R) :
    S.total = (S default).state := by
  unfold TwistStructureStates.total
  exact Fintype.sum_eq_single default fun s hs => absurd (Subsingleton.elim s default) hs

/-- `⟨0|Σ; σ_N⟩` is the twist correlator `⟨∏_k σ_{i_k + 1}(z_k, z̄_k)⟩` of (7.60). -/
theorem nPointFunction_twistInsertion (P : PathIntegral ι X)
    (twistAt : P.Config → X → Option (Fin 2)) {N : ℕ} (i : Fin N → Fin 2) (z : Fin N → X) :
    nPointFunction (restrictPathIntegral P (twistInsertionConfigs twistAt i z))
        (Fin.elim0 : Fin 0 → ι) Fin.elim0 =
      (twistCorrelator ({ Config := P.Config, measure := P.measure, twistAt := twistAt } :
        OrbifoldPathIntegral X) i z : ℂ) := by
  rw [nPointFunction_restrictPathIntegral]
  simp only [twistInsertionConfigs, ne_eq, Finset.univ_eq_empty, Finset.prod_empty, integral_const,
      MeasurableSet.univ, measureReal_restrict_apply, univ_inter, real_smul, mul_one,
      twistCorrelator]

/-- With no twist fields anywhere, `|Σ; σ_0⟩` is a state of the whole theory. -/
theorem nonempty_twistInsertedState_none [TopologicalSpace X] [ChartedSpace ℂ X]
    (P : PathIntegral ι X)
    (c : BoundaryCoordinates X 1) (R : CFT.RadialQuantization ι K) :
    Nonempty (TwistInsertedState P (fun _ _ => none) (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 c R) ↔
      Nonempty (CFT.SurfaceState P c R) := by
  have h : twistInsertionConfigs (fun (_ : P.Config) (_ : X) => (none : Option (Fin 2)))
      (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → X) = univ := by
    ext φ; simp only [twistInsertionConfigs, reduceCtorEq, IsEmpty.forall_iff, ne_eq, imp_self,
        implies_true, and_self, ofPred_true, mem_univ]
  have e := (congrArg (restrictPathIntegral P) h).trans (restrictPathIntegral_univ P)
  constructor
  · rintro ⟨S⟩; exact ⟨e ▸ S.toSurfaceState⟩
  · rintro ⟨T⟩; exact ⟨⟨⟨0, rfl⟩, fun k => k.elim0, e.symm ▸ T⟩⟩

/-- The choice made for `N` odd: `|Σ; σ_N⟩` is recorded only for `N` even (its untwisted-sector
case); for `N` odd there is no such state, rather than the zero functional. -/
theorem isEmpty_twistInsertedState_of_not_even [TopologicalSpace X] [ChartedSpace ℂ X]
    (P : PathIntegral ι X) (twistAt : P.Config → X → Option (Fin 2)) {N : ℕ} (i : Fin N → Fin 2)
    (z : Fin N → X) (c : BoundaryCoordinates X 1) (R : CFT.RadialQuantization ι K)
    (hN : ¬ Even N) : IsEmpty (TwistInsertedState P twistAt i z c R) :=
  ⟨fun S => hN S.even⟩

/-- No twist field sits at the puncture `Q`: the insertions avoid the closed coordinate disc. -/
theorem TwistInsertedState.ne_point [TopologicalSpace X] [ChartedSpace ℂ X]
    {P : PathIntegral ι X} {twistAt : P.Config → X → Option (Fin 2)} {N : ℕ} {i : Fin N → Fin 2}
    {z : Fin N → X} {c : BoundaryCoordinates X 1} {R : CFT.RadialQuantization ι K}
    (S : TwistInsertedState P twistAt i z c R) (k : Fin N) : z k ≠ c.point 0 := by
  intro h
  have h0 : (c.coord 0).symm 0 = c.point 0 := by
    rw [← c.coord_point 0]; exact (c.coord 0).left_inv (c.point_mem 0)
  exact S.notMem_disc k ⟨0, Metric.mem_closedBall_self zero_le_one, h0.trans h.symm⟩

/-- The hole at `0` of the plane with the identity coordinate. -/
def planeBoundary : BoundaryCoordinates ℂ 1 where
  point _ := 0
  coord _ := OpenPartialHomeomorph.refl ℂ
  coord_mem _ := by
    rw [← chartAt_self_eq (H := ℂ) (x := (0 : ℂ))]
    exact IsManifold.chart_mem_maximalAtlas 0
  point_mem _ := mem_univ _
  coord_point _ := rfl
  closedBall_subset _ := subset_univ _
  pairwise_disjoint i j h := (h (Subsingleton.elim i j)).elim

/-- The radial quantization on the line `ℂ` with unit vacuum `1` and every field operator zero. -/
def lineRadialQuantization : CFT.RadialQuantization Unit ℂ where
  vacuum := 1
  norm_vacuum := norm_one
  op _ _ := 0
  corr l := inner ℂ (1 : ℂ)
    (((l.mergeSort fun p q => decide (CFT.radialTime q.2 ≤ CFT.radialTime p.2)).map
      (fun _ => (0 : Module.End ℂ ℂ))).prod 1)
  corr_eq _ _ _ := rfl

/-- The path integral on `ℂ` with one configuration and the zero measure. -/
def zeroPathIntegral : PathIntegral Unit ℂ := ⟨Unit, 0, fun _ _ _ => 0⟩

/-- Degenerate witness of `TwistInsertedState`: no twist fields (`N = 0`), the zero path integral
on the plane, and the zero state. The fields are jointly satisfiable; this is not the source's
object (the `ℤ₂`-orbifold boson with `N` twist fields on a Riemann surface). -/
def zeroTwistInsertedState : TwistInsertedState zeroPathIntegral (fun _ _ => none)
    (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 planeBoundary lineRadialQuantization where
  even := ⟨0, rfl⟩
  notMem_disc k := k.elim0
  toSurfaceState :=
    { state := 0
      nPointFunction_eq _ _ _ _ _ := by
        rw [LinearMap.zero_apply, nPointFunction_restrictPathIntegral,
          show zeroPathIntegral.measure = 0 from rfl, Measure.restrict_zero,
          integral_zero_measure] }

/-- The ground state `σ_{j+1}` has wavefunctional `Φ^i = δ_ij`. -/
theorem twistedWavefunctional_twistField (j i : Fin 2) (l : ℕ ⊕ ℕ → ℂ) :
    ZTwoOrbifold.twistedWavefunctional (ZTwoOrbifold.twistField j) i l =
      if j = i then 1 else 0 := by
  rw [ZTwoOrbifold.twistedWavefunctional, ZTwoOrbifold.twistField, Finsupp.single_apply]
  split_ifs <;> simp only [one_div, map_one, map_zero]

/-- `a_{-1/2} ā_{-1/2} σ` has wavefunctional `(λ_{1/2} / 2)(λ̄_{1/2} / 2)`: half-integer modes. -/
theorem twistedWavefunctional_twistPartner (i : Fin 2) (l : ℕ ⊕ ℕ → ℂ) :
    ZTwoOrbifold.twistedWavefunctional (ZTwoOrbifold.twistPartner i) i l =
      l (Sum.inl 0) * l (Sum.inr 0) / 4 := by
  simp only [ZTwoOrbifold.twistedWavefunctional, one_div, ZTwoOrbifold.twistPartner,
      Finsupp.single_eq_same, map_mul, MvPolynomial.eval_X, Sum.elim_inl, id_eq,
      CharP.cast_eq_zero, zero_add, Sum.elim_inr]; ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {n : ℕ}

/-- `E_t` of (7.121) is the twisted prime form of (7.48) at `τ_gg = 0` and without the integral over
the twisted handle (`a = 0`), where the factor `exp[iπ ∫_w^z ω_g - ½ iπ τ_gg]` is `1`: (7.121) prints
the quotient of the prime forms without that factor. -/
theorem twistedChiralPropagator_eq_twistedPrimeForm (E : PrimeFormData Y n) (ι : Y → Y)
    (z w : Y) : twistedChiralPropagator E ι z w = twistedPrimeForm E.primeForm ι 0 0 z w := by
  simp only [twistedChiralPropagator, twistedPrimeForm, Pi.zero_apply, sub_zero, mul_zero, exp_zero,
    mul_one]

/-- `E_t(z, w) E_t(z, ι w) = 1` for an involution, where the prime forms do not vanish. -/
theorem twistedChiralPropagator_mul_involution (E : PrimeFormData Y n) {ι : Y → Y}
    (hι : Function.Involutive ι) {z w : Y} (h1 : E.primeForm z w ≠ 0)
    (h2 : E.primeForm z (ι w) ≠ 0) :
    twistedChiralPropagator E ι z w * twistedChiralPropagator E ι z (ι w) = 1 := by
  simp only [twistedChiralPropagator, hι w]
  rw [div_mul_div_comm, mul_comm (E.primeForm z w), div_self (mul_ne_zero h2 h1)]

/-- For the trivial involution the twisted propagator is `1` where `E` does not vanish. -/
theorem twistedChiralPropagator_id (E : PrimeFormData Y n) {z w : Y} (h : E.primeForm z w ≠ 0) :
    twistedChiralPropagator E id z w = 1 :=
  div_self h

end FreeBoson

namespace RationalCFT

variable {k ι H G W : Type*} [Field k] [Finite ι] [AddCommGroup H] [Module k H] [Group G]
  [Finite G] [DecidableEq G] [AddCommGroup W] [Module k W]

/-- A theory with two chiral-algebra representations is not holomorphic, so it underlies no
holomorphic orbifold. -/
theorem isEmpty_holomorphicOrbifold_bool : IsEmpty (HolomorphicOrbifold k Bool H G W) :=
  ⟨fun O => absurd ((O.isHolomorphic true).trans (O.isHolomorphic false).symm) (by decide)⟩

/-- The `G`-invariant states of the holomorphic theory lie in the orbifold Hilbert space. -/
theorem HolomorphicOrbifold.untwisted_mem_hilbertSpace (O : HolomorphicOrbifold k ι H G W)
    {x : H} (hx : x ∈ O.symmetry.ρ.invariants) : (O.untwisted x : W) ∈ O.sectors.hilbertSpace := by
  rw [Orbifold.TwistedSectors.hilbertSpace, Representation.mem_invariants]
  intro g
  rw [← O.untwisted_map, (Representation.mem_invariants _ _).1 hx g]

/-- The sector decomposition with untwisted sector `H` and every twisted sector zero:
with it the orbifold Hilbert space would be `H^G` alone. -/
def untwistedOnlySectors (ρ : Representation k G H) : Orbifold.TwistedSectors k G H where
  ρ := ρ
  sector g := if g = 1 then ⊤ else ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun i => by
      by_cases hi : i = 1
      · subst hi
        simp only [if_true]
        refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => ?_)
        simp only [hj, ↓reduceIte, Std.le_refl]
      · simp only [hi, ↓reduceIte, ne_eq, disjoint_bot_left])
    (eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 1 (by simp only [↓reduceIte,
        Submodule.mem_top]))
  map_sector g h := by
    by_cases hg : g = 1
    · subst hg
      simp only [mul_one, mul_inv_cancel, if_true]
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact fun y => ⟨ρ h⁻¹ y, by simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
          map_one, Module.End.one_apply]⟩
    · have : h * g * h⁻¹ ≠ 1 := fun e => hg (by simpa only [mul_inv_eq_one, mul_eq_left] using e)
      simp only [hg, ↓reduceIte, Submodule.map_bot, this]

/-- For a nontrivial group the untwisted-only sectors are not the sectors of any holomorphic
orbifold: the orbifold is not `H^G` with every twisted sector dropped. -/
theorem HolomorphicOrbifold.sectors_ne_untwistedOnlySectors [Nontrivial G]
    (O : HolomorphicOrbifold k ι H G H) (ρ : Representation k G H) :
    O.sectors ≠ untwistedOnlySectors ρ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  apply O.sector_ne_bot g
  rw [h]
  simp only [untwistedOnlySectors, hg, ↓reduceIte]

/-- The twisted sectors of the trivial group on `ℚ`, the single (untwisted) sector `ℚ`. -/
def lineSectors : Orbifold.TwistedSectors ℚ Unit ℚ where
  ρ := Representation.trivial ℚ Unit ℚ
  sector _ := ⊤
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_subsingleton _) iSup_const
  map_sector _ _ := by simp only [Representation.isTrivial_def, Submodule.map_top,
      LinearMap.range_id]

/-- Degenerate witness: the one-label theory on the line `ℚ`, holomorphic, orbifolded by the
trivial group with the single (untwisted) sector `ℚ`. The fields are jointly satisfiable;
this is not the source's example (the level-one `E₈` WZW model and its orbifolds). -/
def lineOrbifold : HolomorphicOrbifold ℚ Unit ℚ Unit ℚ where
  theory := unitCFT
  isHolomorphic _ := rfl
  symmetry :=
    { ρ := Representation.trivial ℚ Unit ℚ
      perm := 1
      perm_vacuum _ := rfl
      fusion_perm _ _ _ _ := rfl
      map_sector _ _ _ := by simp only [Representation.isTrivial_def, unitCFT, Submodule.map_top,
          LinearMap.range_id, MonoidHom.one_apply, Equiv.Perm.coe_one, id_eq]
      commute_virasoro _ _ _ := Commute.zero_right _ }
  sectors := lineSectors
  sector_ne_bot _ := top_ne_bot
  untwisted := (LinearEquiv.ofTop ⊤ rfl).symm
  untwisted_map _ _ := rfl

end RationalCFT

end

import Canon.RepresentationTheory.Lie.GKModule
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# `K`-finite elements of the archimedean Hecke algebra

The elements of the archimedean Hecke algebra `H(G, K)` are `K`-finite. So are the vectors that they
fix, and on a compact group `G = K` they take the smooth functions to a finite-dimensional space.

An idempotent with a continuous density on the compact group `K` is `K`-finite of itself. The
density `c` solves the integral equation `f(x) = ∫ c(y⁻¹ x) f(y) dy`, and so do its translates; by
the theorem of Arzelà and Ascoli the solutions form a finite-dimensional space.

## Main results

* `ComplementaryLemmas.finiteDimensional_span_of_integral_eq`: the continuous solutions of an integral
  equation on a compact space span a finite-dimensional space.
* `ComplementaryLemmas.isKFinite_of_integral_mul_eq`: an idempotent with a continuous density is
  `K`-finite.
* `ComplementaryLemmas.finiteDimensional_span_translate_apply`: the vectors `π(S) v` of a module over
  `H(G, K)` are `K`-finite.
* `ComplementaryLemmas.finiteDimensional_span_translateRight`: so are the smooth functions that are fixed
  by an element of `H(G, K)`.
* `ComplementaryLemmas.finiteDimensional_range_regularAct`: on a compact group the elements of `H(G, K)`
  take the smooth functions to a finite-dimensional space.
-/

open MeasureTheory BoundedContinuousFunction
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

section IntegralEquation

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A parametric integral of a continuous function over a compact space is continuous. -/
theorem continuous_integral_of_compactSpace {Y : Type*} [TopologicalSpace Y] (k : C(Y × X, ℂ)) :
    Continuous fun y => ∫ x, k (y, x) ∂μ := by
  have hi : ∀ f : C(X, ℂ), Integrable f μ := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : Continuous fun f : C(X, ℂ) => ∫ x, f x ∂μ := by
    refine (LipschitzWith.of_dist_le_mul (K := (μ Set.univ).toNNReal) fun f g => ?_).continuous
    rw [dist_eq_norm, ← integral_sub (hi f) (hi g), mul_comm]
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => ?_)
    exact ((f - g).norm_coe_le_norm x).trans (dist_eq_norm f g).ge
  exact h.comp k.curry.continuous

/-- Continuous solutions of `f(x) = ∫ k(x, y) f(y) dy` on a compact space, with a continuous kernel,
span a finite-dimensional space. -/
theorem finiteDimensional_span_of_integral_eq {k : C(X × X, ℂ)} {S : Set (X →ᵇ ℂ)}
    (hS : ∀ f ∈ S, ∀ x, f x = ∫ y, k (x, y) * f y ∂μ) :
    FiniteDimensional ℂ (Submodule.span ℂ S) := by
  have hi : ∀ (f : X →ᵇ ℂ) (x : X), Integrable (fun y => k (x, y) * f y) μ := fun f x =>
    ((k.continuous.comp (Continuous.prodMk_right x)).mul
      f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set V := Submodule.span ℂ S
  have hV : ∀ f ∈ V, ∀ x, f x = ∫ y, k (x, y) * f y ∂μ := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf => exact hS f hf
    | zero => exact fun x => by simp
    | add f g _ _ hf hg =>
      refine fun x => (congrArg₂ (· + ·) (hf x) (hg x)).trans ?_
      rw [← integral_add (hi f x) (hi g x)]
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
    | smul c f _ hf =>
      refine fun x => (congrArg (c * ·) (hf x)).trans ?_
      simp only [← integral_const_mul, BoundedContinuousFunction.coe_smul, smul_eq_mul,
        mul_left_comm]
  have h1 : Equicontinuous fun f : {f : X →ᵇ ℂ | f ∈ V ∧ ‖f‖ ≤ 1} => (f.1 : X → ℂ) := by
    refine fun x₀ => Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
    have h2 : 0 < ε / (μ.real Set.univ + 1) := div_pos hε (by positivity)
    filter_upwards [(Metric.continuousAt_iff'.1 k.curry.continuous.continuousAt) _ h2] with x hx f
    have h3 : ∀ y, ‖(k (x, y) - k (x₀, y)) * f.1 y‖ ≤ ε / (μ.real Set.univ + 1) := fun y => by
      rw [norm_mul, ← mul_one (ε / _)]
      exact mul_le_mul (((k.curry x - k.curry x₀).norm_coe_le_norm y).trans
        ((dist_eq_norm _ _).symm.le.trans hx.le)) ((f.1.norm_coe_le_norm y).trans f.2.2)
        (norm_nonneg _) h2.le
    rw [dist_comm, dist_eq_norm, hV _ f.2.1 x, hV _ f.2.1 x₀, ← integral_sub (hi _ _) (hi _ _)]
    simp only [← sub_mul]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h3)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  have h3 := arzela_ascoli (Metric.closedBall (0 : ℂ) 1) (isCompact_closedBall _ _) _
    (fun f x hf => mem_closedBall_zero_iff.2 ((f.norm_coe_le_norm x).trans hf.2)) h1
  have h4 := totallyBounded_preimage (f := ((↑) : V → X →ᵇ ℂ))
    isUniformEmbedding_subtype_val.isUniformInducing (h3.totallyBounded.subset subset_closure)
  refine .of_totallyBounded_nhds_zero ℂ (Metric.closedBall_mem_nhds (0 : V) one_pos) (h4.subset ?_)
  exact fun f hf => ⟨f.2, mem_closedBall_zero_iff.1 hf⟩

end IntegralEquation

section Hecke

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] {K : Subgroup G} [CompactSpace K]

section PointMass

variable [Finite K]

/-- The point mass `f ↦ f(k)` at an element `k` of the finite group `K`, an element of the Hecke
algebra `H(G, K)`. -/
def pointMass (k : K) : archimedeanHeckeAlgebra I G K :=
  ⟨{ toFun := fun f => f.1 k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun _ ⟨_, hU, hf⟩ => hf k (subset_of_mem_nhdsSet hU k.2), fun f => f.2.comp contMDiff_mul_right⟩

/-- The point mass at `1` is an idempotent. -/
theorem pointMass_one_mul_self :
    (pointMass 1 * pointMass 1 : archimedeanHeckeAlgebra I G K) = pointMass 1 :=
  Subtype.ext (LinearMap.ext fun f => congrArg f.1 (mul_one _))

/-- On a finite group `K` the point mass at `1` has a continuous density. -/
theorem exists_density_pointMass_one [T2Space G] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure] : ∃ c : K → ℂ, Continuous c ∧
      ∀ f, (pointMass 1 : archimedeanHeckeAlgebra I G K).1 f = ∫ k, c k * f.1 k ∂μ := by
  have h0 : (μ.real {1} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
    ⟨(isOpen_discrete {1}).measure_ne_zero μ ⟨1, rfl⟩, measure_ne_top _ _⟩)
  refine ⟨({1} : Set K).indicator fun _ => (μ.real {1} : ℂ)⁻¹, continuous_of_discreteTopology,
    fun f => ?_⟩
  have h1 : (fun k : K => ({1} : Set K).indicator (fun _ => (μ.real {1} : ℂ)⁻¹) k * f.1 k) =
      ({1} : Set K).indicator fun _ => (μ.real {1} : ℂ)⁻¹ * f.1 1 := funext fun k => by
    by_cases hk : k = 1
    · simp [hk]
    · simp [hk]
  rw [h1, integral_indicator_const _ (measurableSet_singleton 1), Complex.real_smul,
    mul_inv_cancel_left₀ h0]
  rfl

end PointMass

/-- The translate `f ↦ S(f(k ·))` of an element `S` of `H(G, K)` by an element `k` of `K`. -/
def heckeTranslate (k : K) (S : archimedeanHeckeAlgebra I G K) : archimedeanHeckeAlgebra I G K where
  val := S.1 ∘ₗ smoothComplexFunctions.translate (k : G)
  property :=
    { apply_eq_zero := fun f ⟨U, hU, hf⟩ => by
        have := topologicalGroup_of_lieGroup I ∞ (G := G)
        exact S.2.1 _ ⟨_, (continuous_const_mul (k : G)).tendsto_nhdsSet
          (fun x hx => K.mul_mem k.2 hx) hU, fun y hy => hf (k * y) hy⟩
      smooth := fun f => ((S.2.2 f).comp (contMDiff_mul_right (a := (k : G)))).congr fun x =>
        congrArg S.1 (Subtype.ext (funext fun y => congrArg f.1 (mul_assoc x k y).symm))
      isKFinite := smoothComplexFunctions.isKFinite_of_forall_mem S.2.isKFinite.fg_span fun a b =>
        Submodule.subset_span ⟨(a * k, b), LinearMap.ext fun f => congrArg S.1 (Subtype.ext
          (funext fun y => congrArg (fun z => f.1 (z * b)) (mul_assoc (a : G) k y)))⟩ }

/-- The translates of an element of `H(G, K)` span a finite-dimensional space. -/
theorem finiteDimensional_span_translate (S : archimedeanHeckeAlgebra I G K) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => heckeTranslate k S)) := by
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_injective _ (Submodule.injective_subtype _)
    (Submodule.FG.of_le S.2.isKFinite.fg_span ?_))
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨(k, 1), LinearMap.ext fun f => congrArg S.1 (Subtype.ext
    (funext fun y => congrArg f.1 (mul_one ((k : G) * y))))⟩

/-- The translates `π(k S) v` of a vector `π(S) v` of an `H(G, K)`-module span a finite-dimensional
space. -/
theorem finiteDimensional_span_translate_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : archimedeanHeckeAlgebra I G K →ₗ[ℂ] Module.End ℂ V) (S : archimedeanHeckeAlgebra I G K)
    (v : V) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => π (heckeTranslate k S) v)) := by
  have := finiteDimensional_span_translate S
  have h : Submodule.span ℂ (Set.range fun k : K => π (heckeTranslate k S) v) =
      (Submodule.span ℂ (Set.range fun k : K => heckeTranslate k S)).map (LinearMap.flip π v) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  exact h ▸ inferInstance

variable (I G K) in
/-- The right regular action of `H(G, K)` on the smooth functions of `G`: `S` takes `f` to
`x ↦ S(y ↦ f(x y))`. -/
def regularAct : archimedeanHeckeAlgebra I G K →ₗ[ℂ] Module.End ℂ (smoothComplexFunctions I G) where
  toFun S :=
    { toFun := fun f => ⟨_, S.2.2 f⟩
      map_add' := fun f g => Subtype.ext (funext fun x => by simp only [map_add]; rfl)
      map_smul' := fun a f => Subtype.ext (funext fun x => by simp only [map_smul]; rfl) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The right regular action is multiplicative. -/
theorem regularAct_mul (S T : archimedeanHeckeAlgebra I G K) :
    regularAct I G K (S * T) = regularAct I G K S * regularAct I G K T := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg S.1 (Subtype.ext ?_))
  refine funext fun y => congrArg T.1 (Subtype.ext (funext fun z => ?_))
  exact congrArg f.1 (mul_assoc x y z).symm

/-- A smooth function that is fixed by an element of `H(G, K)` is `K`-finite: its right translates
span a finite-dimensional space. -/
theorem finiteDimensional_span_translateRight {S : archimedeanHeckeAlgebra I G K}
    {f : smoothComplexFunctions I G} (h : regularAct I G K S f = f) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K =>
      smoothComplexFunctions.translateRight (k : G) f)) := by
  have h1 : (fun k : K => smoothComplexFunctions.translateRight (k : G) f) =
      fun k : K => regularAct I G K (heckeTranslate k S) f := funext fun k =>
        Subtype.ext (funext fun x => by
    refine (congrArg (fun F : smoothComplexFunctions I G => F.1 (x * k)) h).symm.trans ?_
    exact congrArg S.1 (Subtype.ext (funext fun y => congrArg f.1 (mul_assoc x k y))))
  exact h1 ▸ finiteDimensional_span_translate_apply (regularAct I G K) S f

/-- On a compact group `G = K` every element of the Hecke algebra takes the smooth functions to a
finite-dimensional space. -/
theorem finiteDimensional_range_regularAct (hK : K = ⊤) (S : archimedeanHeckeAlgebra I G K) :
    FiniteDimensional ℂ (LinearMap.range (regularAct I G K S)) := by
  let W := Submodule.span ℂ (Set.range fun k : K => (heckeTranslate k S).1)
  have hW : FiniteDimensional ℂ W := by
    have h := (Module.Finite.iff_fg.1 (finiteDimensional_span_translate S)).map
      (archimedeanHeckeAlgebra I G K).subtype
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact Module.Finite.iff_fg.2 h
  let w (x : G) : W :=
    ⟨(heckeTranslate ⟨x, hK ▸ Subgroup.mem_top x⟩ S).1, Submodule.subset_span ⟨_, rfl⟩⟩
  let Θ : Module.Dual ℂ W →ₗ[ℂ] G → ℂ := LinearMap.pi fun x => LinearMap.applyₗ (w x)
  have hΘ : (LinearMap.range Θ).FG := LinearMap.range_eq_map Θ ▸ Module.Finite.fg_top.map Θ
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_injective _ (Submodule.injective_subtype _)
    (Submodule.FG.of_le hΘ ?_))
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  exact ⟨LinearMap.applyₗ f ∘ₗ W.subtype, rfl⟩

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]

/-- A multiple of a Haar measure on `K` is `K`-finite. -/
theorem isKFinite_of_const_density {T : smoothComplexFunctions I G →ₗ[ℂ] ℂ} {a : ℂ}
    (hT : ∀ f, T f = ∫ k : K, a * f.1 k ∂μ) : smoothComplexFunctions.IsKFinite K T := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have h := smoothComplexFunctions.isKFinite_of_density μ ⟨K.subtype, continuous_subtype_val⟩
    continuous_const ((finiteTranslates K).algebraMap_mem a) hT
  exact K.range_subtype ▸ h

/-- A distribution with a continuous density `c` on `K` that is an idempotent for the convolution of
functions on `K` is `K`-finite. -/
theorem isKFinite_of_integral_mul_eq {T : smoothComplexFunctions I G →ₗ[ℂ] ℂ} {c : K → ℂ}
    (hc : Continuous c) (h : ∀ x, ∫ y, c y * c (y⁻¹ * x) ∂μ = c x)
    (hT : ∀ f, T f = ∫ k, c k * f.1 k ∂μ) : smoothComplexFunctions.IsKFinite K T := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let L : K → K →ᵇ ℂ := fun k => mkOfCompact ⟨fun x => c (k * x), hc.comp (continuous_const_mul _)⟩
  have h1 : FiniteDimensional ℂ (Submodule.span ℂ (Set.range L)) := by
    refine finiteDimensional_span_of_integral_eq μ (k := ⟨fun p : K × K => c (p.2⁻¹ * p.1),
      hc.comp (continuous_snd.inv.mul continuous_fst)⟩) ?_
    rintro _ ⟨k, rfl⟩ x
    change c (k * x) = ∫ y, c (y⁻¹ * x) * c (k * y) ∂μ
    rw [← h (k * x), ← integral_mul_left_eq_self _ k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact mul_comm _ _
  let ι : (K →ᵇ ℂ) →ₗ[ℂ] K → ℂ :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h2 : c ∈ finiteTranslates K := mem_finiteTranslates_of_left (by
    have h3 := (Module.Finite.iff_fg.1 h1).map ι
    rwa [Submodule.map_span, ← Set.range_comp] at h3)
  have h3 := smoothComplexFunctions.isKFinite_of_density μ ⟨K.subtype, continuous_subtype_val⟩
    hc h2 hT
  exact K.range_subtype ▸ h3

end Hecke

end ComplementaryLemmas

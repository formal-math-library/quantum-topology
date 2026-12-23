import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Sphere

/-!
# Thom points and `firstMap`
-/

open CategoryTheory CoordinateFree OnePoint Topology
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The pair `(id, (v, 0))` over `U ⊕ U`. -/
def ThomPoint.first {V₁ V₂ : Submodule ℝ U} (v : V₁) :
    ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V₂) (sumSubspace V₁ V₂) where
  isometry := ⟨.id⟩
  vector := toLp 2 ![v, 0]
  map_mem x hx := ⟨by
    change x 0 ∈ V₁
    rw [show x 0 = 0 from (Submodule.mem_bot ℝ).1 hx.1]
    exact zero_mem V₁, hx.2⟩
  vector_mem := ⟨v.2, zero_mem V₂⟩
  inner_eq_zero x hx := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h : x 0 = 0 := (Submodule.mem_bot ℝ).1 hx.1
    change inner ℝ (x 0) (v : U) + inner ℝ (x 1) (0 : U) = 0
    rw [h, inner_zero_left, inner_zero_right, add_zero]

/-- The pair `(id, v)` from `0` to a subspace that contains `v`. -/
def ThomPoint.ofVector {V : Submodule ℝ U} (v : V) : ThomPoint (⊥ : Submodule ℝ U) V where
  isometry := ⟨.id⟩
  vector := v
  map_mem x hx := by
    rw [(Submodule.mem_bot ℝ).1 hx]
    exact zero_mem V
  vector_mem := v.2
  inner_eq_zero x hx := by
    rw [(Submodule.mem_bot ℝ).1 hx]
    exact inner_zero_left _

/-- The identity pair. -/
def ThomPoint.id {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Submodule ℝ E) :
    ThomPoint V V where
  isometry := ⟨.id⟩
  vector := 0
  map_mem _ hx := hx
  vector_mem := zero_mem V
  inner_eq_zero _ _ := inner_zero_right _

theorem GLPrespectrum.isom_id (E : GLPrespectrum 𝒰) {V : 𝒰.indexingSet} (x : E.space V) :
    E.isom (.id V.1) x = x :=
  (E.isom_translation le_rfl 0 x).trans (E.structureMap_self V x)

/-- The isometry `n` of a pair, as a pair from `0` to `0`. -/
def ThomPoint.atZero {V W : Submodule ℝ U} (p : ThomPoint V W) :
    ThomPoint (⊥ : Submodule ℝ U) (⊥ : Submodule ℝ U) where
  isometry := p.isometry
  vector := 0
  map_mem x hx := by
    rw [(Submodule.mem_bot ℝ).1 hx]
    exact (map_zero p.isometry.toLinearIsometry).symm ▸ zero_mem _
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

/-- The composite of a pair over `U ⊕ U` with translations in the first variable, on one-point
compactifications. -/
def firstMap {V₁ V₂ W : 𝒰.indexingSet} (K : Set (LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U))
    (q : OnePoint {p : ThomPoint (sumSubspace V₁.1 V₂.1) W.1 // p.isometry ∈ K} × OnePoint V₁.1) :
    OnePoint {p : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V₂.1) W.1 // p.isometry ∈ K} :=
  q.1.elim ∞ fun p => q.2.elim ∞ fun v => OnePoint.some ⟨p.1.comp (.first v), p.2⟩

theorem finiteDimensional_sumSubspace (V₁ V₂ : Submodule ℝ U) [FiniteDimensional ℝ V₁]
    [FiniteDimensional ℝ V₂] : FiniteDimensional ℝ (sumSubspace V₁ V₂) := by
  let f : sumSubspace V₁ V₂ →ₗ[ℝ] V₁ × V₂ :=
    { toFun := fun v => (⟨v.1 0, v.2.1⟩, ⟨v.1 1, v.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun v w h => Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg (fun z => (z.1 : U)) h
  · exact congrArg (fun z => (z.2 : U)) h

theorem continuous_firstMap {V₁ V₂ W : 𝒰.indexingSet}
    {K : Set (LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U)} (hK : IsCompact K) :
    Continuous (firstMap (V₁ := V₁) (V₂ := V₂) (W := W) K) := by
  have := finiteDimensional_sumSubspace V₁.1 V₂.1
  have := finiteDimensional_sumSubspace (⊥ : Submodule ℝ U) V₂.1
  let i (v : V₁.1) : PiLp 2 fun _ : Fin 2 => U := toLp 2 ![v, 0]
  have hi (v : V₁.1) : i v ∈ sumSubspace V₁.1 V₂.1 := ⟨v.2, zero_mem _⟩
  have hic : Continuous fun v : V₁.1 => (⟨i v, hi v⟩ : sumSubspace V₁.1 V₂.1) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    fin_cases j
    · exact continuous_subtype_val
    · exact continuous_const
  have hin (v : V₁.1) : ‖i v‖ = ‖v‖ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change √(‖(v : U)‖ ^ 2 + ‖(0 : U)‖ ^ 2) = ‖(v : U)‖
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  let φ (z : {p : ThomPoint (sumSubspace V₁.1 V₂.1) W.1 // p.isometry ∈ K} × V₁.1) :
      {p : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V₂.1) W.1 // p.isometry ∈ K} :=
    ⟨z.1.1.comp (.first z.2), z.1.2⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (ThomPoint.isEmbedding_pair.continuous_iff.2 ?_) _
    refine (ThomPoint.continuous_isometry.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk ?_
    exact (ThomPoint.continuous_apply_subspace.comp ((ThomPoint.continuous_isometry.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk (hic.comp continuous_snd))).add
        (ThomPoint.continuous_vector.comp (continuous_subtype_val.comp continuous_fst))
  have hprop (s : Set {p : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V₂.1) W.1 // p.isometry ∈ K})
      (hs : IsCompact s) : IsCompact (φ ⁻¹' s) := by
    obtain ⟨r, hr⟩ := (hs.image (ThomPoint.continuous_vector.comp
      continuous_subtype_val)).isBounded.subset_closedBall 0
    have hb : IsCompact ({z : {p : ThomPoint (sumSubspace V₁.1 V₂.1) W.1 // p.isometry ∈ K} |
        ‖z.1.vector‖ ≤ r} ×ˢ Metric.closedBall (0 : V₁.1) r) := by
      refine IsCompact.prod (Subtype.isCompact_iff.2 ?_) (isCompact_closedBall _ _)
      have he : Subtype.val '' {z : {p : ThomPoint (sumSubspace V₁.1 V₂.1) W.1 // p.isometry ∈ K} |
            ‖z.1.vector‖ ≤ r} =
          {p : ThomPoint (sumSubspace V₁.1 V₂.1) W.1 | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} :=
        Set.ext fun p => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
      exact he ▸ ThomPoint.isCompact_part hK r
    refine hb.of_isClosed_subset (hs.isClosed.preimage hφ) fun z hz => ?_
    have hn : ‖z.1.1.isometry (i z.2) + z.1.1.vector‖ ≤ r := by
      have := hr (Set.mem_image_of_mem _ hz)
      rwa [mem_closedBall_zero_iff] at this
    have := ThomPoint.norm_le_of_inner_eq_zero (z.1.1.inner_eq_zero _ (hi z.2))
    refine ⟨this.2.trans hn, mem_closedBall_zero_iff.2 ?_⟩
    refine le_trans ?_ (this.1.trans hn)
    exact ((z.1.1.isometry.toLinearIsometry.norm_map (i z.2)).trans (hin z.2)).ge
  have hmap : Continuous (OnePoint.map φ) := by
    refine OnePoint.continuous_map hφ ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs =>
      ⟨_, hprop s hs, fun z hz => hz⟩
  refine (hmap.comp FoundationalLemmas.SpectrumGenerators.continuous_onePointSmash).congr fun q => ?_
  obtain ⟨z, v⟩ := q
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => induction v using OnePoint.rec <;> rfl

end ComplementaryLemmas

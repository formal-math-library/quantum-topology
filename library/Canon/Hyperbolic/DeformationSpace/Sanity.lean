/-
Tests for the topology on the hyperbolic structures of a space.
-/
import Canon.Hyperbolic.DeformationSpace
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Lemmas.Hyperbolic.DevelopingPairFamilies
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Tests for the space of hyperbolic structures

The topology on the developing pairs of a space is the one in which a neighbourhood of `P₀`
consists of the pairs whose developing maps are within some `ε` of that of `P₀` on some compact
subset of the universal cover (`mem_nhds_iff_exists_isCompact`), and convergence is uniform
convergence of the developing maps on compact sets (`tendsto_nhds_iff`).

* What is continuous: the value of the developing map at a point (`continuous_dev_apply`), the
  holonomy of each covering transformation (`continuousAt_hol_apply`), every family whose
  developing maps depend jointly continuously on the parameter and the point
  (`continuous_of_continuous_uncurry`), and the change of the developing map by an isometry of
  `H³` (`isHomeomorph_postcomp`, `continuous_postcomp_translation`).
* What is not: a family that jumps (`not_continuous_ite_postcomp`).
* What is separated: pairs with different developing maps (`inseparable_iff_dev_eq`), so the
  developing maps of one structure that differ by an isometry are different points
  (`inseparable_postcomp_iff`); pairs that are not separated have the same holonomy and
  compatible charts (`hol_eq_and_compatible_of_inseparable`).
* Convergence of the developing maps at each point does not suffice: the shears of a cusp by
  bumps that shrink to a height converge at each point and do not converge
  (`tendsto_bumpPair_dev`, `not_tendsto_bumpPair`).
* Uniform convergence on the whole universal cover is not needed: the horizontal translates of a
  developing map move points near the sphere at infinity arbitrarily far
  (`exists_lt_dist_postcomp_translation_dev`), and still form a continuous family.
* The model deformations of a cusp form a continuous family through the complete structure
  (`continuous_cuspPair`), so that every neighbourhood of the complete structure contains
  incomplete ones (`exists_mem_nhds_not_isComplete`); a continuous family need not have
  analytic holonomy (`exists_continuous_not_holonomyAnalyticAt_cuspModel`).
-/

namespace Hyperbolic

open Set Filter Topology

namespace DevelopingPair

section General

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-! ### Neighbourhoods and convergence -/

/-- Developing pairs converge exactly when their developing maps converge uniformly on every
compact subset of the universal cover. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {F : ι → DevelopingPair e}
    {P : DevelopingPair e} :
    Tendsto F l (𝓝 P) ↔
      ∀ K : Set E, IsCompact K → TendstoUniformlyOn (fun i => (F i).dev) P.dev l K := by
  rw [nhds_induced, tendsto_comap_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  rfl

/-- A set of developing pairs is a neighbourhood of `P₀` exactly when it contains all pairs whose
developing maps are within some `ε > 0` of the developing map of `P₀` on some compact subset of
the universal cover. -/
theorem mem_nhds_iff_exists_isCompact {P₀ : DevelopingPair e} {W : Set (DevelopingPair e)} :
    W ∈ 𝓝 P₀ ↔ ∃ K : Set E, IsCompact K ∧ ∃ ε : ℝ, 0 < ε ∧
      {P : DevelopingPair e | ∀ p ∈ K, dist (P.dev p) (P₀.dev p) < ε} ⊆ W := by
  have hb := Metric.uniformity_basis_dist.compactConvergenceUniformity (α := E)
    (β := UpperHalfSpace)
  have hn := (nhds_basis_uniformity' hb (x := devMap P₀)).comap (devMap (e := e))
  rw [nhds_induced, hn.mem_iff]
  constructor
  · rintro ⟨⟨K, ε⟩, ⟨hK, hε⟩, h⟩
    refine ⟨K, hK, ε, hε, fun P hP => h ?_⟩
    change ∀ x ∈ K, dist (P₀.dev x) (P.dev x) < ε
    intro x hx
    rw [dist_comm]
    exact hP x hx
  · rintro ⟨K, hK, ε, hε, h⟩
    refine ⟨⟨K, ε⟩, ⟨hK, hε⟩, fun P hP => h ?_⟩
    intro x hx
    rw [dist_comm]
    exact hP x hx

/-- A family of developing pairs whose developing maps depend jointly continuously on the
parameter and the point is continuous. -/
theorem continuous_of_continuous_uncurry {T : Type*} [TopologicalSpace T]
    (F : T → DevelopingPair e) (h : Continuous fun q : T × E => (F q.1).dev q.2) :
    Continuous F :=
  continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ h)

/-- The value of the developing map at a point depends continuously on the developing pair. -/
theorem continuous_dev_apply (p : E) : Continuous fun P : DevelopingPair e => P.dev p :=
  (continuous_eval_const p).comp (continuous_induced_dom (f := devMap))

/-- The topology separates two developing pairs exactly when their developing maps differ:
pairs with the same developing map, which have the same holonomy and compatible charts, are not
distinguished. -/
theorem inseparable_iff_dev_eq {P Q : DevelopingPair e} : Inseparable P Q ↔ P.dev = Q.dev := by
  rw [← (IsInducing.mk rfl : IsInducing (devMap (e := e))).inseparable_iff, inseparable_iff_eq]
  exact ⟨fun h => congrArg DFunLike.coe h, fun h => ContinuousMap.ext fun p => congrFun h p⟩

/-- Developing pairs that the topology does not separate describe the same hyperbolic structure
with the same holonomy: their holonomies are equal, and a chart of one and a chart of the other
differ by an isometry near each point of the overlap of their domains. -/
theorem hol_eq_and_compatible_of_inseparable {P Q : DevelopingPair e} (h : Inseparable P Q) :
    P.hol = Q.hol ∧ ∀ φ ∈ P.atlas, ∀ ψ ∈ Q.atlas, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y) :=
  ⟨hol_eq_of_dev_eq (inseparable_iff_dev_eq.1 h), fun _ hφ _ hψ _ hx =>
    compatible_of_dev_eq (inseparable_iff_dev_eq.1 h) hφ hψ hx⟩

/-- The holonomy of each covering transformation depends continuously on the developing pair: at
every point of the developed image of `P₀`, the value of the holonomy of `γ` for `P` tends to its
value for `P₀` as `P` tends to `P₀`. -/
theorem continuousAt_hol_apply (P₀ : DevelopingPair e) (γ : Γ) (p : E) :
    ContinuousAt (fun P : DevelopingPair e => P.hol γ (P₀.dev p)) P₀ := by
  have h1 : Tendsto (fun P : DevelopingPair e => dist (P₀.dev p) (P.dev p) +
      dist (P.dev (γ • p)) (P₀.dev (γ • p))) (𝓝 P₀) (𝓝 (0 + 0)) := by
    refine Tendsto.add ?_ ?_
    · have h2 : Continuous fun P : DevelopingPair e => dist (P₀.dev p) (P.dev p) :=
        continuous_const.dist (continuous_dev_apply p)
      simpa using h2.tendsto P₀
    · have h2 : Continuous fun P : DevelopingPair e =>
          dist (P.dev (γ • p)) (P₀.dev (γ • p)) :=
        (continuous_dev_apply _).dist continuous_const
      simpa using h2.tendsto P₀
  rw [add_zero] at h1
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun P => ?_) h1)
  calc dist (P.hol γ (P₀.dev p)) (P₀.hol γ (P₀.dev p))
      ≤ dist (P.hol γ (P₀.dev p)) (P.hol γ (P.dev p)) +
        dist (P.hol γ (P.dev p)) (P₀.hol γ (P₀.dev p)) := dist_triangle _ _ _
    _ = dist (P₀.dev p) (P.dev p) + dist (P.dev (γ • p)) (P₀.dev (γ • p)) := by
      rw [IsometryEquiv.dist_eq, ← P.dev_apply, ← P₀.dev_apply]

/-! ### Change of the developing map by an isometry -/

/-- Post-composition of the developing maps with an isometry of `H³` is continuous. -/
theorem continuous_postcomp (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    Continuous fun P : DevelopingPair e => P.postcomp g := by
  refine continuous_induced_rng.2 ?_
  have h : (devMap ∘ fun P : DevelopingPair e => P.postcomp g) =
      (fun f : C(E, UpperHalfSpace) =>
        (⟨g, g.continuous⟩ : C(UpperHalfSpace, UpperHalfSpace)).comp f) ∘ devMap := rfl
  rw [h]
  exact (ContinuousMap.continuous_postcomp _).comp continuous_induced_dom

/-- Post-composition of the developing maps with an isometry `g` of `H³` is a homeomorphism of
the space of developing pairs: replacing every developing map by its composite with `g` does not
change the topology. -/
theorem isHomeomorph_postcomp (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    IsHomeomorph fun P : DevelopingPair e => P.postcomp g := by
  have hl : Function.LeftInverse (fun P : DevelopingPair e => P.postcomp g⁻¹)
      (fun P : DevelopingPair e => P.postcomp g) := fun P => by
    change (P.postcomp g).postcomp g⁻¹ = P
    rw [postcomp_postcomp, inv_mul_cancel, postcomp_one]
  have hr : Function.RightInverse (fun P : DevelopingPair e => P.postcomp g⁻¹)
      (fun P : DevelopingPair e => P.postcomp g) := fun P => by
    change (P.postcomp g⁻¹).postcomp g = P
    rw [postcomp_postcomp, mul_inv_cancel, postcomp_one]
  exact (Homeomorph.mk ⟨_, _, hl, hr⟩ (continuous_postcomp g)
    (continuous_postcomp g⁻¹)).isHomeomorph

/-- The developing pairs of one hyperbolic structure whose developing maps differ by horizontal
translations form a continuous family. -/
theorem continuous_postcomp_translation (P : DevelopingPair e) :
    Continuous fun c : ℂ => P.postcomp (translation c) := by
  refine continuous_of_continuous_uncurry _ ?_
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  have hd : Continuous fun q : ℂ × E => UpperHalfSpace.coords (P.dev q.2) :=
    UpperHalfSpace.continuous_coords.comp (P.continuous_dev.comp continuous_snd)
  change Continuous fun q : ℂ × E => ((P.dev q.2).z + q.1, (P.dev q.2).t)
  exact ((continuous_fst.comp hd).add continuous_fst).prodMk (continuous_snd.comp hd)

/-- A family of developing pairs that jumps is not continuous. -/
theorem not_continuous_ite_postcomp [Nonempty E] (P : DevelopingPair e) :
    ¬ Continuous fun c : ℝ => if c = 0 then P else P.postcomp (translation 1) := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty E›
  have h1 := ((continuous_dev_apply (e := e) p).comp h).continuousAt (x := 0)
  have h2 : Tendsto (fun c : ℝ => (if c = 0 then P else P.postcomp (translation 1)).dev p)
      (𝓝[≠] 0) (𝓝 (translation 1 (P.dev p))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : c ≠ 0 := hc
    rw [if_neg hc']
    rfl
  have h3 := tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds) h2
  simp only [Function.comp_apply, if_true] at h3
  have h4 := congrArg UpperHalfSpace.z h3
  rw [translation_apply_z] at h4
  simp at h4

/-- Two developing maps of one hyperbolic structure that differ by an isometry `g ≠ 1` of `H³`
are separated: the space of developing pairs is not a space of hyperbolic structures up to
isometry. -/
theorem inseparable_postcomp_iff [Nonempty E] (P : DevelopingPair e)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Inseparable P (P.postcomp g) ↔ g = 1 := by
  rw [inseparable_iff_dev_eq]
  constructor
  · intro h
    obtain ⟨p⟩ := ‹Nonempty E›
    refine eq_of_forall_mem_apply_eq (U := range P.dev) P.isOpenMap_dev.isOpen_range
      ⟨_, mem_range_self p⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact (congrFun h q).symm
  · rintro rfl
    rw [postcomp_one]

end General

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-! ### Convergence at each point does not suffice -/

section Bump

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
  γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- The developing maps of the shears by bumps that shrink to the height `1` converge at each
point to the developing map of the complete structure. -/
theorem tendsto_bumpPair_dev (p : UpperHalfSpace) :
    Tendsto (fun n => (bumpPair hΓ n).dev p) atTop (𝓝 (S.developingPair.dev p)) :=
  tendsto_const_nhds.congr' ((eventually_bumpPair_dev_eq hΓ p).mono fun _ h => h.symm)

/-- The shears by bumps that shrink to the height `1` do not converge to the complete structure,
although their developing maps converge at each point: on the compact segment of the points
`(0, t)` with `1 ≤ t ≤ 2` they stay at distance at least `log (3 / 2)` from the identity. -/
theorem not_tendsto_bumpPair : ¬ Tendsto (bumpPair hΓ) atTop (𝓝 S.developingPair) := by
  intro h
  rw [tendsto_nhds_iff] at h
  have h1 := h _ isCompact_shearPeakSegment
  rw [Metric.tendstoUniformlyOn_iff] at h1
  obtain ⟨n, hn⟩ := (h1 _ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))).exists
  have h2 := hn _ (shearPeak_mem_shearPeakSegment n)
  have h3 := log_le_dist_bumpPair_dev_shearPeak hΓ n
  rw [dist_comm] at h3
  exact absurd h2 (not_lt.2 h3)

end Bump

/-! ### Uniform convergence on the whole universal cover is not needed -/

/-- The horizontal translates of a developing map converge to it as the translation tends to
`0`. -/
theorem tendsto_postcomp_translation {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
    [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) :
    Tendsto (fun c : ℂ => P.postcomp (translation c)) (𝓝 0) (𝓝 P) := by
  have h := (continuous_postcomp_translation P).tendsto 0
  rwa [translation_zero, postcomp_one] at h

/-- The horizontal translates of the developing map of a complete structure, which converge to
it as the translation tends to `0`, do not converge uniformly on `H³`: a translation by `c ≠ 0`
moves the points near the sphere at infinity arbitrarily far. -/
theorem not_tendstoUniformly_postcomp_translation_dev (S : CompleteStructure X) :
    ¬ TendstoUniformly (fun c : ℂ => (S.developingPair.postcomp (translation c)).dev)
      S.developingPair.dev (𝓝 0) := by
  intro h
  rw [Metric.tendstoUniformly_iff] at h
  have hev : ∀ᶠ c in 𝓝[≠] (0 : ℂ), ∀ p : UpperHalfSpace,
      dist (S.developingPair.dev p) ((S.developingPair.postcomp (translation c)).dev p) < 1 :=
    (h 1 one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc0' : c ≠ 0 := hc0
  have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  set p : UpperHalfSpace := UpperHalfSpace.mk 0 (‖c‖ / (Real.exp 1 - 1))
    (div_pos (norm_pos_iff.2 hc0') he) with hp
  have h1 : dist p (translation c p) < 1 := hc p
  have h2 := dist_z_le (translation c p) p
  rw [translation_apply_z, dist_comm (translation c p) p] at h2
  have h3 : p.z = 0 := rfl
  have h4 : p.t = ‖c‖ / (Real.exp 1 - 1) := rfl
  rw [h3, zero_add, dist_zero_right, h4] at h2
  have h5 : Real.exp (dist p (translation c p)) - 1 < Real.exp 1 - 1 := by
    linarith [Real.exp_lt_exp.2 h1]
  have h6 : ‖c‖ / (Real.exp 1 - 1) * (Real.exp (dist p (translation c p)) - 1) <
      ‖c‖ / (Real.exp 1 - 1) * (Real.exp 1 - 1) :=
    mul_lt_mul_of_pos_left h5 (div_pos (norm_pos_iff.2 hc0') he)
  rw [div_mul_cancel₀ _ he.ne'] at h6
  exact absurd h2 (not_le.2 h6)

/-! ### Deformations of a cusp -/

section Cusp

variable (S) (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
  γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- The model deformation of a cusp depends continuously on the parameter `w`. -/
theorem continuous_cuspPair : Continuous (cuspPair S hΓ) :=
  continuous_of_continuous_uncurry _ continuous_uncurry_cuspDev

/-- Every model deformation of a cusp is joined to the complete structure by a path of
hyperbolic structures. -/
theorem joined_developingPair_cuspPair (w : ℂ) : Joined S.developingPair (cuspPair S hΓ w) := by
  have hc : Continuous fun s : unitInterval => cuspPair S hΓ ((s : ℝ) * w) :=
    (continuous_cuspPair S hΓ).comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  refine ⟨⟨⟨_, hc⟩, ?_, ?_⟩⟩
  · change cuspPair S hΓ (((0 : unitInterval) : ℝ) * w) = S.developingPair
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, cuspPair_zero]
  · change cuspPair S hΓ (((1 : unitInterval) : ℝ) * w) = cuspPair S hΓ w
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_mul]

/-- Every neighbourhood of the complete structure of a cusp contains an incomplete hyperbolic
structure, a model deformation with parameter `w ≠ 0`: the complete structures do not form an
open set. -/
theorem exists_mem_nhds_not_isComplete {W : Set (DevelopingPair S.homeomorph)}
    (hW : W ∈ 𝓝 S.developingPair) :
    ∃ w : ℂ, w ≠ 0 ∧ cuspPair S hΓ w ∈ W ∧ ¬ (cuspPair S hΓ w).IsComplete := by
  have h0 : Tendsto (cuspPair S hΓ) (𝓝 0) (𝓝 S.developingPair) := by
    have h := (continuous_cuspPair S hΓ).tendsto 0
    rwa [cuspPair_zero] at h
  have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), cuspPair S hΓ w ∈ W :=
    (h0.mono_left nhdsWithin_le_nhds).eventually hW
  obtain ⟨w, hw, hw0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨w, hw0, hw, not_isComplete_cuspPair S hΓ hw0⟩

/-- The family that is the complete structure for `y ≤ 0` and the model deformation with
parameter `y` for `y > 0` is continuous. -/
theorem continuous_cuspPair_max :
    Continuous fun y : ℝ => cuspPair S hΓ ((max y 0 : ℝ) : ℂ) :=
  (continuous_cuspPair S hΓ).comp
    (Complex.continuous_ofReal.comp (continuous_id.max continuous_const))

end Cusp

/-! ### Explicit examples -/

/-- An explicit example: on the model of a rank two cusp, the orbit space of
`H³` by the translations of a lattice, there is a sequence of hyperbolic structures whose
developing maps converge at each point to that of the complete structure and which does not
converge to the complete structure. -/
theorem exists_tendsto_dev_not_tendsto_cuspModel (w₁ w₂ : ℂ)
    (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ F : ℕ → DevelopingPair (cuspModel w₁ w₂ h).homeomorph,
      (∀ p : UpperHalfSpace,
        Tendsto (fun n => (F n).dev p) atTop (𝓝 ((cuspModel w₁ w₂ h).developingPair.dev p))) ∧
      ¬ Tendsto F atTop (𝓝 (cuspModel w₁ w₂ h).developingPair) :=
  ⟨bumpPair (exists_forall_apply_eq_mk_add_of_mem_cuspModel w₁ w₂ h),
    tendsto_bumpPair_dev _, not_tendsto_bumpPair _⟩

/-- An explicit example: every neighbourhood of the complete structure of the
model of a rank two cusp contains a hyperbolic structure that is not complete. -/
theorem exists_mem_not_isComplete_of_mem_nhds_cuspModel (w₁ w₂ : ℂ)
    (h : LinearIndependent ℝ ![w₁, w₂]) {W : Set (DevelopingPair (cuspModel w₁ w₂ h).homeomorph)}
    (hW : W ∈ 𝓝 (cuspModel w₁ w₂ h).developingPair) : ∃ P ∈ W, ¬ P.IsComplete := by
  obtain ⟨w, -, hw, hc⟩ := exists_mem_nhds_not_isComplete (cuspModel w₁ w₂ h)
    (exists_forall_apply_eq_mk_add_of_mem_cuspModel w₁ w₂ h) hW
  exact ⟨_, hw, hc⟩

/-- An explicit example of a continuous family of hyperbolic structures whose holonomy does not
depend analytically on the parameter: on the model of a rank two cusp, the
family that is the complete structure for `y ≤ 0` and a model deformation for `y > 0`. -/
theorem exists_continuous_not_holonomyAnalyticAt_cuspModel (w₁ w₂ : ℂ)
    (h : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ F : ℝ → DevelopingPair (cuspModel w₁ w₂ h).homeomorph, Continuous F ∧
      F 0 = (cuspModel w₁ w₂ h).developingPair ∧
      ¬ HolonomyAnalyticAt ℝ (fun y => (F y).hol) 0 := by
  have hΓ := exists_forall_apply_eq_mk_add_of_mem_cuspModel w₁ w₂ h
  have hγ : translation w₁ ∈ (cuspModel w₁ w₂ h).Γ := Subgroup.subset_closure (mem_insert _ _)
  refine ⟨fun y : ℝ => cuspPair (cuspModel w₁ w₂ h) hΓ ((max y 0 : ℝ) : ℂ),
    continuous_cuspPair_max _ hΓ, ?_,
    not_holonomyAnalyticAt_cuspPair_max (cuspModel w₁ w₂ h) hΓ ⟨translation w₁, hγ⟩
      (fun p => translation_apply w₁ p) (h.ne_zero 0)⟩
  change cuspPair (cuspModel w₁ w₂ h) hΓ ((max (0 : ℝ) 0 : ℝ) : ℂ) = _
  rw [max_self, Complex.ofReal_zero, cuspPair_zero]

end DevelopingPair

end Hyperbolic

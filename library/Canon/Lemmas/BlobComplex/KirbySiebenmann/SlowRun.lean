/-
An isotopy of a disc times a torus, run along one direction of the universal cover.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusGroup
import Canon.Lemmas.PL.SelectionAlgebra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Running an isotopy along one direction

A piecewise-linear isotopy from the identity to a homeomorphism `f` of a disc times a torus is run
slowly along one direction of the universal cover.  This gives a homeomorphism of the cover that is
the identity far down and `f` from some level on.

## Main results

* `Convex.lipschitzOnWith_of_eventually`: a map that is Lipschitz at each point is Lipschitz.
* `KirbySiebenmann.exists_homeomorph_run`: an isotopy at a time that varies slowly with the point.
* `KirbySiebenmann.IsIsotopic.exists_slow`: the isotopy run slowly.
-/

open Set Topology Filter
open scoped NNReal

/-- A map of a convex set that is Lipschitz at each point, with one constant, is Lipschitz. -/
theorem Convex.lipschitzOnWith_of_eventually {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] {s : Set E} (hs : Convex ℝ s) {f : E → F} {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) ≤ K * dist y x) : LipschitzOnWith K f s := by
  refine .of_dist_le_mul fun x hx y hy => ?_
  have hc : ContinuousOn f s := fun x hx => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (h x hx) (by
      have : Tendsto (fun y => (K : ℝ) * dist y x) (𝓝 x) (𝓝 (K * dist x x)) :=
        (continuous_const.mul (continuous_id.dist continuous_const)).tendsto x
      rw [dist_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds))
  let γ : ℝ → E := AffineMap.lineMap y x
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ s := hs.lineMap_mem hy hx ht
  have hγc : Continuous γ := AffineMap.lineMap_continuous
  have hd (a b : ℝ) : dist (γ a) (γ b) = |a - b| * dist x y := by
    simp [γ, dist_lineMap_lineMap, Real.dist_eq, dist_comm]
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun t => dist (f (γ t)) (f y)) (B := fun t => K * dist x y * t)
    (B' := fun _ => K * dist x y) ?_ (by simp [γ]) (by fun_prop)
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul (K * dist x y)).hasDerivWithinAt)
    (fun t ht r hr => ?_) (right_mem_Icc.2 zero_le_one)
  · simpa [γ] using key
  · exact continuous_dist.comp_continuousOn ((hc.comp hγc.continuousOn hγ).prodMk
      continuousOn_const)
  · have h1 : Tendsto γ (𝓝[>] t) (𝓝[s] (γ t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hγc.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu using hγ u ⟨ht.1.trans hu.1.le, hu.2.le⟩
    refine ((h1.eventually (h _ (hγ t ⟨ht.1, ht.2.le⟩))).and self_mem_nhdsWithin).frequently.mono
      fun u hu => lt_of_le_of_lt ?_ hr
    have hu2 : 0 < u - t := sub_pos.2 hu.2
    rw [slope_def_field, div_le_iff₀ hu2]
    have h3 := dist_triangle (f (γ u)) (f (γ t)) (f y)
    have h4 := hu.1
    rw [hd, abs_of_pos hu2] at h4
    linarith

namespace PL

variable {X V W : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : X → V} {f : X → W}

/-- A continuous selection among affine maps is Lipschitz at each point near a given one. -/
theorem IsAffineSelectionAt.exists_dist_le {x : X} (h : IsAffineSelectionAt ι f x)
    (hι : Continuous ι) (hf : Continuous f) :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, dist (f z) (f y) ≤ K * dist (ι z) (ι y) := by
  obtain ⟨u, hu, A, hA⟩ := h
  refine ⟨∑ a ∈ A, ‖LinearMap.toContinuousLinearMap a.linear‖₊, ?_⟩
  filter_upwards [eventually_mem_nhds_iff.2 hu] with y hy
  have hev : ∀ᶠ z in 𝓝 y, ∀ a ∈ A, f z = a (ι z) → f y = a (ι y) := by
    rw [Filter.eventually_all_finset]
    intro a _
    by_cases h : f y = a (ι y)
    · exact .of_forall fun _ _ => h
    · filter_upwards [(isOpen_ne_fun hf (a.continuous_of_finiteDimensional.comp hι)).mem_nhds h]
        with z hz h using absurd h hz
  filter_upwards [hev, hy] with z hz hzu
  obtain ⟨a, ha, h⟩ := hA z hzu
  rw [hz a ha h, h, dist_eq_norm, dist_eq_norm, ← vsub_eq_sub, ← a.linearMap_vsub, vsub_eq_sub]
  refine ((LinearMap.toContinuousLinearMap a.linear).le_opNorm _).trans ?_
  gcongr
  exact_mod_cast Finset.single_le_sum (f := fun a : V →ᵃ[ℝ] W =>
    ‖LinearMap.toContinuousLinearMap a.linear‖₊) (fun _ _ => zero_le) ha

end PL

namespace KirbySiebenmann

variable {ι : Type*} {S : Set ι}

/-- A piecewise-linear isotopy is Lipschitz in the time, and its inverse is Lipschitz in the point,
with one constant. -/
theorem exists_lipschitzOnWith [Fintype ι] {F : ℝ × (ι → ℝ) → ι → ℝ} (hc : Continuous F)
    (hF : ∀ p, PL.IsAffineSelectionAt id F p) (hS : ∀ t, ∃ e ∈ torusGroup S, ∀ x, e x = F (t, x)) :
    ∃ K : ℝ≥0, (∀ x, LipschitzOnWith K (fun t => F (t, x)) (Icc 0 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, AntilipschitzWith K fun x => F (t, x) := by
  classical
  let P : Set (ℝ × (ι → ℝ)) := Icc (0 : ℝ) 1 ×ˢ univ
  let Φ (q : P) : ℝ × (ι → ℝ) := (q.1.1, F q)
  have hΦ : Continuous Φ := (continuous_fst.comp continuous_subtype_val).prodMk
    (hc.comp continuous_subtype_val)
  have hi : Function.Injective Φ := fun q r h => by
    obtain ⟨e, -, he⟩ := hS q.1.1
    obtain ⟨h1, h2⟩ : q.1.1 = r.1.1 ∧ F q = F r := Prod.ext_iff.1 h
    refine Subtype.ext (Prod.ext h1 (e.injective ?_))
    rw [he, he]
    exact h2.trans (congrArg F (Prod.ext h1.symm rfl))
  have h1 (q : P) : PL.IsAffineSelectionAt Subtype.val Φ q := by
    obtain ⟨u, hu, A, hA⟩ := hF q
    refine ⟨_, continuous_subtype_val.continuousAt hu,
      A.image fun a => (AffineMap.fst : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ).prod a, fun y hy => ?_⟩
    obtain ⟨a, ha, h⟩ := hA _ hy
    exact ⟨_, Finset.mem_image_of_mem _ ha, Prod.ext rfl h⟩
  have h2 (q : P) : PL.IsAffineSelectionAt Φ Subtype.val q :=
    (h1 q).inverse (κ := Unit) (C := fun _ => P) (fun _ => (convex_Icc _ _).prod convex_univ)
      (iUnion_const _).symm univ_mem hΦ.continuousOn hi.injOn
  let B (K : ℝ≥0) (y : P) : Prop := ∀ᶠ z in 𝓝 y, dist (Φ z) (Φ y) ≤ K * dist (z : ℝ × (ι → ℝ)) y ∧
    dist (z : ℝ × (ι → ℝ)) y ≤ K * dist (Φ z) (Φ y)
  have hmono {K K' : ℝ≥0} (h : K ≤ K') {y : P} (hy : B K y) : B K' y := hy.mono fun z hz =>
    ⟨hz.1.trans (by gcongr), hz.2.trans (by gcongr)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ y ∈ {q : P | q.1.2 ∈ Icc (0 : ι → ℝ) 1}, B K y := by
    have hcomp : IsCompact {q : P | q.1.2 ∈ Icc (0 : ι → ℝ) 1} := by
      refine (isClosed_Icc.prod isClosed_univ).isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_Icc.prod isCompact_Icc) |>.of_isClosed_subset ?_ fun q hq => ⟨q.2.1, hq⟩
      exact isClosed_Icc.preimage (continuous_snd.comp continuous_subtype_val)
    refine hcomp.induction_on (p := fun s => ∃ K : ℝ≥0, ∀ y ∈ s, B K y) ⟨0, by simp⟩
      (fun s t hst ⟨K, hK⟩ => ⟨K, fun y hy => hK y (hst hy)⟩) (fun s t ⟨K, hK⟩ ⟨K', hK'⟩ =>
        ⟨max K K', fun y hy => hy.elim (fun hy => hmono (le_max_left _ _) (hK y hy)) fun hy =>
          hmono (le_max_right _ _) (hK' y hy)⟩) fun q _ => ?_
    obtain ⟨K, hK⟩ := (h1 q).exists_dist_le continuous_subtype_val hΦ
    obtain ⟨K', hK'⟩ := (h2 q).exists_dist_le hΦ continuous_subtype_val
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (hK.and hK'), max K K', fun y hy => (hy.1.and hy.2).mono
      fun z hz => ⟨hz.1.trans (by gcongr; exact le_max_left _ _),
        hz.2.trans (by gcongr; exact le_max_right _ _)⟩⟩
  have hB (y : P) : B (max K 1) y := by
    by_cases hy : ∃ j ∉ S, y.1.2 j ∉ Icc (0 : ℝ) 1
    · obtain ⟨j, hj, hy⟩ := hy
      have h : ∀ z : P, z.1.2 j ∉ Ioo (0 : ℝ) 1 → Φ z = z := fun z hz => by
        obtain ⟨e, he, h⟩ := hS z.1.1
        exact Prod.ext rfl ((h _).symm.trans (he.2.2 _ j hj hz))
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage (by fun_prop :
        Continuous fun z : P => z.1.2 j)).mem_nhds hy] with z hz
      rw [h z fun h => hz (Ioo_subset_Icc_self h), h y fun h => hy (Ioo_subset_Icc_self h),
        and_self]
      exact le_mul_of_one_le_left dist_nonneg (le_max_right (K : ℝ) 1)
    · push Not at hy
      let v (i : ι) : ℤ := if i ∈ S then ⌊y.1.2 i⌋ else 0
      let w : ℝ × (ι → ℝ) := (0, fun i => (v i : ℝ))
      let τ (z : P) : P := ⟨z - w, by simpa [w] using z.2.1, trivial⟩
      have hτ : Continuous τ := (continuous_subtype_val.sub continuous_const).subtype_mk _
      have hΦτ (z : P) : Φ z = Φ (τ z) + w := by
        obtain ⟨e, he, h⟩ := hS z.1.1
        have h2 := he.2.1 v (z.1.2 - w.2) fun i hi => if_neg hi
        refine Prod.ext (by simp [Φ, τ, w]) ?_
        have h3 : (z : ℝ × (ι → ℝ)) - w = (z.1.1, z.1.2 - w.2) := Prod.ext (sub_zero _) rfl
        exact (h z.1.2).symm.trans ((congrArg e (sub_add_cancel _ _).symm).trans
          (h2.trans (congrArg (· + w.2) ((h _).trans (congrArg F h3.symm)))))
      have hd (z z' : P) : dist (z : ℝ × (ι → ℝ)) z' = dist (τ z : ℝ × (ι → ℝ)) (τ z') :=
        (dist_sub_right _ _ _).symm
      refine (hτ.continuousAt.eventually (hmono (le_max_left K 1) (hK (τ y) ?_))).mono
        fun z hz => ?_
      · rw [mem_ofPred_eq, ← pi_univ_Icc, mem_univ_pi]
        intro i
        by_cases hi : i ∈ S
        · simp [τ, w, v, hi, Int.self_sub_floor, Int.fract_nonneg, (Int.fract_lt_one _).le]
        · simpa [τ, w, v, hi] using hy i hi
      · rwa [hΦτ, hΦτ y, dist_add_right, hd]
  have hP (p : ℝ × (ι → ℝ)) (hp : p ∈ P) : ∀ᶠ q in 𝓝[P] p, dist (q.1, F q) (p.1, F p) ≤
      (max K 1 : ℝ≥0) * dist q p ∧ dist q p ≤ (max K 1 : ℝ≥0) * dist (q.1, F q) (p.1, F p) := by
    rw [nhdsWithin_eq_map_subtype_coe hp, eventually_map]
    exact hB ⟨p, hp⟩
  refine ⟨max K 1, fun x => (convex_Icc _ _).lipschitzOnWith_of_eventually fun t ht => ?_,
    fun t ht => ?_⟩
  · have h : Tendsto (fun s => (s, x)) (𝓝[Icc (0 : ℝ) 1] t) (𝓝[P] (t, x)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto t).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun s hs => ⟨hs, trivial⟩⟩
    filter_upwards [h.eventually (hP _ ⟨ht, trivial⟩)] with s hs
    exact ((le_max_right _ _).trans hs.1).trans (by simp)
  · obtain ⟨e, -, he⟩ := hS t
    have h : LipschitzOnWith (max K 1) e.symm univ :=
      convex_univ.lipschitzOnWith_of_eventually fun y _ => by
        have h : Tendsto (fun z => (t, e.symm z)) (𝓝[univ] y) (𝓝[P] (t, e.symm y)) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk e.symm.continuous).tendsto
            y).mono_left nhdsWithin_le_nhds, .of_forall fun s => ⟨ht, trivial⟩⟩
        filter_upwards [h.eventually (hP _ ⟨ht, trivial⟩)] with z hz
        simpa [← he] using hz.2
    refine .of_le_mul_dist fun x y => ?_
    simpa [← he] using h.dist_le_mul (e x) trivial (e y) trivial

/-- **An isotopy at a variable time.**  Where the time varies slowly with the point, an isotopy
gives a homeomorphism. -/
theorem exists_homeomorph_run [Fintype ι] {F : ℝ × (ι → ℝ) → ι → ℝ} (hc : Continuous F)
    (he : ∀ t, ∃ e : (ι → ℝ) ≃ₜ (ι → ℝ), ∀ x, e x = F (t, x)) {K Λ : ℝ≥0}
    (hLt : ∀ x, LipschitzOnWith K (fun t => F (t, x)) (Icc 0 1))
    (hLx : ∀ t ∈ Icc (0 : ℝ) 1, AntilipschitzWith K fun x => F (t, x)) (hK : K * K * Λ ≤ 1 / 2)
    {θ : (ι → ℝ) → ℝ} (hθ : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hΛ : LipschitzWith Λ θ) :
    ∃ e : (ι → ℝ) ≃ₜ (ι → ℝ), ∀ x, e x = F (θ x, x) := by
  choose e he using he
  have hd (x y z : ι → ℝ) : K * dist (F (θ x, z)) (F (θ y, z)) ≤ dist x y / 2 :=
    calc _ ≤ K * (K * (Λ * dist x y)) := by
          gcongr
          exact ((hLt z).dist_le_mul _ (hθ x) _ (hθ y)).trans (by gcongr; exact hΛ.dist_le_mul x y)
      _ = (K * K * Λ : ℝ≥0) * dist x y := by push_cast; ring
      _ ≤ (1 / 2 : ℝ≥0) * dist x y := by gcongr
      _ = _ := by push_cast; ring
  have hg : AntilipschitzWith (2 * K) fun x => F (θ x, x) := .of_le_mul_dist fun x y => by
    have h : dist x y ≤ K * dist (F (θ x, x)) (F (θ x, y)) := (hLx _ (hθ x)).le_mul_dist x y
    have h2 : K * dist (F (θ x, x)) (F (θ x, y)) ≤
        K * (dist (F (θ x, x)) (F (θ y, y)) + dist (F (θ y, y)) (F (θ x, y))) := by
      gcongr
      exact dist_triangle _ _ _
    have h3 := hd y x y
    rw [dist_comm y x] at h3
    push_cast
    linarith
  have hs : Function.Surjective fun x => F (θ x, x) := fun y => by
    have h : ContractingWith (1 / 2) fun x => (e (θ x)).symm y := by
      refine ⟨by norm_num, .of_dist_le_mul fun x x' => ?_⟩
      have h := (hLx _ (hθ x)).le_mul_dist ((e (θ x)).symm y) ((e (θ x')).symm y)
      have h2 := hd x' x ((e (θ x')).symm y)
      simp only [← he, Homeomorph.apply_symm_apply, dist_comm x' x] at h h2
      push_cast
      linarith
    exact ⟨h.fixedPoint _, (he _ _).symm.trans ((e _).symm_apply_eq.1 h.fixedPoint_isFixedPt).symm⟩
  exact ⟨⟨.ofBijective _ ⟨hg.injective, hs⟩, hc.comp (hΛ.continuous.prodMk continuous_id),
    (hg.to_rightInverse (Equiv.ofBijective _ ⟨hg.injective, hs⟩).right_inv).continuous⟩,
    fun _ => rfl⟩

/-- Division by `L` as a Lipschitz map. -/
theorem lipschitzWith_div (L : ℝ≥0) : LipschitzWith L⁻¹ fun r : ℝ => r / L := by
  simpa [div_eq_inv_mul] using lipschitzWith_smul (α := ℝ) (β := ℝ) (L : ℝ)⁻¹

/-- A time that an isotopy of the given speed may take. -/
theorem exists_nat_mul_inv_le (K : ℝ≥0) : ∃ m : ℕ, 0 < m ∧ K * K * (m : ℝ≥0)⁻¹ ≤ 1 / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (K * K) + 1)
  have hm0 : (0 : ℝ≥0) < m := lt_of_lt_of_le (by positivity) hm
  refine ⟨m, Nat.cast_pos.1 hm0, ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ hm0, div_mul_eq_mul_div, one_mul, le_div_iff₀ two_pos, mul_comm]
  exact le_self_add.trans hm

/-- **An isotopy run slowly.**  If `f` is isotopic to the identity, then a piecewise-linear
homeomorphism of the universal cover, periodic in the other directions of the torus, is `f` from
the level `-1` on and the identity far down. -/
theorem IsIsotopic.exists_slow [Finite ι] {S : Set ι} {i₀ : ι} {f : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (h : IsIsotopic S 1 f) :
    ∃ (n : ℕ) (G : (ι → ℝ) ≃ₜ (ι → ℝ)), (∀ x, PL.IsAffineSelectionAt id G x) ∧
      (∀ (v : ι → ℤ) (x : ι → ℝ), (∀ i ∉ S \ {i₀}, v i = 0) →
        G (x + fun i => (v i : ℝ)) = G x + fun i => (v i : ℝ)) ∧
      (∀ x : ι → ℝ, ∀ i ∉ S, x i ∉ Ioo (0 : ℝ) 1 → G x = x) ∧
      (∀ x, -1 ≤ x i₀ → G x = f x) ∧ ∀ x, x i₀ ≤ -(n : ℝ) → G x = x := by
  cases nonempty_fintype ι
  obtain ⟨H, hc, hF, hS, h0, h1⟩ := h
  obtain ⟨K, hLt, hLx⟩ := exists_lipschitzOnWith hc hF hS
  obtain ⟨m, hm, hK⟩ := exists_nat_mul_inv_le K
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the time at which the isotopy has arrived at a point
  let θ (x : ι → ℝ) : ℝ := max 0 (min 1 ((x i₀ + (m + 1)) / m))
  have hθl : LipschitzWith (m : ℝ≥0)⁻¹ θ := by
    have h : LipschitzWith 1 fun x : ι → ℝ => x i₀ + (m + 1 : ℝ) := .of_dist_le_mul fun x y => by
      simpa using dist_le_pi_dist x y i₀
    simpa using (((lipschitzWith_div m).comp h).const_min 1).const_max 0
  obtain ⟨G, hG⟩ := exists_homeomorph_run hc (fun t => (hS t).imp fun e he => he.2) hLt hLx hK
    (θ := θ) (fun x => ⟨le_max_left _ _, by simp [θ]⟩) hθl
  refine ⟨m + 1, G, fun x => ?_, fun v x hv => ?_, fun x j hj hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have h : PL.IsAffineSelectionAt id θ x := by
      simp only [θ, div_eq_mul_inv]
      exact (PL.isAffineSelectionAt_const 0).max ((PL.isAffineSelectionAt_const 1).min
        ((((PL.isAffineSelectionAt_affine (ι := id) (.id ℝ (ι → ℝ))).apply i₀).add
          (PL.isAffineSelectionAt_const _)).mul_const _))
    exact ((hF (θ x, x)).comp (f' := fun x => (θ x, x))
      (h.prodMk (PL.isAffineSelectionAt_affine (.id ℝ _)))
        (hθl.continuous.prodMk continuous_id).continuousAt).congr_of_eventuallyEq (.of_forall hG)
  · have h : θ (x + fun j => (v j : ℝ)) = θ x := by simp [θ, hv i₀]
    obtain ⟨e, he, he'⟩ := hS (θ x)
    rw [hG, hG, h]
    exact (he' _).symm.trans ((he.2.1 v x fun j hj => hv j fun h => hj h.1).trans
      (congrArg (· + _) (he' x)))
  · obtain ⟨e, he, he'⟩ := hS (θ x)
    exact (hG x).trans ((he' x).symm.trans (he.2.2 x j hj hx))
  · have h : θ x = 1 := by
      have : 1 ≤ (x i₀ + (m + 1)) / m := (one_le_div₀ hm0).2 (by linarith)
      simp [θ, this]
    exact (hG x).trans ((congrArg (H · x) h).trans (h1 x))
  · push_cast at hx
    have h : θ x = 0 := max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le))
    exact (hG x).trans ((congrArg (H · x) h).trans (h0 x))

end KirbySiebenmann

/-
Holomorphic half strips in the symmetric product of a surface near a crossing of two tori.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.FloerAnalysis.SheetCurves.PlaneCorner
import Canon.Lemmas.FloerAnalysis.SheetCurves.TotallyRealTorus
import Canon.Lemmas.FloerAnalysis.SheetCurves.UniformEdge
import Mathlib.Analysis.Complex.Hadamard

/-!
# Half strips near a crossing

Two families of smooth curves on a compact Riemann surface cross at the points of a tuple.  Near the
tuple a holomorphic map of a half strip to the symmetric product consists of one function with
values in a small disc about each of these points.  If the edges of the half strip go to the tori of
the two families, these functions tend to the points.

## Main result

* `FloerAnalysis.exists_nhds_forall_tendsto`
-/

open Complex Filter FloerAnalysis.GenericCurves HeegaardFloer HeegaardFloer.CurveFamily Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace FloerAnalysis

/-! ### The squares of the points of the curves -/

/-- Near a point of a curve the squares of the differences are on one side of a line. -/
theorem exists_le_re_mul_sq {γ : ℝ → ℂ} {e l : ℂ} {θ : ℝ} (hγ : HasDerivAt γ e θ)
    (h : 0 < (l * e ^ 2).re) :
    ∃ m > 0, ∀ᶠ x in 𝓝 θ, m * ‖γ x - γ θ‖ ^ 2 ≤ (l * (γ x - γ θ) ^ 2).re := by
  have hm : 0 < (l * e ^ 2).re / (‖e‖ ^ 2 + 1) := by positivity
  refine ⟨_, hm, ?_⟩
  have h1 : (l * e ^ 2).re / (‖e‖ ^ 2 + 1) * ‖e‖ ^ 2 < (l * e ^ 2).re := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h2 := hasDerivAt_iff_tendsto_slope.1 hγ
  have h3 := ((h2.norm.pow 2).const_mul ((l * e ^ 2).re / (‖e‖ ^ 2 + 1))).eventually_lt
    ((continuous_re.tendsto _).comp ((h2.pow 2).const_mul l)) h1
  rw [eventually_nhdsWithin_iff] at h3
  filter_upwards [h3] with x hx
  obtain rfl | hx0 := eq_or_ne x θ
  · simp
  · have h4 : _ * ‖slope γ θ x‖ ^ 2 < (l * slope γ θ x ^ 2).re := hx hx0
    rw [slope_def_module, real_smul, norm_mul, mul_pow, mul_pow, mul_left_comm, mul_left_comm l,
      ← ofReal_pow, re_ofReal_mul, norm_real, Real.norm_eq_abs, sq_abs] at h4
    exact (lt_of_mul_lt_mul_left h4 (by positivity)).le

/-- The squares of two independent numbers are on different sides of a line. -/
theorem exists_re_mul_sq_pos {a b : ℂ} (h : (conj a * b).im ≠ 0) :
    ∃ l : ℂ, 0 < (l * a ^ 2).re ∧ 0 < (-l * b ^ 2).re := by
  have ha : 0 < normSq a := normSq_pos.2 fun h1 => h (by simp [h1])
  have hb : 0 < normSq b := normSq_pos.2 fun h1 => h (by simp [h1])
  refine ⟨conj a ^ 2 * normSq b - conj b ^ 2 * normSq a, ?_, ?_⟩
  · have h1 : ((conj a ^ 2 * normSq b - conj b ^ 2 * normSq a) * a ^ 2).re =
        2 * normSq a * (conj a * b).im ^ 2 := by
      simp [normSq_apply, pow_two]
      ring
    rw [h1]
    positivity
  · have h1 : (-(conj a ^ 2 * normSq b - conj b ^ 2 * normSq a) * b ^ 2).re =
        2 * normSq b * (conj a * b).im ^ 2 := by
      simp [normSq_apply, pow_two]
      ring
    rw [h1]
    positivity

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- In the chart at a point of a family of curves, the squares of the points of the curves near it
are on one side of a line. -/
theorem exists_le_re_mul_sq_chart (hc : IsCurveFamily c) {k : Fin d} {s : Circle} {l : ℂ}
    (hl : 0 < (l * velocity (c k) s ^ 2).re) : ∃ m > 0, ∀ᶠ q in 𝓝 (c k s), q ∈ (⋃ j, range (c j)) →
      m * ‖chartAt ℂ (c k s) q - chartAt ℂ (c k s) (c k s)‖ ^ 2 ≤
        (l * (chartAt ℂ (c k s) q - chartAt ℂ (c k s) (c k s)) ^ 2).re := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨m, hm, h1⟩ := exists_le_re_mul_sq (hasDerivAt_velocity (hc.contMDiff k) θ) hl
  have h2 : ∀ᶠ q in 𝓝 (c k (Circle.exp θ)), q ∈ (⋃ j, range (c j)) → q ∈ range (c k) := by
    have h3 (j : Fin d) : ∀ᶠ q in 𝓝 (c k (Circle.exp θ)), q ∈ range (c j) → q ∈ range (c k) := by
      by_cases hj : j = k
      · exact Eventually.of_forall fun q hq => hj ▸ hq
      · refine ((isCompact_range (hc.continuous j)).isClosed.isOpen_compl.eventually_mem
          fun h => ?_).mono fun q hq h => (hq h).elim
        exact disjoint_left.1 (hc.disjoint hj) h ⟨_, rfl⟩
    filter_upwards [eventually_all.2 h3] with q hq h4
    exact (mem_iUnion.1 h4).elim hq
  have ho : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  refine ⟨m, hm, ((eventually_nhdsWithin_iff (s := range (c k)).1 ?_).and h2).mono
    fun q hq hq' => hq.1 (hq.2 hq')⟩
  rwa [← ((hc.continuous k).isClosedEmbedding (hc.injective k)).isEmbedding.map_nhds_eq,
    ← ho.map_nhds_eq Circle.exp.continuous.continuousAt, Filter.map_map, eventually_map]

/-- In the chart at a crossing of two families of curves, the squares of the points of the families
near it are on different sides of a line. -/
theorem exists_re_mul_sq_of_crosses (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hx : Crosses a b) {p : S} (hpa : p ∈ ⋃ j, range (a j)) (hpb : p ∈ ⋃ j, range (b j)) :
    ∃ m > 0, ∃ l : ℂ, ∀ᶠ q in 𝓝 p,
      (q ∈ (⋃ j, range (a j)) → m * ‖chartAt ℂ p q - chartAt ℂ p p‖ ^ 2 ≤
        (l * (chartAt ℂ p q - chartAt ℂ p p) ^ 2).re) ∧
      (q ∈ (⋃ j, range (b j)) → (l * (chartAt ℂ p q - chartAt ℂ p p) ^ 2).re ≤
        -(m * ‖chartAt ℂ p q - chartAt ℂ p p‖ ^ 2)) := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hpa
  obtain ⟨j, t, hst⟩ := mem_iUnion.1 hpb
  obtain ⟨l, hl, hl'⟩ := exists_re_mul_sq_pos (hx i j s t hst.symm)
  obtain ⟨m, hm, h1⟩ := exists_le_re_mul_sq_chart ha hl
  obtain ⟨m', hm', h2⟩ := exists_le_re_mul_sq_chart hb hl'
  rw [hst] at h2
  refine ⟨min m m', lt_min hm hm', l, ?_⟩
  filter_upwards [h1, h2] with q h3 h4
  refine ⟨fun hq => le_trans ?_ (h3 hq), fun hq => ?_⟩
  · gcongr
    exact min_le_left _ _
  · have h5 := h4 hq
    rw [neg_mul, neg_re] at h5
    refine le_neg.1 (le_trans ?_ h5)
    gcongr
    exact min_le_right _ _

end Curves

/-! ### Tuples with one point in each disc -/

section Tuples

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
  {s : SymmetricProductSpace S g}

/-- The point of a tuple in a disc, given by its coordinate. -/
theorem symm_add_coordinate_mem (hs : s ∈ onePoint φ c r g) : ‖coordinate φ c r s‖ < r ∧
    φ.symm (c + coordinate φ c r s) ∈ points s := by
  obtain ⟨q, t, h1, h2, h3, h4⟩ := hs
  rw [coordinate_eq h1 h2 h3 h4, add_sub_cancel, φ.left_inv h2, h1]
  exact ⟨h3, Multiset.mem_cons_self _ _⟩

/-- **A tuple with one point in each of some disjoint discs** consists of these points. -/
theorem mk_symm_add_coordinate {φ : Fin g → OpenPartialHomeomorph S ℂ} {c : Fin g → ℂ}
    {r : Fin g → ℝ} {W : Fin g → Set S} (hW : Pairwise (Function.onFun Disjoint W))
    (h : ∀ j, ∀ w ∈ closedBall (c j) (r j), (φ j).symm w ∈ W j)
    (hs : ∀ j, s ∈ onePoint (φ j) (c j) (r j) g) :
    SymmetricProductSpace.mk (fun j => (φ j).symm (c j + coordinate (φ j) (c j) (r j) s)) = s := by
  have hmem (j : Fin g) : (φ j).symm (c j + coordinate (φ j) (c j) (r j) s) ∈ W j :=
    h j _ (by simpa [mem_closedBall_iff_norm] using (symm_add_coordinate_mem (hs j)).1.le)
  have hinj : Function.Injective fun j =>
      (φ j).symm (c j + coordinate (φ j) (c j) (r j) s) := fun i j hij => by
    by_contra h1
    have h2 := hmem i
    rw [show (φ i).symm (c i + coordinate (φ i) (c i) (r i) s) = _ from hij] at h2
    exact disjoint_left.1 (hW h1) h2 (hmem j)
  refine SymmetricProductSpace.ext (Multiset.eq_of_le_of_card_le ?_ ?_)
  · rw [points_mk, ← Fin.univ_val_map, Multiset.le_iff_subset (Finset.univ.nodup.map hinj)]
    intro q hq
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hq
    exact (symm_add_coordinate_mem (hs j)).2
  · rw [card_points, card_points]

end Tuples

/-! ### Half strips -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {a b : Fin g → Circle → S}

/-- **Half strips near a crossing** tend to it. -/
theorem exists_nhds_forall_tendsto [CompactSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hx : Crosses a b)
    (hab : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a i (Circle.exp θ)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    {x : SymmetricProductSpace S g}
    (hxa : x ∈ torus fun j => range (a j)) (hxb : x ∈ torus fun j => range (b j)) :
    ∃ U ∈ 𝓝 x, ∀ (f : ℝ × ℝ → SymmetricProductSpace S g) (T : ℝ),
      ContinuousOn f (Icc 0 1 ×ˢ Ici T) → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ)
        (fun ζ : ℂ => f (ζ.re, ζ.im)) (verticalStrip 0 1 ∩ {ζ | T < ζ.im}) →
      (∀ t, T ≤ t → f (0, t) ∈ torus (fun j => range (b j)) ∧
        f (1, t) ∈ torus fun j => range (a j)) →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici T, f z ∈ U) →
        Tendsto f (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap Prod.snd atTop) (𝓝 x) := by
  obtain ⟨p, hp, rfl⟩ := id hxa
  have hpb (j : Fin g) : p j ∈ ⋃ i, range (b i) :=
    mem_circleSet_of_mem_torus hxb (mem_points_mk.2 ⟨j, rfl⟩)
  have hinj : Function.Injective p := fun i j hij => by
    by_contra h
    exact disjoint_left.1 (ha.disjoint h) (hp i) (hij ▸ hp j)
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin g → OpenPartialHomeomorph S ℂ, ∀ j, φ j = chartAt ℂ (p j) :=
    ⟨_, fun j => rfl⟩
  have hφA (j : Fin g) : φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
    hφ j ▸ IsManifold.chart_mem_maximalAtlas (p j)
  have hφp (j : Fin g) : p j ∈ (φ j).source := hφ j ▸ mem_chart_source ℂ (p j)
  have hsymm (j : Fin g) : Tendsto (φ j).symm (𝓝 (φ j (p j))) (𝓝 (p j)) := by
    have h1 := ((φ j).continuousAt_symm ((φ j).map_source (hφp j))).tendsto
    rwa [(φ j).left_inv (hφp j)] at h1
  have hcr (j : Fin g) := exists_re_mul_sq_of_crosses ha hb hx (mem_iUnion.2 ⟨j, hp j⟩) (hpb j)
  simp only [← hφ] at hcr
  choose m hm l hcr using hcr
  -- disjoint discs about the points of `x`
  obtain ⟨W, hW, hWd⟩ := (finite_range p).t2_separation
  have hr (j : Fin g) := nhds_basis_closedBall.eventually_iff.1
      (((φ j).open_target.eventually_mem ((φ j).map_source (hφp j))).and
        ((hsymm j).eventually (((hW (p j)).2.eventually_mem (hW (p j)).1).and (hcr j))))
  choose r hr0 hr using hr
  have hrt (j : Fin g) : closedBall (φ j (p j)) (r j) ⊆ (φ j).target := fun w hw => (hr j hw).1
  have hx1 : ∀ j, SymmetricProductSpace.mk p ∈ onePoint (φ j) (φ j (p j)) (r j) g := by
    refine fun j => ⟨p j, _, points_mk_eq_cons p j, hφp j, by simpa using hr0 j, fun q hq hqs => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hq
    by_contra! h
    have h1 := (hr j (mem_closedBall_iff_norm.2 h)).2.1
    rw [(φ j).left_inv hqs] at h1
    exact disjoint_left.1 (hWd ⟨i, rfl⟩ ⟨j, rfl⟩ (hinj.ne (Finset.ne_of_mem_erase
      (Finset.mem_def.2 hi)))) (hW (p i)).1 h1
  have hone : ∀ᶠ s in 𝓝 (SymmetricProductSpace.mk p), ∀ j,
      s ∈ onePoint (φ j) (φ j (p j)) (r j) g :=
    eventually_all.2 fun j => (isOpen_onePoint (hrt j)).eventually_mem (hx1 j)
  -- the coordinates of the points, cut off away from `x`
  obtain ⟨e, he, hex⟩ : ∃ e : SymmetricProductSpace S g → Fin g → ℂ,
      ContMDiff 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, Fin g → ℂ) 2 e ∧ ∀ᶠ s in 𝓝 (SymmetricProductSpace.mk p),
        ∀ j, e s j = coordinate (φ j) (φ j (p j)) (r j) s := by
    obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Fin g → ℂ))
      (SymmetricProductSpace.mk p)).mem_iff.1 hone
    refine ⟨fun s => χ s • fun j => coordinate (φ j) (φ j (p j)) (r j) s,
      contMDiff_of_tsupport fun s hs => ?_, ?_⟩
    · refine (χ.contMDiffAt.of_le ENat.LEInfty.out).smul (contMDiffAt_pi_space.2 fun j => ?_)
      have h1 := (contMDiffOn_coordinate (hφA j) (hrt j)).contMDiffAt
        ((isOpen_onePoint (hrt j)).mem_nhds (hχ (tsupport_smul_subset_left _ _ hs) j))
      exact ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
    · filter_upwards [χ.eventuallyEq_one] with s hs j
      simp [hs]
  have hcomp {c : Fin g → Circle → S} (hc : IsCurveFamily c) :
      IsCompact (torus fun j => range (c j)) :=
    (isCompact_pi_infinite fun j => isCompact_range (hc.continuous j)).image
      isQuotientMap_mk.continuous
  obtain ⟨Na, hNa, hTa, hua⟩ :=
    (isTotallyRealSet_torus ha fun k => (hab k).1).exists_uniformContinuousOn (hcomp ha) he
  obtain ⟨Nb, hNb, hTb, hub⟩ :=
    (isTotallyRealSet_torus hb fun k => (hab k).2).exists_uniformContinuousOn (hcomp hb) he
  refine ⟨_, hone.and (hex.and ((hNa.eventually_mem (hTa hxa)).and
    (hNb.eventually_mem (hTb hxb)))), fun f T hf hd h01 hU => ?_⟩
  have hU' {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : T ≤ t) := hU (s, t) ⟨hs, ht⟩
  have hsq {s : SymmetricProductSpace S g} {j : Fin g}
      (hs : s ∈ onePoint (φ j) (φ j (p j)) (r j) g) :
      (s ∈ torus (fun j => range (a j)) → m j * ‖coordinate (φ j) (φ j (p j)) (r j) s‖ ^ 2 ≤
        (l j * coordinate (φ j) (φ j (p j)) (r j) s ^ 2).re) ∧
      (s ∈ torus (fun j => range (b j)) → (l j * coordinate (φ j) (φ j (p j)) (r j) s ^ 2).re ≤
        -(m j * ‖coordinate (φ j) (φ j (p j)) (r j) s‖ ^ 2)) := by
    obtain ⟨h1, h2⟩ := symm_add_coordinate_mem hs
    have h3 : φ j (p j) + coordinate (φ j) (φ j (p j)) (r j) s ∈ closedBall (φ j (p j)) (r j) := by
      simpa [mem_closedBall_iff_norm] using h1.le
    have h4 := (hr j h3).2.2
    rw [(φ j).right_inv (hrt j h3), add_sub_cancel_left] at h4
    exact ⟨fun h => h4.1 (mem_circleSet_of_mem_torus h h2),
      fun h => h4.2 (mem_circleSet_of_mem_torus h h2)⟩
  have hfc : ContinuousOn (fun ζ : ℂ => f (ζ.re, ζ.im)) (Icc 0 1 ×ℂ Ici T) :=
    hf.comp (by fun_prop) fun ζ hζ => ⟨hζ.1, hζ.2⟩
  have hfd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ : ℂ => f (ζ.re, ζ.im))
      (Ioo 0 1 ×ℂ Ioi T) := hd.mono fun ζ hζ => ⟨hζ.1, hζ.2⟩
  have hF (j : Fin g) : ∀ ε > 0, ∃ R, ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → R ≤ ζ.im →
      ‖coordinate (φ j) (φ j (p j)) (r j) (f (ζ.re, ζ.im))‖ ≤ ε := by
    intro ε hε
    have hic : Icc 0 1 ×ℂ Ici (T + 1) ⊆ Icc 0 1 ×ℂ Ici T := fun ζ hζ =>
      ⟨hζ.1, (lt_add_one T).le.trans hζ.2⟩
    have hio : Ioo 0 1 ×ℂ Ioi (T + 1) ⊆ Ioo 0 1 ×ℂ Ioi T := fun ζ hζ =>
      ⟨hζ.1, (lt_add_one T).trans hζ.2⟩
    refine exists_forall_norm_le_of_crossing (T := T + 1) (hr0 j) (hm j) (l := l j)
      ((contMDiffOn_coordinate (hφA j) (hrt j)).continuousOn.comp (hfc.mono hic)
        fun ζ hζ => (hU' (hic hζ).1 (hic hζ).2).1 j)
      (mdifferentiableOn_iff_differentiableOn.1 (((contMDiffOn_coordinate
        (hφA j) (hrt j)).mdifferentiableOn (by simp)).comp (hfd.mono hio) fun ζ hζ =>
          (hU' (Ioo_subset_Icc_self hζ.1) (le_of_lt (hio hζ).2)).1 j))
      (fun ζ hζ => (symm_add_coordinate_mem ((hU' (hic hζ).1 (hic hζ).2).1 j)).1.le)
      (fun t ht => ?_) (fun t ht => ?_) ?_ ?_ hε
    · have h1 : T ≤ t := by linarith
      simpa using (hsq ((hU' (s := 0) (by simp) h1).1 j)).2 (h01 t h1).1
    · have h1 : T ≤ t := by linarith
      simpa using (hsq ((hU' (s := 1) (by simp) h1).1 j)).1 (h01 t h1).2
    · have h1 := (hub _ T hfc hfd fun ζ hζ => (hU' hζ.1 hζ.2).2.2.2).1 fun t ht => by
        simpa using (h01 t ht).1
      exact ((Pi.uniformContinuous_proj (fun _ => ℂ) j).comp_uniformContinuousOn h1).congr
        fun t ht => (hU' (by simp) (by simpa using (lt_add_one T).le.trans ht)).2.1 j
    · have h1 := (hua _ T hfc hfd fun ζ hζ => (hU' hζ.1 hζ.2).2.2.1).2 fun t ht => by
        simpa using (h01 t ht).2
      exact ((Pi.uniformContinuous_proj (fun _ => ℂ) j).comp_uniformContinuousOn h1).congr
        fun t ht => (hU' (by simp) (by simpa using (lt_add_one T).le.trans ht)).2.1 j
  have hev (R : ℝ) : ∀ᶠ z : ℝ × ℝ in 𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap Prod.snd atTop,
      z.1 ∈ Icc (0 : ℝ) 1 ∧ R ≤ z.2 := by
    filter_upwards [mem_inf_of_left (mem_principal_self _),
      mem_inf_of_right (preimage_mem_comap (Ici_mem_atTop R))] with z h1 h2
    exact ⟨h1.1, h2⟩
  have hT : Tendsto (fun z => SymmetricProductSpace.mk fun j => (φ j).symm
      (φ j (p j) + coordinate (φ j) (φ j (p j)) (r j) (f z)))
      (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap Prod.snd atTop) (𝓝 (SymmetricProductSpace.mk p)) := by
    refine (isQuotientMap_mk.continuous.tendsto p).comp (tendsto_pi_nhds.2 fun j =>
      (hsymm j).comp (nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_))
    obtain ⟨R, hR⟩ := hF j ε hε
    filter_upwards [hev R] with z hz
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    exact hR ⟨z.1, z.2⟩ hz.1 hz.2
  refine hT.congr' ((hev T).mono fun z hz => ?_)
  exact mk_symm_add_coordinate (fun i j hij => hWd ⟨i, rfl⟩ ⟨j, rfl⟩ (hinj.ne hij))
    (fun j w hw => (hr j hw).2.1) (hU' hz.1 hz.2).1

end FloerAnalysis

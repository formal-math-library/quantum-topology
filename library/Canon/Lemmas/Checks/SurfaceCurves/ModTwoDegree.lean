/-
The parity of the geometric intersection number of two curves is a degree.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.BandCollapse
import Canon.Lemmas.Checks.SurfaceCurves.TransverseMinimum
import Canon.Lemmas.Surface.CrossingSides
import Canon.Lemmas.Surface.EvenParity

/-!
# The intersection number modulo two as a degree

Let `β` be a simple closed curve of a surface.  Collapsing a collar of `β` gives a map of the
surface to the circle whose fibre over `1` is `β`, and whose imaginary part takes both signs near
each point of `β`.  This file shows that the geometric intersection number of `β` with a union of
disjoint simple closed curves has the parity of the sum of the degrees of this map along these
curves: it is a homology invariant modulo two, which `Surface.geometricIntersection`, a minimum
over all isotopic copies, does not show by itself.

A copy of `β` with the least number of common points is transverse to the curves
(`Checks.exists_isotopic_transverse_encard_eq`), and at a transverse common point each curve
passes from one side of `β` to the other.

## Main statements

* `Checks.sign_changes_of_chart`: a transverse common point is a crossing.
* `Checks.even_ncard_inter_add_degree`: the number of crossings has the parity of the degree.
* `Checks.exists_collapse_of_isOpenEmbedding`: the collapse of a collar.
* `Checks.exists_geometricIntersection_eq_and_even`: the intersection number modulo two is a
  degree.
-/

open Set Function Topology Surface

noncomputable section

namespace Checks

variable {X : Type*} [TopologicalSpace X]

/-- **A transverse common point is a crossing.**  Let a chart around a common point of `α` and an
embedded circle `γ` show `α` as the real and `γ` as the imaginary axis.  A continuous function which
vanishes exactly on `α` and takes both signs near the point does so along `γ`. -/
theorem sign_changes_of_chart {α : Set X} {γ : C(Circle, X)} (hγ : Injective γ) {ζ : Circle}
    (he : ∃ e : OpenPartialHomeomorph X ℂ, γ ζ ∈ e.source ∧ e (γ ζ) = 0 ∧
      e '' (α ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (range γ ∩ e.source) = {z | z.re = 0} ∩ e.target) {σ : X → ℝ} (hσ : Continuous σ)
    (hzero : ∀ᶠ x in 𝓝 (γ ζ), x ∈ α ↔ σ x = 0)
    (hsign : ∀ U ∈ 𝓝 (γ ζ), (∃ x ∈ U, 0 < σ x) ∧ ∃ x ∈ U, σ x < 0) :
    ∀ U ∈ 𝓝 ζ, (∃ x ∈ U, 0 < σ (γ x)) ∧ ∃ x ∈ U, σ (γ x) < 0 := by
  intro U hU
  obtain ⟨w, rfl⟩ : ∃ w, Circle.exp w = ζ := ⟨_, Circle.exp_arg ζ⟩
  have hinj : InjOn (fun t => γ (Circle.exp t)) (Icc (w - 1) (w + 1)) := fun s hs t ht h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ h)
    have hpi := Real.pi_gt_three
    have h1 : m = 0 := by
      have h2 : |(m : ℝ) * (2 * Real.pi)| ≤ 2 := by
        rw [← sub_eq_iff_eq_add'.2 hm, abs_le]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      by_contra hm0
      have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith
    simpa [h1] using hm
  obtain ⟨τ, κ, hτ, hκ, hr, hl⟩ := exists_sides_of_crossing (K := range γ)
    (θ := fun t => γ (Circle.exp t)) (by fun_prop) (fun t => mem_range_self _) one_pos hinj
    (hzero.mono fun y hy => ⟨hσ.continuousAt, hy⟩)
    (Filter.frequently_iff.2 fun hV => (hsign _ hV).1)
    (Filter.frequently_iff.2 fun hV => (hsign _ hV).2) he
  -- parameters on the two sides
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1
    (Circle.exp.continuous.continuousAt.preimage_mem_nhds hU)
  have hs : 0 < min (δ / 2) κ := lt_min (half_pos hδ) hκ
  have hsδ : min (δ / 2) κ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hr (w + min (δ / 2) κ) ⟨by linarith, by linarith [min_le_right (δ / 2) κ]⟩
  have h2 := hl (w - min (δ / 2) κ) ⟨by linarith [min_le_right (δ / 2) κ], by linarith⟩
  have hU1 : Circle.exp (w + min (δ / 2) κ) ∈ U := hδU (by simpa [abs_of_pos hs] using hsδ)
  have hU2 : Circle.exp (w - min (δ / 2) κ) ∈ U := hδU (by simpa [abs_of_pos hs] using hsδ)
  rcases hτ with rfl | rfl
  · exact ⟨⟨_, hU1, by linarith⟩, _, hU2, by linarith⟩
  · exact ⟨⟨_, hU2, by linarith⟩, _, hU1, by linarith⟩

/-- Near a point where its real part is positive, a point of the unit circle is `1` exactly if its
imaginary part vanishes. -/
theorem eq_one_iff_im_eq_zero {z : Circle} (hz : 0 < (z : ℂ).re) : z = 1 ↔ (z : ℂ).im = 0 := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply, h] at h1
  exact Circle.ext (Complex.ext (by simp; nlinarith) (by simpa using h))

/-- **Crossings and the degree.**  Let `α` be the fibre over `1` of a map `f` to the circle whose
imaginary part takes both signs near each point of `α`, and let the embedded circle `γ` be
transverse to `α`.  Then the number of common points has the parity of the degree of `f` along
`γ`. -/
theorem even_ncard_inter_add_degree [T2Space X] {α : Set X} (hα : IsCompact α) {f : C(X, Circle)}
    (hone : α = f ⁻¹' {1})
    (hsign : ∀ p ∈ α, ∀ U ∈ 𝓝 p,
      (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0)
    {γ : C(Circle, X)} (hγ : Injective γ)
    (htr : ∀ x ∈ α ∩ range γ, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧ e x = 0 ∧
      e '' (α ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (range γ ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    Even (((α ∩ range γ).ncard : ℤ) + Circle.degree (f.comp γ)) := by
  have hfin := finite_inter_of_forall_exists_chart hα (isCompact_range γ.continuous).isClosed htr
  have himg : γ '' {ζ | (f.comp γ) ζ = 1} = α ∩ range γ := by
    rw [hone, ← image_preimage_eq_inter_range]
    rfl
  have hcross : ∀ ζ, γ ζ ∈ α → ∀ U ∈ 𝓝 ζ, (∃ x ∈ U, 0 < ((f (γ x) : Circle) : ℂ).im) ∧
      ∃ x ∈ U, ((f (γ x) : Circle) : ℂ).im < 0 := by
    intro ζ hζ
    have hopen : IsOpen {x | 0 < ((f x : Circle) : ℂ).re} :=
      isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_subtype_val.comp f.continuous))
    have hζ1 : f (γ ζ) = 1 := by rwa [hone] at hζ
    refine sign_changes_of_chart hγ (htr _ ⟨hζ, mem_range_self ζ⟩)
      (σ := fun x => ((f x : Circle) : ℂ).im)
      (Complex.continuous_im.comp (continuous_subtype_val.comp f.continuous))
      (Filter.mem_of_superset (hopen.mem_nhds (by simp [hζ1])) fun x hx => ?_) (hsign _ hζ)
    show x ∈ α ↔ ((f x : Circle) : ℂ).im = 0
    rw [hone]
    exact eq_one_iff_im_eq_zero hx
  rw [← himg, ncard_image_of_injective _ hγ]
  exact TorusEven.even_ncard_add_degree (Finite.of_finite_image (himg ▸ hfin) hγ.injOn)
    fun ζ hζ => hcross ζ (by rw [hone]; exact hζ)

/-- **The collapse of a collar.**  The middle circle of an open embedding of the annulus is the
fibre over `1` of a map to the circle whose imaginary part takes both signs near each point of the
fibre. -/
theorem exists_collapse_of_isOpenEmbedding [T2Space X] {b : Circle × ℝ → X}
    (hb : IsOpenEmbedding b) :
    ∃ f : C(X, Circle), (range fun z => b (z, 0)) = f ⁻¹' {1} ∧
      ∀ p ∈ range fun z => b (z, 0), ∀ U ∈ 𝓝 p,
        (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0 := by
  classical
  let P : ℝ → Circle := fun t => Circle.exp (Real.pi * max (-1) (min 1 (2 * t)))
  have hP : Continuous P := by fun_prop
  let F : X → Circle := Function.extend b (fun q => P q.2) fun _ => Circle.exp Real.pi
  have hF : ∀ q, F (b q) = P q.2 := fun q => hb.injective.extend_apply _ _ q
  have hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
  have hoff : ∀ x ∉ b '' (univ ×ˢ Icc (-1 : ℝ) 1), F x = Circle.exp Real.pi := by
    intro x hx
    by_cases h : ∃ q, b q = x
    · obtain ⟨q, rfl⟩ := h
      rw [hF]
      refine Skein.KCF.exp_pi_mul_clamp_of_half_lt ?_
      by_contra hq
      have h1 := abs_le.1 (not_lt.1 hq)
      exact hx ⟨q, ⟨mem_univ _, by linarith, by linarith⟩, rfl⟩
    · exact Function.extend_apply' _ _ _ h
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ b '' (univ ×ˢ Icc (-1 : ℝ) 1)
    · obtain ⟨q, -, rfl⟩ := hx
      rw [← hb.continuousAt_iff]
      exact (hP.comp continuous_snd).continuousAt.congr (.of_forall fun q => (hF q).symm)
    · exact continuousAt_const.congr
        (Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hx) fun y hy => (hoff y hy).symm)
  have hpi := Real.pi_pos
  refine ⟨⟨F, hcont⟩, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (hF _).trans (Skein.KCF.exp_pi_mul_clamp_eq_one_iff.2 rfl)
    · intro hx
      have hx1 : F x = 1 := hx
      by_cases h : x ∈ b '' (univ ×ˢ Icc (-1 : ℝ) 1)
      · obtain ⟨⟨z, t⟩, -, rfl⟩ := h
        rw [hF] at hx1
        obtain rfl : t = 0 := Skein.KCF.exp_pi_mul_clamp_eq_one_iff.1 hx1
        exact ⟨z, rfl⟩
      · rw [hoff x h] at hx1
        have h1 := congrArg (fun w : Circle => (w : ℂ).re) hx1
        norm_num [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  · rintro _ ⟨z, rfl⟩ U hU
    have hc : Continuous fun t : ℝ => b (z, t) := hb.continuous.comp (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hU)
    have hs : 0 < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
    have hsε : min (ε / 2) (1 / 4) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hs4 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    generalize min (ε / 2) (1 / 4) = s at hs hsε hs4
    have hsin : 0 < Real.sin (2 * Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    refine ⟨⟨b (z, s), hball (by simpa [abs_of_pos hs] using hsε), ?_⟩,
      b (z, -s), hball (by simpa [abs_of_pos hs] using hsε), ?_⟩
    · show 0 < ((F (b (z, s)) : Circle) : ℂ).im
      rw [hF, Skein.KCF.im_exp_pi_mul_clamp (by rwa [abs_of_pos hs])]
      exact hsin
    · show ((F (b (z, -s)) : Circle) : ℂ).im < 0
      rw [hF, Skein.KCF.im_exp_pi_mul_clamp (by rwa [abs_neg, abs_of_pos hs]), mul_neg,
        Real.sin_neg, neg_lt_zero]
      exact hsin

/-- **The intersection number modulo two is a degree.**  Let `γ i` be disjoint embedded circles, and
let the embedded circle `δ` be the fibre over `1` of a map `g` to the circle whose imaginary part
takes both signs near each of its points.  Then the geometric intersection number of the union of
the circles `γ i` with `δ` has the parity of the sum of the degrees of `g` along the `γ i`. -/
theorem exists_geometricIntersection_eq_and_even [T2Space X] {n : ℕ} {γ : Fin n → C(Circle, X)}
    (hγ : ∀ i, Injective (γ i)) (hd : Pairwise (onFun Disjoint fun i => range (γ i)))
    (hγf : ∀ p ∈ ⋃ i, range (γ i), MarkedSurface.PlanarAt (⋃ i, range (γ i)) p {z | z.im = 0})
    {δ : C(Circle, X)}
    (hδf : ∀ p ∈ range δ, MarkedSurface.PlanarAt (range δ) p {z | z.im = 0})
    {g : C(X, Circle)} (hg : range δ = g ⁻¹' {1})
    (hgs : ∀ p ∈ range δ, ∀ U ∈ 𝓝 p,
      (∃ x ∈ U, 0 < ((g x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((g x : Circle) : ℂ).im < 0) :
    ∃ m : ℕ, geometricIntersection (⋃ i, range (γ i)) (range δ) = m ∧
      Even ((m : ℤ) + ∑ i, Circle.degree (g.comp (γ i))) := by
  have hα : IsCompact (⋃ i, range (γ i)) := isCompact_iUnion fun i =>
    isCompact_range (γ i).continuous
  -- a transverse copy of the circle `δ` with the least number of common points
  obtain ⟨β', hiso, hcard, htr⟩ :=
    exists_isotopic_transverse_encard_eq hα hγf (isCompact_range δ.continuous) hδf
  obtain ⟨h, hc, h0, -, h1⟩ := hiso
  let δ' : C(Circle, X) := ((h 1 : X ≃ₜ X) : C(X, X)).comp δ
  obtain rfl : range δ' = β' := by
    rw [← h1, ← range_comp]
    rfl
  have hfin := finite_inter_of_forall_exists_chart hα (isCompact_range δ'.continuous).isClosed htr
  refine ⟨((⋃ i, range (γ i)) ∩ range δ').ncard, by rw [hfin.cast_ncard_eq, hcard], ?_⟩
  -- the map for the copy
  let g' : C(X, Circle) := g.comp ((h 1).symm : C(X, X))
  have hg' : range δ' = g' ⁻¹' {1} := by
    ext x
    have h3 := Set.ext_iff.1 hg ((h 1).symm x)
    constructor
    · rintro ⟨z, rfl⟩
      exact h3.1 ⟨z, ((h 1).symm_apply_apply _).symm⟩
    · intro hx
      obtain ⟨z, hz⟩ := h3.2 hx
      exact ⟨z, (congrArg (h 1) hz).trans ((h 1).apply_symm_apply x)⟩
  have hgs' : ∀ p ∈ range δ', ∀ U ∈ 𝓝 p,
      (∃ x ∈ U, 0 < ((g' x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((g' x : Circle) : ℂ).im < 0 := by
    rintro _ ⟨z, rfl⟩ U hU
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hgs (δ z) (mem_range_self z) (h 1 ⁻¹' U)
      ((h 1).continuous.continuousAt.preimage_mem_nhds hU)
    refine ⟨⟨h 1 x, hx, ?_⟩, h 1 y, hy, ?_⟩
    · rwa [show g' (h 1 x) = g x from congrArg g ((h 1).symm_apply_apply x)]
    · rwa [show g' (h 1 y) = g y from congrArg g ((h 1).symm_apply_apply y)]
  -- the common points with one circle of the system
  have hcount : ∀ i, Even (((range δ' ∩ range (γ i)).ncard : ℤ) +
      Circle.degree (g.comp (γ i))) := by
    intro i
    have h3 : Circle.degree (g.comp (γ i)) = Circle.degree (g'.comp (γ i)) := by
      rw [degree_comp_eq_of_isotopy g' (γ i) h hc h0]
      congr 1
      ext z
      exact congrArg (fun x => ((g x : Circle) : ℂ)) ((h 1).symm_apply_apply (γ i z)).symm
    rw [h3]
    refine even_ncard_inter_add_degree (isCompact_range δ'.continuous) hg' hgs' (hγ i) ?_
    rintro x ⟨hx, hxi⟩
    obtain ⟨e, hxe, hx0, hea, heb⟩ := htr x ⟨mem_iUnion.2 ⟨i, hxi⟩, hx⟩
    rw [MarkedSurface.image_inter_source_eq_iff] at hea heb
    -- leave out the other circles and turn the chart by a right angle
    have hL : IsClosed (⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j)) :=
      (toFinite {j : Fin n | j ≠ i}).isClosed_biUnion fun j _ =>
        (isCompact_range (γ j).continuous).isClosed
    let e' := (e.restrOpen _ hL.isOpen_compl).transHomeomorph
      (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
    have he' : ∀ y, e' y = Complex.I * e y := fun y => rfl
    have hs : e'.source = e.source ∩ (⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j))ᶜ :=
      e.restrOpen_source _ hL.isOpen_compl
    refine ⟨e', ?_, by rw [he', hx0, mul_zero], ?_, ?_⟩
    · rw [hs]
      refine ⟨hxe, fun hmem => ?_⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hmem
      exact Set.disjoint_left.1 (hd hj) hxj hxi
    · rw [MarkedSurface.image_inter_source_eq_iff]
      intro y hy
      rw [heb y (hs ▸ hy).1]
      simp [he']
    · rw [MarkedSurface.image_inter_source_eq_iff]
      intro y hy
      have hy' : y ∈ e.source ∩ (⋃ j ∈ {j : Fin n | j ≠ i}, range (γ j))ᶜ := hs ▸ hy
      have h4 : y ∈ range (γ i) ↔ y ∈ ⋃ j, range (γ j) := by
        refine ⟨fun h => mem_iUnion.2 ⟨i, h⟩, fun h => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact (hy'.2 (mem_iUnion₂.2 ⟨j, hji, hj⟩)).elim
      rw [h4, hea y hy'.1]
      simp [he']
  -- all common points
  have hsum : ((⋃ i, range (γ i)) ∩ range δ').ncard = ∑ i, (range δ' ∩ range (γ i)).ncard := by
    rw [inter_comm, inter_iUnion, ncard_iUnion_of_finite, finsum_eq_sum_of_fintype]
    · intro i
      exact hfin.subset fun x hx => ⟨mem_iUnion.2 ⟨i, hx.2⟩, hx.1⟩
    · intro i j hij
      exact (hd hij).mono inter_subset_right inter_subset_right
  rw [hsum, Nat.cast_sum, ← Finset.sum_add_distrib]
  exact Finset.even_sum _ fun i _ => hcount i

end Checks

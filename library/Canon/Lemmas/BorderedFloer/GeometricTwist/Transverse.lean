/-
The crossings of a twisted bordered diagram are transverse.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Band

/-!
# Crossings of the twisted loop

If the upper circles cross a band straight, in finitely many of its fibres, then the twisted loop
crosses them transversely in the band, once in each fibre, and off the band nothing changes.  So
the twisted diagram needs no further hypothesis.

## Main results

* `BorderedFloer.GeometricTwist.Band.exists_isCrossingChart`: the crossings in a band.
* `BorderedFloer.GeometricTwist.Band.isBorderedDiagram_twist`: the twisted diagram.
-/

open Set Topology Manifold3

noncomputable section

namespace BorderedFloer.GeometricTwist

variable {M : Type*} [TopologicalSpace M]

/-- An open embedding of the unit disc into a surface that sends the axes to two sets gives a
crossing chart of them. -/
theorem exists_isCrossingChart_of_isOpenEmbedding {S A B : Set M} {p : M}
    {ψ : Metric.ball (0 : ℂ) 1 → S} (hψ : IsOpenEmbedding ψ)
    (h0 : (ψ ⟨0, Metric.mem_ball_self one_pos⟩ : M) = p)
    (hA : ∀ z, (ψ z : M) ∈ A ↔ (z : ℂ).im = 0) (hB : ∀ z, (ψ z : M) ∈ B ↔ (z : ℂ).re = 0) :
    ∃ c, IsCrossingChart S A B p c := by
  have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  have hv : IsOpenEmbedding ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  set e := hv.toOpenPartialHomeomorph
  set c := (hψ.toOpenPartialHomeomorph).symm.trans e with hc
  have hsymm : ∀ z (hz : z ∈ Metric.ball (0 : ℂ) 1), c.symm z = ψ ⟨z, hz⟩ := fun z hz => by
    show ψ (e.symm z) = _
    exact congrArg ψ (hv.toOpenPartialHomeomorph_left_inv (x := ⟨z, hz⟩))
  refine ⟨c, ?_, by rw [hsymm 0 (Metric.mem_ball_self one_pos), h0], fun z hz => ?_⟩
  · ext z
    simp [hc, e]
  · rw [hsymm z hz]
    exact ⟨hA _, hB _⟩

/-- A crossing chart depends only on the sets near the crossing. -/
theorem exists_isCrossingChart_congr {S A A' B B' : Set M} {p : M}
    {c : OpenPartialHomeomorph S ℂ} (h : IsCrossingChart S A B p c) {W : Set M} (hW : IsOpen W)
    (hp : p ∈ W) (hA : ∀ y ∈ W, y ∈ A' ↔ y ∈ A) (hB : ∀ y ∈ W, y ∈ B' ↔ y ∈ B) :
    ∃ c', IsCrossingChart S A' B' p c' := by
  obtain ⟨ht, h0, hz⟩ := h
  have h00 : (0 : ℂ) ∈ c.target := ht ▸ Metric.mem_ball_self one_pos
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ((c.symm z : S) : M) ∈ W :=
    (continuous_subtype_val.continuousAt.comp (c.symm.continuousAt h00)).preimage_mem_nhds
      (hW.mem_nhds (by rw [Function.comp_apply, h0]; exact hp))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hr : (0 : ℝ) < min ε 1 := lt_min hε one_pos
  set r : ℝ := min ε 1
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set μ := Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (inv_ne_zero hr0)
  have hμ : ∀ z : ℂ, μ.symm z = r * z := fun z => by
    simp [μ]
  have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(r : ℂ) * z‖ < r := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hz
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 ((hsmall z hz).trans_le (min_le_right ε 1))
  refine ⟨(c.transHomeomorph μ).trans (OpenPartialHomeomorph.ofSet
    (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball), ?_, ?_,
    fun z hz' => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target]
    refine inter_eq_left.2 fun z hz => ?_
    show μ.symm z ∈ c.target
    rw [hμ, ht]
    exact hin z hz
  · show ((c.symm (μ.symm 0) : S) : M) = p
    rw [hμ, mul_zero, h0]
  · show (((c.symm (μ.symm z) : S) : M) ∈ A' ↔ _) ∧ (((c.symm (μ.symm z) : S) : M) ∈ B' ↔ _)
    rw [hμ]
    have hmem : ((c.symm ((r : ℂ) * z) : S) : M) ∈ W :=
      hball (mem_ball_zero_iff.2 ((hsmall z hz').trans_le (min_le_left ε 1)))
    obtain ⟨h1, h2⟩ := hz _ (hin z hz')
    rw [hA _ hmem, hB _ hmem, h1, h2]
    constructor <;> simp [hr.ne']

namespace Band

variable {bd : Set M} {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {α : Fin g → Circle → M}
  {β : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {a b : ℝ}
  (B : Band bd φ C U D G a b)

/-- The open band in the surface is open there. -/
theorem isOpenEmbedding_slice :
    IsOpenEmbedding fun q : Circle × Ioo (0 : ℝ) 1 =>
      (⟨B.toFun (q.1, ⟨q.2, Ioo_subset_Icc_self q.2.2⟩, 0), B.subset ⟨_, rfl⟩,
        (B.mem_U_iff _).2 rfl⟩ : ↥(C ∩ U)) := by
  obtain ⟨O, hO, hOC⟩ := B.exists_isOpen
  have hι : IsEmbedding fun q : Circle × Ioo (0 : ℝ) 1 =>
      ((q.1, ⟨q.2, Ioo_subset_Icc_self q.2.2⟩, 0) : Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
    IsEmbedding.prodMap IsEmbedding.id
      ((isEmbedding_prodMkLeft 0).comp (IsEmbedding.inclusion Ioo_subset_Icc_self))
  refine ⟨(B.isEmbedding.comp hι).codRestrict (C ∩ U)
    fun q => ⟨B.subset ⟨_, rfl⟩, (B.mem_U_iff _).2 rfl⟩, ?_⟩
  convert hO.preimage (continuous_subtype_val (p := (· ∈ C ∩ U))) using 1
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact (hOC.superset ⟨_, q.2.2, rfl⟩).1
  · intro hy
    obtain ⟨p, hp, hpy⟩ := hOC.subset ⟨hy, y.2.1⟩
    have hr : (p.2.2 : ℝ) = 0 := (B.mem_U_iff p).1 (hpy ▸ y.2.2)
    refine ⟨(p.1, ⟨p.2.1, hp⟩), Subtype.ext ?_⟩
    show B.toFun (p.1, p.2.1, 0) = y
    rw [← hpy, show (0 : Icc (0 : ℝ) 1) = p.2.2 from Subtype.ext hr.symm]

variable {l' : Fin 2 → Circle → M}

/-- The points of the twisted loop in a band: one in each fibre across it. -/
theorem mem_range_iff_of_twist (hGl : ∀ u, G 1 (u, 0) = l 1 u)
    (hl1 : ∀ u, l' 1 u = B.twist (l 1 u)) (p : Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    B.toFun p ∈ range (l' 1) ↔
      (p.2.2 : ℝ) = 0 ∧ p.1 = Circle.exp (2 * Real.pi * p.2.1) := by
  have key : ∀ u, l' 1 u = B.toFun p ↔ G 1 (u, 0) = B.toFun (turn.symm p) := fun u => by
    rw [hl1, hGl, ← B.twist.injective.eq_iff (b := B.toFun (turn.symm p)), B.twist_apply,
      turn.apply_symm_apply]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨h1, h2, -⟩ := (B.meet_one _ _ _).1 ((key u).1 hu)
    exact ⟨congrArg Subtype.val h2, mul_inv_eq_one.1 h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, (key _).2 ((B.meet_one _ _ _).2 ⟨mul_inv_eq_one.2 h2, Subtype.ext h1, rfl⟩)⟩

/-- Off a band the twisted loop is the old one. -/
theorem mem_range_iff_of_notMem (hl1 : ∀ u, l' 1 u = B.twist (l 1 u)) {y : M}
    (hy : y ∉ range B.toFun) : y ∈ range (l' 1) ↔ y ∈ range (l 1) := by
  rw [show l' 1 = fun u => B.twist (l 1 u) from funext hl1]
  conv_lhs => rw [← B.twist_of_notMem hy]
  simp [B.twist.injective.eq_iff]

/-- **A crossing in a band.**  In a fibre in which an upper circle crosses the band straight, the
twisted loop crosses it transversely. -/
theorem exists_isCrossingChart (hDα : ∀ i (z : Metric.closedBall (0 : ℂ) 1) (u : Circle),
      (z : ℂ) = u → D i z = α i u)
    (hGl : ∀ s u, G s (u, 0) = l s u) (hl0 : l' 0 = l 0) (hl1 : ∀ u, l' 1 u = B.twist (l 1 u))
    {T : Set Circle} (hT : T.Finite)
    (hTβ : ∀ q x, B.toFun (q, x, 0) ∈ ⋃ j, range (β j) ↔ q ∈ T) {x : Icc (0 : ℝ) 1}
    (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1) (hxT : Circle.exp (2 * Real.pi * x) ∈ T) :
    ∃ c, IsCrossingChart (C ∩ U) ((⋃ i, range (α i)) ∪ ⋃ s, range (l' s)) (⋃ j, range (β j))
      (B.toFun (Circle.exp (2 * Real.pi * x), x, 0)) c := by
  set f : ℝ → Circle := fun s => Circle.exp (2 * Real.pi * (x + s))
  -- a radius free of further fibres
  obtain ⟨ε, hε, hεx, hε1, hiso⟩ : ∃ ε > 0, 2 * ε < (x : ℝ) ∧ 2 * ε < 1 - (x : ℝ) ∧
      ∀ s, |s| < ε → f s ∈ T → s = 0 := by
    have hcl : IsClosed (T \ {Circle.exp (2 * Real.pi * x)}) := (hT.subset sdiff_subset).isClosed
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), f s ∉ T \ {Circle.exp (2 * Real.pi * x)} :=
      (show Continuous f by fun_prop).continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds (by simp [f]))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hpos : 0 < min (min ((x : ℝ) / 3) ((1 - (x : ℝ)) / 3)) δ := by
      obtain ⟨h1, h2⟩ := hx
      simp only [lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, hδ⟩
    refine ⟨min (min ((x : ℝ) / 3) ((1 - (x : ℝ)) / 3)) δ, hpos, ?_, ?_, fun s hs hsT => ?_⟩
    · nlinarith [min_le_left (min ((x : ℝ) / 3) ((1 - x) / 3)) δ,
        min_le_left ((x : ℝ) / 3) ((1 - x) / 3), hx.1]
    · nlinarith [min_le_left (min ((x : ℝ) / 3) ((1 - x) / 3)) δ,
        min_le_right ((x : ℝ) / 3) ((1 - x) / 3), hx.2]
    · have h := hδ' (by rw [Real.dist_0_eq_abs]; exact hs.trans_le (min_le_right _ _))
      have he : f s = Circle.exp (2 * Real.pi * x) := by
        by_contra hne
        exact h ⟨hsT, hne⟩
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
      have hsn : s = n := by
        have := Real.pi_pos
        nlinarith
      have habs : |(n : ℝ)| < 1 := by
        have h3 := hs.trans_le (min_le_left _ _)
        rw [hsn] at h3
        linarith [min_le_left ((x : ℝ) / 3) ((1 - x) / 3), hx.2]
      have : n = 0 := Int.abs_lt_one_iff.1 (mod_cast habs)
      simp [hsn, this]
  have hre : ∀ z : Metric.ball (0 : ℂ) 1, |ε * (z : ℂ).re| < ε ∧
      |ε * ((z : ℂ).re + (z : ℂ).im)| < 2 * ε := fun z => by
    have hz := mem_ball_zero_iff.1 z.2
    have h1 := (Complex.abs_re_le_norm (z : ℂ)).trans_lt hz
    have h2 := (Complex.abs_im_le_norm (z : ℂ)).trans_lt hz
    constructor
    · rw [abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε h1
    · rw [abs_mul, abs_of_pos hε, mul_comm 2 ε]
      exact mul_lt_mul_of_pos_left ((abs_add_le _ _).trans_lt (by linarith)) hε
  have hmem : ∀ z : Metric.ball (0 : ℂ) 1,
      (x : ℝ) + ε * ((z : ℂ).re + (z : ℂ).im) ∈ Ioo (0 : ℝ) 1 := fun z => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hre z).2
    constructor <;> linarith
  -- the coordinates at the crossing
  let L : ℂ ≃ₜ ℝ × ℝ :=
    { toFun := fun z => ((x : ℝ) + ε * z.re, (x : ℝ) + ε * (z.re + z.im))
      invFun := fun p => (((p.1 - x) / ε : ℝ) : ℂ) + (((p.2 - p.1) / ε : ℝ) : ℂ) * Complex.I
      left_inv := fun z => by
        apply Complex.ext <;> simp [hε.ne', mul_add]
      right_inv := fun p => by
        ext <;> simp <;> field_simp <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let ι : Metric.ball (0 : ℂ) 1 → Circle × Ioo (0 : ℝ) 1 :=
    fun z => (Circle.exp (2 * Real.pi * (L z).1), ⟨(L z).2, hmem z⟩)
  have hιc : Continuous ι := by fun_prop
  have hιi : Function.Injective ι := fun z w h => by
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.1
    have hzw : ε * (z : ℂ).re = ε * (w : ℂ).re + n := by
      have hn' : 2 * Real.pi * (x + ε * (z : ℂ).re) =
          2 * Real.pi * (x + ε * (w : ℂ).re) + n * (2 * Real.pi) := hn
      nlinarith [Real.pi_pos]
    have habs : |(n : ℝ)| < 1 := by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hre z).1
      obtain ⟨h3, h4⟩ := abs_lt.1 (hre w).1
      rw [abs_lt]
      constructor <;> linarith
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (mod_cast habs)
    have h1 : (L z).1 = (L w).1 := by
      show (x : ℝ) + ε * (z : ℂ).re = x + ε * (w : ℂ).re
      rw [hzw, hn0, Int.cast_zero, add_zero]
    exact Subtype.ext (L.injective (Prod.ext h1 h.2))
  have hexp : IsOpenMap fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
  have hιo : IsOpenMap ι := fun V hV => by
    have h1 := (hexp.prodMap IsOpenMap.id) _
      (L.isOpenMap _ (Metric.isOpen_ball.isOpenMap_subtype_val _ hV))
    convert h1.preimage
      (continuous_id.prodMap (continuous_subtype_val (p := (· ∈ Ioo (0 : ℝ) 1)))) using 1
    ext q
    simp [ι, Prod.ext_iff, Subtype.ext_iff]
    exact exists_congr fun _ => ⟨fun ⟨h, h', h''⟩ => ⟨⟨h, h''⟩, h'⟩,
      fun ⟨⟨h, h''⟩, h'⟩ => ⟨h, h', h''⟩⟩
  have hopen := B.isOpenEmbedding_slice.comp
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hιc hιi hιo)
  refine exists_isCrossingChart_of_isOpenEmbedding hopen ?_ (fun z => ?_) fun z => ?_
  · simp [ι, L]
  · show B.toFun _ ∈ _ ↔ _
    have hno : ∀ p, B.toFun p ∉ (⋃ i, range (α i)) ∪ range (l 0) := by
      rintro p (h | ⟨u, hu⟩)
      · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
        rw [← hDα i ⟨(u : ℂ), by simp [Circle.norm_coe]⟩ u rfl] at hu
        exact disjoint_left.1 (B.disjoint_disc i) ⟨p, rfl⟩ ⟨_, hu⟩
      · rw [← hGl] at hu
        exact disjoint_left.1 B.disjoint_zero ⟨p, rfl⟩ ⟨_, hu⟩
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, hl0]
    rw [← mem_iUnion, B.mem_range_iff_of_twist (hGl 1) hl1]
    have := hno (Circle.exp (2 * Real.pi * (L z).1), ⟨(L z).2, Ioo_subset_Icc_self (hmem z)⟩, 0)
    rw [mem_union, not_or] at this
    simp only [ι] at this ⊢
    simp only [this.1, this.2, false_or, Icc.coe_zero, true_and]
    rw [Circle.exp_eq_exp]
    constructor
    · rintro ⟨n, hn⟩
      have hn' : 2 * Real.pi * (x + ε * (z : ℂ).re) =
          2 * Real.pi * (x + ε * ((z : ℂ).re + (z : ℂ).im)) + n * (2 * Real.pi) := hn
      have hzn : ε * (z : ℂ).im = -n := by nlinarith [Real.pi_pos]
      have habs : |(n : ℝ)| < 1 := by
        obtain ⟨h1, h2⟩ := abs_lt.1 (hre z).1
        obtain ⟨h3, h4⟩ := abs_lt.1 (hre z).2
        rw [abs_lt]
        constructor <;> linarith
      have hn0 : n = 0 := Int.abs_lt_one_iff.1 (mod_cast habs)
      simpa [hn0, hε.ne'] using hzn
    · intro h
      exact ⟨0, by simp [L, h]⟩
  · show B.toFun _ ∈ _ ↔ _
    simp only [ι, hTβ]
    constructor
    · intro h
      have := hiso _ (hre z).1 h
      simpa [hε.ne'] using this
    · intro h
      simpa [L, h] using hxT

/-- **The twisted diagram.**  If the upper circles cross a band straight, in finitely many fibres,
then the same circles, surface and loop `l 0` and the twisted loop `l 1` make a diagram of the
parametrisation after the shear. -/
theorem isBorderedDiagram_twist [T2Space M] (hd : IsBorderedDiagramOf bd φ g C U α β l) (h0 : 0 < a)
    (hab : a < b) (h1 : b < 1)
    (hDα : ∀ i (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D i z = α i u)
    (hGl : ∀ s u, G s (u, 0) = l s u)
    (hG : ∀ s (t : ℝ), G s (Circle.exp (2 * Real.pi * t), 1) = φ (axisPoint s t))
    {T : Set Circle} (hT : T.Finite) (h1T : (1 : Circle) ∉ T)
    (hTβ : ∀ q x, B.toFun (q, x, 0) ∈ ⋃ j, range (β j) ↔ q ∈ T) :
    IsBorderedDiagramOf bd (φ ∘ shear h0 hab h1) g C U α β ![l 0, B.twist ∘ l 1] := by
  set l' : Fin 2 → Circle → M := ![l 0, B.twist ∘ l 1]
  have hl0 : l' 0 = l 0 := rfl
  have hl1 : ∀ u, l' 1 u = B.twist (l 1 u) := fun u => rfl
  have hW : IsOpen (range B.toFun)ᶜ :=
    (isCompact_range B.isEmbedding.continuous).isClosed.isOpen_compl
  refine B.isBorderedDiagram hd h0 hab h1 hDα (hGl 0) hG hl0 hl1 ⟨?_, fun y hy => ?_⟩
  · obtain ⟨c, hc⟩ := hd.transverse.1
    refine exists_isCrossingChart_congr hc hW ?_ (fun y _ => Iff.rfl)
      fun y hy => B.mem_range_iff_of_notMem hl1 hy
    exact fun h => disjoint_left.1 B.disjoint_zero h ⟨_, hGl 0 1⟩
  · have hA : ∀ z ∈ (range B.toFun)ᶜ, z ∈ (⋃ i, range (α i)) ∪ ⋃ s, range (l' s) ↔
        z ∈ (⋃ i, range (α i)) ∪ ⋃ s, range (l s) := fun z hz => by
      simp only [mem_union, mem_iUnion, Fin.exists_fin_two, hl0,
        B.mem_range_iff_of_notMem hl1 hz]
    by_cases hyW : y ∈ range B.toFun
    · obtain ⟨⟨q, x, r⟩, rfl⟩ := hyW
      refine ⟨fun h => disjoint_left.1 B.disjoint_zero ⟨_, rfl⟩ ⟨(1, 0), (hGl 0 1).trans h.symm⟩,
        ?_⟩
      obtain ⟨hyA, hyB⟩ := hy
      have hline : B.toFun (q, x, r) ∈ range (l' 1) := by
        rcases hyA with h | h
        · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
          rw [← hDα i ⟨(u : ℂ), by simp [Circle.norm_coe]⟩ u rfl] at hu
          exact absurd ⟨_, hu⟩ (disjoint_left.1 (B.disjoint_disc i) ⟨_, rfl⟩)
        · obtain ⟨s, hs⟩ := mem_iUnion.1 h
          revert hs
          revert s
          refine Fin.forall_fin_two.2 ⟨fun hs => ?_, id⟩
          obtain ⟨u, hu⟩ := hs
          rw [hl0, ← hGl] at hu
          exact absurd ⟨_, hu⟩ (disjoint_left.1 B.disjoint_zero ⟨_, rfl⟩)
      obtain ⟨hr, hq⟩ := (B.mem_range_iff_of_twist (hGl 1) hl1 _).1 hline
      obtain rfl : r = 0 := Subtype.ext hr
      simp only at hq
      subst hq
      have hxT := (hTβ _ x).1 hyB
      refine B.exists_isCrossingChart hDα hGl hl0 hl1 hT hTβ ⟨?_, ?_⟩ hxT
      · refine x.2.1.lt_of_ne' fun e => h1T ?_
        simpa [e] using hxT
      · refine x.2.2.lt_of_ne fun e => h1T ?_
        simpa [e] using hxT
    · obtain ⟨hne, c, hc⟩ := hd.transverse.2 y ⟨(hA y hyW).1 hy.1, hy.2⟩
      exact ⟨hne, exists_isCrossingChart_congr hc hW hyW hA fun _ _ => Iff.rfl⟩

end Band

end BorderedFloer.GeometricTwist

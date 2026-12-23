/-
A free stabilisation pushed a little along an axis.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FreeStabilised
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Pushed

/-!
# The short pair next to a further point

A free stabilisation in a tiny disc about a further point, which is the image of a point `p` of
the axis of a disc, is pushed along this axis until the new basepoint is at a given point `q`.
The two new circles then lie near that point and meet the axis on the expected sides of the new
points.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_start`: the pushed free stabilisation.
* `FloerAnalysis.Link.IsAxes.notMem_ends`: the open axes miss the ends.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

/-- The interior of an axis misses all ends of axes. -/
theorem IsAxes.notMem_ends {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k : ℕ}
    {x y : Fin k → S} {A : Set S} {ξ : Fin k → ℂ → S} (h : IsAxes x y A ξ) (j : Fin k) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : ξ j t ∉ range x ∪ range y := by
  obtain ⟨O, hO, hs⟩ := h.isDisc j
  have hseg : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → (s : ℂ) ∈ axisSeg := fun hs => ⟨_, hs, rfl⟩
  have hne : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ i, ξ i s ≠ ξ j t := fun s hs' i heq => by
    have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs' with rfl | rfl <;> constructor <;> norm_num
    rcases eq_or_ne i j with rfl | hij
    · have := Complex.ofReal_injective
        (hO.injOn (hs (hseg hsI)) (hs (hseg (Ioo_subset_Icc_self ht))) heq)
      rcases hs' with rfl | rfl <;> linarith [ht.1, ht.2]
    · exact disjoint_left.1 (h.disjoint hij) ⟨_, hseg hsI, rfl⟩
        ⟨_, hseg (Ioo_subset_Icc_self ht), heq.symm⟩
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · exact hne (-1) (Or.inl rfl) i (by rw [← hi, ← h.left i]; norm_num)
  · exact hne 1 (Or.inr rfl) i (by rw [← hi, ← h.right i]; norm_num)

namespace LinkPointed

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {comp : Fin k → Fin r} {L : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- **The short pair.**  The free stabilisation at the further point `γ p` of the pair `i` is
pushed along the axis of `γ`, fixing `C`, so that the new basepoint is at `γ q` and all new points
and circles are in a given neighbourhood of it. -/
theorem IsPlacedFor.exists_start (h : P.IsPlacedFor L comp U e) (i : Fin k)
    {γ : ℂ → P.D.Surface} {O : Set ℂ} (hγ : BP.IsDisc γ O) {p q l b₀ : ℝ}
    (hp : p ∈ Ioo l b₀) (hq : q ∈ Ioo l b₀) (hO : ∀ x ∈ Icc l b₀, (x : ℂ) ∈ O)
    (hpz : γ p = P.z i) {C : Set P.D.Surface} (hC : IsClosed C)
    (hlC : ∀ x ∈ Icc l b₀, γ x ∉ C) (hobs : BP.obstacles P.D (range P.z) (P.z i) ⊆ C)
    {N : Set P.D.Surface} (hN : IsOpen N) (hqN : γ q ∈ N) :
    ∃ (u v : ℝ) (cl cu : Set P.D.Surface), u < q ∧ q < v ∧ l < u ∧ v < b₀ ∧
      axisImage γ u v ⊆ N ∧ IsClosed cl ∧ IsClosed cu ∧ cl ⊆ N ∧ cu ⊆ N ∧
      Disjoint cl C ∧ Disjoint cu C ∧
      (∀ x : ℝ, (x : ℂ) ∈ O → γ x ∈ cl → x < v ∧ x ∉ Icc u q) ∧
      (∀ x : ℝ, (x : ℂ) ∈ O → γ x ∈ cu → u < x ∧ x ∉ Icc q v) ∧
      P.CanReach comp L U e (comp i) (Fin.snoc P.w (γ q))
        (Fin.snoc (Function.update P.z i (γ v)) (γ u))
        ((⋃ j, range (P.D.lower j)) ∪ cl)ᶜ ((⋃ j, range (P.D.upper j)) ∪ cu)ᶜ := by
  have hlu : l ≤ b₀ := (hp.1.trans hp.2).le
  obtain ⟨g, θ, hg, hgC, hθ, hθp, hθfix, hgγ, hgI⟩ := exists_axisSlide h.isSide h.isEmbedding
    h.contMDiff h.injective_mfderiv h.range_eq hγ (n := 1) hlu hO hC hlC (p := fun _ => p)
    (q := fun _ => q) (Subsingleton.strictMono _) (Subsingleton.strictMono _) (fun _ => hp)
    fun _ => hq
  obtain ⟨W, hW, hM4⟩ := h.exists_freeStabilised i
  set V : Set ℂ := O ∩ γ ⁻¹' (Cᶜ ∩ interior W ∩ g ⁻¹' N) ∩ Complex.re ⁻¹' Ioo l b₀
  have hV : IsOpen V := (hγ.contMDiffOn.continuousOn.isOpen_inter_preimage hγ.isOpen
    ((hC.isOpen_compl.inter isOpen_interior).inter (hN.preimage g.continuous))).inter
    (isOpen_Ioo.preimage Complex.continuous_re)
  have hpO : (p : ℂ) ∈ O := hO p (Ioo_subset_Icc_self hp)
  have hgp : g (γ p) = γ q := (hgγ p hpO).trans (by rw [hθp 0])
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV (p : ℂ)
    ⟨⟨hpO, ⟨hlC p (Ioo_subset_Icc_self hp), hpz ▸ mem_interior_iff_mem_nhds.2 hW⟩,
      show g (γ p) ∈ N by rwa [hgp]⟩, by simpa using hp⟩
  set ε : ℝ := ρ / 3
  have hε : 0 < ε := by positivity
  set A : ℂ → ℂ := fun z => (p : ℂ) + (ε : ℂ) * z
  have hA : ∀ z ∈ closedBall (0 : ℂ) 2, A z ∈ V := fun z hz => hρV <| by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, show A z - p = (ε : ℂ) * z by simp [A], norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hε.le]
    nlinarith [show ε * 3 = ρ by simp [ε]]
  have hAr : ∀ y : ℝ, A y = ((p + ε * y : ℝ) : ℂ) := fun y => by simp [A]
  have hAI : ∀ y ∈ Icc (-2 : ℝ) 2, p + ε * y ∈ Ioo l b₀ := fun y hy => by
    have := (hA y (mem_closedBall_zero_iff.2 (by
      simpa [Complex.norm_real, abs_le] using hy))).2
    rwa [hAr y] at this
  set ψ : ℂ → P.D.Surface := fun z => γ (A z)
  have hψ0 : ψ 0 = P.z i := by simpa [ψ, A] using hpz
  have hψC : Disjoint (ψ '' closedBall (0 : ℂ) 2) C := disjoint_left.2 fun _ ⟨z, hz, hzx⟩ hx =>
    (hA z hz).1.2.1.1 (show ψ z ∈ C from hzx.symm ▸ hx)
  have hfree : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ (A ⁻¹' O) :=
    ⟨finite_range _, HS.isDisc_comp_affine hγ (p : ℂ) hε, fun z hz => (hA z hz).1.1, hψ0,
      hψC.mono_right hobs⟩
  obtain ⟨L', hL', hplaced⟩ := hM4 ψ _ hfree fun _ ⟨z, hz, hzx⟩ =>
    hzx ▸ interior_subset (hA z hz).1.2.1.2
  set cA : Set P.D.Surface := ψ '' sphere (-(1 / 2) : ℂ) 1
  set cB : Set P.D.Surface := ψ '' sphere ((1 / 2) : ℂ) 1
  have hball : sphere (-(1 / 2) : ℂ) 1 ⊆ closedBall (0 : ℂ) 2 ∧
      sphere ((1 / 2) : ℂ) 1 ⊆ closedBall (0 : ℂ) 2 := by
    constructor <;> intro z hz <;> rw [mem_sphere, dist_eq_norm] at hz <;>
      rw [mem_closedBall_zero_iff]
    · have := norm_le_norm_add_norm_sub' z (-(1 / 2) : ℂ)
      norm_num at this hz ⊢; linarith
    · have := norm_le_norm_add_norm_sub' z ((1 / 2) : ℂ)
      norm_num at this hz ⊢; linarith
  have hstart : P.CanReach comp L U e (comp i) (Fin.snoc P.w (ψ 0))
      (Fin.snoc (Function.update P.z i (ψ 1)) (ψ (-1)))
      ((⋃ j, range (P.D.lower j)) ∪ cA)ᶜ ((⋃ j, range (P.D.upper j)) ∪ cB)ᶜ := by
    refine ⟨P.freeStabilised i hfree, L', Diffeomorph.refl 𝓘(ℝ, ℂ) P.D.Surface ∞,
      { leadsTo := .single (.free (P.isFreeStep_freeStabilised i hfree))
        isotopicB := hL'
        placed := hplaced
        det_pos := fun x => (BP.isPointedDiffeomorphism_refl P.D).1 x (mem_univ x)
        d_eq := rfl
        w_eq := fun _ => rfl
        z_eq := fun _ => rfl
        lower_off := fun j u hm => hm ?_
        upper_off := fun j u hm => hm ?_ }⟩
    · have hr : range (hfree.stabilised.lower j) ∈ range (range ∘ hfree.stabilised.lower) :=
        ⟨j, rfl⟩
      rw [hfree.range_lower, BP.range_discCircle] at hr
      rcases hr with hr | ⟨m, hm'⟩
      · exact Or.inr (hr.subset ⟨u, rfl⟩)
      · exact Or.inl (mem_iUnion.2 ⟨m, hm'.superset ⟨u, rfl⟩⟩)
    · have hr : range (hfree.stabilised.upper j) ∈ range (range ∘ hfree.stabilised.upper) :=
        ⟨j, rfl⟩
      rw [hfree.range_upper, BP.range_discCircle] at hr
      rcases hr with hr | ⟨m, hm'⟩
      · exact Or.inr (hr.subset ⟨u, rfl⟩)
      · exact Or.inl (mem_iUnion.2 ⟨m, hm'.superset ⟨u, rfl⟩⟩)
  have hfixS : ∀ {S : Set P.D.Surface}, S ⊆ C → g '' S = S := fun {S} hS =>
    (image_congr fun x hx => hgC x (hS hx)).trans (image_id' S)
  have hlowC : (⋃ j, range (P.D.lower j)) ⊆ C := fun _ hx => hobs (.inl (.inl (.inl hx)))
  have hupC : (⋃ j, range (P.D.upper j)) ⊆ C := fun _ hx => hobs (.inl (.inl (.inr hx)))
  have hy : ∀ y ∈ Icc (-2 : ℝ) 2, g (ψ y) = γ (θ (p + ε * y)) ∧ g (ψ y) ∈ N := fun y hy => by
    refine ⟨?_, (hA y (mem_closedBall_zero_iff.2 (by
      simpa [Complex.norm_real, abs_le] using hy))).1.2.2⟩
    show g (γ (A y)) = _
    rw [hAr]
    exact hgγ _ (hO _ (Ioo_subset_Icc_self (hAI y hy)))
  have hθI : ∀ y ∈ Icc (-2 : ℝ) 2, l < θ (p + ε * y) ∧ θ (p + ε * y) < b₀ := fun y hy => by
    have hfl : θ l = l := hθfix l fun hh => lt_irrefl _ hh.1
    have hfu : θ b₀ = b₀ := hθfix b₀ fun hh => lt_irrefl _ hh.2
    exact ⟨hfl ▸ hθ (hAI y hy).1, hfu ▸ hθ (hAI y hy).2⟩
  have htrace : ∀ {c : ℂ}, sphere c 1 ⊆ closedBall (0 : ℂ) 2 → c.im = 0 → ∀ x : ℝ, (x : ℂ) ∈ O →
      γ x ∈ g '' (ψ '' sphere c 1) → ∃ y : ℝ, (y = c.re + 1 ∨ y = c.re - 1) ∧
        x = θ (p + ε * y) := by
    intro c hc hci x hxO hm
    obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hm
    have hx : x ∈ Icc l b₀ := by
      by_contra hx
      have hfix : g (γ x) = γ x :=
        (hgγ x hxO).trans (by rw [hθfix x fun hh => hx (Ioo_subset_Icc_self hh)])
      have hzA : A z = (x : ℂ) :=
        hγ.injOn (hA z (hc hz)).1.1 hxO (g.injective (hzx.trans hfix.symm))
      have hre := (hA z (hc hz)).2
      rw [hzA, mem_preimage, Complex.ofReal_re] at hre
      exact hx (Ioo_subset_Icc_self hre)
    have hfl : θ l = l := hθfix l fun hh => lt_irrefl _ hh.1
    have hfu : θ b₀ = b₀ := hθfix b₀ fun hh => lt_irrefl _ hh.2
    have hx' : γ x ∈ g '' axisImage γ l b₀ := by
      rw [hgI l b₀ hlu hO, hfl, hfu]
      exact mem_axisImage hx
    obtain ⟨_, ⟨_, ⟨x', hx', rfl⟩, rfl⟩, hgx⟩ := hx'
    have hzA : A z = (x' : ℂ) :=
      hγ.injOn (hA z (hc hz)).1.1 (hO x' hx') (g.injective (hzx.trans hgx.symm))
    have hxx : x = θ x' := Complex.ofReal_injective <| hγ.injOn (hO x hx)
      (hO _ ⟨hfl.symm.le.trans (hθ.monotone hx'.1), (hθ.monotone hx'.2).trans hfu.le⟩)
      (hgx.symm.trans (hgγ x' (hO x' hx')))
    have him : z.im = 0 := by
      simpa [A, hε.ne'] using congrArg Complex.im hzA
    refine ⟨z.re, ?_, hxx.trans (congrArg θ ?_)⟩
    · have h1 : (z.re - c.re) ^ 2 = 1 := by
        have := congrArg (· ^ 2) (mem_sphere_iff_norm.1 hz)
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, him,
          hci] at this
        nlinarith
      rcases sq_eq_one_iff.1 h1 with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · simpa [A] using (congrArg Complex.re hzA).symm
  have hcN : ∀ {c : ℂ}, sphere c 1 ⊆ closedBall (0 : ℂ) 2 →
      g '' (ψ '' sphere c 1) ⊆ N ∧ Disjoint (g '' (ψ '' sphere c 1)) C ∧
        IsClosed (g '' (ψ '' sphere c 1)) := fun {c} hc => by
    refine ⟨?_, disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (hA z (hc hz)).1.2.2
    · rintro _ ⟨x, hx, rfl⟩ hxC
      have : x ∈ C := g.injective (hgC _ hxC) ▸ hxC
      exact disjoint_left.1 hψC (image_mono hc hx) this
    · exact ((((isCompact_sphere c 1).image_of_continuousOn
        (hfree.isDisc.contMDiffOn.continuousOn.mono (hc.trans hfree.subset))).image
          g.continuous).isClosed)
  have h1 : (1 : ℝ) ∈ Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (-1 : ℝ) ∈ Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hq' : θ p = q := hθp 0
  have hlt : θ (p + ε * -1) < q ∧ q < θ (p + ε * 1) := by
    rw [← hq']
    exact ⟨hθ (by linarith), hθ (by linarith)⟩
  have him : (-(1 / 2) : ℂ).im = 0 ∧ ((1 / 2) : ℂ).im = 0 ∧ (-(1 / 2) : ℂ).re = -(1 / 2) ∧
      ((1 / 2) : ℂ).re = 1 / 2 := by norm_num
  refine ⟨θ (p + ε * -1), θ (p + ε * 1), g '' cA, g '' cB, hlt.1, hlt.2, (hθI _ h2).1,
    (hθI _ h1).2, ?_, (hcN hball.1).2.2, (hcN hball.2).2.2, (hcN hball.1).1, (hcN hball.2).1,
    (hcN hball.1).2.1, (hcN hball.2).2.1, fun x hx hm => ?_, fun x hx hm => ?_, ?_⟩
  · rw [axisImage, image_image]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : γ x ∈ g '' axisImage γ (p + ε * -1) (p + ε * 1) := by
      rw [hgI _ _ (by linarith) fun y hy => hO y ⟨(hAI _ h2).1.le.trans hy.1,
        hy.2.trans (hAI _ h1).2.le⟩]
      exact mem_axisImage hx
    obtain ⟨_, ⟨_, ⟨y, hy', rfl⟩, rfl⟩, hgy⟩ := hx'
    have hy2 : (y - p) / ε ∈ Icc (-2 : ℝ) 2 := by
      constructor
      · rw [le_div_iff₀ hε]; nlinarith [hy'.1]
      · rw [div_le_iff₀ hε]; nlinarith [hy'.2]
    have := (hy _ hy2).2
    rw [show ψ (((y - p) / ε : ℝ) : ℂ) = γ y by
      simp only [ψ, hAr]; congr 2; field_simp; ring] at this
    show γ x ∈ N
    rwa [← hgy]
  · obtain ⟨y, hy', rfl⟩ := htrace hball.1 him.1 x hx hm
    rw [him.2.2.1] at hy'
    rcases hy' with rfl | rfl
    · exact ⟨hθ (by linarith), fun hI => absurd hI.2 (not_le.2 (hq' ▸ hθ (by linarith)))⟩
    · exact ⟨hθ (by linarith), fun hI => absurd hI.1 (not_le.2 (hθ (by linarith)))⟩
  · obtain ⟨y, hy', rfl⟩ := htrace hball.2 him.2.1 x hx hm
    rw [him.2.2.2] at hy'
    rcases hy' with rfl | rfl
    · exact ⟨hθ (by linarith), fun hI => absurd hI.2 (not_le.2 (hθ (by linarith)))⟩
    · exact ⟨hθ (by linarith), fun hI => absurd hI.1 (not_le.2 (hq' ▸ hθ (by linarith)))⟩
  · have hwC : ∀ j, g (P.w j) = P.w j := fun j =>
      hgC _ (hobs (.inl (.inr (P.range_w ▸ mem_range_self j))))
    refine (hstart.push hg).mono ?_ ?_ ?_ ?_
    · funext j
      refine Fin.lastCases ?_ (fun m => ?_) j
      · simpa [hψ0, ← hpz] using hgp
      · simpa using hwC m
    · funext j
      refine Fin.lastCases ?_ (fun m => ?_) j
      · simp only [comp_apply, Fin.snoc_last]
        simpa using (hy (-1) h2).1
      · simp only [comp_apply, Fin.snoc_castSucc]
        rcases eq_or_ne m i with rfl | hm
        · simpa using (hy 1 h1).1
        · simpa [hm] using hgC _ (hobs (.inr ⟨⟨m, rfl⟩, fun e => hm (h.z_injective e)⟩))
    · rw [image_compl_eq (f := g) g.bijective, image_union, hfixS hlowC]
    · rw [image_compl_eq (f := g) g.bijective, image_union, hfixS hupC]

end LinkPointed

end FloerAnalysis.Link

end

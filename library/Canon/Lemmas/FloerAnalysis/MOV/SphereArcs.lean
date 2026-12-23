/-
Two arcs of the sphere with the same two ends are homotopic off the ends.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SpherePlane
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# Arcs of the sphere

Two paths of the sphere from one point to another, which meet these two points only at their ends,
are homotopic by such paths: the sphere without the two points is the plane without zero, and the
straight line between the logarithms of the two paths joins them.

## Main results

* `FloerAnalysis.exists_homotopy_sphere_arcs`.
-/

open Set Filter Metric Topology Complex

noncomputable section

namespace FloerAnalysis

/-- A path in the plane without zero has a continuous logarithm. -/
private theorem exists_log_Ioo {f : ℝ → ℂ} (hf : ContinuousOn f (Ioo (-1) 1))
    (h0 : ∀ s ∈ Ioo (-1 : ℝ) 1, f s ≠ 0) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Ioo (-1) 1) ∧ ∀ s ∈ Ioo (-1 : ℝ) 1, exp (l s) = f s := by
  have : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
    (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  obtain ⟨l, hl, he⟩ := exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected (Ioo (-1 : ℝ) 1) from SimplyConnectedSpace.ofContractible _)
    isOpen_Ioo hf (by rintro ⟨s, hs, h⟩; exact h0 s hs h)
  exact ⟨l, hl, fun s hs => he hs⟩

/-- The point between two logarithms has its modulus between the two moduli. -/
private theorem norm_exp_mix {A B : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min ‖exp A‖ ‖exp B‖ ≤ ‖exp ((1 - t : ℝ) * A + (t : ℝ) * B)‖ ∧
      ‖exp ((1 - t : ℝ) * A + (t : ℝ) * B)‖ ≤ max ‖exp A‖ ‖exp B‖ := by
  have hre : ((1 - t : ℝ) * A + (t : ℝ) * B).re = (1 - t) * A.re + t * B.re := by simp
  obtain ⟨h0, h1⟩ := ht
  rw [norm_exp, norm_exp, norm_exp, hre]
  rcases le_total A.re B.re with h | h
  · exact ⟨(min_le_left _ _).trans (Real.exp_le_exp.2 (by nlinarith)),
      (Real.exp_le_exp.2 (by nlinarith)).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.exp_le_exp.2 (by nlinarith)),
      (Real.exp_le_exp.2 (by nlinarith)).trans (le_max_left _ _)⟩

/-- **Two arcs of the sphere between two points are homotopic off the points.** -/
theorem exists_homotopy_sphere_arcs {P Q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hPQ : P ≠ Q)
    {a b : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (ha : ContinuousOn a (Icc (-1) 1))
    (hb : ContinuousOn b (Icc (-1) 1)) (ha0 : a (-1) = P ∧ a 1 = Q) (hb0 : b (-1) = P ∧ b 1 = Q)
    (haI : ∀ s ∈ Ioo (-1 : ℝ) 1, a s ≠ P ∧ a s ≠ Q)
    (hbI : ∀ s ∈ Ioo (-1 : ℝ) 1, b s ≠ P ∧ b s ≠ Q) :
    ∃ H : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContinuousOn H (Icc (-1) 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, H (s, 0) = a s ∧ H (s, 1) = b s) ∧
      (∀ t, H (-1, t) = P ∧ H (1, t) = Q) ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t, H (s, t) ≠ P ∧ H (s, t) ≠ Q := by
  -- the coordinate of the sphere with the two points at zero and infinity, and its inverse
  set φ := sphereCoordinate Q
  set f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun x => φ x - φ P
  set g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => φ.symm (z + φ P)
  have hsrc : ∀ {x}, x ≠ Q → x ∈ φ.source := fun {x} hx => by
    rw [sphereCoordinate_source]; exact hx
  have htgt : ∀ z, z ∈ φ.target := fun z => by rw [sphereCoordinate_target]; trivial
  have hf : ContinuousOn f {Q}ᶜ := by
    rw [← sphereCoordinate_source]
    exact φ.continuousOn.sub continuousOn_const
  have hg : Continuous g := (continuousOn_univ.1 (by
    have := φ.continuousOn_symm
    rwa [sphereCoordinate_target] at this)).comp (by fun_prop)
  have hgf : ∀ {x}, x ≠ Q → g (f x) = x := fun {x} hx => by
    simp only [g, f, sub_add_cancel]
    exact φ.left_inv (hsrc hx)
  have hfg : ∀ z, f (g z) = z := fun z => by
    simp only [g, f, φ.right_inv (htgt _), add_sub_cancel_right]
  have hgQ : ∀ z, g z ≠ Q := fun z => by
    have h := φ.map_target (htgt (z + φ P))
    rw [sphereCoordinate_source] at h
    exact h
  have hf0 : ∀ {x}, x ≠ Q → x ≠ P → f x ≠ 0 := fun {x} hx hxP h =>
    hxP (φ.injOn (hsrc hx) (hsrc hPQ) (sub_eq_zero.1 h))
  have hg0 : g 0 = P := by
    have := hgf hPQ
    rwa [show f P = 0 from sub_self _] at this
  obtain ⟨A, hA, hAe⟩ := exists_log_Ioo
    (f := f ∘ a) (hf.comp (ha.mono Ioo_subset_Icc_self) fun s hs => (haI s hs).2)
    fun s hs => hf0 (haI s hs).2 (haI s hs).1
  obtain ⟨B, hB, hBe⟩ := exists_log_Ioo
    (f := f ∘ b) (hf.comp (hb.mono Ioo_subset_Icc_self) fun s hs => (hbI s hs).2)
    fun s hs => hf0 (hbI s hs).2 (hbI s hs).1
  set ζ : ℝ × ℝ → ℂ := fun p => exp ((1 - p.2 : ℝ) * A p.1 + (p.2 : ℝ) * B p.1)
  have hζ : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-1 : ℝ) 1 → p.2 ∈ Icc (0 : ℝ) 1 →
      min ‖f (a p.1)‖ ‖f (b p.1)‖ ≤ ‖ζ p‖ ∧ ‖ζ p‖ ≤ max ‖f (a p.1)‖ ‖f (b p.1)‖ :=
    fun p hp ht => by
      have h := norm_exp_mix (A := A p.1) (B := B p.1) ht
      rwa [hAe _ hp, hBe _ hp] at h
  set H : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    if p.1 ≤ -1 then P else if 1 ≤ p.1 then Q else g (ζ p)
  have hHI : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-1 : ℝ) 1 → H p = g (ζ p) := fun p hp => by
    simp only [H, if_neg hp.1.not_ge, if_neg hp.2.not_ge]
  have hH0 : ∀ t, H (-1, t) = P := fun t => if_pos le_rfl
  have hH1 : ∀ t, H (1, t) = Q := fun t => by
    simp only [H]; norm_num
  refine ⟨H, ?_, fun s hs => ?_, fun t => ⟨hH0 t, hH1 t⟩, fun s hs t => ?_⟩
  · have hend : ∀ {p : ℝ × ℝ} {V W : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)},
        p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → W ∈ 𝓝 (a p.1) → W ∈ 𝓝 (b p.1) →
        (∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, a q.1 ∈ W → b q.1 ∈ W → H q ∈ V) →
        ∀ᶠ q in 𝓝[Icc (-1) 1 ×ˢ Icc 0 1] p, H q ∈ V := fun {p V W} hp haW hbW h => by
      have hfst : Tendsto Prod.fst (𝓝[Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p) (𝓝[Icc (-1) 1] p.1) :=
        continuousWithinAt_fst.tendsto_nhdsWithin fun q hq => hq.1
      filter_upwards [self_mem_nhdsWithin, hfst (ha p.1 hp.1 haW), hfst (hb p.1 hp.1 hbW)]
        with q hq hqa hqb using h q hq hqa hqb
    rintro ⟨s, t⟩ hp
    rcases hp.1.1.eq_or_lt with h | h
    · obtain rfl : -1 = s := h
      rw [ContinuousWithinAt, hH0]
      intro V hV
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
        (hg.continuousAt.preimage_mem_nhds (hg0.symm ▸ hV) : g ⁻¹' V ∈ 𝓝 0)
      have hW : {x | x ≠ Q ∧ ‖f x‖ < r} ∈ 𝓝 P := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hPQ,
          (hf.continuousAt (isOpen_compl_singleton.mem_nhds hPQ)).norm.eventually_lt_const
            (show ‖f P‖ < r by simpa [f] using hr)] with x hx hx' using ⟨hx, hx'⟩
      refine hend hp (by rwa [show a (-1, t).1 = P from ha0.1])
        (by rwa [show b (-1, t).1 = P from hb0.1]) fun q hq hqa hqb => ?_
      rcases hq.1.1.eq_or_lt with h' | h'
      · rw [show q = (-1, q.2) from Prod.ext h'.symm rfl, hH0]
        exact mem_of_mem_nhds hV
      have h1 : q.1 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨h', lt_of_le_of_ne hq.1.2 fun h1 => hqa.1 ((congrArg a h1).trans ha0.2)⟩
      rw [hHI q h1]
      exact hrV (mem_ball_zero_iff.2 ((hζ q h1 hq.2).2.trans_lt (max_lt hqa.2 hqb.2)))
    rcases hp.1.2.eq_or_lt with h' | h'
    · obtain rfl : s = 1 := h'
      rw [ContinuousWithinAt, hH1]
      intro V hV
      have hK : IsCompact (interior V)ᶜ := isOpen_interior.isClosed_compl.isCompact
      have hKQ : (interior V)ᶜ ⊆ {Q}ᶜ := compl_subset_compl.2
        (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hV))
      obtain ⟨R, hR⟩ := (hK.image_of_continuousOn (hf.mono hKQ)).isBounded.exists_norm_le
      have hW : (g '' closedBall 0 (max R 0))ᶜ ∈ 𝓝 Q :=
        ((isCompact_closedBall (0 : ℂ) _).image hg).isClosed.isOpen_compl.mem_nhds
          (by rintro ⟨z, -, hz⟩; exact hgQ z hz)
      have hlarge : ∀ {x}, x ≠ Q → x ∈ (g '' closedBall 0 (max R 0))ᶜ → R < ‖f x‖ :=
        fun {x} hx hxW => by
          by_contra! h1
          exact hxW ⟨f x, mem_closedBall_zero_iff.2 (h1.trans (le_max_left _ _)), hgf hx⟩
      refine hend hp (by rwa [show a (1, t).1 = Q from ha0.2])
        (by rwa [show b (1, t).1 = Q from hb0.2]) fun q hq hqa hqb => ?_
      rcases hq.1.2.eq_or_lt with h1 | h1
      · rw [show q = (1, q.2) from Prod.ext h1 rfl, hH1]
        exact mem_of_mem_nhds hV
      have h2 : q.1 ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hq.1.1 fun h2 => hqa
        ⟨0, mem_closedBall_self (le_max_right _ _), by rw [hg0, ← h2, ha0.1]⟩, h1⟩
      rw [hHI q h2]
      by_contra hV'
      refine ((lt_min (hlarge (haI _ h2).2 hqa) (hlarge (hbI _ h2).2 hqb)).trans_le
        (hζ q h2 hq.2).1).not_ge ?_
      rw [← hfg (ζ q)]
      exact hR _ ⟨g (ζ q), fun h3 => hV' (interior_subset h3), rfl⟩
    · have hO : Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, t) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h, h'⟩, trivial⟩
      have hc : ContinuousOn (g ∘ ζ) (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
        have hA' : ContinuousOn (fun p : ℝ × ℝ => A p.1) (Ioo (-1 : ℝ) 1 ×ˢ univ) :=
          hA.comp continuousOn_fst fun p hp => hp.1
        have hB' : ContinuousOn (fun p : ℝ × ℝ => B p.1) (Ioo (-1 : ℝ) 1 ×ˢ univ) :=
          hB.comp continuousOn_fst fun p hp => hp.1
        refine hg.comp_continuousOn (continuous_exp.comp_continuousOn ((ContinuousOn.mul
          (Continuous.continuousOn (by fun_prop)) hA').add (ContinuousOn.mul
          (Continuous.continuousOn (by fun_prop)) hB')))
      exact ((hc.continuousAt hO).congr (by
        filter_upwards [hO] with p hp using (hHI p hp.1).symm)).continuousWithinAt
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h, hH0, hH0]; exact ⟨ha0.1.symm, hb0.1.symm⟩
    rcases hs.2.eq_or_lt with h' | h'
    · rw [h', hH1, hH1]; exact ⟨ha0.2.symm, hb0.2.symm⟩
    rw [hHI _ ⟨h, h'⟩, hHI _ ⟨h, h'⟩]
    simp only [ζ]
    simp only [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, sub_self, zero_add]
    rw [hAe _ ⟨h, h'⟩, hBe _ ⟨h, h'⟩]
    exact ⟨hgf (haI s ⟨h, h'⟩).2, hgf (hbI s ⟨h, h'⟩).2⟩
  · rw [hHI _ hs]
    refine ⟨fun h => ?_, hgQ _⟩
    have := congrArg f h
    rw [hfg, show f P = 0 from sub_self _] at this
    exact exp_ne_zero _ this

end FloerAnalysis
end

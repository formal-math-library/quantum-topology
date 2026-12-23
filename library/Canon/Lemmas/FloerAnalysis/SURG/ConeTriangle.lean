/-
Classes of triangles from squares with a collapsed side.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Triangles from squares

A tuple of squares in the surface, each constant on its left side and with the lower, upper and
right sides on the circles of three families, gives a Whitney triangle: the left side becomes the
vertex between the first two families.  Where the squares do not pass its multiplicity is zero.

## Main results

* `FloerAnalysis.Surgery.exists_coneTriangle`: the class.
-/

open scoped Manifold Topology
open Set Filter Function Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

/-- The position in the square of a point of the disc: zero at `-i`, one at the height zero and
above. -/
def conePosition (z : ℂ) : ℝ :=
  max 0 (min 1 (z.im + 1))

/-- The height in the square of a point of the disc: zero on the right, one on the lower arc on
the left, falling from one to zero on the upper one. -/
def coneHeight (z : ℂ) : ℝ :=
  max 0 (min 1 (-z.re / max (√(1 - z.im ^ 2)) z.im))

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The square read in the disc is continuous: at `-i` by compactness of the left side. -/
theorem continuousOn_cone {f : ℝ × ℝ → S}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, f (0, τ) = f (0, 0)) :
    ContinuousOn (fun z => f (conePosition z, coneHeight z)) (closedBall (0 : ℂ) 1) := by
  intro z hz
  have hmem : ∀ w : ℂ, (conePosition w, coneHeight w) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun w =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hX : Continuous conePosition :=
    continuous_const.max (continuous_const.min (Complex.continuous_im.add continuous_const))
  rcases eq_or_ne (max (√(1 - z.im ^ 2)) z.im) 0 with hd | hd
  · have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 hz
      have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) this
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
      nlinarith
    have hs : √(1 - z.im ^ 2) ≤ 0 := hd ▸ le_max_left _ _
    have hi : z.im ≤ 0 := hd ▸ le_max_right _ _
    have him : z.im = -1 := by
      nlinarith [Real.sqrt_eq_zero'.1 (le_antisymm hs (Real.sqrt_nonneg _)), sq_nonneg z.re]
    have hz0 : conePosition z = 0 := by simp [conePosition, him]
    change Tendsto _ _ (𝓝 (f (conePosition z, coneHeight z)))
    rw [hz0, h0 _ (hmem z).2]
    refine tendsto_def.2 fun V hV => ?_
    have hev : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ r in 𝓝 ((0 : ℝ), τ),
        r.1 ∈ Icc (0 : ℝ) 1 → r.2 ∈ Icc (0 : ℝ) 1 → f r ∈ V := fun τ hτ => by
      have := eventually_nhdsWithin_iff.1
        ((hf (0, τ) ⟨left_mem_Icc.2 zero_le_one, hτ⟩).eventually (show ∀ᶠ x in 𝓝 (f (0, τ)), x ∈ V
          by rw [h0 τ hτ]; exact hV))
      exact this.mono fun r hr h1 h2 => hr ⟨h1, h2⟩
    have hall := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (x τ : ℝ) => x ∈ Icc (0 : ℝ) 1 → τ ∈ Icc (0 : ℝ) 1 → f (x, τ) ∈ V) hev
    have hlim : Tendsto conePosition (𝓝[closedBall 0 1] z) (𝓝 0) := by
      rw [← hz0]
      exact hX.continuousWithinAt
    exact (hlim.eventually hall).mono fun w hw => hw _ (hmem w).2 (hmem w).1 (hmem w).2
  · refine ((hf _ (hmem z)).comp (f := fun w => (conePosition w, coneHeight w)) ?_ fun w _ => hmem w)
    refine hX.continuousWithinAt.prodMk (ContinuousAt.continuousWithinAt ?_)
    unfold coneHeight
    exact continuousAt_const.max (continuousAt_const.min ((Complex.continuous_re.neg.continuousAt).div
      (((continuous_const.sub (Complex.continuous_im.pow 2)).sqrt.max
        Complex.continuous_im).continuousAt) hd))

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **The triangle of squares with a collapsed side.** -/
theorem exists_coneTriangle {a b c : Fin d → Set S} (f : Fin d → ℝ × ℝ → S)
    (hf : ∀ k, ContinuousOn (f k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, f k (0, τ) = f k (0, 0))
    (ha : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, f k (x, 0) ∈ a k)
    (hb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, f k (x, 1) ∈ b k)
    (hc : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, f k (1, τ) ∈ c k) {Z : Set S}
    (hoff : ∀ p ∈ Z, ∀ k, p ∉ a k ∧ p ∉ b k ∧ p ∉ c k)
    (hZ : ∀ k, ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f k r ∉ Z) :
    ∃ ψ : TriangleClass (torus a) (torus b) (torus c) (SymmetricProductSpace.mk fun k => f k (0, 0))
      (SymmetricProductSpace.mk fun k => f k (1, 1))
      (SymmetricProductSpace.mk fun k => f k (1, 0)), ∀ p ∈ Z, IsTriangleMultiplicity p ψ 0 := by
  have hP : ∀ w : ℂ, conePosition w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hH : ∀ w : ℂ, coneHeight w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set g : ℂ → SymmetricProductSpace S d := fun z =>
    SymmetricProductSpace.mk fun k => f k (conePosition z, coneHeight z) with hg
  have hgc : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp_continuousOn
      (continuousOn_pi.2 fun k => continuousOn_cone (hf k) (h0 k))
  set u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => g z, hgc.domRestrict⟩ with hu
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → z.re ^ 2 + z.im ^ 2 = 1 := fun z hz => by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hW : IsWhitneyTriangle (torus a) (torus b) (torus c)
      (SymmetricProductSpace.mk fun k => f k (0, 0)) (SymmetricProductSpace.mk fun k => f k (1, 1))
      (SymmetricProductSpace.mk fun k => f k (1, 0)) u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hn hr => ?_,
      fun z hn hr hi => ?_, fun z hn hr hi => ?_⟩
    · simp [hu, hg, hz, conePosition, coneHeight]
    · simp [hu, hg, hz, conePosition, coneHeight]
    · simp [hu, hg, hz, conePosition, coneHeight]
    · refine ⟨_, fun k => ?_, rfl⟩
      have : coneHeight z = 0 := max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr)
          ((Real.sqrt_nonneg _).trans (le_max_left _ _))))
      rw [this]
      exact ha k _ (hP _)
    · refine ⟨_, fun k => ?_, rfl⟩
      have hsq : √(1 - (z : ℂ).im ^ 2) = -(z : ℂ).re := by
        rw [show 1 - (z : ℂ).im ^ 2 = (-(z : ℂ).re) ^ 2 by linarith [hnorm _ hn]]
        exact Real.sqrt_sq (by linarith)
      rcases hr.lt_or_eq with hlt | he
      · have : coneHeight z = 1 := by
          rw [coneHeight, hsq, max_eq_left (by linarith : (z : ℂ).im ≤ -(z : ℂ).re),
            div_self (by linarith : -(z : ℂ).re ≠ 0)]
          norm_num
        rw [this]
        exact hb k _ (hP _)
      · have him : (z : ℂ).im = -1 := by nlinarith [hnorm _ hn]
        rw [show conePosition z = 0 by simp [conePosition, him], h0 k _ (hH _),
          ← h0 k 1 (right_mem_Icc.2 zero_le_one)]
        exact hb k _ (left_mem_Icc.2 zero_le_one)
    · refine ⟨_, fun k => ?_, rfl⟩
      rw [show conePosition z = 1 by simp [conePosition, hi]]
      exact hc k _ (hH _)
  refine ⟨Quot.mk _ ⟨u, hW⟩, fun p hp => (isTriangleMultiplicity_mk_iff (fun k => (hoff p hp k).1)
    (fun k => (hoff p hp k).2.1) (fun k => (hoff p hp k).2.2) hW).2
      (hasDiscWinding_zero_of_forall_ne SymmetricProductSpace.isQuotientMap_mk
        SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension u)
        fun z hz P hP' k hk => ?_)⟩
  rw [Pinch.diskExtension_coe u ⟨z, hz⟩] at hP'
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hP'.symm
  rw [hσ] at hk
  exact hZ (σ k) _ ⟨hP z, hH z⟩ (hk ▸ hp)

end FloerAnalysis.Surgery

end

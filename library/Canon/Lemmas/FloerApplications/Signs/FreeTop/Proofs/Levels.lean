/-
Lemmas only: a free stabilisation of a diagram with one generator of greatest level has one.
-/
import Canon.Lemmas.FloerAnalysis.BP.Copies
import Canon.Lemmas.FloerAnalysis.BP.FreeDiscPeriodic
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerBigons
import Canon.Lemmas.FloerAnalysis.BP.Rigid
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# One generator of greatest level under free stabilisations

The two circles of a free disc at a further point `p` meet in two points.  Over each old
generator the left moon and the lens are bigons between the two, in opposite directions, as their
difference has no split form.  A class of the old diagram with one of the two points appended and
as many copies of moon plus lens as bring the multiplicity at the new basepoint to that at the old
ones has the old difference of levels, and the moon separates the two points by one.  So a free
stabilisation of a diagram with one generator of greatest level has one too.  Only classes enter,
no discs and no coefficients.

## Main results

* `FarFloer.Signs.exists_moon_lens_classes`: the two bigons over an old generator.
* `FarFloer.Signs.hasSingleTop_freeStabilised`: one generator of greatest level, and classes
  between all generators.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.BP Manifold3
open scoped Real

noncomputable section

namespace FarFloer.Signs

/-- Some level for the further points has one generator of greatest value. -/
def HasSingleTop (D : PointedDiagram) (z : Finset D.Surface) : Prop :=
  ∃ L : D.Generator → ℤ, D.IsLevel z L ∧ ∃ x, ∀ y, y ≠ x → L y < L x

variable {D : PointedDiagram} {Z : Set D.Surface} {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ}

/-- An indicator of a piece of the disc at a point of the disc. -/
theorem indicator_image_apply (h : IsFreeDisc D Z p ψ O) {A : Set ℂ}
    (hA : A ⊆ closedBall (0 : ℂ) 2) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) :
    (ψ '' A).indicator (1 : D.Surface → ℤ) (ψ w) = A.indicator 1 w := by
  by_cases hm : w ∈ A
  · simp [hm, mem_image_of_mem ψ hm]
  · rw [indicator_of_notMem hm, indicator_of_notMem
      fun h' => hm (((h.isDisc.injOn.mono h.subset).mem_image_iff hA hw).1 h')]

/-- The pieces miss what a free disc avoids. -/
theorem indicator_image_eq_zero (h : IsFreeDisc D Z p ψ O) {A : Set ℂ}
    (hA : A ⊆ closedBall (0 : ℂ) 2) {x : D.Surface} (hx : x ∈ obstacles D Z p) :
    (ψ '' A).indicator (1 : D.Surface → ℤ) x = 0 :=
  indicator_of_notMem (by
    rintro ⟨w, hw, rfl⟩
    exact h.notMem (hA hw) hx) _

/-- The values of the moon and of the lens at the marked points and on the rim. -/
theorem pieces_values :
    ((0 : ℂ) ∉ halfMoon ∧ (-1 : ℂ) ∈ halfMoon ∧ (1 : ℂ) ∉ halfMoon ∧ (⟨0, 2⟩ : ℂ) ∉ halfMoon) ∧
      (0 : ℂ) ∈ lensSet ∧ (-1 : ℂ) ∉ lensSet ∧ (1 : ℂ) ∉ lensSet ∧ (⟨0, 2⟩ : ℂ) ∉ lensSet := by
  have e : ∀ (w c : ℂ), w ∈ ball c 1 ↔ (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 < 1 := fun w c => by
    rw [mem_ball, dist_eq_norm, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    simp [sq]
  have e' : ∀ (w c : ℂ), w ∈ closedBall c 1 ↔ (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 ≤ 1 :=
    fun w c => by
      rw [mem_closedBall, dist_eq_norm, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      simp [sq]
  simp only [halfMoon, lensSet, Set.mem_sdiff, mem_inter_iff, e, e']
  norm_num

open Classical in
/-- **The moon and the lens** are bigons between the two common points in opposite directions:
the difference of a moon and the lens has no split form. -/
theorem exists_moon_lens_classes (h : IsFreeDisc D Z p ψ O) (t : D.Generator) :
    ∃ u v : ↥(range h.pairData.a ∩ range h.pairData.b),
      (∀ w, w = u ∨ w = v) ∧
      (∃ c : WhitneyClass (torus (range ∘ h.stabilised.lower)) (torus (range ∘ h.stabilised.upper))
          (h.pairData.generatorEquiv (t, u)).1 (h.pairData.generatorEquiv (t, v)).1,
        IsDomain (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper) c
          ((ψ '' halfMoon).indicator 1)) ∧
      ∃ c : WhitneyClass (torus (range ∘ h.stabilised.lower)) (torus (range ∘ h.stabilised.upper))
          (h.pairData.generatorEquiv (t, v)).1 (h.pairData.generatorEquiv (t, u)).1,
        IsDomain (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper) c
          ((ψ '' lensSet).indicator 1) := by
  have hF := h.isFingerDisc
  obtain ⟨hinter, hne⟩ := hF.range_inter_eq
  set a : ↥(range h.pairData.a ∩ range h.pairData.b) := ⟨ψ crossPoint, hinter.ge (Or.inl rfl)⟩
  set b : ↥(range h.pairData.a ∩ range h.pairData.b) := ⟨ψ (-crossPoint), hinter.ge (Or.inr rfl)⟩
  have hall : ∀ w : ↥(range h.pairData.a ∩ range h.pairData.b), w = a ∨ w = b := fun w =>
    (hinter.le w.2).imp (fun e => Subtype.ext e) fun e => Subtype.ext (mem_singleton_iff.1 e)
  have hπ := Real.pi_pos
  have hl1 := (ball_half_subset (c := -(1 / 2)) (by simp)).2.2
  have arcs : ∀ α, 0 < α → α < π → ∀ ζ ∈ sphere (0 : ℂ) 1,
      (ζ ∈ NICE.arc (-α) α ↔ Real.cos α ≤ ζ.re) ∧
        (ζ ∈ NICE.arc α (2 * π - α) ↔ ζ.re ≤ Real.cos α) :=
    fun α h₁ h₂ ζ hζ => mem_arc_iff_re h₁ h₂ hζ
  obtain ⟨E₁, c₁, i₁, o₁, l₁, p₁⟩ := exists_halfMoon_disc
  obtain ⟨E₃, c₃, i₃, o₃, l₃, p₃⟩ := exists_lens_disc
  have a₃ := Real.cos_pi_div_three
  have e₂ : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
  have H := hF.exists_class_piece c₁ i₁ o₁ l₁ (sdiff_subset.trans hl1)
    (fun w hw => pieces_notMem_sphere (Or.inl hw)) (t₀ := π / 3) (t₁ := 2 * π - π / 3)
    (by linarith) (by linarith)
    (fun ζ hζ => by rw [(p₁ ζ hζ).1, (arcs _ (by linarith) (by linarith) ζ hζ).2, a₃])
    (fun ζ hζ => by
      rw [(p₁ ζ hζ).2, show 2 * π - π / 3 = -(π / 3) + 2 * π by ring, NICE.Corners.arc_add_two_pi,
        (arcs _ (by linarith) (by linarith) ζ hζ).1, a₃])
    t (u := a) (v := b) rfl rfl
  have L := hF.exists_class_piece c₃ i₃ o₃ l₃ (inter_subset_left.trans hl1)
    (fun w hw => pieces_notMem_sphere (Or.inr (Or.inr (Or.inl hw)))) (t₀ := -(π / 2))
    (t₁ := π / 2) (by linarith) (by linarith)
    (fun ζ hζ => by rw [(p₃ ζ hζ).1, (arcs _ (by linarith) (by linarith) ζ hζ).1, e₂])
    (fun ζ hζ => by
      rw [(p₃ ζ hζ).2, show -(π / 2) + 2 * π = 2 * π - π / 2 by ring,
        (arcs _ (by linarith) (by linarith) ζ hζ).2, e₂])
    t (u := a) (v := b) rfl rfl
  -- moon and lens with the same ends would differ by a split function
  have hbad : ∀ (u v : ↥(range h.pairData.a ∩ range h.pairData.b))
      (c c' : WhitneyClass (torus (range ∘ h.stabilised.lower)) (torus (range ∘ h.stabilised.upper))
        (h.pairData.generatorEquiv (t, u)).1 (h.pairData.generatorEquiv (t, v)).1),
      IsDomain (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper) c
          ((ψ '' halfMoon).indicator 1) →
        IsDomain (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper) c'
          ((ψ '' lensSet).indicator 1) → False := by
    intro u v c c' hc hc'
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hP := IsDomain.isPeriodicDomain_sub (fun i => (h.stabilised.isClosed_circles i).1)
      (fun i => (h.stabilised.isClosed_circles i).2) hc hc' (B := ∅) (by simp)
    have hs := h.apply_lens_add_outside (isSplit_of_isPeriodicDomain
      (isClosed_iUnion_of_finite fun i => (h.stabilised.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (h.stabilised.isClosed_circles i).2)
      (fun q hq => h.stabilised.exists_isCrossingChart hq) hP)
    obtain ⟨s1, -, s3, -⟩ := pieces_subset
    obtain ⟨⟨m0, mn, m1, mi⟩, l0, ln, l1, li⟩ := pieces_values
    have hi : (⟨0, 2⟩ : ℂ) ∈ closedBall (0 : ℂ) 2 := by
      simp [Complex.norm_def, Complex.normSq_apply]
    simp only [Pi.sub_apply, indicator_image_apply h s1 hi, indicator_image_apply h s3 hi,
      indicator_image_apply h s1 (show (0 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s3 (show (0 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s1 (show (1 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s3 (show (1 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s1 (show (-1 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s3 (show (-1 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_of_notMem m0, indicator_of_mem mn, indicator_of_notMem m1, indicator_of_notMem mi,
      indicator_of_mem l0, indicator_of_notMem ln, indicator_of_notMem l1,
      indicator_of_notMem li] at hs
    simp at hs
  rcases H with ⟨cH, hH⟩ | ⟨cH, hH⟩ <;> rcases L with ⟨cL, hL⟩ | ⟨cL, hL⟩
  · exact (hbad a b cH cL hH hL).elim
  · exact ⟨a, b, hall, ⟨cH, hH⟩, ⟨cL, hL⟩⟩
  · exact ⟨b, a, fun w => (hall w).symm, ⟨cH, hH⟩, ⟨cL, hL⟩⟩
  · exact (hbad b a cH cL hH hL).elim

open Classical in
/-- **Old classes in a free stabilisation.**  A class of the diagram with one of the two points
appended, moved by moons and lenses, has one multiplicity at all basepoints and the old difference
at the further points. -/
theorem exists_class_same_point {z : Finset D.Surface}
    (h : IsFreeDisc D (z : Set D.Surface) p ψ O) (hp : p ∈ z) {z' : Finset D.Surface}
    (hz' : (z' : Set D.Surface) = newPoints ψ (z : Set D.Surface) p) (hR : IsRigid h.stabilised z')
    (hRD : IsRigid D z) (hj : ClassesJoin D z) {A : D.Generator → ℤ} (hA : D.IsLevel z A)
    (t t' : D.Generator) (w : ↥(range h.pairData.a ∩ range h.pairData.b)) :
    ∃ (φ : WhitneyClass (torus (range ∘ h.stabilised.lower)) (torus (range ∘ h.stabilised.upper))
        (h.pairData.generatorEquiv (t, w)).1 (h.pairData.generatorEquiv (t', w)).1)
      (c : ℤ) (n : D.Surface → ℤ) (μ : ℤ),
      (∀ i, IsClassMultiplicity (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper)
        (h.stabilised.w i) φ c) ∧
      (∀ q ∈ z', IsClassMultiplicity (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper)
        q φ (n q)) ∧
      IsMaslovIndex (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper) φ μ ∧
      A t - A t' = ∑ q ∈ z', (n q - c) := by
  obtain ⟨φ, c, n, μ₀, hw, hn, hμ₀⟩ := hj t t'
  obtain ⟨g, hg⟩ := exists_isDomain φ
  obtain ⟨s1, -, s3, -⟩ := pieces_subset
  obtain ⟨⟨m0, mn, m1, -⟩, l0, ln, l1, -⟩ := pieces_values
  -- the loop of moon and lens at the new point
  obtain ⟨u, v, huv, hH, hL⟩ := exists_moon_lens_classes h t'
  have hloop : ∃ ν, HasClass h.stabilised (h.pairData.generatorEquiv (t', w)).1
      (h.pairData.generatorEquiv (t', w)).1
      ((ψ '' halfMoon).indicator 1 + (ψ '' lensSet).indicator 1) ν := by
    obtain ⟨cH, hH⟩ := hH
    obtain ⟨cL, hL⟩ := hL
    obtain ⟨fH, μH, -, hμH⟩ := exists_hasClass cH
    obtain ⟨fL, μL, -, hμL⟩ := exists_hasClass cL
    have mu := (h.pairData.generatorEquiv (t', u)).2
    have mv := (h.pairData.generatorEquiv (t', v)).2
    rcases huv w with rfl | rfl
    · exact ⟨_, HasClass.trans mu mv mu ⟨cH, hH, hμH⟩ ⟨cL, hL, hμL⟩⟩
    · rw [add_comm]
      exact ⟨_, HasClass.trans mv mu mv ⟨cL, hL, hμL⟩ ⟨cH, hH, hμH⟩⟩
  obtain ⟨ν, hloop⟩ := hloop
  obtain ⟨f₀, μ₁, hf₀, hμ₁⟩ := exists_hasClass (h.pairData.liftClass w φ)
  have hlift : HasClass h.stabilised (h.pairData.generatorEquiv (t, w)).1
      (h.pairData.generatorEquiv (t', w)).1 g μ₁ :=
    ⟨_, h.pairData.isDomain_liftClass hg, hμ₁⟩
  obtain ⟨χ, hχ, hμ⟩ := hlift.trans (h.pairData.generatorEquiv (t, w)).2
    (h.pairData.generatorEquiv (t', w)).2 (h.pairData.generatorEquiv (t', w)).2
    (hloop.zsmul (h.pairData.generatorEquiv (t', w)).2 (c - g p))
  set f : D.Surface → ℤ :=
    g + (c - g p) • ((ψ '' halfMoon).indicator 1 + (ψ '' lensSet).indicator 1) with hf
  have hout : ∀ x ∈ obstacles D (z : Set D.Surface) p, f x = g x := fun x hx => by
    simp [hf, indicator_image_eq_zero h s1 hx, indicator_image_eq_zero h s3 hx]
  have hin : ∀ q ∈ closedBall (0 : ℂ) 2, g (ψ q) = g p := fun q hq => by
    refine eq_of_mem_connectedComponentIn
      (U' := (circleSet D.lower ∪ circleSet D.upper)ᶜ) (fun y hy => eventually_domain_eq D hg y hy)
      ?_
    refine ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
      (h.isDisc.contMDiffOn.continuousOn.mono h.subset)).subset_connectedComponentIn
      ⟨0, by simp, h.centre⟩ ?_ (mem_image_of_mem ψ hq)
    rintro _ ⟨r, hr, rfl⟩ hc
    exact h.notMem hr (Or.inl (Or.inl hc))
  have hgw : ∀ i, g (D.w i) = c := fun i => ((hg _ (D.w_notMem i) _).1 (hw i)).symm
  have hgz : ∀ q ∈ z, g q = n q := fun q hq =>
    ((hg _ (hRD.vanishes.mem_offCurves hq) _).1 (hn q hq)).symm
  have hAg : A t - A t' = ∑ q ∈ z, (g q - c) := by
    rw [Finset.sum_congr rfl fun q hq => by rw [hgz q hq]]
    simpa using hA t t' φ c n hw hn
  have h0 : f (ψ 0) = c := by
    simp [hf, hin 0 (by simp), indicator_image_apply h s1 (show (0 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s3 (show (0 : ℂ) ∈ closedBall 0 2 by simp), m0, l0]
  have hone : f (ψ 1) = g p := by
    simp [hf, hin 1 (by simp), indicator_image_apply h s1 (show (1 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s3 (show (1 : ℂ) ∈ closedBall 0 2 by simp), m1, l1]
  have hneg : f (ψ (-1)) = c := by
    simp [hf, hin (-1) (by simp),
      indicator_image_apply h s1 (show (-1 : ℂ) ∈ closedBall 0 2 by simp),
      indicator_image_apply h s3 (show (-1 : ℂ) ∈ closedBall 0 2 by simp), mn, ln]
  refine ⟨χ, c, f, _, fun i => ?_, fun q hq => ?_, hμ, ?_⟩
  · refine (hχ _ (h.stabilised.w_notMem i) _).2 ?_
    have hi : h.stabilised.w i ∈ insert (ψ 0) (range D.w) := h.range_w ▸ mem_range_self i
    rcases hi with e | ⟨j, e⟩
    · rw [e, h0]
    · rw [← e, hout _ (Or.inl (Or.inr ⟨j, rfl⟩)), hgw]
  · exact (hχ _ (hR.vanishes.mem_offCurves hq) _).2 rfl
  · have hd : ψ 1 ≠ ψ (-1) := fun he => by
      have := h.isDisc.injOn (h.subset (by simp)) (h.subset (by simp)) he
      norm_num at this
    have hne : ∀ r ∈ closedBall (0 : ℂ) 2, ψ r ∉ (z : Set D.Surface) \ {p} := fun r hr hx =>
      h.notMem hr (Or.inr hx)
    have hz'' : z' = insert (ψ 1) (insert (ψ (-1)) (z.erase p)) := by
      apply Finset.coe_injective
      simp [hz', newPoints, insert_union]
    have hn1 : ψ 1 ∉ insert (ψ (-1)) (z.erase p) := by
      simp only [Finset.mem_insert, hd, Finset.mem_erase, false_or, not_and]
      exact fun hx hx' => hne 1 (by simp) ⟨hx', hx⟩
    have hn2 : ψ (-1) ∉ z.erase p := by
      simp only [Finset.mem_erase, not_and]
      exact fun hx hx' => hne (-1) (by simp) ⟨hx', hx⟩
    rw [hz'', Finset.sum_insert hn1, Finset.sum_insert hn2, hone, hneg, sub_self, zero_add,
      hAg, ← Finset.add_sum_erase z _ hp]
    exact congrArg _ (Finset.sum_congr rfl fun q hq => by
      rw [hout q (Or.inr (by simpa [and_comm] using hq))])

open Classical in
/-- **A free stabilisation keeps one generator of greatest level**, and classes join its
generators. -/
theorem hasSingleTop_freeStabilised {z : Finset D.Surface}
    (h : IsFreeDisc D (z : Set D.Surface) p ψ O) (hp : p ∈ z) {z' : Finset D.Surface}
    (hz' : (z' : Set D.Surface) = newPoints ψ (z : Set D.Surface) p) (hR : IsRigid h.stabilised z')
    (hRD : IsRigid D z) (hj : ClassesJoin D z) (hD : HasSingleTop D z) :
    HasSingleTop h.stabilised z' ∧ ClassesJoin h.stabilised z' := by
  obtain ⟨A, hA, t₀, htop⟩ := hD
  obtain ⟨L, hL⟩ := PointedDiagram.exists_isLevel (Γ := ℤ) hR.vanishes
  obtain ⟨s1, -, -, -⟩ := pieces_subset
  obtain ⟨⟨m0, mn, m1, -⟩, -⟩ := pieces_values
  have hsame := exists_class_same_point h hp hz' hR hRD hj hA
  have hdiff : ∀ t t' w, L (h.pairData.generatorEquiv (t, w)) -
      L (h.pairData.generatorEquiv (t', w)) = A t - A t' := fun t t' w => by
    obtain ⟨φ, c, n, μ, hc, hn, -, he⟩ := hsame t t' w
    rw [he]
    simpa using hL _ _ φ c n hc hn
  -- the moon as a class with no multiplicity at the basepoints
  have hmoon : ∀ t, ∃ u v, (∀ w, w = u ∨ w = v) ∧
      ∃ μ, HasClass h.stabilised (h.pairData.generatorEquiv (t, u)).1
        (h.pairData.generatorEquiv (t, v)).1 ((ψ '' halfMoon).indicator 1) μ := fun t => by
    obtain ⟨u, v, huv, ⟨cH, hH⟩, -⟩ := exists_moon_lens_classes h t
    obtain ⟨-, μH, -, hμH⟩ := exists_hasClass cH
    exact ⟨u, v, huv, μH, cH, hH, hμH⟩
  have hwv : ∀ i, (ψ '' halfMoon).indicator (1 : D.Surface → ℤ) (h.stabilised.w i) = 0 := by
    intro i
    have hi : h.stabilised.w i ∈ insert (ψ 0) (range D.w) := h.range_w ▸ mem_range_self i
    rcases hi with e | ⟨j, e⟩
    · rw [e, indicator_image_apply h s1 (show (0 : ℂ) ∈ closedBall 0 2 by simp),
        indicator_of_notMem m0]
    · exact e ▸ indicator_image_eq_zero h s1 (Or.inl (Or.inr ⟨j, rfl⟩))
  refine ⟨⟨L, hL, ?_⟩, fun x y => ?_⟩
  · obtain ⟨u, v, huv, μ, χ, hχ, -⟩ := hmoon t₀
    have huv1 : L (h.pairData.generatorEquiv (t₀, u)) - L (h.pairData.generatorEquiv (t₀, v)) =
        1 := by
      have := hL _ _ χ 0 ((ψ '' halfMoon).indicator 1)
        (fun i => (hχ _ (h.stabilised.w_notMem i) _).2 (hwv i).symm)
        fun q hq => (hχ _ (hR.vanishes.mem_offCurves hq) _).2 rfl
      refine this.trans ?_
      rw [Finset.sum_eq_single_of_mem (ψ (-1))
        (Finset.mem_coe.1 (hz' ▸ Or.inl (Or.inr rfl)))]
      · simp [indicator_image_apply h s1 (show (-1 : ℂ) ∈ closedBall 0 2 by simp), mn]
      · intro q hq hne
        have hq' : q ∈ newPoints ψ (z : Set D.Surface) p := hz' ▸ Finset.mem_coe.2 hq
        rcases hq' with (rfl | rfl) | hq'
        · simp [indicator_image_apply h s1 (show (1 : ℂ) ∈ closedBall 0 2 by simp), m1]
        · exact absurd rfl hne
        · simpa using indicator_image_eq_zero h s1 (Or.inr hq')
    refine ⟨h.pairData.generatorEquiv (t₀, u), fun y hy => ?_⟩
    obtain ⟨⟨t, w⟩, rfl⟩ := h.pairData.generatorEquiv.surjective y
    have e := hdiff t t₀ w
    rcases eq_or_ne t t₀ with rfl | ht
    · rcases huv w with rfl | rfl
      · exact absurd rfl hy
      · omega
    · have := htop t ht
      rcases huv w with rfl | rfl <;> omega
  · obtain ⟨⟨t, w⟩, rfl⟩ := h.pairData.generatorEquiv.surjective x
    obtain ⟨⟨t', w'⟩, rfl⟩ := h.pairData.generatorEquiv.surjective y
    obtain ⟨φ, c, n, μ, hc, hn, hμ, -⟩ := hsame t t' w
    obtain ⟨f, μ', hf, -⟩ := exists_hasClass φ
    obtain ⟨u, v, huv, ν, hm⟩ := hmoon t'
    have mu := (h.pairData.generatorEquiv (t', u)).2
    have mv := (h.pairData.generatorEquiv (t', v)).2
    have hchange : ∃ (g : D.Surface → ℤ) (ν' : ℤ), (∀ i, g (h.stabilised.w i) = 0) ∧
        HasClass h.stabilised (h.pairData.generatorEquiv (t', w)).1
          (h.pairData.generatorEquiv (t', w')).1 g ν' := by
      have hrefl : ∀ a : ↥(range h.pairData.a ∩ range h.pairData.b),
          HasClass h.stabilised (h.pairData.generatorEquiv (t', a)).1
            (h.pairData.generatorEquiv (t', a)).1 0 0 := fun a => by
        rcases huv a with rfl | rfl
        · exact HasClass.refl mu ⟨_, _, hm⟩ mv
        · exact HasClass.refl mv ⟨_, _, hm.symm mu mv⟩ mu
      rcases huv w with rfl | rfl <;> rcases huv w' with rfl | rfl
      · exact ⟨_, _, fun _ => rfl, hrefl _⟩
      · exact ⟨_, _, hwv, hm⟩
      · exact ⟨_, _, fun i => by simp [hwv i], hm.symm mu mv⟩
      · exact ⟨_, _, fun _ => rfl, hrefl _⟩
    obtain ⟨g, ν', hg, hchange⟩ := hchange
    obtain ⟨χ, hχ, hχμ⟩ := HasClass.trans (h.pairData.generatorEquiv (t, w)).2
      (h.pairData.generatorEquiv (t', w)).2 (h.pairData.generatorEquiv (t', w')).2
      ⟨φ, hf, hμ⟩ hchange
    refine ⟨χ, c, f + g, _, fun i => (hχ _ (h.stabilised.w_notMem i) _).2 ?_,
      fun q hq => (hχ _ (hR.vanishes.mem_offCurves hq) _).2 rfl, hχμ⟩
    simp [hg i, ← (hf _ (h.stabilised.w_notMem i) _).1 (hc i)]

end FarFloer.Signs

end

/-
The limit of flipped rectangles of height tending to zero without small squares.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedSubsequence
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckBubbling
import Canon.Lemmas.FloerAnalysis.TRI.TurnedSquares

/-!
# Bubbling of rectangles with height tending to zero

Flipped rectangles of bounded energy whose heights tend to zero and whose small squares in the
three charts do not carry uniformly little energy have a subsequence that converges, magnified at
the first middle vertex and as it stands, off points of concentration to two triangles, and in
windows at the four vertices and in the neck between the triangles to discs with chains that
carry the turns of given maps to the circle; at one of these limits there is a point of
concentration (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.upperTriangleTimes`: where a flipped family is its second family.

## Main results

* `FloerAnalysis.MultiAnalyticData.isTamedAt_comp_flippedShift`: taming in magnified charts.
* `FloerAnalysis.MultiAnalyticData.exists_flipped_solutions`: the equations of the two triangles.
* `FloerAnalysis.MultiAnalyticData.exists_concentration_of_not_small_flipped`: the centres.
* `FloerAnalysis.MultiAnalyticData.exists_rectangle_flipped_bubbling`: the limit.
-/

open Bundle Complex Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- The times of the strip off the segment between the middle vertices of a rectangle of height
`h` whose turned points lie in the end of a neck at the time `K`; for `K` the offset `T - R` of a
flipped family these are times at which it is the second family. -/
def upperTriangleTimes (h K : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∨ p.2 < 0 ∨ h < p.2} ∩
    {p | Real.exp (π * K) * ‖cexp (π * I * (p.1 + p.2 * I)) + 1‖ <
        ‖cexp (π * I * (p.1 + p.2 * I)) - 1‖ ∨ 1 < |p.2|}

/-- They form an open set. -/
theorem isOpen_upperTriangleTimes (h K : ℝ) : IsOpen (upperTriangleTimes h K) := by
  have h₁ : IsOpen {p : ℝ × ℝ | Real.exp (π * K) * ‖cexp (π * I * (p.1 + p.2 * I)) + 1‖ <
      ‖cexp (π * I * (p.1 + p.2 * I)) - 1‖} := isOpen_lt (by fun_prop) (by fun_prop)
  exact ((isOpen_lt continuous_const continuous_fst).union
    ((isOpen_lt continuous_snd continuous_const).union
      (isOpen_lt continuous_const continuous_snd))).inter
    (h₁.union (isOpen_lt continuous_const continuous_snd.abs))

/-- In the strip these points are turned into the end of the neck. -/
theorem I_mul_stripMap_mem_of_upperTriangleTimes {h K : ℝ} (hK : K ≤ -1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hp' : p ∈ upperTriangleTimes h K) :
    I * stripMap (p.1 + p.2 * I) ∈ outgoingEnd K := by
  rcases hp'.2 with h' | h'
  · exact I_mul_stripMap_mem_outgoingEnd (re_coord_mem hp) h'
  · exact I_mul_stripMap_mem_outgoingEnd_of_time hK (re_coord_mem hp)
      (by rw [im_coord]; exact h'.le)

/-- As the height tends to zero and the neck grows they exhaust the strip off the puncture. -/
theorem exists_closedBall_subset_upperTriangleTimes {h K : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hK : Tendsto K atTop atBot) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (h0 : z ≠ 0) :
    ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ upperTriangleTimes (h n) (K n) := by
  set a : ℝ × ℝ → ℝ := fun p => ‖cexp (π * I * (p.1 + p.2 * I)) - 1‖ with hadef
  set b : ℝ × ℝ → ℝ := fun p => ‖cexp (π * I * (p.1 + p.2 * I)) + 1‖ with hbdef
  have ha : 0 < a z := norm_pos_iff.2 fun he => by
    rw [sub_eq_zero, Complex.exp_eq_one_iff] at he
    obtain ⟨m, hm⟩ := he
    have e : (z.1 : ℂ) + z.2 * I = (2 * m : ℤ) := by
      push_cast
      exact mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
        (hm.trans (by ring))
    have e₁ : z.1 = ((2 * m : ℤ) : ℝ) := by simpa using congrArg Complex.re e
    have e₂ : z.2 = 0 := by simpa using congrArg Complex.im e
    obtain rfl : m = 0 := by
      have h1 : (0 : ℝ) ≤ ((2 * m : ℤ) : ℝ) := e₁ ▸ hz.1.1
      have h2 : ((2 * m : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by rw [Int.cast_one]; exact e₁ ▸ hz.1.2
      have h1' : (0 : ℤ) ≤ 2 * m := Int.cast_nonneg_iff.1 h1
      have h2' : 2 * m ≤ 1 := Int.cast_le.1 h2
      omega
    exact h0 (Prod.ext (by simpa using e₁) e₂)
  set M : ℝ := b z / a z + 1 with hMdef
  have hM : 0 < M := by positivity
  have hmem : b z < M * a z := by
    rw [hMdef, add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
    exact lt_add_of_pos_right _ ha
  obtain ⟨r₁, hr₁, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_lt (f := b) (g := fun p => M * a p) (by fun_prop) (by fun_prop)).mem_nhds hmem)
  obtain ⟨r₂, hr₂, hout⟩ : ∃ r₂ > 0, ∀ᶠ n in atTop,
      closedBall z r₂ ⊆ {p | 0 < p.1 ∨ p.2 < 0 ∨ h n < p.2} := by
    have hball : ∀ {r : ℝ} {p : ℝ × ℝ}, p ∈ closedBall z r → |p.1 - z.1| ≤ r ∧ |p.2 - z.2| ≤ r :=
      fun hp => by simpa [mem_closedBall, Prod.dist_eq, Real.dist_eq] using hp
    rcases hz.1.1.lt_or_eq with h1 | h1
    · exact ⟨z.1 / 2, half_pos h1, Eventually.of_forall fun n p hp =>
        Or.inl (by linarith [(abs_le.1 (hball hp).1).1])⟩
    rcases lt_trichotomy z.2 0 with h2 | h2 | h2
    · exact ⟨-z.2 / 2, div_pos (neg_pos.2 h2) zero_lt_two, Eventually.of_forall fun n p hp =>
        Or.inr (Or.inl (by linarith [(abs_le.1 (hball hp).2).2]))⟩
    · exact absurd (Prod.ext h1.symm h2 : z = 0) h0
    · exact ⟨z.2 / 4, div_pos h2 zero_lt_four, (hh.eventually_lt_const (half_pos h2)).mono fun n hn
        p hp =>
        Or.inr (Or.inr (by linarith [(abs_le.1 (hball hp).2).1]))⟩
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  filter_upwards [hout, (Real.tendsto_exp_atBot.comp
    (hK.const_mul_atBot Real.pi_pos)).eventually_lt_const (inv_pos.2 hM)] with n hn hn' p hp
  refine ⟨hn (closedBall_subset_closedBall (min_le_right _ _) hp), Or.inl ?_⟩
  have hb : b p < M * a p := hsub (closedBall_subset_closedBall (min_le_left _ _) hp)
  simp only [Function.comp_apply] at hn'
  calc Real.exp (π * K n) * b p ≤ Real.exp (π * K n) * (M * a p) :=
        mul_le_mul_of_nonneg_left hb.le (Real.exp_pos _).le
    _ < M⁻¹ * (M * a p) := mul_lt_mul_of_pos_right hn' ((norm_nonneg _).trans_lt hb)
    _ = a p := by field_simp

namespace MultiAnalyticData

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- In every magnified chart a rectangle of a tamed field is tamed and meets the diagonal at
isolated points. -/
theorem isTamedAt_comp_flippedShift {i j k l : Fin N} {h : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h J (diskExtension u))
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J z) ∧
      ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J z x a = I • a)
    (R : ℝ) (r : Circle) (τ : ℝ) {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    IsTamedAt Δ.metric (C * C + 2)
        (Bubble.shiftTime (cornerForm (r : ℂ) (diskExtension (u.comp (flippedShift R)))) τ) z ∧
      ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
        (Bubble.shiftTime (cornerForm (r : ℂ) (diskExtension (u.comp (flippedShift R)))) τ
          w)).Nodup := by
  obtain ⟨-, -, -, hg⟩ := Δ.data_conditions
  set κ : ℂ → ℂ := fun w => flippedPoint R (discChart r (w + (τ : ℂ) * I)) with hκ
  have hre : ∀ {w : ℂ}, w.re ∈ Ioo (0 : ℝ) 1 → (w + (τ : ℂ) * I).re ∈ Ioo (0 : ℝ) 1 :=
    fun hw => by simpa using hw
  have hr : ‖(r : ℂ)‖ = 1 := Circle.norm_coe r
  have hball : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → κ w ∈ ball (0 : ℂ) 1 := fun w hw =>
    mem_ball_zero_iff.2 (norm_flippedPoint_lt _ (norm_discChart_lt hr (hre hw)))
  have hd : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℂ κ w := fun w hw => by
    obtain ⟨_, -, hc⟩ := exists_hasDerivAt_discChart hr (Ioo_subset_Icc_self (hre hw))
    obtain ⟨_, -, hd⟩ := exists_hasDerivAt_stripShift (-R)
      (norm_discChart_le hr (Ioo_subset_Icc_self (hre hw)))
    exact ((hd.const_mul (-I)).comp (h := fun w => discChart r (w + (τ : ℂ) * I)) w
      (hc.comp_add_const w ((τ : ℂ) * I))).differentiableAt
  have hinj : InjOn κ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} := fun w hw w' hw' e' => by
    refine add_right_cancel (injOn_discChart (norm_pos_iff.1 (hr ▸ one_pos)) (hre hw) (hre hw') ?_)
    rw [← stripShift_neg_stripShift (-R) (norm_discChart_le hr (Ioo_subset_Icc_self (hre hw))),
      ← stripShift_neg_stripShift (-R) (norm_discChart_le hr (Ioo_subset_Icc_self (hre hw')))]
    exact congrArg _ (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e')
  have hev := (isOpen_Ioo.prod isOpen_univ).mem_nhds hz
  have heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Bubble.shiftTime (cornerForm (r : ℂ) (diskExtension (u.comp (flippedShift R)))) τ p =
        diskExtension u (κ (p.1 + p.2 * I)) := fun p hp => by
    rw [Bubble.shiftTime, cornerForm, diskExtension_comp_flippedShift _ _ (norm_discChart_le hr
      (re_coord_mem (p := (p.1, p.2 + τ)) ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)), hκ]
    push_cast
    ring_nf
  have hz' := hball _ (show ((z.1 : ℂ) + z.2 * I).re ∈ Ioo (0 : ℝ) 1 by simpa using hz.1)
  have h₁ : IsTamedAt Δ.metric (C * C + 2)
      (fun p : ℝ × ℝ => diskExtension u (κ (p.1 + p.2 * I))) z :=
    isTamedAt_of_equation (fun p hp x y hxy =>
      (hJ _ hz').1.sum_sq_le_taming hC hg (hJ _ hz').2 hp hxy)
      (eq_apply_of_add_apply_eq_zero _ (hu.sq _ hz' _)
        (mfderiv_comp_chart_equation hu.sq (hu.smooth.mono fun y hy =>
          ⟨ball_subset_closedBall hy, disjoint_left.1 (disjoint_ball_rectangleCorners _) hy⟩)
          hu.holomorphic hz' (hd _ (by simpa using hz.1))))
  refine ⟨h₁.congr_of_eventuallyEq (eventually_of_mem hev heq), ?_⟩
  filter_upwards [Δ.eventually_nodup_rectangle hu (fun y hy => (hJ y hy).2) hball hd hinj hz,
    nhdsWithin_le_nhds hev] with w hw hwΩ
  rwa [heq w hwΩ]

variable {i j l o : Fin N}
  {P : Fin 4 → D.PathOn} {Pm : D.PathOn} {T : ℝ}
  {F₃ F₄ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The equations of the two triangles in a flipped rectangle of height `h` magnified by `R`:
magnified before `R - T'`, as it stands in the times of the second triangle and, at the vertex
`-1`, after `T' - R`, with `T' = |T| + 3`. -/
theorem exists_flipped_solutions {h R τ : ℝ} (hb : 2 * (|T| + 3) + 4 ≤ R) (hτ : 1 ≤ τ)
    (hdual : 1 / Real.cosh (π * R) = Real.tanh (π * h))
    {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h J (diskExtension u))
    (hagree₃ : ∀ z ∈ ball (0 : ℂ) 1, z ∈ incomingEnd (T - R) → J (flippedPoint R z) = F₃ z)
    (hagree₄ : ∀ z ∈ ball (0 : ℂ) 1, I * z ∈ outgoingEnd (T - R) → J z = F₄ z) :
    (IsStripSolution (torus (range ∘ D.curve o)) (torus (range ∘ D.curve j))
        (fun p => F₃ (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ {p | p.2 < R - (|T| + 3)})
        (cornerForm 1 (diskExtension (u.comp (flippedShift R)))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => F₃ (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ {p | p.2 < R - (|T| + 3)})
        (cornerForm 1 (diskExtension (u.comp (flippedShift R)))) ∧
      IsStripSolution (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l))
        (fun p => F₃ (discChart (-I) (p.1 + p.2 * I))) (cornerDomain ∩ endDomain τ)
        (cornerForm (-I) (diskExtension (u.comp (flippedShift R))))) ∧
    (IsStripSolution (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i))
        (fun p => F₄ (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ upperTriangleTimes h (T - R))
        (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => F₄ (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ upperTriangleTimes h (T - R))
        (cornerForm 1 (diskExtension u)) ∧
      IsStripSolution (torus (range ∘ D.curve o)) (torus (range ∘ D.curve j))
        (fun p => F₄ (discChart (-I) (p.1 + p.2 * I))) (cornerDomain ∩ {p | |T| + 3 - R < p.2})
        (cornerForm (-I) (diskExtension u))) := by
  have hT := le_abs_self T
  have hT₀ := abs_nonneg T
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hball : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      discChart 1 (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 := fun hp => by
    simpa using discChart_mem_ball 1 hp
  have hedge : ∀ t : ℝ, ((0 : ℝ), t) ∈ upperDomain → 0 < t := fun t ht =>
    ht.resolve_left (lt_irrefl _)
  have hedge' : ∀ t : ℝ, ((0 : ℝ), t) ∈ lowerDomain → t < 0 := fun t ht =>
    ht.resolve_left (lt_irrefl _)
  -- the magnified strip
  have magnified : ∀ {D' : Set (ℝ × ℝ)} {T₀ : Set (SymmetricProductSpace D.Surface D.d)},
      IsOpen D' → (∀ p ∈ D', p.2 < R - (|T| + 3)) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D' → t < 0 ∧ 0 < R ∧ T₀ = torus (range ∘ D.curve l) ∨
        0 < t ∧ t < R ∧ T₀ = torus (range ∘ D.curve o)) →
      IsStripSolution T₀ (torus (range ∘ D.curve j))
        (fun p => F₃ (discChart 1 (p.1 + p.2 * I))) D'
        (cornerForm 1 (diskExtension (u.comp (flippedShift R)))) :=
    fun hD' hsub hleft => ((hu.isStripSolution_flipped hdual hD' hleft
      (fun t ht => by linarith [show t < R - (|T| + 3) from hsub _ ht])).congr_structure
        fun p hp => by
      exact (hagree₃ _ (hball hp.2) (by
        rw [discChart, one_mul]
        exact stripMap_mem_incomingEnd (re_coord_mem (hIcc hp.2))
          (by rw [im_coord]; linarith [hsub p hp.1]))).symm).congr_strip fun p hp =>
      diskExtension_comp_flippedShift _ _ (norm_discChart_le norm_one (re_coord_mem hp.2))
  -- the strip
  have second : ∀ {D' : Set (ℝ × ℝ)} {T₀ : Set (SymmetricProductSpace D.Surface D.d)},
      IsOpen D' → D' ⊆ upperTriangleTimes h (T - R) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D' →
        t ≠ 0 ∧ t ≠ h ∧ diskExtension u (stripMap (t * I)) ∈ T₀) →
      IsStripSolution T₀ (torus (range ∘ D.curve i))
        (fun p => F₄ (discChart 1 (p.1 + p.2 * I))) D' (cornerForm 1 (diskExtension u)) :=
    fun hD' hsub hleft => ((hu.isStripSolution hD' hleft).congr_structure fun p hp => by
      exact (hagree₄ _ (hball hp.2) (by
        rw [discChart, one_mul]
        exact I_mul_stripMap_mem_of_upperTriangleTimes (by linarith) (hIcc hp.2)
          (hsub hp.1))).symm).congr_strip fun p hp => by simp [cornerForm]
  refine ⟨⟨magnified (isOpen_upperDomain.inter (isOpen_lt continuous_snd continuous_const))
      (fun p hp => hp.2) fun t ht => Or.inr ⟨hedge t ht.1,
        by linarith [show t < R - (|T| + 3) from ht.2], rfl⟩,
    magnified (isOpen_lowerDomain.inter (isOpen_lt continuous_snd continuous_const))
      (fun p hp => hp.2) fun t ht => Or.inl ⟨hedge' t ht.1, by linarith, rfl⟩, ?_⟩,
    second (isOpen_upperDomain.inter (isOpen_upperTriangleTimes _ _)) inter_subset_right
      (fun t ht => ?_),
    second (isOpen_lowerDomain.inter (isOpen_upperTriangleTimes _ _)) inter_subset_right
      (fun t ht => ?_), ?_⟩
  · refine (((hu.isStripSolution_flipped_corner hdual (by linarith) hτ).mono
      (isOpen_cornerDomain.inter (isOpen_lt continuous_snd continuous_const))
      (fun p hp => show τ < -1 * p.2 by linarith [show p.2 < -τ from hp.2])).congr_structure
        fun p hp => ?_).congr_strip fun p hp => ?_
    · obtain ⟨hp, hpS⟩ := hp
      have hre := re_coord_mem (hIcc hpS)
      have hbd := abs_im_stripInv_negI_mul_stripMap_lt hre
        (by rw [im_coord]; linarith [show p.2 < -τ from hp.2])
      have hn : discChart (-I) (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 := by
        rw [← hcoe]
        exact discChart_mem_ball circleNegI hpS
      have hlt := mem_ball_zero_iff.1 hn
      refine (hagree₃ _ hn ?_).symm
      have h₁ : discChart (-I) (p.1 + p.2 * I) ≠ -I := fun e => by simp [e] at hlt
      have h₂ : discChart (-I) (p.1 + p.2 * I) ≠ I := fun e => by simp [e] at hlt
      rw [← stripMap_stripInv_of_ne hlt.le h₁ h₂]
      exact stripMap_mem_incomingEnd (re_stripInv_mem hlt.le h₁ h₂)
        (lt_of_lt_of_le (abs_lt.1 hbd).2 (by linarith))
    · exact diskExtension_comp_flippedShift _ _
        (norm_discChart_le (by simp) (re_coord_mem hp.2))
  · have h1 := hedge t ht.1
    have h2 : h < t := by
      rcases ht.2.1 with h' | h' | h'
      exacts [absurd h' (lt_irrefl _), absurd h' h1.not_gt, h']
    exact ⟨h1.ne', h2.ne', hu.edge_upper t h2.le⟩
  · have h1 := hedge' t ht.1
    exact ⟨h1.ne, (h1.trans_le hu.height_nonneg).ne, hu.edge_lower t h1.le⟩
  · set D' : Set (ℝ × ℝ) := {p | p.2 < R} ∩ {p | |T| + 3 < p.2}
    have hD' : IsOpen D' := (isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
    have h' := (hu.isStripSolution_flipped (T₀ := torus (range ∘ D.curve o)) hdual hD'
      (fun t ht => Or.inr ⟨by linarith [show |T| + 3 < t from ht.2], ht.1, rfl⟩)
      (fun t ht => ht.1)).translate_preimage R
    refine ((h'.mono (isOpen_cornerDomain.inter (isOpen_lt continuous_const continuous_snd))
      fun p hp => ⟨show (p + (0, R)).2 < R by simpa using hp.1.out,
        show |T| + 3 < (p + (0, R)).2 by simp; linarith [hp.2.out]⟩).congr_strip
      fun p hp => ?_).congr_structure fun p hp => ?_
    · show _ = diskExtension u _
      rw [flippedPoint_discChart_one_add _ hp.2]
      rfl
    · rw [flippedPoint_discChart_one_add _ (hIcc hp.2)]
      obtain ⟨hp, hpS⟩ := hp
      refine (hagree₄ _ (by rw [← hcoe]; exact discChart_mem_ball circleNegI hpS) ?_).symm
      rw [discChart, ← mul_assoc, show I * -I = 1 by simp, one_mul]
      exact stripMap_mem_outgoingEnd (re_coord_mem (hIcc hpS))
        (by rw [im_coord]; linarith [hp.2.out])

/-- **Centres.**  Rectangles without small squares in the three charts have a subsequence with a
fixed amount of energy in shrinking squares about points at a distance from the boundary of one
of the charts. -/
theorem exists_concentration_of_not_small_flipped {h R : ℕ → ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} {A : ℝ}
    (hA : ∀ n (r : Circle),
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension ((u n).comp (flippedShift (R n)))))
        univ ≤ ENNReal.ofReal A ∧
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hnot : ¬ HasSmallFlippedSquares e h R u) :
    ∃ η > (0 : ℝ), ∃ d > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono σ ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∀ n, z n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ((∀ n, closedBall (z n) d ⊆ outerTimes (h (σ n)) ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm 1 (diskExtension (u (σ n)))) (z n) (ρ n)) ∨
        (∀ n, closedBall (z n) d ⊆ flippedTimes (R (σ n)) ∧ ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm 1 (diskExtension ((u (σ n)).comp (flippedShift (R (σ n))))))
          (z n) (ρ n)) ∨
        ∀ n, closedBall (z n) d ⊆ {p | 1 < -1 * p.2} ∧ ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm (-I) (diskExtension ((u (σ n)).comp (flippedShift (R (σ n))))))
          (z n) (ρ n)) := by
  have key : ∀ {Dn : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      (∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) → ¬ HasSmallSquares e Dn v →
      ∃ η > (0 : ℝ), ∃ d > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono σ ∧
        Tendsto ρ atTop (𝓝 0) ∧ (∀ n, z n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
        ∀ n, closedBall (z n) d ⊆ Dn (σ n) ∧
          ENNReal.ofReal η < squareIntegral (e ∘ v (σ n)) (z n) (ρ n) := fun hAv hns => by
    obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz⟩ :=
      exists_concentration_of_not_small (f := fun n => e ∘ _) hAv hns
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, fun n => (hz n).1, fun n => (hz n).2⟩
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  by_cases h1 : HasSmallSquares e (fun n => outerTimes (h n))
      fun n => cornerForm 1 (diskExtension (u n))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ :=
      key (fun n => by simpa using (hA n 1).2) h1
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inl hc⟩
  by_cases h2 : HasSmallSquares e (fun n => flippedTimes (R n))
      fun n => cornerForm 1 (diskExtension ((u n).comp (flippedShift (R n))))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ :=
      key (fun n => by simpa using (hA n 1).1) h2
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inr (Or.inl hc)⟩
  by_cases h3 : HasSmallSquares e (fun _ => {p | 1 < -1 * p.2})
      fun n => cornerForm (-I) (diskExtension ((u n).comp (flippedShift (R n))))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ :=
      key (fun n => by simpa only [hcoe] using (hA n circleNegI).1) h3
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inr (Or.inr hc)⟩
  exact absurd ⟨h1, h2, by simpa only [hcoe] using h3⟩ hnot

variable (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

set_option maxHeartbeats 1600000 in
/-- **Bubbling.**  Flipped rectangles of bounded energy with fixed vertices and heights tending to
zero, whose small squares do not carry uniformly little, have a subsequence with two limit
triangles, windows with chains of discs at the four vertices and in the neck and a point of
concentration. -/
theorem exists_rectangle_flipped_bubbling (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hjo : j ≠ o)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm)
    (hF₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (P 1) (P 2) Pm T F₃)
    (hF₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) Pm (P 3) T F₄)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hpos : ∀ n, 0 < h n) (hsmall : ∀ n, h n ≤ 1)
    (hbig : ∀ n, 2 * |T| + 10 ≤ 2 * dualModulus (h n / 2))
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = flippedFamily (h n) F₃ F₄ z)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    {κ : Type*} [Finite κ] (k : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    (hval : ∀ n m, u n (rectangleVertex (h n) m) = ![x.1, y.1, z.1, v.1] m)
    (hnot : ¬ HasSmallFlippedSquares e h (fun n => 2 * dualModulus (h n / 2)) u) :
    ∃ (φ : ℕ → ℕ) (y' : D.Generator j l) (z' : D.Generator l o) (w₁ : D.Generator j o)
      (x' : D.Generator i j) (w₂ : D.Generator j o) (v' : D.Generator i o)
      (c₁ : D.TriClass y' z' w₁) (c₂ : D.TriClass x' w₂ v')
      (U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (B₁ B₂ : Set (ℝ × ℝ))
      (L₁ : Δ.EndBreaking (range D.w) k e (P 1) 1 (-1)
        (fun n => (u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2)))) y y')
      (L₂ : Δ.EndBreaking (range D.w) k e (P 2) (-I) (-1)
        (fun n => (u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2)))) z z')
      (L₃ : Δ.EndBreaking (range D.w) k e (P 0) 1 (-1) (fun n => u (φ n)) x x')
      (L₄ : Δ.EndBreaking (range D.w) k e (P 3) 1 1 (fun n => u (φ n)) v' v)
      (L : Δ.NeckBreaking (range D.w) k e Pm (fun n => 2 * dualModulus (h (φ n) / 2))
        (fun n => (u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2)))) w₁ w₂),
      StrictMono φ ∧ U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃ c₁ ∧
      U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄ c₂ ∧
      Δ.IsBubbledCore (range D.w) e
        (fun n => (u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2)))) U₁ B₁ ∧
      Δ.IsBubbledCore (range D.w) e (fun n => u (φ n)) U₂ B₂ ∧
      (B₁.Nonempty ∨ B₂.Nonempty ∨ (∃ a, (L₁.points a).Nonempty) ∨
        (∃ a, (L₂.points a).Nonempty) ∨ (∃ a, (L₃.points a).Nonempty) ∨
        (∃ a, (L₄.points a).Nonempty) ∨ ∃ a, (L.points a).Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set R : ℕ → ℝ := fun n => 2 * dualModulus (h n / 2) with hRdef
  have hRT : Tendsto R atTop atTop :=
    tendsto_two_mul_dualModulus.comp (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hpos⟩)
  by_contra hG
  obtain ⟨Ct, A', hCt, htame, hagree₃, hagree₄, hdual, hen⟩ :=
    Δ.exists_flipped_estimates G hP hPm hF₃ hF₄ hpos (R := R) hbig hu he hij (fun _ => rfl) hJ hA
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hone : ((1 : Circle) : ℂ) = 1 := Circle.coe_one
  obtain ⟨η, hη, d, hd, σ₀, zc, ρ, hσ₀, hρ, hzS, hcase⟩ :=
    exists_concentration_of_not_small_flipped hen hnot
  -- the centres converge in the coordinates of the two triangles
  obtain ⟨τ₁, hτ₁, htime⟩ := exists_subseq_tendsto_trichotomy fun n => (zc n).2
  obtain ⟨τ₂, hτ₂, htime'⟩ :=
    exists_subseq_tendsto_trichotomy fun n => (zc (τ₁ n)).2 - R (σ₀ (τ₁ n))
  obtain ⟨s, hs, θ, hθ, hspace⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    fun n => (hzS (τ₁ (τ₂ n))).1
  set idx : ℕ → ℕ := fun n => τ₁ (τ₂ (θ n)) with hidx
  have hidxm : StrictMono idx := hτ₁.comp (hτ₂.comp hθ)
  set ν : ℕ → ℕ := fun n => σ₀ (idx n) with hν
  have hνm : StrictMono ν := hσ₀.comp hidxm
  have hh' : Tendsto (fun n => h (ν n)) atTop (𝓝 0) := hh.comp hνm.tendsto_atTop
  have hR' : Tendsto (fun n => R (ν n)) atTop atTop := hRT.comp hνm.tendsto_atTop
  set u' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun n => u (ν n)
  set g' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => (u (ν n)).comp (flippedShift (R (ν n))) with hg'
  set zz : ℕ → ℝ × ℝ := fun n => zc (idx n) with hzz
  set zg : ℕ → ℝ × ℝ := fun n => ((zz n).1, (zz n).2 - R (ν n)) with hzg
  have hρ' : Tendsto (fun n => ρ (idx n)) atTop (𝓝 0) := hρ.comp hidxm.tendsto_atTop
  set τ₀ : ℝ := 1 + d / 4 with hτ₀
  have hT₀ := abs_nonneg T
  have hT₁ := le_abs_self T
  have hbig' : ∀ n, 2 * |T| + 10 ≤ R n := hbig
  have hsol := fun n => exists_flipped_solutions (T := T) (F₃ := F₃) (F₄ := F₄)
    (h := h (ν n)) (R := R (ν n)) (τ := τ₀) (by linarith [hbig' (ν n)])
        (le_add_of_nonneg_right (div_nonneg hd.le (by norm_num)))
    (hdual _) (hu (ν n)) (hagree₃ _) (hagree₄ _)
  have hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (g' n))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa using (hen (ν n) 1).1
  have hA₂ : ∀ n, dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (g' n))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa only [hcoe] using (hen (ν n) circleNegI).1
  have hB₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u' n))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa using (hen (ν n) 1).2
  have hB₂ : ∀ n, dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u' n))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa only [hcoe] using (hen (ν n) circleNegI).2
  have hC : 0 < Ct * Ct + 2 := by positivity
  have hgood : ∀ n, ∀ r : ℂ, (r = 1 ∨ r = -I) → ∀ τ : ℝ, ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (IsTamedAt Δ.metric (Ct * Ct + 2)
          (Bubble.shiftTime (cornerForm r (diskExtension (g' n))) τ) w ∧
        ∀ᶠ p in 𝓝[≠] w, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (g' n))) τ p)).Nodup) ∧
      (IsTamedAt Δ.metric (Ct * Ct + 2)
          (Bubble.shiftTime (cornerForm r (diskExtension (u' n))) τ) w ∧
        ∀ᶠ p in 𝓝[≠] w, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u' n))) τ p)).Nodup) := by
    intro n r hr τ w hw
    obtain ⟨r', rfl⟩ : ∃ r' : Circle, (r' : ℂ) = r := by
      rcases hr with rfl | rfl
      exacts [⟨1, hone⟩, ⟨circleNegI, hcoe⟩]
    have h0 : (u (ν n)).comp (diskShift 0) = u' n := by simp [u', diskShift_zero]
    exact ⟨Δ.isTamedAt_comp_flippedShift (hu (ν n)) hCt (htame (ν n)) (R (ν n)) r' τ hw,
      h0 ▸ Δ.isTamedAt_comp_diskShift (hu (ν n)) hCt (htame (ν n)) 0 r' τ hw⟩
  -- the two cores
  set c₃ : ℝ := 1 + d / 2 with hc₃
  set c₄ : ℝ := d / 2 with hc₄
  have hc₃0 : 0 < c₃ := add_pos zero_lt_one (div_pos hd zero_lt_two)
  have hc₄0 : 0 < c₄ := half_pos hd
  obtain ⟨ε₃, hε₃, hε₃d, hε₃1, hε₃c⟩ := exists_regions_of_core c₃ (half_pos hd)
  obtain ⟨ε₄, hε₄, hε₄d, hε₄1, hε₄c⟩ := exists_regions_of_core c₄ (half_pos hd)
  have hball : ∀ {a b : ℝ × ℝ} {r : ℝ}, b ∈ closedBall a r → |b.2 - a.2| ≤ r := fun hb =>
    (le_max_right _ _).trans (mem_closedBall.1 hb)
  obtain ⟨φa, y', z', w₁, c₁, U₁, q₁, Ba, Bb, Bc, hφa, hU₁, hPa, hPb, hPc, hcore₁⟩ :=
    Δ.exists_bubbled_core hjl hlo hjo hF₃ he (u := g') (fun n => (hsol n).1)
      (fun w _ _ => ⟨1, one_pos, (hR'.eventually_ge_atTop (|T| + |w.2| + 6)).mono fun n hn p hp =>
        show p.2 < R (ν n) - (|T| + 3) by linarith [(abs_le.1 (hball hp)).2, le_abs_self w.2]⟩)
      (fun w _ hw => ⟨d / 8, div_pos hd (by norm_num), Eventually.of_forall fun _ p hp =>
        show p.2 < -τ₀ by linarith [(abs_le.1 (hball hp)).2]⟩)
      hA₁ hA₂ hC (fun n r hr τ w hw => (hgood n r hr τ w hw).1) hc₃0 hε₃ hε₃1 hε₃c
  have hKT : Tendsto (fun n => T - R (ν (φa n))) atTop atBot :=
    tendsto_atBot_add_const_left _ T
      (tendsto_neg_atTop_atBot.comp (hR'.comp hφa.tendsto_atTop))
  obtain ⟨φb, x', w₂, v', c₂, U₂, q₂, Bd, Be, Bf, hφb, hU₂, hQa, hQb, hQc, hcore₂⟩ :=
    Δ.exists_bubbled_core hij hjo hio hF₄ he (u := fun n => u' (φa n))
      (fun n => (hsol (φa n)).2)
      (fun w hw h0 => exists_closedBall_subset_upperTriangleTimes
        (hh'.comp hφa.tendsto_atTop) hKT hw h0)
      (fun w _ _ => ⟨1, one_pos,
        ((hR'.comp hφa.tendsto_atTop).eventually_ge_atTop (|T| + |w.2| + 6)).mono fun n hn p hp =>
          show |T| + 3 - R (ν (φa n)) < p.2 by
            simp only [Function.comp_apply] at hn
            linarith [(abs_le.1 (hball hp)).1, neg_abs_le w.2]⟩)
      (fun n => hB₁ (φa n)) (fun n => hB₂ (φa n)) hC
      (fun n r hr τ w hw => (hgood (φa n) r hr τ w hw).2) hc₄0 hε₄ hε₄1 hε₄c
  set φ₀ : ℕ → ℕ := fun n => φa (φb n) with hφ₀
  have hφ₀m : StrictMono φ₀ := hφa.comp hφb
  -- how far out the ends begin
  obtain ⟨M₁, hM₁⟩ := exists_forall_abs_snd_lt ((hPa.finite.union (hPb.finite.union
    hPc.finite)).union (hQa.finite.union (hQb.finite.union hQc.finite)))
  set R₀ : ℝ := |T| + |M₁| + c₃ + c₄ + 6 with hR₀
  obtain ⟨hTR, hMR, hcR, hR6⟩ : |T| + 4 < R₀ ∧ M₁ < R₀ ∧ c₃ + c₄ + 1 < R₀ ∧ 5 < R₀ := by
    have := le_abs_self M₁
    have := abs_nonneg M₁
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hfar : ∀ {p : ℝ × ℝ} {ε : ℝ}, ε < |p.2| → ε < dist p 0 := fun hp =>
    lt_of_lt_of_le hp (le_trans (by simp) (le_max_right _ _))
  have hup : ∀ {p : ℝ × ℝ}, R₀ < 1 * p.2 → p ∈ upperDomain ∧ ε₃ < dist p 0 ∧ ε₄ < dist p 0 ∧
      M₁ < |p.2| := fun {p} hp => by
    rw [one_mul] at hp
    have h' : |p.2| = p.2 := abs_of_pos ((le_trans (by norm_num) hR6.le).trans_lt hp)
    exact ⟨Or.inr (show 0 < p.2 from (le_trans (by norm_num) hR6.le).trans_lt hp), hfar
        (by linarith), hfar (by linarith), hMR.trans_le
        (hp.le.trans h'.ge)⟩
  have hdown : ∀ {p : ℝ × ℝ}, R₀ < -1 * p.2 → p ∈ lowerDomain ∧ ε₃ < dist p 0 ∧
      ε₄ < dist p 0 ∧ M₁ < |p.2| ∧ p.2 < -c₃ ∧ p.2 < -c₄ := fun {p} hp => by
    have h' : |p.2| = -p.2 := abs_of_neg (by linarith)
    exact ⟨Or.inr (show p.2 < 0 by linarith), hfar (by linarith), hfar (by linarith), by linarith,
      by linarith, by linarith⟩
  have hnotB : ∀ {p : ℝ × ℝ}, M₁ < |p.2| →
      p ∉ (Ba ∪ (Bb ∪ Bc)) ∪ (Bd ∪ (Be ∪ Bf)) := fun hp hB => (hM₁ _ hB).not_gt hp
  have hvert : ∀ (a b : closedBall (0 : ℂ) 1) {r : ℂ} {σ : ℝ}, (a : ℂ) = r * (σ * I) →
      (b : ℂ) = r * (σ * I) → a = b := fun a b r σ ha hb => Subtype.ext (ha.trans hb.symm)
  have hmiddle := fun n => flippedShift_endVertex (R := R n)
    (by linarith [hbig' n]) (hdual n)
  have hW₁ := hU₁.choose
  have hW₂ := hU₂.choose
  have hI2 : (-I : ℂ) * (((-1 : ℝ) : ℂ) * I) = -1 := by
    push_cast
    linear_combination I_mul_I
  -- the windows at the four vertices
  obtain ⟨φ₁, L₁, hφ₁, hne₁⟩ := Δ.exists_endBreaking hjl (hP 1) (he j l hjl) k norm_one
    (Or.inr rfl) (R := R₀) (O := endDomain 0) (u := g')
    (fun w _ hw p hp => show p.2 < -0 by linarith [(abs_le.1 (hball hp)).2])
    (S := fun _ p => F₃ (discChart 1 (p.1 + p.2 * I)))
    (fun n => (hsol n).1.2.1.mono (isOpen_lt continuous_snd continuous_const) fun p hp =>
      ⟨Or.inr (show p.2 < 0 from (show p.2 < -0 from hp).trans_le (by norm_num)),
        show p.2 < R (ν n) - (|T| + 3) by linarith [hbig' (ν n), show p.2 < -0 from hp]⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₃ hw).1 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n 1 (Or.inl rfl) τ w hw).1) hA₁ hφ₀m
    (hPa.comp_subseq hφb le_rfl)
    (fun p hp => ⟨⟨⟨(hdown hp.1).1, (hdown hp.1).2.1⟩, hp.2⟩, fun hB =>
      hnotB (hdown hp.1).2.2.2.1 (Or.inl (Or.inl hB))⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y')
    (fun n a ha => by
      rw [hvert a (endVertex 1 (-1) (Or.inr rfl)) ha (by simp [endVertex]),
        ContinuousMap.comp_apply, (hmiddle _).1]
      exact hval _ 1)
    (fun a ha => hW₁.1 a (by rw [ha]; push_cast; ring))
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ₁' : StrictMono fun n => φ₀ (φ₁ n) := hφ₀m.comp hφ₁
  obtain ⟨φ₂, L₂, hφ₂, hne₂⟩ := Δ.exists_endBreaking hlo (hP 2) (he l o hlo) k
    (show ‖(-I : ℂ)‖ = 1 by simp) (Or.inr rfl) (R := R₀) (O := endDomain τ₀) (u := g')
    (fun w _ hw p hp => show p.2 < -τ₀ by linarith [(abs_le.1 (hball hp)).2])
    (S := fun _ p => F₃ (discChart (-I) (p.1 + p.2 * I)))
    (fun n => (hsol n).1.2.2.mono (isOpen_lt continuous_snd continuous_const) fun p hp =>
      ⟨show p.2 < 0 by linarith [show p.2 < -τ₀ from hp], hp⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₃ hw).2.1 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n (-I) (Or.inr rfl) τ w hw).1) hA₂ hφ₁'
    (hPb.comp_subseq (hφb.comp hφ₁) le_rfl)
    (fun p hp => ⟨⟨(hdown hp.1).2.2.2.2.1, hp.2⟩, fun hB =>
      hnotB (hdown hp.1).2.2.2.1 (Or.inl (Or.inr (Or.inl hB)))⟩)
    (x := z) (x' := z') (x₀ := z) (x₁ := z')
    (fun n a ha => by
      rw [show a = endVertex circleNegI (-1) (Or.inr rfl) from
        Subtype.ext (by rw [ha, hI2]; simp [endVertex, circleNegI]),
        ContinuousMap.comp_apply, (hmiddle _).2]
      exact hval _ 2)
    (fun a ha => hW₁.2.1 a (by rw [ha, hI2]))
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ₂' : StrictMono fun n => φ₀ (φ₁ (φ₂ n)) := hφ₁'.comp hφ₂
  have hlow : IsOpen {p : ℝ × ℝ | p.2 < -1} := isOpen_lt continuous_snd continuous_const
  obtain ⟨φ₃, L₃, hφ₃, hne₃⟩ := Δ.exists_endBreaking hij (hP 0) (he i j hij) k norm_one
    (Or.inr rfl) (R := R₀) (O := {p : ℝ × ℝ | p.2 < -1}) (u := u')
    (fun w _ hw p hp => show p.2 < -1 by linarith [(abs_le.1 (hball hp)).2])
    (S := fun _ p => F₄ (discChart 1 (p.1 + p.2 * I)))
    (fun n => (hsol n).2.2.1.mono hlow fun p hp => by
      have hp' : p.2 < -1 := hp
      exact ⟨Or.inr (show p.2 < 0 from hp'.trans_le (by norm_num)), Or.inr
          (Or.inl (hp'.trans_le (by norm_num))),
        Or.inr (lt_abs.2 (Or.inr (lt_neg.2 hp')))⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₄ hw).1 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n 1 (Or.inl rfl) τ w hw).2) hB₁ hφ₂'
    (hQa.comp_subseq (hφ₁.comp hφ₂) le_rfl)
    (fun p hp => ⟨⟨⟨(hdown hp.1).1, (hdown hp.1).2.2.1⟩, hp.2⟩, fun hB =>
      hnotB (hdown hp.1).2.2.2.1 (Or.inr (Or.inl hB))⟩)
    (x := x) (x' := x') (x₀ := x) (x₁ := x')
    (fun n a ha => by
      rw [hvert a (rectangleVertex (h (ν n)) 0) ha (by simp [rectangleVertex, endVertex])]
      exact hval _ 0)
    (fun a ha => hW₂.1 a (by rw [ha]; push_cast; ring))
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ₃' : StrictMono fun n => φ₀ (φ₁ (φ₂ (φ₃ n))) := hφ₂'.comp hφ₃
  obtain ⟨φ₄, L₄, hφ₄, hne₄⟩ := Δ.exists_endBreaking hio (hP 3) (he i o hio) k norm_one
    (Or.inl rfl) (R := R₀) (O := {p : ℝ × ℝ | 1 < p.2}) (u := u')
    (fun w _ hw p hp => show 1 < p.2 by linarith [(abs_le.1 (hball hp)).1])
    (S := fun _ p => F₄ (discChart 1 (p.1 + p.2 * I)))
    (fun n => (hsol n).2.1.mono (isOpen_lt continuous_const continuous_snd) fun p hp => by
      have hp' : 1 < p.2 := hp
      exact ⟨Or.inr (show 0 < p.2 from zero_le_one.trans_lt hp'), Or.inr
          (Or.inr ((hsmall (ν n)).trans_lt hp')),
        Or.inr (hp'.trans_le (le_abs_self _))⟩)
    (fun _ w hw hwR => (Δ.eq_path_of_mem_ends hF₄ hw).2.2 (by linarith) (by linarith))
    hC (fun n τ w hw => (hgood n 1 (Or.inl rfl) τ w hw).2) hB₁ hφ₃'
    (hQc.comp_subseq ((hφ₁.comp hφ₂).comp hφ₃) le_rfl)
    (fun p hp => ⟨⟨⟨(hup hp.1).1, (hup hp.1).2.2.1⟩, hp.2⟩, fun hB =>
      hnotB (hup hp.1).2.2.2 (Or.inr (Or.inr (Or.inr hB)))⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v)
    (fun n a ha => by
      rw [show a = rectangleVertex (h (ν n)) 3 from
        Subtype.ext (by rw [ha]; simp [rectangleVertex, endVertex])]
      exact hval _ 3)
    (fun a ha => hW₂.2.2.1 a (by rw [ha]; push_cast; ring))
    (Or.inl ⟨rfl, rfl, rfl⟩) zz hρ' hη
  set Φ₄ : ℕ → ℕ := fun n => φ₀ (φ₁ (φ₂ (φ₃ (φ₄ n)))) with hΦ₄
  have hΦ₄m : StrictMono Φ₄ := hφ₃'.comp hφ₄
  have hφ₁₄ : StrictMono fun n => φ₁ (φ₂ (φ₃ (φ₄ n))) := (hφ₁.comp hφ₂).comp (hφ₃.comp hφ₄)
  -- the windows in the neck
  have hshift : ∀ n, EqOn (cornerForm 1 (diskExtension (g' n)))
      (fun p : ℝ × ℝ => cornerForm (-I) (diskExtension (u' n)) (p.1, p.2 - R (ν n))) S :=
    fun n p hp => by
      show diskExtension (g' n) _ = _
      have e₁ := flippedPoint_discChart_one_add (R (ν n)) (p := (p.1, p.2 - R (ν n)))
        ⟨hp.1, mem_univ _⟩
      simp only [g', diskExtension_comp_flippedShift _ _ (norm_discChart_le norm_one
        (re_coord_mem hp))]
      simp only [Prod.mk_add_mk, add_zero, sub_add_cancel] at e₁
      rw [e₁]
      rfl
  obtain ⟨φ₅, mw, cw, Bw, xs, ys, ww, lw, ι, pw, hφ₅, hwins, hbefore, hchain, hturns, hne₅⟩ :=
    Δ.exists_neckWindows hjo hPm (he j o hjo) k (H := fun n => R (ν (Φ₄ n)))
      (hR'.comp hΦ₄m.tendsto_atTop) (R := R₀)
      (O := fun n => upperDomain ∩ {p : ℝ × ℝ | p.2 < R (ν (Φ₄ n)) - (|T| + 3)})
      (fun n w _ hw p hp => ⟨Or.inr (show 0 < p.2 by linarith [(abs_le.1 (hball hp)).1, hw.1]),
        show p.2 < R (ν (Φ₄ n)) - (|T| + 3) by linarith [(abs_le.1 (hball hp)).2, hw.2]⟩)
      (f := fun n => g' (Φ₄ n)) (g := fun n => u' (Φ₄ n)) (r := -I)
      (fun n w hw _ => hshift _ hw) (fun n => (hsol (Φ₄ n)).1.1)
      (fun n w hw hwR => (Δ.eq_path_of_mem_ends hF₃ hw).2.2
          (((le_add_of_le_of_nonneg hT₁ (by norm_num)).trans_lt hTR).trans_le hwR.1)
        ((lt_of_le_of_lt (by norm_num) hR6).trans_le hwR.1))
      hC (fun n τ w hw => (hgood _ 1 (Or.inl rfl) τ w hw).1) (fun n => hA₁ _)
      ((hPc.comp_subseq (hφb.comp hφ₁₄) le_rfl).tendsto.mono fun p hp => by
        have hp1 : R₀ < 1 * p.2 := by rw [one_mul]; exact hp.1
        exact ⟨⟨⟨(hup hp1).1, (hup hp1).2.1⟩, hp.2⟩, fun hB =>
          hnotB (hup hp1).2.2.2 (Or.inl (Or.inr (Or.inr hB)))⟩)
      ((hQb.comp_subseq hφ₁₄ le_rfl).tendsto.mono fun p hp => by
        have hp1 : R₀ < -1 * p.2 := by linarith [hp.1.out]
        exact ⟨⟨(hdown hp1).2.2.2.2.2, hp.2⟩, fun hB =>
          hnotB (hdown hp1).2.2.2.1 (Or.inr (Or.inr (Or.inl hB)))⟩)
      (x₀ := w₁) (x₁ := w₂)
      (fun ε hε => exists_halfLine_dist_lt_of_vertex (he j o hjo).isClosedEmbedding.continuous
        U₁ norm_one (Or.inl rfl) (fun a ha => hW₁.2.2.1 a (by rw [ha]; push_cast; ring)) hε)
      (fun ε hε => exists_halfLine_dist_lt_of_vertex (he j o hjo).isClosedEmbedding.continuous
        U₂ (show ‖(-I : ℂ)‖ = 1 by simp) (Or.inr rfl)
        (fun a ha => hW₂.2.1 a (by rw [ha, hI2])) hε)
      (fun n => zz (Φ₄ n)) (hρ'.comp hΦ₄m.tendsto_atTop) hη
  set Φ : ℕ → ℕ := fun n => Φ₄ (φ₅ n) with hΦ
  have hΦm : StrictMono Φ := hΦ₄m.comp hφ₅
  refine hG ⟨fun n => ν (Φ n), y', z', w₁, x', w₂, v', c₁, c₂, U₁, U₂, _, _,
    (((L₁.compSubseq hφ₂).compSubseq hφ₃).compSubseq hφ₄).compSubseq hφ₅,
    ((L₂.compSubseq hφ₃).compSubseq hφ₄).compSubseq hφ₅,
    (L₃.compSubseq hφ₄).compSubseq hφ₅, L₄.compSubseq hφ₅,
    ⟨mw, cw, Bw, xs, ys, ww, lw, ι, pw, hwins, hbefore, hchain, hturns⟩,
    hνm.comp hΦm, hU₁, hU₂, hcore₁.comp_subseq ((hφb.comp hφ₁₄).comp hφ₅),
    hcore₂.comp_subseq (hφ₁₄.comp hφ₅), ?_⟩
  -- where the energy stays
  have hbase : ∀ {l' : Filter ℝ}, Tendsto ((fun n => (zc n).2) ∘ τ₁) atTop l' → ∀ {ψ : ℕ → ℕ},
      StrictMono ψ → Tendsto (fun n => (zz (ψ n)).2) atTop l' := fun hf ψ hψ =>
    (hf.comp (hτ₂.comp hθ).tendsto_atTop).comp hψ.tendsto_atTop
  have hbase' : ∀ {l' : Filter ℝ}, Tendsto (fun n => (zc (τ₁ (τ₂ n))).2 - R (σ₀ (τ₁ (τ₂ n))))
      atTop l' → ∀ {ψ : ℕ → ℕ}, StrictMono ψ → Tendsto (fun n => (zg (ψ n)).2) atTop l' :=
    fun hf ψ hψ => (hf.comp hθ.tendsto_atTop).comp hψ.tendsto_atTop
  have hsp : ∀ {ψ : ℕ → ℕ}, StrictMono ψ → Tendsto (fun n => (zz (ψ n)).1) atTop (𝓝 s) :=
    fun hψ => hspace.comp hψ.tendsto_atTop
  rcases hcase with hc' | hc' | hc'
  · -- the chart of the strip
    rcases htime with ha | ha | ⟨a, ha⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hne₄
        ⟨?_, fun n => ⟨hzS _, (hc' _).2⟩⟩))))))
      simpa only [one_mul] using hbase ha hφ₃'
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hne₃ ⟨?_, fun n => ⟨hzS _, (hc' _).2⟩⟩)))))
      simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp (hbase ha hφ₂')
    · have hlim : Tendsto (fun n => zz (φ₀ n)) atTop (𝓝 (s, a)) :=
        (hsp hφ₀m).prodMk_nhds (hbase ha hφ₀m)
      have hsep : ∀ n, d ≤ dist (zz n) 0 := fun n => by
        by_contra hlt
        rcases (hc' (idx n)).1 (mem_closedBall'.2 (not_le.1 hlt).le) with h0 | h0 | h0
        · exact lt_irrefl _ h0
        · exact lt_irrefl _ h0
        · exact h0.not_ge (hpos _).le
      have hd0 : ε₄ < dist ((s, a) : ℝ × ℝ) 0 := lt_of_lt_of_le (by linarith)
        (ge_of_tendsto (hlim.dist tendsto_const_nhds) (Eventually.of_forall fun n => hsep _))
      have hbig'' : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm 1 (diskExtension (u' (φ₀ n)))) (s, a) r := fun r hr =>
        eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ₀m.tendsto_atTop) hlim
          (fun n => (hc' _).2) hr
      refine Or.inr (Or.inl ?_)
      rcases mem_upperDomain_or_lowerDomain (p := (s, a)) ⟨hs, mem_univ _⟩
          (fun h0 => by rw [h0, dist_self] at hd0; exact hε₄.not_ge hd0.le) with h' | h'
      · exact ⟨_, Or.inl (Or.inr (hQc.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig''))⟩
      · exact ⟨_, Or.inl (Or.inl (hQa.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig''))⟩
  · -- the magnified chart
    have hgz : ∀ n, zg n ∈ S ∧ ENNReal.ofReal η <
        squareIntegral (e ∘ cornerForm (-I) (diskExtension (u' n))) (zg n) (ρ (idx n)) := by
      intro n
      refine ⟨⟨(hzS _).1, mem_univ _⟩, ?_⟩
      refine (hc' (idx n)).2.trans_le (le_of_eq ?_)
      refine (squareIntegral_congr (fun p hp => congrArg e (hshift n hp)) _ _).trans ?_
      exact (squareIntegral_shift (fun p => e (cornerForm (-I) (diskExtension (u' n)) p)) (-R (ν n))
        (zz n) _).trans rfl
    rcases htime with ha | ha | ⟨a, ha⟩
    · -- past the neck inside the strip the points show in the chart of the strip
      have hin : ∀ n, -(3 * d / 4) ≤ (zg n).2 → (zg n).1 ∈ Icc (d / 2) (1 - d / 2) := by
        intro n hn
        have hn' : -(3 * d / 4) ≤ (zz n).2 - R (ν n) := hn
        have key : ∀ t : ℝ, |t - (zz n).1| ≤ d → (0 < t ∨ (zz n).2 + d < R (ν n)) ∧
            (t < 1 ∨ (zz n).2 + d < R (ν n)) := fun t ht => by
          obtain ⟨h1, h2⟩ := (hc' (idx n)).1 (show (t, (zz n).2 + d) ∈ closedBall (zz n) d by
            simp [mem_closedBall, Prod.dist_eq, Real.dist_eq, ht, abs_of_pos hd])
          exact ⟨h1.imp id And.right, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra hlt
          rcases (key 0 (by rw [abs_le]; constructor <;> linarith [(hzS (idx n)).1.1])).1
            with h' | h' <;> linarith
        · by_contra hlt
          rcases (key 1 (by rw [abs_le]; constructor <;> linarith [(hzS (idx n)).1.2])).2
            with h' | h' <;> linarith
      have hres : ∀ {P : ℝ × ℝ}, P ∈ upperDomain ∩ {p | ε₄ < dist p 0} → P ∈ S →
          Tendsto (fun n => turnCoord (-I) (zg (φ₀ n))) atTop (𝓝 P) →
          (∀ᶠ n in atTop, -(3 * d / 4) ≤ (zg (φ₀ n)).2) → P ∈ Bf := by
        intro P hPO hPS hlimP hev
        by_contra hPB
        set w : ℕ → ℝ × ℝ := fun n =>
          if -(3 * d / 4) ≤ (zg (φ₀ n)).2 then zg (φ₀ n) else (d / 2, 0) with hwdef
        have hwI : ∀ n, (w n).1 ∈ Icc (d / 2) (1 - d / 2) := fun n => by
          obtain ⟨m, hm⟩ := hev.exists
          have h1 := hin _ hm
          by_cases hn : -(3 * d / 4) ≤ (zg (φ₀ n)).2
          · simpa only [hwdef, if_pos hn] using hin _ hn
          · simp only [hwdef, if_neg hn]
            exact ⟨le_rfl, h1.1.trans h1.2⟩
        have heqw : ∀ᶠ n in atTop, w n = zg (φ₀ n) := hev.mono fun n hn => if_pos hn
        have hg₂ := ((Δ.isStripSolution_triangle hF₄ hU₂
          (Δ.triangle_regularity hij hjo hio (hP 0) hPm (hP 3) hF₄ hU₂).1).1.contDiffOn_embedding
            (he i o hio).contMDiff).of_le (WithTop.coe_le_coe.2 le_top) (m := 1)
        obtain ⟨n, h1, h2⟩ := ((hQc.eventually_squareIntegral_turned_le
          (f := fun n => diskExtension (u' (φ₀ n)))
          (isOpen_upperDomain.inter (isOpen_lt continuous_const
            (continuous_id.dist continuous_const)))
          (hg₂.mono fun p hp => ⟨hp.2, hp.1.1⟩) (half_pos hd) hwI ⟨⟨hPO, hPS⟩, hPB⟩
          (hlimP.congr' (heqw.mono fun n hn => by simp only [hn]))
          (hρ'.comp hφ₀m.tendsto_atTop) hη).and heqw).exists
        rw [h2] at h1
        exact h1.not_gt (hgz (φ₀ n)).2
      rcases htime' with hb | hb | ⟨b, hb⟩
      · have hlimP : Tendsto (fun n => turnCoord (-I) (zg (φ₀ n))) atTop (𝓝 ((1 : ℝ), (0 : ℝ))) :=
          tendsto_turnCoord_negI_one (fun n => (hgz _).1.1) (hbase' hb hφ₀m)
        exact Or.inr (Or.inl ⟨_, Or.inl (Or.inr (hres
          ⟨Or.inl one_pos, show ε₄ < dist ((1 : ℝ), (0 : ℝ)) 0 by simpa [Prod.dist_eq] using hε₄1⟩
          ⟨by norm_num, mem_univ _⟩ hlimP ((hbase' hb hφ₀m).eventually_ge_atTop _)))⟩)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hne₅
          ⟨hbase ha hΦ₄m, ?_, fun n => ⟨hzS _, (hc' _).2⟩⟩))))))
        simpa [hzg, Function.comp_def] using tendsto_neg_atBot_atTop.comp (hbase' hb hΦ₄m)
      · have hlim : Tendsto (fun n => zg (φ₀ n)) atTop (𝓝 (s, b)) :=
          (hsp hφ₀m).prodMk_nhds (hbase' hb hφ₀m)
        by_cases hbc : b < -c₄
        · exact Or.inr (Or.inl ⟨_, Or.inr (mem_image_of_mem _ (hQb.mem_of_eventually (z := (s, b))
            ⟨hbc, hs, mem_univ _⟩ hη fun r hr => eventually_lt_squareIntegral_of_tendsto
              (hρ'.comp hφ₀m.tendsto_atTop) hlim (fun n => (hgz _).2) hr))⟩)
        push Not at hbc
        have hev : ∀ᶠ n in atTop, -(3 * d / 4) ≤ (zg (φ₀ n)).2 :=
          ((hbase' hb hφ₀m).eventually_const_lt (show -(3 * d / 4) < b by linarith)).mono
            fun n hn => hn.le
        have hs' : s ∈ Icc (d / 2) (1 - d / 2) :=
          isClosed_Icc.mem_of_tendsto (hsp hφ₀m) (hev.mono fun n hn => hin _ hn)
        have hs₀ : s ∈ Ioo (0 : ℝ) 1 := ⟨(div_pos hd zero_lt_two).trans_le hs'.1, hs'.2.trans_lt
            (sub_lt_self _ (div_pos hd zero_lt_two))⟩
        have hIn : ‖(-I : ℂ)‖ = 1 := by simp
        set P := turnCoord (-I) (s, b) with hPdef
        have hmem := (turnCoord_mem_open hIn (p := (s, b)) hs₀).1
        rw [← hPdef] at hmem
        have hre0 : 0 < P.1 := hmem.1
        have hPS : P ∈ S := ⟨Ioo_subset_Icc_self hmem, mem_univ _⟩
        have hback : turnCoord I P = (s, b) := by
          have := turnCoord_inv_turnCoord hIn (p := (s, b)) hs₀
          rwa [inv_neg, inv_I, neg_neg, ← hPdef] at this
        have hPd : ε₄ < dist P 0 := by
          by_contra hle
          have := hε₄c P hPS (fun h0 => by simp [h0] at hre0) (not_lt.1 hle)
          rw [hback] at this
          exact this.not_ge hbc
        exact Or.inr (Or.inl ⟨_, Or.inl (Or.inr (hres ⟨Or.inl hre0, hPd⟩ hPS
          ((differentiableAt_turnCoord hIn (p := (s, b)) hs₀).continuousAt.tendsto.comp hlim)
            hev))⟩)
    · refine Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points Δ hφ₅
        (EndBreaking.exists_nonempty_points Δ hφ₄ (EndBreaking.exists_nonempty_points Δ hφ₃
          (EndBreaking.exists_nonempty_points Δ hφ₂
            (hne₁ ⟨?_, fun n => ⟨hzS _, (hc' _).2⟩⟩)))))))
      simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp (hbase ha hφ₀m)
    · have hlim : Tendsto (fun n => zz (φa n)) atTop (𝓝 (s, a)) :=
        (hsp hφa).prodMk_nhds (hbase ha hφa)
      have hsep : ∀ n, d ≤ dist (zz n) 0 := fun n => by
        by_contra hlt
        rcases ((hc' (idx n)).1 (mem_closedBall'.2 (not_le.1 hlt).le)).1 with h0 | h0
        · exact lt_irrefl _ h0
        · exact h0.1 rfl
      have hd0 : ε₃ < dist ((s, a) : ℝ × ℝ) 0 := lt_of_lt_of_le (by linarith)
        (ge_of_tendsto (hlim.dist tendsto_const_nhds) (Eventually.of_forall fun n => hsep _))
      have hbig'' : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm 1 (diskExtension (g' (φa n)))) (s, a) r := fun r hr =>
        eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφa.tendsto_atTop) hlim
          (fun n => (hc' _).2) hr
      refine Or.inl ?_
      rcases mem_upperDomain_or_lowerDomain (p := (s, a)) ⟨hs, mem_univ _⟩
          (fun h0 => by rw [h0, dist_self] at hd0; exact hε₃.not_ge hd0.le) with h' | h'
      · exact ⟨_, Or.inl (Or.inr (hPc.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig''))⟩
      · exact ⟨_, Or.inl (Or.inl (hPa.mem_of_eventually ⟨⟨h', hd0⟩, hs, mem_univ _⟩ hη hbig''))⟩
  · -- the magnified chart at the other middle vertex
    have htop : ∀ n, (zz n).2 ≤ -1 - d := fun n => by
      have := (hc' (idx n)).1 (show ((zz n).1, (zz n).2 + d) ∈ closedBall (zz n) d by
        simp [mem_closedBall, Prod.dist_eq, abs_of_pos hd, hd.le])
      linarith [show 1 < -1 * ((zz n).2 + d) from this]
    rcases htime with ha | ha | ⟨a, ha⟩
    · exfalso
      obtain ⟨n, hn⟩ := ((hbase ha hφ₀m).eventually_gt_atTop 0).exists
      linarith [htop (φ₀ n)]
    · refine Or.inr (Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points Δ hφ₅
        (EndBreaking.exists_nonempty_points Δ hφ₄ (EndBreaking.exists_nonempty_points Δ hφ₃
          (hne₂ ⟨?_, fun n => ⟨hzS _, (hc' _).2⟩⟩)))))))
      simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp (hbase ha hφ₁')
    · have hlim : Tendsto (fun n => zz (φa n)) atTop (𝓝 (s, a)) :=
        (hsp hφa).prodMk_nhds (hbase ha hφa)
      have hle : a ≤ -1 - d :=
        le_of_tendsto (hbase ha hφa) (Eventually.of_forall fun n => htop _)
      exact Or.inl ⟨_, Or.inr (mem_image_of_mem _ (hPb.mem_of_eventually (z := (s, a))
        ⟨show a < -c₃ by linarith, hs, mem_univ _⟩ hη
        fun r hr => eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφa.tendsto_atTop) hlim
          (fun n => (hc' _).2) hr))⟩

end MultiAnalyticData

end FloerAnalysis

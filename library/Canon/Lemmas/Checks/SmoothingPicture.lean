/-
Smoothings are the crossingless curves in a disk.
-/
import Canon.BarNatan.Cobordism
import Canon.Lemmas.Jordan.DiscChords
import Canon.Lemmas.Jordan.Annulus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-!
# Pictures of smoothings

A smoothing is drawn as a crossingless curve in the unit disk, made of disjoint arcs between the
boundary points and of disjoint loops.  A pairing of the boundary points belongs to such a curve
exactly when it is crossingless in the sense of `BarNatan.IsCrossingless`, and it determines the
arcs up to a homeomorphism of the disk.  The chords of the pairing are the arcs of one picture;
that disjoint arcs have disjoint chords is the straightening of arcs in the disk.

## Main definitions

* `Checks.SmoothingPicture.IsPicture`: a crossingless curve with a given pairing and given loops.

## Main results

* `Checks.SmoothingPicture.exists_isPicture_iff`: the pairings of crossingless curves.
* `Checks.SmoothingPicture.IsPicture.exists_homeomorph`: the pairing determines the arcs.
-/

open Set Metric Jordan

noncomputable section

namespace Checks.SmoothingPicture

open BarNatan

variable {k : ℕ}

/-- The angle of the boundary point of number `i`. -/
def angle (i : Fin k) : ℝ := 2 * Real.pi * i / k

/-- The boundary point of number `i`: the `k` boundary points are placed on the unit circle,
counterclockwise. -/
def point (i : Fin k) : ℂ := Complex.exp (angle i * Complex.I)

/-- The side of the chord between two points of the unit circle on which a third one lies. -/
theorem chordSide_exp (a b c : ℝ) : chordSide (Complex.exp (a * Complex.I))
    (Complex.exp (b * Complex.I)) (Complex.exp (c * Complex.I)) =
      4 * Real.sin ((b - a) / 2) * Real.sin ((c - a) / 2) * Real.sin ((c - b) / 2) := by
  simp only [chordSide, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub_cos, Real.cos_sub_cos, Real.sin_sub_sin, Real.sin_sub_sin,
    show (c - b) / 2 = (c + a) / 2 - (b + a) / 2 by ring, Real.sin_sub]
  ring

/-- Half the angle from a boundary point to a later one is between zero and half a turn. -/
theorem sin_half_pos {i j : Fin k} (h : i < j) : 0 < Real.sin ((angle j - angle i) / 2) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 i.pos
  have hij : (i : ℝ) < j := Nat.cast_lt.2 h
  have hjk : (j : ℝ) < k := Nat.cast_lt.2 j.isLt
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have e : (angle j - angle i) / 2 = Real.pi * ((j - i) / k) := by
    unfold angle
    ring
  rw [e]
  have h1 : 0 < ((j : ℝ) - i) / k := div_pos (sub_pos.2 hij) hk
  have h2 : ((j : ℝ) - i) / k < 1 := (div_lt_one hk).2 (by linarith)
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h1)
    (mul_lt_of_lt_one_right Real.pi_pos h2)

/-- The sine changes its sign when the two points are exchanged. -/
theorem sin_half_neg {i j : Fin k} (h : i < j) : Real.sin ((angle i - angle j) / 2) < 0 := by
  rw [← neg_sub, neg_div, Real.sin_neg]
  exact neg_neg_of_pos (sin_half_pos h)

/-- The boundary points between two boundary points lie on one side of their chord. -/
theorem chordSide_neg {i j m : Fin k} (him : i < m) (hmj : m < j) :
    chordSide (point i) (point j) (point m) < 0 := by
  rw [point, point, point, chordSide_exp]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos four_pos (sin_half_pos (him.trans hmj)))
    (sin_half_pos him)) (sin_half_neg hmj)

/-- The other boundary points lie on the other side. -/
theorem chordSide_pos {i j m : Fin k} (hij : i < j) (h : m < i ∨ j < m) :
    0 < chordSide (point i) (point j) (point m) := by
  rw [point, point, point, chordSide_exp]
  rcases h with h | h
  · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos four_pos (sin_half_pos hij))
      (sin_half_neg h)) (sin_half_neg (h.trans hij))
  · exact mul_pos (mul_pos (mul_pos four_pos (sin_half_pos hij)) (sin_half_pos (hij.trans h)))
      (sin_half_pos h)

/-- The boundary points lie on the unit circle. -/
theorem norm_point (i : Fin k) : ‖point i‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The boundary points are different from each other. -/
theorem point_injective : Function.Injective (point : Fin k → ℂ) := by
  have key : ∀ {i j : Fin k}, i < j → point i ≠ point j := fun {i j} hij h => by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [point, point, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
    rw [point, point, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at him
    have h1 := Real.cos_two_mul' ((angle j - angle i) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_sub, ← hre, ← him] at h1
    nlinarith [sin_half_pos hij, Real.sin_sq_add_cos_sq (angle i),
      Real.sin_sq_add_cos_sq ((angle j - angle i) / 2)]
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  exacts [key h' h, key h' h.symm]

/-- Chords with interlaced ends meet. -/
theorem not_disjoint_segment {i j m n : Fin k} (him : i < m) (hmj : m < j) (hjn : j < n) :
    ¬ Disjoint (segment ℝ (point i) (point j)) (segment ℝ (point m) (point n)) := by
  have hij := him.trans hmj
  have hne : point i ≠ point j := point_injective.ne hij.ne
  have hu := chordSide_neg him hmj
  have hv := chordSide_pos hij (Or.inr hjn)
  set u := chordSide (point i) (point j) (point m)
  set v := chordSide (point i) (point j) (point n)
  have huv : 0 < v - u := by linarith
  have h1 : v / (v - u) + -u / (v - u) = 1 := by
    rw [← add_div, div_eq_one_iff_eq huv.ne']
    ring
  have hz : (v / (v - u)) • point m + (-u / (v - u)) • point n ∈ segment ℝ (point m) (point n) :=
    ⟨_, _, by positivity, div_nonneg (by linarith) huv.le, h1, rfl⟩
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hnot : ∀ i : Fin k, point i ∉ interior (closedBall (0 : ℂ) 1) := fun i => by
    rw [hint, mem_ball_zero_iff, norm_point]
    exact lt_irrefl _
  have hcl : ∀ i : Fin k, point i ∈ closedBall (0 : ℂ) 1 := fun i =>
    mem_closedBall_zero_iff.2 (norm_point i).le
  refine not_disjoint_iff.2 ⟨_, ?_, hz⟩
  have := mem_pair_of_chordSide_eq_zero (convex_closedBall (0 : ℂ) 1) hne (hnot i) (hnot j)
    (hint ▸ openSegment_subset_unit_ball (norm_point i) (norm_point j) hne)
    ((convex_closedBall _ _).segment_subset (hcl m) (hcl n) hz) (by
      rw [chordSide_combination _ _ _ _ h1]
      change v / (v - u) * u + -u / (v - u) * v = 0
      ring)
  rcases this with h | h | h
  · exact openSegment_subset_segment ℝ _ _ h
  · rw [h]
    exact left_mem_segment ℝ _ _
  · rw [h]
    exact right_mem_segment ℝ _ _

/-- A crossingless curve in the unit disk, made of an arc from the boundary point `i` to the
boundary point `p i` for every `i`, and of the closed curves `loop l`. -/
structure IsPicture (p : Fin k → Fin k) {L : Type} (arc : Fin k → Set ℂ) (loop : L → Set ℂ) :
    Prop where
  /-- The arcs join the boundary points in pairs. -/
  isArc : ∀ i, IsArc (arc i) (point i) (point (p i))
  /-- The two ends of an arc name the same arc. -/
  arc_eq : ∀ i, arc (p i) = arc i
  /-- The arcs meet the boundary of the disk in their ends only. -/
  arc_subset : ∀ i, arc i ⊆ ball 0 1 ∪ {point i, point (p i)}
  /-- Different arcs do not meet. -/
  disjoint_arc : ∀ i j, j ≠ i → j ≠ p i → Disjoint (arc i) (arc j)
  /-- The loops are simple closed curves. -/
  isJordanCurve : ∀ l, IsJordanCurve (loop l)
  /-- The loops lie inside the disk. -/
  loop_subset : ∀ l, loop l ⊆ ball 0 1
  /-- Different loops do not meet. -/
  disjoint_loop : Pairwise fun l m => Disjoint (loop l) (loop m)
  /-- The arcs do not meet the loops. -/
  disjoint_arc_loop : ∀ i l, Disjoint (arc i) (loop l)

variable {p : Fin k → Fin k} {L : Type}

/-- The arcs of a picture, one for every pair of boundary points, do not meet. -/
theorem IsPicture.disjoint_of_ne {arc : Fin k → Set ℂ} {loop : L → Set ℂ}
    (h : IsPicture p arc loop) {i j : Fin k} (hi : i < p i) (hj : j < p j)
    (hp : ∀ i, p (p i) = i) (hne : i ≠ j) : Disjoint (arc i) (arc j) := by
  refine h.disjoint_arc i j hne.symm fun e => ?_
  subst e
  rw [hp] at hj
  exact lt_asymm hi hj

/-- **Crossing arcs meet.**  Disjoint arcs in the disk do not cross. -/
theorem IsPicture.isCrossingless {arc : Fin k → Set ℂ} {loop : L → Set ℂ}
    (h : IsPicture p arc loop) (hp : ∀ i, p (p i) = i) : IsCrossingless p := by
  classical
  obtain ⟨-, -, -, hd⟩ := exists_homeomorph_collaredChords (r := 1 / 2)
    (Finset.univ.filter fun i => i < p i) (p := point) (q := fun i => point (p i)) (L := arc)
    (by norm_num) (by norm_num) (fun i _ => h.isArc i)
    (fun i _ => ⟨norm_point i, norm_point (p i)⟩) (fun i _ => h.arc_subset i)
    fun i hi j hj hij => h.disjoint_of_ne (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      hp hij
  intro i j hij hj
  by_contra hcon
  have hpj : p i < p j := by
    refine lt_of_le_of_ne (not_lt.1 hcon) fun e => hij.ne ?_
    rw [← hp i, e, hp]
  have hdis := hd i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij.trans hj⟩) j
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.trans hpj⟩) hij.ne
  exact not_disjoint_segment hij hj hpj hdis

/-- A segment with both ends on one side of a line does not meet the line. -/
theorem disjoint_segment {a b c d : ℂ} (h : 0 < chordSide a b c * chordSide a b d) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, t, -, -, hst, rfl⟩ ⟨u, v, hu, hv, huv, hz⟩
  have h0 : chordSide a b (s • a + t • b) = 0 := by
    rw [chordSide_combination _ _ _ _ hst, chordSide_left, chordSide_right]
    ring
  rw [← hz, chordSide_combination _ _ _ _ huv] at h0
  obtain rfl : v = 1 - u := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hu.eq_or_lt with rfl | hu'
  · linarith
  · linarith [mul_pos hu' h1, mul_nonneg hv h2.le]
  · linarith
  · linarith [mul_neg_of_pos_of_neg hu' h1, mul_nonpos_of_nonneg_of_nonpos hv h2.le]

/-- The chords of a crossingless pairing do not meet. -/
theorem disjoint_chords (hp : ∀ i, p (p i) = i) (h : IsCrossingless p) {i j : Fin k}
    (hi : i < p i) (hji : j ≠ i) (hjp : j ≠ p i) :
    Disjoint (segment ℝ (point i) (point (p i))) (segment ℝ (point j) (point (p j))) := by
  have hinj : ∀ {i j}, p i = p j → i = j := fun {i j} e => by rw [← hp i, e, hp]
  have hpj : p j ≠ i := fun e => hjp (by rw [← e, hp])
  have hpp : p j ≠ p i := fun e => hji (hinj e)
  have key : ∀ {m : Fin k}, i < m → m < p i → i < p m ∧ p m < p i := fun {m} h1 h2 => by
    refine ⟨?_, h i m h1 h2⟩
    by_contra hcon
    have h3 : p m < i := lt_of_le_of_ne (not_lt.1 hcon) fun e => h2.ne (by rw [← e, hp])
    have h4 := h (p m) i h3 (by rwa [hp])
    rw [hp] at h4
    exact lt_asymm h2 h4
  refine disjoint_segment ?_
  by_cases hm : i < j ∧ j < p i
  · obtain ⟨h1, h2⟩ := key hm.1 hm.2
    exact mul_pos_of_neg_of_neg (chordSide_neg hm.1 hm.2) (chordSide_neg h1 h2)
  · have hout : ∀ {m}, m ≠ i → m ≠ p i → ¬ (i < m ∧ m < p i) → m < i ∨ p i < m := by
      intro m h1 h2 h3
      rcases lt_or_gt_of_ne h1 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (lt_of_le_of_ne (not_lt.1 fun h5 => h3 ⟨h4, h5⟩) h2.symm)
    refine mul_pos (chordSide_pos hi (hout hji hjp hm)) (chordSide_pos hi (hout hpj hpp ?_))
    rintro ⟨h1, h2⟩
    have := key h1 h2
    rw [hp] at this
    exact hm this

/-- Finitely many disjoint circles fit into the disk beside finitely many arcs. -/
theorem exists_loops [Finite L] {arc : Fin k → Set ℂ} (hc : ∀ i, IsClosed (arc i))
    (hs : ∀ i, arc i ⊆ ball 0 1 ∪ {point i, point (p i)}) : ∃ loop : L → Set ℂ,
      (∀ l, IsJordanCurve (loop l)) ∧ (∀ l, loop l ⊆ ball 0 1) ∧
      (Pairwise fun l m => Disjoint (loop l) (loop m)) ∧ ∀ i l, Disjoint (arc i) (loop l) := by
  have hinf : (sphere (0 : ℂ) 1).Infinite :=
    IsPreconnected.infinite_of_nontrivial
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1)
      ⟨1, by simp, -1, by simp, by norm_num⟩
  obtain ⟨w, hw, hwp⟩ := hinf.exists_notMem_finite (finite_range (point : Fin k → ℂ))
  have hwa : w ∈ (⋃ i, arc i)ᶜ := by
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    rcases hs i hi with h | rfl | rfl
    · exact (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 hw)
    · exact hwp ⟨i, rfl⟩
    · exact hwp ⟨p i, rfl⟩
  have hopen : IsOpen ((⋃ i, arc i)ᶜ ∩ ball 0 1) :=
    (isClosed_iUnion_of_finite hc).isOpen_compl.inter isOpen_ball
  obtain ⟨z, hz⟩ : ((⋃ i, arc i)ᶜ ∩ ball 0 1).Nonempty :=
    mem_closure_iff.1 (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hw) _
      (isClosed_iUnion_of_finite hc).isOpen_compl hwa
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z hz
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin L
  have hρ : ∀ l, 0 < r / (e l + 2 : ℝ) ∧ r / (e l + 2 : ℝ) < r := fun l =>
    ⟨by positivity, div_lt_self hr (by linarith [(Nat.cast_nonneg (e l) : (0 : ℝ) ≤ (e l : ℕ))])⟩
  have hsub : ∀ l, sphere z (r / (e l + 2 : ℝ)) ⊆ (⋃ i, arc i)ᶜ ∩ ball 0 1 := fun l y hy =>
    hball (mem_ball.2 ((mem_sphere.1 hy).trans_lt (hρ l).2))
  refine ⟨fun l => sphere z (r / (e l + 2 : ℝ)), fun l => ?_, fun l => (hsub l).trans
    inter_subset_right, fun l m hlm => ?_, fun i l => ?_⟩
  · obtain ⟨γ, hγ, hγi, hγr⟩ := isJordanCurve_sphere (hρ l).1
    refine ⟨fun ζ => γ ζ + z, by fun_prop, fun _ _ h => hγi (add_right_cancel h), ?_⟩
    rw [range_comp' (fun y => y + z) γ, hγr]
    ext y
    simp only [mem_image, mem_sphere_iff_norm, sub_zero]
    exact ⟨fun ⟨x, hx, h⟩ => by rw [← h, add_sub_cancel_right, hx],
      fun h => ⟨y - z, h, sub_add_cancel y z⟩⟩
  · refine Set.disjoint_left.2 fun y hy hy' => hlm (e.injective (Fin.ext ?_))
    have h := (mem_sphere.1 hy).symm.trans (mem_sphere.1 hy')
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have h' := mul_left_cancel₀ hr.ne' h
    have : ((e m : ℕ) : ℝ) = (e l : ℕ) := by linarith
    exact_mod_cast this.symm
  · exact (disjoint_compl_right.mono_right ((hsub l).trans inter_subset_left)).mono_left
      (subset_iUnion arc i)

/-- **Smoothings are the crossingless curves in a disk.**  A pairing of the boundary points of a
disk and finitely many loops are those of a crossingless curve in the disk exactly when the
pairing is crossingless. -/
theorem exists_isPicture_iff [Finite L] (hp : ∀ i, p (p i) = i) (hp' : ∀ i, p i ≠ i) :
    (∃ (arc : Fin k → Set ℂ) (loop : L → Set ℂ), IsPicture p arc loop) ↔ IsCrossingless p := by
  refine ⟨fun ⟨_, _, h⟩ => h.isCrossingless hp, fun h => ?_⟩
  have hne : ∀ i, point i ≠ point (p i) := fun i => point_injective.ne (hp' i).symm
  have harc : ∀ i, segment ℝ (point (p i)) (point (p (p i))) = segment ℝ (point i) (point (p i)) :=
    fun i => by rw [hp, segment_symm]
  have hsub : ∀ i, segment ℝ (point i) (point (p i)) ⊆ ball 0 1 ∪ {point i, point (p i)} :=
    fun i => by
      rw [← insert_endpoints_openSegment]
      rintro z (rfl | rfl | hz)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (openSegment_subset_unit_ball (norm_point i) (norm_point _) (hne i) hz)
  obtain ⟨loop, h1, h2, h3, h4⟩ := exists_loops (L := L)
    (fun i => (isArc_segment (hne i)).isClosed) hsub
  refine ⟨_, loop, fun i => isArc_segment (hne i), harc, hsub, fun i j hji hjp => ?_, h1, h2, h3,
    h4⟩
  rcases lt_or_gt_of_ne (hp' i) with hi | hi
  · rw [← harc]
    exact disjoint_chords hp h (by rwa [hp]) hjp (by rwa [hp])
  · exact disjoint_chords hp h hi hji hjp

/-- **The pairing determines the arcs.**  Two crossingless curves with the same pairing of the
boundary points have the same arcs up to a homeomorphism of the disk that fixes its boundary. -/
theorem IsPicture.exists_homeomorph {L' : Type} {arc arc' : Fin k → Set ℂ} {loop : L → Set ℂ}
    {loop' : L' → Set ℂ} (h : IsPicture p arc loop) (h' : IsPicture p arc' loop')
    (hp : ∀ i, p (p i) = i) (hp' : ∀ i, p i ≠ i) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧ ∀ i, g '' arc i = arc' i := by
  classical
  have key : ∀ {L : Type} {arc : Fin k → Set ℂ} {loop : L → Set ℂ}, IsPicture p arc loop →
      ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧
        ∀ i, i < p i → g '' arc i = collaredChord (1 / 2) (point i) (point (p i)) := by
    intro L arc loop h
    obtain ⟨g, hg, hgi, -⟩ := exists_homeomorph_collaredChords (r := 1 / 2)
      (Finset.univ.filter fun i => i < p i) (p := point) (q := fun i => point (p i)) (L := arc)
      (by norm_num) (by norm_num) (fun i _ => h.isArc i)
      (fun i _ => ⟨norm_point i, norm_point (p i)⟩) (fun i _ => h.arc_subset i)
      fun i hi j hj hij => h.disjoint_of_ne (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
        hp hij
    exact ⟨g, hg, fun i hi => hgi i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩
  obtain ⟨g, hg, hgi⟩ := key h
  obtain ⟨g', hg', hgi'⟩ := key h'
  have hlt : ∀ i, i < p i → (g.trans g'.symm) '' arc i = arc' i := fun i hi => by
    refine (image_comp g'.symm g (arc i)).trans ?_
    rw [hgi i hi, ← hgi' i hi, ← image_comp, g'.symm_comp_self, image_id]
  refine ⟨g.trans g'.symm, fun z hz => ?_, fun i => ?_⟩
  · rw [Homeomorph.trans_apply, hg z hz, Homeomorph.symm_apply_eq, hg' z hz]
  · rcases lt_or_gt_of_ne (hp' i) with hi | hi
    · rw [← h.arc_eq, ← h'.arc_eq]
      exact hlt _ (by rwa [hp])
    · exact hlt i hi

end Checks.SmoothingPicture

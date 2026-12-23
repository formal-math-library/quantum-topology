/-
Changing the parameters of the boundary circles of the model without moving a bracketing.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsReparam
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry

/-!
# Reparametrisations of the boundary of the model

Each boundary circle of the model is a circle of one node of a bracketing.  A change of its
parameters, made inside that node and outside the model, fixes every circle and seam of the
bracketing and every other boundary circle.

## Main results

* `BordismPresentation.GenusZero.exists_nodeReparam`.
-/

open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k s i : ℕ} {t : Bracketing Unit} {x y : ℕ × ℕ × ℕ}

/-- Each letter is a block of some node. -/
theorem exists_letter_node (hs : s ≤ i) (hi : i < s + size t) (ht : 2 ≤ size t) :
    ∃ x ∈ pieces s t, x.2.1 = 1 ∧ x.1 = i ∨ x.2.2 = 1 ∧ x.1 + x.2.1 = i := by
  induction t generalizing s with
  | leaf a => simp [size_leaf] at ht
  | join l r hl hr =>
    have hsz := size_join l r
    have := one_le_size l
    have := one_le_size r
    by_cases hil : i < s + size l
    · by_cases h : size l = 1
      · exact ⟨_, List.mem_cons_self, Or.inl ⟨h, by dsimp only; omega⟩⟩
      · obtain ⟨x, hx, hx'⟩ := hl hs hil (by omega)
        exact ⟨x, by simp [pieces, hx], hx'⟩
    · by_cases h : size r = 1
      · exact ⟨_, List.mem_cons_self, Or.inr ⟨h, by dsimp only; omega⟩⟩
      · obtain ⟨x, hx, hx'⟩ := hr (s := s + size l) (by omega) (by omega) (by omega)
        exact ⟨x, by simp [pieces, hx], hx'⟩

/-- The closed disc of a letter meets no closed node but that of its node. -/
theorem disjoint_hole_nodeClosure (hx : x ∈ pieces s t) (hy : y ∈ pieces s t) (hne : y ≠ x)
    (hxi : x.2.1 = 1 ∧ x.1 = i ∨ x.2.2 = 1 ∧ x.1 + x.2.1 = i) :
    Disjoint (closedBall (nodeCentre k i 1) (nodeRadius 1)) (nodeClosure k y) := by
  obtain ⟨hxp, hxq, -, -⟩ := mem_pieces hx
  obtain ⟨hyp, hyq, -, -⟩ := mem_pieces hy
  have hlam := pieces_laminar hx hy
  simp only [IsBelow] at hlam
  refine disjoint_left.2 fun z hz hzy => ?_
  by_cases h1 : y.1 ≤ i ∧ i < y.1 + y.2.1
  · refine hzy.2 (Or.inl (closedBall_node_subset_ball le_rfl ?_ h1.1 (by omega) hz))
    rcases hlam with h | h | h | h <;> first | exact absurd h.symm hne | omega
  by_cases h2 : y.1 + y.2.1 ≤ i ∧ i < y.1 + y.2.1 + y.2.2
  · refine hzy.2 (Or.inr (closedBall_node_subset_ball le_rfl ?_ h2.1 (by omega) hz))
    rcases hlam with h | h | h | h <;> first | exact absurd h.symm hne | omega
  exact disjoint_left.1 (disjoint_closedBall_node_or (k := k) (by omega) le_rfl (by omega))
    (nodeClosure_subset_closedBall hzy) hz

/-- A homeomorphism of the standard pair of pants which moves only points of the open pants and
of a set over one of its circles, read at a node, keeps the model and fixes the bracketing. -/
theorem nodeMove_spec (ht : size t = k) (hx : x ∈ pieces 0 t) (A : ℂ ≃ₜ ℂ) {Q Q₀ : Set ℂ}
    (hmov : ∀ w, A w ≠ w →
      w ∈ Planar.openHoledDisc 2 Planar.pantsHoles ∨ nodeMap k x.1 x.2.1 x.2.2 w ∈ Q)
    (hseam : ∀ s ∈ Planar.standardSeams, ∀ w ∈ s, A w = w)
    (hQ : ∀ w, nodeMap k x.1 x.2.1 x.2.2 (A w) ∈ Q₀ ↔ nodeMap k x.1 x.2.1 x.2.2 w ∈ Q₀)
    (hQd : Q \ Q₀ ⊆ modelDisc k) (hQ₀ : Disjoint Q₀ (modelDisc k))
    (hQr : Disjoint Q (modelRegion k))
    (hQs : ∀ y ∈ pieces 0 t, y ≠ x → Disjoint Q (nodeClosure k y)) :
    let T := (nodeMap k x.1 x.2.1 x.2.2).symm.trans (A.trans (nodeMap k x.1 x.2.1 x.2.2))
    (∀ z, T z ∈ modelDisc k ↔ z ∈ modelDisc k) ∧
      (∀ C ∈ treeCircles t, ∀ z ∈ C, T z = z) ∧ (∀ S ∈ treeSeams t, ∀ z ∈ S, T z = z) ∧
      ∀ z, z ∉ modelRegion k → z ∉ Q → T z = z := by
  subst ht
  intro T
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  set ν := nodeMap (size t) x.1 x.2.1 x.2.2
  have hfix : ∀ z, z ∉ nodeRegion (size t) x → z ∉ Q → T z = z := fun z h1 h2 => by
    by_contra hne
    have hw : A (ν.symm z) ≠ ν.symm z := fun e => hne (by
      show ν (A (ν.symm z)) = z
      rw [e, ν.apply_symm_apply])
    rcases hmov _ hw with h | h
    · exact h1 (by simpa [ν] using (nodeMap_mem_nodeRegion (k := size t) (s := x.1) hp hq).2 h)
    · exact h2 (by simpa using h)
  have hreg := nodeRegion_subset_modelRegion rfl hx
  refine ⟨fun z => ?_, ?_, ?_, fun z h1 h2 => hfix z (fun h => h1 (hreg h)) h2⟩
  · by_cases he : T z = z
    · rw [he]
    have hz : z ∈ nodeRegion (size t) x ∨ z ∈ Q := by
      by_contra! h
      exact he (hfix z h.1 h.2)
    have hTz : T z ∈ nodeRegion (size t) x ∨ T z ∈ Q := by
      by_contra! h
      exact he (T.injective (hfix (T z) h.1 h.2))
    have h0 : T z ∈ Q₀ ↔ z ∈ Q₀ := by simpa [T] using hQ (ν.symm z)
    have key : ∀ w, w ∈ nodeRegion (size t) x ∨ w ∈ Q →
        (w ∈ modelDisc (size t) ↔ w ∉ Q₀) := fun w hw =>
      ⟨fun h h' => disjoint_left.1 hQ₀ h' h, fun h =>
        hw.elim (fun h' => modelRegion_subset_modelDisc (hreg h')) fun h' => hQd ⟨h', h⟩⟩
    rw [key z hz, key _ hTz, h0]
  · rintro _ ⟨y, hy, rfl⟩ z hz
    exact hfix z (disjoint_left.1 (disjoint_nodeCircle_nodeRegion (List.mem_of_mem_tail hy) hx) hz)
      fun h => disjoint_left.1 hQr h (nodeCircle_subset_modelRegion rfl hy hz)
  · intro S hS z hz
    obtain ⟨y, hy, hS⟩ := mem_iUnion₂.1 hS
    rcases eq_or_ne y x with rfl | hne
    · obtain ⟨B, hB, rfl⟩ := hS
      obtain ⟨w, hw, rfl⟩ := hz
      show ν (A (ν.symm (ν w))) = ν w
      rw [ν.symm_apply_apply, hseam B hB w hw]
    · obtain ⟨hp', hq', -, -⟩ := mem_pieces hy
      have hzy := nodeSeam_subset hp' hq' hS hz
      exact hfix z (disjoint_left.1 (disjoint_nodeClosure_nodeRegion hy hx hne) hzy)
        fun h => disjoint_left.1 (hQs y hy hne) h hzy

/-- **Changing the parameters of one hole.** -/
theorem exists_holeMove (ht : size t = k) (hk : 2 ≤ k) (hi : i < k) (G : CircleLift) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, T z ∈ modelDisc k ↔ z ∈ modelDisc k) ∧
      (∀ C ∈ treeCircles t, ∀ z ∈ C, T z = z) ∧ (∀ S ∈ treeSeams t, ∀ z ∈ S, T z = z) ∧
      (∀ z, z ∉ modelRegion k → 1 / 2 < ‖z - holeCentre k i‖ → T z = z) ∧
      ∀ a, T (circlePoint (holeCentre k i) (1 / 2) a) =
        circlePoint (holeCentre k i) (1 / 2) (G.toFun a) := by
  obtain ⟨x, hx, hxi⟩ := exists_letter_node (s := 0) (t := t) (Nat.zero_le i) (by omega) (by omega)
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  set ν := nodeMap k x.1 x.2.1 x.2.2 with hν
  obtain ⟨c, hc, hin, haff⟩ : ∃ c : ℂ, (c = -1 ∨ c = 1) ∧
      (∀ w, (‖ν w - holeCentre k i‖ ≤ 1 / 2 ↔ ‖w - c‖ ≤ 1 / 2) ∧
        (‖ν w - holeCentre k i‖ < 1 / 2 ↔ ‖w - c‖ < 1 / 2)) ∧
      ∀ w, ‖w - c‖ ≤ 1 / 2 → ν w = holeCentre k i + (w - c) := by
    rcases hxi with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · refine ⟨-1, Or.inl rfl, fun w => ?_, fun w hw => ?_⟩
      · have h := norm_nodeMap_sub_left (k := k) (s := x.1) hp hq w
        rw [← hν, h1, nodeRadius_one, ← holeCentre_eq_nodeCentre] at h
        simpa only [sub_neg_eq_add] using h
      · rw [sub_neg_eq_add] at hw
        rw [hν, nodeMap_of_left hp hq hw, h1, nodeRadius_one, ← holeCentre_eq_nodeCentre]
        norm_num
    · refine ⟨1, Or.inr rfl, fun w => ?_, fun w hw => ?_⟩
      · have h := norm_nodeMap_sub_right (k := k) (s := x.1) hp hq w
        rwa [← hν, h1, nodeRadius_one, ← holeCentre_eq_nodeCentre] at h
      · rw [hν, nodeMap_of_right hp hq hw, h1, nodeRadius_one, ← holeCentre_eq_nodeCentre]
        norm_num
  obtain ⟨A, -, hA2, hA3, hA4, hA5⟩ := exists_hole_reparam hc G
  refine (nodeMove_spec (Q := closedBall (holeCentre k i) (1 / 2))
    (Q₀ := ball (holeCentre k i) (1 / 2)) ht hx A (fun w hw => ?mov)
    (fun s hs w hw => hA4 w (im_le_of_mem_standardSeams hs hw).1) (fun w => ?onQ)
    (fun z ⟨hz, hz'⟩ => ?disc) ?zero ?region fun y hy hne => ?other).elim
      fun hd ⟨hC, hS, hout⟩ => ?main
  case main =>
    refine ⟨_, hd, hC, hS, fun z h1 h2 => hout z h1 fun h => ?_, fun a => ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at h
      linarith
    · have hn : ∀ b, ‖circlePoint c (1 / 2) b - c‖ ≤ 1 / 2 := fun b =>
        (norm_circlePoint_sub c (by norm_num) b).le
      have he : ∀ b, ν (circlePoint c (1 / 2) b) = circlePoint (holeCentre k i) (1 / 2) b :=
        fun b => by
          rw [haff _ (hn b)]
          simp [circlePoint]
      rw [← he a, ← he (G.toFun a), ← hA5 a]
      simp [← hν]
  case mov =>
    rw [← hν, mem_closedBall, dist_eq_norm, (hin w).1, or_iff_not_imp_right, not_le]
    intro h
    have hb : ‖w - c‖ < 7 / 10 := by
      by_contra! h'
      exact hw (hA2 w (by rw [abs_of_nonneg (by linarith)]; linarith))
    have h0 : ‖w‖ ≤ ‖w - c‖ + 1 := by
      have := norm_le_norm_sub_add w c
      rcases hc with rfl | rfl <;> simpa using this
    have h2 : (2 : ℝ) ≤ ‖w - c‖ + ‖w + c‖ := by
      have := norm_sub_le (w - c) (w + c)
      rw [show w - c - (w + c) = -(2 * c) by ring, norm_neg, norm_mul] at this
      rcases hc with rfl | rfl <;> simpa using this
    rw [Planar.mem_openHoledDisc_pants]
    rcases hc with rfl | rfl <;> (try simp only [sub_neg_eq_add, ← sub_eq_add_neg] at *) <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  case onQ =>
    rw [← hν, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, (hin _).2, (hin _).2, hA3]
  case disc =>
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, not_lt] at hz'
    refine mem_modelDisc.2 ⟨(norm_lt_nodeRadius_of_mem_hole hi hk hz).le, fun l hl => ?_⟩
    rcases eq_or_ne i l with rfl | hne
    · exact hz'
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i) z (holeCentre k l)
      rw [norm_sub_rev (holeCentre k i) z] at h1
      linarith [two_le_norm_holeCentre_sub (k := k) hne]
  case zero =>
    refine disjoint_left.2 fun z hz hz' => ?_
    rw [mem_ball, dist_eq_norm] at hz
    linarith [(mem_modelDisc.1 hz').2 i hi]
  case region =>
    refine disjoint_left.2 fun z hz hz' => ?_
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [(mem_modelRegion.1 hz').2 i hi]
  case other =>
    rw [holeCentre_eq_nodeCentre, ← nodeRadius_one]
    exact disjoint_hole_nodeClosure hx hy hne hxi

/-- **Changing the parameters of the outer circle.** -/
theorem exists_outerMove (ht : size t = k) (hk : 2 ≤ k) (G : CircleLift) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, T z ∈ modelDisc k ↔ z ∈ modelDisc k) ∧
      (∀ C ∈ treeCircles t, ∀ z ∈ C, T z = z) ∧ (∀ S ∈ treeSeams t, ∀ z ∈ S, T z = z) ∧
      (∀ z, z ∉ modelRegion k → ‖z‖ < nodeRadius k → T z = z) ∧
      ∀ a, T (circlePoint 0 (nodeRadius k) a) = circlePoint 0 (nodeRadius k) (G.toFun a) := by
  obtain ⟨x, hx, hx1, hx2⟩ := (exists_root t 0).resolve_left (by omega)
  rw [ht] at hx2
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
  set ν := nodeMap k x.1 x.2.1 x.2.2 with hν
  have hcen : nodeCentre k x.1 (x.2.1 + x.2.2) = 0 := by rw [hx1, hx2, nodeCentre_self]
  have hin : ∀ w, (nodeRadius k ≤ ‖ν w‖ ↔ 2 ≤ ‖w‖) ∧ (nodeRadius k < ‖ν w‖ ↔ 2 < ‖w‖) := fun w => by
    have h := norm_nodeMap_sub_outer (k := k) (s := x.1) hp hq w
    rw [← hν, hcen, hx2] at h
    simpa using h
  obtain ⟨O, -, hO2, hO3, hO4, hO5⟩ := exists_circle_reparam 0 G
    (B := fun ρ => ρ / 2) (by fun_prop) (r := 2) (ε := 1 / 5) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [sub_zero] at hO2 hO3 hO4
  refine (nodeMove_spec (Q := {z | nodeRadius k ≤ ‖z‖})
    (Q₀ := {z | nodeRadius k < ‖z‖}) ht hx O (fun w hw => ?mov) (fun s hs z hz => ?seam)
    (fun w => ?onQ)
    (fun z ⟨hz, hz'⟩ => ?disc) ?zero ?region fun y hy hne => ?other).elim
      fun hd ⟨hC, hS, hout⟩ => ?main
  case main =>
    refine ⟨_, hd, hC, hS, fun z h1 h2 => hout z h1 (not_le.2 h2), fun a => ?_⟩
    have he : ∀ b, ν (circlePoint 0 2 b) = circlePoint 0 (nodeRadius k) b := fun b => by
      have := norm_circlePoint_sub 0 (by norm_num : (0 : ℝ) ≤ 2) b
      rw [hν, nodeMap_of_outer hp hq (by rw [sub_zero] at this; rw [this]), hcen, hx2, circlePoint,
        circlePoint]
      push_cast
      ring
    rw [← he a, ← he (G.toFun a)]
    simp only [Homeomorph.trans_apply, ← hν, Homeomorph.symm_apply_apply]
    exact congrArg ν (hO5 a)
  case mov =>
    show _ ∨ nodeRadius k ≤ ‖ν w‖
    rw [(hin w).1, or_iff_not_imp_right, not_le]
    intro h
    have hb : 9 / 5 < ‖w‖ := by
      by_contra! h'
      exact hw (hO3 w (by rw [abs_of_nonpos (by linarith)]; linarith))
    rw [Planar.mem_openHoledDisc_pants]
    have h1 := norm_le_norm_sub_add w 1
    have h2 := norm_sub_le (w + 1) 1
    simp only [norm_one, add_sub_cancel_right] at h1 h2
    exact ⟨h, by linarith, by linarith⟩
  case seam =>
    obtain ⟨him, hout⟩ := im_le_of_mem_standardSeams hs hz
    rcases lt_or_ge ‖z‖ (9 / 5) with h | h
    · exact hO3 z (by rw [abs_of_nonpos (by linarith)]; linarith)
    · refine hO4 z ?_
      have h' := hout h
      rcases le_total (‖z‖ / 2) 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right (by positivity)]
        nlinarith
      · rw [min_eq_left h1, max_eq_right zero_le_one]
        nlinarith
  case onQ =>
    show nodeRadius k < ‖ν (O w)‖ ↔ nodeRadius k < ‖ν w‖
    rw [(hin _).2, (hin _).2, hO2]
  case disc =>
    refine mem_modelDisc.2 ⟨not_lt.1 hz', fun l hl => ?_⟩
    by_contra! h
    have := norm_lt_nodeRadius_of_mem_hole hl hk h.le
    linarith [show nodeRadius k ≤ ‖z‖ from hz]
  case zero =>
    exact disjoint_left.2 fun z hz hz' => not_le.2 hz (mem_modelDisc.1 hz').1
  case region =>
    exact disjoint_left.2 fun z hz hz' => (mem_modelRegion.1 hz').1.not_ge hz
  case other =>
    obtain ⟨hyp, hyq, -, hye⟩ := mem_pieces hy
    refine disjoint_left.2 fun z hz hzy => not_lt.2 (show nodeRadius k ≤ ‖z‖ from hz) ?_
    have hlt : y.2.1 + y.2.2 < k := by
      have hlam := pieces_laminar hx hy
      simp only [IsBelow] at hlam
      rcases hlam with h | h | h | h <;> first | exact absurd h.symm hne | omega
    have := closedBall_node_subset_ball (k := k) (s := 0) (m := k) (by omega) hlt (Nat.zero_le _)
      (by omega) (nodeClosure_subset_closedBall hzy)
    rwa [nodeCentre_self, mem_ball_zero_iff] at this

/-- **Changing the parameters of all boundary circles of the model** by a homeomorphism which
fixes every circle and seam of the bracketing. -/
theorem exists_nodeReparam (ht : size t = k) (hk : 2 ≤ k) (G₀ : CircleLift)
    (G : Fin k → CircleLift) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, T z ∈ modelDisc k ↔ z ∈ modelDisc k) ∧
      (∀ C ∈ treeCircles t, ∀ z ∈ C, T z = z) ∧ (∀ S ∈ treeSeams t, ∀ z ∈ S, T z = z) ∧
      (∀ a, T (circlePoint 0 (nodeRadius k) a) = circlePoint 0 (nodeRadius k) (G₀.toFun a)) ∧
      ∀ (i : Fin k) a, T (circlePoint (holeCentre k i) (1 / 2) a) =
        circlePoint (holeCentre k i) (1 / 2) ((G i).toFun a) := by
  have hnot : ∀ (i : Fin k) a, circlePoint (holeCentre k i) (1 / 2) a ∉ modelRegion k :=
    fun i a h => by
      have := (mem_modelRegion.1 h).2 i i.2
      rw [norm_circlePoint_sub _ (by norm_num)] at this
      exact lt_irrefl _ this
  have hoth : ∀ (i j : Fin k) a, j ≠ i →
      1 / 2 < ‖circlePoint (holeCentre k i) (1 / 2) a - holeCentre k j‖ := fun i j a hne => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k j)
      (circlePoint (holeCentre k i) (1 / 2) a) (holeCentre k i)
    rw [norm_circlePoint_sub _ (by norm_num), norm_sub_rev (holeCentre k j)
      (circlePoint (holeCentre k i) (1 / 2) a)] at h1
    linarith [two_le_norm_holeCentre_sub (k := k) (Fin.val_ne_of_ne hne)]
  obtain ⟨T, hd, hC, hS, hout, hT⟩ : ∃ T : ℂ ≃ₜ ℂ, (∀ z, T z ∈ modelDisc k ↔ z ∈ modelDisc k) ∧
      (∀ C ∈ treeCircles t, ∀ z ∈ C, T z = z) ∧ (∀ S ∈ treeSeams t, ∀ z ∈ S, T z = z) ∧
      (∀ z, z ∉ modelRegion k → (∀ i : Fin k, 1 / 2 < ‖z - holeCentre k i‖) → T z = z) ∧
      ∀ (i : Fin k) a, T (circlePoint (holeCentre k i) (1 / 2) a) =
        circlePoint (holeCentre k i) (1 / 2) ((G i).toFun a) := by
    suffices h : ∀ s : Finset (Fin k), ∃ T : ℂ ≃ₜ ℂ,
        (∀ z, T z ∈ modelDisc k ↔ z ∈ modelDisc k) ∧
        (∀ C ∈ treeCircles t, ∀ z ∈ C, T z = z) ∧ (∀ S ∈ treeSeams t, ∀ z ∈ S, T z = z) ∧
        (∀ z, z ∉ modelRegion k → (∀ i ∈ s, 1 / 2 < ‖z - holeCentre k (i : Fin k)‖) → T z = z) ∧
        ∀ i ∈ s, ∀ a, T (circlePoint (holeCentre k (i : Fin k)) (1 / 2) a) =
          circlePoint (holeCentre k i) (1 / 2) ((G i).toFun a) by
      obtain ⟨T, h1, h2, h3, h4, h5⟩ := h Finset.univ
      exact ⟨T, h1, h2, h3, fun z hz hz' => h4 z hz fun i _ => hz' i,
        fun i => h5 i (Finset.mem_univ _)⟩
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨Homeomorph.refl ℂ, by simp⟩
    | @insert n s hn ih =>
      obtain ⟨T, hd, hC, hS, hout, hT⟩ := ih
      obtain ⟨A, hAd, hAC, hAS, hAout, hA⟩ := exists_holeMove ht hk n.2 (G n)
      refine ⟨T.trans A, fun z => (hAd _).trans (hd z), fun C hC' z hz => ?_,
        fun S hS' z hz => ?_, fun z hz hz' => ?_, fun i hi a => ?_⟩
      · rw [Homeomorph.trans_apply, hC C hC' z hz, hAC C hC' z hz]
      · rw [Homeomorph.trans_apply, hS S hS' z hz, hAS S hS' z hz]
      · rw [Homeomorph.trans_apply, hout z hz fun i hi => hz' i (Finset.mem_insert_of_mem hi)]
        exact hAout z hz (hz' n (Finset.mem_insert_self n s))
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Homeomorph.trans_apply, hout _ (hnot i a) fun j hj => hoth i j a fun e => hn (e ▸ hj)]
          exact hA a
        · rw [Homeomorph.trans_apply, hT i hi a]
          exact hAout _ (hnot i _) (hoth i n _ fun e => hn (e ▸ hi))
  obtain ⟨O, hOd, hOC, hOS, hOout, hO⟩ := exists_outerMove ht hk G₀
  refine ⟨T.trans O, fun z => (hOd _).trans (hd z), fun C hC' z hz => ?_, fun S hS' z hz => ?_,
    fun a => ?_, fun i a => ?_⟩
  · rw [Homeomorph.trans_apply, hC C hC' z hz, hOC C hC' z hz]
  · rw [Homeomorph.trans_apply, hS S hS' z hz, hOS S hS' z hz]
  · have hn := norm_circlePoint_sub 0 (nodeRadius_pos (m := k) (by omega)).le a
    rw [sub_zero] at hn
    rw [Homeomorph.trans_apply, hout _ (fun h => (mem_modelRegion.1 h).1.ne hn) fun i => ?_]
    · exact hO a
    · by_contra! h
      exact (norm_lt_nodeRadius_of_mem_hole i.2 hk h).ne hn
  · rw [Homeomorph.trans_apply, hT i a]
    exact hOout _ (hnot i _)
      (norm_lt_nodeRadius_of_mem_hole i.2 hk (norm_circlePoint_sub _ (by norm_num) _).le)

end BordismPresentation.GenusZero

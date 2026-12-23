/-
The map that straightens a zigzag in the square.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Levels
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagFrame
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagLevels
import Canon.Lemmas.DefectTQFT.Gray.Cells.Basic
import Canon.Lemmas.DefectTQFT.Gray.Frame.Triangular

/-!
# Straightening a zigzag in the square

The plane map that straightens a zigzag, read through the two middle coordinates on the rectangle,
is a map of the plane fixed outside the square that carries straight levels to those of a zigzag.
Its prism keeps the marks of level pictures, for the zigzag and for its mirror image.

## Main results

* `DefectTQFT.exists_planeCoord`, `DefectTQFT.exists_zigzag_square`.
* `DefectTQFT.exists_keepsMarks_zigzag`, `DefectTQFT.exists_keepsMarks_mirrorZigzag`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

/-- Two increasing coordinates make a homeomorphism of the plane. -/
theorem exists_planeCoord {t : ℝ × ℝ → ℝ} {c : ℝ → ℝ} (ht : IsPiecewiseAffine t)
    (hm : ∀ z, StrictMono fun y => t (y, z)) (hs : ∀ z, Surjective fun y => t (y, z))
    (hc : IsPiecewiseAffine c) (hcm : StrictMono c) (hcs : Surjective c) :
    ∃ E : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine E ∧ IsPiecewiseAffine E.symm ∧
      ∀ p, E p = (t p, c p.2) := by
  obtain ⟨F, hF, hFq⟩ := exists_triangular (a := fun p => p.1) (b := t) (c := c)
    IsPiecewiseAffine.fst (fun _ _ => strictMono_id) (fun _ _ => surjective_id) ht hm hs hc hcm hcs
  let emb : ℝ × ℝ → Fin 3 → ℝ := fun p => ![0, p.1, p.2]
  let proj : (Fin 3 → ℝ) → ℝ × ℝ := fun q => (q 1, q 2)
  have pe : IsPiecewiseAffine emb := IsPiecewiseAffine.pi fun j => by
    fin_cases j
    · exact IsPiecewiseAffine.const 0
    · exact IsPiecewiseAffine.fst
    · exact IsPiecewiseAffine.snd
  have pp : IsPiecewiseAffine proj :=
    (IsPiecewiseAffine.id.apply 1).prodMk (IsPiecewiseAffine.id.apply 2)
  have hemb : ∀ q : Fin 3 → ℝ, q 0 = 0 → emb (proj q) = q := fun q hq => by
    funext j
    fin_cases j <;> simp [emb, proj, hq]
  have keep : ∀ q, F q 0 = q 0 := fun q => by rw [hFq]; rfl
  have keep' : ∀ q, F.symm q 0 = q 0 := fun q => by rw [← keep (F.symm q), F.apply_symm_apply]
  let E : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => proj (F (emb p))
      invFun := fun p => proj (F.symm (emb p))
      left_inv := fun p => by
        show proj (F.symm (emb (proj (F (emb p))))) = p
        rw [hemb _ (keep _), F.symm_apply_apply]
        rfl
      right_inv := fun p => by
        show proj (F (emb (proj (F.symm (emb p))))) = p
        rw [hemb _ (keep' _), F.apply_symm_apply]
        rfl
      continuous_toFun := (pp.comp (hF.isPiecewiseAffine.comp pe)).continuous
      continuous_invFun := (pp.comp (hF.isPiecewiseAffine_symm.comp pe)).continuous }
  refine ⟨E, pp.comp (hF.isPiecewiseAffine.comp pe), pp.comp (hF.isPiecewiseAffine_symm.comp pe),
    fun p => ?_⟩
  show proj (F (emb p)) = _
  simp [proj, emb, hFq]

/-- The level of a zigzag seen from the square along the middle coordinate in thirds. -/
def squareLevel (K θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  zigzagHeight (3 / 2) (zigzagCoord K θ (p.1, 5 * p.2 - 3 / 4))
    (max 0 (min (7 / 2) (5 * p.2 - 3 / 4)))

/-- A map of the plane fixed outside the square carries straight levels to those of a zigzag; along
a level it rises exactly where it lands outside the open middle leg, and a piece of a level has
its middle on no crossing. -/
theorem exists_zigzag_square {θ η : ℝ} (hη : 0 < η) (hηθ : 3 * η ≤ θ) (hθ : θ ≤ 1 / 4) :
    ∃ Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine Q ∧ IsPiecewiseAffine Q.symm ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → Q p = p) ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 →
        marginClamp θ (squareLevel (4 / η) θ (Q p)) = marginClamp θ p.1) ∧
      ∀ y ∈ Ioo θ (1 - θ), ∀ z z' : ℝ, z < z' →
        (∀ t ∈ Icc (0 : ℝ) 1, (Q (y, (1 - t) * z + t * z')).2 =
          (1 - t) * (Q (y, z)).2 + t * (Q (y, z')).2) →
        ∃ X, X = zigzagCoord (4 / η) θ
            ((Q (y, (z + z') / 2)).1, 5 * (Q (y, (z + z') / 2)).2 - 3 / 4) ∧
          X ≠ 1 ∧ X ≠ 2 ∧ (Q (y, z)).2 ≠ (Q (y, z')).2 ∧
          ((Q (y, z)).2 < (Q (y, z')).2 ↔ X ∉ Ioo 1 2) := by
  have hθ₀ : 0 < θ := by linarith
  obtain ⟨P, hP, hP', hfix, -, hlev, -, hdir⟩ :=
    exists_zigzag_plane (δ := θ) (w := 3 / 2) hθ₀ (by linarith) (by norm_num)
  have hσ : (2 : ℝ) / (2 + 3 / 2) = 4 / 7 := by norm_num
  have hw : (2 : ℝ) + 3 / 2 = 7 / 2 := by norm_num
  set K := 4 / η with hK
  have hK5 : 5 ≤ K := by rw [hK, le_div_iff₀ hη]; linarith
  have hK0 : 0 < K := by linarith
  set c : ℝ → ℝ := fun z => 5 * z - 3 / 4 with hc
  have hcpa : IsPiecewiseAffine c :=
    (IsPiecewiseAffine.id.const_mul (5 : ℝ)).sub (IsPiecewiseAffine.const _)
  have hcm : StrictMono c := fun x y h => by simp only [hc]; linarith
  have hcs : Surjective c := fun v => ⟨(v + 3 / 4) / 5, by simp only [hc]; ring⟩
  have coord : ∀ {T : ℝ × ℝ → ℝ}, IsPiecewiseAffine T → (∀ Z, StrictMono fun y => T (y, Z)) →
      (∀ y Z, (y ≤ 0 → T (y, Z) = K * y - 1) ∧ (1 ≤ y → T (y, Z) = 4 + K * (y - 1))) →
      ∃ E : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine E ∧ IsPiecewiseAffine E.symm ∧
        ∀ p, E p = (T (p.1, c p.2), c p.2) := fun {T} hT hTm hTr =>
    exists_planeCoord (hT.comp (IsPiecewiseAffine.fst.prodMk (hcpa.comp IsPiecewiseAffine.snd)))
      (fun z => hTm (c z)) (fun z => surjective_of_ramps hK0
        (hT.continuous.comp
          ((continuous_id.prodMk continuous_const : Continuous fun y => (y, c z))))
        fun y => hTr y (c z)) hcpa hcm hcs
  have ramps : ∀ y Z, ((y ≤ 0 → zigzagCoord K θ (y, Z) = K * y - 1) ∧
      (1 ≤ y → zigzagCoord K θ (y, Z) = 4 + K * (y - 1))) ∧
      ((y ≤ 0 → slantCoord K (y, Z) = K * y - 1) ∧
        (1 ≤ y → slantCoord K (y, Z) = 4 + K * (y - 1))) := fun y Z => by
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
    · rw [(zigzagCoord_outside (θ := θ) hK5 (.inl h)).2, if_pos h]
    · rw [(zigzagCoord_outside (θ := θ) hK5 (.inr h)).2, if_neg (by linarith)]
    · rw [← (zigzagCoord_outside (θ := θ) hK5 (.inl h)).1,
        (zigzagCoord_outside (θ := θ) hK5 (.inl h)).2, if_pos h]
    · rw [← (zigzagCoord_outside (θ := θ) hK5 (.inr h)).1,
        (zigzagCoord_outside (θ := θ) hK5 (.inr h)).2, if_neg (by linarith)]
  obtain ⟨E, hE, hE', hEp⟩ := coord (isPiecewiseAffine_slantCoord K)
    (strictMono_slantCoord hK0) fun y Z => (ramps y Z).2
  obtain ⟨E₁, hE₁, hE₁', hE₁p⟩ := coord (isPiecewiseAffine_zigzagCoord K θ)
    (strictMono_zigzagCoord hK0 θ) fun y Z => (ramps y Z).1
  set Q := (E.trans P).trans E₁.symm with hQ
  have hEQ : ∀ p, E₁ (Q p) = P (E p) := fun p => E₁.apply_symm_apply _
  refine ⟨Q, hE₁'.comp (hP.comp hE), hE'.comp (hP'.comp hE₁), fun p hp => ?_, fun p hp => ?_,
    fun y hy z z' hzz haff => ?_⟩
  · apply E₁.injective
    rw [hEQ, hE₁p, hEp]
    rcases hp with hp | hp
    · have hp' : p.1 ≤ 0 ∨ 1 ≤ p.1 := by
        rwa [mem_Ioo, not_and_or, not_lt, not_lt] at hp
      obtain ⟨e, e'⟩ := zigzagCoord_outside (θ := θ) (Z := c p.2) hK5 hp'
      rw [← e]
      refine hfix _ (.inl ?_)
      rw [e', mem_Ioo]
      rcases hp' with h | h
      · rw [if_pos h]; intro h'; nlinarith [h'.1]
      · rw [if_neg (by linarith)]; intro h'; nlinarith [h'.2]
    · have hZ : c p.2 ≤ 0 ∨ 7 / 2 ≤ c p.2 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hp
        simp only [hc]
        exact hp.imp (fun h => by linarith) fun h => by linarith
      have e : slantCoord K (p.1, c p.2) = zigzagCoord K θ (p.1, c p.2) := by
        have hmem : max 0 (min 1 p.1) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        simp only [slantCoord, zigzagCoord]
        rcases hZ with h | h
        · rw [zigzagShift_bottom hmem hθ₀ h, max_eq_left ((min_le_right _ _).trans h), mul_zero,
            sub_zero]
        · rw [zigzagShift_top hmem hθ₀ (by linarith) h, min_eq_left h,
            max_eq_right (by norm_num)]
          ring_nf
      rw [e]
      refine hfix _ (.inr ?_)
      rw [hw, mem_Ioo]
      rintro ⟨h1, h2⟩
      rcases hZ with h | h <;> linarith
  · have hQp := hEQ p
    rw [hE₁p] at hQp
    have hX := congrArg Prod.fst hQp
    have hZ : c (Q p).2 = (P (E p)).2 := congrArg Prod.snd hQp
    simp only at hX
    rw [squareLevel, show 5 * (Q p).2 - 3 / 4 = (P (E p)).2 from hZ]
    rw [hZ] at hX
    rw [hX, hEp]
    by_cases hb : c p.2 ∈ Icc (0 : ℝ) (7 / 2)
    · have hz : (P (slantCoord K (p.1, c p.2), c p.2)).2 ∈ Icc 0 (7 / 2) := by
        by_contra hn
        have hfixed := hfix (P (slantCoord K (p.1, c p.2), c p.2))
          (.inr fun h => hn (Ioo_subset_Icc_self (hw ▸ h)))
        rw [P.injective hfixed] at hn
        exact hn hb
      rw [min_eq_right hz.2, max_eq_right hz.1]
      refine (hlev (slantCoord K (p.1, c p.2), c p.2) (hw.symm ▸ hb)).trans ?_
      show marginClamp θ _ = _
      rw [hσ]
      have := marginClamp_slant hη hηθ hθ (Z := c p.2) hp
      rwa [min_eq_right hb.2, max_eq_right hb.1] at this
    · rw [hfix _ (.inr fun h => hb (Ioo_subset_Icc_self (hw ▸ h)))]
      simp only
      rw [← marginClamp_slant hη hηθ hθ (Z := c p.2) hp, ← hK]
      rw [mem_Icc, not_and_or, not_le, not_le] at hb
      rcases hb with h | h
      · rw [max_eq_left ((min_le_right _ _).trans h.le)]
        have eL : zigzagLevel (3 / 2) 0 = 0 := by norm_num [zigzagLevel]
        generalize slantCoord K (p.1, c p.2) = Y
        have hu : min Y (0 - |Y - 1|) ≤ 0 := (min_le_right _ _).trans (by simp)
        simp only [marginClamp, zigzagHeight, eL, mul_zero, add_zero]
        generalize min Y (0 - |Y - 1|) = u at hu ⊢
        grind
      · rw [min_eq_left h.le, max_eq_right (by norm_num)]
        have eL : zigzagLevel (3 / 2) (7 / 2) = 2 := by norm_num [zigzagLevel]
        generalize slantCoord K (p.1, c p.2) = Y
        simp only [marginClamp, zigzagHeight, eL]
        rcases le_or_gt Y 1 with hY | hY
        · rw [abs_of_nonpos (sub_nonpos.2 hY)]; grind
        · rw [abs_of_pos (sub_pos.2 hY)]; grind
  · set line : ℝ → ℝ × ℝ := fun s => (y + 2 - 4 / 7 * max 0 (min (7 / 2) s), s) with hline
    have hline' : ∀ s, E (y, s) = line (c s) := fun s => by
      rw [hEp]
      refine Prod.ext ?_ rfl
      have hs : 4 / 7 * max 0 (min (7 / 2) (c s)) ∈ Icc (0 : ℝ) 2 :=
        ⟨by positivity, by
          linarith [max_le (by norm_num : (0 : ℝ) ≤ 7 / 2) (min_le_left (7 / 2) (c s))]⟩
      have h4 : ∀ u, η ≤ u → 4 ≤ K * u := fun u hu => by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
      exact legRamp_of_mem (h4 y (by linarith [hy.1])) (h4 _ (by linarith [hy.2]))
        (by linarith [hs.2, hy.1]) (by linarith [hs.1, hy.2])
    have hsnd : ∀ s, (P (line (c s))).2 = c (Q (y, s)).2 := fun s => by
      rw [← hline', ← hEQ, hE₁p]
    obtain ⟨k1, k2, k3, k4⟩ := zigzag_direction_line hθ₀ (by norm_num) hfix hlev hdir hy
      (z := c z) (z' := c z') (hcm hzz) (line := line) (fun s => by rw [hσ, hw])
      fun t ht => by
        have e : (1 - t) * c z + t * c z' = c ((1 - t) * z + t * z') := by simp only [hc]; ring
        rw [e, hsnd, hsnd, hsnd, haff t ht]
        simp only [hc]
        ring
    have e : (c z + c z') / 2 = c ((z + z') / 2) := by simp only [hc]; ring
    rw [e] at k2 k3 k4
    rw [hsnd, hsnd] at k1 k2
    refine ⟨_, rfl, ?_⟩
    have hX : zigzagCoord K θ ((Q (y, (z + z') / 2)).1, c (Q (y, (z + z') / 2)).2) =
        (P (line (c ((z + z') / 2)))).1 := by
      rw [← hline', ← hEQ, hE₁p]
    simp only [hc] at hX k1 k2 k3 k4
    rw [hX]
    exact ⟨k3, k4, fun h => k1 (by rw [h]),
      Iff.trans ⟨fun h => by linarith, fun h => by linarith⟩ k2⟩

variable {L : Fin 4 → Type u} {draw : ℝ → ℝ → Mark L} {θ η : ℝ} (hη : 0 < η) (hηθ : 3 * η ≤ θ)
  (hθ : θ ≤ 1 / 4) (hclamp : ∀ x v, draw x (marginClamp θ v) = draw x v)
  (hfin : {p : ℝ × ℝ | (draw p.1 p.2).stratum.1 = 1 ∧ p.2 ∈ Icc θ (1 - θ)}.Finite)
  (hedge : ∀ x, (draw x θ).stratum.1 ≠ 1 ∧ (draw x (1 - θ)).stratum.1 ≠ 1)
include hη hηθ hθ hclamp hfin hedge

/-- A prism fixed outside the square keeps the marks of the straight picture in that of a
zigzag. -/
theorem exists_keepsMarks_zigzag :
    ∃ Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → Q p = p) ∧
      KeepsMarks (planePrism Q) {q | (q 1, q 2) ∈ {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1}}
        (levelMark draw (fun p => p.1) univ)
        (levelMark draw (squareLevel (4 / η) θ)
          {p | zigzagCoord (4 / η) θ (p.1, 5 * p.2 - 3 / 4) ∉ Ioo 1 2}) := by
  obtain ⟨Q, hQ, hQ', hfix, hlev, hdir⟩ := exists_zigzag_square hη hηθ hθ
  refine ⟨Q, hfix, keepsMarks_levels (φ := id) hclamp hfin hedge (by linarith) continuous_id
    (injOn_id _) hQ hQ' (M := 1) (fun p hp => hfix p (.inl fun h => absurd h.2 hp.not_gt)) hlev
    fun y hy z z' hzz _ haff => ?_⟩
  obtain ⟨X, rfl, -, -, hne, hiff⟩ := hdir y hy z z' hzz haff
  exact ⟨hne, by simpa using hiff⟩

/-- A prism fixed outside the square keeps the marks of the mirrored straight picture in that of a
mirrored zigzag. -/
theorem exists_keepsMarks_mirrorZigzag :
    ∃ Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → Q p = p) ∧
      KeepsMarks (planePrism Q) {q | (q 1, q 2) ∈ {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1}}
        (levelMark draw (fun p => 1 - p.1) ∅)
        (levelMark draw (fun p => squareLevel (4 / η) θ (1 - p.1, p.2))
          {p | zigzagCoord (4 / η) θ (1 - p.1, 5 * p.2 - 3 / 4) ∈ Icc 1 2}) := by
  obtain ⟨Q, hQ, hQ', hfix, hlev, hdir⟩ := exists_zigzag_square hη hηθ hθ
  let m : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => (1 - p.1, p.2)
      invFun := fun p => (1 - p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hm : IsPiecewiseAffine m :=
    ((IsPiecewiseAffine.const (1 : ℝ)).sub IsPiecewiseAffine.fst).prodMk IsPiecewiseAffine.snd
  have hfix' : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → ((m.trans Q).trans m) p = p := by
    intro p hp
    show m (Q (m p)) = p
    rw [hfix (m p) (hp.imp (fun h h' => h ⟨?_, ?_⟩) id)]
    · exact m.left_inv p
    · linarith [show (m p).1 = 1 - p.1 from rfl, h'.2]
    · linarith [show (m p).1 = 1 - p.1 from rfl, h'.1]
  refine ⟨(m.trans Q).trans m, hfix',
    keepsMarks_levels (φ := fun y => 1 - y) (Q := (m.trans Q).trans m) hclamp hfin hedge
    (by linarith) (by fun_prop) (fun a _ b _ h => by simpa using h) (hm.comp (hQ.comp hm))
    (hm.comp (hQ'.comp hm)) (M := 1)
    (fun p hp => hfix' p (.inl fun h => absurd h.2 hp.not_gt)) (fun p hp => ?_)
    fun y hy z z' hzz _ haff => ?_⟩
  · show marginClamp θ (squareLevel (4 / η) θ (1 - (1 - (Q (1 - p.1, p.2)).1), _)) =
      marginClamp θ (1 - p.1)
    rw [sub_sub_cancel]
    exact hlev (1 - p.1, p.2) ⟨by linarith [hp.2], by linarith [hp.1]⟩
  · obtain ⟨X, hX, h1, h2, hne, hiff⟩ := hdir (1 - y) hy z z' hzz haff
    refine ⟨hne, hiff.trans ?_⟩
    simp only [mem_empty_iff_false, false_iff, mem_ofPred_eq]
    show X ∉ Ioo 1 2 ↔ zigzagCoord (4 / η) θ
      (1 - (1 - (Q (1 - y, (z + z') / 2)).1), 5 * (Q (1 - y, (z + z') / 2)).2 - 3 / 4) ∉ Icc 1 2
    rw [sub_sub_cancel, ← hX]
    exact ⟨fun h h' => h ⟨h'.1.lt_of_ne' h1, h'.2.lt_of_ne h2⟩,
      fun h h' => h (Ioo_subset_Icc_self h')⟩

end DefectTQFT

end

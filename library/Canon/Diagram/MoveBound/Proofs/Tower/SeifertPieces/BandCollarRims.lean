/-
The collars of two surfaces of numbers correspond on the frontiers.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCollar
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandStages
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandClassMap
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Collars at the rims

On an edge in the frontier with a turn of size at most one there is one point of the numbers at
most, and its side points along the turn.  So labels that carry turns to turns carry points to
points and sides to sides, and as the collar depends on the faces alone the map of the frontiers
carries one collar to the other.

## Main results

* `LowDimensionalTopology.Tower.iUnion_placeMap_eq_space_of_perm`: the space of permuted corner labels.
* `LowDimensionalTopology.Tower.map_bandCollar`: **the collars correspond at the rims**.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy LowDimensionalTopology.Tower.LevelSlab Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ τ' : Type} {x : τ × Fin 10 → ℕ} {ν : τ × Fin 7 × ℕ → Bool}
  {x' : τ' × Fin 10 → ℕ} {t : τ} {u : τ'}

/-- Nearness to discs depends on the gaps of the edges at the point alone. -/
theorem mem_flatBand_of_gaps (hx : IsDiscNumbers x) (hx' : IsDiscNumbers x') {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) (f : Equiv.Perm (Fin 4))
    {v v' : stdSimplex ℝ (Fin 4)} (hv' : (v' : Fin 4 → ℝ) = (v : Fin 4 → ℝ) ∘ f.symm)
    (hzero : ∃ a, (v : Fin 4 → ℝ) a = 0)
    (hgaps : ∀ b c, b ≠ c → (v : Fin 4 → ℝ) b ≠ 0 → (v : Fin 4 → ℝ) c ≠ 0 →
      edgeGaps x' u (f b) (f c) = edgeGaps x t b c) (h : v ∈ flatBand x t R) :
    v' ∈ flatBand x' u R := by
  classical
  let y : (τ ⊕ τ') × Fin 10 → ℕ := fun q =>
    Sum.elim (fun t => x (t, q.2)) (fun u => x' (u, q.2)) q.1
  have hy : IsDiscNumbers y := by
    refine ⟨?_, ?_⟩
    · rintro (t | u)
      exacts [hx.compatible t, hx'.compatible u]
    · rintro (t | u) k hk
      exacts [hx.octagon t k hk, hx'.octagon u k hk]
  have hval : ∀ b, (v' : Fin 4 → ℝ) (f b) = (v : Fin 4 → ℝ) b := fun b => by rw [hv']; simp
  obtain ⟨a, ha⟩ := hzero
  by_cases h1 : ∀ b, b ≠ a → (v : Fin 4 → ℝ) b ≠ 0
  · refine (hy.mem_flatBand_transfer (t := Sum.inl t) (u := Sum.inr u) hneg hsmall f ha hval
      fun b c hb hc => ?_).2 h
    show edgeGaps x' u (f b) (f c) = edgeGaps x t b c
    rcases eq_or_ne b c with rfl | hbc
    · rw [edgeGaps_self, edgeGaps_self]
    · exact hgaps b c hbc (h1 b hb) (h1 c hc)
  push Not at h1
  obtain ⟨a₂, ha₂, ha₂0⟩ := h1
  obtain ⟨b, c, hbc, hrest⟩ := (by decide : ∀ a a₂ : Fin 4, a₂ ≠ a →
    ∃ b c, b ≠ c ∧ ∀ d, d ≠ b → d ≠ c → d = a ∨ d = a₂) a a₂ ha₂
  have hoff : ∀ d, d ≠ b → d ≠ c → (v : Fin 4 → ℝ) d = 0 := fun d h1 h2 => by
    rcases hrest d h1 h2 with rfl | rfl <;> assumption
  have hvertex : ∀ b, ¬ ∀ d, d ≠ b → (v : Fin 4 → ℝ) d = 0 := fun b hb =>
    hx.notMem_flatBand_vertex hneg hsmall hb h
  have hb : (v : Fin 4 → ℝ) b ≠ 0 := fun h0 => hvertex c fun d hd =>
    if hdb : d = b then hdb ▸ h0 else hoff d hdb hd
  have hc : (v : Fin 4 → ℝ) c ≠ 0 := fun h0 => hvertex b fun d hd =>
    if hdc : d = c then hdc ▸ h0 else hoff d hd hdc
  rw [hx.mem_flatBand_iff_edge hneg hsmall hbc hoff] at h
  rw [hx'.mem_flatBand_iff_edge hneg hsmall (f.injective.ne hbc) fun d h1 h2 => ?_,
    hgaps b c hbc hb hc, hval]
  · exact h
  · obtain ⟨e, rfl⟩ := f.surjective d
    rw [hval, hoff e (fun h => h1 (h ▸ rfl)) fun h => h2 (h ▸ rfl)]

/-- The signs of the sides as numbers. -/
abbrev sideNumber (ν : τ × Fin 7 × ℕ → Bool) (t : τ) (k : Fin 7) (j : ℕ) : ℝ :=
  if ν (t, k, j) then -1 else 1

/-- The signed count backwards. -/
theorem signedDiscs_swap (s : τ → Fin 7 → ℕ → ℝ) (a b : Fin 4) :
    signedDiscs x s t b a = -signedDiscs x s t a b := by
  simp only [signedDiscs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- The middle point of an edge that a slot crosses. -/
theorem exists_edge_zero (hx : IsDiscNumbers x) (p : BandSlot x) {a b : Fin 4}
    (ha : slotHeight ν p a < 0) (hb : 0 < slotHeight ν p b) :
    ∃ v : stdSimplex ℝ (Fin 4), (∀ c, c ≠ a → c ≠ b → (v : Fin 4 → ℝ) c = 0) ∧
      height (slotHeight ν p) v = 0 ∧ 2 ≤ edgeGaps x p.1 a b ∧
      (edgeGaps x p.1 a b ≤ 2 → (v : Fin 4 → ℝ) b * edgeGaps x p.1 a b = 1) := by
  have hab : a ≠ b := by rintro rfl; linarith
  set h := slotHeight ν p
  have hd : 0 < h b - h a := by linarith
  let v : stdSimplex ℝ (Fin 4) := ⟨edgePoint a b (-h a / (h b - h a)), edgePoint_mem hab
    (div_nonneg (by linarith) hd.le) ((div_le_one hd).2 (by linarith))⟩
  have hv : ∀ c, c ≠ a → c ≠ b → (v : Fin 4 → ℝ) c = 0 := (edgePoint_apply hab _).2.2
  have h0 : height h v = 0 := by
    show height h (edgePoint a b _) = 0
    rw [height_apply, sum_edgePoint_mul]
    field_simp
    ring
  have hmem : v ∈ flatBand x p.1 {s | |s| ∈ ({0} : Set ℝ)} :=
    (mem_flatBand_iff_slot (ν := ν)).2 ⟨p.2.1, p.2.2, abs_eq_zero.2 h0⟩
  obtain ⟨i, hi, hval⟩ := (hx.mem_flatBand_iff_edge (fun r hr => by simpa using hr)
    (fun r hr => by rw [show |r| = 0 from hr]; norm_num) hab hv).1 hmem
  refine ⟨v, hv, h0, by omega, fun h2 => ?_⟩
  obtain rfl : i = 0 := by omega
  rw [mem_ofPred_eq, mem_singleton_iff, abs_eq_zero] at hval
  push_cast at hval
  linarith

/-- A disc crosses an edge up or down as the height does. -/
theorem sideNumber_mul_eq (hx : IsDiscNumbers x) (p : BandSlot x) (a b : Fin 4) :
    sideNumber ν p.1 p.2.1 p.2.2 * ((if b ∈ separatedCorners p.2.1 then 0 else 1) -
        if a ∈ separatedCorners p.2.1 then 0 else 1) =
      (if slotHeight ν p a < 0 then 1 else 0) - if slotHeight ν p b < 0 then 1 else 0 := by
  have ha := slotHeight_neg_iff (ν := ν) hx p a
  have hb := slotHeight_neg_iff (ν := ν) hx p b
  by_cases h1 : a ∈ separatedCorners p.2.1 <;> by_cases h2 : b ∈ separatedCorners p.2.1 <;>
    cases hν : ν (p.1, p.2.1, p.2.2) <;> simp [sideNumber, hν, h1, h2] at ha hb ⊢ <;>
    simp [ha, hb, not_lt.2]

/-- A disc that alone crosses an edge upwards gives it the count one. -/
theorem signedDiscs_eq_one (hx : IsDiscNumbers x) (p : BandSlot x) {a b : Fin 4}
    (ha : slotHeight ν p a < 0) (hb : 0 < slotHeight ν p b) (hg : edgeGaps x p.1 a b ≤ 2) :
    signedDiscs x (sideNumber ν) p.1 a b = 1 := by
  have hab : a ≠ b := by rintro rfl; linarith
  obtain ⟨t, k, j⟩ := p
  obtain ⟨v, hv, hv0, -, hvb⟩ := exists_edge_zero hx _ ha hb
  have hterm : ∀ (k' : Fin 7) (j' : Fin (x (t, k'.castLE (by norm_num)))),
      sideNumber ν t k' j' * ((if b ∈ separatedCorners k' then 0 else 1) -
          if a ∈ separatedCorners k' then 0 else 1) ≠ 0 →
        (⟨t, k', j'⟩ : BandSlot x) = ⟨t, k, j⟩ := by
    intro k' j' hne
    rw [sideNumber_mul_eq hx (⟨t, k', j'⟩ : BandSlot x)] at hne
    have hone := one_le_abs_slotHeight (ν := ν) hx (⟨t, k', j'⟩ : BandSlot x)
    have hpos : ∀ c, ¬ slotHeight ν (⟨t, k', j'⟩ : BandSlot x) c < 0 →
        0 < slotHeight ν (⟨t, k', j'⟩ : BandSlot x) c := fun c hc => by
      rcases (not_lt.1 hc).eq_or_lt with h | h
      · have := hone c
        rw [← h, abs_zero] at this
        linarith
      · exact h
    have hsum : (v : Fin 4 → ℝ) a + (v : Fin 4 → ℝ) b = 1 := by
      rw [← coord_sum v, ← Finset.sum_pair hab]
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact hv c hc.1 hc.2
    by_cases h1 : slotHeight ν (⟨t, k', j'⟩ : BandSlot x) a < 0 <;>
      by_cases h2 : slotHeight ν (⟨t, k', j'⟩ : BandSlot x) b < 0
    · simp [h1, h2] at hne
    · obtain ⟨w, hw, hw0, -, hwb⟩ := exists_edge_zero hx _ h1 (hpos b h2)
      have e : v = w := by
        have eb : (v : Fin 4 → ℝ) b = (w : Fin 4 → ℝ) b := by
          have := (hvb hg).trans (hwb hg).symm
          exact mul_right_cancel₀ (Nat.cast_ne_zero.2 (show edgeGaps x t a b ≠ 0 by
            intro e; have := hvb hg; rw [show edgeGaps x t a b = 0 from e] at this; simp at this))
            this
        refine Subtype.ext (funext fun c => ?_)
        show (v : Fin 4 → ℝ) c = (w : Fin 4 → ℝ) c
        have hsum' : (w : Fin 4 → ℝ) a + (w : Fin 4 → ℝ) b = 1 := by
          rw [← coord_sum w, ← Finset.sum_pair hab]
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact hw c hc.1 hc.2
        rcases eq_or_ne c a with rfl | hca
        · linarith
        rcases eq_or_ne c b with rfl | hcb
        · exact eb
        · exact (hv c hca hcb).trans (hw c hca hcb).symm
      subst e
      exact slot_eq_of_near hx (v := v) (by rw [hw0]; norm_num) (by rw [hv0]; norm_num)
    · obtain ⟨w, hw, hw0, -, hwb⟩ := exists_edge_zero hx _ h2 (hpos a h1)
      have hg' : edgeGaps x t b a ≤ 2 := edgeGaps_comm t b a ▸ hg
      have e : v = w := by
        have hsum' : (w : Fin 4 → ℝ) a + (w : Fin 4 → ℝ) b = 1 := by
          rw [← coord_sum w, ← Finset.sum_pair hab]
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact hw c hc.2 hc.1
        have h2G : edgeGaps x t a b = 2 := le_antisymm hg
          (exists_edge_zero hx _ ha hb).choose_spec.2.2.1
        have e1 := hvb hg
        have e2 := hwb hg'
        simp only [edgeGaps_comm t b a, h2G, Nat.cast_ofNat] at e1 e2
        refine Subtype.ext (funext fun c => ?_)
        show (v : Fin 4 → ℝ) c = (w : Fin 4 → ℝ) c
        rcases eq_or_ne c a with rfl | hca
        · linarith
        rcases eq_or_ne c b with rfl | hcb
        · linarith
        · exact (hv c hca hcb).trans (hw c hcb hca).symm
      subst e
      exact slot_eq_of_near hx (v := v) (by rw [hw0]; norm_num) (by rw [hv0]; norm_num)
    · simp [h1, h2] at hne
  show ∑ k' : Fin 7, ∑ j' ∈ Finset.range _, _ = (1 : ℝ)
  rw [Finset.sum_eq_single k, Finset.sum_eq_single (j : ℕ)]
  · rw [sideNumber_mul_eq hx (⟨t, k, j⟩ : BandSlot x), if_pos ha, if_neg (not_lt.2 hb.le), sub_zero]
  · intro j' hj' hne
    by_contra h0
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1
      (eq_of_heq (Sigma.mk.inj_iff.1 (hterm k ⟨j', Finset.mem_range.1 hj'⟩ h0)).2)
    exact hne (congrArg Fin.val (eq_of_heq h2))
  · exact fun h => absurd (Finset.mem_range.2 j.isLt) h
  · intro k' _ hne
    refine Finset.sum_eq_zero fun j' hj' => ?_
    by_contra h0
    exact hne (Sigma.mk.inj_iff.1
      (eq_of_heq (Sigma.mk.inj_iff.1 (hterm k' ⟨j', Finset.mem_range.1 hj'⟩ h0)).2)).1
  · exact fun h => absurd (Finset.mem_univ k) h

/-- An edge with a turn of size at most one has as many points as the turn. -/
theorem edgeGaps_eq_of_signedDiscs (hx : IsDiscNumbers x) {a b : Fin 4} (hab : a ≠ b) {z : ℤ}
    (hz : (z : ℝ) = signedDiscs x (sideNumber ν) t a b) (h1 : |z| ≤ 1)
    (hle : (edgeGaps x t a b : ℤ) ≤ |z| + 1) : (edgeGaps x t a b : ℤ) = |z| + 1 := by
  refine le_antisymm hle ?_
  rcases eq_or_ne z 0 with rfl | hz0
  · have : edgeGaps x t a b ≠ 0 := by simp [edgeGaps, hab]
    simp only [abs_zero, zero_add]
    omega
  suffices 2 ≤ edgeGaps x t a b by omega
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show signedDiscs x (sideNumber ν) t a b ≠ 0 by rw [← hz]; exact_mod_cast hz0)
  obtain ⟨j, hj, hkj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  let p : BandSlot x := ⟨t, k, j, Finset.mem_range.1 hj⟩
  rw [sideNumber_mul_eq hx p] at hkj
  have hne : ∀ c, slotHeight ν p c ≠ 0 := fun c h => by
    have := one_le_abs_slotHeight (ν := ν) hx p c
    rw [h, abs_zero] at this
    linarith
  rcases lt_or_gt_of_ne (hne a) with ha | ha <;> rcases lt_or_gt_of_ne (hne b) with hb | hb
  · simp [ha, hb] at hkj
  · exact (exists_edge_zero hx p ha hb).choose_spec.2.2.1
  · rw [edgeGaps_comm]
    exact (exists_edge_zero hx p hb ha).choose_spec.2.2.1
  · simp [not_lt.2 ha.le, not_lt.2 hb.le] at hkj

/-- A whole tetrahedron is not in the frontier. -/
theorem exists_eq_zero_of_frontier {N : ℕ} {V : τ → Fin 4 → Fin N}
    (hV : ∀ t, Injective (V t)) {P : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hP : InjOn P (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)))
    {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsClosed X)
    (hface : ∀ u ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
      ∀ v ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
        (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X)
    {a : Fin 4 → ℝ} (ha : a ∈ stdSimplex ℝ (Fin 4)) (hfr : P (placeMap V t a) ∈ frontier X) :
    ∃ c, a c = 0 := by
  classical
  by_contra! hall
  let L : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := P ∘ₗ placeMap V t
  let q : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun b => L (Pi.single b 1)
  have hL : ∀ w : Fin 4 → ℝ, L w = ∑ b, w b • q b := fun w => by
    conv_lhs => rw [pi_eq_sum_univ' w]
    rw [map_sum]
    simp [q]
  have hind : AffineIndependent ℝ q := by
    refine affineIndependent_iff.2 fun s w hw hwq i hi => ?_
    let w' : Fin 4 → ℝ := fun b => if b ∈ s then w b else 0
    have h0 : ∑ b, w' b = 0 := by simpa [w', Finset.sum_ite_mem] using hw
    have hLw : L w' = 0 := by
      rw [hL]
      simpa [w', ite_smul, Finset.sum_ite_mem] using hwq
    set M := 4 * (∑ b, |w' b| + 1)
    have hM : 0 < M := by positivity
    have hbound : ∀ b, |w' b| / M ≤ 1 / 4 := fun b => by
      rw [div_le_iff₀ hM]
      have := Finset.single_le_sum (fun b _ => abs_nonneg (w' b)) (Finset.mem_univ b)
      simp only [M]
      linarith
    have hmem : ∀ r : ℝ, |r| ≤ 1 / M → (fun b => 1 / 4 + r * w' b) ∈ stdSimplex ℝ (Fin 4) := by
      refine fun r hr => ⟨fun b => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, h0]⟩
      have h1 : |r * w' b| ≤ 1 / 4 := by
        rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) ?_
        rw [one_div, inv_mul_eq_div]
        exact hbound b
      linarith [(abs_le.1 h1).1]
    have e : (fun b => 1 / 4 + 1 / M * w' b) = fun b => 1 / 4 + (0 : ℝ) * w' b := by
      refine placeMap_injective hV t (hP
        (placeMap_mem_space (hmem (1 / M) (by rw [abs_of_pos (by positivity)])) _)
        (placeMap_mem_space (hmem 0 (by rw [abs_zero]; positivity)) _) ?_)
      show L _ = L _
      rw [show (fun b => 1 / 4 + 1 / M * w' b) = (fun b => 1 / 4 + (0 : ℝ) * w' b) + (1 / M) • w' by
        funext b; simp, map_add, map_smul, hLw, smul_zero, add_zero]
    have := congrFun e i
    simpa [w', hi, hM.ne'] using this
  obtain ⟨z, hz⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.2
    (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp))
  have hsub : convexHull ℝ (range q) ⊆ frontier X := by
    rw [show range q = L '' range fun b : Fin 4 => (Pi.single b 1 : Fin 4 → ℝ) from range_comp _ _,
      ← L.image_convexHull, convexHull_range_single]
    rintro _ ⟨w, hw, rfl⟩
    refine hface _ (placeMap_mem_space ha t) _ (placeMap_mem_space hw t) (fun i hi => ?_) hfr
    by_cases hex : ∃ b, V t b = i
    · obtain ⟨b, rfl⟩ := hex
      rw [placeMap_apply_label hV] at hi
      exact absurd hi (hall b)
    · push Not at hex
      exact placeMap_apply_of_notMem _ _ hex
  have := interior_mono hsub hz
  rwa [interior_frontier hX] at this

/-- **The collars correspond at the rims.** -/
theorem map_bandCollar {B : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {d d' : ℕ × List (List ℕ)}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {P' : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {σ : Fin (d.1 + 1) → Fin (d'.1 + 1)}
    {z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ} {z' : Fin (d'.1 + 1) → Fin (d'.1 + 1) → ℤ}
    (hT : IsBandTriangulation B X d P) (hT' : IsBandTriangulation B X' d' P')
    (hσ : IsFrontierRelabelling X g P P' σ) (hg : MapsTo g (frontier X) (frontier X'))
    (habs : ∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X →
      ∀ a b, u a ≠ 0 → u b ≠ 0 → |z a b| ≤ 1)
    (hzz : ∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X →
      ∀ a b, u a ≠ 0 → u b ≠ 0 → z' (σ a) (σ b) = z a b)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {y : Fin (tetraList d).length × Fin 10 → ℕ} {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool}
    {V' : Fin (tetraList d').length → Fin 4 → Fin (d'.1 + 1)}
    {y' : Fin (tetraList d').length × Fin 10 → ℕ}
    {ν' : Fin (tetraList d').length × Fin 7 × ℕ → Bool}
    (hV : ∀ t, ∃ π : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (π a))
    (hV' : ∀ t, ∃ π : Equiv.Perm (Fin 4), ∀ a,
      (V' t a : ℕ) = cornerLabel (tetraList d') (t : Fin (tetraList d').length) (π a))
    (hy : IsLabelledNumbers V y) (hy' : IsLabelledNumbers V' y')
    (hν : IsEdgeSideChoice V y ν) (hν' : IsEdgeSideChoice V' y' ν')
    (hsum : ∀ t a b, (z (V t a) (V t b) : ℝ) = signedDiscs y (sideNumber ν) t a b)
    (hsum' : ∀ t a b, (z' (V' t a) (V' t b) : ℝ) = signedDiscs y' (sideNumber ν') t a b)
    (hgaps : ∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X → ∀ t a b, a ≠ b →
      u (V t a) ≠ 0 → u (V t b) ≠ 0 → (edgeGaps y t a b : ℤ) ≤ |z (V t a) (V t b)| + 1)
    (hgaps' : ∀ u ∈ Manifold3.tetrahedraSpace d', P' u ∈ frontier X' → ∀ t a b, a ≠ b →
      u (V' t a) ≠ 0 → u (V' t b) ≠ 0 → (edgeGaps y' t a b : ℤ) ≤ |z' (V' t a) (V' t b)| + 1)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ P '' placedBand V y {0}) (hwf : w ∈ frontier X)
    {s : ℝ} (hs : s ∈ Icc (-3 : ℝ) 3) :
    g (bandCollar P V y ν (w, s)) = bandCollar P' V' y' ν' (g w, s) := by
  classical
  have hsp := iUnion_placeMap_eq_space_of_perm hT.isList hV
  have hsp' := iUnion_placeMap_eq_space_of_perm hT'.isList hV'
  have hP : InjOn P (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) := hsp ▸ hT.injOn
  have hP' : InjOn P' (⋃ t, placeMap V' t '' stdSimplex ℝ (Fin 4)) := hsp' ▸ hT'.injOn
  have hclosed : IsClosed X := by
    rw [← hT.image_eq, ← hsp]
    exact ((isCompact_iUnion fun t => (isCompact_stdSimplex ℝ (Fin 4)).image
      (placeMap V t).continuous_of_finiteDimensional).image
        P.continuous_of_finiteDimensional).isClosed
  obtain ⟨⟨p, v⟩, hv, hlab⟩ := exists_collarLabel hy (ν := ν)
    (show (w, s) ∈ (P '' placedBand V y {0}) ×ˢ Icc (-3 : ℝ) 3 from ⟨hw, hs⟩)
  have hh := quarter_lt_abs_slotHeight (ν := ν) hy.numbers p
  replace hv : v ∈ slab (slotHeight ν p) := hv
  have hlab₂ : (P (placeMap V p.1 (slabMap (slotHeight ν p) v).1),
      12 * (slabMap (slotHeight ν p) v).2) = (w, s) := by
    simpa only [collarLabel] using hlab
  rw [Prod.mk.injEq] at hlab₂
  obtain ⟨m, hm⟩ : ∃ m, (slabMap (slotHeight ν p) v).1 = m := ⟨_, rfl⟩
  rw [hm] at hlab₂
  have hwm : w = P (placeMap V p.1 m) := hlab₂.1.symm
  have hsm : s = 12 * (slabMap (slotHeight ν p) v).2 := hlab₂.2.symm
  obtain ⟨hm0, -⟩ := (bijOn_slabMap hh).mapsTo hv
  rw [hm] at hm0
  have hvsp := hsp.subset (placeMap_mem_space (V := V) hv.1 p.1)
  have hmsp := hsp.subset (placeMap_mem_space (V := V) hm0.1 p.1)
  have hmf : P (placeMap V p.1 m) ∈ frontier X := hwm ▸ hwf
  have hzero : ∀ c, v c = 0 ↔ m c = 0 := fun c => by
    rw [← hm]
    exact (slabMap_eq_zero_iff hh hv c).symm
  have hvf : P (placeMap V p.1 v) ∈ frontier X := hT.frontier_face _ hmsp _ hvsp (fun i hi => by
    by_cases hex : ∃ b, V p.1 b = i
    · obtain ⟨b, rfl⟩ := hex
      rw [placeMap_apply_label hy.label_injective] at hi ⊢
      exact (hzero b).2 hi
    · push Not at hex
      exact placeMap_apply_of_notMem _ _ hex) hmf
  -- the relabelled middle point
  have hpush : ∀ u : Fin (d.1 + 1) → ℝ, (∑ i, u i • Pi.single (σ i) (1 : ℝ)) =
      Fintype.linearCombination ℝ (fun i => (Pi.single (σ i) 1 : Fin (d'.1 + 1) → ℝ)) u :=
    fun u => (Fintype.linearCombination_apply ℝ _ u).symm
  obtain ⟨hinj, hmem, hgm⟩ := hσ _ hmsp hmf
  rw [hpush] at hmem hgm
  obtain ⟨u, b, hb, hub⟩ := mem_iUnion.1 (hsp'.superset hmem)
  obtain ⟨f, hbf, hlabels, hpl⟩ := exists_perm_of_place hy.label_injective hy'.label_injective σ
    hinj (t := p.1) (u := u) (a := m) (b := b) hub.symm
  subst hbf
  have hbfr : P' (placeMap V' u (m ∘ f.symm)) ∈ frontier X' := by
    rw [hub, hgm]
    exact hg hmf
  -- one count on common edges
  have hedge : ∀ a c, a ≠ c → m a ≠ 0 → m c ≠ 0 →
      z' (V' u (f a)) (V' u (f c)) = z (V p.1 a) (V p.1 c) ∧
      (edgeGaps y p.1 a c : ℤ) = |z (V p.1 a) (V p.1 c)| + 1 ∧
      (edgeGaps y' u (f a) (f c) : ℤ) = |z (V p.1 a) (V p.1 c)| + 1 ∧
      |z (V p.1 a) (V p.1 c)| ≤ 1 := by
    intro a c hac ha hc
    have hua : ∀ a, m a ≠ 0 → placeMap V p.1 m (V p.1 a) ≠ 0 := fun a ha => by
      rwa [placeMap_apply_label hy.label_injective]
    have hub' : ∀ a, m a ≠ 0 → placeMap V' u (m ∘ f.symm) (V' u (f a)) ≠ 0 := fun a ha => by
      rw [placeMap_apply_label hy'.label_injective]
      simpa using ha
    have e : z' (V' u (f a)) (V' u (f c)) = z (V p.1 a) (V p.1 c) := by
      rw [hlabels a ha, hlabels c hc]
      exact hzz _ hmsp hmf _ _ (hua a ha) (hua c hc)
    have h1 := habs _ hmsp hmf _ _ (hua a ha) (hua c hc)
    refine ⟨e, edgeGaps_eq_of_signedDiscs hy.numbers hac (hsum _ _ _) h1
      (hgaps _ hmsp hmf _ _ _ hac (hua a ha) (hua c hc)), ?_, h1⟩
    rw [← e]
    exact edgeGaps_eq_of_signedDiscs hy'.numbers (f.injective.ne hac) (hsum' _ _ _) (e ▸ h1)
      (hgaps' _ (hub ▸ hmem) hbfr _ _ _ (f.injective.ne hac) (hub' a ha) (hub' c hc))
  obtain ⟨e₀, he₀⟩ := exists_eq_zero_of_frontier hy.label_injective hP hclosed
    (hsp ▸ hT.frontier_face) hm0.1 hmf
  have htrans : ∀ a a' : stdSimplex ℝ (Fin 4), (∀ c, m c = 0 → (a : Fin 4 → ℝ) c = 0) →
      (a' : Fin 4 → ℝ) = (a : Fin 4 → ℝ) ∘ f.symm → ∀ r : ℝ, |r| < 1 / 2 →
      a ∈ flatBand y p.1 {s | |s| ∈ ({|r|} : Set ℝ)} →
        a' ∈ flatBand y' u {s | |s| ∈ ({|r|} : Set ℝ)} := fun a a' ha ha' r hr =>
    mem_flatBand_of_gaps hy.numbers hy'.numbers (fun s hs => by simpa using hs)
      (fun s hs => by rw [mem_ofPred_eq, mem_singleton_iff] at hs; rwa [hs]) f ha' ⟨e₀, ha e₀ he₀⟩
      fun b c hbc hb hc => by
        obtain ⟨-, e1, e2, -⟩ := hedge b c hbc (fun h => hb (ha b h)) (fun h => hc (ha c h))
        omega
  -- the slot of the relabelled point
  have hb0 : (⟨m ∘ f.symm, hb⟩ : stdSimplex ℝ (Fin 4)) ∈
      flatBand y' u {s | |s| ∈ ({|(0 : ℝ)|} : Set ℝ)} :=
    htrans ⟨m, hm0.1⟩ _ (fun c hc => hc) rfl 0 (by norm_num)
      ((mem_flatBand_iff_slot (ν := ν)).2 ⟨p.2.1, p.2.2, by
        show |height (slotHeight ν p) m| ∈ ({|(0 : ℝ)|} : Set ℝ)
        rw [hm0.2]; rfl⟩)
  obtain ⟨k', j', hq0⟩ := (mem_flatBand_iff_slot (ν := ν')).1 hb0
  rw [abs_zero, mem_singleton_iff, abs_eq_zero] at hq0
  set q : BandSlot y' := ⟨u, k', j'⟩
  have hq : m ∘ f.symm ∈ middle (slotHeight ν' q) := ⟨hb, hq0⟩
  have hmatch : IsSlotMatch ν ν' V V'
      (Fintype.linearCombination ℝ fun i => (Pi.single (σ i) 1 : Fin (d'.1 + 1) → ℝ))
      p q m (m ∘ f.symm) := by
    refine ⟨f, rfl, slotHeight_eq_of_meet hy.numbers hy'.numbers f (middle_subset_slab _ hm0)
      (middle_subset_slab _ hq) htrans fun a ha hcard hap haq i hi => ?_, hpl⟩
    -- the other end of the edge
    set h := slotHeight ν p
    set h' := slotHeight ν' q
    have hne : ∀ c, h c ≠ 0 ∧ h' (f c) ≠ 0 := fun c => by
      have h1 := one_le_abs_slotHeight (ν := ν) hy.numbers p c
      have h2 := one_le_abs_slotHeight (ν := ν') hy'.numbers q (f c)
      constructor <;> intro h0 <;> simp only [h, h'] at h0
      · rw [h0, abs_zero] at h1; linarith
      · rw [h0, abs_zero] at h2; linarith
    obtain ⟨c, hci, hc⟩ : ∃ c, c ≠ i ∧ (a : Fin 4 → ℝ) c ≠ 0 := by
      by_contra! hno
      rw [height_apply, Finset.sum_eq_single i (fun c _ hci => by simp [hno c hci]) (by simp),
        mul_eq_zero] at hap
      exact hap.elim hi (hne i).1
    have hrest : ∀ e, e ≠ i → e ≠ c → (a : Fin 4 → ℝ) e = 0 := fun e hei hec => by
      by_contra h0
      have : ({i, c, e} : Finset (Fin 4)).card ≤ 2 := (Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl <;> assumption).trans hcard
      rw [Finset.card_insert_of_notMem (by simp [hci.symm, Ne.symm hei]),
        Finset.card_pair (Ne.symm hec)] at this
      omega
    have htwo : ∀ k : Fin 4 → ℝ, ∑ e, (a : Fin 4 → ℝ) e * k e =
        (a : Fin 4 → ℝ) i * k i + (a : Fin 4 → ℝ) c * k c := fun k => by
      rw [← Finset.sum_pair (f := fun e => (a : Fin 4 → ℝ) e * k e) hci.symm]
      refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [hrest e he.1 he.2]
    rw [height_apply, htwo] at hap
    rw [height_apply, ← Equiv.sum_comp f] at haq
    simp only [comp_apply, Equiv.symm_apply_apply] at haq
    rw [htwo] at haq
    have hpi : 0 < (a : Fin 4 → ℝ) i := (a.2.1 i).lt_of_ne' hi
    have hpc : 0 < (a : Fin 4 → ℝ) c := (a.2.1 c).lt_of_ne' hc
    have hopp : ∀ {A A' : ℝ}, A ≠ 0 → (a : Fin 4 → ℝ) i * A + (a : Fin 4 → ℝ) c * A' = 0 →
        (A < 0 → 0 < A') ∧ (0 < A → A' < 0) := fun _ h0 =>
      ⟨fun hA => by nlinarith, fun hA => by nlinarith⟩
    have hmi : m i ≠ 0 := fun h0 => hi (ha i h0)
    have hmc : m c ≠ 0 := fun h0 => hc (ha c h0)
    obtain ⟨e1, g1, g2, gle⟩ := hedge i c hci.symm hmi hmc
    have hgle : edgeGaps y p.1 i c ≤ 2 := by omega
    have hgle' : edgeGaps y' u (f i) (f c) ≤ 2 := by omega
    have hup : h i < 0 → z (V p.1 i) (V p.1 c) = 1 := fun hlt => by
      exact_mod_cast (hsum p.1 i c).trans
        (signedDiscs_eq_one hy.numbers p hlt ((hopp (hne i).1 hap).1 hlt) hgle)
    have hdown : 0 < h i → z (V p.1 i) (V p.1 c) = -1 := fun hlt => by
      have := signedDiscs_eq_one hy.numbers p ((hopp (hne i).1 hap).2 hlt) hlt
        (edgeGaps_comm p.1 c i ▸ hgle)
      rw [signedDiscs_swap, ← hsum] at this
      have : ((z (V p.1 i) (V p.1 c) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hup' : h' (f i) < 0 → z (V p.1 i) (V p.1 c) = 1 := fun hlt => by
      rw [← e1]
      exact_mod_cast (hsum' u (f i) (f c)).trans
        (signedDiscs_eq_one hy'.numbers q hlt ((hopp (hne i).2 haq).1 hlt) hgle')
    have hdown' : 0 < h' (f i) → z (V p.1 i) (V p.1 c) = -1 := fun hlt => by
      have := signedDiscs_eq_one hy'.numbers q ((hopp (hne i).2 haq).2 hlt) hlt
        (edgeGaps_comm u (f c) (f i) ▸ hgle')
      rw [signedDiscs_swap, ← hsum', e1] at this
      have : ((z (V p.1 i) (V p.1 c) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    constructor <;> intro hlt
    · exact (lt_or_gt_of_ne (hne i).2).resolve_right fun h0 => by
        have := hup hlt; have := hdown' h0; omega
    · exact (lt_or_gt_of_ne (hne i).1).resolve_right fun h0 => by
        have := hup' hlt; have := hdown h0; omega
  obtain ⟨v', hv', hve⟩ := (bijOn_slabMap (quarter_lt_abs_slotHeight hy'.numbers q)).surjOn
    (show (m ∘ f.symm, s / 12) ∈ middle (slotHeight ν' q) ×ˢ Icc (-(1 / 4)) (1 / 4) from
      ⟨hq, by linarith [hs.1], by linarith [hs.2]⟩)
  have hlift := hmatch.lift hy.numbers hy'.numbers hv hv' hm (congrArg Prod.fst hve)
    (by rw [congrArg Prod.snd hve, hsm]; ring)
  have hlab' : collarLabel P' V' ν' (q, v') = (g w, s) := by
    rw [collarLabel, hve, hwm, ← hgm, ← hub]
    exact Prod.ext rfl (by ring)
  obtain ⟨-, -, hgv⟩ := hσ _ hvsp hvf
  rw [← hlab', bandCollar_label hy' hν' hP' (r := (q, v')) hv', ← hlab,
    bandCollar_label hy hν hP (r := (p, v)) hv, ← hgv, hpush, hlift]

end LowDimensionalTopology.Tower

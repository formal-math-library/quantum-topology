/-
Smooth arcs for the plane pieces at a point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BentArcs
import Canon.Bridge.Proofs.GilmerMasbaum.SectorRelation
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Realisation
import Canon.Skein.CableCentre

/-!
# Smooth arcs at a point

The lines of a cable are joined to the legs of a petal by smooth arcs for every matching, below
the hole and above it.  A matching of the lines with themselves other than the straight one begins
with a cap between two neighbours: it is drawn alone in the column of the two lines, beside
straight lines, under smooth arcs of the rest.

## Main definitions

* `Canon.BHMVPlanar.stickColumn`: the column of two neighbouring lines of a cable.

## Main results

* `Canon.BHMVPlanar.exists_lowerArcs`, `Canon.BHMVPlanar.exists_upperArcs`
* `Canon.BHMVPlanar.exists_stickArcs`
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize capAt)
open Canon.Skein (IsPlanarTangle IsArcSystem graphPiece)

namespace Canon.BHMVPlanar

/-- The ends of the petals round the hole lie over the window. -/
theorem abs_petalRow_sub_lt (a : Fin 1 → ℕ) (r : Fin (petalSize a)) :
    |petalRow a r - 3| < 6 / 5 := by
  obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
  rw [petalRow_place]
  have h := (petalSide_bounds (a := a) (ε := 0) (by norm_num)
    (petalSide_spec (a := a) (ε := 0) (by norm_num) s i).2.2.1).1
  simpa [petalCentre, Subsingleton.elim j 0] using h

/-- The lines of a cable over the window, from left to right. -/
theorem strictMono_line_and_abs_lt {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2)) (c : ℕ) :
    StrictMono (fun r => 3 + lam * _root_.Skein.cableCentre c r) ∧
      ∀ r, |3 + lam * _root_.Skein.cableCentre c r - 3| < 3 / 2 := by
  refine ⟨fun r r' h => ?_, fun r => ?_⟩
  · have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
    have hr : (r : ℝ) < r' := Nat.cast_lt.2 h
    simp only [_root_.Skein.cableCentre]
    gcongr
    exact hlam.1
  · have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
    have hr : (r : ℝ) + 1 ≤ c := by exact_mod_cast r.isLt
    have h0 : 0 < (2 * (r : ℝ) + 1) / c := by positivity
    have h2 : (2 * (r : ℝ) + 1) / c < 2 := by rw [div_lt_iff₀ hc]; linarith
    simp only [_root_.Skein.cableCentre, add_sub_cancel_left, abs_lt]
    constructor <;> nlinarith [hlam.1, hlam.2]

variable {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2))
include hlam

/-- **Arcs below the hole** from the lines to the legs of the petals. -/
theorem exists_lowerArcs (e c : ℕ) (P : PlanarMatching c (petalSize ![e])) :
    ∃ γ, IsArcSystem (fun r => 3 + lam * _root_.Skein.cableCentre c r) (petalRow ![e]) (-2)
      (-(4 / 5)) 3 (3 / 2) P γ :=
  Skein.exists_isArcSystem (strictMono_line_and_abs_lt hlam c).1 (strictMono_petalRow _)
    (by norm_num) (by norm_num) (strictMono_line_and_abs_lt hlam c).2
    (fun j => (abs_petalRow_sub_lt _ j).trans (by norm_num)) P

/-- **Arcs above the hole** from the legs of the petals to the lines. -/
theorem exists_upperArcs (e c : ℕ) (R : PlanarMatching (petalSize ![e]) c) :
    ∃ γ, IsArcSystem (petalRow ![e]) (fun r => 3 + lam * _root_.Skein.cableCentre c r)
      (netHeight 1 + 4 / 5) 9 3 (3 / 2) R γ :=
  Skein.exists_isArcSystem (strictMono_petalRow _) (strictMono_line_and_abs_lt hlam c).1
    (by norm_num [netHeight]) (by norm_num) (fun j => (abs_petalRow_sub_lt _ j).trans (by norm_num))
    (strictMono_line_and_abs_lt hlam c).2 R

omit hlam in
/-- The column of the two neighbouring lines `k`, `k + 1` of a cable of `n + 2` in the strip. -/
def stickColumn (lam : ℝ) {n : ℕ} (k : Fin (n + 1)) : Set ℝ :=
  Icc (lam * _root_.Skein.cableStrand (n + 2) k.castSucc (-1) / 2)
    (lam * _root_.Skein.cableStrand (n + 2) k.succ 1 / 2)

omit hlam in
/-- The share of the two neighbouring lines `k`, `k + 1` in the strip, round their column. -/
def stickShare (lam : ℝ) {n : ℕ} (k : Fin (n + 1)) : Set ℝ :=
  Icc (lam * _root_.Skein.cableStrand (n + 2) k.castSucc (-2) / 2)
    (lam * _root_.Skein.cableStrand (n + 2) k.succ 2 / 2)

omit hlam in
/-- A neighbour other than the two lines is outside their share. -/
theorem notMem_stickShare {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (k : Fin (n + 1))
    {r : Fin (n + 2)} (hr : r ≠ k.castSucc ∧ r ≠ k.succ) :
    lam * _root_.Skein.cableCentre (n + 2) r / 2 ∉ stickShare lam k := by
  obtain ⟨h₁, h₂⟩ : (r : ℕ) ≠ k ∧ (r : ℕ) ≠ k + 1 :=
    ⟨fun e => hr.1 (Fin.ext e), fun e => hr.2 (Fin.ext (by simpa using e))⟩
  have hN : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  simp only [stickShare, _root_.Skein.cableStrand, _root_.Skein.cableCentre, mem_Icc,
    Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rintro ⟨e₁, e₂⟩
  push_cast at hN
  field_simp at e₁ e₂
  rcases Nat.lt_or_ge (r : ℕ) (k : ℕ) with h | h
  · have : (r : ℝ) + 1 ≤ k := by exact_mod_cast h
    push_cast at e₁
    nlinarith
  · have : (k : ℝ) + 2 ≤ r := by
      have h' : (k : ℕ) + 2 ≤ r := by omega
      exact_mod_cast h'
    push_cast at e₂
    nlinarith

/-- **Arcs of a matching of the lines.** A matching which begins with a cap at two neighbours is
a tangle in the strip made of a cap alone in the column of the two lines below the level `-1/4`,
straight lines beside it, and smooth arcs above. -/
theorem exists_stickArcs {n : ℕ} (k : Fin (n + 1)) (D : PlanarMatching n (n + 2)) :
    let x := stripRow fun r => 3 + lam * _root_.Skein.cableCentre (n + 2) r
    let x₀ := fun j => x (PlanarMatching.skipEquiv k (.inr j))
    ∃ (K : Fin 2 ⊕ Fin 0 → ℝ → ℝ × ℝ) (γ : Fin n ⊕ Fin (n + 2) → ℝ → ℝ × ℝ) (c w : ℝ),
      IsArcSystem (fun s => x (PlanarMatching.skipEquiv k (.inl s))) Fin.elim0 (-1) (-(1 / 4)) c w
        PlanarMatching.cap K ∧
      IsArcSystem x₀ x (-(1 / 4)) 1 0 (3 / 4) D γ ∧
      let W := ((⋃ z, K z '' Icc 0 1) ∪ ⋃ j, graphPiece (fun _ => x₀ j) (-1) (-(1 / 4))) ∪
        ⋃ z, γ z '' Icc 0 1
      IsPlanarTangle x x (-1) 1 W ((capAt k).comp D) 0 ∧
        (∀ p ∈ W, |p.1| < 1) ∧
        IsConnected (⋃ z, K z '' Icc 0 1) ∧
        (⋃ z, K z '' Icc 0 1) ⊆ {p | p.2 < -(1 / 4) ∧ p.1 ∈ interior (stickColumn lam k)} ∧
        W ∩ {p | p.2 ≤ -(1 / 4) ∧ p.1 ∈ stickShare lam k} ⊆ ⋃ z, K z '' Icc 0 1 := by
  intro x x₀
  obtain ⟨hmono, hwin⟩ := strictMono_line_and_abs_lt hlam (n + 2)
  have hx : ∀ r, x r = lam * _root_.Skein.cableCentre (n + 2) r / 2 := fun r => by
    simp [x, stripRow]
  have hxm : StrictMono x := fun r r' h => by
    simp only [x, stripRow]
    linarith [hmono h]
  have hxw : ∀ r, |x r - 0| < 3 / 4 := fun r => by
    rw [sub_zero, hx, abs_div, abs_two]
    have := hwin r
    simp only [add_sub_cancel_left] at this
    linarith
  have hskip : StrictMono fun j => PlanarMatching.skipEquiv k (.inr j) := fun i j h => by
    rw [Fin.lt_def] at h ⊢
    simp only [PlanarMatching.skipEquiv_inr]
    split_ifs <;> omega
  have hcap : StrictMono fun s => x (PlanarMatching.skipEquiv k (.inl s)) := fun s t h => hxm (by
    rw [Fin.lt_def] at h ⊢
    simp only [PlanarMatching.skipEquiv_inl]
    omega)
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by positivity
  set w := 3 * lam / (4 * N)
  set c := lam * _root_.Skein.cableCentre (n + 2) k.castSucc / 2 + lam / (2 * N)
  have hw : 0 < w := by have := hlam.1; positivity
  have hcol : stickColumn lam k = Icc (c - w) (c + w) := by
    simp only [stickColumn, c, w, _root_.Skein.cableStrand, _root_.Skein.cableCentre,
      Fin.val_castSucc, Fin.val_succ, ← hN]
    push_cast
    congr 1 <;> (field_simp; ring)
  have hcw : ∀ s, |x (PlanarMatching.skipEquiv k (.inl s)) - c| < w := fun s => by
    simp only [hx, c, w, _root_.Skein.cableCentre, PlanarMatching.skipEquiv_inl, Fin.val_castSucc,
      ← hN]
    have hs : (s : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ s.isLt)
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    rw [abs_lt]
    push_cast
    field_simp
    have := hlam.1
    constructor <;> nlinarith
  obtain ⟨K, hK⟩ := Skein.exists_isArcSystem (lo := -1) (hi := -(1 / 4)) hcap
    (fun j => (j : Fin 0).elim0) (by norm_num) hw hcw (fun j => (j : Fin 0).elim0)
    PlanarMatching.cap
  obtain ⟨γ, hγ⟩ := Skein.exists_isArcSystem (lo := -(1 / 4)) (hi := 1) (hxm.comp hskip) hxm
    (by norm_num) (by norm_num) (fun j => hxw _) hxw D
  refine ⟨K, γ, c, w, hK, hγ, ?_⟩
  intro W
  set U := ⋃ z, K z '' Icc 0 1
  have hKlo := hK.isPlanarTangle (by norm_num)
  have hends : ∀ z, ∀ p ∈ K z '' Icc 0 1, p.2 ∈ Ico (-1 : ℝ) (-(1 / 4)) ∧
      p.1 ∈ interior (stickColumn lam k) ∧
      (p.2 = -1 → ∃ s, p.1 = x (PlanarMatching.skipEquiv k (.inl s))) := by
    rintro z _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_, fun e => ?_⟩
    rotate_left
    · rw [hcol, interior_Icc]
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (hK.abs_fst_lt z t)
      constructor <;> linarith
    all_goals
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rw [hK.apply_zero]
        rcases z with s | j
        · first
            | exact ⟨le_rfl, by norm_num [Skein.stripEnd]⟩
            | exact ⟨s, rfl⟩
        · exact j.elim0
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · have h := hK.apply_partner z 0
        rw [sub_zero, hK.apply_zero] at h
        rw [← h]
        rcases PlanarMatching.cap.partner z with s | j
        · first
            | exact ⟨le_rfl, by norm_num [Skein.stripEnd]⟩
            | exact ⟨s, rfl⟩
        · exact j.elim0
      obtain ⟨h₁, h₂⟩ := hK.mem_strip z t ⟨h0, h1⟩
      first
        | exact ⟨h₁.le, h₂⟩
        | exact absurd e h₁.ne'
  have hshare : stickColumn lam k ⊆ stickShare lam k := by
    have := hlam.1
    refine Icc_subset_Icc ?_ ?_ <;> simp only [_root_.Skein.cableStrand] <;> gcongr <;> norm_num
  have hout : ∀ j, x₀ j ∉ stickShare lam k := fun j => by
    simp only [x₀, hx]
    refine notMem_stickShare hlam.1 k ⟨fun e => ?_, fun e => ?_⟩
    all_goals
      have := congrArg Fin.val e
      simp only [PlanarMatching.skipEquiv_inr, Fin.val_castSucc, Fin.val_succ] at this
      split_ifs at this <;> omega
  have hUconn : IsConnected U := by
    have hU : U = K (.inl 0) '' Icc 0 1 := by
      refine subset_antisymm (iUnion_subset fun z => ?_)
        (subset_iUnion (fun z => K z '' Icc 0 1) (.inl 0))
      rcases z with s | j
      swap
      · exact j.elim0
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · exact subset_rfl
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [← hK.apply_partner]
      rfl
    rw [hU]
    exact (isConnected_Icc zero_le_one).image _ (hK.contDiff _).continuous.continuousOn
  have hcapT := Skein.isPlanarTangle_cap k (f := fun j _ => x₀ j) (x := x) (a := -1) (b := -(1 / 4))
    (K := U) (by norm_num) (fun j => continuousOn_const)
    (fun _ _ => (hxm.comp hskip).injective)
    (isCompact_iUnion fun z => isCompact_Icc.image (hK.contDiff z).continuous) hUconn
    (fun s => mem_iUnion.2 ⟨.inl s, 0, left_mem_Icc.2 zero_le_one, hK.apply_zero _⟩)
    (fun p hp => by
      obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      exact ⟨(hends z p hz).1, (hends z p hz).2.2⟩)
    (fun p hp j e => by
      obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      exact hout j (e ▸ hshare (interior_subset (hends z p hz).2.1)))
    fun j => rfl
  have hT := hcapT.stack (by norm_num) (by norm_num) (hxm.comp hskip).injective
    (hγ.isPlanarTangle (by norm_num))
  rw [(PlanarMatching.capAt_comp k D).2] at hT
  refine ⟨hT, ?_, hUconn, ?_, ?_⟩
  · rintro p ((hp | hp) | hp)
    · obtain ⟨z, t, -, rfl⟩ := mem_iUnion.1 hp
      have h₁ := abs_lt.1 (hK.abs_fst_lt z t)
      have h₂ := abs_lt.1 (hcw 0)
      have h₃ := abs_lt.1 (hxw (PlanarMatching.skipEquiv k (.inl 0)))
      have hw' : w ≤ 9 / 16 := by
        have : (2 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        simp only [w]
        rw [div_le_iff₀ (by positivity)]
        linarith [hlam.2]
      have hc : |c| + w ≤ 3 / 4 := by
        have e₁ : -1 + 1 / N ≤ _root_.Skein.cableCentre (n + 2) k.castSucc := by
          simp only [_root_.Skein.cableCentre, ← hN]
          gcongr
          simp
        have e₂ : _root_.Skein.cableCentre (n + 2) k.castSucc ≤ 1 - 3 / N := by
          have hk : (k : ℝ) + 2 ≤ N := by
            rw [hN]; exact_mod_cast (by omega : (k : ℕ) + 2 ≤ n + 2)
          simp only [_root_.Skein.cableCentre, ← hN, Fin.val_castSucc]
          rw [neg_add_le_iff_le_add, div_le_iff₀ hN0]
          field_simp
          linarith
        have := hlam.1
        have := hlam.2
        have hN1 : 0 < 1 / N := by positivity
        simp only [c, w]
        rw [show lam / (2 * N) = lam * (1 / N) / 2 by ring,
          show 3 * lam / (4 * N) = lam * (1 / N) * (3 / 4) by ring,
          show (3 : ℝ) / N = 3 * (1 / N) by ring] at *
        rcases abs_cases (lam * _root_.Skein.cableCentre (n + 2) k.castSucc / 2 +
          lam * (1 / N) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
      rw [abs_lt]
      constructor <;> linarith [le_abs_self c, neg_abs_le c]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      rw [(Skein.mem_graphPiece.1 hj).2]
      exact ((sub_zero (x₀ j)) ▸ hxw _ : |x₀ j| < 3 / 4).trans (by norm_num)
    · obtain ⟨z, t, -, rfl⟩ := mem_iUnion.1 hp
      linarith [(sub_zero (γ z t).1) ▸ hγ.abs_fst_lt z t]
  · intro p hp
    obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    exact ⟨(hends z p hz).1.2, (hends z p hz).2.1⟩
  · rintro p ⟨(hp | hp) | hp, hlow, hc⟩
    · exact hp
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact absurd ((Skein.mem_graphPiece.1 hj).2 ▸ hc) (hout j)
    · obtain ⟨z, t, ht, rfl⟩ := mem_iUnion.1 hp
      exfalso
      have hside : ∀ z', γ z t = Skein.stripEnd x₀ x (-(1 / 4)) 1 z' → False := by
        rintro (j | j) e
        · exact hout j (by rw [e] at hc; exact hc)
        · rw [e] at hlow
          norm_num [Skein.stripEnd] at hlow
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact hside z (hγ.apply_zero z)
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · refine hside (D.partner z) ?_
        have h := hγ.apply_partner z 0
        rw [sub_zero, hγ.apply_zero] at h
        exact h.symm
      linarith [(hγ.mem_strip z t ⟨h0, h1⟩).1]

end Canon.BHMVPlanar

end

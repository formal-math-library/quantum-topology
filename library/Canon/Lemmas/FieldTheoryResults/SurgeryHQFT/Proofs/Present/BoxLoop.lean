/-
Loops with standing strands about the first page, as drawn loops.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Kink
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxRest
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing

/-!
# A box of standing strands in a closed braid

A loop of configurations with strands that stand at consecutive places about the angle `0` is
moved into slots and on to the loop of a drawn closed braid, while the box about the standing
strands is translated.

## Main results

* `FieldTheoryResults.SurgeryHQFT.isConfLoop_drawnPoint`: the loop of a drawing.
* `FieldTheoryResults.SurgeryHQFT.restHomotopic_drawnPoint`: from the drawing to the closed braid.
* `FieldTheoryResults.SurgeryHQFT.exists_isotopy_drawnLoop`: the drawn loop.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n M g : ℕ}

section Drawn

variable (w : List (Fin (M - 1) × Bool))

/-- The strand of a drawing on one turn. -/
def drawnTurn (k : Fin M) (θ : ℝ) : ℝ × ℝ :=
  pagePos M (strand w k (w.length * (θ / Real.pi - 1 / 2)))

/-- In the first quarter of a turn and before it a drawn strand is in its slot. -/
theorem drawnTurn_of_le (k : Fin M) {θ : ℝ} (hθ : θ ≤ Real.pi / 2) :
    drawnTurn w k θ = ((M : ℝ) - k.val, 0) := by
  have h1 : θ / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
  rw [drawnTurn, strand_of_nonpos w k
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)), pagePos_natCast]

/-- In the last quarter of a turn and after it a drawn strand is in the slot where it goes on. -/
theorem drawnTurn_of_ge (k : Fin M) {θ : ℝ} (hθ : 3 * Real.pi / 2 ≤ θ) :
    drawnTurn w k θ = ((M : ℝ) - (strandPerm w k).val, 0) := by
  have h1 : 3 / 2 ≤ θ / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
  rw [drawnTurn, strand_of_length_le w k (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by linarith)), pagePos_natCast]

/-- A drawn strand repeats that of one turn. -/
theorem pagePos_drawnPoint (k : Fin M) (θ : ℝ) :
    pagePos M (drawnPoint w k θ) =
      (monodromyExtend (strandPerm w) (fun a s => (drawnTurn w a s).1) k θ,
        monodromyExtend (strandPerm w) (fun a s => (drawnTurn w a s).2) k θ) := by
  have hpi := Real.pi_pos.ne'
  simp only [drawnPoint, monodromyExtend, drawnTurn, turns, Int.fract, Prod.mk.eta]
  congr 3
  field_simp

/-- The drawn loop is a loop of configurations. -/
theorem isConfLoop_drawnPoint : IsConfLoop (strandPerm w)
    (fun k θ => (pagePos M (drawnPoint w k θ)).1) fun k θ => (pagePos M (drawnPoint w k θ)).2 := by
  have hpi := Real.pi_pos
  have hs : ∀ k, ContDiff ℝ ∞ (drawnTurn w k) := fun k => (contDiff_pagePos M).comp
    ((contDiff_strand w k).comp (contDiff_const.mul ((contDiff_id.div_const _).sub
      contDiff_const)))
  refine ⟨fun k => ?_, fun k => ?_, fun k θ => ?_, fun θ a b e1 e2 => ?_, fun k θ => ?_,
    fun k θ => ?_⟩
  · simp only [pagePos_drawnPoint]
    exact contDiff_monodromyExtend (fun a => (hs a).fst) (fun a => (M : ℝ) - a.val)
      (fun a θ hθ => by rw [drawnTurn_of_le w a (by linarith)])
      (fun a θ hθ => by rw [drawnTurn_of_ge w a (by linarith)]) k
  · simp only [pagePos_drawnPoint]
    exact contDiff_monodromyExtend (fun a => (hs a).snd) (fun _ => 0)
      (fun a θ hθ => by rw [drawnTurn_of_le w a (by linarith)])
      (fun a θ hθ => by rw [drawnTurn_of_ge w a (by linarith)]) k
  · simp only [drawnPoint, pagePos]
    linarith [(strand_re_mem w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
      (w.length * (2 * Int.fract (θ / (2 * Real.pi)) - 1 / 2))).2]
  · exact (strandPerm w ^ ⌊θ / (2 * Real.pi)⌋).injective
      (strand_injective w _ (pagePos_injective M (Prod.ext e1 e2)))
  · simp only [pagePos_drawnPoint, monodromyExtend_add_two_pi]
  · simp only [pagePos_drawnPoint, monodromyExtend_add_two_pi]

/-- Near the angle `0` the drawn strands stand in their slots. -/
theorem pagePos_drawnPoint_of_abs_le (k : Fin M) {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    pagePos M (drawnPoint w k θ) = ((M : ℝ) - k.val, 0) := by
  have hpi := Real.pi_pos
  obtain ⟨hl, hr⟩ := abs_le.1 hθ
  rcases le_or_gt 0 θ with h | h
  · rw [pagePos_drawnPoint, monodromyExtend_of_mem_Ico _ _ _ ⟨h, by linarith⟩,
      monodromyExtend_of_mem_Ico _ _ _ ⟨h, by linarith⟩]
    exact drawnTurn_of_le w k hr
  · rw [show θ = θ + 2 * Real.pi + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    refine Prod.ext ?_ ?_
    · rw [(isConfLoop_drawnPoint w).shift_r_int (-1) k (θ + 2 * Real.pi), pagePos_drawnPoint,
        monodromyExtend_of_mem_Ico _ _ _ ⟨by linarith, by linarith⟩,
        drawnTurn_of_ge w _ (by linarith), zpow_neg_one, ← Equiv.Perm.mul_apply,
        mul_inv_cancel, Equiv.Perm.one_apply]
    · rw [(isConfLoop_drawnPoint w).shift_z_int (-1) k (θ + 2 * Real.pi), pagePos_drawnPoint]
      dsimp only
      rw [monodromyExtend_of_mem_Ico _ _ _ ⟨by linarith, by linarith⟩,
        drawnTurn_of_ge w _ (by linarith)]

/-- The drawn loop is homotopic to the loop of the closed braid out of a set that misses the
slots. -/
theorem restHomotopic_drawnPoint {S : Set (ℝ × ℝ)}
    (hS : ∀ k : Fin M, ((M : ℝ) - k.val, (0 : ℝ)) ∉ S) :
    RestHomotopic S (strandPerm w) (fun k θ => (pagePos M (drawnPoint w k θ)).1)
      (fun k θ => (pagePos M (drawnPoint w k θ)).2) (fun k θ => (strandPos w k θ).1)
      fun k θ => (strandPos w k θ).2 := by
  have hpi := Real.pi_pos
  let φ : ℝ → ℝ := fun θ => max 0 (min (2 * θ - Real.pi) (2 * Real.pi))
  have hφc : Continuous φ := by fun_prop
  have hφm : Monotone φ := fun x y h => max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  have heq : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ k,
      pagePos M (drawnPoint w k θ) = strandPos w k (φ θ) := fun θ hθ k => by
    have hg1 : ∀ a : Fin M, drawnTurn w a (2 * Real.pi) = drawnTurn w (strandPerm w a) 0 :=
      fun a => by
        rw [drawnTurn_of_ge w a (by linarith), drawnTurn_of_le w _ (by linarith)]
    rw [pagePos_drawnPoint, monodromyExtend_of_mem_Icc (fun a => by rw [hg1]) k hθ,
      monodromyExtend_of_mem_Icc (fun a => by rw [hg1]) k hθ]
    change drawnTurn w k θ = _
    rcases le_or_gt θ (Real.pi / 2) with h | h
    · rw [drawnTurn_of_le w k h, show φ θ = 0 from
        max_eq_left ((min_le_left _ _).trans (by linarith)), strandPos_zero]
    · rcases le_or_gt (3 * Real.pi / 2) θ with h' | h'
      · have hφe : φ θ = 0 + 2 * Real.pi := by
          simp only [φ, zero_add]
          rw [min_eq_right (by linarith), max_eq_right (by positivity)]
        rw [drawnTurn_of_ge w k h', hφe, strandPos_add_two_pi, strandPos_zero]
      · have hφe : φ θ = 2 * θ - Real.pi := by
          simp only [φ]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        rw [hφe, strandPos_of_mem_Ico w k (by linarith) (by linarith), drawnTurn]
        congr 3
        field_simp
  have hread : ReadsOn (fun k θ => (strandPos w k (φ θ)).1) (fun k θ => (strandPos w k (φ θ)).2)
      w (Equiv.refl (Fin M)) 0 (2 * Real.pi) := by
    refine readsOn_comp_monotone (r := fun k θ => (strandPos w k θ).1)
      (z := fun k θ => (strandPos w k θ).2) hφc hφm (fun _ _ => rfl) (fun _ _ => rfl)
      (by positivity) ?_
    rw [show φ 0 = 0 from max_eq_left ((min_le_left _ _).trans (by linarith)),
      show φ (2 * Real.pi) = 2 * Real.pi by
        simp only [φ]
        rw [min_eq_right (by linarith), max_eq_right (by positivity)]]
    exact readsOn_strandPos w
  refine restHomotopic_strandPos_of_readsOn (isConfLoop_drawnPoint w)
    (hread.congr (fun θ hθ k => by rw [heq θ hθ k]) (fun θ hθ k => by rw [heq θ hθ k]))
    fun k u _ => ?_
  simp only [pagePos_drawnPoint_of_abs_le w k (show |(0 : ℝ)| ≤ Real.pi / 2 by
    rw [abs_zero]; positivity)]
  convert hS k using 3 <;> ring

end Drawn

/-- **The drawn loop.**  A loop with standing strands at consecutive places becomes, by an
isotopy of space that translates the box about them, the drawn loop of a word. -/
theorem exists_isotopy_drawnLoop (hg : 0 < g) {π : Equiv.Perm (Fin M)}
    {r z : Fin M → ℝ → ℝ} (hc : IsConfLoop π r z) {f : Fin n → Fin M}
    (hf : ∀ x, ∃! c, π.SameCycle (f c) x) (σ : Fin g → Fin M)
    (hσ : ∀ j θ, |θ| ≤ Real.pi / 2 → r (σ j) θ = (g : ℝ) + 1 / 2 - (j : ℕ) ∧ z (σ j) θ = 0)
    (hout : ∀ b, b ∉ range σ → ∀ θ, |θ| ≤ Real.pi / 2 →
      (r b θ, z b θ) ∉ Icc (1 : ℝ) ((g : ℝ) + 1) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ (w : List (Fin (M - 1) × Bool)) (f' : Fin n → Fin M) (a : ℕ),
      a + g ≤ M ∧ (∀ x, ∃! c, (strandPerm w).SameCycle (f' c) x) ∧
      ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ H ∧
        (∀ c t, H 1 (cyl (r (f c) (minimalPeriod π (f c) * t), z (f c) (minimalPeriod π (f c) * t))
          (minimalPeriod π (f c) * t)) = drawnLoop w (f' c) t) ∧
        ∀ p : ℝ × ℝ, p.1 ∈ Icc (1 + 1 / 16 : ℝ) ((g : ℝ) + 1 - 1 / 16) → |p.2| ≤ 1 / 4 →
          ∀ θ, |θ| ≤ 5 * Real.pi / 16 →
            H 1 (cyl p θ) = cyl (p.1 + ((M : ℝ) - a - 1 / 2 - g), p.2) θ := by
  have hpi := Real.pi_pos
  -- away from the axis, into slots, and back
  obtain ⟨hs, _, -, -, hhs, hall⟩ := exists_radial_shift (T := (M : ℝ) + g) (by positivity)
  obtain ⟨hhss, hhsm, hhsp, G₀, hG₀, hG₀1⟩ := hall hs (List.mem_cons_self ..)
  set hi₁ : ℝ := (g : ℝ) + 1 + (M + g) with hhi₁
  have hc₁ : IsConfLoop π (fun b θ => hs (r b θ)) z :=
    ((RestHomotopic.refl (S := ∅) hc fun _ => notMem_empty _).comp_radius hhss hhsm hhsp).right.1
  have hσ0 : ∀ j : Fin g, hs (r (σ j) 0) = hi₁ - 1 / 2 - j.val ∧ z (σ j) 0 = 0 := fun j => by
    obtain ⟨e1, e2⟩ := hσ j 0 (by rw [abs_zero]; positivity)
    have hj : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    rw [e1, hhs _ (by linarith), hhi₁]
    exact ⟨by ring, e2⟩
  have hmove : ∀ (h : ℝ → ℝ), StrictMono h → ∀ (lo up lo' up' x y : ℝ), h lo = lo' → h up = up' →
      (x, y) ∉ Icc lo up ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) →
      (h x, y) ∉ Icc lo' up' ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    rintro h hm lo up _ _ x y rfl rfl hxy ⟨⟨h1, h2⟩, hy⟩
    exact hxy ⟨⟨hm.le_iff_le.1 h1, hm.le_iff_le.1 h2⟩, hy⟩
  obtain ⟨e, a, T, r₄, z₄, hT, hag, hhi, heσ, hom, h4⟩ :=
    exists_restHomotopic_slots (S := holedPage g hi₁) (Equiv.refl (Fin M)) hc₁ σ hg (hi := hi₁)
      (by linarith) hσ0
      (fun b hb => hmove hs hhsm 1 ((g : ℝ) + 1) _ _ _ _
        (by rw [hhs _ (by norm_num), hhi₁]; ring)
        (by rw [hhs _ (by linarith [Nat.cast_nonneg (α := ℝ) g]), hhi₁])
        (hout b hb 0 (by rw [abs_zero]; positivity)))
      (fun p hp => hp.1)
      fun j => notMem_holedPage j (by norm_num) (by norm_num)
  obtain ⟨ht, gt, hgt, -, hht, hallT⟩ := exists_radial_shift hT
  obtain ⟨hgts, hgtm, hgtp, G₁, hG₁, hG₁1⟩ := hallT gt (by simp)
  have hgtT : ∀ x, T + 1 / 4 ≤ x → gt x = x - T := fun x hx => by
    conv_lhs => rw [show x = ht (x - T) by rw [hht _ (by linarith)]; ring]
    rw [hgt]
  have hag' : (a : ℝ) + g ≤ M := by exact_mod_cast hag
  set hi : ℝ := (M : ℝ) - a + 1 / 2 with hhidef
  have hhi' : hi₁ = T + hi := by rw [hhi, hhidef]; ring
  have hval : ∀ x, 1 ≤ x → gt (hs x) = x + ((M : ℝ) - a - 1 / 2 - g) := fun x hx => by
    rw [hhs _ (by linarith), hgtT _ (by linarith)]
    linarith
  -- the homotopy in the book
  set π' : Equiv.Perm (Fin M) := (e.symm.trans π).trans e with hπ'
  have hom₁ : RestHomotopic (holedPage g hi) π' (fun b θ => gt (hs (r (e.symm b) θ)))
      (fun b => z (e.symm b)) (fun b θ => gt (r₄ (e.symm b) θ)) fun b => z₄ (e.symm b) := by
    obtain ⟨R, Z, hR, hZ, hS, h0r, h0z, h1r, h1z⟩ := hom.comp_radius hgts hgtm hgtp
    refine ⟨fun u b => R u (e.symm b), fun u b => Z u (e.symm b), fun b => hR _, fun b => hZ _,
      fun u hu => ⟨(hS u hu).1.relabel e, fun b hmem => (hS u hu).2 (e.symm b) ?_⟩,
      congrArg (fun F b => F (e.symm b)) h0r,
      congrArg (fun F b => F (e.symm b)) h0z, congrArg (fun F b => F (e.symm b)) h1r,
      congrArg (fun F b => F (e.symm b)) h1z⟩
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hh⟩ := hmem
    refine ⟨(R u (e.symm b) 0 + T, Z u (e.symm b) 0),
      ⟨⟨⟨by linarith, by linarith⟩, h3⟩, fun i => ?_⟩,
      Prod.ext ((hgtT _ (by linarith)).trans (add_sub_cancel_right _ _)) rfl⟩
    have := hh i
    dsimp only at this ⊢
    rwa [show R u (e.symm b) 0 + T - (hi₁ - 1 / 2 - i.val) =
      R u (e.symm b) 0 - (hi - 1 / 2 - i.val) by linarith]
  have hpage : ∀ b, (gt (r₄ (e.symm b) 0), z₄ (e.symm b) 0) = pagePos M (b.val : ℂ) := fun b => by
    obtain ⟨e1, e2⟩ := h4 (e.symm b)
    rw [Equiv.apply_symm_apply] at e1
    have hb : (b.val : ℝ) + 1 ≤ M := by exact_mod_cast b.isLt
    rw [e1, e2, hgtT _ (by linarith), pagePos_natCast]
    congr 1
    ring
  obtain ⟨w, hw, hom₂⟩ := exists_restHomotopic_strandPos (isCompact_holedPage g hi).isClosed
    hom₁.right.1 hpage fun b => hpage b ▸ hom₁.right.2 b
  set σ' : Fin g → Fin M := fun j => e (σ j) with hσ'
  have hslot : ∀ k : Fin M, k ∉ range σ' →
      ((M : ℝ) - k.val, (0 : ℝ)) ∉ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro k hk h
    have h1 : (k.val : ℝ) < a ∨ (a : ℝ) + g ≤ k.val := by
      by_contra hcon
      push Not at hcon
      have ha : a ≤ k.val := by exact_mod_cast hcon.1
      have hb : k.val < a + g := by exact_mod_cast hcon.2
      exact hk ⟨⟨k.val - a, by omega⟩, Fin.ext (by
        simp only [hσ']
        rw [heσ]
        dsimp only
        omega)⟩
    obtain ⟨⟨h2, h3⟩, -⟩ := h
    rcases h1 with h1 | h1
    · have : (k.val : ℝ) + 1 ≤ a := by exact_mod_cast (by exact_mod_cast h1 : k.val < a)
      linarith
    · linarith
  have hmid : ∀ j : Fin g, (M : ℝ) - (σ' j).val = hi - 1 / 2 - j.val := fun j => by
    simp only [hσ', heσ, hhidef]
    push_cast
    ring
  have hoff : ∀ k : Fin M, ((M : ℝ) - k.val, (0 : ℝ)) ∉ holedPage g hi := fun k => by
    by_cases hk : k ∈ range σ'
    · obtain ⟨j, rfl⟩ := hk
      exact notMem_holedPage j (by rw [hmid, sub_self, abs_zero]; norm_num) (by norm_num)
    · exact fun h => hslot k hk h.1
  have hdraw := restHomotopic_drawnPoint w hoff
  rw [hw] at hdraw
  have hstart : IsStanding hi σ' (Real.pi / 2) (fun b θ => gt (hs (r (e.symm b) θ)))
      fun b => z (e.symm b) := fun θ hθ => by
    refine ⟨fun j => ?_, fun b hb => ?_⟩
    · obtain ⟨e1, e2⟩ := hσ j θ hθ
      have hj : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
      simp only [hσ', Equiv.symm_apply_apply, e1, e2, hhidef, and_true,
        hval _ (show (1 : ℝ) ≤ g + 1 / 2 - j.val by linarith)]
      ring
    · refine hmove (fun x => gt (hs x)) (fun x y h => hgtm (hhsm h)) 1 ((g : ℝ) + 1) _ _ _ _
        (by rw [hval 1 le_rfl, hhidef]; ring)
        (by rw [hval _ (by linarith [Nat.cast_nonneg (α := ℝ) g]), hhidef]; ring)
        (hout _ (fun ⟨j, hj⟩ => hb ⟨j, ?_⟩) θ hθ)
      simp only [hσ', hj, Equiv.apply_symm_apply]
  have hend : IsStanding hi σ' (Real.pi / 2) (fun k θ => (pagePos M (drawnPoint w k θ)).1)
      fun k θ => (pagePos M (drawnPoint w k θ)).2 := fun θ hθ => by
    simp only [pagePos_drawnPoint_of_abs_le w _ hθ]
    exact ⟨fun j => ⟨hmid j, trivial⟩, hslot⟩
  set f' : Fin n → Fin M := fun c => e (f c) with hf'def
  have hf' : ∀ x, ∃! c, π'.SameCycle (f' c) x := fun x => by
    simp only [hπ', hf'def, sameCycle_conj_iff]
    exact hf _
  obtain ⟨ψ, hψ, hψb, hψc⟩ := exists_isotopy_of_restHomotopic
    (by rw [hhidef]; linarith) ((hom₁.trans hom₂).trans hdraw.symm) hstart hend hf'
  refine ⟨w, f', a, hag, by rwa [hw], fun u x => ψ u (G₁ u (G₀ u x)),
    (hG₀.comp hG₁).comp hψ, fun c t => ?_, fun p hp hp2 θ hθ => ?_⟩
  · simp only
    rw [hG₀1 _ _ (hc.pos _ _), hG₁1 _ _ (hhsp _ (hc.pos _ _))]
    have hmp : minimalPeriod π' (f' c) = minimalPeriod π (f c) := minimalPeriod_conj e π _
    have h := hψc c t
    rw [hmp] at h
    simp only [hf'def, Equiv.symm_apply_apply] at h
    rw [h, drawnLoop, spacePoint, hw, ← hmp]
  · simp only
    have hp0 : 0 < p.1 := by linarith [hp.1]
    rw [hG₀1 _ _ hp0, hG₁1 _ _ (hhsp _ hp0), hval _ (by linarith [hp.1])]
    exact hψb (p.1 + ((M : ℝ) - a - 1 / 2 - g), p.2)
      ⟨by simp only [hhidef]; linarith [hp.1], by simp only [hhidef]; linarith [hp.2]⟩ hp2 θ hθ

end FieldTheoryResults.SurgeryHQFT

end

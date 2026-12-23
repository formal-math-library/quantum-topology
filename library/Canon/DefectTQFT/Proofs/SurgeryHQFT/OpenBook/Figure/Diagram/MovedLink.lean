/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Picture
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Value
import Canon.Lemmas.RibbonGraph.CurveFigure

/-!
# The moved closed braid

An isotopy of space that carries the strands of a closed braid to given curves of one turn, and
short vertical segments at the braid to vertical segments, carries the coloured closed braid framed
upwards to the ribbons along these curves framed upwards, one for every slot, coloured as its
component.

## Main results

* `Coordinates.map_linkFigure`: the moved closed braid.
-/

open Set Filter Function Manifold RibbonGraphB Braid Braid.ClosedBraid
open scoped ContDiff Topology Real
open CategoryTheory

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

variable {n M : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin M → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M}

/-- In the turn `j` of a component the strands are those of the word. -/
theorem linkStrand_turn (hL : IsClosedBraidFrom w f L) (i : Fin M) (j : ℤ) {s : ℝ}
    (hs : (minimalPeriod (strandPerm w) (f i) : ℝ) * s - j ∈ Icc (0 : ℝ) 1) :
    linkStrand L i s = spot n (strand w ((strandPerm w ^ j) (f i))
      (w.length * ((minimalPeriod (strandPerm w) (f i) : ℝ) * s - j)))
      ((minimalPeriod (strandPerm w) (f i) : ℝ) * s - j) := by
  set p : ℝ := (minimalPeriod (strandPerm w) (f i) : ℝ)
  rw [linkStrand, hL.2, spot, show p * (2 * π * s) = 2 * π * ((p * s - j) + j) by ring,
    strandPos_turn w _ _ hs, mul_add, show 2 * π * (j : ℝ) = (j : ℝ) * (2 * π) by ring,
    cyl_add_int_mul_two_pi]

variable {C : Type u} [Category.{v} C] {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {S : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- **The moved closed braid.** -/
theorem map_linkFigure (hL : IsClosedBraidFrom w f L) (hΦ : IsSupportedFamily univ Φ)
    (hvert : ∃ δ > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) δ,
      Φ 1 (linkStrand L i s + (0, 0, u)) = Φ 1 (linkStrand L i s) + (0, 0, u))
    (hS : ∀ k, Differentiable ℝ (S k))
    (heq : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ 1 (spot n (strand w k (w.length * t)) t) = S k t)
    {comp : Fin n → Fin M} (hcomp : ∀ k, (strandPerm w).SameCycle (f (comp k)) k)
    (X : Fin M → C) :
    (linkFigure L X).map (Φ 1) =
      ⨆ k, curveFigureOn (Icc 0 1) (S k) (fun _ => (0, 0, 1)) 1 (X (comp k)) := by
  have hd : Differentiable ℝ (Φ 1) := (hΦ.contDiff 1).differentiable (by simp)
  set p : Fin M → ℕ := fun i => minimalPeriod (strandPerm w) (f i)
  have hp : ∀ i, 0 < p i := fun i =>
    minimalPeriod_pos_of_mem_periodicPts
      ((strandPerm w).injective.mem_periodicPts _)
  -- the vertical vectors stay
  have hup : ∀ i s, fderiv ℝ (Φ 1) (linkStrand L i s) (0, 0, 1) = (0, 0, 1) := fun i s => by
    obtain ⟨δ, hδ, h⟩ := hvert
    have h₁ : HasDerivAt (fun u : ℝ => Φ 1 (linkStrand L i s + u • (0, 0, 1)))
        (fderiv ℝ (Φ 1) (linkStrand L i s) (0, 0, 1)) 0 :=
      (hd _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (1 : ℝ))).const_add _
          |>.congr_deriv (one_smul _ _)) (by simp)
    have h₂ : HasDerivWithinAt (fun u : ℝ => Φ 1 (linkStrand L i s + u • (0, 0, 1)))
        ((0, 0, 1) : ℝ × ℝ × ℝ) (Icc 0 δ) 0 := by
      have hl : HasDerivAt (fun u : ℝ => Φ 1 (linkStrand L i s) + u • ((0, 0, 1) : ℝ × ℝ × ℝ))
          (0, 0, 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (1 : ℝ))).const_add _).congr_deriv
          (one_smul _ _)
      refine hl.hasDerivWithinAt.congr_of_mem (fun u hu => ?_)
        (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩)
      simpa [Prod.smul_mk] using h i s u hu
    exact (uniqueDiffOn_Icc hδ 0 ⟨le_rfl, hδ.le⟩).eq_deriv _ h₁.hasDerivWithinAt h₂
  -- along a turn of a component the moved braid is the curve
  have hturn : ∀ i (j : ℤ) (s : ℝ), (p i : ℝ) * s - j ∈ Icc (0 : ℝ) 1 →
      Φ 1 (linkStrand L i s) = S ((strandPerm w ^ j) (f i)) ((p i : ℝ) * s - j) ∧
        fderiv ℝ (Φ 1) (linkStrand L i s) (deriv (linkStrand L i) s) =
          (p i : ℝ) • deriv (S ((strandPerm w ^ j) (f i))) ((p i : ℝ) * s - j) := fun i j s hs => by
    set k := (strandPerm w ^ j) (f i)
    have hval : ∀ r, (p i : ℝ) * r - j ∈ Icc (0 : ℝ) 1 →
        Φ 1 (linkStrand L i r) = S k ((p i : ℝ) * r - j) := fun r hr => by
      rw [linkStrand_turn hL i j hr]
      exact heq k _ hr
    refine ⟨hval s hs, ?_⟩
    have h₁ : HasDerivAt (fun r => Φ 1 (linkStrand L i r))
        (fderiv ℝ (Φ 1) (linkStrand L i s) (deriv (linkStrand L i) s)) s :=
      (hd _).hasFDerivAt.comp_hasDerivAt s
        ((contDiff_linkStrand L i).differentiable (by simp) s).hasDerivAt
    have h₂ : HasDerivAt (fun r => S k ((p i : ℝ) * r - j))
        ((p i : ℝ) • deriv (S k) ((p i : ℝ) * s - j)) s :=
      ((hS k _).hasDerivAt.scomp s (((hasDerivAt_id s).const_mul (p i : ℝ)).sub_const (j : ℝ)))
        |>.congr_deriv (by simp)
    have hpR : (0 : ℝ) < p i := by exact_mod_cast hp i
    have hI : Icc ((j : ℝ) / p i) ((j + 1) / p i) = (fun r => (p i : ℝ) * r - j) ⁻¹' Icc 0 1 := by
      ext r
      simp only [mem_Icc, mem_preimage, div_le_iff₀ hpR, le_div_iff₀ hpR]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have hsI : s ∈ Icc ((j : ℝ) / p i) ((j + 1) / p i) := by rw [hI]; exact hs
    exact (uniqueDiffOn_Icc (div_lt_div_of_pos_right (lt_add_one _) hpR) s hsI).eq_deriv _
      h₁.hasDerivWithinAt
      (h₂.hasDerivWithinAt.congr_of_mem (fun r hr => hval r (by rw [hI] at hr; exact hr))
        hsI)
  -- every slot is passed in one turn
  have hslot : ∀ k, ∃ j : ℕ, j < p (comp k) ∧ (strandPerm w ^ (j : ℤ)) (f (comp k)) = k :=
    fun k => by
      obtain ⟨j, -, e⟩ := (hcomp k).exists_pow_eq'
      refine ⟨j % p (comp k), Nat.mod_lt _ (hp _), ?_⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow, iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, e]
  have huniq : ∀ i (j : ℤ), comp ((strandPerm w ^ j) (f i)) = i := fun i j => by
    obtain ⟨c, -, hu⟩ := hL.1 ((strandPerm w ^ j) (f i))
    exact (hu _ (hcomp _)).trans (hu i ⟨j, rfl⟩).symm
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Figure.map, linkFigure, curvesFigure, curveFigure, curveFigureOn, Prod.fst_iSup,
      iSup_eq_iUnion, mem_image, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨i, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      have hmem : (p i : ℝ) * s - ⌊(p i : ℝ) * s⌋ ∈ Icc (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      obtain ⟨e₁, e₂⟩ := hturn i _ s hmem
      refine ⟨(strandPerm w ^ ⌊(p i : ℝ) * s⌋) (f i), _, hmem, a * p i,
        by have := hp i; positivity, b, hb, c * p i, ?_⟩
      rw [huniq, e₁, map_smul, map_add, map_smul, map_smul, hup, e₂, smul_smul, smul_smul]
      simp only [mul_one]
    · rintro ⟨k, t, ht, a, ha, b, hb, c, rfl⟩
      obtain ⟨j, hj, e⟩ := hslot k
      have hpR : (0 : ℝ) < p (comp k) := by exact_mod_cast hp _
      set s : ℝ := (j + t) / p (comp k) with hsdef
      have es : (p (comp k) : ℝ) * s - ((j : ℤ) : ℝ) = t := by
        rw [hsdef]; push_cast; field_simp; ring
      have hs : s ∈ Icc (0 : ℝ) 1 := by
        have : (j : ℝ) + 1 ≤ p (comp k) := by exact_mod_cast hj
        exact ⟨by positivity [ht.1], (div_le_one hpR).2 (by linarith [ht.2])⟩
      obtain ⟨e₁, e₂⟩ := hturn (comp k) j s (es ▸ ht)
      rw [es, e] at e₁ e₂
      refine ⟨(linkStrand L (comp k) s, _, _, X (comp k)), ⟨comp k, s, hs, a / p (comp k),
        div_pos ha hpR, b, hb, c / p (comp k), rfl⟩, ?_⟩
      rw [e₁, map_smul, map_add, map_smul, map_smul, hup, e₂, smul_smul, smul_smul]
      simp only [mul_one, div_mul_cancel₀ _ hpR.ne']
  · simp [Figure.map, linkFigure, curveFigureOn, curvesFigure, Prod.snd_iSup]

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end

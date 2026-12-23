/-
A block as a piece of the first page of an open book.
-/
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Configuration
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Framed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Presentation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SpaceSurgery
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Straight

/-!
# Marked presentations

A block of a closed connected oriented manifold is, for a suitable open book of the manifold, a
piece of the first page, the holes about consecutive slots on distinct components.

## Main results

* `FieldTheoryResults.Orbifold.exists_markedPresentation`: the open book.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension ReshetikhinTuraev
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N]

/-- The first page in Cartesian coordinates. -/
theorem cyl_zero_eq (p : ℝ × ℝ) : cyl p 0 = (!₂[p.1, 0, p.2] : EuclideanSpace ℝ (Fin 3)) := by
  simp [cyl]

/-- A continuous map of the line that commutes with the translation by a period is onto. -/
theorem surjective_of_add_period {φ : ℝ → ℝ} (hφ : Continuous φ) {P : ℝ} (hP : 0 < P)
    (h : ∀ t, φ (t + P) = φ t + P) : Surjective φ := by
  intro y
  have hper : Periodic (fun t => φ t - t) P := fun t => by simp only [h]; ring
  obtain ⟨C, -, hC⟩ := (hper.compact_of_continuous hP.ne'
    (hφ.sub continuous_id)).isBounded.exists_pos_norm_le
  have hb : ∀ t, |φ t - t| ≤ C := fun t => hC _ ⟨t, rfl⟩
  refine intermediate_value_univ (y - C) (y + C) hφ ⟨?_, ?_⟩
  · linarith [(abs_le.1 (hb (y - C))).2]
  · linarith [(abs_le.1 (hb (y + C))).1]

/-- **The marked presentation.**  For a block `e` of `g` holes there is an open book of the
manifold whose surgery map carries the piece of the first page about the consecutive slots
`a, …, a + g - 1`, which lie on distinct components, onto the block. -/
theorem exists_markedPresentation (o : Manifold.Orientation (𝓡 3) N) {g : ℕ} (hg : 0 < g)
    {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsBlock o g e) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit) o
        (ContinuousMap.const N PUnit.unit)) (a : ℕ) (ha : a + g ≤ n),
      Injective (fun j : Fin g =>
        Component.mk w (⟨a + j.val, (Nat.add_lt_add_left j.isLt a).trans_le ha⟩ : Fin n)) ∧
      ∀ x ∈ holedRect g,
        e x = P.surgery (Knot.stereoInv (cyl ((n : ℝ) - a - x 0, -(x 2)) 0)) := by
  classical
  obtain ⟨m, L, T, σ, i, hσ, hi, hcol, hseg, hrect⟩ := exists_spaceSurgery he
  set top : ℝ := (g : ℝ) + 1 with htop
  set B₀ := pageSet (holedPage g top) with hB₀
  let slot : Fin g → ℝ := fun j => (g : ℝ) + 1 / 2 - (j : ℕ)
  have hslot : ∀ j : Fin g, slot j ∈ Ioo 1 top := fun j => by
    have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    constructor <;> simp only [slot, htop] <;> linarith
  have hlow : top - g = 1 := by rw [htop]; ring
  have hmid : ∀ j : Fin g, (slot j, (0 : ℝ)) ∉ holedPage g top := fun j =>
    notMem_holedPage j (by rw [show slot j - (top - 1 / 2 - j.val) = 0 by
      simp only [slot, htop]; ring]; norm_num) (by norm_num)
  have hBx : ∀ j, (!₂[slot j, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ B₀ := by
    rintro j ⟨⟨p₁, p₂⟩, hp, he'⟩
    simp only [cyl_zero_eq] at he'
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he'
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he'
    simp at h0 h2
    subst h0 h2
    exact hmid j hp
  -- the straight polygon and the closed braid
  obtain ⟨P, Bk, γ, q, hR, hE, hG, hneg, hqB, ⟨F, hF, hFall⟩, hiso⟩ :=
    exists_straightPolygon L (a := 1) (b := top) (h := 1 / 2) (d := 1 / 2) one_pos
      (by rw [htop]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) one_half_pos one_half_pos slot
      hslot (fun c t h0 h1 h2 => by
        obtain ⟨h2', j, h0', -, hd⟩ := hcol c t h0 h1 h2
        exact ⟨h2', ⟨j, h0'⟩, hd⟩)
      (fun j => ⟨i j, hseg j⟩) (B := B₀) (isClosed_pageSet (isCompact_holedPage g top))
      (image_mono fun p hp => hlow ▸ hp.1) hBx (r := 1 / 16) (by norm_num)
  have hLB : ∀ c t, L c t ∉ B₀ := by
    rintro c t ⟨p, hp, hp'⟩
    simp only [cyl_zero_eq] at hp'
    obtain ⟨hp1, hp2⟩ := mem_prod.1 (hlow ▸ hp.1 : p ∈ Icc 1 top ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    have e0 : L c t 0 = p.1 := by rw [← hp']; simp
    have e2 : L c t 2 = p.2 := by rw [← hp']; simp
    obtain ⟨hz, j, hj, -, -⟩ := hcol c t
      (by rw [e0]; exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩)
      (by rw [← hp']; simp) (by rw [e2, abs_le]; exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩)
    refine hmid j ?_
    rwa [show (slot j, (0 : ℝ)) = p from Prod.ext (hj.symm.trans e0) (hz.symm.trans e2)]
  have hFi : ∀ j, (F j).1 = i j := fun j => by
    obtain ⟨t, ht⟩ := hseg j
    exact (hF j).1 (i j) t ht
  obtain ⟨N₁, w, f, hf, a, haN, hoff, H, φ, hφ, hH, hH1, hpass, hHB⟩ :=
    exists_markedConfiguration hg (hi := top) (by rw [hlow]; norm_num) L hE hG hR
      (by rw [hlow]; exact hneg) hqB (fun j => q (F j).1 (F j).2)
      (fun j => ⟨by rw [hlow]; exact (hF j).2.1, by
        rw [show (cyl (top - 1 / 2 - j.val, 0) 0 : EuclideanSpace ℝ (Fin 3)) = !₂[slot j, 0, 0] by
          simp [cyl_zero_eq, slot, htop]; ring]
        exact (hF j).2.2⟩)
      (fun j => ⟨_, _, rfl⟩) (by rw [hlow]; exact hFall) hiso
  -- the framing by kinks
  set S : Set (ℝ × ℝ) :=
    (fun p : ℝ × ℝ => (p.1 + ((N₁ : ℝ) - a + 1 / 2 - top), p.2)) '' holedPage g top with hS
  have hSc : IsCompact S := (isCompact_holedPage g top).image (by fun_prop)
  have haN' : (a : ℝ) + g ≤ N₁ := by exact_mod_cast haN
  have hS4 : ∀ p ∈ S, 1 / 4 ≤ p.1 := by
    rintro _ ⟨p, hp, rfl⟩
    simp only
    linarith [hp.1.1.1]
  obtain ⟨j', w', f', hf', hκ, hkeep, H₂, φ₂, hφ₂, hH₂, hH₂1, hH₂S⟩ :=
    exists_framedBraid hSc hS4 w hf hoff fun c => (T.corePair c).sphereLinkingNumber 0 1
  -- the parameters
  set K := closedBraid w' f' hf' with hK
  let ψ : Fin m → ℝ → ℝ := fun c t => φ₂ c (φ c t)
  have hψ : ∀ c, ContDiff ℝ ∞ (ψ c) ∧ (∀ t, 0 < deriv (ψ c) t) ∧
      ∀ t, ψ c (t + 2 * Real.pi) = ψ c t + 2 * Real.pi := fun c => by
    refine ⟨(hφ₂ c).1.comp (hφ c).1, fun t => ?_, fun t => ?_⟩
    · have h2 := (((hφ₂ c).1.differentiable (by simp)) (φ c t)).hasDerivAt.comp t
        (((hφ c).1.differentiable (by simp)) t).hasDerivAt
      show 0 < deriv (φ₂ c ∘ φ c) t
      rw [h2.deriv]
      exact mul_pos ((hφ₂ c).2.1 _) ((hφ c).2.1 t)
    · simp only [ψ, (hφ c).2.2, (hφ₂ c).2.2]
  set G := fun x => H₂ 1 (H 1 x) with hGdef
  have hGi : Injective G := by
    obtain ⟨_, -, hl, -⟩ := (hH.2.2 1).1
    obtain ⟨_, -, hl₂, -⟩ := (hH₂.2.2 1).1
    exact hl₂.injective.comp hl.injective
  have hGL : ∀ c t, G (L c t) = K c (ψ c t) := fun c t => by
    simp only [hGdef, hH1, hH₂1, ψ, hK]
  set S' : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1 + j', p.2)) '' S with hS'
  have hS'c : IsCompact S' := hSc.image (by fun_prop)
  have hGS : ∀ p ∈ holedPage g top,
      G (cyl p 0) = cyl (p.1 + ((N₁ : ℝ) - a + 1 / 2 - top) + j', p.2) 0 := fun p hp => by
    simp only [hGdef, hHB p hp]
    exact hH₂S _ ⟨p, hp, rfl⟩
  have hKB : ∀ c u, K c u ∉ pageSet S' := by
    rintro c u ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hpe⟩
    obtain ⟨t, rfl⟩ := surjective_of_add_period (hψ c).1.continuous Real.two_pi_pos (hψ c).2.2 u
    simp only at hpe
    rw [← hGL c t, ← hGS p hp] at hpe
    exact hLB c t ⟨p, hp, hGi hpe⟩
  obtain ⟨Re, hRe, hRe1⟩ := exists_isotopy_reparam (isClosed_pageSet hS'c)
    (γ := fun c t => K c t) (fun c => K.contDiff c) (fun c => K.periodic c)
    (fun c c' s t h => K.injective' c c' s t h)
    (fun c t h => K.mfderiv_ne_zero c t (by
      rw [mfderiv_eq_fderiv, show fderiv ℝ (fun t => K c t) t = 0 from
        ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h]; rfl)]; rfl))
    hKB hψ
  -- the surgery map on the closed braid
  have hI := (hH.comp hH₂).comp (isAmbientIsotopyRel_empty hRe)
  obtain ⟨_, -, hIl, -⟩ := (hI.2.2 1).1
  obtain ⟨L', T', σ', hσ', hL', hlk, hσ'x⟩ := exists_surgeryMap_move hσ
    (hI.1.comp (contDiff_const.prodMk contDiff_id)) hIl.injective (fun x => hI.det_pos 1 x)
    ((isCompact_holedPage g top).image (f := fun p => (cyl p 0 : EuclideanSpace ℝ (Fin 3)))
      (contDiff_cyl contDiff_id contDiff_const).continuous)
  obtain rfl : L' = K := Knot.Link.ext fun c t =>
    (hL' c t).trans ((congrArg (Re 1) (hGL c t)).trans (hRe1 c t))
  obtain ⟨P', hP'⟩ := exists_presentation_of_surgeryMap (isClosedBraidFrom_closedBraid w' f' hf')
    hσ' fun c => (hlk c).trans (hκ c).symm
  refine ⟨N₁ + j', w', P', a, by omega, fun j k hjk => ?_, fun x hx => ?_⟩
  · have hmem : ∀ j : Fin g, (strandPerm w').SameCycle (f' (i j))
        ⟨a + j.val, (Nat.add_lt_add_left j.isLt a).trans_le (by omega)⟩ := fun j => by
      obtain ⟨z, hz⟩ := hpass j (F j).1 (F j).2 rfl
      rw [hFi j] at hz
      exact hkeep ⟨a + j.val, by omega⟩ (i j) ⟨z, Fin.ext hz⟩
    have hc := Quotient.exact (s := Equiv.Perm.SameCycle.setoid (strandPerm w')) hjk
    exact hi (eq_of_sameCycle_base hf' ((hmem j).trans (hc.trans (hmem k).symm)))
  · obtain ⟨hx1, hx0, hx2, hholes⟩ := id hx
    set p : ℝ × ℝ := ((g : ℝ) + 1 / 2 - x 0, -(x 2)) with hp
    have hpS : p ∈ holedPage g top := by
      refine ⟨mem_prod.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun k => ?_⟩
      · simp only [hp, hlow]; linarith [hx0.2]
      · simp only [hp, htop]; linarith [hx0.1]
      · simp only [hp]; linarith [hx2.2]
      · simp only [hp]; linarith [hx2.1]
      · calc (1 / 16 : ℝ) ≤ (x 0 - (k : ℕ)) ^ 2 + x 2 ^ 2 := hholes k
          _ = (p.1 - (top - 1 / 2 - k.val)) ^ 2 + p.2 ^ 2 := by simp only [hp, htop]; ring
    have hz : cyl (((N₁ + j' : ℕ) : ℝ) - a - x 0, -(x 2)) 0 =
        (Re 1 (G (cyl p 0)) : EuclideanSpace ℝ (Fin 3)) := by
      rw [hGS p hpS, eqOn_pageSet hS'c hRe 1 ⟨_, ⟨_, ⟨p, hpS, rfl⟩, rfl⟩, rfl⟩, id_eq]
      congr 2
      simp only [hp, htop]
      push_cast
      ring
    rw [show (((N₁ + j' : ℕ) : ℝ) - a - x 0, -(x 2)) =
      pagePos (N₁ + j') ⟨(a : ℝ) + x 0, x 2⟩ by simp only [pagePos]; congr 1; ring] at hz ⊢
    rw [hP' ⟨(a : ℝ) + x 0, x 2⟩ ?_ fun k => ?_, hz]
    · have h := hσ'x _ ⟨p, hpS, rfl⟩
      simp only [hGdef, comp_apply, id_eq] at h ⊢
      rw [h, cyl_zero_eq]
      exact (hrect x hx).symm
    · push_cast
      linarith [hx0.2, (Nat.cast_nonneg j' : (0 : ℝ) ≤ j')]
    · rcases lt_or_ge k.val a with hk | hk
      · have hk' : (k.val : ℝ) + 1 ≤ a := by exact_mod_cast hk
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [le_abs]
        left
        simp
        linarith [hx0.1]
      rcases lt_or_ge k.val (a + g) with hk₂ | hk₂
      · have h := hholes ⟨k.val - a, by omega⟩
        simp only [Nat.cast_sub hk] at h
        have hn : ‖(⟨(a : ℝ) + x 0, x 2⟩ : ℂ) - (k.val : ℂ)‖ ^ 2 =
            (x 0 - ((k.val : ℝ) - a)) ^ 2 + x 2 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp
          ring
        nlinarith [norm_nonneg ((⟨(a : ℝ) + x 0, x 2⟩ : ℂ) - (k.val : ℂ))]
      · have hk' : ((a : ℝ) + g) ≤ k.val := by exact_mod_cast hk₂
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [le_abs]
        right
        simp
        linarith [hx0.2]

end FieldTheoryResults.Orbifold

end

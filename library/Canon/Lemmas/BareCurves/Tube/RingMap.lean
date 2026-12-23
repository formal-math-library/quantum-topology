/-
Rings around closed braids are further parallel circles.
-/
import Canon.Lemmas.BareCurves.Tube.RingPush
import Canon.Lemmas.Braid.ClosedBraid.RotateWord
import Canon.Lemmas.Homfly.LinkingWord

/-!
# Rings as parallel circles

Link `j` parallel circles around a link in the thickened annulus that has a ring around it.  This
gives the same link in space as `j + 1` parallel circles and no ring.

## Main results

* `BareCurves.exists_linkingMap_ringed`: the maps that link parallel circles around a link.
-/

noncomputable section

namespace BareCurves

open Homfly hiding thickening
open Braid Function Homfly.Annulus Manifold Set SkeinCount
open Braid.ClosedBraid Braid.MeridianStrand

/-- The word read backwards has the inverse permutation. -/
theorem strandPerm_reverse {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    strandPerm w.reverse = (strandPerm w)⁻¹ := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.reverse_cons, strandPerm_append_singleton, ih, strandPerm_cons, mul_inv_rev]
    exact congrArg (· * _) (Equiv.swap_inv _ _).symm

/-- The first strand ends in the last slot. -/
theorem strandPerm_riseWord (j : ℕ) : strandPerm (riseWord j) 0 = Fin.last j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [riseWord, strandPerm_append_singleton, Equiv.Perm.mul_apply,
      show (0 : Fin (j + 1 + 1)) = Fin.castSucc 0 from rfl, strandPerm_map_liftLetter_castSucc, ih]
    exact Equiv.swap_apply_left _ _

/-- **Rings are parallel circles.** -/
theorem exists_linkingMap_ringed {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    ∃ G : ℕ → ClosedSkein region x v z →ₗ[R] ClosedSkein univ x v z,
      (∀ j, G j (ClosedSkein.mk x v z (ClosedLink.empty region)) = ClosedSkein.proj univ x v z
        (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
          (1 : BraidGroup j)) 1)) ∧
      (∀ (j m : ℕ) (β : BraidGroup (m + 1)), G j (braidClosure x v z β) =
        ClosedSkein.proj univ x v z
          (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
            (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
              linkingBraid m j)) 1)) ∧
      ∀ (j : ℕ) (l R' : ℝ) (D L : ClosedLink region), 0 < l → 0 < R' → 2 * l ^ 2 < R' ^ 2 →
        IsRinged l R' D L → G j (ClosedSkein.mk x v z L) = G (j + 1) (ClosedSkein.mk x v z D) := by
  -- the first strand comes last
  have hv : ∀ j, strandPerm ((riseWord j).reverse ++ riseWord j) = 1 := fun j => by
    rw [strandPerm_append, strandPerm_reverse, mul_inv_cancel]
  have hy : ∀ j, strandPerm (riseWord j ++ (riseWord j).reverse) = 1 := fun j => by
    rw [strandPerm_append, strandPerm_reverse, inv_mul_cancel]
  have hb : ∀ (j : ℕ) {u : List (Fin (j + 1 - 1) × Bool)} (_ : strandPerm u = 1)
      (e : Equiv.Perm (Fin (j + 1))) (k), ∃! c, (strandPerm u).SameCycle (e c) k :=
    fun j u hu e k => ⟨e.symm k, by simp [Equiv.Perm.SameCycle.refl], fun c hc => by
      rw [hu, Equiv.Perm.sameCycle_one] at hc
      rw [← hc, Equiv.symm_apply_apply]⟩
  have h₀ := fun j => isClosedBraidFrom_closedBraid _ _ (hb j (hv j) (strandPerm (riseWord j)))
  have h₁ := fun j => isClosedBraidFrom_closedBraid _ id (hb j (hy j) 1)
  choose E hE using fun j => exists_isTubularFamily (upright _ (IsClosedBraid.isBraided ⟨_, h₀ j⟩))
  have hK := fun j => (h₀ j).upright_isotopic_rotate (h₁ j)
  have hG := fun j => pushMap_linkingWord x v z (mk_linkingWord j).symm (hE j) (h₁ j) (hK j)
  refine ⟨fun j => (ClosedSkein.pushMap (hE j).1 x v z).toLinearMap
    (fun _ => braidClosure x v z (1 : BraidGroup 1)) 0, fun j => (hG j).1, fun j => (hG j).2,
    fun j l R' D L hl hR h hL => ?_⟩
  have hmk : ∀ j (D : ClosedLink region), (ClosedSkein.pushMap (hE j).1 x v z).toLinearMap
      (fun _ => braidClosure x v z (1 : BraidGroup 1)) 0 (ClosedSkein.mk x v z D) =
        ClosedSkein.mk x v z ((hE j).1.push (update (fun _ => coreCircle) 0 D)) := fun j D => by
    rw [MultilinearMap.toLinearMap_apply, ← ClosedSkein.pushMap_mk, braidClosure_one_strand]
    congr 1
    funext c
    exact (apply_update (fun _ => ClosedSkein.mk x v z) _ 0 D c).symm
  rw [hmk, hmk]
  refine ClosedSkein.mk_congr ?_
  -- the ring is a new strand
  set u := twisted (riseWord j) (Fin.last j) true with hu
  set w := (riseWord j).reverse.map liftLetter with hw
  have hwu : twisted ((riseWord j).reverse ++ riseWord j) (Fin.last j) true = w ++ u := by
    rw [hw, hu, twisted, twisted, List.map_append, List.append_assoc]
  have huw : riseWord (j + 1) ++ (riseWord (j + 1)).reverse = u ++ w := by
    simp [riseWord, hu, hw, twisted]
  have hs : ringSlots (strandPerm (riseWord j)) = strandPerm u := by
    funext c
    induction c using Fin.lastCases with
    | last => rw [ringSlots, Fin.lastCases_last]; exact (strandPerm_twisted_last _ _ _).symm
    | cast c =>
      rw [ringSlots, Fin.lastCases_castSucc]
      exact (strandPerm_twisted_castSucc _ _ _ _).symm
  have h1 : strandPerm (w ++ u) = 1 := Equiv.ext fun c => by
    rw [← hwu]
    induction c using Fin.lastCases with
    | last => exact strandPerm_twisted_last _ _ _
    | cast c => rw [strandPerm_twisted_castSucc, hv]; rfl
  obtain ⟨L₃, h₃, hK₃⟩ : ∃ (L₃ : _) (h₃ : IsClosedBraidFrom (u ++ w) id L₃),
      (upright _ (IsClosedBraid.isBraided ⟨_, h₀ (j + 1)⟩)).IsotopicB
        (upright L₃ (IsClosedBraid.isBraided ⟨_, h₃⟩)) := huw ▸ ⟨_, h₁ (j + 1), hK (j + 1)⟩
  have h₂ := isClosedBraidFrom_closedBraid (w ++ u) _ (hb (j + 1) h1 (strandPerm u))
  have h₄ := hK₃.trans (h₂.upright_isotopic_rotate h₃).symm
  generalize closedBraid _ _ _ = L₂ at h₂ h₄
  rw [← hwu, ← hs] at h₂
  refine (mk_push_ringed (by rw [hv]; rfl) (h₀ j) (strandPerm_riseWord j) h₂ (hE j) (hE (j + 1))
    (.refl _) h₄ hl hR h hL fun _ => coreCircle).trans
      (congrArg (fun D' => Quot.mk _ ((hE (j + 1)).1.push D')) (funext fun c => ?_))
  induction c using Fin.lastCases with
  | last => rw [Fin.lastCases_last, update_of_ne (Fin.last_pos.ne')]
  | cast c =>
    rw [Fin.lastCases_castSucc]
    by_cases hc : c = 0
    · subst hc; simp
    · simp [update_of_ne, hc]

end BareCurves

/-
Homotopy of gapped Hamiltonians on momentum space is an equivalence relation.
-/
import Canon.AltlandZirnbauer.MomentumPhases
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Path

/-!
# Homotopy of gapped Hamiltonians

Paths of gapped Hamiltonians that are constant near infinity can be reversed and joined, so that
homotopy is an equivalence relation among pairs on momentum space.

## Main result

* `AltlandZirnbauer.MomentumPair.equivalence_homotopic`
-/

open unitInterval

namespace AltlandZirnbauer.MomentumPair

variable {L : CartanLabel} {d : ℕ}

/-- **Homotopy is an equivalence relation** among gapped Hamiltonians on momentum space. -/
theorem equivalence_homotopic : Equivalence (@Homotopic L d) where
  refl := fun ⟨V, H, Hl, h, h', R, hR⟩ =>
    ⟨V, H.comp ⟨Prod.snd, continuous_snd⟩, .const _ Hl, fun _ => h, fun _ => h', R, fun _ => hR,
      rfl, rfl⟩
  symm := by
    rintro P Q ⟨V, H, Hl, h, h', R, hR, rfl, rfl⟩
    refine ⟨V, H.comp ⟨fun x => (σ x.1, x.2), by fun_prop⟩, Hl.comp ⟨σ, by fun_prop⟩,
      fun t => h (σ t), fun t => h' (σ t), R, fun t => hR (σ t), ?_, ?_⟩ <;>
    · congr 1
      · ext1 k
        exact congrArg (fun t => H (t, k)) (by simp)
      · exact congrArg Hl (by simp)
  trans := by
    rintro P Q S ⟨V, H, Hl, h, h', R, hR, rfl, rfl⟩ ⟨V', H₁, Hl₁, h₁, h₁', R₁, hR₁, e, rfl⟩
    injection e with e e₁ e₂
    subst e
    replace e₁ := eq_of_heq e₁
    replace e₂ := eq_of_heq e₂
    let i (s : I) : C(EuclideanSpace ℝ (Fin d), I × EuclideanSpace ℝ (Fin d)) :=
      (ContinuousMap.const _ s).prodMk (.id _)
    let F : (H.comp (i 0)).Homotopy (H.comp (i 1)) := ⟨H, fun _ => rfl, fun _ => rfl⟩
    let G : (H.comp (i 1)).Homotopy (H₁.comp (i 1)) :=
      ⟨H₁, fun k => (DFunLike.congr_fun e₁ k).symm, fun _ => rfl⟩
    let f : Path (Hl 0) (Hl 1) := ⟨Hl, rfl, rfl⟩
    let g : Path (Hl 1) (Hl₁ 1) := ⟨Hl₁, e₂.symm, rfl⟩
    have key (t : I) : (∃ s, (f.trans g t = Hl s) ∧ ∀ k, F.trans G (t, k) = H (s, k)) ∨
        ∃ s, (f.trans g t = Hl₁ s) ∧ ∀ k, F.trans G (t, k) = H₁ (s, k) := by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · exact .inl ⟨_, (Path.trans_apply ..).trans (dif_pos ht),
          fun k => (ContinuousMap.Homotopy.trans_apply ..).trans (dif_pos ht)⟩
      · exact .inr ⟨_, (Path.trans_apply ..).trans (dif_neg ht),
          fun k => (ContinuousMap.Homotopy.trans_apply ..).trans (dif_neg ht)⟩
    refine ⟨V, (F.trans G).toContinuousMap, (f.trans g).toContinuousMap, fun t => ?_, fun t => ?_,
      max R R₁, fun t k hk => ?_, ?_, ?_⟩
    · obtain ⟨s, -, hs⟩ | ⟨s, -, hs⟩ := key t
      · exact (funext hs : (fun k => F.trans G (t, k)) = _) ▸ h s
      · exact (funext hs : (fun k => F.trans G (t, k)) = _) ▸ h₁ s
    · obtain ⟨s, hs, -⟩ | ⟨s, hs, -⟩ := key t
      · exact (hs : (f.trans g).toContinuousMap t = _) ▸ h' s
      · exact (hs : (f.trans g).toContinuousMap t = _) ▸ h₁' s
    · obtain ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩ := key t
      · exact (hs' k).trans ((hR s k ((le_max_left ..).trans_lt hk)).trans hs.symm)
      · exact (hs' k).trans ((hR₁ s k ((le_max_right ..).trans_lt hk)).trans hs.symm)
    · congr 1
      · ext1 k
        exact ((F.trans G).apply_zero k).symm
      · exact (f.trans g).source.symm
    · congr 1
      · ext1 k
        exact ((F.trans G).apply_one k).symm
      · exact (f.trans g).target.symm

end AltlandZirnbauer.MomentumPair

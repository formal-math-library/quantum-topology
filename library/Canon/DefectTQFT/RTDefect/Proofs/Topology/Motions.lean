/-
Motions of compact spaces.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic

/-!
# Motions of compact spaces

The inverses of a motion of a compact space form a motion, the end of an isotopy relative to a
set is the end of a motion, and motions are carried along homeomorphisms.

## Main results

* `FieldTheoryResults.RTDefect.exists_motion_symm`, `FieldTheoryResults.RTDefect.exists_motion_of_isIsotopicToIdRel`,
  `FieldTheoryResults.RTDefect.exists_motion_conj`.
-/

open Set Function Topology
open DefectTQFT.RTDefect
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inverses of the times of a motion of a compact space form a motion. -/
theorem exists_motion_symm [CompactSpace X] [T2Space X] (m : Motion X) :
    ∃ m' : Motion X, ∀ s, m'.toHomeomorph s = (m.toHomeomorph s).symm := by
  let G : I × X ≃ I × X :=
    { toFun := fun p => (p.1, m.toHomeomorph p.1 p.2)
      invFun := fun p => (p.1, (m.toHomeomorph p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hG : Continuous G.symm := ((continuous_fst.prodMk m.continuous_uncurry).homeoOfEquivCompactToT2
    (f := G)).symm.continuous
  exact ⟨⟨fun s => (m.toHomeomorph s).symm, continuous_snd.comp hG,
    fun x => (m.toHomeomorph 0).symm_apply_eq.2 (m.zero_apply x).symm⟩, fun _ => rfl⟩

/-- The end of an isotopy relative to a set is the end of a motion. -/
theorem exists_motion_of_isIsotopicToIdRel {A : Set X} {f : X ≃ₜ X}
    (hf : Canon.IsIsotopicToIdRel A f) : ∃ m : Motion X, m.last = f := by
  obtain ⟨F, hF, hF0, hF1, -⟩ := hf
  have hF' : ∀ p, (F.symm p).1 = p.1 := fun p => by rw [← hF (F.symm p), F.apply_symm_apply]
  let Φ : I → X ≃ₜ X := fun s =>
    { toFun := fun x => (F (s, x)).2
      invFun := fun x => (F.symm (s, x)).2
      left_inv := fun x => by
        show (F.symm (s, (F (s, x)).2)).2 = x
        rw [show (s, (F (s, x)).2) = F (s, x) from Prod.ext (hF (s, x)).symm rfl, F.symm_apply_apply]
      right_inv := fun x => by
        show (F (s, (F.symm (s, x)).2)).2 = x
        rw [show (s, (F.symm (s, x)).2) = F.symm (s, x) from Prod.ext (hF' (s, x)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (F.continuous.comp (Continuous.prodMk_right s))
      continuous_invFun :=
        continuous_snd.comp (F.symm.continuous.comp (Continuous.prodMk_right s)) }
  exact ⟨⟨Φ, continuous_snd.comp F.continuous, fun x => congrArg Prod.snd (hF0 x)⟩,
    Homeomorph.ext fun x => congrArg Prod.snd (hF1 x)⟩

/-- A motion carried along a homeomorphism. -/
theorem exists_motion_conj (d : X ≃ₜ Y) (m : Motion Y) :
    ∃ m' : Motion X, ∀ s x, d (m'.toHomeomorph s x) = m.toHomeomorph s (d x) :=
  ⟨⟨fun s => d.trans ((m.toHomeomorph s).trans d.symm),
    d.symm.continuous.comp (m.continuous_uncurry.comp
      (continuous_fst.prodMk (d.continuous.comp continuous_snd))),
    fun x => d.symm_apply_eq.2 (m.zero_apply (d x))⟩, fun _ _ => d.apply_symm_apply _⟩

end FieldTheoryResults.RTDefect

end

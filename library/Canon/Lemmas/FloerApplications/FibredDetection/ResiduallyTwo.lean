/-
Free groups of any rank are residually finite two-groups.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Retraction
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Free groups are residually two

An element other than one of a free group, of any rank, survives in some finite `2`-group: only
finitely many free generators occur in it.

## Main results

* `FarFloer.FibredDetection.exists_finite_two_group_apply_ne_one`
-/

namespace FarFloer.FibredDetection

/-- A free group of any rank is residually a finite `2`-group. -/
theorem exists_finite_two_group_apply_ne_one {G : Type} [Group G] [IsFreeGroup G] {g : G}
    (hg : g ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : G →* P), IsPGroup 2 P ∧ σ g ≠ 1 := by
  classical
  let X := IsFreeGroup.Generators G
  -- finitely many free generators suffice for `g`
  obtain ⟨s, hs⟩ : ∃ s : Finset X, ∀ t : Finset X, s ⊆ t →
      IsFreeGroup.lift (fun x => if h : x ∈ t then FreeGroup.of (⟨x, h⟩ : t) else 1) g = 1 →
        g = 1 := by
    obtain ⟨w, rfl⟩ := (IsFreeGroup.toFreeGroup G).symm.surjective g
    obtain ⟨s, hw⟩ : ∃ s : Finset X, w ∈ Subgroup.closure (FreeGroup.of '' (s : Set X)) := by
      clear hg
      induction w using FreeGroup.induction_on with
      | C1 => exact ⟨∅, one_mem _⟩
      | of x => exact ⟨{x}, Subgroup.subset_closure ⟨x, by simp, rfl⟩⟩
      | inv_of x h => obtain ⟨s, h⟩ := h; exact ⟨s, inv_mem h⟩
      | mul a b ha hb =>
        obtain ⟨s, ha⟩ := ha
        obtain ⟨t, hb⟩ := hb
        exact ⟨s ∪ t, mul_mem (Subgroup.closure_mono (by simp [Set.image_union]) ha)
          (Subgroup.closure_mono (by simp [Set.image_union]) hb)⟩
    refine ⟨s, fun t hst h => ?_⟩
    let back : FreeGroup t →* G := FreeGroup.lift fun x => IsFreeGroup.of (x : X)
    let forth : G →* FreeGroup t :=
      IsFreeGroup.lift fun x => if h : x ∈ t then FreeGroup.of (⟨x, h⟩ : t) else 1
    have hfix : ∀ a ∈ Subgroup.closure (FreeGroup.of '' (s : Set X)),
        back (forth ((IsFreeGroup.toFreeGroup G).symm a)) = (IsFreeGroup.toFreeGroup G).symm a := by
      intro a ha
      refine MonoidHom.eqOn_closure
        (f := (back.comp forth).comp (IsFreeGroup.toFreeGroup G).symm.toMonoidHom)
        (g := (IsFreeGroup.toFreeGroup G).symm.toMonoidHom) ?_ ha
      rintro _ ⟨x, hx, rfl⟩
      have he : (IsFreeGroup.toFreeGroup G).symm (FreeGroup.of x) = IsFreeGroup.of x := rfl
      simp [back, forth, he, hst hx]
    rw [← hfix w hw, show forth _ = 1 from h, map_one]
  let forth : G →* FreeGroup s :=
    IsFreeGroup.lift fun x => if h : x ∈ s then FreeGroup.of (⟨x, h⟩ : s) else 1
  have hne : forth g ≠ 1 := fun h => hg (hs s subset_rfl h)
  obtain ⟨P, iP, fP, σ, hP, hσ⟩ :=
    TwistedAlexanderB.Detection.exists_isPGroup_apply_ne_one 2 hne
  exact ⟨P, iP, fP, σ.comp forth, hP, hσ⟩

end FarFloer.FibredDetection

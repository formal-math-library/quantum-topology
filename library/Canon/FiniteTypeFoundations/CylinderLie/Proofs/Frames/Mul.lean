/-
Products of frame forms.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.FrameClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Stack
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.StackCongr
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ComposedCaps
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.StackPairs
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder

/-!
# Products of frame forms

The product of the forms of two frames with caps is the stack of the frames with the caps side by
side under it.  The clasps of the stack differ from those of the frame of both families by clasps
of leaves of different families, so modulo the sum of the degrees the product is the form of the
braids side by side on the frame of both.

## Main results

* `FiniteTypeFoundations.CylinderLie.IsFramePlaces.besideSites`.
* `FiniteTypeFoundations.CylinderLie.exists_frameForm_mul`.
-/

open Braid

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- The places of two families side by side are consistent when each family's are. -/
theorem IsFramePlaces.besideSites {m n : ℕ} {col : Fin m → LeafSite g m}
    {col' : Fin n → LeafSite g n} (h : IsFramePlaces col) (h' : IsFramePlaces col') :
    IsFramePlaces (besideSites col col') := by
  intro a b σ hab
  induction a using Fin.addCases with
  | left a =>
    simp only [CylinderLie.besideSites, Fin.addCases_left] at hab
    cases hx : col a <;> simp only [hx, LeafSite.move, reduceCtorEq, LeafSite.pair.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨hne, hb⟩ := h _ _ _ hx
    exact ⟨fun e => hne (Fin.castAdd_injective _ _ e), by
      simp [CylinderLie.besideSites, hb, LeafSite.move]⟩
  | right a =>
    simp only [CylinderLie.besideSites, Fin.addCases_right] at hab
    cases hx : col' a <;> simp only [hx, LeafSite.move, reduceCtorEq, LeafSite.pair.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨hne, hb⟩ := h' _ _ _ hx
    exact ⟨fun e => hne (Fin.natAdd_injective _ _ e), by
      simp [CylinderLie.besideSites, hb, LeafSite.move]⟩

/-- **The product of two forms is the form on the frame of both**, modulo the sum of the
degrees. -/
theorem exists_frameForm_mul
    (i j : ℕ+) {m n : ℕ} {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
    {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)} {u v : Cylinder g}
    (hc : c ∈ pureLCS m i) (hd : d ∈ pureLCS n j)
    (hu : IsFrameForm col ↑c u) (hv : IsFrameForm col' ↑d v) :
    ∃ w : Cylinder g, IsFrameForm (besideSites col col') ↑(besideBraid c d) w ∧
      YEquivalent ((i : ℕ) + j) (u * v) w := by
  obtain ⟨R, X, hR, hX, hu⟩ := hu
  obtain ⟨R', Y, hR', hY, hv⟩ := hv
  obtain ⟨Rf, hRf⟩ := exists_isFrame _ (hR.1.besideSites hR'.1)
  have hXY : IsSlotCap ↑(besideBraid c d)
      (LagrangianClass.tensor X Y : LagrangianClass (m + n) 0) := hX.tensor hY
  have hf := hRf.2
  rw [frameCrossings_eq] at hf
  have key := withCap_stack_congr i j hc hd hXY (fun a => by simp [frameTwists])
    (isPlatClass_stack hR hR') hf
    (fun pq h => (List.mem_append.1 h).elim lt_of_mem_stackPairs lt_of_mem_framePairs)
    (stackBraid_mem_normalClosure col col')
  obtain ⟨M, hM, hMc⟩ := (u * v).2
  have e : (u * v).1 = (LagrangianClass.comp (withCap R' Y) (withCap R X)).1 :=
    (congrArg₂ CobordismClass.comp hv hu : CobordismClass.comp v.1 u.1 = _)
  rw [comp_withCap] at e
  obtain ⟨N, hN⟩ :=
    Quot.exists_rep (withCap Rf (LagrangianClass.tensor X Y : LagrangianClass (m + n) 0)).1
  have hMN : YkEquivalent ((i : ℕ) + j) (u * v).1 (Quot.mk _ N) := by rw [e, hN]; exact key
  exact ⟨.mk N ((hM.symm ▸ hMN : YkEquivalent _ (Quot.mk _ M) _).isHomologyCylinder hMc),
    ⟨Rf, _, hRf, hXY, hN⟩, hMN⟩

end FiniteTypeFoundations.CylinderLie

end

/-
Diagrams of slot caps.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SlotBraid
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.MoveValues
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BoundaryPairs
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.NoMaxima
import Canon.Lemmas.FiniteTypeFoundations.QTangle.StackDifference

/-!
# Diagrams of slot caps

The tangle of a slot cap is drawn, with any brackets on its top line, by a stack of a braid, the
conjugate of the slot's one, on a diagram of cups that all slot caps on as many arcs share.  It
has no circles, and the arcs begin and end at the standard places.

## Main results

* `FiniteTypeFoundations.exists_slotBraidDiagram`: the braid and its value.
* `FiniteTypeFoundations.IsSlotCap.exists_diagram`: the stack.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord Braid Braid.BraidGroup
open Autonomous.WordCat (Slab Gen IsPath isPath_append_iff)
open TangleB (RibbonCat FramedHom)

variable {m : ℕ}

theorem pairSigns_succ (m : ℕ) : pairSigns (m + 1) = pairSigns m ++ [true, false] := by
  simp [pairSigns, List.replicate_succ']

theorem getD_pairSigns (a : Fin m) : (pairSigns m).getD (2 * a) true = true := by
  obtain ⟨a, ha⟩ := a
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rw [pairSigns_succ]
    rcases Nat.lt_or_ge a m with h | h
    · rw [List.getD_append _ _ _ _ (by rw [length_pairSigns]; dsimp only; omega)]
      exact ih a h
    · rw [List.getD_append_right _ _ _ _ (by rw [length_pairSigns]; dsimp only; omega),
        length_pairSigns]
      simp [show 2 * a - 2 * m = 0 by omega]

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {w : NonAssocWord Unit} (hw : w.length = m)
include hw

theorem boundarySigns_bulletWord_eq : boundarySigns (bulletWord w) = pairSigns m := by
  rw [boundarySigns_bulletWord, hw]
  rfl

/-- **A braid on the legs of the cups** and its value. -/
theorem exists_slotBraidDiagram [NeZero (2 * m)] (hΦ : IsAssociator ℚ Φ)
    {W : List (Slab RibbonCat.sig)} (hW : IsPath (pairSigns m) W (pairSigns m))
    (hB : IsBraidWord W) (p : ↥(PureBraidGroup (2 * m)))
    (hp : wordBraid (σNat (2 * m)) W = (p : BraidGroup (2 * m))) :
    ∃ A : QTangleDecomposition (Fin (2 * m)), A.slabWord = W ∧ A.top = bulletWord w ∧
      A.bottom = bulletWord w ∧
      (∀ a, A.closed a = false ∧
        A.entryPlace a = ((pairSigns m).getD (a : ℕ) true, (a : ℕ)) ∧
        A.exitPlace a = (!(pairSigns m).getD (a : ℕ) true, (a : ℕ))) ∧
      A.withNu Φ A.numMinima = CompletedChordAlgebra.glue ℚ (fun a : Fin (2 * m) => (a, 0))
        (fun a : Fin (2 * m) => (pairSigns m).getD (a : ℕ) true)
        ((wordComb hΦ (2 * m) (bulletWord w) * strandsValue hΦ (2 * m) p *
          (wordComb hΦ (2 * m) (bulletWord w))⁻¹ :
            (CompletedChordAlgebra ℚ (Fin (2 * m)))ˣ) :
          CompletedChordAlgebra ℚ (Fin (2 * m))) := by
  have hs := boundarySigns_bulletWord_eq hw
  obtain ⟨n, A₀, hA₀, ht, hb⟩ := exists_slabWord_eq (t := bulletWord w) (b := bulletWord w)
    (W := W) (by rw [hs]; exact hW)
  have hsign : Level.signList (bulletWord w) = (pairSigns m).map not := by
    rw [← hs]; simp [boundarySigns, Function.comp_def]
  have hN : (Level.signList A₀.top).length = 2 * m := by
    rw [ht, hsign, List.length_map, length_pairSigns]
  obtain ⟨e₀, he₀, -⟩ := QTangleDecomposition.exists_strands_pure (D := A₀) hΦ (hA₀ ▸ hB) hN p
    (hA₀ ▸ hp)
  let A := A₀.renamed e₀.symm
  obtain ⟨e, he, hv⟩ := QTangleDecomposition.exists_strands_pure (D := A) hΦ
    (show IsBraidWord A₀.slabWord from hA₀ ▸ hB) hN p
    (show wordBraid _ A₀.slabWord = _ from hA₀ ▸ hp)
  have hup : ∀ a : Fin (2 * m), (!A.isUp (0, (a : ℕ))) = (pairSigns m).getD (a : ℕ) true := by
    intro a
    have h := QTangleDecomposition.isUp_boundary A true a
    simp only [if_true] at h
    rw [h, show A.top = bulletWord w from ht, hsign,
      List.getD_eq_getElem _ _ (by rw [List.length_map, length_pairSigns]; exact a.2),
      List.getD_eq_getElem _ _ (by rw [length_pairSigns]; exact a.2)]
    simp
  have he0 : ∀ a, e a = a := fun a => by
    obtain ⟨hc₁, h₁, -⟩ := he a
    obtain ⟨hc₂, h₂, -⟩ := he₀ a
    have hc₂' : A.closed a = false := hc₂
    refine A.eq_of_entryPlace_eq hc₁ hc₂' ?_
    have h₃ := (A₀.renamed_places e₀.symm (e₀ a)).1
    rw [e₀.symm_apply_apply] at h₃
    rw [h₁, show A.entryPlace a = A₀.entryPlace (e₀ a) from h₃, h₂]
    rfl
  refine ⟨A, hA₀, ht, hb, fun a => ?_, ?_⟩
  · obtain ⟨hc, h1, h2⟩ := he a
    rw [he0 a, hup a] at h1
    rw [he0 a, show A.isUp (0, (a : ℕ)) = !(pairSigns m).getD (a : ℕ) true by
      rw [← hup a, Bool.not_not]] at h2
    exact ⟨he0 a ▸ hc, h1, h2⟩
  · have h0 : ∀ x, A.numMinima x = 0 := fun x => by
      rw [QTangleDecomposition.numMinima_eq_countP,
        cupPoints_eq_nil fun l hl => QTangleDecomposition.isBraidWord_levelSlab
          (show IsBraidWord A.slabWord from show IsBraidWord A₀.slabWord from hA₀ ▸ hB) hl]
      rfl
    unfold QTangleDecomposition.withNu
    rw [hv]
    simp only [QTangleDecomposition.onComponent, h0, pow_zero, map_one, List.map_const',
      List.prod_replicate, one_pow, one_mul]
    rw [show (fun a : Fin (2 * m) => (e a, 0)) = fun a : Fin (2 * m) => (a, 0) from
        funext fun a => by rw [he0 a],
      show (fun a : Fin (2 * m) => !A.isUp (0, (a : ℕ))) = _ from funext hup,
      show A.top = bulletWord w from ht, show A.bottom = bulletWord w from hb]

/-- **The diagram of a slot cap**: a braid stacked on the cups. -/
theorem IsSlotCap.exists_diagram [NeZero (2 * m)] (hΦ : IsAssociator ℚ Φ)
    {c : ↥(PureBraidGroup m)} {X : LagrangianClass m 0}
    (hX : IsSlotCap (c : BraidGroup m) X) {nB : ℕ} (B : QTangleDecomposition (Fin nB))
    (hB : B.slabWord = cupSlabs m) (hBt : B.top = bulletWord w) (hBb : B.bottom = 1) :
    ∃ (A : QTangleDecomposition (Fin (2 * m))) (D : QTangleDecomposition (ArcIndex m 0 ⊕ Fin 0))
      (cD : ArcIndex m 0 ⊕ Fin 0 → List (Fin (2 * m) ⊕ Fin nB))
      (S : FramedTangleB (m + 0) 0),
      D.IsLinkedStack A B cD ∧ D.Presents (presentationComponents m 0 0) S ∧
      IsPresentedClass S X.1 ∧ D.top = bulletWord w ∧ D.bottom = 1 ∧
      (∀ x, D.closed x = false) ∧
      (∀ a, D.entryPlace (.inl a) = endPlace a false ∧ D.exitPlace (.inl a) = endPlace a true) ∧
      (∀ a, A.closed a = false ∧
        A.entryPlace a = ((pairSigns m).getD (a : ℕ) true, (a : ℕ)) ∧
        A.exitPlace a = (!(pairSigns m).getD (a : ℕ) true, (a : ℕ))) ∧
      A.withNu Φ A.numMinima = CompletedChordAlgebra.glue ℚ (fun a : Fin (2 * m) => (a, 0))
        (fun a : Fin (2 * m) => (pairSigns m).getD (a : ℕ) true)
        ((wordComb hΦ (2 * m) (bulletWord w) *
          strandsValue hΦ (2 * m) (pureConj (slabBraid (2 * m) (gatherLegs m))⁻¹
            (PureBraidGroup.inclLE (by omega) c)) * (wordComb hΦ (2 * m) (bulletWord w))⁻¹ :
            (CompletedChordAlgebra ℚ (Fin (2 * m)))ˣ) :
          CompletedChordAlgebra ℚ (Fin (2 * m))) := by
  obtain ⟨v, hv, c', S, D₀, hS, hP, hclass, hbot, hD₀, hW₀, he⟩ := hX
  set x := gatherLegs m ++ positions v ++ undoCrossings (gatherLegs m) with hx
  have hplat : platSlabs m 0 Fin.elim0 x = cupSlabs m ++ crossingSlabs x (pairSigns m) := by
    simp [platSlabs, cupSlabs]
  have hW : IsPath [] (cupSlabs m ++ crossingSlabs x (pairSigns m)) (pairSigns m) := hplat ▸ hW₀
  obtain ⟨M, hM, hWb⟩ := isPath_append_iff.mp hW
  obtain rfl : M = pairSigns m := isPath_target_eq hM (isPath_cupSlabs m)
  obtain ⟨A, hAW, hAt, hAb, hA, hAv⟩ := exists_slotBraidDiagram hw hΦ hWb
    (isBraidWord_crossingSlabs _ _)
    (pureConj (slabBraid (2 * m) (gatherLegs m))⁻¹ (PureBraidGroup.inclLE (by omega) c))
    (by rw [wordBraid_crossingSlabs _ (length_pairSigns m), slabBraid_slotCap (by omega) hv])
  obtain ⟨n, E, cE, hEs, hEW, hEt, hEb⟩ := QTangleDecomposition.exists_stack A B (hAb.trans hBt.symm)
  have hEbot : boundarySigns E.bottom = [] := by rw [hEb, hBb]; rfl
  have hEtop : boundarySigns E.top = pairSigns m := by
    rw [hEt, hAt, boundarySigns_bulletWord_eq hw]
  rw [hB, hAW] at hEW
  have hEW' : E.slabWord = platSlabs m 0 Fin.elim0 x := hEW.trans hplat.symm
  have hD₀top : boundarySigns D₀.top = pairSigns m :=
    isPath_target_eq (hbot ▸ D₀.isPath_slabWord) hD₀
  have hC : (FramedHom.stacking.wordClass D₀.slabWord hD₀).IsClassOf S :=
    (show ∀ (a b : List Bool) (_ : boundarySigns D₀.bottom = a) (_ : boundarySigns D₀.top = b)
        (h : IsPath a D₀.slabWord b), (FramedHom.stacking.wordClass D₀.slabWord h).IsClassOf S by
      rintro a b rfl rfl h
      exact hP.isClassOf_slabWord) _ _ hbot hD₀top hD₀
  rw [← FramedHom.Stacking.real_ofWord, he] at hC
  have hEpath : IsPath [] E.slabWord (pairSigns m) := hEW' ▸ hW₀
  obtain ⟨π, hπ⟩ := exists_renamed_presents_of_isClassOf (E := E) (h := hEpath)
    (by simp only [hEW', hx]; rfl) hEbot hEtop hC
  have hmax : ∀ s ∈ E.slabWord, ∀ b, s.gen ≠ Gen.cap (S := RibbonCat.sig) b := by
    intro s hs b hb
    rw [hEW] at hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
      simp at hb
    · obtain ⟨g, hg⟩ := isBraidWord_crossingSlabs _ _ s hs
      rw [hg] at hb
      simp at hb
  have hEc := QTangleDecomposition.closed_eq_false_of_noMaxima hmax
  obtain rfl : c' = 0 := by
    by_contra hne
    have h := hπ.closed_eq (π.symm (.inr ⟨0, Nat.pos_of_ne_zero hne⟩))
    rw [hEc, π.apply_symm_apply] at h
    exact Bool.noConfusion h
  let φ : Fin n ≃ ArcIndex m 0 ⊕ Fin 0 := π.trans (presentationComponents m 0 0).symm
  let D := E.renamed φ
  have hD : D.Presents (presentationComponents m 0 0) S := by
    have h := hπ.renamed φ
    rwa [show φ.symm.trans π = presentationComponents m 0 0 from Equiv.ext fun y => by
      simp [φ]] at h
  obtain ⟨cD, hcD⟩ := QTangleDecomposition.exists_isLinkedStack (D := D) (A := A) (B := B)
    hEs.levels hEs.top hEs.middle hEs.bottom
  exact ⟨A, D, cD, S, hcD, hD, hclass, hEt.trans hAt, hEb.trans hBb, fun _ => hEc _,
    fun a => ⟨hS.entryPlace_eq hD rfl, hS.exitPlace_eq hD rfl⟩, hA, hAv⟩

end FiniteTypeFoundations

end

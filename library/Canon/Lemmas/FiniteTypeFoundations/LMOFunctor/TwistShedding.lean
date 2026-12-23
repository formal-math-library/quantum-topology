import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StackedShedding
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StraightShedding
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle
import Canon.Lemmas.Tangle.Coloured.Support
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# The factorisation of a twist move sheds a circle

Two morphisms that differ by the factor `twistedCircle` beside straight strands are drawn by two
diagrams of which the first sheds a circle for the second, once the factor alone has such a diagram.

## Main results

* `FiniteTypeFoundations.IntegratesTwistedCircle`: what is asked of the factor.
* `FiniteTypeFoundations.exists_shedsCircle_factorisation`: the two diagrams.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open Autonomous.WordCat (Slab IsPath)
open CategoryTheory MonoidalCategory
open TangleB (RibbonCat)

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {ε : ℤ}

/-- On every word the twisted circle has a diagram with arcs running straight through, whose
circle integrates to `U±` times the empty series. -/
def IntegratesTwistedCircle (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) : Prop :=
  ∀ wb : NonAssocWord Bool, ∃ (m : ℕ) (T : QTangleDecomposition (Fin m ⊕ Fin 1)),
    T.top = wb ∧ T.bottom = wb ∧ T.closed = Sum.isRight ∧
    (∀ i, T.exitPlace (.inl i) = (!(T.entryPlace (.inl i)).1, (T.entryPlace (.inl i)).2)) ∧
    (∃ h : IsPath (S := RibbonCat.sig) (boundarySigns wb) T.slabWord (boundarySigns wb),
      RibbonCat.ofWord T.slabWord h = RibbonCat.twistedCircle ε (boundarySigns wb)) ∧
    IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
      (T.withNu Φ fun x => T.numMinima x + if Sum.isRight x then 1 else 0) (unknotFactor Φ ε) 1

/-- **The two diagrams of a factorised twist move.** -/
theorem exists_shedsCircle_factorisation (hG : IsGroupLike Φ) (hB2 : IntegratesTwistedCircle Φ ε)
    {v t w p : List Bool}
    (L : RibbonCat.ofList v ⟶ RibbonCat.ofList w ⊗ RibbonCat.ofList p)
    (U : RibbonCat.ofList w ⊗ RibbonCat.ofList p ⟶ RibbonCat.ofList t)
    {bb tb : NonAssocWord Bool} (hbb : boundarySigns bb = v) (htb : boundarySigns tb = t) :
    ∃ (n : ℕ) (D₁ : QTangleDecomposition (Fin n ⊕ Fin 1)) (D₀ : QTangleDecomposition (Fin n)),
      ShedsCircle Φ ε 0 D₁ D₀ ∧ SameEnds D₁ D₀ ∧ D₁.top = tb ∧ D₁.bottom = bb ∧ D₀.top = tb ∧
      D₀.bottom = bb ∧
      (∃ h : IsPath v D₁.slabWord t, RibbonCat.ofWord D₁.slabWord h =
        L ≫ RibbonCat.twistedCircle ε w ▷ RibbonCat.ofList p ≫ U) ∧
      ∃ h : IsPath v D₀.slabWord t, RibbonCat.ofWord D₀.slabWord h = L ≫ U := by
  subst hbb htb
  obtain ⟨wb, rfl⟩ := exists_boundarySigns_eq w
  obtain ⟨pb, rfl⟩ := exists_boundarySigns_eq p
  obtain ⟨m, T, hTt, hTb, hTc, hthrough, ⟨hTp, hTw⟩, hTint⟩ := hB2 wb
  obtain ⟨n, A, A', hA, hAw, hA'w, hAt, hAb, hA't, hA'b, hends⟩ :=
    exists_shedsCircle_straight hG T (hTt.trans hTb.symm) hTc hthrough hTint pb
  obtain ⟨WL, hL, eL⟩ := RibbonCat.exists_eq_ofWord
    (v := boundarySigns bb) (w := boundarySigns wb ++ boundarySigns pb) L
  obtain ⟨WU, hU, eU⟩ := RibbonCat.exists_eq_ofWord
    (v := boundarySigns wb ++ boundarySigns pb) (w := boundarySigns tb) U
  subst eL eU
  have hsig : boundarySigns (T.top * pb) = boundarySigns wb ++ boundarySigns pb := by
    rw [boundarySigns_mul, hTt]
  obtain ⟨a, DU, hDU, hDUt, hDUb⟩ := exists_slabWord_eq (t := tb) (b := T.top * pb) (W := WU)
    (by rw [hsig]; exact hU)
  obtain ⟨b, DL, hDL, hDLt, hDLb⟩ := exists_slabWord_eq (t := T.top * pb) (b := bb) (W := WL)
    (by rw [hsig]; exact hL)
  obtain ⟨n₁, M, M', hM, hMe, hMw, hM'w, hMt, hM't, hMb, hM'b⟩ := hA.exists_stack_below hG
    (fun x _ => (hends x).2) (hAt.trans hA't.symm) (hAb.trans hA'b.symm) DL (hAb.trans hDLt.symm)
  obtain ⟨n₂, D₁, D₀, hD, hDe, hDw, hD₀w, hDt, hD₀t, hDb, hD₀b⟩ := hM.exists_stack_above hG
    hMe (hMt.trans hM't.symm) (hMb.trans hM'b.symm) DU (hDUb.trans (hMt.trans hAt).symm)
  refine ⟨n₂, D₁, D₀, hD, hDe, hDt.trans hDUt, hDb.trans (hMb.trans hDLb), hD₀t.trans hDUt,
    hD₀b.trans (hMb.trans hDLb), ?_, ?_⟩
  · have hmid : IsPath (boundarySigns wb ++ boundarySigns pb)
        (T.slabWord.map (Slab.addRight (boundarySigns pb)))
        (boundarySigns wb ++ boundarySigns pb) := by
      have h := A.isPath_slabWord
      rwa [hAw, hAb, hAt, hsig] at h
    rw [hDw, hMw, hDL, hAw, hDU]
    refine ⟨(hL.append hmid).append hU, ?_⟩
    rw [RibbonCat.ofWord_append (hL.append hmid) hU, RibbonCat.ofWord_append hL hmid,
      RibbonCat.ofWord_map_addRight (boundarySigns pb) hTp hmid, hTw]
    exact Category.assoc _ _ _
  · rw [hD₀w, hM'w, hDL, hA'w, hDU, List.append_nil]
    exact ⟨hL.append hU, RibbonCat.ofWord_append hL hU⟩

end FiniteTypeFoundations

end

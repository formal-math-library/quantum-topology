import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.LastPair
import Canon.Lyubashenko.Proofs.Bichrome.CutValueAt

/-!
# The classes of closed cut words

A cut word with a pair of ends for each of some colours is closed by minima at all pairs, or by
minima at all pairs but the last and a coupon at the last one.

## Main results

* `DGGPR.sliced_platTrace`: minima at all pairs.
* `DGGPR.sliced_platTrace_lastPair`: a coupon at the last pair.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory Lyubashenko Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge (BracketedColour sliced line lineIso slices_forget_bracketWord
  sliced_rowsExpression sliced_eq_of_rowsValue_eq sliced_eq_forget forgetSlice forgetBox_eq)

noncomputable section

universe v u

namespace DGGPR

section Words

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Isotopic words have equivalent closures. -/
theorem equivalent_closeUp {c : κ} {w w' : List (Slice κ Coupon)}
    (h : WordIsotopic [(c, true)] [(c, true)] w w') :
    Equivalent (SlicedTangle.closeUp ⟨w, h.isPath_left⟩)
      (SlicedTangle.closeUp ⟨w', h.isPath_right⟩) := by
  obtain ⟨p₁, p₂, e⟩ := ((h.whisker [] [TangleEnd.flip (c, true)]).appendLeft
    (u := []) (v := [⟨[], .cup (c, true), []⟩]) ⟨rfl, rfl⟩).appendRight
      (u := []) (v := [⟨[], .cap (c, true), []⟩]) ⟨rfl, rfl⟩
  refine cast (congrArg₂ Equivalent (SlicedTangle.ext ?_) (SlicedTangle.ext ?_)) e <;>
    simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator]

/-- The minima of some pairs below those of others. -/
theorem pairCups_append : ∀ (cs cs' : List κ) (s : List (TangleEnd κ)),
    pairCups (Coupon := Coupon) (cs ++ cs') s = pairCups cs' s ++ pairCups cs (redPairs cs' ++ s)
  | [], _, _ => by simp [pairCups]
  | c :: cs, cs', s => by
    simp [pairCups, pairCups_append cs cs' s, redPairs_append]

end Words

section Sliced

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  [BraidedCategory K] [Canon.RibbonCategory K]

/-- The minimum to the left over a row of one downward end. -/
theorem sliced_nestedCup_down (c : K) :
    sliced (RibbonDiagramB.nestedCup (.of (c, false))) =
      generatorHom (Coupon := CouponColour K) (.cup (c, false)) := by
  refine Eq.trans ?_ (generatorHom_cup_down (Coupon := CouponColour K) c).symm
  rw [Canon.RibbonCategory.leftCoevaluation_eq, ← generatorHom_cup_up]
  show ((homMk (ofGenerator (.cup (c, true))) ≫ (β_ (RibbonDiagramB.OtherBridge.point (c, false))
    (RibbonDiagramB.OtherBridge.point (c, true))).inv) ≫
      (𝟙 (RibbonDiagramB.OtherBridge.point (c, false)) ⊗ₘ
        (RibbonCategory.twist (RibbonDiagramB.OtherBridge.point (c, true))).inv)) = _
  rw [id_tensorHom]
  exact Category.assoc _ _ _

/-- A little arc below a strand is a minimum. -/
theorem sliced_bottomArcs_one (A V : K) :
    sliced (bottomArcs 1 (fun _ => A) V) = homMk (X := ⟨[(V, true)]⟩)
      (Y := line (bottomRow 1 (fun _ => A) V))
        ⟨pairCups [A] [(V, true)], isPath_pairCups [A] [(V, true)]⟩ := by
  obtain ⟨h, hs⟩ := RibbonDiagramB.OtherBridge.sliced_struct_eq
    (λ_ (FreeMonoidalCategory.of (V, true))).inv
  refine (congrArg₂ (· ≫ ·) hs ((congrArg (· ⊗ₘ 𝟙 _) (sliced_nestedCup_down A)).trans
    (tensorHom_id _ _))).trans ?_
  erw [eqToHom_eq_homMk, homMk_comp]
  refine homMk_eq_of_slices ?_
  simp [SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator, pairCups, Slice.whisker,
    redPairs]
  rfl

end Sliced

section Closures

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  [BraidedCategory K] [Canon.RibbonCategory K]

/-- Forgetting rows keeps the closure of a word. -/
theorem map_forgetSlice_closeUp {c : K}
    (T : SlicedTangle K (BracketedColour K) [(c, true)] [(c, true)]) :
    T.closeUp.slices.map forgetSlice = [⟨[], .cup (c, true), []⟩] ++
      (T.slices.map forgetSlice).map (Slice.whisker · [] [TangleEnd.flip (c, true)]) ++
        [⟨[], .cap (c, true), []⟩] := by
  simp only [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
    List.map_append, List.map_map]
  rfl

/-- The slice of a coupon that makes a pair of ends below a strand. -/
abbrev pairCoupon {A V : K} (c : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => A) V)) :
    Slice K (CouponColour K) :=
  ⟨[], .coupon (s := [(V, true)]) (t := [(A, false), (A, true), (V, true)])
    (show CouponColour K (line (.of (V, true))).ends (line (bottomRow 1 (fun _ => A) V)).ends from
      (lineIso (.of (V, true))).hom ≫ c ≫ (lineIso (bottomRow 1 (fun _ => A) V)).inv), []⟩

/-- **Minima at all pairs**: the class of the closed graph of a cut word. -/
theorem sliced_platTrace {n : ℕ} {X : Fin n → K} {V : K}
    (W : SlicedTangle K (BracketedColour K) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)])
    {N : List (Slice K (CouponColour K))} (hN : W.slices.map forgetSlice = N)
    (hp : IsPath (redPairs (List.ofFn X) ++ [(V, true)]) N [(V, true)]) :
    sliced (Supplements.platTrace (cutExpression W)) = homMk (X := 𝟙_ _) (Y := 𝟙_ _)
      (SlicedTangle.closeUp ⟨pairCups (List.ofFn X) [(V, true)] ++ N,
        (isPath_pairCups _ _).append hp⟩) := by
  subst hN
  refine (sliced_eq_forget (rowsValue_closure_bottomArcs W)).trans (homMk_eq_of_slices ?_)
  refine (map_forgetSlice_closeUp _).trans ?_
  rw [List.map_append, map_forgetSlice_pairCups]
  simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator]

/-- **A coupon at the last pair** and minima at the other ones. -/
theorem sliced_platTrace_lastPair {m : ℕ} {X : Fin (m + 1) → K} {V : K}
    (c : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => X (Fin.last m)) V))
    (W : SlicedTangle K (BracketedColour K) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)])
    {N : List (Slice K (CouponColour K))} (hN : W.slices.map forgetSlice = N)
    (hp : IsPath (redPairs (List.ofFn fun j => X j.castSucc) ++
      [(X (Fin.last m), false), (X (Fin.last m), true), (V, true)]) N [(V, true)]) :
    sliced (Supplements.platTrace ((lastPair m X c).comp (cutExpression W))) =
      homMk (X := 𝟙_ _) (Y := 𝟙_ _) (SlicedTangle.closeUp ⟨pairCoupon c ::
        (pairCups (List.ofFn fun j => X j.castSucc)
          [(X (Fin.last m), false), (X (Fin.last m), true), (V, true)] ++ N),
        ⟨rfl, (isPath_pairCups _ _).append hp⟩⟩) := by
  subst hN
  have hW : IsPath (redPairs (List.ofFn fun j => X j.castSucc) ++
      [(X (Fin.last m), false), (X (Fin.last m), true), (V, true)]) W.slices [(V, true)] := by
    refine cast (congrArg (IsPath · _ _) ?_) W.isPath
    rw [List.ofFn_succ_last, redPairs_append]
    simp [redPairs]
  refine (sliced_eq_forget (rowsValue_closure_lastPair m X c W hW)).trans (homMk_eq_of_slices ?_)
  refine (map_forgetSlice_closeUp _).trans ?_
  rw [List.map_cons, List.map_append, map_forgetSlice_pairCups]
  have hc : forgetSlice ⟨[], .coupon (s := [(V, true)])
      (t := [(X (Fin.last m), false), (X (Fin.last m), true), (V, true)])
        ⟨.of (V, true), bottomRow 1 (fun _ => X (Fin.last m)) V, rfl, rfl, c⟩, []⟩ = pairCoupon c :=
    congrArg (fun g => (⟨[], Generator.coupon g, []⟩ : Slice K (CouponColour K)))
      (forgetBox_eq (X := .of (V, true)) (Y := bottomRow 1 (fun _ => X (Fin.last m)) V) c)
  rw [hc]
  simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator]

end Closures

end DGGPR

end

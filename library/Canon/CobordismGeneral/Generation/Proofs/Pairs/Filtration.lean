import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Pairs.Attached
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachSlots

/-!
# A step of the filtration by pairs

The step of index `k` first allows Morse points of index `k`, then births of indices `k - 1` and
`k`.  When configurations of cancelling pairs attach the Morse points by their first cells, their
long cells move through one birth, and the bordisms that are one allowed part at the births
include locally in the next class, the configurations make the step from the class before to the
next one, provided that the families with the form of a birth compare as the cylinders say.

## Main results

* `CobordismGeneral.Generation.filtration_le_beforeBirths`: the middle of a step.
* `CobordismGeneral.Generation.isWeakEquivalence_attachComparison_of_star`: the comparison.
* `CobordismGeneral.Generation.isPairAttached_filtration_of`: the step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Generation

/-- The bordisms before the step of index `k` are among those of its middle. -/
theorem filtration_le_beforeBirths (n k : ℕ) :
    filtration n k ≤ criticalSub fun J ↦ J.IsBeforeBirths k :=
  criticalSub_mono fun J h ↦ by
    obtain ⟨i, rfl, hi⟩ := h
    exact hi.isBeforeBirths

section Comparison

variable {N : ℕ} {d₀ : Index N} {t : Sub (corep d₀)} {F : Diagram N} {V U W : Sub F} {S : SSet.{0}}

/-- A simplex of a cell with parameters lies over a part when one of its images does. -/
theorem mem_boxSub_of_map {d : Index N} {l l' : SimplexCategoryᵒᵖ}
    (f : l ⟶ l') (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l)
    (h : (t.boxSub (⊥ : S.Subcomplex)).Mem (((corep d₀ ⋙ tensorRight S).obj d).map f z)) :
    (t.boxSub (⊥ : S.Subcomplex)).Mem z :=
  Or.inl ((Sub.mem_degree_iff z.1 _ _).1 (h.resolve_right id))

/-- **The comparison of the moving long cells from the star families.** At an index let a part
cover the larger class with the middle one, let its families of the small class include in it by
a weak equivalence and let the starts of the cells map by one onto its families of the middle
class outside the small one.  Then the comparison is a weak equivalence there. -/
theorem isWeakEquivalence_attachComparison_of_star (hVU : V ≤ U) (hUW : U ≤ W)
    (H : (corep d₀ ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶ F)
    (hW : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : (((corep d₀ ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      W.Mem ((H.app d).app l z))
    (hbd : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : (((corep d₀ ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      t.Mem z.1.1 → V.Mem ((H.app d).app l z))
    (hfinish : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l), V.Mem (((finish _ ≫ H).app d).app l z))
    (hU : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : (((corep d₀ ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      U.Mem ((H.app d).app l z) → (Sub.cylinderEnds (t.boxSub (⊥ : S.Subcomplex))).Mem z)
    (hstart : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l),
      V.Mem (((start _ ≫ H).app d).app l z) → t.Mem z.1)
    (d : Index N) {Z E : (F.obj d).Subcomplex} (hcov : Z ⊔ U.set d = W.set d)
    (hEmem : ∀ {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      z ∈ E.obj l ↔ z ∈ Z.obj l ∧ U.Mem z ∧ ¬ V.Mem z)
    (hcell : ∀ {l : SimplexCategoryᵒᵖ}
      (z : (((corep d₀ ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      ¬ t.Mem z.1.1 → (H.app d).app l z ∈ Z.obj l)
    (hA : Canon.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (show Z ⊓ V.set d ≤ Z from inf_le_left)))
    (hE : Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage E ((start _ ≫ H).app d))) :
    Canon.IsWeakEquivalence ((Sub.attachComparison H hUW hW).app d) :=
  Sub.isWeakEquivalence_attachComparison_of_cylinder (t.boxSub (⊥ : S.Subcomplex)) hVU hUW H hW
    (fun z h ↦ hbd z (h.resolve_right id)) hfinish hU (fun f z h ↦ mem_boxSub_of_map f z h)
    (fun z h ↦ Or.inl (hstart z h)) d hcov hEmem (fun z h ↦ hcell z fun ht ↦ h (Or.inl ht)) hA hE

end Comparison

variable {n k : ℕ} {O Cl L B K : Diagram (n + 1)} {S : SSet.{0}}
  {lu : O ⟶ Cl} {bu : Cl ⟶ B} {lo : O ⟶ L} {bo : L ⟶ B}
  {Bd : Sub K} {wb wl : Bd.toDiagram ⟶ O} {cb : K ⟶ Cl} {cl : K ⟶ L}
  {W : Sub (fieldBord (labelType (n + 1)))}

/-- **The step of index `k` attaches pairs.** Given configurations with parameters in the middle
class whose old data lie in the class before, with first cells attaching the middle class, long
cells moving in the class `W` of one allowed part, which includes locally in the next class, and
the comparison at each index, the configurations are attached to reach the next class. -/
theorem isPairAttached_filtration_of [Mono bu] (hbu : IsLocal bu) (hlb : lo ≫ bo = lu ≫ bu)
    (hbox : IsPushout wb Bd.ι lu cb) (hlong : IsPushout wl Bd.ι lo cl)
    {w : O ⋙ tensorRight S ⟶ (filtration n k).toDiagram}
    (hUW : criticalSub (fun J ↦ J.IsBeforeBirths k) ≤ W) (hWF : W ≤ filtration n (k + 1))
    (hWloc : IsLocal (Sub.homOfLE hWF))
    (C : B ⋙ tensorRight S ⟶ (criticalSub fun J ↦ J.IsBeforeBirths k).toDiagram)
    (hC : Functor.whiskerRight (lu ≫ bu) (tensorRight S) ≫ C =
      w ≫ Sub.homOfLE (filtration_le_beforeBirths n k))
    (hattach : ∃ (P : Diagram (n + 1))
        (w₀ : Bd.toDiagram ⋙ tensorRight S ⟶ (filtration n k).toDiagram)
        (a : (filtration n k).toDiagram ⟶ P) (c : K ⋙ tensorRight S ⟶ P)
        (e : P ⟶ (criticalSub fun J ↦ J.IsBeforeBirths k).toDiagram),
      IsPushout w₀ (Functor.whiskerRight Bd.ι (tensorRight S)) a c ∧ IsLocal e ∧
        a ≫ e = Sub.homOfLE (filtration_le_beforeBirths n k) ∧
          c ≫ e = Functor.whiskerRight (cb ≫ bu) (tensorRight S) ≫ C)
    (H : (K ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶ fieldBord (labelType (n + 1)))
    (hstart : start _ ≫ H = Functor.whiskerRight (cl ≫ bo) (tensorRight S) ≫ C ≫
      (criticalSub fun J ↦ J.IsBeforeBirths k).ι)
    (hW : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((K ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l), W.Mem ((H.app d).app l z))
    (hbd : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((K ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      Bd.Mem z.1.1 → (filtration n k).Mem ((H.app d).app l z))
    (hfinish : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : ((K ⋙ tensorRight S).obj d).obj l),
      (filtration n k).Mem (((finish _ ≫ H).app d).app l z))
    (hU : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((K ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l),
      (criticalSub fun J ↦ J.IsBeforeBirths k).Mem ((H.app d).app l z) →
        (Sub.cylinderEnds (Bd.boxSub (⊥ : S.Subcomplex))).Mem z)
    (hcomp : ∀ d, Canon.IsWeakEquivalence ((Sub.attachComparison H hUW hW).app d)) :
    IsPairAttached w (Functor.whiskerRight lo (tensorRight S))
      (Functor.whiskerRight bo (tensorRight S))
      (Sub.homOfLE (monotone_filtration (Nat.le_succ k))) :=
  (isPairAttached_of_cylinder hbu hlb hbox hlong (filtration_le_beforeBirths n k) hUW C hC hattach
    H hstart hW hbd hfinish hU hcomp).homOfLE_trans hWloc

end CobordismGeneral.Generation

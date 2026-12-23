/-
Neighbouring pairs of a component exchanged are composites of standard cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.SelfSwaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.IntervalMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Separation
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Insert
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Segments
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Twist

/-!
# Exchanged pairs of a component

The loop of the handle `j + 2` is a handle inserted before it, the twisted tube and the one after
it removed.  An exchange of the pairs `j` and `j + 1` carries the handles inserted and removed to
other places and the tube to twists of the component, so it is a composite of handles inserted
and removed at places and twists of the component, and so is its inverse.

## Main results

* `Push.exists_swapAt_standard`: an exchange and its inverse on the surface.
* `Push.LoopSwap.exists_composite`: exchanges among the pairs of a component are composites of
  standard cells on merged states.
* `Push.hasLoopSwapCells`: so `HasLoopSwapCells` holds.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open BordismPresentation.MappingClass
open BordismPresentation.StandardSquare (insertHandle removeHandle)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Algebra

variable {C₀ : Type*} [Category C₀] {X S : C₀} (C : X ≅ S) (b : S ≅ S) {A f : X ⟶ X} {w : S ⟶ S}

/-- A cell solved from a composite with a cell of invertible value in front. -/
theorem value_solve_front (hA : A ≫ C.hom = C.hom ≫ b.hom) (h : A ≫ f ≫ C.hom = C.hom ≫ w) :
    f ≫ C.hom = C.hom ≫ b.inv ≫ w := by
  have e : A = C.hom ≫ b.hom ≫ C.inv := by
    rw [← Category.assoc, ← hA, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e] at h
  simp only [Category.assoc, cancel_epi] at h
  rw [← h, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- A cell solved from a composite with a cell of invertible value behind. -/
theorem value_solve_behind (hA : A ≫ C.hom = C.hom ≫ b.hom) (h : f ≫ A ≫ C.hom = C.hom ≫ w) :
    f ≫ C.hom = C.hom ≫ w ≫ b.inv := by
  rw [hA] at h
  rw [← Category.assoc C.hom w, ← h]
  simp

end Algebra

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw)
  {hR : D.IsRibbon} (hD : D.IsModular) {q : ℕ}

/-- Cells of the pairs and twists of segments read on the surface compose. -/
theorem componentState_comp {a b c : ℕ} {ps : List (Fin q × Fin q)}
    {x : (⟨q + 1, PUnit.unit, loops q a ++ olderPairs ps⟩ : State.{u} []).value D ⟶
      (⟨q + 1, PUnit.unit, loops q b ++ olderPairs ps⟩ : State.{u} []).value D}
    {y : (⟨q + 1, PUnit.unit, loops q b ++ olderPairs ps⟩ : State.{u} []).value D ⟶
      (⟨q + 1, PUnit.unit, loops q c ++ olderPairs ps⟩ : State.{u} []).value D}
    {α : surface D a ⟶ surface D b} {β : surface D b ⟶ surface D c}
    (hx : x ≫ (componentState D h b (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h a (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        α ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)
    (hy : y ≫ (componentState D h c (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h b (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        β ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D) :
    (x ≫ y) ≫ (componentState D h c (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h a (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        (α ≫ β) ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D := by
  rw [Category.assoc, hy, reassoc_of% hx, comp_whiskerRight]

variable (hl : HasLayerLaws.{w, v, u₁, u} D) (he : HasEndsLaws.{w, v, u₁, u} D)
  (hnat : (ColourMap.pair D (0 : Fin (q + 1)) 0).IsNatural D.assoc D.leftUnit)
  (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
  (hA : Forest.Respects (Forest.absorb D.mul D.leftUnit (q + 1) 0)
    ((Forest.cupCarries D.unit (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    (Forest.Carries.id (Forest.act D.mul (q + 1) 0)))
  (hM : Forest.Respects (Forest.merge D.mul D.assoc (q + 1) 0)
    ((Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).shift.comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    ((Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)))
  (hspan : ∀ (g : ℕ) (ps : List (Fin q × Fin q)),
    (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
        (componentFront h q g ps) ≤
      (componentTwists D hR g).map
        (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)))
  (hjoin : ∀ (g k : ℕ) (ps : List (Fin q × Fin q)), 1 ≤ k → k < g →
    afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)
        (surfaceHom D g (joinAt D g k (joinTube D hR))) ∈
      (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
        (componentFront h q g ps))
include hD hl he hnat hP ht hT hA hM hspan hjoin

/-- **An exchange of two pairs of a component and its inverse on the surface** are composites of
standard cells. -/
theorem exists_swapAt_standard {g j : ℕ} (hj : j + 2 ≤ g) (ps : List (Fin q × Fin q)) :
    ∃ ψ ψ' : surface D g ⟶ surface D g,
      (∀ hs, IsComposite D (IsStandardCell D hR) (hs := g :: hs) (hs' := g :: hs)
          (ψ ▷ StandardHandle.closed D hs) ∧
        IsComposite D (IsStandardCell D hR) (hs := g :: hs) (hs' := g :: hs)
          (ψ' ▷ StandardHandle.closed D hs)) ∧
      loopsCell.{w, v, u₁, u} [] ps (swapAt D q g j).hom ≫
          (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
        (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
          ψ ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ∧
      loopsCell.{w, v, u₁, u} [] ps (swapAt D q g j).inv ≫
          (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
        (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
          ψ' ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  let V := (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D
  let C := fun n => componentState D h n (⟨q, PUnit.unit, ps⟩ : State.{u} [])
  let E := fun {a b : ℕ} (κ : pairsRun D (loops q a) ⟶ pairsRun D (loops q b)) =>
    loopsCell.{w, v, u₁, u} [] ps κ
  let b := surfaceHom D (g + 1) (torusAt D (g + 1) (j + 1 + 1) (Position.loopTwist hD))
  let T := surfaceHom D (g + 2) (joinAt D (g + 2) (j + 1 + 1) (joinTube D hR))
  have hb : b ∈ componentTwists D hR (g + 1) :=
    Subgroup.subset_closure ⟨_, .inr (.inr (.inr ⟨_, Position.loopTwist_hom hD, rfl⟩))⟩
  -- the twisted tube, on the pairs
  obtain ⟨x, hx, ex⟩ := hjoin (g + 2) (j + 1 + 1) ps (by omega) (by omega)
  let z := endsHom D (loops q (g + 2) ++ olderPairs ps) (L := ([] : List PUnit.{u + 1}))
    PUnit.unit ((regroup D ps (g + 2) []).comp (endsBehind D (olderPairs ps) _) x)
  have hz : z ∈ rowLoops D ps (g + 2) ([] : List PUnit.{u + 1}) :=
    ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have ez : ∀ {w : Aut ((⟨q + 1, PUnit.unit, loops q (g + 2) ++ olderPairs ps⟩ :
        State.{u} []).value D)} {y : Aut (surface D (g + 2))},
      carryHom (C (g + 2)) w = afterHom (surface D (g + 2)) V y →
      w.hom ≫ (C (g + 2)).hom = (C (g + 2)).hom ≫ y.hom ▷ V := by
    intro w y e
    have e' : (C (g + 2)).inv ≫ w.hom ≫ (C (g + 2)).hom = y.hom ▷ V :=
      (carryHom_hom _ _).symm.trans (congrArg Iso.hom e)
    rw [← e', Iso.hom_inv_id_assoc]
  have eJ : (z⁻¹).hom ≫ (C (g + 2)).hom = (C (g + 2)).hom ≫ T⁻¹.hom ▷ V := by
    refine ez ?_
    rw [map_inv, map_inv]
    exact congrArg Inv.inv ex
  -- carried by the exchange
  obtain ⟨z', hz', hcomm⟩ := rowLoops_swapAt hl he ps (g + 2) j (by omega)
    ([] : List PUnit.{u + 1}) (inv_mem hz)
  obtain ⟨_, ⟨x', hx', rfl⟩, rfl⟩ := hz'
  obtain ⟨y, hy, ey⟩ := hspan (g + 2) ps ⟨x', hx', rfl⟩
  have eJ' := ez (y := y) ey.symm
  have ins := fun k => componentState_insertRun h ps hP ht hT hA hM hD.1 (g + 1) k
  have rem := fun k => componentState_removeRun h ps hP ht hT hA hM hD.1 (g + 1) k
  have value : ∀ (i k : ℕ) {m : Aut ((⟨q + 1, PUnit.unit, loops q (g + 2) ++ olderPairs ps⟩ :
        State.{u} []).value D)} {μ : surface D (g + 2) ⟶ surface D (g + 2)},
      m.hom ≫ (C (g + 2)).hom = (C (g + 2)).hom ≫ μ ▷ V →
      (E (insertRun D q (g + 1) i) ≫ m.hom ≫ E (removeRun D q (g + 1) k)) ≫ (C (g + 1)).hom =
        (C (g + 1)).hom ≫
          (insertHandle D (g + 1) i ≫ μ ≫ removeHandle D (g + 1) k) ▷ V :=
    fun i k _ _ hm => componentState_comp h (ins i) (componentState_comp h hm (rem k))
  have hA₁ := value (j + 1) (j + 1 + 1) eJ
  have hA₂ := value (j + 1 + 1) (j + 1) eJ
  have bA : b.hom = insertHandle D (g + 1) (j + 1) ≫ T⁻¹.hom ≫
      removeHandle D (g + 1) (j + 1 + 1) :=
    surface_dehnTwistA (Position.loopTwist_hom hD) (by omega)
  have bB : b.hom = insertHandle D (g + 1) (j + 1 + 1) ≫ T⁻¹.hom ≫
      removeHandle D (g + 1) (j + 1) :=
    surface_dehnTwistA_back (Position.loopTwist_hom hD) (by omega)
  rw [← bA] at hA₁
  rw [← bB] at hA₂
  let σ := swapAt D q (g + 1) j
  let τ := swapAt D q (g + 2) j
  have Ecomp : ∀ {a b c : ℕ} (κ : pairsRun D (loops q a) ⟶ pairsRun D (loops q b))
      (κ' : pairsRun D (loops q b) ⟶ pairsRun D (loops q c)), E (κ ≫ κ') = E κ ≫ E κ' :=
    fun κ κ' => loopsCell_comp ps κ κ'
  have hcomm' : (z⁻¹).hom ≫ E τ.hom =
      E τ.hom ≫ (endsHom D (loops q (g + 2) ++ olderPairs ps) (L := ([] : List PUnit.{u + 1}))
        PUnit.unit ((regroup D ps (g + 2) []).comp (endsBehind D (olderPairs ps) _) x')).hom :=
    hcomm
  have first := value_solve_front (C (g + 1)) (whiskerRightIso b V) (f := E σ.hom) hA₁ (w :=
      (insertHandle D (g + 1) j ≫ y.hom ≫ removeHandle D (g + 1) (j + 1 + 1)) ▷ V) (by
    refine Eq.trans ?_ (value j (j + 1 + 1) eJ')
    rw [← insertRun_swapAt hnat (g + 1) j (by omega), Ecomp]
    simp only [Category.assoc]
    rw [← reassoc_of% Ecomp (removeRun D q (g + 1) (j + 2)) σ.hom,
      removeRun_swapAt_before (g + 1) j (by omega), Ecomp]
    simp only [Category.assoc]
    rw [reassoc_of% hcomm']
    rfl)
  have pass : E σ.inv ≫ E (insertRun D q (g + 1) (j + 2)) =
      E (insertRun D q (g + 1) (j + 2)) ≫ E τ.inv := by
    rw [← Ecomp, ← Ecomp]
    refine congrArg E ?_
    rw [Iso.inv_comp_eq, ← Category.assoc, ← insertRun_swapAt_before (g + 1) j (by omega),
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have undo : E τ.inv ≫ E τ.hom = 𝟙 _ := by
    rw [← Ecomp, Iso.inv_hom_id]
    exact loopsCell_id ps (g + 2)
  have second := value_solve_behind (C (g + 1)) (whiskerRightIso b V) (f := E σ.inv) hA₂ (w :=
      (insertHandle D (g + 1) (j + 1 + 1) ≫ y.hom ≫ removeHandle D (g + 1) j) ▷ V) (by
    refine Eq.trans ?_ (value (j + 1 + 1) j eJ')
    rw [← swapAt_removeRun hnat (g + 1) j (by omega), Ecomp]
    simp only [Category.assoc]
    rw [reassoc_of% pass, reassoc_of% hcomm', reassoc_of% undo]
    rfl)
  refine ⟨b.inv ≫ insertHandle D (g + 1) j ≫ y.hom ≫ removeHandle D (g + 1) (j + 1 + 1),
    (insertHandle D (g + 1) (j + 1 + 1) ≫ y.hom ≫ removeHandle D (g + 1) j) ≫ b.inv,
    fun hs => ?_, first.trans ?_, second.trans ?_⟩
  · have twist : ∀ {n : ℕ} {e : Aut (surface D n)}, e ∈ componentTwists D hR n →
        IsComposite D (IsStandardCell D hR) (hs := n :: hs) (hs' := n :: hs)
          (e.hom ▷ StandardHandle.closed D hs) :=
      fun he => IsComposite.single (IsStandardCell.twist _ _ he)
    have hi := fun {k : ℕ} (hk : k ≤ g + 1) => isComposite_insertHandle (hR := hR) hD hs hk
    have hr := fun {k : ℕ} (hk : k ≤ g + 1) => isComposite_removeHandle (hR := hR) hD hs hk
    constructor
    · rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
      exact (twist (e := b⁻¹) (inv_mem hb)).comp
        ((hi (by omega)).comp ((twist hy).comp (hr (by omega))))
    · rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
      exact ((hi (by omega)).comp ((twist hy).comp (hr (by omega)))).comp
        (twist (e := b⁻¹) (inv_mem hb))
  · exact congrArg (fun z => _ ≫ z) (comp_whiskerRight _ _ _).symm
  · exact congrArg (fun z => _ ≫ z) (comp_whiskerRight _ _ _).symm

/-- **An exchange among the pairs of a component is a composite of standard cells**, with its
inverse, on the merged states behind it. -/
theorem LoopSwap.exists_composite {g : ℕ} {lam : pairsRun D (loops q g) ≅ pairsRun D (loops q g)}
    (hlam : LoopSwap D g lam) (k : List (Fin q)) :
    ∃ φ : StandardHandle.closed D (g :: handleCounts q k) ≅
        StandardHandle.closed D (g :: handleCounts q k),
      (pairsCell.{w, v, u₁, u}
          (ps' := loops q g ++ (loopsOf k).map fun x => (x.1.succ, x.2.succ))
          (pairsRunAppend D (loops q g) ((loopsOf k).map fun x => (x.1.succ, x.2.succ)) ≪≫
            whiskerRightIso lam _ ≪≫ (pairsRunAppend D _ _).symm)).hom ≫
          (componentState D h g (⟨q, PUnit.unit, loopsOf k⟩ : State.{u} []) ≪≫
            whiskerLeftIso _ (mergedIso D h q k)).hom =
        (componentState D h g (⟨q, PUnit.unit, loopsOf k⟩ : State.{u} []) ≪≫
            whiskerLeftIso _ (mergedIso D h q k)).hom ≫ φ.hom ∧
      IsComposite D (IsStandardCell D hR) φ.hom ∧ IsComposite D (IsStandardCell D hR) φ.inv := by
  obtain ⟨j, hj, rfl⟩ := hlam.exists_swapAt
  obtain ⟨ψ, ψ', hc, e, e'⟩ :=
    exists_swapAt_standard h hD hl he hnat hP ht hT hA hM hspan hjoin hj (loopsOf k)
  let P := pairsCell.{w, v, u₁, u}
    (ps' := loops q g ++ (loopsOf k).map fun x => (x.1.succ, x.2.succ))
    (pairsRunAppend D (loops q g) ((loopsOf k).map fun x => (x.1.succ, x.2.succ)) ≪≫
      whiskerRightIso (swapAt D q g j) _ ≪≫ (pairsRunAppend D _ _).symm)
  let Q := componentState D h g (⟨q, PUnit.unit, loopsOf k⟩ : State.{u} []) ≪≫
    whiskerLeftIso _ (mergedIso D h q k)
  have read : ∀ {s : (⟨q + 1, PUnit.unit, loops q g ++ olderPairs (loopsOf k)⟩ :
        State.{u} []).value D ⟶
      (⟨q + 1, PUnit.unit, loops q g ++ olderPairs (loopsOf k)⟩ : State.{u} []).value D}
      {χ : surface D g ⟶ surface D g},
      s ≫ (componentState D h g (⟨q, PUnit.unit, loopsOf k⟩ : State.{u} [])).hom =
        (componentState D h g (⟨q, PUnit.unit, loopsOf k⟩ : State.{u} [])).hom ≫
          χ ▷ (⟨q, PUnit.unit, loopsOf k⟩ : State.{u} []).value D →
      Q.inv ≫ s ≫ Q.hom = χ ▷ StandardHandle.closed D (handleCounts q k) := by
    intro s χ hχ
    rw [Iso.inv_comp_eq]
    simp only [Q, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [reassoc_of% hχ, ← whisker_exchange]
  refine ⟨Q.symm ≪≫ P ≪≫ Q, ?_, ?_, ?_⟩
  · exact (Iso.hom_inv_id_assoc Q _).symm
  · refine (congrArg (fun z => IsComposite D (IsStandardCell D hR) (hs := g :: handleCounts q k)
      (hs' := g :: handleCounts q k) z) ?_).mpr (hc _).1
    exact read e
  · refine (congrArg (fun z => IsComposite D (IsStandardCell D hR) (hs := g :: handleCounts q k)
      (hs' := g :: handleCounts q k) z) ?_).mpr (hc _).2
    refine (Category.assoc _ _ _).trans (read ?_)
    refine Eq.trans ?_ e'
    refine congrArg (fun z => z ≫ _) ?_
    exact congrArg (fun z => _ ◁ z ▷ _) (by simp)

omit hnat hP ht hT hA hM hspan hjoin

/-- **The exchanges among the pairs of components are standard**, once the merge and absorption
respect passages and twists of segments of a row are those of its component. -/
theorem hasLoopSwapCells
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
    (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
    (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
    (hA : ∀ (q : ℕ) (x c : Fin q), Forest.Respects (Forest.absorb D.mul D.leftUnit q c)
      ((Forest.cupCarries D.unit (Forest.act D.mul q x)).comp
        (Forest.pass D.mul D.assoc D.braid q x c))
      (Forest.Carries.id (Forest.act D.mul q x)))
    (hM : ∀ (q : ℕ) (x c : Fin q), Forest.Respects (Forest.merge D.mul D.assoc q c)
      ((Forest.pass D.mul D.assoc D.braid q x c).shift.comp
        (Forest.pass D.mul D.assoc D.braid q x c))
      ((Forest.pantsCarries D.mul (Forest.act D.mul q x)).comp
        (Forest.pass D.mul D.assoc D.braid q x c)))
    (hspan : ∀ (q g : ℕ) (ps : List (Fin q × Fin q)),
      (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
          (componentFront h q g ps) ≤
        (componentTwists D hR g).map
          (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)))
    (hjoin : ∀ (q g : ℕ) (ps : List (Fin q × Fin q)) (j : ℕ), j + 1 < g →
      componentFront.{w, v, u₁, u} h q g ps (joinElement
          (newestInterval D (newestEnds q g ([] : List PUnit.{u + 1}))) j) =
        afterHom (surface D g) _ (surfaceHom D g (joinAt D g (g - 1 - j) (joinTube D hR)))) :
    HasLoopSwapCells.{w, v, u₁, u} D hR h := by
  intro q g lam hlam k
  refine hlam.exists_composite h hD hl he (hnat 0) hP ht hT (hA (q + 1) 0 0) (hM (q + 1) 0 0)
    (hspan q) (fun g i ps hi hig => ⟨_, ?_, (hjoin q g ps (g - 1 - i) (by omega)).trans
      (by rw [show g - 1 - (g - 1 - i) = i by omega])⟩) k
  have mem : ∀ s t, newestInterval D (newestEnds q g ([] : List PUnit.{u + 1})) s t ∈
      segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1}))) :=
    intervalTwist_mem _
  simp only [SetLike.mem_coe, joinElement, skipElement]
  repeat' first
    | exact mem _ _
    | apply mul_mem
    | apply inv_mem

end BordismPresentation.Push

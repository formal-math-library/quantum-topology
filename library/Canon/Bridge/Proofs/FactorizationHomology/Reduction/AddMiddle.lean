/-
Putting an empty surface without marks between two members of a family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedBeside
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PairSelections

/-!
# No surface between two members

Two marked surfaces are three with nothing in the middle; the morphisms out of three restrict to
the morphisms of the two outer members.

* `FactorizationHomology.Bridge.addMiddle` and its composites.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

variable {A B A' B' M : MarkedPointSurface.{w + 1}} {D D' : Surface.{w + 1} false}

/-- The components of putting nothing between two members. -/
def addMiddleComponent (A B : MarkedPointSurface.{w + 1}) (D : Surface.{w + 1} false) :
    ∀ i : Fin 2, (markedPair A B).fam.2 i ⟶
      (markedTriple A (unmarked D) B).fam.2 ((![0, 2] : Fin 2 → Fin 3) i)
  | 0 => 𝟙 A
  | 1 => 𝟙 B

/-- Two members, as three with nothing in the middle. -/
def addMiddle (A B : MarkedPointSurface.{w + 1}) (D : Surface.{w + 1} false) :
    markedPair A B ⟶ markedTriple A (unmarked D) B :=
  ⟨Fam.Hom.ofIndexed (X := (markedPair A B).fam) (Y := (markedTriple A (unmarked D) B).fam)
      ![0, 2] (addMiddleComponent A B D) (fun _ => injective_markedForget_map _)
      fun i i' h _ _ => by
        obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt h
        exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 3) ≠ 2 by decide) _ _,
    fun j q hq => by
      fin_cases j
      exacts [⟨(0 : Fin 2), 𝟙 A, rfl, hits_id A q hq⟩, absurd hq (Finset.notMem_empty _),
        ⟨(1 : Fin 2), 𝟙 B, rfl, hits_id B q hq⟩]⟩

theorem addMiddle_inertTo_two (A B : MarkedPointSurface.{w + 1}) (D : Surface.{w + 1} false) :
    addMiddle A B D ≫ inertTo (markedTriple A (unmarked D) B) (2 : Fin 3) =
      inertTo (markedPair A B) (1 : Fin 2) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _
    · exact comp_member_self _

theorem addMiddle_keepFirstTwo (A B : MarkedPointSurface.{w + 1}) (D : Surface.{w + 1} false) :
    addMiddle A B D ≫ keepFirstTwo A (unmarked D) B =
      inertTo (markedPair A B) (0 : Fin 2) ≫ addEmpty A D :=
  markedHom_ext fun i => by
    refine Eq.trans ?_ (congrArg (fun F : (markedPair A B).fam ⟶ (markedOne A).fam =>
      Fam.compComponent (F.1 i) (addEmpty A D).1.1) (inertTo_val _ _)).symm
    fin_cases i <;> rfl

theorem addMiddle_discBeside (g : D ⟶ D') :
    addMiddle A B D ≫ discBeside A B g = addMiddle A B D' := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 3), f⟩ :
      Fam.Component (markedPair A B).fam (markedTriple A (unmarked D') B).fam (0 : Fin 2)))
      (Category.id_comp (𝟙 A))
  · exact congrArg (fun f => (Sum.inr ⟨(2 : Fin 3), f⟩ :
      Fam.Component (markedPair A B).fam (markedTriple A (unmarked D') B).fam (1 : Fin 2)))
      (Category.id_comp (𝟙 B))

theorem addMiddle_joinFirst (f : A ⟶ A') (g : unmarked D ⟶ A') (h : B ⟶ B') (hd hc₁ hc₂ hf hh) :
    addMiddle A B D ≫ joinFirst f g h hd hc₁ hc₂ = pairMap f h hf hh := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 2), f⟩ :
      Fam.Component (markedPair A B).fam (markedPair A' B').fam (0 : Fin 2))) (Category.id_comp f)
  · exact congrArg (fun f => (Sum.inr ⟨(1 : Fin 2), f⟩ :
      Fam.Component (markedPair A B).fam (markedPair A' B').fam (1 : Fin 2))) (Category.id_comp h)

theorem addMiddle_joinLast (f : A ⟶ A') (g : unmarked D ⟶ B') (h : B ⟶ B') (hd hc₁ hc₂ hf hh) :
    addMiddle A B D ≫ joinLast f g h hd hc₁ hc₂ = pairMap f h hf hh := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 2), f⟩ :
      Fam.Component (markedPair A B).fam (markedPair A' B').fam (0 : Fin 2))) (Category.id_comp f)
  · exact congrArg (fun f => (Sum.inr ⟨(1 : Fin 2), f⟩ :
      Fam.Component (markedPair A B).fam (markedPair A' B').fam (1 : Fin 2))) (Category.id_comp h)

theorem addMiddle_tripleTo (f : A ⟶ M) (g : unmarked D ⟶ M) (h : B ⟶ M) (hfg hfh hgh hc hc') :
    addMiddle A B D ≫ tripleTo f g h hfg hfh hgh hc = pairTo f h hfh hc' := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ :
      Fam.Component (markedPair A B).fam (markedOne M).fam (0 : Fin 2))) (Category.id_comp f)
  · exact congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ :
      Fam.Component (markedPair A B).fam (markedOne M).fam (1 : Fin 2))) (Category.id_comp h)

end FactorizationHomology.Bridge

end

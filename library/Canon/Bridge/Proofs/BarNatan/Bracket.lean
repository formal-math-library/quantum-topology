/-
The formal bracket of a link diagram, in the two parts of the library.
-/
import Canon.Bridge.Proofs.BarNatan.StateSaddle
import Canon.Bridge.Proofs.BarNatan.UpToSign
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering

/-!
# The formal bracket of a link diagram

The bracket of an oriented tangle diagram without ends, read over the undotted category, is the
bracket of the code of its link diagram, the state `s` going to the set of crossings where `s`
holds.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.bracketIso`: the isomorphism of the two complexes.
* `BarNatan.OrientedTangleDiagram.bracketIso_hom_f`, `bracketIso_hom_f_ne`: its entries.
-/

namespace CategoryTheory.Mat_

variable {C : Type*} [Category C] [Preadditive C]

/-- Complexes of columns whose summands correspond along bijections, by isomorphisms carrying
the entries of one differential to those of the other, are isomorphic. -/
theorem exists_complexIso_of_entries {K L : CochainComplex (Mat_ C) ℤ}
    (e : ∀ r, (K.X r).ι ≃ (L.X r).ι) (F : ∀ r i, (K.X r).X i ≅ (L.X r).X (e r i))
    (h : ∀ r i j, (F r i).hom ≫ L.d r (r + 1) (e r i) (e (r + 1) j) =
      K.d r (r + 1) i j ≫ (F (r + 1) j).hom) :
    ∃ g : K ≅ L, (∀ r i, g.hom.f r i (e r i) = (F r i).hom) ∧
      ∀ r i j, j ≠ e r i → g.hom.f r i j = 0 := by
  classical
  have hex := fun r => exists_diagonal (K.X r) (fun i => (L.X r).X (e r i)) (F r)
  choose f hdiag hoff using hex
  have hex' := fun r => exists_reindex (L.X r) (e r)
  choose f' hre hre' using hex'
  have key : ∀ r i j, (f r ≪≫ f' r).hom i j = (F r i).hom ≫ (f' r).hom i j := fun r i j =>
    (comp_apply (f r).hom (f' r).hom i j).trans ((Finset.sum_eq_single i
      (fun z _ hz => (congrArg (· ≫ _) (hoff r i z (Ne.symm hz))).trans Limits.zero_comp)
      (fun h => absurd (Finset.mem_univ _) h)).trans (congrArg (· ≫ _) (hdiag r i)))
  have hon : ∀ r i, (f r ≪≫ f' r).hom i (e r i) = (F r i).hom := fun r i =>
    (key r i _).trans ((congrArg (_ ≫ ·) (hre r i)).trans (Category.comp_id _))
  have hz : ∀ r i j, j ≠ e r i → (f r ≪≫ f' r).hom i j = 0 := fun r i j hj =>
    (key r i j).trans ((congrArg (_ ≫ ·) (hre' r i j hj)).trans Limits.comp_zero)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun r => f r ≪≫ f' r) ?_, hon, hz⟩
  rintro r _ (rfl : r + 1 = _)
  refine hom_ext _ _ fun i y => ?_
  obtain ⟨j, rfl⟩ := (e (r + 1)).surjective y
  refine (comp_apply _ _ i _).trans (Eq.trans ?_ (comp_apply _ _ i _).symm)
  rw [Finset.sum_eq_single (e r i)
      (fun z _ hz' => by rw [hz r i z hz', Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single j
      (fun z _ hz' => by
        rw [hz (r + 1) z _ fun h' => hz' ((e (r + 1)).injective h').symm, Limits.comp_zero])
      (fun h => absurd (Finset.mem_univ _) h), hon, hon]
  exact h r i j

end CategoryTheory.Mat_

namespace BarNatan.OrientedTangleDiagram

open CategoryTheory
open Canon.UnorientedVirtualTangleDiagram (stateSmoothing edgeEntry)

variable (T : OrientedTangleDiagram [])

/-- The code has the negative crossings of the diagram. -/
theorem numNegative_linkTangle : T.linkTangle.numNegative = T.numNegative := by
  have key : ∀ c : Fin T.numCrossings,
      T.linkTangle.isPositive c = false ↔ T.sign c = -1 := by
    intro c
    have ho : (toPD T).oddOver c = T.oddOver c := by
      simp [Diagram.PD.oddOver, toPD, Diagram.PD.overOfOdd]
    show ((T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) != (toPD T).oddOver c) = false ↔ _
    rw [ho, sign]
    split <;> simp_all
  unfold Canon.VirtualTangleDiagram.numNegative numNegative
  exact Finset.card_equiv (Equiv.refl (Fin T.numCrossings)) fun c =>
    ⟨fun h => (@Finset.mem_filter _ _ _ _ _).2
        ⟨Finset.mem_univ _, (key c).1 ((@Finset.mem_filter _ _ _ _ _).1 h).2⟩,
      fun h => (@Finset.mem_filter _ _ _ _ _).2
        ⟨Finset.mem_univ _, (key c).2 ((@Finset.mem_filter _ _ _ _ _).1 h).2⟩⟩

/-- The states are the sets of crossings. -/
def stateEquiv : T.State ≃ Finset (Fin T.numCrossings) where
  toFun := T.stateSet
  invFun B c := decide (c ∈ B)
  left_inv s := T.decide_mem_stateSet s
  right_inv B := by ext c; simp

theorem card_stateSet (s : T.State) : (T.stateSet s).card = cubeHeight s :=
  rfl

/-- The states listed in a column of the bracket are the layer of the code of that degree. -/
noncomputable def columnEquiv (so : LinearOrder T.State) (r : ℤ) :
    Fin (cubeLayer T.Crossing T.numNegative r).card ≃ T.linkTangle.Layer r :=
  (letI := so; ((cubeLayer T.Crossing T.numNegative r).orderIsoOfFin rfl).toEquiv).trans
    (T.stateEquiv.subtypeEquiv fun s => by
      simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and,
        numNegative_linkTangle]
      show _ ↔ ((T.stateSet s).card : ℤ) - _ = r
      rw [card_stateSet]
      omega)

variable (hD : T.linkTangle.IsPlanar) (so : LinearOrder T.State)

/-- The bracket of the diagram, read over the undotted category. -/
noncomputable abbrev undottedBracket : CochainComplex (Mat_ (Canon.BarNatan.UndottedCob ℤ 0)) ℤ :=
  komToUndotted.obj ((toKob 0).obj (khovanovBracket T Fin.instLinearOrder so))

theorem komToUndotted_toKob_d {K : Kom (Mat_ (Free ℤ (Cob3 0)))} (r r' : ℤ)
    (a : (K.obj.X r).ι) (b : (K.obj.X r').ι) :
    (komToUndotted.obj ((toKob 0).obj K)).d r r' a b =
      toUndotted.map ((Cob3l.quotient 0).map (K.obj.d r r' a b)) :=
  rfl

theorem undottedBracket_d (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card)
    (b : Fin (cubeLayer T.Crossing T.numNegative (r + 1)).card) :
    (T.undottedBracket so).d r (r + 1) a b =
      toUndotted.map ((Cob3l.quotient 0).map (cubeEdge T.cubeFreeMap Fin.instLinearOrder
        (cubeVertex so T.numNegative r a) (cubeVertex so T.numNegative (r + 1) b))) := by
  have h : (khovanovBracket T Fin.instLinearOrder so).obj.d r (r + 1) =
      cubeD T.cubeFreeMap Fin.instLinearOrder so T.numNegative r :=
    CochainComplex.of_d _ _ r
  exact (komToUndotted_toKob_d (K := khovanovBracket T Fin.instLinearOrder so) r (r + 1) a b).trans
    (congrArg (fun f => toUndotted.map ((Cob3l.quotient 0).map f)) (congrFun (congrFun h a) b))

/-- The bracket of the diagram and the bracket of its code are isomorphic, the entry from a state
to its set being `smoothingIso`. -/
theorem exists_bracketIso :
    ∃ g : T.undottedBracket so ≅ T.linkTangle.bracket ℤ hD,
      (∀ r a, g.hom.f r a (T.columnEquiv so r a) =
          (T.smoothingIso hD (cubeVertex so T.numNegative r a)).hom) ∧
        ∀ r a (B : T.linkTangle.Layer r), B ≠ T.columnEquiv so r a → g.hom.f r a B = 0 :=
  Mat_.exists_complexIso_of_entries (K := T.undottedBracket so) (L := T.linkTangle.bracket ℤ hD)
    (T.columnEquiv so) (fun r a => T.smoothingIso hD (cubeVertex so T.numNegative r a))
    fun r a b => by
      refine Eq.trans (congrArg ((T.smoothingIso hD (cubeVertex so T.numNegative r a)).hom ≫ ·)
        (Canon.VirtualTangleDiagram.bracketAlong_d hD (fun _ => Equiv.refl _) r
          (T.columnEquiv so r a) (T.columnEquiv so (r + 1) b))) ?_
      refine Eq.trans ?_
        (congrArg (· ≫ (T.smoothingIso hD (cubeVertex so T.numNegative (r + 1) b)).hom)
          (T.undottedBracket_d so r a b)).symm
      exact smoothingIso_hom_comp_edgeEntry hD (cubeVertex so T.numNegative r a)
        (cubeVertex so T.numNegative (r + 1) b)

/-- The bracket of a diagram, read over the undotted category, is the bracket of its code. -/
noncomputable def bracketIso : T.undottedBracket so ≅ T.linkTangle.bracket ℤ hD :=
  (T.exists_bracketIso hD so).choose

theorem bracketIso_hom_f (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card) :
    (T.bracketIso hD so).hom.f r a (T.columnEquiv so r a) =
      (T.smoothingIso hD (cubeVertex so T.numNegative r a)).hom :=
  (T.exists_bracketIso hD so).choose_spec.1 r a

theorem bracketIso_hom_f_ne (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card)
    (B : T.linkTangle.Layer r) (h : B ≠ T.columnEquiv so r a) :
    (T.bracketIso hD so).hom.f r a B = 0 :=
  (T.exists_bracketIso hD so).choose_spec.2 r a B h

end BarNatan.OrientedTangleDiagram

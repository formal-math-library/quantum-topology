/-
Intervals of grids times unions of cubes.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.GridIntervals
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ModuleCubesEdges

/-!
# Intervals of grids times cubes are the products of grids with cubes

The intervals of a grid, one in each member, times families of unions of cubes are, after
renaming the cubes, the products of grids with these families.

## Main results

* `FieldTheoryResults.DefectTriple.toRectHom_gridPair`: on morphisms, the two products agree.
-/

open CategoryTheory Simplicial Opposite FactorizationHomology InfinityCat ChainFactorization
open InfinityCat.OperadicNerve

noncomputable section

namespace FieldTheoryResults.DefectTriple

open HalfIntervals

variable {n m l : ℕ} {k k' : Fin m → CubeObj n} {a a' : Fin l → CubeObj n}

/-- A family of unions of cubes by its members. -/
abbrev cubesOf (k : Fin m → CubeObj n) : CubeObj.Families n :=
  ⟨m, k⟩

/-- A component between renamed members. -/
def renameComponent (hk : k = k') (ha : a = a') {z : Fin m}
    (c : Fam.Component (cubesOf k) (cubesOf a) z) : Fam.Component (cubesOf k') (cubesOf a') z :=
  match c with
  | Sum.inl u => Sum.inl u
  | Sum.inr ⟨j, f⟩ => Sum.inr ⟨j, eqToHom (congrFun hk.symm z) ≫ f ≫ eqToHom (congrFun ha j)⟩

/-- A morphism between families with renamed members, member by member. -/
theorem component_conj (hk : k = k') (ha : a = a')
    (H : cubesOf k ⟶ cubesOf a) (z : Fin m) :
    (eqToHom (congrArg cubesOf hk.symm) ≫ H ≫ eqToHom (congrArg cubesOf ha)).1 z =
      renameComponent hk ha (H.1 z) := by
  subst hk ha
  have e : eqToHom (congrArg cubesOf (rfl : k = k)) ≫ H ≫
      eqToHom (congrArg cubesOf (rfl : a = a)) = H :=
    (Category.id_comp _).trans (Category.comp_id _)
  refine (congrArg (fun F : cubesOf k ⟶ cubesOf a => F.1 z) e).trans ?_
  rcases H.1 z with u | ⟨j, f⟩
  · rfl
  · exact congrArg (fun g => (Sum.inr ⟨j, g⟩ : PUnit.{1} ⊕ (Σ j, (k z ⟶ a j))))
      ((Category.id_comp _).trans (Category.comp_id f)).symm

/-- An embedding between renamed unions of cubes, point by point. -/
theorem map_conj {x x' y y' : CubeObj n} (h : x' = x) (h' : y = y') (f : x ⟶ y)
    (p : Fin x'.down × Cube n) :
    (eqToHom h ≫ f ≫ eqToHom h').1.map p =
      (Fin.cast (congrArg ULift.down h') (f.1.map (Fin.cast (congrArg ULift.down h) p.1, p.2)).1,
        (f.1.map (Fin.cast (congrArg ULift.down h) p.1, p.2)).2) := by
  subst h h'
  exact congrArg (fun φ => φ.1.map p) ((Category.id_comp _).trans (Category.comp_id f))

variable {d : ℕ} {g g' : CubeGrid.{1} 1} {Y Y' : CubeObj.Families d}

/-- The product of a dropped interval with anything is dropped. -/
theorem slot_eq_inl_left {X X' : Families} {F : X ⟶ X'} {G : Y ⟶ Y'} {q : Fin X.1 × Fin Y.1}
    {u : PUnit.{1}} (hF : F.1 q.1 = Sum.inl u) :
    (intervalCubes d).slot (hE := HalfCubes.continuous_comp (d := d)) F G q =
      Sum.inl PUnit.unit := by
  simp [PairingData.slot, hF]

/-- The product of anything with a dropped member is dropped. -/
theorem slot_eq_inl_right {X X' : Families} {F : X ⟶ X'} {G : Y ⟶ Y'} {q : Fin X.1 × Fin Y.1}
    {u : PUnit.{1}} (hG : G.1 q.2 = Sum.inl u) :
    (intervalCubes d).slot (hE := HalfCubes.continuous_comp (d := d)) F G q =
      Sum.inl PUnit.unit := by
  rcases hF : F.1 q.1 with v | p <;> simp [PairingData.slot, hF, hG]

/-- A member of the intervals of a grid is one interval. -/
theorem card_gridFamilies (g : CubeGrid.{1} 1) (i : Fin (DeltaN.numCells g.shape)) :
    memberCard (gridModulesFunctor.obj g) i = 1 := by
  have : Unique {p : Fin (DeltaN.numCells g.shape) // p = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun p => Subtype.ext p.2⟩
  exact @Nat.card_unique {p : Fin (DeltaN.numCells g.shape) // p = i} _ _

/-- The members of the product of the intervals of a grid with a family. -/
abbrev gridPairMember (g : CubeGrid.{1} 1) (Y : CubeObj.Families d)
    (z : Fin (DeltaN.numCells g.shape * Y.1)) : CubeObj (d + 1) :=
  ULift.up (Y.2 (finProdFinEquiv.symm z).2).down

/-- The product of the intervals of a grid with a family has as many cubes in a member as the
family. -/
theorem gridPairMember_eq (g : CubeGrid.{1} 1) (Y : CubeObj.Families d) :
    ((forgetFamilies d).obj ((intervalCubes d).famObj (gridFamilies.obj g) Y)).2 =
      gridPairMember g Y := by
  refine funext fun z => ULift.ext _ _ ?_
  show memberCard (gridModulesFunctor.obj g) _ * _ = _
  exact (congrArg (· * _) (card_gridFamilies g _)).trans (one_mul _)

/-- The renamed product of the intervals of a grid with a family. -/
theorem gridPair_obj_eq (g : CubeGrid.{1} 1) (Y : CubeObj.Families d) :
    (forgetFamilies d).obj ((intervalCubes d).famObj (gridFamilies.obj g) Y) =
      cubesOf (gridPairMember g Y) :=
  congrArg cubesOf (gridPairMember_eq g Y)

/-- The product of a morphism of grids, as intervals, with a morphism of families, with renamed
cubes. -/
def gridPair (γ : g ⟶ g') (G : Y ⟶ Y') :
    cubesOf (gridPairMember g Y) ⟶ cubesOf (gridPairMember g' Y') :=
  eqToHom (gridPair_obj_eq g Y).symm ≫
    (forgetFamilies d).map ((intervalCubes d).famHom (gridFamilies.map γ) G) ≫
    eqToHom (gridPair_obj_eq g' Y')

/-- A component of the renamed product. -/
theorem gridPair_apply (γ : g ⟶ g') (G : Y ⟶ Y') (z : Fin (DeltaN.numCells g.shape * Y.1)) :
    (gridPair γ G).1 z = renameComponent (gridPairMember_eq g Y) (gridPairMember_eq g' Y')
      (((forgetFamilies d).map ((intervalCubes d).famHom (gridFamilies.map γ) G)).1 z) :=
  component_conj (gridPairMember_eq g Y) (gridPairMember_eq g' Y') _ z

/-- **The renamed product of the intervals of a morphism of grids with a morphism of families is
the product of the morphism of grids with it.** -/
theorem toRectHom_gridPair (γ : g ⟶ g') (G : Y ⟶ Y') :
    (CubeObj.toRectHom (gridPair γ G)).1 =
      prodHom γ (CubeObj.toRectHom G).1 (CubeObj.toRectHom G).2 := by
  refine Subtype.ext (funext fun (z : Fin (DeltaN.numCells g.shape * Y.1)) => ?_)
  change CubeObj.toSlot ((gridPair γ G).1 z) =
    FrFam.Slot.ofOption (Y := prodFam (DeltaN.numCells g'.shape) (CubeObj.toRect Y').1)
      (prodIndex γ (CubeObj.toRectHom G).1 z)
      (prodData g g' (CubeObj.toRectHom G).1 (CubeObj.toRectHom G).2 z)
  have hidx : Fam.Hom.index (gridHom γ) = Grid.cells.map γ := (represents_gridHom γ).1
  rw [gridPair_apply]
  let φ : Fam.Component ((intervalCubes d).famObj (hE := HalfCubes.continuous_comp (d := d))
      (intervals (gridModulesFunctor.obj g)) Y)
      ((intervalCubes d).famObj (intervals (gridModulesFunctor.obj g')) Y') z →
      FrFam.Slot ((prodFam (DeltaN.numCells g.shape) (CubeObj.toRect Y).1).piece z)
        (prodFam (DeltaN.numCells g'.shape) (CubeObj.toRect Y').1) := fun c =>
    CubeObj.toSlot (renameComponent (gridPairMember_eq g Y) (gridPairMember_eq g' Y')
      (componentMap (U' := CubeObj.points (d + 1))
        (hC' := CubeObj.continuous_comp (n := d + 1)) (HalfCubes.forget d) c))
  change φ ((intervalCubes d).slot (gridHom γ) G (finProdFinEquiv.symm z)) = _
  rcases hF : (gridHom γ).1 (finProdFinEquiv.symm z).1 with u | ⟨j, f⟩
  · have hc : Grid.cells.map γ (finProdFinEquiv.symm z).1 = none :=
      (congrFun hidx _).symm.trans (Fam.Hom.index_of_eq_inl _ hF)
    have hi : prodIndex γ (CubeObj.toRectHom G).1 z = none :=
      Option.bind_eq_none_iff.2 fun a ha => absurd (hc.symm.trans ha) (Option.some_ne_none a).symm
    rw [hi]
    exact (congrArg φ (@slot_eq_inl_left _ _ _ _ _ (gridHom γ) G (finProdFinEquiv.symm z) _
      hF)).trans (Eq.refl (Sum.inl PUnit.unit))
  · have hc : Grid.cells.map γ (finProdFinEquiv.symm z).1 = some j :=
      (congrFun hidx _).symm.trans (Fam.Hom.index_of_eq_inr _ hF)
    rcases hG : G.1 (finProdFinEquiv.symm z).2 with u | ⟨b, e⟩
    · have hi : prodIndex γ (CubeObj.toRectHom G).1 z = none := by
        refine Option.bind_eq_none_iff.2 fun a _ => ?_
        change Option.map _ (CubeObj.toSlot (G.1 (finProdFinEquiv.symm z).2)).index = none
        rw [hG]
        rfl
      rw [hi]
      exact (congrArg φ (@slot_eq_inl_right _ _ _ _ _ (gridHom γ) G (finProdFinEquiv.symm z) _
        hG)).trans (Eq.refl (Sum.inl PUnit.unit))
    · have hs : CubeObj.toSlot (G.1 (finProdFinEquiv.symm z).2) = Sum.inr ⟨b, e.1⟩ := by
        rw [hG]
        rfl
      have hi : prodIndex γ (CubeObj.toRectHom G).1 z = some (finProdFinEquiv (j, b)) := by
        refine Option.bind_eq_some_iff.2 ⟨j, hc, ?_⟩
        change Option.map _ (CubeObj.toSlot (G.1 (finProdFinEquiv.symm z).2)).index = _
        rw [hs]
        rfl
      refine (congrArg φ ((intervalCubes d).slot_of_eq (hE := HalfCubes.continuous_comp (d := d))
        hF hG)).trans ?_
      rw [hi]
      obtain ⟨z', hz'⟩ := finProdFinEquiv.symm.surjective (j, b)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz'.symm
      have hfp : ∀ c, gridRel g g' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z').1 =
          HalfCubes.part f c := fun c =>
        (pointPart_gridHom γ (pointTarget_of_eq hF c).1).symm.trans (pointTarget_of_eq hF c).2
      have hidx' : ((CubeObj.toRectHom G).1.1 (finProdFinEquiv.symm z).2).index =
          some (finProdFinEquiv.symm z').2 := by
        change (CubeObj.toSlot (G.1 (finProdFinEquiv.symm z).2)).index = _
        rw [hs]
        rfl
      have key : ∀ (q : Fin (DeltaN.numCells g'.shape * Y'.1))
          (hq : (intervalCubes d).member (gridFamilies.obj g') Y' (finProdFinEquiv.symm z') =
            (intervalCubes d).member (gridFamilies.obj g') Y' (finProdFinEquiv.symm q)), q = z' →
          (Sum.inr ⟨q, (eqToHom (congrFun (gridPairMember_eq g Y).symm z) ≫
              (HalfCubes.forget d).map ((intervalCubes d).map f e ≫ eqToHom hq) ≫
              eqToHom (congrFun (gridPairMember_eq g' Y') q)).1⟩ :
            FrFam.Slot ((prodFam (DeltaN.numCells g.shape) (CubeObj.toRect Y).1).piece z)
              (prodFam (DeltaN.numCells g'.shape) (CubeObj.toRect Y').1)) =
          FrFam.Slot.ofOption (some q)
            (prodData g g' (CubeObj.toRectHom G).1 (CubeObj.toRectHom G).2 z) := by
        rintro q hq rfl
        simp only [FrFam.Slot.ofOption, Option.elim,
          prodData_eq g g' (CubeObj.toRectHom G).2 hidx']
        have he : slotEmb ((CubeObj.toRectHom G).1.1 (finProdFinEquiv.symm z).2) hidx' = e.1 :=
          slotEmb_eq hidx' hs
        refine congrArg (fun ε => (Sum.inr ⟨q, ε⟩ : FrFam.Slot
          ((prodFam (DeltaN.numCells g.shape) (CubeObj.toRect Y).1).piece z)
          (prodFam (DeltaN.numCells g'.shape) (CubeObj.toRect Y').1))) ?_
        have hh : (HalfCubes.forget d).map ((intervalCubes d).map f e ≫ eqToHom hq) =
            (HalfCubes.forget d).map (pairMap f e) :=
          congrArg (HalfCubes.forget d).map (Category.comp_id _)
        refine Eq.trans (congrArg (fun h => (eqToHom (congrFun (gridPairMember_eq g Y).symm z) ≫
          h ≫ eqToHom (congrFun (gridPairMember_eq g' Y') q)).1) hh) ?_
        suffices key₀ : ∀ ε (hε : Emb1.IsRect ε), ε = e.1 →
            (eqToHom (congrFun (gridPairMember_eq g Y).symm z) ≫
              (HalfCubes.forget d).map (pairMap f e) ≫
              eqToHom (congrFun (gridPairMember_eq g' Y') q)).1 =
            prodPiece (gridRel g g' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm q).1) ε hε by
          exact key₀ _ _ he
        rintro ε hε rfl
        refine Emb1.eq_of_isRect_of_map_eq (Subtype.property _)
          (isRect_prodPiece _ _ e.2) (ContinuousMap.ext fun p => ?_)
        obtain ⟨c, y⟩ := p
        refine (map_conj _ _ _ _).trans ?_
        let c' := Fin.cast (congrArg ULift.down (congrFun (gridPairMember_eq g Y).symm z)) c
        have hm : ((HalfCubes.forget d).map (pairMap f e)).1.map (c', y) =
            (pairTarget f e c', (pairPart f e c').apply y) := map_pairMap f e c' y
        refine (congrArg (fun r : Fin _ × Cube (d + 1) => (Fin.cast (congrArg ULift.down
          (congrFun (gridPairMember_eq g' Y') q)) r.1, r.2)) hm).trans ?_
        have h1 : (finProdFinEquiv.symm c').2 = c := Fin.ext (Nat.mod_eq_of_lt c.2)
        refine Prod.ext (Fin.ext ?_) ?_
        · show (finProdFinEquiv (HalfCubes.target f (finProdFinEquiv.symm c').1,
            rectTarget e.1 (finProdFinEquiv.symm c').2)).val = (rectTarget e.1 c).val
          have h0 : (HalfCubes.target f (finProdFinEquiv.symm c').1).val = 0 :=
            Nat.lt_one_iff.1 ((HalfCubes.target f (finProdFinEquiv.symm c').1).2.trans_eq
              (card_gridFamilies g' _))
          rw [finProdFinEquiv_apply_val, h0, Nat.mul_zero, Nat.add_zero, h1]
        · show (pairPart f e c').apply y = (consRect _ (rectPart e.1 e.2 c)).apply y
          refine congrArg (fun ρ : RectMap (d + 1) => ρ.apply y) ?_
          exact congrArg₂ consRect (hfp _).symm (congrArg (rectPart e.1 e.2) h1)
      exact key _ _ (finProdFinEquiv.apply_symm_apply z')

end FieldTheoryResults.DefectTriple

end

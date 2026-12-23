import Canon.CobordismGeneral.Algebras.Proofs.AdjointComponents
import Canon.CobordismGeneral.Algebras.Proofs.BarRows
import Canon.CobordismGeneral.Algebras.Proofs.Completion
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels

/-!
# Fully dualizable objects of a completion come with duality data

Let `i : A ⟶ C` be a completion, value by value, that is a weak equivalence on spaces of arrows.
When the image of an object is fully dualizable in `C`, an object equivalent to it is the second
copy of the right adjoint in an adjunction of the bar construction of `A`, and the images in `C`
of the arrows underlying the unit and the counit have a right, respectively a left adjoint.

## Main definitions and results

* `CobordismGeneral.Algebras.zeroSliceEdgeIso X`: the arrows as points of the cells.
* `CobordismGeneral.Algebras.exists_unitCounitCellOf_of_isFullyDualizable`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart (π₀_eq_of_isIso_arrow)

noncomputable section

namespace CobordismGeneral.Algebras

/-- The two indices of a 1-morphism agree. -/
theorem cellIndexFunctor_one_two_eq :
    (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) = (consFunctor 1).obj (⦋1⦌, zeroIndex 1) := by
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- The arrows of a 2-uple simplicial space as the points of its cells. -/
def zeroSliceEdgeIso (X : NUpleSimplicialSpace.{u} 2) :
    (X.cells 1 _⦋1⦌) _⦋0⦌ ≅ X.zeroSlice _⦋1⦌ :=
  eqToIso (congrArg (fun K => X.obj (op K)) cellIndexFunctor_one_two_eq)

/-- The identification of arrows with points of cells is natural. -/
theorem cellsMap_zeroSliceEdgeIso {X Y : NUpleSimplicialSpace.{u} 2} (f : X ⟶ Y)
    (g : ((X.cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (((zeroSliceFunctor 1).map f).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((zeroSliceEdgeIso X).hom.app (op ⦋0⦌) g) =
      (zeroSliceEdgeIso Y).hom.app (op ⦋0⦌)
        ((((Bridge.cellsMap 1 f).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) := by
  have key : ∀ {K L : Fin 2 → SimplexCategory} (e : K = L) (g : (X.obj (op K)) _⦋0⦌),
      (f.app (op L)).app (op ⦋0⦌)
          ((eqToIso (congrArg (fun J => X.obj (op J)) e)).hom.app (op ⦋0⦌) g) =
        (eqToIso (congrArg (fun J => Y.obj (op J)) e)).hom.app (op ⦋0⦌)
          ((f.app (op K)).app (op ⦋0⦌) g) := by
    rintro K _ rfl g
    rfl
  exact key cellIndexFunctor_one_two_eq g

/-- Maps keep equalities of components. -/
theorem π₀_mk_map_eq {P Q : SSet.{u}} (φ : P ⟶ Q) {a b : P _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (φ.app (op ⦋0⦌) a) = SSet.π₀.mk (φ.app (op ⦋0⦌) b) :=
  (SSet.mapπ₀_mk φ a).symm.trans ((congrArg (SSet.mapπ₀ φ) h).trans (SSet.mapπ₀_mk φ b))

/-- An edge of the image of a 4-simplex in the same component. -/
theorem π₀_mk_edgeOf_eq {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {ω ω' : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk ω = SSet.π₀.mk ω') (a b : Fin 5) :
    SSet.π₀.mk (edgeOf Y ω a b) = SSet.π₀.mk (edgeOf Y ω' a b) :=
  π₀_mk_map_eq ((Y.map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op).app (op ⦋0⦌)) h

/-- If an arrow of `X` and an arrow of `Y` have the same component in `Z`, then the image of a
point in the component of the latter is connected to the image of a point of `X`. -/
theorem exists_π₀_mk_cellsMap_eq {X Y Z : NUpleSimplicialSpace.{u} 2} (F : X ⟶ Z) (i : Y ⟶ Z)
    {u₀ : HoArrow ((zeroSliceFunctor 1).obj X)} {u : HoArrow ((zeroSliceFunctor 1).obj Y)}
    {g : ((Y.cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (he : HoArrow.edgeClass (u.map ((zeroSliceFunctor 1).map i)) =
      HoArrow.edgeClass (u₀.map ((zeroSliceFunctor 1).map F)))
    (hg : SSet.π₀.mk ((zeroSliceEdgeIso Y).hom.app (op ⦋0⦌) g) = HoArrow.edgeClass u) :
    ∃ f, SSet.π₀.mk ((((Bridge.cellsMap 1 F).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) =
      SSet.π₀.mk ((((Bridge.cellsMap 1 i).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) := by
  rw [edgeClass_map, edgeClass_map, ← hg] at he
  obtain ⟨p, hp⟩ := (HoArrow.edgeClass u₀).mk_surjective
  obtain ⟨f, rfl⟩ : ∃ f, (zeroSliceEdgeIso X).hom.app (op ⦋0⦌) f = p :=
    ⟨(zeroSliceEdgeIso X).inv.app (op ⦋0⦌) p,
      congrArg (fun t => t.app (op ⦋0⦌) p) (zeroSliceEdgeIso X).inv_hom_id⟩
  refine ⟨f, ?_⟩
  rw [← hp] at he
  have he := (SSet.mapπ₀_mk _ _).symm.trans (he.trans (SSet.mapπ₀_mk _ _))
  have hback := π₀_mk_map_eq (zeroSliceEdgeIso Z).inv
    (((congrArg SSet.π₀.mk (cellsMap_zeroSliceEdgeIso i g)).symm.trans he).trans
      (congrArg SSet.π₀.mk (cellsMap_zeroSliceEdgeIso F f))).symm
  have cancel : ∀ z, (zeroSliceEdgeIso Z).inv.app (op ⦋0⦌)
      ((zeroSliceEdgeIso Z).hom.app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun t : (Z.cells 1 _⦋1⦌) _⦋0⦌ ⟶ (Z.cells 1 _⦋1⦌) _⦋0⦌
      => t.app (op ⦋0⦌) z) (zeroSliceEdgeIso Z).hom_inv_id
  exact (congrArg SSet.π₀.mk (cancel _)).symm.trans (hback.trans (congrArg SSet.π₀.mk (cancel _)))

variable {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}

/-- A fully dualizable object of a completion comes with an adjunction of the bar construction
before completing, whose unit and counit are adjointable in the completion. -/
theorem exists_unitCounitCellOf_of_isFullyDualizable (i : A ⟶ C)
    (hA : ∀ m, IsNFoldSegal (A.obj m)) (hi : ∀ m, IsCompletion (i.app m))
    (hh : ∀ m x y, IsWeakEquivalence ((homSpaceMap (i.app m) x y).app (op (zeroIndex 1))))
    {x : (A.obj (1 : ℕ)).Obj} (hx : IsFullyDualizable C (objMap (i.app (1 : ℕ)) x)) :
    ∃ (ω : (((barRows A) _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow ((barRows A) _⦋1⦌))
      (a : (A.obj (1 : ℕ)).Obj),
      UnitCounitCellOf (barRows A) ω η ε ∧
      edgeOf (barRows A) ω 0 1 = (A.obj (1 : ℕ)).objZero a ∧
      IsEquivalentObj (A.obj (1 : ℕ)) a x ∧
      (∀ g, SSet.π₀.mk ((zeroSliceEdgeIso (A.obj (1 : ℕ))).hom.app (op ⦋0⦌) g) =
          HoArrow.edgeClass η →
        ∃ r, AdmitsAdjoints.IsAdjointPair ((C.obj (1 : ℕ)).cells 1)
          ((((Bridge.cellsMap 1 (i.app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) r) ∧
      ∀ g, SSet.π₀.mk ((zeroSliceEdgeIso (A.obj (1 : ℕ))).hom.app (op ⦋0⦌) g) =
          HoArrow.edgeClass ε →
        ∃ l, AdmitsAdjoints.IsAdjointPair ((C.obj (1 : ℕ)).cells 1) l
          ((((Bridge.cellsMap 1 (i.app (1 : ℕ))).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) := by
  obtain ⟨D, F, d, -, hd, hdx⟩ := hx
  -- the adjunction in `D` with right adjoint `d`, and its image in `C`
  obtain ⟨l, ωD, hωD, -, e, he, hes, het⟩ := (hd.1 (deloopingArrow D d)).1
  obtain ⟨ηD, εD, hcell⟩ := (unitCounitCell_iff_exists_unitCounitCellOf _).1
    (UnitCounitCell.map (barRowsIso D).hom hωD)
  let ω₀ : (((barRows D) _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
    (((barRowsIso D).hom.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ωD
  let ω₁ : (((barRows C) _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
    (((barRowsMap F).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₀
  have hω₁ : UnitCounitCellOf (barRows C) ω₁ _ _ := hcell.map (barRowsMap F)
  have hcC : ∀ m, IsCompleteSegalSpace (C.obj m).zeroSlice :=
    fun m => isCompleteSegalSpace_zeroSlice (hi m).2.1
  -- its edges from `0` to `1` and from `2` to `3` are in the component of the image of `d`
  have h23 : SSet.π₀.mk (edgeOf (barRows C) ω₁ 2 3) =
      SSet.π₀.mk ((C.obj (1 : ℕ)).objZero (objMap (F.app (1 : ℕ)) d)) := by
    have hs : ((e.map ((barRowsIso D).hom.app (op ⦋1⦌))).map
        ((barRowsMap F).app (op ⦋1⦌))).src =
          (C.obj (1 : ℕ)).objZero (objMap (F.app (1 : ℕ)) d) := by
      rw [HoArrow.src_map, HoArrow.src_map, hes, barRowsIso_deloopingArrow]
      exact zeroSliceFunctor_map_objZero (F.app (1 : ℕ)) d
    have ht : ((e.map ((barRowsIso D).hom.app (op ⦋1⦌))).map
        ((barRowsMap F).app (op ⦋1⦌))).tgt = edgeOf (barRows C) ω₁ 2 3 := by
      rw [HoArrow.tgt_map, HoArrow.tgt_map, het, edgeOf_map, edgeOf_map]
    exact ((congrArg SSet.π₀.mk hs).symm.trans ((π₀_eq_of_isIso_arrow (hcC (1 : ℕ)) _
      ((he.map _).map _)).trans (congrArg SSet.π₀.mk ht))).symm
  obtain ⟨T, T', -, -, -, -, -, -, hTs, hTt, hT, hT', -⟩ := id hω₁
  have h01 : SSet.π₀.mk (edgeOf (barRows C) ω₁ 0 1) =
      SSet.π₀.mk (edgeOf (barRows C) ω₁ 2 3) := by
    have hTi : T.IsIso := ⟨⟨T', hT⟩, ⟨T', hT'⟩⟩
    have hs : (T.map ((barRows C).δ 2)).src = edgeOf (barRows C) ω₁ 0 1 :=
      (HoArrow.src_map ((barRows C).δ 2) T).trans
        ((congrArg _ hTs).trans (δ_two_triangleOf ω₁ 0 1 2))
    have ht : (T.map ((barRows C).δ 2)).tgt = edgeOf (barRows C) ω₁ 2 3 :=
      (HoArrow.tgt_map ((barRows C).δ 2) T).trans
        ((congrArg _ hTt).trans (δ_two_triangleOf ω₁ 2 3 4))
    exact (congrArg SSet.π₀.mk hs).symm.trans ((π₀_eq_of_isIso_arrow (hcC (1 : ℕ))
      (T.map ((barRows C).δ 2)) (hTi.map _)).trans (congrArg SSet.π₀.mk ht))
  -- a lift of the simplex, and the reflected adjunction
  obtain ⟨w, hw⟩ := objZero_surjective (C.obj (4 : ℕ)) ω₁
  obtain ⟨a₄, ha₄⟩ := exists_π₀_mk_objMap_eq (hi (4 : ℕ)) w
  let ω : (((barRows A) _⦋4⦌) _⦋0⦌) _⦋0⦌ := (A.obj (4 : ℕ)).objZero a₄
  have hω : SSet.π₀.mk ω₁ = SSet.π₀.mk
      ((((barRowsMap i).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) :=
    ((congrArg SSet.π₀.mk hw).symm.trans ((π₀_mk_objZero_eq_iff _ _ _).2 ha₄.symm)).trans
      (congrArg SSet.π₀.mk (zeroSliceFunctor_map_objZero (i.app (4 : ℕ)) a₄).symm)
  obtain ⟨η', ε', hω', hη', hε'⟩ := exists_unitCounitCellOf_of_π₀_eq
    (fun a b => (hi _).2.1.2.1 _) hω hω₁
  have hrow : ∀ p : ℕ, ReflectsArrows ((barRowsMap i).app (op ⦋p⦌)) := fun p =>
    reflectsArrows_zeroSliceFunctor_map _ (hA _) (hi _).2.1.1 (hh _)
  obtain ⟨η, ε, hηε, rfl, rfl⟩ :=
    exists_unitCounitCellOf_of_map (barRowsMap i) (hrow 1) (hrow 2) hω'
  obtain ⟨a, ha⟩ := objZero_surjective (A.obj (1 : ℕ)) (edgeOf (barRows A) ω 0 1)
  -- the first edge is equivalent to the object
  have hax : IsEquivalentObj (A.obj (1 : ℕ)) a x := by
    refine isEquivalentObj_of_isDwyerKanEquivalence (hA _) (hi _).2.1 (hi _).2.2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hi _).2.1 _ _).2 ?_)
    refine Eq.trans ?_ ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hi _).2.1 _ _).1 hdx)
    refine (π₀_mk_objZero_eq_iff _ _ _).1 ?_
    rw [← zeroSliceFunctor_map_objZero, ha]
    refine Eq.trans ?_ (((π₀_mk_edgeOf_eq hω 0 1).symm.trans h01).trans h23)
    exact congrArg SSet.π₀.mk (edgeOf_map (barRowsMap i) ω 0 1).symm
  -- the components underlying the unit and the counit
  have hcC' : IsCompleteSegalSpace (((C.obj (1 : ℕ)).cells 1) _⦋1⦌) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (show 1 < 2 by omega)
      ((hi (1 : ℕ)).2.1.2.2 _) _
  refine ⟨ω, η, ε, a, hηε, ha.symm, hax, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨f, hf⟩ := exists_π₀_mk_cellsMap_eq (F.app (1 : ℕ)) (i.app (1 : ℕ)) (u₀ := ηD) hη' hg
    exact exists_isAdjointPair_right_of_π₀_eq _ hcC' hf (hd.2 1 one_pos one_lt_two f).2
  · obtain ⟨f, hf⟩ := exists_π₀_mk_cellsMap_eq (F.app (1 : ℕ)) (i.app (1 : ℕ)) (u₀ := εD) hε' hg
    exact exists_isAdjointPair_left_of_π₀_eq _ hcC' hf (hd.2 1 one_pos one_lt_two f).1

end CobordismGeneral.Algebras

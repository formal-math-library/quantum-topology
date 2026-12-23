import Canon.AlgebraicGeometry.RanSpace.Nested
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Products
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.UnitAlgebras
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.UnitModules
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Tests for factorization algebras, their modules and the categories of modules
-/

namespace SSet.UnitalFactorizationCategory.FactorizationAlgebra

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite ComplementaryLemmas
  InfinityCat

variable {P : Type u} {V : PresentableBase.{w, u}} {C : LaxFactorizationCategory P V}
  (R : FactorizationAlgebra C)

/-- The value at a family of sets. -/
def onFamily (A : PointFamily P) : (fibre C.proj A.pt : SSet.{u}) _⦋0⦌ :=
  ⟨R.toMap.app _ A.pt, (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app R.toMap_proj _) _)⟩

/-- The value at a morphism lies over it. -/
theorem proj_toMap {m : SimplexCategoryᵒᵖ} (x : (nerve (PointFamily P)).obj m) :
    C.proj.app _ (R.toMap.app _ x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app R.toMap_proj _) _

/-- **The value at the empty set is the unit**: the empty set is the union of no sets. -/
theorem nonempty_iso_empty {x : (C.obj ∅).obj _⦋0⦌} (hx : C.IsUnitObject x) :
    Nonempty (hoObj x ≅ hoObj (R.obj ∅)) :=
  hx.nonempty_iso (n := R.onFamily _) (e := (PointFamily.edge (PointFamily.create ∅)).map R.toMap)
    (R.isCoCartesianEdge _ fun _ p hp => absurd hp (Finset.notMem_empty p)) (R.proj_toMap _)

/-- The values of the unit algebra are the units. -/
theorem IsUnit.nonempty_iso {R : FactorizationAlgebra C} (hR : R.IsUnit) {S : Finset P}
    {x : (C.obj S).obj _⦋0⦌} (hx : C.IsUnitObject x) : Nonempty (hoObj x ≅ hoObj (R.obj S)) :=
  hx.nonempty_iso (n := R.onFamily _) (e := (PointFamily.edge (PointFamily.create S)).map R.toMap)
    (hR _) (R.proj_toMap _)

/-- **The value at the union of two disjoint sets is the product of the values.** -/
theorem nonempty_iso_union [DecidableEq P] {S T : Finset P} (h : Disjoint S T) :
    Nonempty (hoObj ((C.ext S T h).app _ (R.obj S, R.obj T)) ≅ hoObj (R.obj (S ∪ T))) :=
  LaxFactorizationCategory.nonempty_iso_ext h (x := R.onFamily _)
    (e₀ := (PointFamily.edge ((PointFamily.pair S T).member (0 : Fin 2))).map R.toMap)
    (R.isCoCartesianEdge _ (PointFamily.isUnion_member _ _)) (R.proj_toMap _)
    (e₁ := (PointFamily.edge ((PointFamily.pair S T).member (1 : Fin 2))).map R.toMap)
    (R.isCoCartesianEdge _ (PointFamily.isUnion_member _ _)) (R.proj_toMap _)
    (e := (PointFamily.edge (PointFamily.union h)).map R.toMap)
    (R.isCoCartesianEdge _ (PointFamily.isUnion_union h)) (R.proj_toMap _)

/-! ### Modules -/

/-- The algebra is a module over itself. -/
noncomputable def regular (z : Finset P) : R.Module z where
  toMap := MarkedFamily.toFamilies z ≫ R.toMap
  toMap_proj := by rw [Category.assoc, R.toMap_proj, Category.comp_id]
  toMap_unmarked := rfl
  isCoCartesianEdge _ := R.isCoCartesianEdge _

namespace Module

variable {R} {z : Finset P} (M : R.Module z)

/-- The value at a family of sets with at most one marked member. -/
def onFamily (A : MarkedFamily z) : (fibre C.proj A.right.pt : SSet.{u}) _⦋0⦌ :=
  ⟨M.toMap.app _ (nerveEquiv.symm A), (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app M.toMap_proj _) _)⟩

/-- The object `M_T` of `C_T` for `T ⊇ z`. -/
def value {T : Finset P} (h : z ⊆ T) : (C.obj T).obj _⦋0⦌ :=
  M.onFamily (MarkedFamily.single h)

/-- The value at a morphism lies over it. -/
theorem proj_edge {A B : MarkedFamily z} (f : A ⟶ B) :
    C.proj.app _ ((nerve.edgeMk f).map M.toMap).edge = (PointFamily.edge f.right).edge := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app M.toMap_proj (op ⦋1⦌)) (nerve.edgeMk f).edge
  exact h.trans (ComposableArrows.ext₁ rfl rfl
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- Without a marked member the value is that of the algebra. -/
theorem toMap_unmarked_obj (A : PointFamily P) :
    M.toMap.app (op ⦋0⦌) (nerveEquiv.symm ((MarkedFamily.unmarked z).obj A)) = R.toMap.app _ A.pt :=
  (congrArg (M.toMap.app _) (nerveEquiv.injective rfl)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app M.toMap_unmarked (op ⦋0⦌)) A.pt)

/-- The family of `S` and the marked set `T`. -/
def pair {T : Finset P} (S : Finset P) (h : z ⊆ T) : MarkedFamily z :=
  Under.mk (Y := PointFamily.pair S T) ⟨fun _ => some (1 : Fin 2), fun {_ j} hj => by
    obtain rfl := Option.some.inj hj
    exact h, fun {i i' _} _ _ hne => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

/-- **The value at the union of `S` and `T ⊇ z` is the product of `R_S` and `M_T`.** -/
theorem nonempty_iso_union [DecidableEq P] {S T : Finset P} (h : Disjoint S T) (hT : z ⊆ T) :
    Nonempty (hoObj ((C.ext S T h).app _ (R.obj S, M.value hT)) ≅
      hoObj (M.value (hT.trans Finset.subset_union_right))) := by
  let f₀ : pair S hT ⟶ (MarkedFamily.unmarked z).obj (PointFamily.single S) :=
    Under.homMk ((PointFamily.pair S T).member (0 : Fin 2)) (PointFamily.Hom.ext (funext fun i =>
      show (if (1 : Fin 2) = 0 then some (0 : Fin 1) else none) = none by decide))
  let f₁ : pair S hT ⟶ MarkedFamily.single hT :=
    Under.homMk ((PointFamily.pair S T).member (1 : Fin 2)) (PointFamily.Hom.ext (funext fun i =>
      show (if (1 : Fin 2) = 1 then some (0 : Fin 1) else none) = some i from
        congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  let f : pair S hT ⟶ MarkedFamily.single (hT.trans Finset.subset_union_right) :=
    Under.homMk (PointFamily.union h) (PointFamily.Hom.ext (funext fun i =>
      show some (0 : Fin 1) = some i from congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  exact LaxFactorizationCategory.nonempty_iso_ext h (x := M.onFamily (pair S hT))
    (e₀ := ((nerve.edgeMk f₀).map M.toMap).ofEq rfl (M.toMap_unmarked_obj _))
    (M.isCoCartesianEdge _ (PointFamily.isUnion_member _ _)) (M.proj_edge f₀)
    (e₁ := (nerve.edgeMk f₁).map M.toMap)
    (M.isCoCartesianEdge _ (PointFamily.isUnion_member _ _)) (M.proj_edge f₁)
    (e := (nerve.edgeMk f).map M.toMap)
    (M.isCoCartesianEdge _ (PointFamily.isUnion_union h)) (M.proj_edge f)

end Module

/-! ### The unit algebra and its modules -/

variable (C) in
/-- Every lax factorization category has a unit algebra. -/
theorem exists_isUnit : ∃ R : FactorizationAlgebra C, R.IsUnit := by
  obtain ⟨s, hs, h⟩ := exists_coCartesianSection C
  exact ⟨⟨s, hs, fun e _ => h e⟩, h⟩

theorem modules_eq (R : FactorizationAlgebra C) (z : Finset P) :
    R.modules z = sectionModules R.toMap z :=
  congrArg (_ ⊓ InfinityCat.fullSubcomplex _ ·) (Set.ext fun _ =>
    ⟨fun ⟨M, h⟩ => ⟨M.toMap, h, M.toMap_proj, M.toMap_unmarked, M.isCoCartesianEdge⟩,
      fun ⟨F, h, h₁, h₂, h₃⟩ => ⟨⟨F, h₁, h₂, h₃⟩, h⟩⟩)

/-- The functor `M ↦ M_z` from the modules at `z` to `C_z`. -/
noncomputable def valueFunctor (R : FactorizationAlgebra C) (z : Finset P) :
    (R.modules z : SSet.{u}) ⟶ (C.obj z).obj :=
  Subcomplex.lift ((R.modules z).ι ≫ evalVertex C.total (MarkedFamily.pt (Finset.Subset.refl z)))
    (by rw [modules_eq]; exact sectionModules_le R.toMap z)

/-- **The modules over the unit algebra at `z` are the objects of `C_z`.** -/
theorem IsUnit.isEquivalence_valueFunctor {R : FactorizationAlgebra C} (hR : R.IsUnit) (z : Finset P) :
    IsEquivalence (R.valueFunctor z) := by
  have key {A : ((ihom (nerve (MarkedFamily z))).obj C.total).Subcomplex} (h : A = sectionModules R.toMap z)
      (hA : Subcomplex.range (A.ι ≫ evalVertex C.total (MarkedFamily.pt (Finset.Subset.refl z))) ≤
        fibre C.proj (PointFamily.single z).pt) : IsEquivalence (Subcomplex.lift _ hA) := by
    subst h
    exact isEquivalence_sectionModules R.toMap_proj hR z
  exact key (modules_eq R z) _

/-! ### The factorization category of modules -/

/-- The factorization category of the modules over the unit algebra of `C` is `C`. -/
theorem IsUnit.isModuleCategory {R : FactorizationAlgebra C} (hR : R.IsUnit) :
    R.IsModuleCategory (.id C) := by
  refine ⟨R, hR, areNaturallyEquivalentOver_of_transformation (fst _ Δ[1] ≫ R.toMap)
    (by rw [ι₀_fst_assoc]; rfl) (by rw [ι₁_fst_assoc]) (Category.assoc _ _ _) fun k => ?_, fun z => ?_⟩
  · exact isInvertibleEdge_of_edge_eq (f := Edge.id (R.toMap.app _ k)) (component_fst_comp R.toMap k).symm
      (isInvertibleEdge_id _)
  · have : Quasicategory (R.modules z : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
    exact isEquivalence_of_isIso (𝟙 (R.modules z : SSet.{u}))

variable {D : LaxFactorizationCategory P V} {F : LaxUnitalFunctor D C} {R : FactorizationAlgebra C}

/-- The functor that forgets the action carries the units of `D` to the values of `R`. -/
theorem IsModuleCategory.nonempty_iso (h : R.IsModuleCategory F) {S : Finset P}
    {x : (D.obj S).obj _⦋0⦌} (hx : D.IsUnitObject x) :
    Nonempty (hoObj ((F.app S).hom.app _ x) ≅ hoObj (R.obj S)) := by
  obtain ⟨E, hE, h, -⟩ := h
  obtain ⟨e⟩ := hE.nonempty_iso hx
  obtain ⟨e'⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (h.fibreMap (p := 𝟙 _)
    (hF := (E.map F).toMap_proj) (hG := R.toMap_proj) (PointFamily.single S).pt)
      ⟨(PointFamily.single S).pt, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  exact ⟨(hoFunctor.map (F.app S).hom).toFunctor.mapIso e ≪≫ e'⟩

/-- The functor that forgets the action takes the value at `z` of a module. -/
theorem mapModules_valueFunctor (E : FactorizationAlgebra D) (z : Finset P) :
    E.mapModules F z ≫ (E.map F).valueFunctor z = E.valueFunctor z ≫ (F.app z).hom :=
  rfl

/-- **The objects of `D` at `z` are the modules over `R` at `z`**, and `F` takes the value at `z`. -/
theorem IsModuleCategory.exists_isEquivalence (h : R.IsModuleCategory F) :
    ∃ R' : FactorizationAlgebra C, AreNaturallyEquivalentOver C.proj R'.toMap R.toMap ∧ ∀ z,
      ∃ G : (D.obj z).obj ⟶ (R'.modules z : SSet.{u}), IsEquivalence G ∧
        AreNaturallyEquivalent (G ≫ R'.valueFunctor z) (F.app z).hom := by
  obtain ⟨E, hE, h, h'⟩ := h
  refine ⟨E.map F, h, fun z => ?_⟩
  obtain ⟨h₁, h₂, G, hG, hG'⟩ := hE.isEquivalence_valueFunctor z
  refine ⟨G ≫ E.mapModules F z, IsEquivalence.comp ⟨h₂, h₁, _, hG'.symm, hG.symm⟩ (h' z), ?_⟩
  rw [Category.assoc, mapModules_valueFunctor, ← Category.assoc]
  exact hG'.comp_right (F.app z).hom

/-! ### The tensor powers of a commutative algebra -/

open LaxFactorizationCategory

variable (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) (catElements.proj (PrLTensor.algebraDiagram V)) :
  SSet.{u}) _⦋0⦌)

/-- `R` is the factorization algebra `S ↦ A^{⊗ S}` in the unit factorization category: the value at a
family is the product of the values of `A` at the points of each member. -/
def IsTensorPower (R : FactorizationAlgebra (.vect P V)) : Prop :=
  IsPushforward (catElements.proj (PrLTensor.algebraDiagram V)) (PointFamily.points P).toIndex
    (nerveMap (PointFamily.points P).toFinPtd ≫ algebraSection _ A) (R.toMap ≫ vectToBase P V)

/-- **Every commutative algebra in `V` gives a factorization algebra**, its tensor powers. -/
theorem exists_isTensorPower : ∃ R : FactorizationAlgebra (.vect P V), IsTensorPower A R := by
  obtain ⟨s, hs, h, h'⟩ := exists_algebra P A
  exact ⟨⟨s, hs, h⟩, h'⟩

variable {A}

/-- **Every module `N` over the algebra gives a factorization module** `S ↦ N ⊗ A^{⊗ (S ∖ z)}`. -/
theorem exists_module_of_isTensorPower {R : FactorizationAlgebra (.vect P V)} (h : IsTensorPower A R)
    (N : (underlying (commutativeModulesOver.proj (catElements.proj (PrLTensor.algebraDiagram V)) A) :
      SSet.{u}) _⦋0⦌) (z : Finset P) :
    ∃ M : R.Module z, IsPushforward (catElements.proj (PrLTensor.algebraDiagram V))
      (PointFamily.places z).toIndex (nerveMap (PointFamily.marked z) ≫ MarkedPointed.values N)
        (M.toMap ≫ vectToBase P V) := by
  obtain ⟨M, hM, hM', hM'', h'⟩ := exists_module N R.toMap_proj h
  exact ⟨⟨M, hM, hM', hM''⟩, h'⟩

end SSet.UnitalFactorizationCategory.FactorizationAlgebra

namespace SSet.SurrogateFactorizationCategory

universe w u

open UnitalFactorizationCategory ComplementaryLemmas InfinityCat Simplicial

variable {P : Type u} {V : PresentableBase.{w, u}}

/-- If `Ω(R)^spec` is the unit algebra and the functor is the identity, then `C` is the given
factorization category. -/
noncomputable def ofIsUnit (A : UnitalFactorizationCategory P V)
    {R : FactorizationAlgebra A.toLaxFactorizationCategory} (hR : R.IsUnit) :
    SurrogateFactorizationCategory P V where
  spec := A
  oper := A
  toOper := .id _
  omegaSpec := R
  carrier := A.toLaxFactorizationCategory
  forget := .id _
  isModuleCategory := hR.isModuleCategory

/-- The unit of `C` is `Ω(R)^Op`, with its action on itself. -/
theorem nonempty_iso_unit (C : SurrogateFactorizationCategory P V) {S : Finset P}
    {x : (C.carrier.obj S).obj _⦋0⦌} (hx : C.carrier.IsUnitObject x) :
    Nonempty (hoObj ((C.forget.app S).hom.app _ x) ≅ hoObj ((C.omegaSpec.map C.toOper).obj S)) :=
  C.isModuleCategory.nonempty_iso hx

end SSet.SurrogateFactorizationCategory

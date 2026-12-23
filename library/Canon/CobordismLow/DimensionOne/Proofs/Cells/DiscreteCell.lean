import Canon.CobordismLow.DimensionOne.Proofs.Cells.Attach
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.Box
import Mathlib.CategoryTheory.Category.Cat

/-!
# Discrete cells of families

A cell may be given by sets in place of categories: a natural choice of a family for each element.
Its image with the smaller subdiagram is the cobase change of its old part when the new elements
go to pairwise non-isomorphic families without automorphisms, and this image is then local in the
larger subdiagram as soon as the new families are isomorphic to images.

## Main definitions

* `CobordismLow.DimensionOne.Cells.elementMap`: the map of diagrams of a discrete cell.
* `CobordismLow.DimensionOne.Cells.sigmaElements`, `sigmaTypesIso`: sums of discrete diagrams.

## Main results

* `CobordismLow.DimensionOne.Cells.isPushout_range`: the image with the smaller subdiagram.
* `CobordismLow.DimensionOne.Cells.isLocal_range_le`: it is local in the larger subdiagram.
* `CobordismLow.DimensionOne.Cells.isLocal_ι_of_sigmaι`: subdiagrams of sums which are local on
  each summand.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

/-- Functors into a discrete category are equal when they agree on objects. -/
theorem functor_ext_to_discrete {S : Type} {C : Type} [Category.{0} C]
    {F G : C ⥤ Discrete S} (h : ∀ x, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

variable {T : Index ⥤ Type} (f : T ⟶ listsCat ⋙ Cat.objects)

/-- The family of an element of a cell. -/
noncomputable abbrev familyOf {d : Index} (x : T.obj d) : listsCat.obj d :=
  f.app d x

/-- The families of the elements are natural. -/
theorem familyOf_map {d d' : Index} (a : d ⟶ d') (x : T.obj d) :
    familyOf f (T.map a x) = (listsCat.map a).toFunctor.obj (familyOf f x) :=
  ConcreteCategory.congr_hom (f.naturality a) x

/-- The cell of categories of a cell of sets. -/
noncomputable def elementCell : T ⋙ typeToCat ⟶ listsCat where
  app d := (Discrete.functor (C := listsCat.obj d) fun x ↦ familyOf f x).toCatHom
  naturality _ _ a := Cat.Hom.ext
    (Discrete.functor_ext fun x ↦ familyOf_map f a x)

/-- The map of diagrams of a discrete cell. -/
noncomputable def elementMap : T ⋙ discrete ⟶ listsDiagram where
  app d :=
    { app := fun l ↦ ↾fun x ↦ (Functor.const (Fin (l.unop.len + 1))).obj (familyOf f x)
      naturality := fun _ _ _ ↦ rfl }
  naturality d d' a := by
    refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine CategoryTheory.Functor.ext
      (fun _ ↦ familyOf_map f a x) fun i j g ↦ ?_
    change 𝟙 (familyOf f (T.map a x)) =
      eqToHom _ ≫ (listsCat.map a).toFunctor.map (𝟙 (familyOf f x)) ≫ eqToHom _
    erw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
    rfl

variable {f}

/-- Every chain in a discrete category is constant. -/
theorem chain_eq_const {S : Type} {n : ℕ} (z : ComposableArrows (Discrete S) n) :
    z = (Functor.const _).obj (z.obj 0) := by
  refine CategoryTheory.Functor.ext
    (fun i ↦ Discrete.ext (Discrete.eq_of_hom (z.map (homOfLE (Fin.zero_le i)))).symm)
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- The elements of a cell as the nerves of discrete categories. -/
noncomputable def elementNerve (T : Index ⥤ Type) :
    T ⋙ discrete ⟶ (T ⋙ typeToCat) ⋙ nerveFunctor where
  app _ :=
    { app := fun l ↦ ↾fun x ↦ (Functor.const (Fin (l.unop.len + 1))).obj (Discrete.mk x)
      naturality := fun _ _ _ ↦ rfl }
  naturality _ d' _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    functor_ext_to_discrete (S := T.obj d') fun _ ↦ rfl)

/-- The nerves of discrete categories are discrete. -/
theorem isIso_elementNerve (T : Index ⥤ Type) : IsIso (elementNerve T) :=
  isIso_of_bijective _ fun d _ ↦
    ⟨fun _ _ e ↦
        (congrArg (fun z : ComposableArrows (Discrete (T.obj d)) _ ↦ (z.obj 0).as) e :),
      fun z ↦ ⟨(z.obj 0).as, Eq.symm (chain_eq_const (S := T.obj d) z)⟩⟩

/-- A discrete cell factors through the nerves of discrete categories. -/
theorem elementNerve_cellMap (f : T ⟶ listsCat ⋙ Cat.objects) :
    elementNerve T ≫ cellMap (elementCell f) = elementMap f :=
  NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      change (Discrete.functor fun y ↦ familyOf f y).map (𝟙 (Discrete.mk x)) =
        𝟙 (familyOf f x) ≫ 𝟙 (familyOf f x) ≫ 𝟙 (familyOf f x)
      simp))

variable {V W : FamilyClass}

/-- The families added by a discrete cell are images of pairwise non-isomorphic elements without
automorphisms. -/
structure IsCellOf (f : T ⟶ listsCat ⋙ Cat.objects) (V W : FamilyClass) : Prop where
  le : V ≤ W
  mem : ∀ {d : Index} (x : T.obj d), W.Mem (familyOf f x)
  exists_hom : ∀ {d : Index} (F : listsCat.obj d), W.Mem F → ¬ V.Mem F →
    ∃ x : T.obj d, Nonempty (familyOf f x ⟶ F)
  eq_of_hom : ∀ {d : Index} (x y : T.obj d), ¬ V.Mem (familyOf f x) →
    (familyOf f x ⟶ familyOf f y) → x = y
  subsingleton : ∀ {d : Index} (x : T.obj d), ¬ V.Mem (familyOf f x) →
    Subsingleton (familyOf f x ⟶ familyOf f x)

/-- The image of a discrete cell together with the smaller subdiagram. -/
noncomputable abbrev cellRange (f : T ⟶ listsCat ⋙ Cat.objects) (V : FamilyClass) :
    Sub listsDiagram :=
  Sub.union V.sub (Sub.range (elementMap f))

/-- The image of a discrete cell lies in the larger subdiagram. -/
theorem IsCellOf.range_le (h : IsCellOf f V W) : cellRange f V ≤ W.sub :=
  fun _ _ _ hz ↦ hz.elim (fun hz ↦ h.le _ hz) fun ⟨x, hx⟩ ↦ hx ▸ h.mem x

/-- The image with the smaller subdiagram is the cobase change of the old part of the cell. -/
theorem isPushout_range (h : IsCellOf f V W) :
    IsPushout (Sub.lift ((Sub.preimage (elementMap f) V.sub).ι ≫ elementMap f) V.sub fun z ↦ z.2)
      (Sub.preimage (elementMap f) V.sub).ι
      (Sub.homOfLE (show V.sub ≤ cellRange f V from fun _ _ _ hz ↦ Or.inl hz))
      (Sub.lift (elementMap f) (cellRange f V) fun x ↦ Or.inr ⟨x, rfl⟩) :=
  Sub.isPushout_attach _ _ _ (fun _ hz ↦ hz) fun {d l} x y hx _ e ↦ h.eq_of_hom x y hx
    (eqToHom (congrArg (fun z : ComposableArrows (listsCat.obj d) l.unop.len ↦ z.obj 0) e))

/-- The image with the smaller subdiagram is local in the larger one. -/
theorem isLocal_range_le (h : IsCellOf f V W) : IsLocal (Sub.homOfLE h.range_le) := by
  obtain ⟨Q, inl, inr, c, sq, e₁, e₂, hc⟩ := exists_comparison (η := elementCell f) h.le
    (fun x ↦ h.mem x.as)
    (fun F hF hF' ↦ let ⟨x, hx⟩ := h.exists_hom F hF hF'; ⟨⟨x⟩, hx⟩)
    fun {d} x y hx hy ↦ ⟨fun g g' _ ↦ ULift.ext g g' (Subsingleton.elim _ _), fun g ↦ by
      obtain rfl : x = y := Discrete.ext (h.eq_of_hom x.as y.as hx g)
      exact ⟨𝟙 x, @Subsingleton.elim _ (h.subsingleton x.as hx) _ g⟩⟩
  have := isIso_elementNerve T
  let φ := cellMap (elementCell f)
  have hR : ∀ {d : Index} {l : SimplexCategoryᵒᵖ}
      (y : (((T ⋙ typeToCat) ⋙ nerveFunctor).obj d).obj l),
      (cellRange f V).Mem ((φ.app d).app l y) := fun {d l} y ↦ Or.inr
    ⟨(((inv (elementNerve T)).app d).app l y), ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (show inv (elementNerve T) ≫ elementMap f = φ by
        rw [← elementNerve_cellMap, IsIso.inv_hom_id_assoc]) d) l) y⟩
  have sqR : IsPushout (Sub.lift ((old (elementCell f) V).ι ≫ φ) V.sub fun z ↦ z.2)
      (old (elementCell f) V).ι
      (Sub.homOfLE (show V.sub ≤ cellRange f V from fun _ _ _ hz ↦ Or.inl hz))
      (Sub.lift φ (cellRange f V) hR) :=
    Sub.isPushout_attach φ _ hR
      (fun {d l} z hz ↦ hz.imp id fun ⟨x, hx⟩ ↦ ⟨((elementNerve T).app d).app l x,
        (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          (elementNerve_cellMap f) d) l) x).trans hx⟩)
      fun {d l} x y hx _ e ↦ by
        rw [chain_eq_const x, chain_eq_const y]
        exact congrArg _ (Discrete.ext (h.eq_of_hom _ _ hx (eqToHom
          (congrArg (fun z : ComposableArrows (listsCat.obj d) l.unop.len ↦ z.obj 0) e))))
  have key : sqR.isoPushout.hom ≫ (sq.isoPushout).inv ≫ c = Sub.homOfLE h.range_le := by
    refine sqR.hom_ext ?_ ?_
    · rw [sqR.inl_isoPushout_hom_assoc, sq.inl_isoPushout_inv_assoc, e₁, Sub.homOfLE_comp]
    · rw [sqR.inr_isoPushout_hom_assoc, sq.inr_isoPushout_inv_assoc, e₂]
      rfl
  rw [← key]
  exact (isLocal_of_isIso _).comp ((isLocal_of_isIso _).comp
    (isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hc d)))

/-- A discrete cell with local old part attaches by a local inclusion. -/
theorem isLocal_homOfLE_of_isCellOf (h : IsCellOf f V W)
    (hold : IsLocal (Sub.preimage (elementMap f) V.sub).ι) :
    IsLocal (Sub.homOfLE (FamilyClass.sub_mono h.le)) := by
  rw [← Sub.homOfLE_comp (show V.sub ≤ cellRange f V from fun _ _ _ hz ↦ Or.inl hz) h.range_le]
  exact (hold.of_isPushout (isPushout_range h)).comp (isLocal_range_le h)

/-! ### Sums -/

variable {ι : Type}

/-- The disjoint union of a family of diagrams of sets. -/
def sigmaElements (T : ι → Index ⥤ Type) : Index ⥤ Type where
  obj d := Σ i, (T i).obj d
  map a := ↾fun x ↦ ⟨x.1, (T x.1).map a x.2⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ ↦
    congrArg (Sigma.mk i) ((T i).map_id_apply d x)
  map_comp a b := ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ ↦
    congrArg (Sigma.mk i) ((T i).map_comp_apply a b x)

/-- A sum of discrete diagrams is discrete. -/
def sigmaTypesIso (T : ι → Index ⥤ Type) :
    sigmaDiagram (fun i ↦ T i ⋙ discrete) ≅ sigmaElements T ⋙ discrete :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl) fun _ ↦ rfl

/-- A subdiagram of a sum which is local on each summand is local. -/
theorem isLocal_ι_of_sigmaι {X : ι → Diagram} (S : Sub (sigmaDiagram X))
    (h : ∀ i, IsLocal (Sub.preimage (sigmaι i) S).ι) : IsLocal S.ι := by
  let e : sigmaDiagram (fun i ↦ (Sub.preimage (sigmaι i) S).toDiagram) ⟶ S.toDiagram :=
    sigmaDesc fun i ↦ Sub.lift ((Sub.preimage (sigmaι i) S).ι ≫ sigmaι i) S fun z ↦ z.2
  have : IsIso e := isIso_of_bijective e fun d l ↦
    ⟨fun ⟨i, z, hz⟩ ⟨j, w, hw⟩ he ↦ by
      obtain ⟨rfl, hwz⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val he)
      obtain rfl := eq_of_heq hwz
      rfl,
    fun ⟨⟨i, z⟩, hz⟩ ↦ ⟨⟨i, z, hz⟩, rfl⟩⟩
  refine (isLocal_of_isIso e).of_comp_left ?_
  have := isLocal_sigmaMap (fun i ↦ (Sub.preimage (sigmaι i) S).ι) h
  exact this

end CobordismLow.DimensionOne.Cells

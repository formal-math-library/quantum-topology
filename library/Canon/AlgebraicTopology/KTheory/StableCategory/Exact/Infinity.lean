import Canon.AlgebraicTopology.KTheory.StableCategory.Exact
import Canon.AlgebraicTopology.Quasicategory.TwoCategory

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- The hom-Kan complex `coherentCore (Y^X)` of `QCat.KanCore` between the underlying
quasi-categories of two objects of `Cat∞^ex(κ)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
abbrev CatEx.kanHom {κ : Cardinal.{w}} (X Y : CatEx.{w, u} κ) : SSet.{u} :=
  EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.toQCat Y.toQCat

/-- The functor `X ⟶ Y` named by a vertex of `CatEx.kanHom X Y`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
def CatEx.vertexHom {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ} (x : (CatEx.kanHom X Y) _⦋0⦌) :
    X.obj.obj ⟶ Y.obj.obj :=
  ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm ((SSet.unitHomEquiv _).symm x)).hom

/-- The vertex named by `φ : 𝟙 ⟶ CatEx.kanHom X Y` names the map that `φ` names.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
theorem CatEx.vertexHom_unitHomEquiv {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ}
    (φ : 𝟙_ SSet.{u} ⟶ CatEx.kanHom X Y) :
    CatEx.vertexHom (SSet.unitHomEquiv _ φ) =
      ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm φ).hom := by
  show ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm
    ((SSet.unitHomEquiv _).symm (SSet.unitHomEquiv _ φ))).hom = _
  rw [Equiv.symm_apply_apply]

/-- The vertex named by a map of quasi-categories names that map.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
theorem CatEx.vertexHom_eHomEquiv {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ}
    (f : (X.toQCat : QCat.KanCore.{u}) ⟶ Y.toQCat) :
    CatEx.vertexHom (SSet.unitHomEquiv _ (eHomEquiv SSet (C := QCat.KanCore.{u}) f)) = f.hom :=
  (CatEx.vertexHom_unitHomEquiv _).trans
    (congrArg (fun g : (X.toQCat : QCat.KanCore.{u}) ⟶ Y.toQCat => g.hom)
      ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm_apply_apply f))

/-- The vertex of a composite is the composite of the functors.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
theorem CatEx.vertexHom_eComp {κ : Cardinal.{w}} {X Y Z : CatEx.{w, u} κ}
    (x : (CatEx.kanHom X Y) _⦋0⦌) (y : (CatEx.kanHom Y Z) _⦋0⦌) :
    CatEx.vertexHom ((eComp SSet (C := QCat.KanCore.{u}) X.toQCat Y.toQCat Z.toQCat).app _
      ((x, y) : (CatEx.kanHom X Y ⊗ CatEx.kanHom Y Z) _⦋0⦌)) =
      CatEx.vertexHom x ≫ CatEx.vertexHom y := by
  let f : (X.toQCat : QCat.KanCore.{u}) ⟶ Y.toQCat :=
    (eHomEquiv SSet (C := QCat.KanCore.{u})).symm ((SSet.unitHomEquiv _).symm x)
  let g : (Y.toQCat : QCat.KanCore.{u}) ⟶ Z.toQCat :=
    (eHomEquiv SSet (C := QCat.KanCore.{u})).symm ((SSet.unitHomEquiv _).symm y)
  have hx : SSet.unitHomEquiv _ (eHomEquiv SSet (C := QCat.KanCore.{u}) f) = x :=
    (congrArg (SSet.unitHomEquiv _)
      ((eHomEquiv SSet (C := QCat.KanCore.{u})).apply_symm_apply _)).trans
      ((SSet.unitHomEquiv _).apply_symm_apply x)
  have hy : SSet.unitHomEquiv _ (eHomEquiv SSet (C := QCat.KanCore.{u}) g) = y :=
    (congrArg (SSet.unitHomEquiv _)
      ((eHomEquiv SSet (C := QCat.KanCore.{u})).apply_symm_apply _)).trans
      ((SSet.unitHomEquiv _).apply_symm_apply y)
  have h := congrArg (SSet.unitHomEquiv _) (eHomEquiv_comp SSet (C := QCat.KanCore.{u}) f g)
  have key : (eComp SSet (C := QCat.KanCore.{u}) X.toQCat Y.toQCat Z.toQCat).app _
      ((x, y) : (CatEx.kanHom X Y ⊗ CatEx.kanHom Y Z) _⦋0⦌) =
      SSet.unitHomEquiv _ (eHomEquiv SSet (C := QCat.KanCore.{u}) (f ≫ g)) := by
    rw [h, ← hx, ← hy]
    rfl
  exact (congrArg CatEx.vertexHom key).trans (CatEx.vertexHom_eHomEquiv (f ≫ g))

/-- The identity vertex names a `κ`-small-colimit-preserving functor.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
theorem CatEx.preserves_vertexHom_eId {κ : Cardinal.{w}} (X : CatEx.{w, u} κ) :
    PreservesCardinalSmallColimits κ (CatEx.vertexHom (X := X) (Y := X)
      ((eId SSet (C := QCat.KanCore.{u}) X.toQCat).app _ PUnit.unit)) := by
  have e : (eHomEquiv SSet (C := QCat.KanCore.{u})).symm
      (eId SSet (C := QCat.KanCore.{u}) X.toQCat) = 𝟙 _ :=
    (Equiv.symm_apply_eq _).mpr (eHomEquiv_id SSet (C := QCat.KanCore.{u}) X.toQCat).symm
  exact (congrArg (PreservesCardinalSmallColimits κ)
    ((CatEx.vertexHom_unitHomEquiv (X := X) (Y := X) _).trans
      (congrArg (fun g : (X.toQCat : QCat.KanCore.{u}) ⟶ X.toQCat => g.hom) e))).mpr
    ((CatEx.morphisms.{w, u} κ).id_mem X.obj)

/-- The vertex named by a morphism of `CatEx κ` preserves `κ`-small colimits.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
theorem CatEx.preserves_vertexHom_qmap {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ} (f : X ⟶ Y) :
    PreservesCardinalSmallColimits κ (CatEx.vertexHom (X := X) (Y := Y)
      ((eHomEquiv SSet (C := QCat.KanCore.{u}) (CatEx.qmap f)).app _ PUnit.unit)) :=
  (congrArg (PreservesCardinalSmallColimits κ)
    (CatEx.vertexHom_eHomEquiv (X := X) (Y := Y) (CatEx.qmap f))).mpr f.property

/-- The hom-Kan complex `X → Y` of `Cat∞^ex(κ)`: the full simplicial subset of
`coherentCore (Y^X)` on the simplices all of whose vertices preserve `κ`-small colimits.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
def CatEx.homCore {κ : Cardinal.{w}} (X Y : CatEx.{w, u} κ) : (CatEx.kanHom X Y).Subcomplex where
  obj n := {σ | ∀ v : ⦋0⦌ ⟶ n.unop,
    PreservesCardinalSmallColimits κ (CatEx.vertexHom ((CatEx.kanHom X Y).map v.op σ))}
  map f σ hσ v := by
    have h := hσ (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at h

/-- The simplicial category of `Cat∞^ex(κ)`, before taking the nerve; its underlying
ordinary category is the strict `CatEx κ`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
def CatEx.KanCore (κ : Cardinal.{w}) : Type (u + 1) := CatEx.{w, u} κ

/-- The underlying category of `CatEx.KanCore κ` is `CatEx κ`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
instance CatEx.instCategoryKanCore (κ : Cardinal.{w}) : Category.{u} (CatEx.KanCore.{w, u} κ) :=
  inferInstanceAs (Category (CatEx.{w, u} κ))

/-- The simplicial enrichment of `CatEx.KanCore κ`, restricting that of `QCat.KanCore`
to `CatEx.homCore`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
noncomputable instance CatEx.instEnrichedKanCore (κ : Cardinal.{w}) :
    EnrichedOrdinaryCategory SSet.{u} (CatEx.KanCore.{w, u} κ) where
  Hom X Y := (CatEx.homCore (κ := κ) X Y).toSSet
  id X := Subcomplex.lift (eId SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) X)) (by
    rintro n _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact CatEx.preserves_vertexHom_eId (κ := κ) X)
  comp X Y Z := Subcomplex.lift ((Subcomplex.ι _ ⊗ₘ Subcomplex.ι _) ≫
      eComp SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) X) (CatEx.toQCat (κ := κ) Y)
        (CatEx.toQCat (κ := κ) Z)) (by
    rintro n _ ⟨⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩, rfl⟩ v
    have key := NatTrans.naturality_apply
      (eComp SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) X) (CatEx.toQCat (κ := κ) Y)
        (CatEx.toQCat (κ := κ) Z)) v.op
      (x := ((σ, τ) : (CatEx.kanHom (κ := κ) X Y).obj n × (CatEx.kanHom (κ := κ) Y Z).obj n))
    change PreservesCardinalSmallColimits κ (CatEx.vertexHom ((CatEx.kanHom (κ := κ) X Z).map v.op
      ((eComp SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) X) (CatEx.toQCat (κ := κ) Y)
        (CatEx.toQCat (κ := κ) Z)).app n (σ, τ))))
    erw [← key]
    exact (congrArg (PreservesCardinalSmallColimits κ) (CatEx.vertexHom_eComp (κ := κ)
      (X := X) (Y := Y) (Z := Z) ((CatEx.kanHom (κ := κ) X Y).map v.op σ)
        ((CatEx.kanHom (κ := κ) Y Z).map v.op τ))).mpr
      ((CatEx.morphisms.{w, u} κ).comp_mem
        (X := X.obj) (Y := Y.obj) (Z := Z.obj) (ObjectProperty.homMk (CatEx.vertexHom _))
        (ObjectProperty.homMk (CatEx.vertexHom _)) (hσ v) (hτ v)))
  id_comp X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_id_comp SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) X) (CatEx.toQCat (κ := κ) Y))
        n) ((CatEx.homCore (κ := κ) X Y).ι.app n x)
    exact h
  comp_id X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_comp_id SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) X) (CatEx.toQCat (κ := κ) Y))
        n) ((CatEx.homCore (κ := κ) X Y).ι.app n x)
    exact h
  assoc W X Y Z := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_assoc SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) W) (CatEx.toQCat (κ := κ) X)
        (CatEx.toQCat (κ := κ) Y) (CatEx.toQCat (κ := κ) Z)) n)
      ((Subcomplex.ι (CatEx.homCore (κ := κ) W X) ⊗ₘ (Subcomplex.ι (CatEx.homCore (κ := κ) X Y) ⊗ₘ
        Subcomplex.ι (CatEx.homCore (κ := κ) Y Z))).app n x)
    exact h
  homEquiv {X Y} :=
    { toFun f := Subcomplex.lift (eHomEquiv SSet (C := QCat.KanCore.{u})
          (CatEx.qmap (X := X) (Y := Y) f)) (by
        rintro n _ ⟨x, rfl⟩ v
        rw [← NatTrans.naturality_apply]
        exact CatEx.preserves_vertexHom_qmap (κ := κ) (X := X) (Y := Y) f)
      invFun g := ⟨ObjectProperty.homMk ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm
          (g ≫ Subcomplex.ι _)).hom, by
        have h := (g.app (op ⦋0⦌) PUnit.unit).2 (𝟙 _)
        rw [op_id, Functor.map_id_apply] at h
        exact (congrArg (PreservesCardinalSmallColimits κ)
          (CatEx.vertexHom_unitHomEquiv (X := X) (Y := Y) (g ≫ Subcomplex.ι _))).mp h⟩
      left_inv f := by
        apply WideSubcategory.hom_ext
        apply ObjectProperty.hom_ext
        exact congrArg (fun g : (CatEx.toQCat (κ := κ) X : QCat.KanCore.{u}) ⟶
            CatEx.toQCat (κ := κ) Y => g.hom)
          ((congrArg (eHomEquiv SSet (C := QCat.KanCore.{u})).symm (Subcomplex.lift_ι _ _)).trans
            ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm_apply_apply
              (CatEx.qmap (X := X) (Y := Y) f)))
      right_inv g := (cancel_mono (Subcomplex.ι _)).1 ((Subcomplex.lift_ι _ _).trans
        ((eHomEquiv SSet (C := QCat.KanCore.{u})).apply_symm_apply (g ≫ Subcomplex.ι _))) }
  homEquiv_id X := (cancel_mono (Subcomplex.ι _)).1
    (eHomEquiv_id SSet (C := QCat.KanCore.{u}) (CatEx.toQCat (κ := κ) X))
  homEquiv_comp f g := by
    ext n x
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app
      (eHomEquiv_comp SSet (C := QCat.KanCore.{u}) (CatEx.qmap f) (CatEx.qmap g)) n) x)

/-- `Cat∞^ex(κ)`, the ∞-category of small stable ∞-categories with `κ`-small colimits and
`κ`-small-colimit-preserving functors: the homotopy coherent nerve of `CatEx.KanCore κ`, whose
hom-Kan complexes are the maximal Kan complexes of the full subcategories of `Fun(X, Y)` on the
`κ`-small-colimit-preserving functors. It is large (`SSet.{u + 1}`).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.1, unnumbered.
Catalogue: ht-not-cat-ex-small-cocomplete-stable-categories. -/
def CatExInfinity (κ : Cardinal.{w}) : SSet.{u + 1} :=
  SimplicialNerve (CatEx.KanCore.{w, u} κ)

end SSet

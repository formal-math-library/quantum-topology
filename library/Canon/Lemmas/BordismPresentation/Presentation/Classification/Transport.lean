/-
Braided equivalences along a 1-cell whose squares compare the cells of two pseudomonoids.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Compare
import Canon.Lemmas.BordismPresentation.Presentation.Category.TransportSquares
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory

/-!
# Transport of a braided equivalence along compared cells

In `LinCat^ss_k`, squares `sm`, `se` of a 1-cell `g : A ⟶ A'` at the products and at the units
have components at pure tensors; when the squares compare the cells, these components commute
with the associativity, unit and braiding isomorphisms of the cells.

* `Classification.isBraidedEquivalenceOf_of_cellsCompare`: a braided equivalence `C ≌ A` followed
  by an equivalence `g` along which the cells compare is a braided equivalence for the cells on
  `A'`, and carries a twist over `t` to one over `t'`.
* `Classification.map_appIso_of_squareComm`: a functor carries loops compared along it.
* `Classification.isEquivalence_functor`: the functor of an equivalence of `LinCat^ss_k` is an
  equivalence of categories.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Classification

open FinSemisimpleLinCat DeligneSymMonBicat TransportSquares

/-- The functor of an equivalence of linear categories is an equivalence of categories. -/
theorem isEquivalence_functor {k : Type w} [Field k] {A A' : FinSemisimpleLinCat.{w, v, u} k}
    {g : A ⟶ A'} (h : Bicategory.IsEquivalence g) : g.functor.IsEquivalence := by
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := h
  exact (CategoryTheory.Equivalence.mk g.functor g'.functor
    ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩
    ⟨ε.hom, ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩).isEquivalence_functor

/-- A functor with squares commuting with two loops takes the components of the first to those
of the second. -/
theorem map_appIso_of_squareComm {k : Type w} [Field k] {A A' : FinSemisimpleLinCat.{w, v, u} k}
    {g : A ⟶ A'} {t : 𝟙 A ≅ 𝟙 A} {t' : 𝟙 A' ≅ 𝟙 A'}
    (h : SquareComm (idNat g) (idNat g) t.hom t'.hom) (x : A) :
    g.functor.map (appIso (C := A) (D := A) t x).hom =
      (appIso (C := A') (D := A') t' (g.functor.obj x)).hom := by
  have hs : g ◁ t'.hom ≫ (idSquare g).hom = (idSquare g).hom ≫ t.hom ▷ g := h
  have h' := congrArg (fun η => NatTrans.app η x) hs
  simp only [app_comp, app_whiskerLeft, app_whiskerRight] at h'
  exact ((Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) (Category.comp_id _).symm).trans h'.symm)).trans
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A A' : FinSemisimpleLinCat.{w, v, u} k} (g : A ⟶ A') {m : V.monoidal.tensorObj A A ⟶ A}
  {e : V.monoidal.tensorUnit.unit ⟶ A} {m' : V.monoidal.tensorObj A' A' ⟶ A'}
  {e' : V.monoidal.tensorUnit.unit ⟶ A'} (sm : V.monoidal.tensorHom g g ≫ m' ≅ m ≫ g)
  (se : 𝟙 V.monoidal.tensorUnit.unit ≫ e' ≅ e ≫ g)

/-- The comparison of the products which a square at the products gives. -/
def squareMulIso (x y : A) :
    V.mulObj m' (g.functor.obj x) (g.functor.obj y) ≅ g.functor.obj (V.mulObj m x y) :=
  (m'.functor.mapIso (V.box.mapPure g g x y)).symm ≪≫ appIso sm (V.box.pure x y)

/-- The component of a square at the products, through the comparison of the products. -/
theorem appIso_eq_squareMulIso (x y : A) :
    appIso sm (V.box.pure x y) =
      m'.functor.mapIso (V.box.mapPure g g x y) ≪≫ squareMulIso V g sm x y := by
  rw [squareMulIso, Iso.self_symm_id_assoc]

/-- The component of an associator cell, through the associativity isomorphism. -/
theorem appIso_eq_assocObj (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m) (x y z : A) :
    appIso α (V.box.pure (V.box.pure x y) z) =
      m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫ V.assocObj m α x y z ≪≫
        (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
          V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm := by
  ext
  simp [assocObj]

/-- Squares which compare the associators commute with the associativity isomorphisms. -/
theorem squareMulIso_assoc
    {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
    {α' : V.monoidal.tensorHom m' (𝟙 A') ≫ m' ≅
      V.monoidal.assocApp A' A' A' ≫ V.monoidal.tensorHom (𝟙 A') m' ≫ m'}
    (h : V.monoidal.tensorHom (V.monoidal.tensorHom g g) g ◁ α'.hom ≫
        (pasteSquare (V.monoidal.assocNat g g g)
          (pasteSquare (tensorSquare V (idSquare g) sm) sm)).hom =
      (pasteSquare (tensorSquare V sm (idSquare g)) sm).hom ≫ α.hom ▷ g) (x y z : A) :
    V.assocObj m' α' (g.functor.obj x) (g.functor.obj y) (g.functor.obj z) ≪≫
        m'.functor.mapIso (V.pureIso (Iso.refl _) (squareMulIso V g sm y z)) ≪≫
          squareMulIso V g sm x (V.mulObj m y z) =
      m'.functor.mapIso (V.pureIso (squareMulIso V g sm x y) (Iso.refl _)) ≪≫
        squareMulIso V g sm (V.mulObj m x y) z ≪≫
          g.functor.mapIso (V.assocObj m α x y z) := by
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure (V.box.pure x y) z)) h
  simp only [app_comp, app_whiskerLeft, app_whiskerRight] at h'
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_pasteSquare] at h'
  rw [appIso_of_iso sm (V.box.mapPure m (𝟙 A) (V.box.pure x y) z),
    appIso_of_iso sm ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
      V.box.mapPure (𝟙 A) m x (V.box.pure y z)),
    appIso_of_iso (tensorSquare V (idSquare g) sm) (V.assocPure x y z),
    appIso_of_iso α' (V.box.mapPure (V.monoidal.tensorHom g g) g (V.box.pure x y) z ≪≫
      V.pureIso (V.box.mapPure g g x y) (Iso.refl _))] at h'
  simp only [appIso_assocNat_pure, appIso_tensorSquare, appIso_idSquare,
    appIso_eq_squareMulIso V g sm, appIso_eq_assocObj] at h'
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj,
    Functor.id_obj, Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Functor.mapIso_refl,
    mapIso_pureIso_trans_assoc, Iso.trans_refl] at h'
  rw [show V.pureIso (m'.functor.mapIso (V.box.mapPure g g x y) ≪≫ squareMulIso V g sm x y)
      (Iso.refl (g.functor.obj z)) = V.pureIso (m'.functor.mapIso (V.box.mapPure g g x y))
        (Iso.refl _) ≪≫ V.pureIso (squareMulIso V g sm x y) (Iso.refl _) by
    rw [pureIso_trans, Iso.refl_trans], Functor.mapIso_trans] at h'
  have h'' := congrArg Iso.hom h'
  ext
  simp only [Iso.trans_hom, Category.assoc, cancel_epi] at h'' ⊢
  simp only [← Category.assoc, cancel_mono] at h''
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using h''

/-- The comparison of the units which a square at the units gives. -/
def squareUnitIso : e'.functor.obj V.unitObj ≅ g.functor.obj (e.functor.obj V.unitObj) :=
  appIso se V.unitObj

/-- The component of a left unitor cell, through the left unit isomorphism. -/
theorem appIso_eq_leftUnitObj (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅
      V.monoidal.tensorUnit.lApp A) (x : A) :
    appIso l (V.box.pure V.unitObj x) =
      m.functor.mapIso (V.box.mapPure e (𝟙 A) V.unitObj x) ≪≫ V.leftUnitObj m e l x ≪≫
        (V.leftPure x).symm := by
  ext
  simp [leftUnitObj]

/-- The component of a right unitor cell, through the right unit isomorphism. -/
theorem appIso_eq_rightUnitObj (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅
      V.monoidal.tensorUnit.rApp A) (x : A) :
    appIso r (V.box.pure x V.unitObj) =
      m.functor.mapIso (V.box.mapPure (𝟙 A) e x V.unitObj) ≪≫ V.rightUnitObj m e r x ≪≫
        (V.rightPure x).symm := by
  ext
  simp [rightUnitObj]

/-- The component of a braiding cell, through the braiding isomorphism. -/
theorem appIso_eq_braidObj (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (x y : A) :
    appIso c (V.box.pure x y) =
      V.braidObj m c x y ≪≫ (m.functor.mapIso (V.braidPure x y)).symm := by
  ext
  simp [braidObj]

/-- Squares which compare the left unitors commute with the left unit isomorphisms. -/
theorem squareMulIso_leftUnit {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅
      V.monoidal.tensorUnit.lApp A} {l' : V.monoidal.tensorHom e' (𝟙 A') ≫ m' ≅
      V.monoidal.tensorUnit.lApp A'}
    (h : V.monoidal.tensorHom (𝟙 V.monoidal.tensorUnit.unit) g ◁ l'.hom ≫
        (V.monoidal.tensorUnit.lNat g).hom =
      (pasteSquare (tensorSquare V se (idSquare g)) sm).hom ≫ l.hom ▷ g) (x : A) :
    V.leftUnitObj m' e' l' (g.functor.obj x) =
      m'.functor.mapIso (V.pureIso (squareUnitIso V g se) (Iso.refl _)) ≪≫
        squareMulIso V g sm (e.functor.obj V.unitObj) x ≪≫
          g.functor.mapIso (V.leftUnitObj m e l x) := by
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure V.unitObj x)) h
  simp only [app_comp, app_whiskerLeft, app_whiskerRight] at h'
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_pasteSquare] at h'
  rw [appIso_of_iso sm (V.box.mapPure e (𝟙 A) V.unitObj x),
    appIso_of_iso l' (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) g V.unitObj x)] at h'
  simp only [appIso_lNat, appIso_tensorSquare, appIso_idSquare, categoryStruct_id_functor,
    Functor.id_obj, appIso_eq_squareMulIso V g sm, appIso_eq_leftUnitObj] at h'
  simp only [categoryStruct_comp_functor, Functor.comp_obj, Functor.mapIso_trans,
    Functor.mapIso_symm, mapIso_comp, Iso.trans_assoc, Iso.symm_self_id_assoc] at h'
  have h'' := congrArg Iso.hom h'
  ext
  simp only [Iso.trans_hom, cancel_epi] at h'' ⊢
  simp only [← Category.assoc, cancel_mono] at h''
  simpa only [squareUnitIso, Iso.trans_hom, Iso.symm_hom, Category.assoc] using h''

/-- Squares which compare the right unitors commute with the right unit isomorphisms. -/
theorem squareMulIso_rightUnit {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅
      V.monoidal.tensorUnit.rApp A} {r' : V.monoidal.tensorHom (𝟙 A') e' ≫ m' ≅
      V.monoidal.tensorUnit.rApp A'}
    (h : V.monoidal.tensorHom g (𝟙 V.monoidal.tensorUnit.unit) ◁ r'.hom ≫
        (V.monoidal.tensorUnit.rNat g).hom =
      (pasteSquare (tensorSquare V (idSquare g) se) sm).hom ≫ r.hom ▷ g) (x : A) :
    V.rightUnitObj m' e' r' (g.functor.obj x) =
      m'.functor.mapIso (V.pureIso (Iso.refl _) (squareUnitIso V g se)) ≪≫
        squareMulIso V g sm x (e.functor.obj V.unitObj) ≪≫
          g.functor.mapIso (V.rightUnitObj m e r x) := by
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure x V.unitObj)) h
  simp only [app_comp, app_whiskerLeft, app_whiskerRight] at h'
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_pasteSquare] at h'
  rw [appIso_of_iso sm (V.box.mapPure (𝟙 A) e x V.unitObj),
    appIso_of_iso r' (V.box.mapPure g (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj)] at h'
  simp only [appIso_rNat, appIso_tensorSquare, appIso_idSquare, categoryStruct_id_functor,
    Functor.id_obj, appIso_eq_squareMulIso V g sm, appIso_eq_rightUnitObj] at h'
  simp only [categoryStruct_comp_functor, Functor.comp_obj, Functor.mapIso_trans,
    Functor.mapIso_symm, mapIso_comp, Iso.trans_assoc, Iso.symm_self_id_assoc] at h'
  have h'' := congrArg Iso.hom h'
  ext
  simp only [Iso.trans_hom, cancel_epi] at h'' ⊢
  simp only [← Category.assoc, cancel_mono] at h''
  simpa only [squareUnitIso, Iso.trans_hom, Iso.symm_hom, Category.assoc] using h''

/-- Squares which compare the braidings commute with the braiding isomorphisms. -/
theorem squareMulIso_braid {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
    {c' : m' ≅ V.symmetric.braiding.bApp A' A' ≫ m'}
    (h : V.monoidal.tensorHom g g ◁ c'.hom ≫
        (pasteSquare (V.symmetric.braiding.bNat g g) sm).hom = sm.hom ≫ c.hom ▷ g) (x y : A) :
    V.braidObj m' c' (g.functor.obj x) (g.functor.obj y) ≪≫ squareMulIso V g sm y x =
      squareMulIso V g sm x y ≪≫ g.functor.mapIso (V.braidObj m c x y) := by
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure x y)) h
  simp only [app_comp, app_whiskerLeft, app_whiskerRight] at h'
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_pasteSquare] at h'
  rw [appIso_of_iso sm (V.braidPure x y), appIso_of_iso c' (V.box.mapPure g g x y)] at h'
  simp only [appIso_bNat_pure, appIso_eq_squareMulIso V g sm, appIso_eq_braidObj] at h'
  simp only [categoryStruct_comp_functor, Functor.comp_obj, Functor.mapIso_trans,
    Functor.mapIso_symm, mapIso_comp, Iso.trans_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc] at h'
  have h'' := congrArg Iso.hom h'
  ext
  simp only [Iso.trans_hom, cancel_epi] at h'' ⊢
  simp only [← Category.assoc, cancel_mono] at h''
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using h''

/-- The comparison of the products is natural. -/
theorem squareMulIso_natural {x x' y y' : A} (f : x ⟶ x') (h : y ⟶ y') :
    V.mulHom m' (g.functor.map f) (g.functor.map h) ≫ (squareMulIso V g sm x' y').hom =
      (squareMulIso V g sm x y).hom ≫ g.functor.map (V.mulHom m f h) := by
  simp only [squareMulIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  have hp : m'.functor.map ((V.monoidal.tensorHom g g).functor.map ((V.box.box A A).map (f ×ₘ h)))
      ≫ m'.functor.map (V.box.mapPure g g x' y').hom =
      m'.functor.map (V.box.mapPure g g x y).hom ≫
        V.mulHom m' (g.functor.map f) (g.functor.map h) := by
    rw [← Functor.map_comp, V.mapPure_natural g g f h, Functor.map_comp]
  rw [Iso.eq_inv_comp (m'.functor.mapIso (V.box.mapPure g g x y)) |>.2 hp.symm]
  simp only [Category.assoc, Functor.mapIso_inv]
  simp only [Iso.map_hom_inv_id_assoc]
  exact congrArg (_ ≫ ·) (NatTrans.naturality sm.hom ((V.box.box A A).map (f ×ₘ h)))

/-- The product of composites is the composite of the products. -/
theorem mulHom_comp {x x' x'' y y' y'' : A} (f : x ⟶ x') (f' : x' ⟶ x'') (h : y ⟶ y')
    (h' : y' ⟶ y'') : V.mulHom m (f ≫ f') (h ≫ h') = V.mulHom m f h ≫ V.mulHom m f' h' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The inverse comparison of the products is natural. -/
@[reassoc]
theorem squareMulIso_inv_natural {x x' y y' : A} (f : x ⟶ x') (h : y ⟶ y') :
    g.functor.map (V.mulHom m f h) ≫ (squareMulIso V g sm x' y').inv =
      (squareMulIso V g sm x y).inv ≫ V.mulHom m' (g.functor.map f) (g.functor.map h) := by
  rw [Iso.comp_inv_eq, Category.assoc, squareMulIso_natural, Iso.inv_hom_id_assoc]

variable {sm se} in
open MonoidalCategory in
/-- A braided equivalence followed by an equivalence along which the cells compare is a braided
equivalence for the compared cells, and carries twists over the first twist cell to twists over
the second. -/
theorem isBraidedEquivalenceOf_of_cellsCompare [g.functor.IsEquivalence]
    {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
    {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
    {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
    {c : m ≅ V.symmetric.braiding.bApp A A ≫ m} {t : 𝟙 A ≅ 𝟙 A}
    {α' : V.monoidal.tensorHom m' (𝟙 A') ≫ m' ≅
      V.monoidal.assocApp A' A' A' ≫ V.monoidal.tensorHom (𝟙 A') m' ≫ m'}
    {l' : V.monoidal.tensorHom e' (𝟙 A') ≫ m' ≅ V.monoidal.tensorUnit.lApp A'}
    {r' : V.monoidal.tensorHom (𝟙 A') e' ≫ m' ≅ V.monoidal.tensorUnit.rApp A'}
    {c' : m' ≅ V.symmetric.braiding.bApp A' A' ≫ m'} {t' : 𝟙 A' ≅ 𝟙 A'}
    (h : CellsCompare V.toSymMonBicat g sm se α l r c t α' l' r' c' t') {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (E : C ≌ A) (hE : V.IsBraidedEquivalenceOf m e α l r c E) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, E.functor.map (θ.hom.app X) =
      (appIso (C := A) (D := A) t (E.functor.obj X)).hom) :
    V.IsBraidedEquivalenceOf m' e' α' l' r' c' (E.trans g.functor.asEquivalence) ∧
      ∀ X : C, (E.trans g.functor.asEquivalence).functor.map (θ.hom.app X) =
        (appIso (C := A') (D := A') t' ((E.trans g.functor.asEquivalence).functor.obj X)).hom := by
  obtain ⟨hA, hL, τ, ε, hnat, hassoc, hlu, hru, hbr⟩ := hE
  have ht := map_appIso_of_squareComm h.twist
  refine ⟨⟨inferInstanceAs (E.functor ⋙ g.functor).Additive,
    inferInstanceAs ((E.functor ⋙ g.functor).Linear k),
    fun X Y => g.functor.mapIso (τ X Y) ≪≫ (squareMulIso V g sm _ _).symm,
    g.functor.mapIso ε ≪≫ (squareUnitIso V g se).symm, ?_, ?_, ?_, ?_, ?_⟩, fun X => ?_⟩
  · intro X X' Y Y' f f'
    change g.functor.map (E.functor.map _) ≫ g.functor.map (τ X' Y').hom ≫ _ =
      (g.functor.map (τ X Y).hom ≫ _) ≫ V.mulHom m' (g.functor.map _) (g.functor.map _)
    rw [← Functor.map_comp_assoc, hnat, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (squareMulIso_inv_natural V g sm _ _)
  · intro X Y W
    change g.functor.map (E.functor.map _) ≫ (g.functor.map _ ≫ (squareMulIso V g sm _ _).inv) ≫
        V.mulHom m' (𝟙 (g.functor.obj (E.functor.obj X)))
          (g.functor.map _ ≫ (squareMulIso V g sm _ _).inv) =
      (g.functor.map _ ≫ (squareMulIso V g sm _ _).inv) ≫
        V.mulHom m' (g.functor.map _ ≫ (squareMulIso V g sm _ _).inv)
          (𝟙 (g.functor.obj (E.functor.obj W))) ≫
          (V.assocObj m' α' _ _ _).hom
    rw [← Category.id_comp (𝟙 (g.functor.obj (E.functor.obj X))),
      ← Category.id_comp (𝟙 (g.functor.obj (E.functor.obj W))), mulHom_comp, mulHom_comp,
      ← g.functor.map_id, ← g.functor.map_id]
    simp only [Category.assoc]
    rw [← squareMulIso_inv_natural_assoc, ← squareMulIso_inv_natural_assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hassoc]
    simp only [Functor.map_comp, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    have hP : V.mulHom m' (𝟙 (g.functor.obj (E.functor.obj X)))
          (squareMulIso V g sm (E.functor.obj Y) (E.functor.obj W)).inv =
        (m'.functor.mapIso (V.pureIso (Iso.refl _) (squareMulIso V g sm _ _))).inv := rfl
    have hQ : V.mulHom m' (squareMulIso V g sm (E.functor.obj X) (E.functor.obj Y)).inv
          (𝟙 (g.functor.obj (E.functor.obj W))) =
        (m'.functor.mapIso (V.pureIso (squareMulIso V g sm _ _) (Iso.refl _))).inv := rfl
    rw [g.functor.map_id, g.functor.map_id, hP, hQ,
      eq_trans_symm (squareMulIso_assoc V g sm h.assoc _ _ _)]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  · intro X
    change g.functor.map (E.functor.map _) = (g.functor.map _ ≫ (squareMulIso V g sm _ _).inv) ≫
      V.mulHom m' (g.functor.map _ ≫ (squareUnitIso V g se).inv)
        (𝟙 (g.functor.obj (E.functor.obj X))) ≫ (V.leftUnitObj m' e' l' _).hom
    rw [← Category.id_comp (𝟙 (g.functor.obj (E.functor.obj X))), mulHom_comp,
      ← g.functor.map_id]
    simp only [Category.assoc]
    rw [← squareMulIso_inv_natural_assoc, hlu]
    simp only [Functor.map_comp]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    have hP : V.mulHom m' (squareUnitIso V g se).inv (𝟙 (g.functor.obj (E.functor.obj X))) =
        (m'.functor.mapIso (V.pureIso (squareUnitIso V g se) (Iso.refl _))).inv := rfl
    rw [g.functor.map_id, hP, squareMulIso_leftUnit V g sm se h.leftUnit]
    simp only [Iso.trans_hom, Iso.inv_hom_id_assoc]
    rfl
  · intro X
    change g.functor.map (E.functor.map _) = (g.functor.map _ ≫ (squareMulIso V g sm _ _).inv) ≫
      V.mulHom m' (𝟙 (g.functor.obj (E.functor.obj X)))
        (g.functor.map _ ≫ (squareUnitIso V g se).inv) ≫ (V.rightUnitObj m' e' r' _).hom
    rw [← Category.id_comp (𝟙 (g.functor.obj (E.functor.obj X))), mulHom_comp,
      ← g.functor.map_id]
    simp only [Category.assoc]
    rw [← squareMulIso_inv_natural_assoc, hru]
    simp only [Functor.map_comp]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    have hP : V.mulHom m' (𝟙 (g.functor.obj (E.functor.obj X))) (squareUnitIso V g se).inv =
        (m'.functor.mapIso (V.pureIso (Iso.refl _) (squareUnitIso V g se))).inv := rfl
    rw [g.functor.map_id, hP, squareMulIso_rightUnit V g sm se h.rightUnit]
    simp only [Iso.trans_hom, Iso.inv_hom_id_assoc]
    rfl
  · intro X Y
    change g.functor.map (E.functor.map _) ≫ g.functor.map _ ≫ (squareMulIso V g sm _ _).inv =
      (g.functor.map _ ≫ (squareMulIso V g sm _ _).inv) ≫ (V.braidObj m' c' _ _).hom
    rw [← Functor.map_comp_assoc, hbr, Functor.map_comp, Category.assoc, Category.assoc,
      eq_trans_symm (squareMulIso_braid V g sm h.braid _ _)]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  · exact (congrArg g.functor.map (hθ X)).trans (ht (E.functor.obj X))

end BordismPresentation.Classification

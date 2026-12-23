/-
The squares on a functor between braided linear categories and their naturality at the cells.
-/
import Canon.Lemmas.DelignePseudomonoid.BalancedModel

/-!
# Squares of a functor at the cells of two braided categories

Let `K`, `K'` be cells of braided categories `A`, `A'` in `LinCat^ss_k`, `g : A ⟶ A'` a 1-cell and
`sm`, `se` invertible squares of `g` at the products and at the units, with components `τ` and `ε`
at pure tensors.  If `τ` and `ε` commute with the associativity, unit and braiding isomorphisms of
the cells then the squares commute with the cells, the squares at composite 1-cells being pasted
from `sm`, `se` and the naturality squares of the structure.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace TransportSquares

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}

section Operations

variable {a a' b b' c c' : FinSemisimpleLinCat.{w, v, u} k}

/-- The pasting of two invertible squares along their common side. -/
abbrev pasteSquare {p : a ⟶ b} {p' : a' ⟶ b'} {q : b ⟶ c} {q' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} (s : f ≫ p' ≅ p ≫ g) (t : g ≫ q' ≅ q ≫ h) : f ≫ p' ≫ q' ≅ (p ≫ q) ≫ h :=
  (α_ f p' q').symm ≪≫ whiskerRightIso s q' ≪≫ α_ p g q' ≪≫ whiskerLeftIso p t ≪≫
    (α_ p q h).symm

/-- The square of an identity. -/
abbrev idSquare (f : a ⟶ b) : f ≫ 𝟙 b ≅ 𝟙 a ≫ f :=
  ρ_ f ≪≫ (λ_ f).symm

variable (V) in
/-- The tensor product of two invertible squares. -/
abbrev tensorSquare {d d' : FinSemisimpleLinCat.{w, v, u} k} {p : a ⟶ b} {p' : a' ⟶ b'}
    {q : c ⟶ d} {q' : c' ⟶ d'} {f : a ⟶ a'} {g : b ⟶ b'} {f' : c ⟶ c'} {g' : d ⟶ d'}
    (s : f ≫ p' ≅ p ≫ g) (t : f' ≫ q' ≅ q ≫ g') :
    V.monoidal.tensorHom f f' ≫ V.monoidal.tensorHom p' q' ≅
      V.monoidal.tensorHom p q ≫ V.monoidal.tensorHom g g' :=
  tensorator V.monoidal.tensor f p' f' q' ≪≫ V.monoidal.tensorHomIso s t ≪≫
    (tensorator V.monoidal.tensor p g q g').symm

/-- The component of a pasted square. -/
theorem appIso_pasteSquare {p : a ⟶ b} {p' : a' ⟶ b'} {q : b ⟶ c} {q' : b' ⟶ c'} {f : a ⟶ a'}
    {g : b ⟶ b'} {h : c ⟶ c'} (s : f ≫ p' ≅ p ≫ g) (t : g ≫ q' ≅ q ≫ h) (x : a) :
    appIso (pasteSquare s t) x =
      q'.functor.mapIso (appIso s x) ≪≫ appIso t (p.functor.obj x) := by
  ext
  simp [appIso, app_comp, app_whiskerLeft, app_whiskerRight, app_associator_hom,
    app_associator_inv]

/-- The component of the square of an identity. -/
theorem appIso_idSquare (f : a ⟶ b) (x : a) :
    appIso (idSquare f) x = Iso.refl (f.functor.obj x) := by
  ext
  simp [appIso, app_comp, app_rightUnitor_hom, app_leftUnitor_inv]

/-- The component at a pure tensor of a tensor product of squares. -/
theorem appIso_tensorSquare {d d' : FinSemisimpleLinCat.{w, v, u} k} {p : a ⟶ b} {p' : a' ⟶ b'}
    {q : c ⟶ d} {q' : c' ⟶ d'} {f : a ⟶ a'} {g : b ⟶ b'} {f' : c ⟶ c'} {g' : d ⟶ d'}
    (s : f ≫ p' ≅ p ≫ g) (t : f' ≫ q' ≅ q ≫ g') (x : a) (y : c) :
    appIso (tensorSquare V s t) (V.box.pure x y) =
      (V.monoidal.tensorHom p' q').functor.mapIso (V.box.mapPure f f' x y) ≪≫
        V.box.mapPure p' q' (f.functor.obj x) (f'.functor.obj y) ≪≫
          V.pureIso (appIso s x) (appIso t y) ≪≫
            (V.box.mapPure g g' (p.functor.obj x) (q.functor.obj y)).symm ≪≫
              ((V.monoidal.tensorHom g g').functor.mapIso (V.box.mapPure p q x y)).symm := by
  rw [appIso_trans, appIso_trans, appIso_symm, appIso_tensorator_pure, appIso_tensorHomIso_pure,
    appIso_tensorator_pure]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- The component at a pure tensor of the naturality square of the left unit constraint. -/
theorem appIso_lNat (f : a ⟶ b) (x : a) :
    appIso (V.monoidal.tensorUnit.lNat f) (V.box.pure V.unitObj x) =
      (V.monoidal.tensorUnit.lApp b).functor.mapIso
          (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) f V.unitObj x) ≪≫
        V.leftPure (f.functor.obj x) ≪≫ (f.functor.mapIso (V.leftPure x)).symm := by
  rw [← Iso.trans_assoc]
  exact eq_trans_symm (Iso.ext (V.leftPure_map f x))

/-- The component at a pure tensor of the naturality square of the right unit constraint. -/
theorem appIso_rNat (f : a ⟶ b) (x : a) :
    appIso (V.monoidal.tensorUnit.rNat f) (V.box.pure x V.unitObj) =
      (V.monoidal.tensorUnit.rApp b).functor.mapIso
          (V.box.mapPure f (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj) ≪≫
        V.rightPure (f.functor.obj x) ≪≫ (f.functor.mapIso (V.rightPure x)).symm := by
  rw [← Iso.trans_assoc]
  exact eq_trans_symm (Iso.ext (V.rightPure_map f x))

end Operations

variable {A A' : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalCategory A'.carrier] [BraidedCategory A'.carrier]
  (K : V.BraidedCells A) (K' : V.BraidedCells A') (g : A ⟶ A')
  (sm : V.monoidal.tensorHom g g ≫ K'.m ≅ K.m ≫ g)
  (se : 𝟙 V.monoidal.tensorUnit.unit ≫ K'.e ≅ K.e ≫ g)
  (τ : ∀ x y : A, K'.mul (g.functor.obj x) (g.functor.obj y) ≅ g.functor.obj (K.mul x y))
  (hτ : ∀ x y : A, appIso sm (V.box.pure x y) =
    K'.m.functor.mapIso (V.box.mapPure g g x y) ≪≫ τ x y)

include hτ in
/-- The squares commute with the associators. -/
theorem assoc_square
    (h : ∀ x y z : A,
      K'.assocIso (g.functor.obj x) (g.functor.obj y) (g.functor.obj z) ≪≫
          K'.m.functor.mapIso (V.pureIso (Iso.refl _) (τ y z)) ≪≫ τ x (K.mul y z) =
        K'.m.functor.mapIso (V.pureIso (τ x y) (Iso.refl _)) ≪≫ τ (K.mul x y) z ≪≫
          g.functor.mapIso (K.assocIso x y z)) :
    V.monoidal.tensorHom (V.monoidal.tensorHom g g) g ◁ K'.α.hom ≫
        (pasteSquare (V.monoidal.assocNat g g g)
          (pasteSquare (tensorSquare V (idSquare g) sm) sm)).hom =
      (pasteSquare (tensorSquare V sm (idSquare g)) sm).hom ≫ K.α.hom ▷ g := by
  refine (V.box.generates_pure_of V.box.generates_pure generatesSummands_id).natTrans_ext ?_
  rintro ⟨⟨x, y⟩, z⟩
  dsimp only
  simp only [app_comp, app_whiskerLeft, app_whiskerRight]
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_pasteSquare]
  rw [appIso_of_iso sm (V.box.mapPure K.m (𝟙 A) (V.box.pure x y) z),
    appIso_of_iso sm ((V.monoidal.tensorHom (𝟙 A) K.m).functor.mapIso (V.assocPure x y z) ≪≫
      V.box.mapPure (𝟙 A) K.m x (V.box.pure y z)),
    appIso_of_iso (tensorSquare V (idSquare g) sm) (V.assocPure x y z),
    appIso_of_iso K'.α (V.box.mapPure (V.monoidal.tensorHom g g) g (V.box.pure x y) z ≪≫
      V.pureIso (V.box.mapPure g g x y) (Iso.refl _))]
  simp only [appIso_assocNat_pure, appIso_tensorSquare, appIso_idSquare, hτ, K.appIso_assoc,
    K'.appIso_assoc]
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj,
    Functor.id_obj, Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Functor.mapIso_refl,
    mapIso_pureIso_trans_assoc, Iso.trans_refl]
  rw [show V.pureIso (K'.m.functor.mapIso (V.box.mapPure g g x y) ≪≫ τ x y)
      (Iso.refl (g.functor.obj z)) = V.pureIso (K'.m.functor.mapIso (V.box.mapPure g g x y))
        (Iso.refl _) ≪≫ V.pureIso (τ x y) (Iso.refl _) by
    rw [pureIso_trans, Iso.refl_trans]]
  simp only [Functor.mapIso_trans, Iso.trans_assoc]
  congr 3
  rw [← Iso.trans_assoc (K'.m.functor.mapIso _) (τ x _), ← Iso.trans_assoc (K'.assocIso _ _ _),
    h, Iso.trans_assoc, Iso.trans_assoc]

variable (ε : K'.e.functor.obj V.unitObj ≅ g.functor.obj (K.e.functor.obj V.unitObj))
  (hε : appIso se V.unitObj = ε)

include hτ hε in
/-- The squares commute with the left unitors. -/
theorem leftUnit_square
    (h : ∀ x : A, K'.m.functor.mapIso (V.pureIso ε (Iso.refl (g.functor.obj x))) ≪≫
        τ (K.e.functor.obj V.unitObj) x ≪≫ g.functor.mapIso (K.leftUnitIso x) =
      K'.leftUnitIso (g.functor.obj x)) :
    V.monoidal.tensorHom (𝟙 V.monoidal.tensorUnit.unit) g ◁ K'.l.hom ≫
        (V.monoidal.tensorUnit.lNat g).hom =
      (pasteSquare (tensorSquare V se (idSquare g)) sm).hom ≫ K.l.hom ▷ g := by
  refine (V.generates_unit_pure).natTrans_ext ?_
  rintro ⟨_, x⟩
  dsimp only
  simp only [app_comp, app_whiskerLeft, app_whiskerRight]
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_pasteSquare]
  rw [appIso_of_iso sm (V.box.mapPure K.e (𝟙 A) V.unitObj x),
    appIso_of_iso K'.l (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) g V.unitObj x)]
  simp only [appIso_lNat, appIso_tensorSquare, appIso_idSquare, hτ, hε, K.appIso_leftUnit,
    categoryStruct_id_functor, Functor.id_obj, K'.appIso_leftUnit]
  simp only [categoryStruct_comp_functor, Functor.comp_obj, Functor.mapIso_trans,
    Functor.mapIso_symm, mapIso_comp, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← h]
  simp only [Iso.trans_assoc]

include hτ hε in
/-- The squares commute with the right unitors. -/
theorem rightUnit_square
    (h : ∀ x : A, K'.m.functor.mapIso (V.pureIso (Iso.refl (g.functor.obj x)) ε) ≪≫
        τ x (K.e.functor.obj V.unitObj) ≪≫ g.functor.mapIso (K.rightUnitIso x) =
      K'.rightUnitIso (g.functor.obj x)) :
    V.monoidal.tensorHom g (𝟙 V.monoidal.tensorUnit.unit) ◁ K'.r.hom ≫
        (V.monoidal.tensorUnit.rNat g).hom =
      (pasteSquare (tensorSquare V (idSquare g) se) sm).hom ≫ K.r.hom ▷ g := by
  refine (V.generates_pure_unit).natTrans_ext ?_
  rintro ⟨x, _⟩
  dsimp only
  simp only [app_comp, app_whiskerLeft, app_whiskerRight]
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_pasteSquare]
  rw [appIso_of_iso sm (V.box.mapPure (𝟙 A) K.e x V.unitObj),
    appIso_of_iso K'.r (V.box.mapPure g (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj)]
  simp only [appIso_rNat, appIso_tensorSquare, appIso_idSquare, hτ, hε, K.appIso_rightUnit,
    categoryStruct_id_functor, Functor.id_obj, K'.appIso_rightUnit]
  simp only [categoryStruct_comp_functor, Functor.comp_obj, Functor.mapIso_trans,
    Functor.mapIso_symm, mapIso_comp, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← h]
  simp only [Iso.trans_assoc]

include hτ in
/-- The squares commute with the braidings. -/
theorem braid_square
    (h : ∀ x y : A, K'.braidIso (g.functor.obj x) (g.functor.obj y) ≪≫ τ y x =
      τ x y ≪≫ g.functor.mapIso (K.braidIso x y)) :
    V.monoidal.tensorHom g g ◁ K'.c.hom ≫
        (pasteSquare (V.symmetric.braiding.bNat g g) sm).hom =
      sm.hom ≫ K.c.hom ▷ g := by
  refine (V.box.generates_pure).natTrans_ext ?_
  rintro ⟨x, y⟩
  dsimp only
  simp only [app_comp, app_whiskerLeft, app_whiskerRight]
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_pasteSquare]
  rw [appIso_of_iso sm (V.braidPure x y), appIso_of_iso K'.c (V.box.mapPure g g x y)]
  simp only [appIso_bNat_pure, hτ, K.appIso_braid, K'.appIso_braid]
  simp only [categoryStruct_comp_functor, Functor.comp_obj, Functor.mapIso_trans,
    Functor.mapIso_symm, mapIso_comp, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← Iso.trans_assoc (K'.braidIso _ _), h, Iso.trans_assoc]

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [MonoidalCategory A'.carrier]
  [BraidedCategory A'.carrier] in
/-- The square of the 1-cell commutes with twist cells which correspond under it. -/
theorem twist_square {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {θ' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier}
    (h : ∀ x : A, g.functor.map (θ.hom.app x) = θ'.hom.app (g.functor.obj x)) :
    g ◁ (twistCell θ').hom ≫ (idSquare g).hom = (idSquare g).hom ≫ (twistCell θ).hom ▷ g := by
  refine generatesSummands_id.natTrans_ext ?_
  intro x
  simp only [app_comp, app_whiskerLeft, app_whiskerRight, app_rightUnitor_hom, app_leftUnitor_inv,
    Iso.trans_hom, Iso.symm_hom]
  simp only [Category.comp_id]
  refine (Category.comp_id _).trans ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact (h x).symm

end TransportSquares

end BordismPresentation

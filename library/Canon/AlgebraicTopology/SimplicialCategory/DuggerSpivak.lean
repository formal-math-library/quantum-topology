import Canon.AlgebraicTopology.SimplicialCategory.Rigidification
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Products.Associator
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Enriched.Basic

universe u
open CategoryTheory Limits MonoidalCategory Simplicial
attribute [local simp] pushout.inl_desc pushout.inr_desc pushout.inl_desc_assoc
  pushout.inr_desc_assoc

namespace SSet

/-- A bipointed simplicial set `(X, x, y)`: a simplicial set with two vertices `x` and `y`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
structure Bipointed where
  /-- The underlying simplicial set `X`. -/
  X : SSet.{u}
  /-- The first basepoint `x`, as the map `Δ⁰ → X`. -/
  source : Δ[0] ⟶ X
  /-- The second basepoint `y`, as the map `Δ⁰ → X`. -/
  target : Δ[0] ⟶ X

namespace Bipointed

/-- A map `(X, x, y) → (X', x', y')` of bipointed simplicial sets: a simplicial map `X → X'`
sending `x` to `x'` and `y` to `y'`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
@[ext]
structure Hom (A B : Bipointed.{u}) where
  /-- The underlying simplicial map. -/
  hom : A.X ⟶ B.X
  /-- The first basepoint is preserved. -/
  source_comp : A.source ≫ hom = B.source
  /-- The second basepoint is preserved. -/
  target_comp : A.target ≫ hom = B.target

attribute [reassoc (attr := simp)] Hom.source_comp Hom.target_comp

/-- The category `sSet_{*,*}` of bipointed simplicial sets.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
instance : Category Bipointed.{u} where
  Hom := Hom
  id A := ⟨𝟙 A.X, Category.comp_id _, Category.comp_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp only [Hom.source_comp_assoc, Hom.source_comp],
        by simp only [Hom.target_comp_assoc, Hom.target_comp]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The underlying map of the identity is the identity. -/
@[simp] lemma id_hom (A : Bipointed.{u}) : Hom.hom (𝟙 A) = 𝟙 A.X := rfl
/-- The underlying map of a composite is the composite. -/
@[simp] lemma comp_hom {A B C : Bipointed.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The wedge `(X, x, y) ∨ (X', x', y') = (X ⊔_{y, Δ⁰, x'} X', x, y')`: glue `y` to `x'`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
noncomputable def wedge (A B : Bipointed.{u}) : Bipointed.{u} :=
  ⟨pushout A.target B.source, A.source ≫ pushout.inl _ _, B.target ≫ pushout.inr _ _⟩

/-- The first basepoint of `A ∨ B` is that of `A`. -/
@[simp] lemma wedge_source (A B : Bipointed.{u}) :
    (wedge A B).source = A.source ≫ pushout.inl _ _ := rfl
/-- The second basepoint of `A ∨ B` is that of `B`. -/
@[simp] lemma wedge_target (A B : Bipointed.{u}) :
    (wedge A B).target = B.target ≫ pushout.inr _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The wedge `f ∨ g : A ∨ B → A' ∨ B'` of two maps of bipointed simplicial sets.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
noncomputable def wedgeMap {A A' B B' : Bipointed.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    wedge A B ⟶ wedge A' B' :=
  Hom.mk (pushout.desc (f.hom ≫ pushout.inl _ _) (g.hom ≫ pushout.inr _ _)
    (by simp only [Hom.target_comp_assoc, pushout.condition, Hom.source_comp_assoc]))
        (by simp only [wedge_source, Category.assoc, colimit.ι_desc, PushoutCocone.mk_ι_app,
              Hom.source_comp_assoc])
        (by simp only [wedge_target, Category.assoc, colimit.ι_desc, PushoutCocone.mk_ι_app,
              Hom.target_comp_assoc])
attribute [local simp] wedgeMap

set_option backward.isDefEq.respectTransparency false in
/-- The monoidal category `(sSet_{*,*}, ∨, Δ⁰)`: the wedge, with unit `(Δ⁰, 0, 0)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
noncomputable instance monoidalCategory : MonoidalCategory Bipointed.{u} where
  tensorObj := wedge
  tensorHom := wedgeMap
  whiskerLeft A _ _ g := wedgeMap (𝟙 A) g
  whiskerRight f B := wedgeMap f (𝟙 B)
  tensorUnit := ⟨Δ[0], 𝟙 _, 𝟙 _⟩
  associator A B C :=
    { hom := Hom.mk (pushout.desc (pushout.desc (pushout.inl _ _)
          (pushout.inl _ _ ≫ pushout.inr _ _)
              (by simp only [wedge_source, pushout.condition, Category.assoc]))
          (pushout.inr _ _ ≫ pushout.inr _ _)
              (by simp only [wedge_target, wedge_source, Category.assoc, colimit.ι_desc,
                    PushoutCocone.mk_ι_app, pushout.condition_assoc]))
              (by simp only [wedge_source, wedge_target, Category.assoc, colimit.ι_desc,
                    PushoutCocone.mk_ι_app])
         
              (by simp only [wedge_target, wedge_source, Category.assoc, colimit.ι_desc,
                    PushoutCocone.mk_ι_app])
      inv := Hom.mk (pushout.desc (pushout.inl _ _ ≫ pushout.inl _ _)
          (pushout.desc (pushout.inr _ _ ≫ pushout.inl _ _) (pushout.inr _ _)
            ((Category.assoc _ _ _).symm.trans pushout.condition))
         
              (by simp only [wedge_target, pushout.condition_assoc, wedge_source, Category.assoc,
                    colimit.ι_desc, PushoutCocone.mk_ι_app]))
              (by simp only [wedge_source, wedge_target, Category.assoc, colimit.ι_desc,
                    PushoutCocone.mk_ι_app])
              (by simp only [wedge_target, wedge_source, Category.assoc, colimit.ι_desc,
                    PushoutCocone.mk_ι_app])
      hom_inv_id := Hom.ext (pushout.hom_ext (pushout.hom_ext
          (by simp only [wedge_target, wedge_source, comp_hom, colimit.ι_desc_assoc, span_left,
                PushoutCocone.mk_ι_app, colimit.ι_desc, id_hom]; exact (Category.comp_id _).symm)
          (by simp only [wedge_target, wedge_source, comp_hom, colimit.ι_desc_assoc, span_left,
                PushoutCocone.mk_ι_app, span_right, Category.assoc, colimit.ι_desc,
                id_hom]; exact (Category.comp_id _).symm))
          (by simp only [wedge_target, wedge_source, comp_hom, colimit.ι_desc_assoc, span_right,
                PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc,
                id_hom]; exact (Category.comp_id _).symm))
      inv_hom_id := Hom.ext (pushout.hom_ext
          (by simp only [wedge_source, wedge_target, comp_hom, colimit.ι_desc_assoc, span_left,
                PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc,
                id_hom]; exact (Category.comp_id _).symm) (pushout.hom_ext
          (by simp only [wedge_source, wedge_target, comp_hom, colimit.ι_desc_assoc, span_right,
                PushoutCocone.mk_ι_app, span_left, Category.assoc, colimit.ι_desc,
                id_hom]; exact (Category.comp_id _).symm)
          (by simp only [wedge_source, wedge_target, comp_hom, colimit.ι_desc_assoc, span_right,
                PushoutCocone.mk_ι_app, colimit.ι_desc,
                id_hom]; exact (Category.comp_id _).symm))) }
  leftUnitor A :=
    { hom := Hom.mk (pushout.desc A.source (𝟙 A.X)
        (by simp only [Category.id_comp, Category.comp_id]))
        (by simp only [wedge_source, Category.id_comp, colimit.ι_desc, PushoutCocone.mk_ι_app])
        (by simp only [wedge_target, Category.assoc, colimit.ι_desc, PushoutCocone.mk_ι_app,
              Category.comp_id])
      inv := Hom.mk (pushout.inr _ _) pushout.condition.symm rfl
      hom_inv_id := Hom.ext (pushout.hom_ext
          (by simp only [comp_hom, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app,
                ← pushout.condition, Category.id_comp, id_hom]; exact (Category.comp_id _).symm)
          (by simp only [comp_hom, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_ι_app,
                Category.id_comp, id_hom]; exact (Category.comp_id _).symm))
      inv_hom_id := Hom.ext
          (by simp only [comp_hom, colimit.ι_desc, PushoutCocone.mk_ι_app, id_hom]) }
  rightUnitor A :=
    { hom := Hom.mk (pushout.desc (𝟙 A.X) A.target
        (by simp only [Category.comp_id, Category.id_comp]))
        (by simp only [wedge_source, Category.assoc, colimit.ι_desc, PushoutCocone.mk_ι_app,
              Category.comp_id])
        (by simp only [wedge_target, Category.id_comp, colimit.ι_desc, PushoutCocone.mk_ι_app])
      inv := Hom.mk (pushout.inl _ _) rfl pushout.condition
      hom_inv_id := Hom.ext (pushout.hom_ext
          (by simp only [comp_hom, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app,
                Category.id_comp, id_hom]; exact (Category.comp_id _).symm)
          (by simp only [comp_hom, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_ι_app,
                pushout.condition, Category.id_comp, id_hom]; exact (Category.comp_id _).symm))
      inv_hom_id := Hom.ext
          (by simp only [comp_hom, colimit.ι_desc, PushoutCocone.mk_ι_app, id_hom]) }
  tensorHom_def _ _ := Hom.ext (pushout.hom_ext
      (by simp only [wedgeMap, colimit.ι_desc, PushoutCocone.mk_ι_app, id_hom, Category.id_comp,
            comp_hom, colimit.ι_desc_assoc, span_left, Category.assoc])
      (by simp only [wedgeMap, colimit.ι_desc, PushoutCocone.mk_ι_app, id_hom, Category.id_comp,
            comp_hom, colimit.ι_desc_assoc, span_right]))
  id_tensorHom_id _ _ := Hom.ext (pushout.hom_ext
      (by simp only [wedgeMap, id_hom, Category.id_comp, pushout.desc_inl_inr,
            Category.comp_id]; exact (Category.comp_id _).symm)
      (by simp only [wedgeMap, id_hom, Category.id_comp, pushout.desc_inl_inr,
            Category.comp_id]; exact (Category.comp_id _).symm))
  tensorHom_comp_tensorHom _ _ _ _ := Hom.ext (pushout.hom_ext
      (by simp only [wedgeMap, comp_hom, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app,
            Category.assoc, colimit.ι_desc])
      (by simp only [wedgeMap, comp_hom, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_ι_app,
            Category.assoc, colimit.ι_desc]))
  whiskerLeft_id _ _ := Hom.ext (pushout.hom_ext
      (by simp only [wedgeMap, id_hom, Category.id_comp, pushout.desc_inl_inr,
            Category.comp_id]; exact (Category.comp_id _).symm)
      (by simp only [wedgeMap, id_hom, Category.id_comp, pushout.desc_inl_inr,
            Category.comp_id]; exact (Category.comp_id _).symm))
  id_whiskerRight _ _ := Hom.ext (pushout.hom_ext
      (by simp only [wedgeMap, id_hom, Category.id_comp, pushout.desc_inl_inr,
            Category.comp_id]; exact (Category.comp_id _).symm)
      (by simp only [wedgeMap, id_hom, Category.id_comp, pushout.desc_inl_inr,
            Category.comp_id]; exact (Category.comp_id _).symm))
  associator_naturality _ _ _ :=
    Hom.ext (pushout.hom_ext (pushout.hom_ext
        (by simp only [wedge_target, wedgeMap, wedge_source, comp_hom, colimit.ι_desc_assoc,
              span_left, PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc])
        (by simp only [wedge_target, wedgeMap, wedge_source, comp_hom, colimit.ι_desc_assoc,
              span_left, PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc, span_right]))
        (by simp only [wedge_target, wedgeMap, wedge_source, comp_hom, colimit.ι_desc_assoc,
              span_right, PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc]))
  leftUnitor_naturality _ := Hom.ext (pushout.hom_ext
      (by simp only [wedgeMap, id_hom, Category.id_comp, comp_hom, colimit.ι_desc_assoc, span_left,
            PushoutCocone.mk_ι_app, colimit.ι_desc, Hom.source_comp])
      (by simp only [wedgeMap, id_hom, Category.id_comp, comp_hom, colimit.ι_desc_assoc, span_right,
            PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc, Category.comp_id]))
  rightUnitor_naturality _ := Hom.ext (pushout.hom_ext
      (by simp only [wedgeMap, id_hom, Category.id_comp, comp_hom, colimit.ι_desc_assoc, span_left,
            PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc, Category.comp_id])
      (by simp only [wedgeMap, id_hom, Category.id_comp, comp_hom, colimit.ι_desc_assoc, span_right,
            PushoutCocone.mk_ι_app, colimit.ι_desc, Hom.target_comp]))
  pentagon _ _ _ _ := Hom.ext (pushout.hom_ext
    (pushout.hom_ext (pushout.hom_ext
        (by simp only [wedge_target, wedgeMap, wedge_source, id_hom, Category.id_comp, comp_hom,
              colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app, Category.assoc,
              colimit.ι_desc])
        (by simp only [wedge_target, wedgeMap, wedge_source, id_hom, Category.id_comp, comp_hom,
              colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app, Category.assoc, span_right,
              colimit.ι_desc]))
        (by simp only [wedge_target, wedgeMap, wedge_source, id_hom, Category.id_comp, comp_hom,
              colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app, Category.assoc, span_right,
              colimit.ι_desc]))
        (by simp only [wedge_target, wedgeMap, wedge_source, id_hom, Category.id_comp, comp_hom,
              colimit.ι_desc_assoc, span_right, PushoutCocone.mk_ι_app, Category.assoc,
              colimit.ι_desc]))
  triangle _ _ := Hom.ext (pushout.hom_ext
    (pushout.hom_ext
        (by simp only [wedge_target, wedge_source, wedgeMap, id_hom, Category.id_comp, comp_hom,
              colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app, colimit.ι_desc])
        (by simp only [wedge_target, wedge_source, wedgeMap, id_hom, Category.id_comp, comp_hom,
              colimit.ι_desc_assoc, span_left, PushoutCocone.mk_ι_app, span_right, Category.assoc,
              colimit.ι_desc, pushout.condition]))
        (by simp only [wedge_target, wedge_source, wedgeMap, id_hom, Category.id_comp, comp_hom,
              colimit.ι_desc_assoc, span_right, PushoutCocone.mk_ι_app, Category.assoc,
              colimit.ι_desc]))

/-- The first basepoint of `A ⊗ B` is that of `A`. -/
@[simp] lemma tensorObj_source (A B : Bipointed.{u}) :
    (A ⊗ B).source = A.source ≫ pushout.inl _ _ := rfl
/-- The second basepoint of `A ⊗ B` is that of `B`. -/
@[simp] lemma tensorObj_target (A B : Bipointed.{u}) :
    (A ⊗ B).target = B.target ≫ pushout.inr _ _ := rfl

/-- The simplex `Δⁿ` bipointed by its initial vertex `0` and its final vertex `n`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
noncomputable def simplex (n : ℕ) : Bipointed.{u} :=
  ⟨Δ[n], stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0),
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))⟩

/-- The bipointed simplicial set `(X, x, y)` of a simplicial set and two of its vertices.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.1, first part.
Catalogue: qt-def-monoidal-category-of-bipointed-simplicial-sets. -/
abbrev of (X : SSet.{u}) (x y : X _⦋0⦌) : Bipointed.{u} := ⟨X, const x, const y⟩

/-- The fold map `(X, x, y) ∨ (X, y, z) → (X, x, z)`, the identity of `X` on both summands.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def fold (X : SSet.{u}) (x y z : X _⦋0⦌) : of X x y ⊗ of X y z ⟶ of X x z :=
  Hom.mk (pushout.desc (𝟙 X) (𝟙 X) rfl)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans
      (Category.comp_id _)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pushout.inr_desc _ _ _)).trans
      (Category.comp_id _)))
end Bipointed

/-- A necklace `T ⊆ Δ^N` as a bipointed simplicial set, with basepoints its vertices `0` and `N`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def Necklace.toBipointed (T : Necklace) : Bipointed.{u} :=
  ⟨(T.toSubcomplex : SSet.{u}), const (T.vertex 0), const (T.vertex (Fin.last _))⟩

/-- `Nec/(X, x, y)`: necklaces `T` with a bipointed map `T → (X, x, y)`, and maps over `X`;
`Nec` is the full subcategory of `sSet_{*,*}` on necklaces (`InducedCategory`).
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
abbrev NecklaceOver (X : SSet.{u}) (x y : X _⦋0⦌) :=
  CostructuredArrow (inducedFunctor Necklace.toBipointed.{u}) (Bipointed.of X x y)

/-- The identity of `C_nec(X)` at `x`: the necklace `Δ⁰` (`N = 0`, no beads) mapped to `x`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def NecklaceOver.id (X : SSet.{u}) (x : X _⦋0⦌) : NecklaceOver X x x :=
  { left := (⟨0, {0}, by decide, by decide⟩ : Necklace), right := ⟨⟨⟩⟩
    hom := Bipointed.Hom.mk (const x) (comp_const _ _) (comp_const _ _) }

/-- The mapping space `C_nec(X)(x, y)`: the nerve of the comma category `Nec/(X, x, y)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def necklaceMappingSpace (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} :=
  nerve (NecklaceOver X x y)

/-- The necklace rigidification `C_nec(X)`: objects the vertices of `X`, mapping spaces
`N(Nec/(X, x, y))`, composition `nerveMap (comp x y z)` (with `N(A × B) ≅ NA × NB`), `comp` the
wedge `(T → X, U → X) ↦ (T ∨ U → X)` of necklaces, strictly associative and unital.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
structure DuggerSpivakRigidification (X : SSet.{u}) where
  /-- Composition `Nec/(X, x, y) × Nec/(X, y, z) → Nec/(X, x, z)`. -/
  comp (x y z : X _⦋0⦌) : NecklaceOver X x y × NecklaceOver X y z ⥤ NecklaceOver X x z
  /-- The composite necklace is the wedge `T ∨ U`, naturally in both factors. -/
  compIso (x y z : X _⦋0⦌) :
    comp x y z ⋙ CostructuredArrow.proj _ _ ⋙ inducedFunctor _ ≅
      (CostructuredArrow.proj _ _ ⋙ inducedFunctor _).prod
        (CostructuredArrow.proj _ _ ⋙ inducedFunctor _) ⋙ tensor Bipointed.{u}
  /-- The map `T ∨ U → X` of the composite is `f ∨ g` followed by the fold map. -/
  comp_hom (x y z : X _⦋0⦌) (a : NecklaceOver X x y) (b : NecklaceOver X y z) :
    (compIso x y z).hom.app (a, b) ≫ (a.hom ⊗ₘ b.hom) ≫ Bipointed.fold X x y z =
      ((comp x y z).obj (a, b)).hom
  /-- The necklace `Δ⁰` is a left unit. -/
  id_comp (x y : X _⦋0⦌) : CategoryTheory.Prod.sectR (NecklaceOver.id X x) _ ⋙ comp x x y = 𝟭 _
  /-- The necklace `Δ⁰` is a right unit. -/
  comp_id (x y : X _⦋0⦌) : CategoryTheory.Prod.sectL _ (NecklaceOver.id X y) ⋙ comp x y y = 𝟭 _
  /-- Composition is strictly associative. -/
  assoc (x y z w : X _⦋0⦌) : (comp x y z).prod (𝟭 _) ⋙ comp x z w =
    prod.associator _ _ _ ⋙ (𝟭 _).prod (comp y z w) ⋙ comp x y w

/-- The nerve's product comparison `N(C × D) ≅ NC ⊗ ND` (Mathlib's `prodComparison` for
`nerveFunctor`, invertible as the nerve is a right adjoint); its inverse sends `(p, q)` to
`p.prod' q`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def nerveProdIso (C D : Type u) [Category.{u} C] [Category.{u} D] :
    nerve (C × D) ≅ nerve C ⊗ nerve D where
  hom := CartesianMonoidalCategory.prodComparison nerveFunctor (Cat.of C) (Cat.of D)
  inv := { app _ := ↾fun p ↦ p.1.prod' p.2 }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {X : SSet.{u}}

/-- Composition `C_nec(X)(x, y) ⊗ C_nec(X)(y, z) ⟶ C_nec(X)(x, z)` of mapping spaces: the inverse
of the nerve's product comparison followed by `nerveMap (R.comp x y z)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable def DuggerSpivakRigidification.compMap (R : DuggerSpivakRigidification X)
    (x y z : X _⦋0⦌) :
    necklaceMappingSpace X x y ⊗ necklaceMappingSpace X y z ⟶ necklaceMappingSpace X x z :=
  (nerveProdIso (NecklaceOver X x y) (NecklaceOver X y z)).inv ≫ nerveMap (R.comp x y z)

/-- The objects of the simplicial category `C_nec(X)` of `R`: a type synonym of `X _⦋0⦌`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
def DuggerSpivakRigidification.Obj (_ : DuggerSpivakRigidification X) : Type u := X _⦋0⦌

/-- The simplicial category `C_nec(X)`: objects the vertices of `X`, mapping spaces
`N(Nec/(X, x, y))`, identity the necklace `Δ⁰`, composition `R.compMap`; its unit and
associativity laws are `R.id_comp`, `R.comp_id` and `R.assoc`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.4.3.
Catalogue: qt-def-dugger-spivak-rigidification. -/
noncomputable instance DuggerSpivakRigidification.enrichedCategory
    (R : DuggerSpivakRigidification X) : EnrichedCategory SSet.{u} R.Obj where
  Hom x y := necklaceMappingSpace X x y
  id x := { app _ := ↾fun _ ↦ (Functor.const _).obj (NecklaceOver.id X x) }
  comp x y z := R.compMap x y z
  id_comp x y := by
    ext n q
    exact congrArg (q ⋙ ·) (R.id_comp x y)
  comp_id x y := by
    ext n p
    exact congrArg (p ⋙ ·) (R.comp_id x y)
  assoc x y z w := by
    ext n ⟨p, q, r⟩
    exact congrArg ((p.prod' q).prod' r ⋙ ·) (R.assoc x y z w)

end SSet

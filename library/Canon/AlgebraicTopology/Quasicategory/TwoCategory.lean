import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Prelax
import Mathlib.CategoryTheory.Enriched.EnrichedCat
/-!
# The 2-category of quasi-categories

Homotopy categories and nerves turn simplicially enriched categories into categories enriched in
categories and back.  The file also contains the infinity-category of quasi-categories, as a
simplicial nerve, and the adjunction between a quasi-category and the point that a natural choice of
cones gives.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite

namespace SSet

/-- The category enriched in categories that has the objects of the simplicially enriched category
`C` and the homotopy categories of its simplicial sets of morphisms. -/
abbrev hoChangeOfBase (C : Type w) [EnrichedCategory SSet.{u} C] : Type w :=
  TransportEnrichment hoFunctor.{u} C

noncomputable instance nerveFunctorMonoidal : nerveFunctor.{u, u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- The simplicially enriched category that has the objects of `D` and the nerves of its categories
of morphisms. -/
abbrev nerveChangeOfBase (D : Type w) [EnrichedCategory Cat.{u, u} D] : Type w :=
  TransportEnrichment nerveFunctor.{u, u} D

/-- The functor that a simplicially enriched functor `F` induces after the passage to the homotopy
categories of the simplicial sets of morphisms. -/
noncomputable def hoChangeOfBaseMap {C D : Type w} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) :
    EnrichedFunctor Cat.{u, u} (hoChangeOfBase C) (hoChangeOfBase D) where
  obj := F.obj
  map X Y := hoFunctor.map (F.map X Y)
  map_id X := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((hoFunctor.map_comp _ _).symm.trans (congrArg hoFunctor.map (F.map_id X))))
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((hoFunctor.map_comp _ _).symm.trans ((congrArg hoFunctor.map (F.map_comp X Y Z)).trans
        (hoFunctor.map_comp _ _)))).trans ?_)
    exact (Functor.LaxMonoidal.μ_natural_assoc (F := hoFunctor) _ _ _).symm

/-- The functor that a functor `F` enriched in categories induces after the passage to the nerves of
the categories of morphisms. -/
noncomputable def nerveChangeOfBaseMap {C D : Type w} [EnrichedCategory Cat.{u, u} C]
    [EnrichedCategory Cat.{u, u} D] (F : EnrichedFunctor Cat.{u, u} C D) :
    EnrichedFunctor SSet.{u} (nerveChangeOfBase C) (nerveChangeOfBase D) where
  obj := F.obj
  map X Y := nerveFunctor.map (F.map X Y)
  map_id X := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((nerveFunctor.map_comp _ _).symm.trans (congrArg nerveFunctor.map (F.map_id X))))
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((nerveFunctor.map_comp _ _).symm.trans ((congrArg nerveFunctor.map
        (F.map_comp X Y Z)).trans (nerveFunctor.map_comp _ _)))).trans ?_)
    exact (Functor.LaxMonoidal.μ_natural_assoc (F := nerveFunctor) _ _ _).symm

/-- The passage to the homotopy categories of morphisms, on the simplicially enriched categories and
their functors. -/
noncomputable def hoChangeOfBasePrefunctor :
    EnrichedCat.{u, u + 1, w} SSet.{u} ⥤q EnrichedCat.{u, u + 1, w} Cat.{u, u} where
  obj C := EnrichedCat.of Cat.{u, u} (hoChangeOfBase C)
  map {C D} F := hoChangeOfBaseMap (C := C) (D := D) F

/-- The passage to the nerves of the categories of morphisms, on the categories enriched in
categories and their functors. -/
noncomputable def nerveChangeOfBasePrefunctor :
    EnrichedCat.{u, u + 1, w} Cat.{u, u} ⥤q EnrichedCat.{u, u + 1, w} SSet.{u} where
  obj C := EnrichedCat.of SSet.{u} (nerveChangeOfBase C)
  map {C D} F := nerveChangeOfBaseMap (C := C) (D := D) F

/-- The functor that is the identity on the objects of `C` and sends each simplicial set of
morphisms to the nerve of its homotopy category. -/
noncomputable def changeOfBaseUnit (C : Type w) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u} C (nerveChangeOfBase (hoChangeOfBase C)) where
  obj X := X
  map X Y := nerveAdjunction.unit.app (X ⟶[SSet] Y)
  map_id X := by
    have hε : Functor.LaxMonoidal.ε nerveFunctor ≫
        nerveFunctor.map (Functor.LaxMonoidal.ε hoFunctor) =
          nerveAdjunction.unit.app (𝟙_ SSet.{u}) := by
      rw [← cancel_mono (nerveFunctor.map (Functor.Monoidal.εIso hoFunctor).inv ≫
        (Functor.Monoidal.εIso nerveFunctor).inv)]
      exact toUnit_unique _ _
    refine (nerveAdjunction.unit.naturality (eId SSet X)).trans ?_
    rw [← hε, Category.assoc]
    exact congrArg (_ ≫ ·) (nerveFunctor.map_comp _ _).symm
  map_comp X Y Z := by
    have hμ (A B : SSet.{u}) : (nerveAdjunction.unit.app A ⊗ₘ nerveAdjunction.unit.app B) ≫
        Functor.LaxMonoidal.μ nerveFunctor _ _ ≫
          nerveFunctor.map (Functor.LaxMonoidal.μ hoFunctor A B) =
        nerveAdjunction.unit.app (A ⊗ B) := by
      rw [← cancel_mono (nerveFunctor.map (Functor.OplaxMonoidal.δ hoFunctor A B) ≫
        Functor.OplaxMonoidal.δ nerveFunctor _ _), Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id,
        Category.id_comp, Functor.Monoidal.μ_δ]
      erw [Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [tensorHom_fst, Category.assoc, Category.assoc]
        erw [Functor.OplaxMonoidal.δ_fst]
        rw [← Functor.map_comp]
        erw [Functor.OplaxMonoidal.δ_fst]
        exact nerveAdjunction.unit.naturality (fst A B)
      · rw [tensorHom_snd, Category.assoc, Category.assoc]
        erw [Functor.OplaxMonoidal.δ_snd]
        rw [← Functor.map_comp]
        erw [Functor.OplaxMonoidal.δ_snd]
        exact nerveAdjunction.unit.naturality (snd A B)
    refine (nerveAdjunction.unit.naturality (eComp SSet X Y Z)).trans ?_
    rw [← hμ, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (nerveFunctor.map_comp _ _).symm

/-- The functor that is the identity on the objects of `D` and sends the homotopy category of the
nerve of each category of morphisms to this category. -/
noncomputable def changeOfBaseCounit (D : Type w) [EnrichedCategory Cat.{u, u} D] :
    EnrichedFunctor Cat.{u, u} (hoChangeOfBase (nerveChangeOfBase D)) D where
  obj X := X
  map X Y := nerveAdjunction.counit.app (EnrichedCategory.Hom (V := Cat.{u, u}) (C := D) X Y)
  map_id X := by
    have hε : Functor.LaxMonoidal.ε hoFunctor ≫
        hoFunctor.map (Functor.LaxMonoidal.ε nerveFunctor) ≫
          nerveAdjunction.counit.app (𝟙_ Cat.{u, u}) = 𝟙 _ := toUnit_unique _ _
    change (Functor.LaxMonoidal.ε hoFunctor ≫ hoFunctor.map (Functor.LaxMonoidal.ε nerveFunctor ≫
      nerveFunctor.map (eId Cat (C := D) X))) ≫ nerveAdjunction.counit.app _ = eId Cat (C := D) X
    rw [Functor.map_comp, Category.assoc, Category.assoc]
    erw [nerveAdjunction.counit.naturality (eId Cat (C := D) X)]
    rw [reassoc_of% hε]
    rfl
  map_comp X Y Z := by
    have hμ (A B : Cat.{u, u}) : Functor.LaxMonoidal.μ hoFunctor _ _ ≫
        hoFunctor.map (Functor.LaxMonoidal.μ nerveFunctor A B) ≫
          nerveAdjunction.counit.app (A ⊗ B) =
        (nerveAdjunction.counit.app A ⊗ₘ nerveAdjunction.counit.app B) := by
      apply CartesianMonoidalCategory.hom_ext
      · have h := nerveAdjunction.counit.naturality (fst A B)
        dsimp only [Functor.id_map, Functor.comp_map] at h
        erw [tensorHom_fst]
        rw [Category.assoc, Category.assoc, ← h, ← Functor.map_comp_assoc,
          Functor.Monoidal.μ_fst, Functor.Monoidal.μ_fst_assoc]
        rfl
      · have h := nerveAdjunction.counit.naturality (snd A B)
        dsimp only [Functor.id_map, Functor.comp_map] at h
        erw [tensorHom_snd]
        rw [Category.assoc, Category.assoc, ← h, ← Functor.map_comp_assoc,
          Functor.Monoidal.μ_snd, Functor.Monoidal.μ_snd_assoc]
        rfl
    change (Functor.LaxMonoidal.μ hoFunctor _ _ ≫ hoFunctor.map
      (Functor.LaxMonoidal.μ nerveFunctor _ _ ≫ nerveFunctor.map (eComp Cat (C := D) X Y Z))) ≫
        nerveAdjunction.counit.app _ = _ ≫ eComp Cat (C := D) X Y Z
    rw [Functor.map_comp, Category.assoc, Category.assoc]
    erw [nerveAdjunction.counit.naturality (eComp Cat (C := D) X Y Z)]
    have h := hμ (EnrichedCategory.Hom (V := Cat.{u, u}) (C := D) X Y)
      (EnrichedCategory.Hom (V := Cat.{u, u}) (C := D) Y Z)
    exact (reassoc_of% h) (eComp Cat (C := D) X Y Z)

/-- The functor from the homotopy category of the simplicial set of maps from `X` to `Y` to the
functors between the homotopy categories of `X` and `Y`. -/
noncomputable def QCat.hoHomFunctor (X Y : QCat.{u}) :
    hoFunctor.obj (sHom X.obj Y.obj) ⥤ hoFunctor.obj X.obj ⥤ hoFunctor.obj Y.obj :=
  let F : hoFunctor.obj X.obj × hoFunctor.obj (sHom X.obj Y.obj) ⥤ hoFunctor.obj Y.obj :=
    (Functor.LaxMonoidal.μ hoFunctor X.obj (sHom X.obj Y.obj)).toFunctor ⋙
      (hoFunctor.map (FunctorToTypes.functorHomEquiv X.obj (sHom X.obj Y.obj) Y.obj
        (𝟙 _))).toFunctor
  (Functor.curry.obj F).flip

/-- The passage to homotopy categories on the 2-category of quasi-categories: quasi-categories go to
categories, maps to functors and 2-morphisms to natural transformations, with their vertical
composition. -/
noncomputable def QCat.hoPrelaxFunctor : PrelaxFunctor QCat.{u} Cat.{u, u} where
  obj X := hoFunctor.obj X.obj
  map {X Y} f := ((QCat.hoHomFunctor X Y).obj (CatEnrichedOrdinary.homEquiv f)).toCatHom
  map₂ {X Y _ _} η := ((QCat.hoHomFunctor X Y).map (CatEnrichedOrdinary.Hom.base η)).toCatHom₂
  map₂_id {X Y} _ := congrArg NatTrans.toCatHom₂ ((QCat.hoHomFunctor X Y).map_id _)
  map₂_comp {X Y} _ _ _ _ _ :=
    congrArg NatTrans.toCatHom₂ ((QCat.hoHomFunctor X Y).map_comp _ _)

/-- The simplices of `X` all of whose edges are coherently invertible: they extend to a map from the
nerve of the category with two isomorphic objects. -/
def coherentCore (X : SSet.{u}) : X.Subcomplex where
  obj n := {σ | ∀ e : ⦋1⦌ ⟶ n.unop, ∃ j : coherentIso.{u} ⟶ X,
    j.app (op ⦋1⦌) coherentIso.hom.edge = X.map e.op σ}
  map f σ hσ e := by
    obtain ⟨j, hj⟩ := hσ (e ≫ f.unop)
    exact ⟨j, hj.trans (Functor.map_comp_apply X f e.op σ)⟩

/-- The quasi-categories, with the coherently invertible parts of the simplicial sets of maps as
simplicial sets of morphisms. -/
def QCat.KanCore : Type (u + 1) := QCat.{u}

instance : Category QCat.KanCore.{u} := inferInstanceAs (Category QCat.{u})

noncomputable instance : EnrichedOrdinaryCategory SSet.{u} QCat.KanCore.{u} where
  Hom X Y := (coherentCore (sHom (C := QCat.{u}) X Y)).toSSet
  id X := Subcomplex.lift (eId SSet (C := QCat.{u}) X) (by
    rintro n _ ⟨x, rfl⟩ e
    exact ⟨toUnit _ ≫ eId SSet (C := QCat.{u}) X,
      (NatTrans.naturality_apply (eId SSet (C := QCat.{u}) X) e.op x).symm⟩)
  comp X Y Z := Subcomplex.lift ((Subcomplex.ι _ ⊗ₘ Subcomplex.ι _) ≫
      eComp SSet (C := QCat.{u}) X Y Z) (by
    rintro n _ ⟨⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩, rfl⟩ e
    obtain ⟨j₁, h₁⟩ := hσ e
    obtain ⟨j₂, h₂⟩ := hτ e
    refine ⟨lift j₁ j₂ ≫ eComp SSet (C := QCat.{u}) X Y Z, Eq.trans ?_
      (NatTrans.naturality_apply (eComp SSet (C := QCat.{u}) X Y Z) e.op
        (x := ((σ, τ) : (sHom (C := QCat.{u}) X Y).obj n × (sHom (C := QCat.{u}) Y Z).obj n)))⟩
    change (eComp SSet (C := QCat.{u}) X Y Z).app _ ((lift j₁ j₂).app _ coherentIso.hom.edge) = _
    congr 1
    exact Prod.ext
      (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst j₁ j₂) _) _).trans h₁)
      (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd j₁ j₂) _) _).trans h₂))
  id_comp X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet (C := QCat.{u}) X Y) n)
      ((coherentCore (sHom (C := QCat.{u}) X Y)).ι.app n x)
    exact h
  comp_id X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet (C := QCat.{u}) X Y) n)
      ((coherentCore (sHom (C := QCat.{u}) X Y)).ι.app n x)
    exact h
  assoc W X Y Z := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_assoc SSet (C := QCat.{u}) W X Y Z) n)
      ((Subcomplex.ι (coherentCore (sHom (C := QCat.{u}) W X)) ⊗ₘ
        (Subcomplex.ι (coherentCore (sHom (C := QCat.{u}) X Y)) ⊗ₘ
          Subcomplex.ι (coherentCore (sHom (C := QCat.{u}) Y Z)))).app n x)
    exact h
  homEquiv {X Y} :=
    { toFun f := Subcomplex.lift (eHomEquiv SSet (C := QCat.{u}) f) (by
        rintro n _ ⟨x, rfl⟩ e
        exact ⟨toUnit _ ≫ eHomEquiv SSet (C := QCat.{u}) f,
          (NatTrans.naturality_apply (eHomEquiv SSet (C := QCat.{u}) f) e.op x).symm⟩)
      invFun g := (eHomEquiv SSet (C := QCat.{u})).symm (g ≫ Subcomplex.ι _)
      left_inv f := (eHomEquiv SSet (C := QCat.{u})).symm_apply_apply f
      right_inv g := (cancel_mono (Subcomplex.ι _)).1
        ((eHomEquiv SSet (C := QCat.{u})).apply_symm_apply (g ≫ Subcomplex.ι _)) }
  homEquiv_id X := (cancel_mono (Subcomplex.ι _)).1 (eHomEquiv_id SSet (C := QCat.{u}) X)
  homEquiv_comp f g := by
    ext n x
    exact Subtype.ext (ConcreteCategory.congr_hom
      (NatTrans.congr_app (eHomEquiv_comp SSet (C := QCat.{u}) f g) n) x)

/-- The infinity-category of quasi-categories: the simplicial nerve of the quasi-categories with the
coherently invertible parts of the simplicial sets of maps. -/
noncomputable def quasicategoryOfQuasicategories : SSet.{u + 1} :=
  SimplicialNerve QCat.KanCore.{u}

/-- The adjunction is an adjoint equivalence: its unit and its counit are isomorphisms. -/
structure _root_.CategoryTheory.Bicategory.Adjunction.IsAdjointEquivalence {B : Type w}
    [Bicategory.{v, u} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    Prop where
  isIso_unit : IsIso adj.unit
  isIso_counit : IsIso adj.counit

/-- A natural choice, for every simplex of `A`, of a cone over it whose last vertex is `t`.  The
cone over `t` itself is degenerate. -/
structure RightConeFillers (A : SSet.{u}) (t : A _⦋0⦌) where
  /-- The cone over a simplex, a simplex of one dimension more. -/
  cone : A ⟶ SimplexCategory.addTop.op ⋙ A
  cone_face (n : SimplexCategory) (σ : A.obj (op n)) :
    A.map (SimplexCategory.δ (Fin.last (n.len + 1))).op (cone.app (op n) σ) = σ
  cone_last (n : SimplexCategory) (σ : A.obj (op n)) :
    A.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ (Fin.last _)).op (cone.app (op n) σ) = t
  cone_base : cone.app (op ⦋0⦌) t = A.map (SimplexCategory.σ 0).op t

/-- The homotopy from the identity of `A` to the constant map at `t` along the cones. -/
def RightConeFillers.unitHomotopy {A : SSet.{u}} {t : A _⦋0⦌} (D : RightConeFillers A t) :
    A ⊗ Δ[1] ⟶ A where
  app k := ↾fun x ↦ A.map (stdSimplex.objEquiv.{u} ((retractionR.{u} k.unop).app k
    (stdSimplex.objEquiv.{u}.symm (𝟙 k.unop), x.2))).op (D.cone.app k x.1)
  naturality k m f := by
    ext ⟨σ, b⟩
    obtain ⟨b, rfl⟩ := stdSimplex.objEquiv.{u}.symm.surjective b
    change A.map (stdSimplex.objEquiv ((retractionR.{u} m.unop).app m
        (stdSimplex.objEquiv.symm (𝟙 m.unop), Δ[1].map f (stdSimplex.objEquiv.{u}.symm b)))).op
        (D.cone.app m (A.map f σ)) =
      A.map f (A.map (stdSimplex.objEquiv ((retractionR.{u} k.unop).app k
        (stdSimplex.objEquiv.symm (𝟙 k.unop), stdSimplex.objEquiv.{u}.symm b))).op
          (D.cone.app k σ))
    rw [stdSimplex.map_objEquiv_symm, NatTrans.naturality_apply, Functor.comp_map,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    congr 3
    apply Quiver.Hom.unop_inj
    ext j
    change ((SimplexCategory.addTop.map f.unop).toOrderHom
        (if (f.unop ≫ b).toOrderHom j = 0 then j.castSucc else Fin.last _) : ℕ) =
      ((if b.toOrderHom (f.unop.toOrderHom j) = 0 then (f.unop.toOrderHom j).castSucc
        else Fin.last _ : Fin _) : ℕ)
    split_ifs <;> simp_all only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply, Fin.isValue, ↓reduceIte, op_unop, Fin.val_castSucc, Fin.val_last,
      SimplexCategory.addTop_map_apply_castSucc, SimplexCategory.addTop_map_apply_last]
    rfl

/-- The quasi-category `Δ[0]`. -/
noncomputable def QCat.point : QCat.{u} :=
  ⟨Δ[0], ⟨fun _ _ _ _ _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- The map from a quasi-category to the point. -/
noncomputable def QCat.toPoint (A : QCat.{u}) : A ⟶ QCat.point :=
  ObjectProperty.homMk (const (stdSimplex.obj₀Equiv.symm 0))

/-- The map from the point to `A` with the value `t`. -/
noncomputable def QCat.pointAt {A : QCat.{u}} (t : A.obj _⦋0⦌) : QCat.point ⟶ A :=
  ObjectProperty.homMk (const t)

/-- The homotopy along the cones, as an edge of the simplicial set of maps from `A` to itself. -/
noncomputable def RightConeFillers.unitEdge {A : SSet.{u}} {t : A _⦋0⦌}
    (D : RightConeFillers A t) : (sHom A A) _⦋1⦌ :=
  yonedaEquiv ((FunctorToTypes.functorHomEquiv A Δ[1] A).symm D.unitHomotopy)

/-- The homotopy along the cones, as a 2-morphism from the identity of `A` to the constant map at
`t`. -/
noncomputable def RightConeFillers.unit {A : QCat.{u}} {t : A.obj _⦋0⦌}
    (D : RightConeFillers A.obj t) : 𝟙 A ⟶ QCat.toPoint A ≫ QCat.pointAt t :=
  CatEnrichedOrdinary.Hom.mk (eqToHom (congrArg (hoFunctor.obj.equiv _).symm (by
    refine Functor.functorHom_ext fun n f ↦ ?_
    ext σ
    obtain ⟨m⟩ := n
    change σ = D.unitHomotopy.app (op m)
      (σ, stdSimplex.objEquiv.symm (f.unop ≫ SimplexCategory.δ 1))
    rw [SimplexCategory.eq_const_to_zero f.unop, SimplexCategory.const_comp]
    refine (D.cone_face m σ).symm.trans ?_
    change _ = A.obj.map _ (D.cone.app (op m) σ)
    congr 3
    apply Quiver.Hom.unop_inj
    ext j
    change ((SimplexCategory.δ (Fin.last (m.len + 1))).toOrderHom j : ℕ) =
      ((if (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 then j.castSucc else Fin.last _ :
        Fin _) : ℕ)
    simp only [Fin.isValue, SimplexCategory.mk_len, SimplexCategory.δ, SimplexCategory.mkHom,
      SimplexCategory.Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe,
      Fin.succAboveOrderEmb_apply, Fin.succAbove_last, Fin.succAbove_ne_zero_zero, ne_eq,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
      Fin.val_castSucc])) ≫
    Truncated.HomotopyCategory.homMk (Edge.mk' D.unitEdge).toTruncated ≫
      eqToHom (congrArg (hoFunctor.obj.equiv _).symm (by
        refine Functor.functorHom_ext fun n f ↦ ?_
        ext σ
        obtain ⟨m⟩ := n
        change D.unitHomotopy.app (op m)
          (σ, stdSimplex.objEquiv.symm (f.unop ≫ SimplexCategory.δ 0)) =
            A.obj.map (m.const ⦋0⦌ 0).op t
        rw [SimplexCategory.eq_const_to_zero f.unop, SimplexCategory.const_comp]
        refine Eq.trans ?_ (congrArg (A.obj.map (m.const ⦋0⦌ 0).op) (D.cone_last m σ))
        refine Eq.trans ?_ (Functor.map_comp_apply A.obj _ _ _)
        change A.obj.map _ (D.cone.app (op m) σ) = _
        congr 3)))

/-- The identity 2-morphism of the point, whose source is written as the map to `A` with the value
`t` followed by the map to the point. -/
noncomputable def RightConeFillers.counit {A : QCat.{u}} (t : A.obj _⦋0⦌) :
    QCat.pointAt t ≫ QCat.toPoint A ⟶ 𝟙 QCat.point :=
  eqToHom (ObjectProperty.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _))

end SSet

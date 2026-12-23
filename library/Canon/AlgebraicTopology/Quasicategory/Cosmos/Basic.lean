import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.AlgebraicTopology.Quasicategory.Complicial.Marked
import Canon.AlgebraicTopology.Quasicategory.Model.Cosmos

/-!
# Simplicial categories enriched in quasicategories

The simplicial sets of morphisms of such a category are quasicategories, and their isomorphism
classes of vertices give a notion of equivalence.  Quasi-pseudofunctors between these categories and
biequivalences are defined here, and cores, opposites and exponentiable isofibrations.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
open scoped SSet.modelCategoryQuillen

namespace SSet

/-- The terminal quasicategory, a point. -/
noncomputable abbrev QCat.terminal : QCat.{u} := QCat.point

/-- An invertible 2-cell between `f` and `g`: an isomorphism between them in the homotopy category
of the simplicial set of maps from `A` to `B`. -/
abbrev TwoIso {A B : SSet.{u}} (f g : A ⟶ B) : Type u :=
  (hoFunctor.obj.equiv (sHom A B)).symm (homEquiv' A B f) ≅
    (hoFunctor.obj.equiv (sHom A B)).symm (homEquiv' A B g)

namespace TwoIso

variable {A A' B B' X Y : SSet.{u}} {f g h : A ⟶ B}

/-- The identity 2-cell of two equal maps. -/
def ofEq (e : f = g) : TwoIso f g :=
  eqToIso (by rw [e])

/-- The image of the 2-cell `f ≅ g` under a map `φ : B^A ⟶ B'^{A'}` of functor spaces that sends `f`
to `f'` and `g` to `g'`. -/
def map (φ : sHom A B ⟶ sHom A' B') {f' g' : A' ⟶ B'}
    (hf : eHomEquiv SSet f ≫ φ = eHomEquiv SSet f')
    (hg : eHomEquiv SSet g ≫ φ = eHomEquiv SSet g') (α : TwoIso f g) : TwoIso f' g' :=
  eqToIso (congrArg (fun k ↦ (hoFunctor.obj.equiv (sHom A' B')).symm ((sHom A' B').unitHomEquiv k))
      hf).symm ≪≫ (hoFunctor.map φ).toFunctor.mapIso α ≪≫
    eqToIso (congrArg (fun k ↦ (hoFunctor.obj.equiv (sHom A' B')).symm
      ((sHom A' B').unitHomEquiv k)) hg)

/-- Restriction along `k` sends the vertex `f` to the vertex `k ≫ f`. -/
theorem restrict_vertex {C : Type w} [Category.{u} C] [SimplicialCategory C] {x y z : C}
    (k : x ⟶ y) (f : y ⟶ z) :
    eHomEquiv SSet f ≫ eHomWhiskerRight SSet k z = eHomEquiv SSet (k ≫ f) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]

/-- Composition with `k` sends the vertex `f` to the vertex `f ≫ k`. -/
theorem compose_vertex {C : Type w} [Category.{u} C] [SimplicialCategory C] {x y z : C}
    (f : x ⟶ y) (k : y ⟶ z) :
    eHomEquiv SSet f ≫ eHomWhiskerLeft SSet x k = eHomEquiv SSet (f ≫ k) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- The whiskered 2-cell `k ≫ f ≅ k ≫ g`. -/
def whiskerLeft (k : A' ⟶ A) (α : TwoIso f g) : TwoIso (k ≫ f) (k ≫ g) :=
  α.map (eHomWhiskerRight SSet k B) (restrict_vertex k f) (restrict_vertex k g)

/-- The whiskered 2-cell `f ≫ k ≅ g ≫ k`. -/
def whiskerRight (α : TwoIso f g) (k : B ⟶ B') : TwoIso (f ≫ k) (g ≫ k) :=
  α.map (eHomWhiskerLeft SSet A k) (compose_vertex f k) (compose_vertex g k)

open CartesianMonoidalCategory in
/-- The map `B^A ⟶ (B × Y)^(A × X)` that sends `f` to `f × k`. -/
def prodMap (A B : SSet.{u}) (k : X ⟶ Y) : sHom A B ⟶ sHom (A ⊗ X) (B ⊗ Y) :=
  MonoidalClosed.curry (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (ihom.ev A).app B)
    (fst _ _ ≫ snd _ _ ≫ k))

open CartesianMonoidalCategory in
/-- `prodMap` sends the vertex `f` to the vertex `f × k`. -/
theorem prodMap_vertex (f : A ⟶ B) (k : X ⟶ Y) :
    eHomEquiv SSet f ≫ prodMap A B k = eHomEquiv SSet (f ⊗ₘ k) := by
  let e : 𝟙_ SSet.{u} ⟶ (ihom A).obj B := MonoidalClosed.curry ((ρ_ A).hom ≫ f)
  have h : (A ⊗ X) ◁ e ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (ihom.ev A).app B)
      (fst _ _ ≫ snd _ _ ≫ k) = (ρ_ _).hom ≫ (f ⊗ₘ k) := by
    have h₁ : A ◁ e ≫ (ihom.ev A).app B = (ρ_ A).hom ≫ f :=
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app _ _ _
    have h₂ : (A ⊗ X) ◁ e ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
        lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A ◁ e := by
      ext1 <;> simp
    ext1
    · rw [Category.assoc, lift_fst, reassoc_of% h₂, h₁]
      simp [rightUnitor_hom]
    · simp [rightUnitor_hom]
  have h' := MonoidalClosed.curry_natural_left e (lift (lift (fst (A ⊗ X) ((ihom A).obj B) ≫
    fst _ _) (snd _ _) ≫ (ihom.ev A).app B) (fst _ _ ≫ snd _ _ ≫ k))
  rw [h] at h'
  exact h'.symm

/-- The 2-cell `f × k ≅ g × k`. -/
def tensorRight (α : TwoIso f g) (k : X ⟶ Y) : TwoIso (f ⊗ₘ k) (g ⊗ₘ k) :=
  α.map (prodMap A B k) (prodMap_vertex f k) (prodMap_vertex g k)

/-- The 2-cell `k × f ≅ k × g`. -/
def tensorLeft (k : X ⟶ Y) (α : TwoIso f g) : TwoIso (k ⊗ₘ f) (k ⊗ₘ g) :=
  ofEq (by simp) ≪≫ whiskerRight (whiskerLeft (β_ X A).hom (tensorRight α k)) (β_ B Y).hom ≪≫
    ofEq (by simp)

/-- The identity 2-cell of a map with itself is the identity. -/
theorem ofEq_rfl (f : A ⟶ B) : ofEq (rfl : f = f) = Iso.refl _ := rfl

@[simp]
theorem ofEq_trans (e : f = g) (e' : g = h) : ofEq e ≪≫ ofEq e' = ofEq (e.trans e') := by
  subst e e'
  exact Iso.refl_trans _

@[simp]
theorem ofEq_trans_assoc {h' : A ⟶ B} (e : f = g) (e' : g = h) (α : TwoIso h h') :
    ofEq e ≪≫ ofEq e' ≪≫ α = ofEq (e.trans e') ≪≫ α := by
  rw [← ofEq_trans e e', Iso.trans_assoc]

/-- The image of an identity 2-cell is an identity 2-cell. -/
theorem map_ofEq (φ : sHom A B ⟶ sHom A' B') {f' g' : A' ⟶ B'}
    (hf : eHomEquiv SSet f ≫ φ = eHomEquiv SSet f')
    (hg : eHomEquiv SSet g ≫ φ = eHomEquiv SSet g') (e : f = g) :
    map φ hf hg (ofEq e) = ofEq ((eHomEquiv SSet).injective
      (hf.symm.trans ((congrArg (eHomEquiv SSet · ≫ φ) e).trans hg))) := by
  subst e
  obtain rfl : f' = g' := (eHomEquiv SSet).injective (hf.symm.trans hg)
  rw [ofEq_rfl, map, Functor.mapIso_refl]
  exact (congrArg (eqToIso _ ≪≫ ·) (Iso.refl_trans _)).trans (eqToIso_trans _ _)

@[simp]
theorem whiskerLeft_ofEq (k : A' ⟶ A) (e : f = g) :
    whiskerLeft k (ofEq e) = ofEq (congrArg (k ≫ ·) e) :=
  map_ofEq _ _ _ e

@[simp]
theorem whiskerRight_ofEq (e : f = g) (k : B ⟶ B') :
    whiskerRight (ofEq e) k = ofEq (congrArg (· ≫ k) e) :=
  map_ofEq _ _ _ e

@[simp]
theorem tensorRight_ofEq (e : f = g) (k : X ⟶ Y) :
    tensorRight (ofEq e) k = ofEq (congrArg (· ⊗ₘ k) e) :=
  map_ofEq _ _ _ e

@[simp]
theorem tensorLeft_ofEq (k : X ⟶ Y) (e : f = g) :
    tensorLeft k (ofEq e) = ofEq (congrArg (k ⊗ₘ ·) e) := by
  simp only [tensorLeft, tensorRight_ofEq, whiskerLeft_ofEq, whiskerRight_ofEq, ofEq_trans]

end TwoIso

end SSet

namespace CategoryTheory.SimplicialCategory

/-- The simplicial sets of morphisms of `C` are quasicategories. -/
class IsQuasicategoricallyEnriched (C : Type u) [Category.{v} C] [SimplicialCategory C] : Prop where
  quasicategory (x y : C) : SSet.Quasicategory (sHom x y)

attribute [instance] IsQuasicategoricallyEnriched.quasicategory

instance : IsQuasicategoricallyEnriched SSet.QCat.{u} :=
  ⟨fun X Y ↦ haveI := Y.property; inferInstanceAs (SSet.Quasicategory ((ihom X.obj).obj Y.obj))⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]

/-- The morphism `f` is an equivalence: for some `g` both composites are isomorphic to the
identities in the homotopy categories of the simplicial sets of endomorphisms. -/
def IsHoEquivalence {a b : C} (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, SSet.VertexIso (sHom a a) (homEquiv' a a (f ≫ g)) (homEquiv' a a (𝟙 a)) ∧
    SSet.VertexIso (sHom b b) (homEquiv' b b (g ≫ f)) (homEquiv' b b (𝟙 b))

/-- Composition with the identity on the left is the left unitor. -/
theorem eId_whiskerRight_comp (x y : C) :
    eId SSet x ▷ sHom x y ≫ sHomComp x x y = (λ_ (sHom x y)).hom := by
  rw [← cancel_epi (λ_ (sHom x y)).inv, e_id_comp, Iso.inv_hom_id]

/-- Composition with the identity on the right is the right unitor. -/
theorem whiskerLeft_eId_comp (x y : C) :
    sHom x y ◁ eId SSet y ≫ sHomComp x y y = (ρ_ (sHom x y)).hom := by
  rw [← cancel_epi (ρ_ (sHom x y)).inv, e_comp_id, Iso.inv_hom_id]

/-- A 1-cell in the middle of a composite may be composed with either factor. -/
theorem whiskerLeft_eHomWhiskerRight_comp (w : C) {x y : C} (f : x ⟶ y) (z : C) :
    sHom w x ◁ eHomWhiskerRight SSet f z ≫ sHomComp w x z =
      eHomWhiskerLeft SSet w f ▷ sHom y z ≫ sHomComp w y z := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight]
  simp only [MonoidalCategory.whiskerLeft_comp_assoc, comp_whiskerRight_assoc, whisker_assoc_symm,
    triangle_assoc_comp_left_inv_assoc, e_assoc', Category.assoc]

/-- The identities of `x` and of `y`, composed with `f : x ⟶ y`, give the same vertex. -/
theorem eId_comp_eHomWhiskerLeft {x y : C} (f : x ⟶ y) :
    eId SSet x ≫ eHomWhiskerLeft SSet x f = eId SSet y ≫ eHomWhiskerRight SSet f y := by
  rw [← eHomEquiv_id, ← eHomEquiv_id, SSet.TwoIso.compose_vertex, SSet.TwoIso.restrict_vertex,
    Category.id_comp, Category.comp_id]

open SSet.TwoIso

variable (C D) in
/-- A quasi-pseudofunctor `C ⇀ D`: a map on objects, maps of functor spaces, and invertible 2-cells
that compare identities and composites. The 2-cells obey the three laws of a pseudofunctor, in the
homotopy 2-category: `map_assoc` on `C(w, x) × C(x, y) × C(y, z)` (both ways to take a triple
composite apart agree), `map_id_comp` and `map_comp_id` on `C(x, y)` (the composition cell at an
identity is the unit cell). The maps compared by `ofEq` are equal. -/
structure QuasiPseudofunctor where
  /-- The map on objects. -/
  obj : C → D
  /-- The maps on morphisms. -/
  map (x y : C) : sHom x y ⟶ sHom (obj x) (obj y)
  /-- The 2-cells for the identities. -/
  mapId (x : C) : SSet.TwoIso (eId SSet (obj x)) (eId SSet x ≫ map x x)
  /-- The 2-cells for the composites. -/
  mapComp (x y z : C) : SSet.TwoIso (sHomComp x y z ≫ map x z)
    ((map x y ⊗ₘ map y z) ≫ sHomComp (obj x) (obj y) (obj z))
  map_assoc (w x y z : C) :
    whiskerLeft (sHomComp w x y ▷ sHom y z) (mapComp w y z) ≪≫
        ofEq (by rw [whiskerRight_comp_tensorHom_assoc]) ≪≫
      whiskerRight (tensorRight (mapComp w x y) (map y z)) (sHomComp (obj w) (obj y) (obj z)) =
    ofEq (by rw [← e_assoc'_assoc, Category.assoc]) ≪≫
      whiskerLeft ((α_ _ _ _).hom ≫ sHom w x ◁ sHomComp x y z) (mapComp w x z) ≪≫
        ofEq (by rw [Category.assoc, Category.assoc, whiskerLeft_comp_tensorHom_assoc]) ≪≫
      whiskerRight (whiskerLeft (α_ _ _ _).hom (tensorLeft (map w x) (mapComp x y z)))
        (sHomComp (obj w) (obj x) (obj z)) ≪≫
        ofEq (by
          rw [Category.assoc, ← tensorHom_comp_whiskerLeft_assoc, ← associator_naturality_assoc,
            e_assoc', tensorHom_comp_whiskerRight_assoc])
  map_id_comp (x y : C) :
    whiskerLeft (eId SSet x ▷ sHom x y) (mapComp x x y) =
      ofEq (by
          rw [reassoc_of% eId_whiskerRight_comp x y, MonoidalCategory.tensorHom_def',
            Category.assoc, eId_whiskerRight_comp, leftUnitor_naturality]) ≪≫
        whiskerRight (tensorRight (mapId x) (map x y)) (sHomComp (obj x) (obj x) (obj y)) ≪≫
        ofEq (by rw [whiskerRight_comp_tensorHom_assoc])
  map_comp_id (x y : C) :
    whiskerLeft (sHom x y ◁ eId SSet y) (mapComp x y y) =
      ofEq (by
          rw [reassoc_of% whiskerLeft_eId_comp x y, MonoidalCategory.tensorHom_def,
            Category.assoc, whiskerLeft_eId_comp, rightUnitor_naturality]) ≪≫
        whiskerRight (tensorLeft (map x y) (mapId y)) (sHomComp (obj x) (obj y) (obj y)) ≪≫
        ofEq (by rw [whiskerLeft_comp_tensorHom_assoc])

namespace QuasiPseudofunctor

/-- An enriched functor as a quasi-pseudofunctor; all its 2-cells are identities. -/
def ofEnrichedFunctor (F : EnrichedFunctor SSet.{v} C D) : QuasiPseudofunctor C D where
  obj := F.obj
  map := F.map
  mapId x := ofEq (F.map_id x).symm
  mapComp x y z := ofEq (F.map_comp x y z)
  map_assoc w x y z := by simp
  map_id_comp x y := by simp
  map_comp_id x y := by simp

/-- `G` is a biequivalence: every object of `D` is equivalent to a value of `G`, and the maps on the
simplicial sets of morphisms are equivalences. -/
def IsBiequivalence (G : QuasiPseudofunctor C D) : Prop :=
  (∀ b : D, ∃ (a : C) (e : G.obj a ⟶ b), IsHoEquivalence e) ∧
    ∀ x y : C, IsHoEquivalence (C := SSet.{v}) (G.map x y)

/-- A quasi-pseudonatural transformation `F ⇒ G`: 1-cells `F x ⟶ G x` and, for each pair of objects,
an invertible naturality 2-cell. The 2-cells respect composition (`naturality_comp`, on
`C(x, y) × C(y, z)`: the cells of the two factors, pasted with the composition cells of `F` and `G`,
give the cell of the composite) and identities (`naturality_id`). -/
structure StrongTrans (F G : QuasiPseudofunctor C D) where
  /-- The 1-cell at an object. -/
  app (x : C) : F.obj x ⟶ G.obj x
  /-- The 2-cell for the morphisms from `x` to `y`. -/
  naturality (x y : C) : SSet.TwoIso (F.map x y ≫ eHomWhiskerLeft SSet (F.obj x) (app y))
    (G.map x y ≫ eHomWhiskerRight SSet (app x) (G.obj y))
  naturality_comp (x y z : C) :
    whiskerRight (F.mapComp x y z) (eHomWhiskerLeft SSet (F.obj x) (app z)) ≪≫
        ofEq (by rw [Category.assoc, eComp_eHomWhiskerLeft, tensorHom_comp_whiskerLeft_assoc]) ≪≫
      whiskerRight (tensorLeft (F.map x y) (naturality y z))
        (sHomComp (F.obj x) (F.obj y) (G.obj z)) ≪≫
        ofEq (by rw [← tensorHom_comp_whiskerLeft_assoc, whiskerLeft_eHomWhiskerRight_comp,
          tensorHom_comp_whiskerRight_assoc]) ≪≫
      whiskerRight (tensorRight (naturality x y) (G.map y z))
        (sHomComp (F.obj x) (G.obj y) (G.obj z)) =
    ofEq (Category.assoc _ _ _) ≪≫ whiskerLeft (sHomComp x y z) (naturality x z) ≪≫
        ofEq (Category.assoc _ _ _).symm ≪≫
      whiskerRight (G.mapComp x y z) (eHomWhiskerRight SSet (app x) (G.obj z)) ≪≫
        ofEq (by rw [Category.assoc, eComp_eHomWhiskerRight, tensorHom_comp_whiskerRight_assoc])
  naturality_id (x : C) :
    whiskerRight (F.mapId x) (eHomWhiskerLeft SSet (F.obj x) (app x)) ≪≫
        ofEq (Category.assoc _ _ _) ≪≫ whiskerLeft (eId SSet x) (naturality x x) =
      ofEq (eId_comp_eHomWhiskerLeft (app x)) ≪≫
        whiskerRight (G.mapId x) (eHomWhiskerRight SSet (app x) (G.obj x)) ≪≫
        ofEq (Category.assoc _ _ _)

/-- The 1-cells of the transformation `φ` are equivalences. -/
def StrongTrans.IsEquivalence {F G : QuasiPseudofunctor C D} (φ : F.StrongTrans G) : Prop :=
  ∀ x : C, IsHoEquivalence (φ.app x)

end QuasiPseudofunctor

/-- A simplicial category whose simplicial sets of morphisms are quasicategories. -/
structure QuasiCategoricallyEnrichedCat where
  /-- The type of the objects. -/
  carrier : Type (v + 1)
  [category : Category.{v} carrier]
  [simplicial : SimplicialCategory carrier]
  [quasi : IsQuasicategoricallyEnriched carrier]

attribute [instance] QuasiCategoricallyEnrichedCat.category
  QuasiCategoricallyEnrichedCat.simplicial QuasiCategoricallyEnrichedCat.quasi

namespace QuasiCategoricallyEnrichedCat

/-- The equivalence relation generated by the enriched functors that are biequivalences. -/
def Biequivalent : QuasiCategoricallyEnrichedCat.{v} → QuasiCategoricallyEnrichedCat.{v} →
    Prop :=
  Relation.EqvGen fun X Y ↦ ∃ F : EnrichedFunctor SSet.{v} X.carrier Y.carrier,
    (QuasiPseudofunctor.ofEnrichedFunctor F).IsBiequivalence

/-- The simplicial category of the quasicategories. -/
def qcat : QuasiCategoricallyEnrichedCat.{u} := ⟨SSet.QCat.{u}⟩

end QuasiCategoricallyEnrichedCat

/-- The simplicial set of the points of `Aop`, its morphisms from the terminal object, is equivalent
to the opposite of that of `A`. -/
def IsOpposite {one : C} (_ : IsTerminal one) (A Aop : C) : Prop :=
  ∃ e : sHom one Aop ⟶ (sHom one A).op, IsHoEquivalence (C := SSet.{v}) e

variable (C) in
/-- A copy of `C`, whose simplicial sets of morphisms are the cores of those of `C`. -/
def Core : Type u := C

instance : Category.{v} (Core C) := inferInstanceAs (Category C)

noncomputable instance : SimplicialCategory (Core C) where
  Hom X Y := (SSet.coherentCore (sHom (C := C) X Y)).toSSet
  id X := SSet.Subcomplex.lift (eId SSet (C := C) X) (by
    rintro n _ ⟨x, rfl⟩ e
    refine ⟨CartesianMonoidalCategory.toUnit _ ≫ eId SSet (C := C) X,
      Eq.trans ?_ (NatTrans.naturality_apply (eId SSet (C := C) X) e.op x)⟩
    rfl)
  comp X Y Z := SSet.Subcomplex.lift ((SSet.Subcomplex.ι _ ⊗ₘ SSet.Subcomplex.ι _) ≫
      eComp SSet (C := C) X Y Z) (by
    rintro n _ ⟨⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩, rfl⟩ e
    obtain ⟨j₁, h₁⟩ := hσ e
    obtain ⟨j₂, h₂⟩ := hτ e
    refine ⟨CartesianMonoidalCategory.lift j₁ j₂ ≫ eComp SSet (C := C) X Y Z, Eq.trans ?_
      (NatTrans.naturality_apply (eComp SSet (C := C) X Y Z) e.op
        (x := ((σ, τ) : (sHom (C := C) X Y).obj n × (sHom (C := C) Y Z).obj n)))⟩
    change (eComp SSet (C := C) X Y Z).app _
      ((CartesianMonoidalCategory.lift j₁ j₂).app _ SSet.coherentIso.hom.edge) = _
    congr 1
    exact Prod.ext
      (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst j₁ j₂) _) _).trans h₁)
      (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd j₁ j₂) _) _).trans h₂))
  id_comp X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet (C := C) X Y) n)
      ((SSet.coherentCore (sHom (C := C) X Y)).ι.app n x)
    exact h
  comp_id X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet (C := C) X Y) n)
      ((SSet.coherentCore (sHom (C := C) X Y)).ι.app n x)
    exact h
  assoc W X Y Z := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_assoc SSet (C := C) W X Y Z) n)
      ((SSet.Subcomplex.ι (SSet.coherentCore (sHom (C := C) W X)) ⊗ₘ
        (SSet.Subcomplex.ι (SSet.coherentCore (sHom (C := C) X Y)) ⊗ₘ
          SSet.Subcomplex.ι (SSet.coherentCore (sHom (C := C) Y Z)))).app n x)
    exact h
  homEquiv {X Y} :=
    { toFun f := SSet.Subcomplex.lift (eHomEquiv SSet (C := C) f) (by
        rintro n _ ⟨x, rfl⟩ e
        refine ⟨CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet (C := C) f,
          Eq.trans ?_ (NatTrans.naturality_apply (eHomEquiv SSet (C := C) f) e.op x)⟩
        rfl)
      invFun g := (eHomEquiv SSet (C := C)).symm (g ≫ SSet.Subcomplex.ι _)
      left_inv f := (eHomEquiv SSet (C := C)).symm_apply_apply f
      right_inv g := (cancel_mono (SSet.Subcomplex.ι _)).1
        ((eHomEquiv SSet (C := C)).apply_symm_apply (g ≫ SSet.Subcomplex.ι _)) }
  homEquiv_id X := (cancel_mono (SSet.Subcomplex.ι _)).1 (eHomEquiv_id SSet (C := C) X)
  homEquiv_comp f g := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (eHomEquiv_comp SSet (C := C) f g) n) x
    exact h

/-- A cotensor of `A` by a Kan complex into which the simplicial set `U` maps by an anodyne
extension. -/
structure CoreWeakCotensor (U : SSet.{v}) (A : C) where
  /-- The Kan complex. -/
  replacement : SSet.{v}
  kanComplex : SSet.KanComplex replacement
  /-- The anodyne extension. -/
  unit : U ⟶ replacement
  anodyne : (SSet.modelCategoryQuillen.J.{v}.rlp).llp unit
  /-- The cotensor by the Kan complex. -/
  cotensor : EnrichedCotensor SSet.{v} replacement A

/-- The morphism `ι` makes `K` the core of `A`.  The simplicial sets of morphisms to `K` are Kan
complexes, and for every object `G` with this property composition with `ι` is an equivalence from
the morphisms `G ⟶ K` to the core of the morphisms `G ⟶ A`. -/
def IsGroupoidCore {K A : C} (ι : K ⟶ A) : Prop :=
  (∀ X : C, SSet.KanComplex (sHom X K)) ∧
    ∀ G : C, (∀ X : C, SSet.KanComplex (sHom X G)) →
      ∃ c : sHom G K ⟶ (SSet.coherentCore (sHom G A)).toSSet,
        c ≫ (SSet.coherentCore (sHom G A)).ι = eHomWhiskerLeft SSet G ι ∧
          IsHoEquivalence (C := SSet.{v}) c

/-- The morphism `g` over `B` is an equivalence on the fibre over each point of `B`. -/
def IsFiberwiseEquivalence {one E F B : C} (_ : IsTerminal one) {p : E ⟶ B} {q : F ⟶ B}
    [∀ b : one ⟶ B, HasPullback p b] [∀ b : one ⟶ B, HasPullback q b]
    (g : E ⟶ F) (w : g ≫ q = p) : Prop :=
  ∀ b : one ⟶ B, IsHoEquivalence (pullback.map p b q b g (𝟙 one) (𝟙 B)
    (by simp only [Category.comp_id, w]) (by simp only [Category.comp_id, Category.id_comp]))

end CategoryTheory.SimplicialCategory

namespace SSet

/-- `f` is an isofibration between quasicategories, and pullback along `f` has a right adjoint that
preserves the isofibrations to the base and those between them. -/
def IsExponentiableIsofibration {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  Quasicategory A ∧ Quasicategory B ∧ joyalFibrations f ∧
    ∃ (P : Over A ⥤ Over B) (_ : Over.pullback f ⊣ P),
      (∀ X : Over A, joyalFibrations X.hom → joyalFibrations (P.obj X).hom) ∧
        ∀ ⦃X Y : Over A⦄ (h : X ⟶ Y), joyalFibrations X.hom → joyalFibrations Y.hom →
          joyalFibrations h.left → joyalFibrations (P.map h).left

end SSet

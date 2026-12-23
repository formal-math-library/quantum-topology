import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic
import Canon.AlgebraicTopology.Quasicategory.Comma
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj

namespace CosmosBasicSanity

universe w v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
open scoped SSet.modelCategoryQuillen
open SimplicialCategory.QuasiPseudofunctor SimplicialCategory.QuasiCategoricallyEnrichedCat

/-- The empty simplicial set, the bottom subcomplex of `Δ⁰`. -/
abbrev emptySSet : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet

/-- The empty simplicial set has no simplices. -/
theorem emptySSet_false {n : SimplexCategoryᵒᵖ} (x : emptySSet.{u}.obj n) : False := by
  obtain ⟨_, h⟩ := x
  simp at h

/-- The vertex of `Δ⁰`. -/
noncomputable abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- The empty category, with objects in `Type (u + 1)` and homs in `Type u`. -/
local instance emptyCategory : Category.{u} PEmpty.{u + 2} where
  Hom a _ := a.elim
  id a := a.elim
  comp {a} := a.elim
  id_comp {a} := a.elim
  comp_id {a} := a.elim
  assoc {a} := a.elim

/-- The empty simplicial category. -/
local instance emptySimplicial : SimplicialCategory PEmpty.{u + 2} where
  Hom a _ := a.elim
  id a := a.elim
  comp a := a.elim
  id_comp a := a.elim
  comp_id a := a.elim
  assoc a := a.elim
  homEquiv {a} := a.elim
  homEquiv_id a := a.elim
  homEquiv_comp {a} := a.elim

/-- The empty simplicial category is (vacuously) quasi-categorically enriched. -/
instance : IsQuasicategoricallyEnriched PEmpty.{u + 2} := ⟨fun a ↦ a.elim⟩

/-- The empty simplicial functor into quasi-categories. -/
def emptyFunctor : EnrichedFunctor SSet.{u} PEmpty.{u + 2} SSet.QCat.{u} where
  obj a := a.elim
  map a := a.elim
  map_id a := a.elim
  map_comp a := a.elim

/-- The empty quasi-categorically enriched category, bundled. -/
def emptyCat : QuasiCategoricallyEnrichedCat.{u} := ⟨PEmpty.{u + 2}⟩

/-- `Δ⁰` is a terminal simplicial set. -/
noncomputable abbrev ptTerminal : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀

/-- `Δ⁰` has one simplex in each degree. -/
instance subsingleton_pt_obj (m : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj m) :=
  ⟨fun _ _ ↦ SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))⟩

/-- A map with a two-sided strict inverse is an equivalence in the homotopy 2-category. -/
theorem isHoEquivalence_of_comp_eq {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {a b : C} (f : a ⟶ b) (g : b ⟶ a) (h₁ : f ≫ g = 𝟙 a) (h₂ : g ≫ f = 𝟙 b) :
    IsHoEquivalence f :=
  ⟨g, ⟨eqToIso (by rw [h₁])⟩, ⟨eqToIso (by rw [h₂])⟩⟩

/-- Isomorphisms are equivalences in the homotopy 2-category. -/
theorem isHoEquivalence_of_iso {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {a b : C} (e : a ≅ b) : IsHoEquivalence e.hom :=
  isHoEquivalence_of_comp_eq e.hom e.inv e.hom_inv_id e.inv_hom_id

/-- The constant map `B ⟶ B^{Δ⁰}` is an isomorphism. -/
theorem isIso_toEHomStdSimplexZero (B : SSet.{u}) : IsIso B.toEHomStdSimplexZero := by
  have (n : SimplexCategoryᵒᵖ) : IsIso (B.toEHomStdSimplexZero.app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun b b' h ↦ ?_, fun φ ↦ ⟨φ.app n (𝟙 n) (SSet.stdSimplex.const 0 0 n), ?_⟩⟩
    · have h' := ConcreteCategory.congr_hom
        (Functor.HomObj.congr_app h n (𝟙 n)) (SSet.stdSimplex.const 0 0 n)
      have h'' : B.map (𝟙 n) b = B.map (𝟙 n) b' := h'
      simpa only [CategoryTheory.Functor.map_id, id_apply] using h''
    · refine Functor.functorHom_ext fun m f ↦ ?_
      ext x
      have h' := ConcreteCategory.congr_hom (φ.naturality f (𝟙 n))
        (SSet.stdSimplex.const 0 0 n)
      have h'' : φ.app m f ((Δ[0] : SSet.{u}).map f (SSet.stdSimplex.const 0 0 n)) =
          B.map f (φ.app n (𝟙 n) (SSet.stdSimplex.const 0 0 n)) := by
        simpa only [Functor.rightOp_obj, Fin.isValue, Functor.flip_obj_map, yoneda_map_app,
          Functor.flip_obj_obj, yoneda_obj_obj, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Category.id_comp, comp_apply] using h'
      rw [Subsingleton.elim x ((Δ[0] : SSet.{u}).map f (SSet.stdSimplex.const 0 0 n))]
      exact h''.symm
  exact NatIso.isIso_of_isIso_app _

/-- `Fun(Δ⁰, B) ≅ B`. -/
noncomputable def sHomPtIso (B : SSet.{u}) : sHom (Δ[0] : SSet.{u}) B ≅ B :=
  haveI := isIso_toEHomStdSimplexZero B
  (asIso B.toEHomStdSimplexZero).symm

/-- `Fun(X, Δ⁰)` has at most one simplex in each degree. -/
instance subsingleton_sHom_pt (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((sHom X (Δ[0] : SSet.{u})).obj n) :=
  ⟨fun a b ↦ Functor.functorHom_ext fun _ _ ↦ by ext; exact Subsingleton.elim _ _⟩

/-- Maps into `Fun(X, Δ⁰)` are equal. -/
theorem sHom_pt_ext {S X : SSet.{u}} (f g : S ⟶ sHom X (Δ[0] : SSet.{u})) : f = g := by
  ext n x
  exact Subsingleton.elim _ _

/-- `Fun(X, Δ⁰)` is terminal. -/
noncomputable def isTerminal_sHom_pt (X : SSet.{u}) : IsTerminal (sHom X (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const (homEquiv' X _ (ptTerminal.from X)))
    (fun _ _ ↦ sHom_pt_ext _ _)

/-- `Fun(X, Δ⁰)` is a Kan complex. -/
theorem kanComplex_sHom_pt (X : SSet.{u}) : SSet.KanComplex (sHom X (Δ[0] : SSet.{u})) :=
  (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) (isTerminal_sHom_pt X)).2 inferInstance

/-- `Δ¹` is a quasi-category (it is isomorphic to the nerve of `[1]`). -/
instance quasicategory_stdSimplex_one : SSet.Quasicategory (Δ[1] : SSet.{u}) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling'
      (σ₀ ≫ (SSet.stdSimplex.isoNerve.{u} 1).hom) h0 hn
    exact ⟨σ ≫ (SSet.stdSimplex.isoNerve.{u} 1).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- The interval `Δ¹`, the nerve of `[1] = {0 < 1}`, as a quasi-category. -/
noncomputable abbrev interval : SSet.QCat.{u} := ⟨Δ[1], inferInstance⟩

/-- Post-whiskering the vertex named by `f` by `g` names `f ≫ g`. -/
theorem eHomEquiv_comp_eHomWhiskerLeft {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet f ≫ eHomWhiskerLeft SSet X g = eHomEquiv SSet (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- Pre-whiskering the vertex named by `g` by `f` names `f ≫ g`. -/
theorem eHomEquiv_comp_eHomWhiskerRight {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Z = eHomEquiv SSet (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]

/-- Pre-whiskering the identity vertex by `f` names `f`. -/
theorem eId_comp_eHomWhiskerRight {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {X Y : C} (f : X ⟶ Y) : eId SSet Y ≫ eHomWhiskerRight SSet f Y = eHomEquiv SSet f := by
  rw [← eHomEquiv_id, eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]

/-- `𝟙` is terminal among quasi-categories. -/
theorem isTerminal_terminal : Nonempty (IsTerminal SSet.QCat.terminal.{u}) :=
  ⟨IsTerminal.ofUniqueHom (fun A ↦ SSet.QCat.toPoint A) (fun A f ↦ by
    ext1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- `𝟙` is the nerve of the terminal category `[0] = {0}`. -/
theorem terminal_iso_nerve :
    Nonempty (SSet.QCat.terminal.{u}.obj ≅ nerve (ULift.{u} (Fin 1))) :=
  ⟨SSet.stdSimplex.isoNerve 0⟩

/-- Identities are equivalences in the homotopy 2-category. -/
theorem isHoEquivalence_id {C : Type u} [Category.{v} C] [SimplicialCategory C] (a : C) :
    IsHoEquivalence (𝟙 a) :=
  ⟨𝟙 a, ⟨eqToIso (by rw [Category.comp_id])⟩, ⟨eqToIso (by rw [Category.comp_id])⟩⟩

/-- `∅ ⟶ Δ⁰` is not an equivalence of simplicial sets: there is no map back. -/
theorem not_isHoEquivalence_empty :
    ¬ IsHoEquivalence (C := SSet.{u}) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
  rintro ⟨g, -, -⟩
  exact emptySSet_false (g.app _ pt)

/-- The identity simplicial functor of `QCat` is a biequivalence. -/
theorem isBiequivalence_id :
    (ofEnrichedFunctor (EnrichedFunctor.id SSet.{u} SSet.QCat.{u})).IsBiequivalence :=
  ⟨fun b ↦ ⟨b, 𝟙 b, isHoEquivalence_id b⟩, fun _ _ ↦ isHoEquivalence_id (C := SSet.{u}) _⟩

/-- The functor from the empty category into `QCat` is not a biequivalence (not surjective on
objects up to equivalence). -/
theorem not_isBiequivalence_empty : ¬ (ofEnrichedFunctor emptyFunctor.{u}).IsBiequivalence := by
  intro h
  obtain ⟨a, -⟩ := h.1 SSet.QCat.point
  exact a.elim

/-- The inclusion `core* QCat ⟶ QCat`, a simplicial functor. -/
noncomputable def coreInclusion : EnrichedFunctor SSet.{u} (Core SSet.QCat.{u}) SSet.QCat.{u} where
  obj X := X
  map X Y := (SSet.coherentCore (sHom (C := SSet.QCat.{u}) X Y)).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The constant simplicial functor `core* QCat ⟶ QCat` at the point `Δ⁰`. -/
noncomputable def constPoint : EnrichedFunctor SSet.{u} (Core SSet.QCat.{u}) SSet.QCat.{u} where
  obj _ := SSet.QCat.point
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ eId SSet SSet.QCat.point.{u}
  map_id _ := sHom_pt_ext _ _
  map_comp _ _ _ := sHom_pt_ext _ _

/-- The quasi-pseudofunctor `core* QCat ⇀ QCat` of the core inclusion. -/
noncomputable def coreInclusionPseudofunctor :
    QuasiPseudofunctor (Core SSet.QCat.{u}) SSet.QCat.{u} :=
  ofEnrichedFunctor coreInclusion

/-- The unit constraint of a simplicial functor is the identity 2-cell (transport along
`F.map_id`). -/
theorem ofEnrichedFunctor_mapId_hom {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    (x : C) : ((ofEnrichedFunctor F).mapId x).hom = eqToHom (by
      dsimp only [ofEnrichedFunctor]; rw [F.map_id]) :=
  rfl

/-- The composition constraint of a simplicial functor is the identity 2-cell (transport along
`F.map_comp`). -/
theorem ofEnrichedFunctor_mapComp_hom {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    (x y z : C) : ((ofEnrichedFunctor F).mapComp x y z).hom = eqToHom (by
      dsimp only [ofEnrichedFunctor]; rw [F.map_comp]) :=
  rfl

/-- Dictionary for `mapComp`: the printed `α_{x,y,z}` runs from `∘ (G_{y,z} × G_{x,y})` to
`G_{x,z} ∘` on `K(y,z) × K(x,y)`; here `mapComp` runs the other way, so the printed `α` is its
inverse, and the factors stand in the order `C(x,y) ⊗ C(y,z)`: precomposed with the braiding,
`(G ⊗ G) ≫ sHomComp` is the printed `G_{y,z} × G_{x,y}` followed by the printed composition. -/
theorem mapComp_dictionary {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (G : QuasiPseudofunctor C D)
    (x y z : C) :
    Nonempty (SSet.TwoIso ((G.map x y ⊗ₘ G.map y z) ≫ sHomComp (G.obj x) (G.obj y) (G.obj z))
      (sHomComp x y z ≫ G.map x z)) ∧
    (β_ (sHom y z) (sHom x y)).hom ≫ (G.map x y ⊗ₘ G.map y z) ≫
        sHomComp (G.obj x) (G.obj y) (G.obj z) =
      (G.map y z ⊗ₘ G.map x y) ≫ (β_ _ _).hom ≫ sHomComp (G.obj x) (G.obj y) (G.obj z) :=
  ⟨⟨(G.mapComp x y z).symm⟩, by
    rw [← Category.assoc (G.map y z ⊗ₘ G.map x y), BraidedCategory.braiding_naturality,
      Category.assoc]⟩

/-- The core inclusion acts on homs by the core inclusions `core(B^A) ⊆ B^A`. -/
theorem coreInclusionPseudofunctor_map (X Y : Core SSet.QCat.{u}) :
    coreInclusionPseudofunctor.map X Y = (SSet.coherentCore (sHom (C := SSet.QCat.{u}) X Y)).ι :=
  rfl

/-- Whiskering a 2-cell with equal maps gives the same 2-cell. -/
theorem whiskerRight_comm_ofEq {A B B' : SSet.{u}} {f g : A ⟶ B} {l : A ⟶ B'}
    (α : SSet.TwoIso f g) {k k' : B ⟶ B'} (e : k = k') (h₁ : g ≫ k = l) (h₂ : f ≫ k = f ≫ k')
    (h₃ : g ≫ k' = l) :
    SSet.TwoIso.whiskerRight α k ≪≫ SSet.TwoIso.ofEq h₁ =
      SSet.TwoIso.ofEq h₂ ≪≫ SSet.TwoIso.whiskerRight α k' ≪≫ SSet.TwoIso.ofEq h₃ := by
  subst e
  exact (Iso.refl_trans _).symm

/-- The identity quasi-pseudonatural transformation. -/
def transId {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : QuasiPseudofunctor C D) :
    F.StrongTrans F where
  app _ := 𝟙 _
  naturality _ _ := SSet.TwoIso.ofEq (by simp)
  naturality_comp x y z := by
    simp only [SSet.TwoIso.tensorLeft_ofEq, SSet.TwoIso.tensorRight_ofEq,
      SSet.TwoIso.whiskerLeft_ofEq, SSet.TwoIso.whiskerRight_ofEq, SSet.TwoIso.ofEq_trans,
      SSet.TwoIso.ofEq_trans_assoc]
    exact whiskerRight_comm_ofEq _ (by simp) _ _ _
  naturality_id x := by
    simp only [SSet.TwoIso.whiskerLeft_ofEq, SSet.TwoIso.ofEq_trans]
    exact whiskerRight_comm_ofEq _ (by simp) _ _ _

/-- The naturality 2-cells of the identity transformation are identity 2-cells. -/
theorem transId_naturality_hom {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : QuasiPseudofunctor C D) (x y : C) :
    ((transId F).naturality x y).hom = eqToHom (by simp [transId]) :=
  rfl

/-- A quasi-pseudofunctor is strict if its unit and composition cells are identity 2-cells. -/
def IsStrict {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : QuasiPseudofunctor C D) : Prop :=
  (∀ x, ∃ e, F.mapId x = SSet.TwoIso.ofEq e) ∧ ∀ x y z, ∃ e, F.mapComp x y z = SSet.TwoIso.ofEq e

/-- The quasi-pseudofunctor of a simplicial functor is strict. -/
theorem isStrict_ofEnrichedFunctor {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D) :
    IsStrict (ofEnrichedFunctor F) :=
  ⟨fun x ↦ ⟨(F.map_id x).symm, rfl⟩, fun x y z ↦ ⟨F.map_comp x y z, rfl⟩⟩

/-- A strictly natural family of 1-cells between strict quasi-pseudofunctors is a transformation
whose naturality 2-cells are identities. -/
def transOfEq {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] {F G : QuasiPseudofunctor C D}
    (hF : IsStrict F) (hG : IsStrict G) (app : ∀ x, F.obj x ⟶ G.obj x)
    (h : ∀ x y, F.map x y ≫ eHomWhiskerLeft SSet (F.obj x) (app y) =
      G.map x y ≫ eHomWhiskerRight SSet (app x) (G.obj y)) : F.StrongTrans G where
  app := app
  naturality x y := SSet.TwoIso.ofEq (h x y)
  naturality_comp x y z := by
    obtain ⟨e, he⟩ := hF.2 x y z
    obtain ⟨e', he'⟩ := hG.2 x y z
    simp only [he, he', SSet.TwoIso.tensorLeft_ofEq, SSet.TwoIso.tensorRight_ofEq,
      SSet.TwoIso.whiskerLeft_ofEq, SSet.TwoIso.whiskerRight_ofEq, SSet.TwoIso.ofEq_trans]
  naturality_id x := by
    obtain ⟨e, he⟩ := hF.1 x
    obtain ⟨e', he'⟩ := hG.1 x
    simp only [he, he', SSet.TwoIso.whiskerLeft_ofEq, SSet.TwoIso.whiskerRight_ofEq,
      SSet.TwoIso.ofEq_trans]

/-- The transformation from the core inclusion to the constant functor at the point, with
components the maps `A ⟶ Δ⁰` (not identities) and identity naturality 2-cells (in the terminal
homotopy category of `Fun(core Fun(A, B), Fun(A, Δ⁰))`). -/
noncomputable def toPointTrans :
    coreInclusionPseudofunctor.{u}.StrongTrans (ofEnrichedFunctor constPoint.{u}) :=
  transOfEq (isStrict_ofEnrichedFunctor _) (isStrict_ofEnrichedFunctor _)
    (fun X ↦ SSet.QCat.toPoint X) fun _ _ ↦ sHom_pt_ext _ _

/-- The components of `toPointTrans` are the maps to the point. -/
theorem toPointTrans_app (X : Core SSet.QCat.{u}) :
    toPointTrans.app X = SSet.QCat.toPoint X :=
  rfl

/-- The constant simplicial functor `core* QCat ⟶ QCat` at the interval `Δ¹`. -/
noncomputable def constInterval :
    EnrichedFunctor SSet.{u} (Core SSet.QCat.{u}) SSet.QCat.{u} where
  obj _ := interval
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ eId SSet interval.{u}
  map_id _ := by
    rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
      (_ ≫ CartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    have h : (λ_ _).inv ≫ (eId SSet interval.{u} ⊗ₘ eId SSet interval.{u}) ≫
        eComp SSet interval.{u} interval.{u} interval.{u} = eId SSet interval.{u} := by
      rw [unitors_inv_equal, MonoidalCategory.tensorHom_def, Category.assoc,
        ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
    rw [Iso.inv_comp_eq] at h
    rw [← tensorHom_comp_tensorHom, Category.assoc, h]
    simp only [← Category.assoc]
    exact congrArg (· ≫ eId SSet interval.{u}) (CartesianMonoidalCategory.toUnit_unique _ _)

/-- The map `A ⟶ Δ¹` constant at the vertex `0`. -/
noncomputable def constZero (A : SSet.QCat.{u}) : A ⟶ interval.{u} :=
  ObjectProperty.homMk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))

/-- Both naturality composites of `toIntervalTrans` are the constant map at the vertex named by
`constZero X`. -/
theorem toIntervalTrans_naturality_eq (X Y : Core SSet.QCat.{u}) :
    coreInclusionPseudofunctor.map X Y ≫ eHomWhiskerLeft SSet (coreInclusionPseudofunctor.obj X)
        (constZero (coreInclusionPseudofunctor.obj Y)) =
      (ofEnrichedFunctor constInterval).map X Y ≫
        eHomWhiskerRight SSet (constZero (coreInclusionPseudofunctor.obj X))
          ((ofEnrichedFunctor constInterval).obj Y) := by
  have hl : coreInclusionPseudofunctor.map X Y ≫ eHomWhiskerLeft SSet
      (coreInclusionPseudofunctor.obj X) (SSet.QCat.toPoint (coreInclusionPseudofunctor.obj Y)) =
      CartesianMonoidalCategory.toUnit _ ≫
        eHomEquiv SSet (SSet.QCat.toPoint (coreInclusionPseudofunctor.obj X)) :=
    sHom_pt_ext _ _
  have hc : eHomWhiskerLeft SSet (coreInclusionPseudofunctor.obj X)
      (constZero (coreInclusionPseudofunctor.obj Y)) = eHomWhiskerLeft SSet
        (coreInclusionPseudofunctor.obj X) (SSet.QCat.toPoint (coreInclusionPseudofunctor.obj Y)) ≫
      eHomWhiskerLeft SSet (coreInclusionPseudofunctor.obj X)
        (SSet.QCat.pointAt (A := interval.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    rw [← eHomWhiskerLeft_comp]
    congr 1
  have hz : eHomEquiv SSet (SSet.QCat.toPoint (coreInclusionPseudofunctor.obj X)) ≫
      eHomWhiskerLeft SSet (coreInclusionPseudofunctor.obj X)
        (SSet.QCat.pointAt (A := interval.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      eHomEquiv SSet (constZero (coreInclusionPseudofunctor.obj X)) := by
    rw [eHomEquiv_comp_eHomWhiskerLeft]
    congr 1
  dsimp only [ofEnrichedFunctor, constInterval]
  rw [Category.assoc, eId_comp_eHomWhiskerRight, hc, reassoc_of% hl, hz]

/-- The transformation from the core inclusion `core* QCat ⇀ QCat` to the constant functor at the
interval `Δ¹`, with components the maps `A ⟶ Δ¹` constant at `0`. Both naturality composites are
the constant map, so the naturality 2-cells are identities, in the homotopy category of
`Fun(core Fun(A, B), Fun(A, Δ¹))`, which is not terminal. -/
noncomputable def toIntervalTrans :
    coreInclusionPseudofunctor.{u}.StrongTrans (ofEnrichedFunctor constInterval.{u}) :=
  transOfEq (isStrict_ofEnrichedFunctor _) (isStrict_ofEnrichedFunctor _)
    (fun X ↦ constZero X) toIntervalTrans_naturality_eq

/-- The identity transformation is a quasi-pseudonatural equivalence. -/
theorem transId_isEquivalence {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (F : QuasiPseudofunctor C D) :
    (transId F).IsEquivalence :=
  fun _ ↦ isHoEquivalence_id _

/-- Out of the empty category every transformation is (vacuously) an equivalence. -/
theorem isEquivalence_of_empty {D : Type u} [Category.{u} D] [SimplicialCategory D]
    {F G : QuasiPseudofunctor PEmpty.{u + 2} D} (φ : F.StrongTrans G) : φ.IsEquivalence :=
  fun x ↦ x.elim

/-- The empty quasi-category, the nerve of the empty category. -/
noncomputable def emptyQCat : SSet.QCat.{u} :=
  ⟨nerve (Discrete PEmpty.{u + 1}), inferInstance⟩

/-- `toPointTrans` is not an equivalence: its component `∅ ⟶ Δ⁰` has no map back. -/
theorem not_isEquivalence_toPointTrans : ¬ toPointTrans.{u}.IsEquivalence := by
  intro h
  obtain ⟨g, -, -⟩ := h emptyQCat
  exact ((g.hom.app _ pt).obj 0).as.elim

/-- Biequivalence preserves (non)emptiness of the object type. -/
theorem nonempty_iff_of_biequivalent {X Y : QuasiCategoricallyEnrichedCat.{u}}
    (h : X.Biequivalent Y) : Nonempty X.carrier ↔ Nonempty Y.carrier := by
  unfold QuasiCategoricallyEnrichedCat.Biequivalent at h
  induction h with
  | rel X Y hXY =>
    obtain ⟨F, hF⟩ := hXY
    exact ⟨fun ⟨x⟩ ↦ ⟨F.obj x⟩, fun ⟨y⟩ ↦ let ⟨a, _⟩ := hF.1 y; ⟨a⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `QCat` is biequivalent to itself, via the identity. -/
theorem biequivalent_qcat : qcat.{u}.Biequivalent qcat :=
  Relation.EqvGen.rel _ _ ⟨EnrichedFunctor.id SSet.{u} SSet.QCat.{u}, isBiequivalence_id⟩

/-- The empty quasi-categorically enriched category is not biequivalent to `QCat`. -/
theorem not_biequivalent_empty : ¬ emptyCat.{u}.Biequivalent qcat := by
  intro h
  obtain ⟨a⟩ := (nonempty_iff_of_biequivalent h).2 ⟨SSet.QCat.point⟩
  exact a.elim

/-- `∅` is not an opposite of `Δ⁰`: `(Δ⁰)^op` has a vertex, `Fun(Δ⁰, ∅)` has none. -/
theorem not_isOpposite_empty : ¬ IsOpposite ptTerminal.{u} Δ[0] emptySSet := by
  rintro ⟨_, g, -, -⟩
  exact emptySSet_false (((homEquiv' _ _).symm (g.app _
    (SSet.opObjEquiv.symm (homEquiv' _ _ (𝟙 (Δ[0] : SSet.{u})))))).app _ pt)

/-- The opposite simplicial set `A^op` is an opposite of `A`. -/
theorem isOpposite_op (A : SSet.{u}) : IsOpposite ptTerminal A A.op :=
  ⟨(sHomPtIso A.op ≪≫ SSet.opFunctor.mapIso (sHomPtIso A).symm).hom, isHoEquivalence_of_iso _⟩

/-- Every 1-cell `x ⟶ y` is a vertex of the core hom `core C(x, y)` of `core* C`. -/
theorem mem_core_vertex {C : Type u} [Category.{v} C] [SimplicialCategory C] (x y : C)
    (f : x ⟶ y) : homEquiv' x y f ∈ (SSet.coherentCore (sHom x y)).obj (op ⦋0⦌) := by
  intro e
  obtain rfl : e = SimplexCategory.const _ _ 0 := Subsingleton.elim _ _
  exact ⟨SSet.const (homEquiv' x y f), rfl⟩

/-- The image of a coherent isomorphism `coherentIso ⟶ S` lies in the core of `S`: every edge of
`coherentIso` is the image of its forward edge under an endomap of `coherentIso`. -/
theorem range_le_coherentCore {S : SSet.{u}} (j : SSet.coherentIso.{u} ⟶ S) :
    SSet.Subcomplex.range j ≤ SSet.coherentCore S := by
  rintro n _ ⟨s, rfl⟩ e
  let ε : ComposableArrows WalkingIso.{u} 1 := SSet.coherentIso.map e.op s
  let m : SSet.coherentIso.{u} ⟶ SSet.coherentIso.{u} := nerveMap
    (Codiscrete.functor fun x : WalkingIso.{u} ↦ (if x.as.down then ε.right else ε.left).as)
  refine ⟨m ≫ j, Eq.trans ?_ (NatTrans.naturality_apply j e.op s)⟩
  have hm : m.app (op ⦋1⦌) SSet.coherentIso.hom.edge = ε :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  exact congrArg (j.app _) hm

/-- Every edge of a hom of `core* C` is coherently invertible inside that hom: it extends along
`Δ¹ ⟶ coherentIso` to a map `coherentIso ⟶ core C(X, Y)`. (False for the full `C(X, Y)`, e.g.
the edge `0 → 1` of `Fun(Δ⁰, Δ¹) ≅ Δ¹`.) -/
theorem exists_coherentIso_core_edge {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (X Y : Core C) (σ : (sHom X Y) _⦋1⦌) :
    ∃ j : SSet.coherentIso.{v} ⟶ sHom X Y, j.app _ SSet.coherentIso.hom.edge = σ := by
  obtain ⟨τ, hτ⟩ := σ
  obtain ⟨j, hj⟩ := hτ (𝟙 _)
  refine ⟨SSet.Subcomplex.lift j (range_le_coherentCore j), Subtype.ext ?_⟩
  exact hj.trans (by simp)

/-- Composition in `core* C` is restricted from `C`. -/
theorem core_sHomComp_ι {C : Type u} [Category.{v} C] [SimplicialCategory C] (X Y Z : Core C) :
    sHomComp X Y Z ≫ (SSet.coherentCore (sHom (C := C) X Z)).ι =
      ((SSet.coherentCore (sHom (C := C) X Y)).ι ⊗ₘ (SSet.coherentCore (sHom (C := C) Y Z)).ι) ≫
        sHomComp (C := C) X Y Z :=
  rfl

/-- The edge `0 → 1` of `Δ¹`. -/
noncomputable abbrev edge01 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)

/-- The edge `0 → 1` of `Δ¹` has no inverse: a 2-simplex with faces `0 → 1` and a degenerate
edge would be a monotone map `[2] → [1]` with `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 0`. -/
theorem edge01_not_invertible {x : (Δ[1] : SSet.{u}) _⦋0⦌}
    (s : (Δ[1] : SSet.{u}) _⦋2⦌) (h₂ : (Δ[1] : SSet.{u}).δ 2 s = edge01)
    (h₁ : (Δ[1] : SSet.{u}).δ 1 s = (Δ[1] : SSet.{u}).σ 0 x) : False := by
  have a0 : s 0 = 0 := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ t 0) h₂
  have a1 : s 1 = 1 := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ t 1) h₂
  have b0 : s 0 = x 0 := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ t 0) h₁
  have b2 : s 2 = x 0 := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ t 1) h₁
  have hm := SSet.stdSimplex.monotone_apply s (show (1 : Fin 3) ≤ 2 by decide)
  simp only at hm
  rw [a1, b2, ← b0, a0] at hm
  exact absurd hm (by decide)

/-- In `core* QCat`, no edge of the hom from `Δ⁰` to `Δ¹` is sent by the core inclusion to the
edge `0 → 1` of `Fun(Δ⁰, Δ¹) ≅ Δ¹`: the hom of `core* QCat` omits the non-invertible edge. -/
theorem not_exists_core_edge01 :
    ¬ ∃ σ : (sHom (C := Core SSet.QCat.{u}) SSet.QCat.point interval) _⦋1⦌,
      (SSet.coherentCore (sHom (C := SSet.QCat.{u}) SSet.QCat.point interval)).ι.app _ σ =
        (sHomPtIso (Δ[1] : SSet.{u})).inv.app _ edge01 := by
  rintro ⟨⟨τ, hτ⟩, h⟩
  obtain ⟨j, hj⟩ := hτ (𝟙 _)
  let k := j ≫ (sHomPtIso (Δ[1] : SSet.{u})).hom
  have hk : edge01.{u} = k.app _ SSet.coherentIso.hom.edge := by
    have hτ' : τ = (sHomPtIso (Δ[1] : SSet.{u})).inv.app _ edge01 := h
    change _ = (sHomPtIso (Δ[1] : SSet.{u})).hom.app _ (j.app _ _)
    rw [hj, op_id, CategoryTheory.Functor.map_id, hτ']
    exact (Iso.inv_hom_id_app_apply (sHomPtIso (Δ[1] : SSet.{u})) _ _).symm
  let I := SSet.coherentIso.invStructOfEqMapHom (f := SSet.Edge.mk' edge01.{u}) hk
  exact edge01_not_invertible I.homInvId.simplex I.homInvId.d₂ I.homInvId.d₁

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Every map from `U` into a Kan complex extends along the unit `U ⟶ Ũ` of a weak cotensor. -/
theorem exists_extension_unit {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {U : SSet.{v}} {A : C} (P : CoreWeakCotensor U A) {K : SSet.{v}} [SSet.KanComplex K]
    (f : U ⟶ K) : ∃ g : P.replacement ⟶ K, P.unit ≫ g = f := by
  have hK : J.{v}.rlp (terminal.from K) := by
    rw [← fibration_iff, ← isFibrant_iff_of_isTerminal _ terminalIsTerminal]
    assumption
  have := P.anodyne _ hK
  have sq : CommSq f P.unit (terminal.from K) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

open HomotopicalAlgebra in
/-- If the unit `U ⟶ Ũ` of a weak cotensor is invertible, `U` is already a Kan complex. -/
theorem kanComplex_of_isIso_unit {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {U : SSet.{v}} {A : C} (P : CoreWeakCotensor U A) [IsIso P.unit] : SSet.KanComplex U := by
  have := P.kanComplex
  have : Fibration (terminal.from P.replacement) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 this
  exact (isFibrant_iff_of_isTerminal (P.unit ≫ terminal.from _) terminalIsTerminal).2
    inferInstance

/-- `𝟙 : Δ⁰ ⟶ Δ⁰` is a groupoid core of `Δ⁰` in `SSet`. -/
theorem isGroupoidCore_id_pt : IsGroupoidCore (𝟙 (Δ[0] : SSet.{u})) := by
  refine ⟨kanComplex_sHom_pt, fun G _ ↦ ?_⟩
  have hle : SSet.Subcomplex.range (𝟙 (sHom G (Δ[0] : SSet.{u}))) ≤
      SSet.coherentCore (sHom G (Δ[0] : SSet.{u})) := by
    rintro n _ ⟨x, rfl⟩ e
    exact ⟨(isTerminal_sHom_pt G).from _, Subsingleton.elim _ _⟩
  have hext {S : SSet.{u}} (f g : S ⟶ (SSet.coherentCore (sHom G (Δ[0] : SSet.{u}))).toSSet) :
      f = g := by
    ext n x
    exact Subtype.ext (Subsingleton.elim _ _)
  exact ⟨SSet.Subcomplex.lift _ hle, sHom_pt_ext _ _,
    isHoEquivalence_of_comp_eq _ (SSet.Subcomplex.ι _) (sHom_pt_ext _ _) (hext _ _)⟩

/-- `∅ ⊆ Δ⁰` is not a groupoid core: `Fun(Δ⁰, ∅) = ∅` is not equivalent to
`core Fun(Δ⁰, Δ⁰) = Δ⁰`. -/
theorem not_isGroupoidCore_empty :
    ¬ IsGroupoidCore (C := SSet.{u}) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
  rintro ⟨-, h⟩
  obtain ⟨_, -, g, -, -⟩ := h Δ[0] kanComplex_sHom_pt
  exact emptySSet_false (((homEquiv' _ _).symm (g.app _ ⟨homEquiv' _ _ (𝟙 (Δ[0] : SSet.{u})),
    mem_core_vertex (C := SSet.{u}) _ _ _⟩)).app _ pt)

/-- The identity over `B` is a fiberwise equivalence. -/
theorem isFiberwiseEquivalence_id {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {one E B : C} (h : IsTerminal one) (p : E ⟶ B) [∀ b : one ⟶ B, HasPullback p b] :
    IsFiberwiseEquivalence h (𝟙 E) (Category.id_comp p) := by
  intro b
  convert isHoEquivalence_id (pullback p b) using 1
  apply pullback.hom_ext <;> simp

/-- Over a base with no points every map is a fiberwise equivalence. -/
theorem isFiberwiseEquivalence_of_no_points :
    IsFiberwiseEquivalence ptTerminal.{u} (p := 𝟙 emptySSet.{u}) (q := 𝟙 emptySSet.{u}) (𝟙 _)
      (by simp) :=
  fun b ↦ (emptySSet_false (b.app _ pt)).elim

/-- Over `Δ⁰`, the inclusion `∅ ⊆ Δ⁰` (over `Δ⁰` by itself) into `𝟙 Δ⁰` is not a fiberwise
equivalence: its fiber `∅ ⟶ Δ⁰` has no map back. -/
theorem not_isFiberwiseEquivalence_empty :
    ¬ IsFiberwiseEquivalence ptTerminal.{u} (p := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
      (q := 𝟙 (Δ[0] : SSet.{u})) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Category.comp_id _) := by
  intro h
  obtain ⟨g, -, -⟩ := h (𝟙 _)
  exact emptySSet_false
    ((pullback.lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) rfl ≫ g ≫ pullback.fst _ _).app _ pt)

/-- The identity of a quasi-category is an exponentiable isofibration. -/
theorem isExponentiableIsofibration_id (A : SSet.{u}) [SSet.Quasicategory A] :
    SSet.IsExponentiableIsofibration (𝟙 A) :=
  ⟨inferInstance, inferInstance, fun _ _ _ _ ↦ inferInstance,
    𝟭 _, Adjunction.id.ofNatIsoLeft Over.pullbackId.symm,
    fun _ h ↦ h, fun _ _ _ _ _ h ↦ h⟩

open SSet in
/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]` would extend
to `Δ[2]`, and the image of the top simplex would have all three vertices. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The identity of the inner horn `Λ[2, 1]` (not a quasi-category) is not an exponentiable
isofibration. -/
theorem not_isExponentiableIsofibration_id_horn :
    ¬ SSet.IsExponentiableIsofibration (𝟙 (Λ[2, 1] : SSet.{u})) :=
  fun h ↦ not_quasicategory_horn h.1

/-- Quasi-categories, with hom quasi-categories `B^A`, are quasi-categorically enriched.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 10.2.1.
See more: Riehl–Verity, Infinity category theory from scratch, Example 1.2.3 (qCat) with Definition
1.2.1; Riehl, Homotopy coherent structures, arXiv:1801.07404, Example III.1.1; Riehl–Verity, The
2-category theory of quasi-categories, arXiv:1306.5144. -/
theorem isQuasicategoricallyEnriched_qcat : IsQuasicategoricallyEnriched SSet.QCat.{u} :=
  inferInstance

/-- `QCat`, bundled as a large quasi-categorically enriched category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §10.0.
See more: Riehl–Verity, Infinity category theory from scratch, Example 1.2.3 (qCat) with Definition
1.2.1; Riehl, Homotopy coherent structures, arXiv:1801.07404, Example III.1.1; Riehl–Verity, The
2-category theory of quasi-categories, arXiv:1306.5144. -/
def qcatEnrichedCat : QuasiCategoricallyEnrichedCat.{u} := ⟨SSet.QCat.{u}⟩

/-! ### Twisted composition cells

The unit laws determine the composition cells at identities. So the constant functor at the
classifying space `B(ℤ/2)` stops being a quasi-pseudofunctor when its composition cells are twisted
by the non-trivial automorphism. -/

section Twist

open CartesianMonoidalCategory

/-- The functor of homotopy categories induced by a map with a left inverse is faithful. -/
theorem faithful_hoFunctor_map {X Y : SSet.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ X) (h : φ ≫ ψ = 𝟙 X) :
    (SSet.hoFunctor.map φ).toFunctor.Faithful := by
  have e : (SSet.hoFunctor.map φ).toFunctor ⋙ (SSet.hoFunctor.map ψ).toFunctor = 𝟭 _ :=
    congrArg (fun k ↦ k.toFunctor) ((SSet.hoFunctor.map_comp φ ψ).symm.trans
      ((congrArg _ h).trans (SSet.hoFunctor.map_id X)))
  have : ((SSet.hoFunctor.map φ).toFunctor ⋙ (SSet.hoFunctor.map ψ).toFunctor).Faithful := by
    rw [e]; infer_instance
  exact Functor.Faithful.of_comp _ (SSet.hoFunctor.map ψ).toFunctor

/-- Isomorphisms can be cancelled on both sides. -/
theorem eq_of_conj_eq {E : Type*} [Category* E] {a b c d : E} (p : a ≅ b) (q : c ≅ d) {x y : b ≅ c}
    (h : p ≪≫ x ≪≫ q = p ≪≫ y ≪≫ q) : x = y := by
  ext
  simpa using congrArg Iso.hom h

/-- Whiskering 2-cells with an isomorphism loses nothing. -/
theorem whiskerLeft_injective {A A' B : SSet.{u}} {f g : A ⟶ B} (k : A' ⟶ A) [IsIso k] :
    Function.Injective (SSet.TwoIso.whiskerLeft (f := f) (g := g) k) := by
  intro α β h
  have := faithful_hoFunctor_map (eHomWhiskerRight SSet k B) (eHomWhiskerRight SSet (inv k) B)
    (by rw [← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id])
  exact (SSet.hoFunctor.map (eHomWhiskerRight SSet k B)).toFunctor.mapIso_injective
    (eq_of_conj_eq _ _ h)

/-- If the functor space `C(x, x)` is a point, two quasi-pseudofunctors with the same objects, maps
and unit cells have the same composition cells at `(x, x, y)`. -/
theorem mapComp_heq {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type w} [Category.{v} D] [SimplicialCategory D] {F G : QuasiPseudofunctor C D}
    (ho : F.obj = G.obj) (hm : F.map ≍ G.map) (hi : F.mapId ≍ G.mapId) (x y : C)
    (hx : IsTerminal (sHom x x)) : F.mapComp x x y ≍ G.mapComp x x y := by
  have : IsIso (eId SSet x) := isIso_of_isTerminal isTerminalTensorUnit hx _
  obtain ⟨o, m, i, c, _, h, _⟩ := F
  obtain ⟨o', m', i', c', _, h', _⟩ := G
  obtain rfl : o = o' := ho
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hi
  exact heq_of_eq (whiskerLeft_injective _ ((h x y).trans (h' x y).symm))

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev SignGroup := Multiplicative (ZMod 2)

/-- The classifying space `B(ℤ/2)`: the nerve of the group as a category with one object. -/
abbrev signNerve : SSet.{0} := nerve (SingleObj SignGroup)

/-- Multiplication of morphisms of the one-object category. -/
def signMul (a b : SignGroup) : SignGroup := a * b

/-- Multiplication `B(ℤ/2) × B(ℤ/2) ⟶ B(ℤ/2)`. -/
def nerveMul : signNerve ⊗ signNerve ⟶ signNerve where
  app n := TypeCat.ofHom fun p : signNerve.obj n × signNerve.obj n ↦
    ({ obj _ := SingleObj.star _
       map f := signMul (p.1.map f) (p.2.map f)
       map_id x := (congrArg₂ signMul (p.1.map_id x) (p.2.map_id x)).trans
         (one_mul (1 : SignGroup))
       map_comp f g := (congrArg₂ signMul (p.1.map_comp f g) (p.2.map_comp f g)).trans
         (mul_mul_mul_comm (G := SignGroup) _ _ _ _) } : signNerve.obj n)
  naturality _ _ _ := rfl

/-- The constant map to the vertex of `B(ℤ/2)`. -/
def nerveOne (X : SSet.{0}) : X ⟶ signNerve where
  app n := TypeCat.ofHom fun _ ↦ ((Functor.const _).obj (SingleObj.star _) : signNerve.obj n)
  naturality _ _ _ := rfl

theorem lift_nerveOne_nerveMul (X : SSet.{0}) (f : X ⟶ signNerve) :
    lift (nerveOne X) f ≫ nerveMul = f := by
  ext n x
  refine _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
  exact (one_mul (M := SignGroup) ((f.app n x).map g)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem lift_nerveMul_nerveOne (X : SSet.{0}) (f : X ⟶ signNerve) :
    lift f (nerveOne X) ≫ nerveMul = f := by
  ext n x
  refine _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
  exact (mul_one (M := SignGroup) ((f.app n x).map g)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `B(ℤ/2)` has one vertex. -/
theorem signNerve_vertex_eq (v w : signNerve _⦋0⦌) : v = w := by
  refine _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  obtain rfl : g = 𝟙 i := Subsingleton.elim _ _
  rw [v.map_id, w.map_id]
  rfl

/-- The vertex of `B(ℤ/2)` has a non-trivial automorphism in the homotopy category. -/
theorem exists_aut_signNerve (v : signNerve _⦋0⦌) :
    ∃ α : (SSet.hoFunctor.obj.equiv signNerve).symm v ≅
      (SSet.hoFunctor.obj.equiv signNerve).symm v, α ≠ Iso.refl _ := by
  let e : SSet.hoFunctor.obj signNerve ≅ Cat.of (SingleObj SignGroup) :=
    nerveFunctorCompHoFunctorIso.app (Cat.of (SingleObj SignGroup))
  let E : SSet.hoFunctor.obj signNerve ≌ SingleObj SignGroup := Cat.equivOfIso e
  let s := (SSet.hoFunctor.obj.equiv signNerve).symm v
  have h : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  let g : E.functor.obj s ≅ E.functor.obj s :=
    { hom := (Multiplicative.ofAdd (1 : ZMod 2) : SignGroup)
      inv := (Multiplicative.ofAdd (1 : ZMod 2) : SignGroup)
      hom_inv_id := h
      inv_hom_id := h }
  refine ⟨E.functor.preimageIso g, fun h ↦ ?_⟩
  have h₁ : E.functor.mapIso (E.functor.preimageIso g) = g := by ext; simp
  rw [h] at h₁
  have h₂ : (1 : SignGroup) = Multiplicative.ofAdd (1 : ZMod 2) :=
    (E.functor.map_id s).symm.trans (congrArg Iso.hom h₁)
  exact absurd h₂ (by decide)

/-- The map `A ⟶ Fun(B(ℤ/2), B(ℤ/2))` constant at the identity. -/
noncomputable def constId (A : SSet.{0}) : A ⟶ sHom signNerve signNerve :=
  toUnit A ≫ eId SSet signNerve

/-- `B(ℤ/2) ⟶ Fun(A, Fun(B(ℤ/2), B(ℤ/2)))`, by multiplication. -/
noncomputable def mulFamily (A : SSet.{0}) :
    signNerve ⟶ (ihom A).obj ((ihom signNerve).obj signNerve) :=
  MonoidalClosed.curry (snd A signNerve ≫ MonoidalClosed.curry nerveMul)

/-- Evaluation at a point of `A` and at the vertex of `B(ℤ/2)`. -/
noncomputable def evalFamily {A : SSet.{0}} (a : 𝟙_ SSet.{0} ⟶ A) :
    (ihom A).obj ((ihom signNerve).obj signNerve) ⟶ signNerve :=
  (lift (toUnit _ ≫ a) (𝟙 _) ≫ (ihom.ev A).app _) ≫
    lift (nerveOne _) (𝟙 _) ≫ (ihom.ev signNerve).app signNerve

theorem mulFamily_evalFamily {A : SSet.{0}} (a : 𝟙_ SSet.{0} ⟶ A) :
    mulFamily A ≫ evalFamily a = 𝟙 signNerve := by
  have h₁ : mulFamily A ≫ lift (toUnit _ ≫ a) (𝟙 _) ≫ (ihom.ev A).app _ =
      MonoidalClosed.curry nerveMul := by
    have : mulFamily A ≫ lift (toUnit _ ≫ a) (𝟙 _) =
        lift (toUnit _ ≫ a) (𝟙 _) ≫ A ◁ mulFamily A := by
      ext1 <;> simp
    rw [← Category.assoc, this, Category.assoc, mulFamily,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_snd_assoc, Category.id_comp]
  have h₂ : MonoidalClosed.curry nerveMul ≫ lift (nerveOne _) (𝟙 _) =
      lift (nerveOne _) (𝟙 _) ≫ signNerve ◁ MonoidalClosed.curry nerveMul := by
    ext1
    · simp; rfl
    · simp
  have h₃ : MonoidalClosed.curry nerveMul ≫ lift (nerveOne _) (𝟙 _) ≫
      (ihom.ev signNerve).app signNerve = 𝟙 signNerve := by
    rw [← Category.assoc, h₂, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      lift_nerveOne_nerveMul]
  rw [evalFamily, ← Category.assoc, h₁]
  exact h₃

theorem nerveOne_mulFamily (A : SSet.{0}) :
    nerveOne (𝟙_ SSet.{0}) ≫ mulFamily A = eHomEquiv SSet (constId A) := by
  have he {A X : SSet.{0}} (f : A ⟶ X) :
      eHomEquiv SSet f = MonoidalClosed.curry (fst A (𝟙_ SSet.{0}) ≫ f) := rfl
  have h₁ : nerveOne (𝟙_ SSet.{0}) ≫ MonoidalClosed.curry nerveMul = eId SSet signNerve := by
    have h : signNerve ◁ nerveOne (𝟙_ SSet.{0}) ≫ nerveMul = fst signNerve (𝟙_ SSet.{0}) := by
      rw [← lift_nerveMul_nerveOne _ (fst signNerve (𝟙_ SSet.{0}))]; rfl
    rw [← eHomEquiv_id, he, Category.comp_id, ← MonoidalClosed.curry_natural_left, h]
  rw [he, mulFamily, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd_assoc, h₁, constId,
    ← Category.assoc]
  congr 2

/-- A non-trivial automorphism of a vertex is carried along a map with a left inverse. -/
theorem exists_aut_of_retract {X Y : SSet.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ X) (h : φ ≫ ψ = 𝟙 X)
    {v : X _⦋0⦌} {w : Y _⦋0⦌} (hw : φ.app (op ⦋0⦌) v = w)
    (α : (SSet.hoFunctor.obj.equiv X).symm v ≅ (SSet.hoFunctor.obj.equiv X).symm v)
    (hα : α ≠ Iso.refl _) :
    ∃ β : (SSet.hoFunctor.obj.equiv Y).symm w ≅ (SSet.hoFunctor.obj.equiv Y).symm w,
      β ≠ Iso.refl _ := by
  subst hw
  have := faithful_hoFunctor_map φ ψ h
  refine ⟨(SSet.hoFunctor.map φ).toFunctor.mapIso α, fun h ↦ hα
    (Iso.ext ((SSet.hoFunctor.map φ).toFunctor.map_injective ?_))⟩
  have h' : (SSet.hoFunctor.map φ).toFunctor.map α.hom = 𝟙 _ := congrArg Iso.hom h
  exact h'.trans ((SSet.hoFunctor.map φ).toFunctor.map_id
    ((SSet.hoFunctor.obj.equiv X).symm v)).symm

/-- If `A` has a point, a map equal to `constId A` has a non-trivial invertible 2-cell to itself. -/
theorem exists_twoIso_ne {A : SSet.{0}} (a : 𝟙_ SSet.{0} ⟶ A) {f : A ⟶ sHom signNerve signNerve}
    (hf : f = constId A) : ∃ α : SSet.TwoIso f f, α ≠ Iso.refl _ := by
  subst hf
  obtain ⟨α, hα⟩ := exists_aut_signNerve ((nerveOne (𝟙_ SSet.{0})).app (op ⦋0⦌) PUnit.unit)
  exact exists_aut_of_retract (mulFamily A) (evalFamily a) (mulFamily_evalFamily a)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveOne_mulFamily A) (op ⦋0⦌)) PUnit.unit)
    α hα

/-- The simplicial category of the terminal simplicial sets: all its functor spaces are points. -/
abbrev Points := ObjectProperty.FullSubcategory fun X : SSet.{0} ↦ Nonempty (IsTerminal X)

/-- The functor spaces of `Points` are points. -/
noncomputable def isTerminalSHomPoints (x y : Points) : IsTerminal (sHom x y) :=
  (IsTerminal.ofUniqueHom (fun _ ↦ MonoidalClosed.curry (y.2.some.from _)) fun _ _ ↦
    MonoidalClosed.uncurry_injective (y.2.some.hom_ext _ _) :
      IsTerminal ((ihom x.obj).obj y.obj))

theorem comp_constId {A A' : SSet.{0}} (f : A ⟶ A') : f ≫ constId A' = constId A := by
  rw [constId, constId, ← Category.assoc, toUnit_unique (f ≫ toUnit A') (toUnit A)]

theorem constId_tensor (A A' : SSet.{0}) :
    (constId A ⊗ₘ constId A') ≫ sHomComp signNerve signNerve signNerve = constId (A ⊗ A') := by
  have h : (λ_ _).inv ≫ (eId SSet signNerve ⊗ₘ eId SSet signNerve) ≫
      sHomComp signNerve signNerve signNerve = eId SSet signNerve := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
      e_id_comp, Category.comp_id]
  have h' : (toUnit A ⊗ₘ toUnit A') = toUnit (A ⊗ A') ≫ (λ_ (𝟙_ SSet.{0})).inv := by
    apply CartesianMonoidalCategory.hom_ext <;> exact toUnit_unique _ _
  rw [constId, constId, constId, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, h',
    Category.assoc, h]

/-- The constant simplicial functor `Points ⟶ SSet` at `B(ℤ/2)`. -/
noncomputable def constSignNerve : EnrichedFunctor SSet.{0} Points SSet.{0} where
  obj _ := signNerve
  map x y := constId (sHom x y)
  map_id x := by
    rw [comp_constId, constId, toUnit_unique (toUnit (𝟙_ SSet.{0})) (𝟙 _), Category.id_comp]
  map_comp x y z := by rw [comp_constId]; exact (constId_tensor _ _).symm

/-- The constant quasi-pseudofunctor `Points ⇀ SSet` at `B(ℤ/2)`. -/
noncomputable abbrev constSignPseudofunctor : QuasiPseudofunctor Points SSet.{0} :=
  ofEnrichedFunctor constSignNerve

/-- Each composition cell of the constant functor at `B(ℤ/2)` can be twisted by a non-trivial
automorphism, but with twisted composition cells the functor is no quasi-pseudofunctor. -/
theorem not_exists_twisted :
    (∀ x y z : Points, ∃ α : SSet.TwoIso (sHomComp x y z ≫ constSignPseudofunctor.map x z)
      (sHomComp x y z ≫ constSignPseudofunctor.map x z), α ≠ Iso.refl _) ∧
    ¬ ∃ G : QuasiPseudofunctor Points SSet.{0}, G.obj = constSignPseudofunctor.obj ∧
      G.map ≍ constSignPseudofunctor.map ∧ G.mapId ≍ constSignPseudofunctor.mapId ∧
      ∀ x y z : Points, ∃ α ≠ Iso.refl _,
        G.mapComp x y z ≍ α ≪≫ constSignPseudofunctor.mapComp x y z := by
  refine ⟨fun x y z ↦ exists_twoIso_ne (lift ((isTerminalSHomPoints x y).from _)
    ((isTerminalSHomPoints y z).from _)) (comp_constId _), ?_⟩
  rintro ⟨G, ho, hm, hi, h⟩
  let x : Points := ⟨𝟙_ SSet.{0}, ⟨isTerminalTensorUnit⟩⟩
  obtain ⟨α, hα, h⟩ := h x x x
  have := eq_of_heq (h.symm.trans (mapComp_heq ho hm hi x x (isTerminalSHomPoints x x)))
  exact hα (Iso.ext ((cancel_mono _).1 ((congrArg Iso.hom this).trans (Category.id_comp _).symm)))

/-- If the functor space `C(x, x)` is a point, two transformations with the same 1-cells have the
same naturality cell at `(x, x)`. -/
theorem naturality_heq {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {D : Type w} [Category.{v} D] [SimplicialCategory D] {F G : QuasiPseudofunctor C D}
    {φ ψ : F.StrongTrans G} (ha : φ.app = ψ.app) (x : C) (hx : IsTerminal (sHom x x)) :
    φ.naturality x x ≍ ψ.naturality x x := by
  have : IsIso (eId SSet x) := isIso_of_isTerminal isTerminalTensorUnit hx _
  obtain ⟨a, n, _, h⟩ := φ
  obtain ⟨a', n', _, h'⟩ := ψ
  obtain rfl : a = a' := ha
  refine heq_of_eq (whiskerLeft_injective (eId SSet x) ?_)
  have := (h x).trans (h' x).symm
  rw [← Iso.trans_assoc, ← Iso.trans_assoc] at this
  exact Iso.ext ((cancel_epi _).1 (congrArg Iso.hom this))

/-- A naturality cell of the identity transformation of the constant functor at `B(ℤ/2)` can be
twisted by a non-trivial automorphism, but the result is no transformation. -/
theorem not_exists_twistedTrans (x : Points) :
    (∃ α : SSet.TwoIso
        (constSignPseudofunctor.map x x ≫ eHomWhiskerLeft SSet signNerve (𝟙 signNerve))
        (constSignPseudofunctor.map x x ≫ eHomWhiskerLeft SSet signNerve (𝟙 signNerve)),
      α ≠ Iso.refl _) ∧
    ¬ ∃ φ : constSignPseudofunctor.StrongTrans constSignPseudofunctor,
      φ.app = (transId constSignPseudofunctor).app ∧ ∃ α ≠ Iso.refl _,
        φ.naturality x x ≍ α ≪≫ (transId constSignPseudofunctor).naturality x x := by
  refine ⟨exists_twoIso_ne ((isTerminalSHomPoints x x).from _)
    ((congrArg (constId (sHom x x) ≫ ·) (eHomWhiskerLeft_id _ _ _)).trans (Category.comp_id _)), ?_⟩
  rintro ⟨φ, ha, α, hα, h⟩
  have := eq_of_heq (h.symm.trans (naturality_heq ha x (isTerminalSHomPoints x x)))
  exact hα (Iso.ext ((cancel_mono _).1 ((congrArg Iso.hom this).trans (Category.id_comp _).symm)))

end Twist

end CosmosBasicSanity


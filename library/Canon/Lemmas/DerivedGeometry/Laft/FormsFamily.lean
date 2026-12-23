import Canon.DerivedGeometry.DG.AlgebraVertex
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.Laft.FormsAlgebras

/-!
# Diagrams of algebras functorial in maps with forms

A family of diagrams `R ↦ (J ⥤ algebras)` on semifree algebras, functorial in the maps
`R ⟶ S ⊗ Ω(Δᵐ)`, gives one diagram of animated algebras on the product of the infinity-category of
semifree algebras with the nerve of `J`; at each semifree algebra it is the strict diagram there.
A natural map of families is a family on `J × Fin 2`.

## Main definitions and results

* `DerivedGeometry.FormsFamily k J`: the families.
* `DerivedGeometry.FormsFamily.animatedDiagram`: the diagram of animated algebras.
* `DerivedGeometry.FormsFamily.animatedDiagram_vertex`: its restriction to a semifree algebra.
* `DerivedGeometry.FormsFamily.precomp`: families along functors of shapes.
* `DerivedGeometry.FormsFamily.areNaturallyEquivalent_animatedDiagram`: a map of families
  bijective on homology gives equivalent diagrams.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Simplices

variable {R S T : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}

/-- A simplex that fixes the forms is given by its values on the constants. -/
theorem app_id_eq_descForms {b : (sHom (tensorForms R) (tensorForms S)).obj d}
    (hb : b ∈ (mapsUnderForms R S).obj d) :
    b.app d (𝟙 d) = descForms (underlyingMap b) ((formsIncl S).app d) :=
  tensorForms_hom_ext (constants_descForms _ _).symm ((hb d _).trans (formsIncl_descForms _ _).symm)

/-- The values on the constants of a composite of simplices that fix the forms. -/
theorem underlyingMap_sHomComp (a : (sHom (tensorForms R) (tensorForms S)).obj d)
    {b : (sHom (tensorForms S) (tensorForms T)).obj d} (hb : b ∈ (mapsUnderForms S T).obj d) :
    underlyingMap ((sHomComp _ _ _).app d (a, b)) =
      underlyingMap a ≫ descForms (underlyingMap b) ((formsIncl T).app d) := by
  rw [← app_id_eq_descForms hb]
  exact (Category.assoc _ _ _).symm

/-- The values on the constants of a constant simplex. -/
theorem underlyingMap_constSimplex {X Y : FormsObj k} (φ : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    underlyingMap (R := X) (S := Y) (CoherentNerve.constSimplex φ d).1 =
      constants X d ≫ φ.1.app d := by
  rfl

end Simplices

variable (k) in
/-- A family of diagrams of algebras on semifree algebras, functorial in maps into forms. -/
structure FormsFamily (J : Type) [SmallCategory J] where
  /-- The diagram at a semifree algebra. -/
  obj : (semifreeAlgebras k).Obj → J ⥤ CommDGAlgCat.{u} k
  /-- The maps given by a map into forms and an arrow of the shape. -/
  app : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ},
    (R.1 ⟶ (tensorForms S.1).obj d) → ∀ {j l : J}, (j ⟶ l) →
      ((obj R).obj j ⟶ (tensorForms ((obj S).obj l)).obj d)
  /-- Naturality in the simplices. -/
  app_map : ∀ {R S : (semifreeAlgebras k).Obj} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) {j l : J} (f : j ⟶ l),
    app (ψ ≫ (tensorForms S.1).map θ) f = app ψ f ≫ (tensorForms ((obj S).obj l)).map θ
  /-- The constants give the diagram at the algebra. -/
  app_constants : ∀ (R : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) {j l : J} (f : j ⟶ l),
    app (constants R.1 d) f = (obj R).map f ≫ constants ((obj R).obj l) d
  /-- Composites go to composites. -/
  app_comp : ∀ {R S T : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) (φ : S.1 ⟶ (tensorForms T.1).obj d) {i j l : J}
    (f : i ⟶ j) (g : j ⟶ l),
    app (ψ ≫ descForms φ ((formsIncl T.1).app d)) (f ≫ g) =
      app ψ f ≫ descForms (app φ g) ((formsIncl ((obj T).obj l)).app d)

namespace FormsFamily

variable {J : Type} [SmallCategory J] (F : FormsFamily k J)

/-- The simplex of maps given by a simplex of maps of semifree algebras and an arrow. -/
def simplex {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d) {j l : J} (f : j ⟶ l) :
    (mapsUnderForms ((F.obj R).obj j) ((F.obj S).obj l) : SSet.{u}).obj d :=
  (mapsUnderFormsEquiv _ _ d).symm (F.app (mapsUnderFormsEquiv _ _ d φ) f)

/-- The simplices are natural. -/
theorem simplex_map {R S : (semifreeAlgebras k).Obj} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (φ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d) {j l : J} (f : j ⟶ l) :
    F.simplex ((mapsUnderForms R.1 S.1 : SSet.{u}).map θ φ) f =
      (mapsUnderForms _ _ : SSet.{u}).map θ (F.simplex φ f) := by
  apply (mapsUnderFormsEquiv _ _ d').injective
  rw [simplex, Equiv.apply_symm_apply, mapsUnderFormsEquiv_map, F.app_map,
    mapsUnderFormsEquiv_map, simplex, Equiv.apply_symm_apply]

/-- The simplices of composites. -/
theorem simplex_comp {R S T : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d) (ψ : (mapsUnderForms S.1 T.1 : SSet.{u}).obj d)
    {i j l : J} (f : i ⟶ j) (g : j ⟶ l) :
    F.simplex (((semifreeAlgebras k).homComp R S T).app d (φ, ψ)) (f ≫ g) =
      ((formsAlgebras k).homComp ((F.obj R).obj i) ((F.obj S).obj j) ((F.obj T).obj l)).app d
        (F.simplex φ f, F.simplex ψ g) := by
  apply (mapsUnderFormsEquiv _ _ d).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  change F.app (underlyingMap ((sHomComp _ _ _).app d (φ.1, ψ.1))) (f ≫ g) =
    underlyingMap ((sHomComp _ _ _).app d ((F.simplex φ f).1, (F.simplex ψ g).1))
  rw [underlyingMap_sHomComp _ ψ.2, underlyingMap_sHomComp _ (F.simplex ψ g).2, F.app_comp]
  show _ = mapsUnderFormsEquiv _ _ d (F.simplex φ f) ≫
    descForms (mapsUnderFormsEquiv _ _ d (F.simplex ψ g)) _
  rw [simplex, simplex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The simplices of identities. -/
theorem simplex_constSimplex (R : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) {j l : J}
    (f : j ⟶ l) :
    F.simplex (CoherentNerve.constSimplex (𝟙 R) d) f =
      CoherentNerve.constSimplex ((toFormsObj k).map ((F.obj R).map f)) d := by
  apply (mapsUnderFormsEquiv _ _ d).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  refine (congrArg (F.app · f) (Category.comp_id (constants R.1 d))).trans ?_
  refine (F.app_constants R d f).trans ?_
  exact (constants_tensorFormsHom ((F.obj R).map f) d).symm

/-- The simplicial functor given by a simplex of semifree algebras and a chain of the shape. -/
def chainFunctor {I : Type u} [LinearOrder I]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening I) (semifreeAlgebras k).Obj)
    (x : I ⥤ J) : EnrichedFunctor SSet.{u} (SimplicialThickening I) (FormsObj k) where
  obj i := (F.obj (S.obj i)).obj (x.obj i.as)
  map i j :=
    { app := fun d => ↾fun (σ : ComposableArrows (i ⟶ j) d.unop.len) =>
        F.simplex ((S.map i j).app d σ)
          (x.map (homOfLE (SimplicialThickening.Path.le (σ.obj 0))))
      naturality := fun d d' g => by
        ext σ
        show F.simplex ((S.map i j).app d' ((i ⟶[SSet] j).map g σ)) _ = _
        rw [NatTrans.naturality_apply (S.map i j) g σ]
        exact F.simplex_map g _ _ }
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    show F.simplex ((S.map i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit)) _ = _
    have h := congrArg (fun t => (SSet.unitHomEquiv _ t)) (S.map_id i)
    refine Eq.trans (congrArg₂ (fun φ f => F.simplex φ f) (h.trans
      (CoherentNerve.constSimplex_zero (𝟙 (S.obj i))).symm)
      (show x.map (homOfLE le_rfl) = 𝟙 (x.obj i.as) from x.map_id _)) ?_
    refine (F.simplex_constSimplex _ _ _).trans ?_
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CoherentNerve.constSimplex_zero]
    exact CoherentNerve.homEquiv'_id _
  map_comp i j l := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjl : j.as ≤ l.as := SimplicialThickening.Path.le (τ.obj 0)
    show F.simplex ((S.map i l).app d ((eComp SSet i j l).app d (σ, τ)))
      (x.map (homOfLE (hij.trans hjl))) = _
    have h := ConcreteCategory.congr_hom (congr_app (S.map_comp i j l) d)
      ((σ, τ) : ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] l) : SSet.{u}).obj d)
    have hx : x.map (homOfLE (hij.trans hjl)) = x.map (homOfLE hij) ≫ x.map (homOfLE hjl) := by
      rw [← x.map_comp]; rfl
    refine Eq.trans (congrArg₂ (fun φ f => F.simplex φ f) h hx) ?_
    exact F.simplex_comp _ _ _ _

/-- The diagram of algebras on the product with the nerve of the shape. -/
def diagram : DGAlgebra k ⊗ nerve (AsSmall.{u + 1} J) ⟶ formsNerve k where
  app d := ↾fun (y : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj ×
        ComposableArrows (AsSmall.{u + 1} J) d.unop.len) =>
    F.chainFunctor y.1 (CoherentNerve.down.{u} _ ⋙ y.2 ⋙ AsSmall.down)
  naturality d d' g := by
    ext ⟨S, x⟩
    exact EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans rfl)

/-- The diagram of animated algebras on the product with the nerve of the shape. -/
def animatedDiagram : DGAlgebra k ⊗ nerve (AsSmall.{u + 1} J) ⟶ animatedAlgebras k :=
  F.diagram ≫ formsToAnimated k

/-- At a semifree algebra the diagram is the strict diagram of the family there. -/
theorem animatedDiagram_vertex (R : (semifreeAlgebras k).Obj) :
    lift (SSet.const (algebraVertex R)) (𝟙 _) ≫ F.animatedDiagram = strictDiagram (F.obj R) := by
  rw [animatedDiagram, ← Category.assoc, strictDiagram]
  congr 1
  ext d (x : ComposableArrows (AsSmall.{u + 1} J) d.unop.len)
  show F.chainFunctor ((SSet.const (algebraVertex R) :
    nerve (AsSmall.{u + 1} J) ⟶ DGAlgebra k).app d x)
      (CoherentNerve.down.{u} _ ⋙ x ⋙ AsSmall.down) = _
  have hc : ((SSet.const (algebraVertex R) :
      nerve (AsSmall.{u + 1} J) ⟶ DGAlgebra k).app d x : (DGAlgebra k).obj d) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app d
        ((Functor.const (Fin (d.unop.len + 1))).obj R) := by
    refine (NatTrans.naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
      (d.unop.const ⦋0⦌ 0).op (nerveEquiv.symm R)).symm.trans ?_
    rfl
  rw [hc]
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext l σ
  exact F.simplex_constSimplex R l _

/-- A family along a functor of shapes. -/
def precomp {I : Type} [SmallCategory I] (G : I ⥤ J) : FormsFamily k I where
  obj R := G ⋙ F.obj R
  app ψ _ _ f := F.app ψ (G.map f)
  app_map θ ψ _ _ f := F.app_map θ ψ (G.map f)
  app_constants R d _ _ f := F.app_constants R d (G.map f)
  app_comp ψ φ _ _ _ f g := by
    rw [G.map_comp]
    exact F.app_comp ψ φ (G.map f) (G.map g)

/-- The diagram of a family along a functor of shapes. -/
theorem animatedDiagram_precomp {I : Type} [SmallCategory I] (G : I ⥤ J) :
    (F.precomp G).animatedDiagram =
      DGAlgebra k ◁ nerveMap ((AsSmall.down : AsSmall.{u + 1} I ⥤ I) ⋙ G ⋙ AsSmall.up) ≫
        F.animatedDiagram := by
  rw [animatedDiagram, animatedDiagram, ← Category.assoc]
  congr 1

/-- The copy of the shape at an end of the interval. -/
def endIncl (e : Fin 2) : J ⥤ J × Fin 2 :=
  Functor.prod' (𝟭 J) ((Functor.const J).obj e)

/-- The copy of the shape at an end of the interval, on the shapes in the larger universe. -/
abbrev endChains (e : Fin 2) : AsSmall.{u + 1} J ⥤ AsSmall.{u + 1} (J × Fin 2) :=
  (AsSmall.down : AsSmall.{u + 1} J ⥤ J) ⋙ endIncl e ⋙
    (AsSmall.up : J × Fin 2 ⥤ AsSmall.{u + 1} (J × Fin 2))

/-- The interval between the two copies of the shape, on the shape in the larger universe. -/
def endsTransformation :
    endChains.{u} (J := J) 0 ⟶ endChains.{u} 1 where
  app j := AsSmall.up.map
    (((𝟙 (AsSmall.down.obj j) : AsSmall.down.obj j ⟶ AsSmall.down.obj j),
      homOfLE (Fin.zero_le (1 : Fin 2))) :)
  naturality i j f := by
    apply ULift.ext
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    exact (Category.comp_id _).trans (Category.id_comp _).symm

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- A map of families, a family on `J × Fin 2`, all of whose maps are bijective on homology
between connective algebras gives naturally equivalent diagrams of animated algebras. -/
theorem areNaturallyEquivalent_animatedDiagram [Algebra ℚ k] (G : FormsFamily k (J × Fin 2))
    (hG : ∀ R p, ∀ i < 0, ((G.obj R).obj p).obj.deg i = ⊥)
    (h : ∀ R j, IsHomologyBijective ((G.obj R).map
      (((𝟙 j : j ⟶ j), homOfLE (Fin.zero_le (1 : Fin 2))) : ((j, 0) : J × Fin 2) ⟶ (j, 1)))) :
    InfinityCat.AreNaturallyEquivalent (G.precomp (endIncl 0)).animatedDiagram
      (G.precomp (endIncl 1)).animatedDiagram := by
  let T : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ nerve (AsSmall.{u + 1} (J × Fin 2)) :=
    InfinityCat.nerveHomotopy endsTransformation
  refine ⟨(α_ _ _ _).hom ≫ DGAlgebra k ◁ T ≫ G.animatedDiagram, ?_, ?_, fun v => ?_⟩
  · rw [animatedDiagram_precomp]
    refine Eq.trans ?_ (congrArg (fun F => DGAlgebra k ◁ F ≫ G.animatedDiagram)
      (InfinityCat.ι₀_nerveHomotopy (endsTransformation (J := J))))
    rfl
  · rw [animatedDiagram_precomp]
    refine Eq.trans ?_ (congrArg (fun F => DGAlgebra k ◁ F ≫ G.animatedDiagram)
      (InfinityCat.ι₁_nerveHomotopy (endsTransformation (J := J))))
    rfl
  · obtain ⟨S, x⟩ := v
    obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = S := ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    let e : (endChains.{u} 0).obj j ⟶ (endChains.{u} 1).obj j := endsTransformation.app j
    have hedge : SSet.yonedaEquiv (lift (SSet.const (algebraVertex R, nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        (α_ _ _ _).hom ≫ DGAlgebra k ◁ T ≫ G.animatedDiagram) =
        (strictDiagram (G.obj R)).app (op ⦋1⦌) (ComposableArrows.mk₁ e) := by
      refine Eq.trans ?_ (congrArg (fun F => F.app (op ⦋1⦌) (ComposableArrows.mk₁ e))
        (G.animatedDiagram_vertex R))
      refine Eq.trans ?_ (congrArg
        (fun z => (lift (SSet.const (algebraVertex R)) (𝟙 _) ≫ G.animatedDiagram).app (op ⦋1⦌) z)
        (InfinityCat.component_nerveHomotopy endsTransformation j))
      rfl
    refine cast (congrArg (fun z => InfinityCat.IsInvertibleEdge (SSet.Edge.mk' z)) hedge.symm)
      (InfinityCat.isInvertibleEdge_fullSubcomplex _
        (InfinityCat.isInvertibleEdge_mk'_of_isInvertibleEdge ?_))
    change ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
        ((strictDiagram (G.obj R) ≫ animatedAlgebras.ι k).app (op ⦋1⦌) (ComposableArrows.mk₁ e))
    rw [strictDiagram_ι]
    let φ := (G.obj R).map (((𝟙 (AsSmall.down.obj j) : AsSmall.down.obj j ⟶ AsSmall.down.obj j),
      homOfLE (Fin.zero_le (1 : Fin 2))) :
        ((AsSmall.down.obj j, 0) : J × Fin 2) ⟶ (AsSmall.down.obj j, 1))
    have hφ : (nerveMap (downDiagram (G.obj R) ⋙ formsPoints k)).app (op ⦋1⦌)
        ((shapeChains (J × Fin 2)).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) =
          ComposableArrows.mk₁ (cyclePointsMap φ) :=
      ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    have hinv := IsHomologyBijective.isInvertibleEdge_cyclePointsMap (f := φ) (hG R _) (hG R _)
      (h R _)
    rw [← hφ] at hinv
    exact hinv

end FormsFamily

end DerivedGeometry

end

import Canon.Lemmas.DerivedGeometry.Laft.FormsDiagram
import Canon.Lemmas.DerivedGeometry.Laft.StageForms
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CoherentOver

/-!
# The corners of families functorial in maps into forms

At an object of its shape a family of diagrams functorial in maps into forms gives a diagram of
animated algebras on `DGAlgebra k`, its corner there. An arrow of the shape is a transformation of
corners, invertible where the map of algebras is bijective on homology. A functor on semifree
algebras constant on edges gives a family whose corner is the strict diagram on the classes.

## Main definitions and results

* `DerivedGeometry.FormsFamily.corner`: the corners.
* `DerivedGeometry.FormsFamily.cornerHomotopy`: the transformation of an arrow.
* `DerivedGeometry.FormsFamily.areNaturallyEquivalent_corner`: invariance.
* `DerivedGeometry.FormsFamily.ofArrow`: the family of a natural map between two corners.
* `DerivedGeometry.FormsFamily.ofClasses`, `corner_ofClasses`: families of classes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace FormsFamily

variable {I J : Type} [SmallCategory I] [SmallCategory J] (F : FormsFamily k I)
  (G : FormsFamily k J)

/-- The copy of an object of the shape as a vertex of its nerve. -/
abbrev shapeVertex (i : I) : (nerve (AsSmall.{u + 1} I)) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj i)

/-- The corner of a family at an object of the shape, in all algebras. -/
def cornerMap (i : I) : DGAlgebra k ⟶ formsNerve k :=
  lift (𝟙 _) (SSet.const (shapeVertex i)) ≫ F.diagram

/-- The corner of a family at an object of the shape. -/
def corner (i : I) : DGAlgebra k ⟶ animatedAlgebras k :=
  lift (𝟙 _) (SSet.const (shapeVertex i)) ≫ F.animatedDiagram

/-- The corner from that in all algebras. -/
theorem cornerMap_formsToAnimated (i : I) : F.cornerMap i ≫ formsToAnimated k = F.corner i :=
  Category.assoc _ _ _

/-- The natural map between two corners, as a family on the arrow. -/
def ofArrow (i : I) (j : J) (η : ∀ R, (F.obj R).obj i ⟶ (G.obj R).obj j)
    (h : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d),
      η R ≫ G.app ψ (𝟙 j) = F.app ψ (𝟙 i) ≫ (tensorFormsHom (η S)).app d) :
    FormsFamily k (Fin 2) :=
  FormsFamily.ofVertices (fun R => ComposableArrows.mk₁ (η R))
    (fun {_ _ _} ψ x => match x with
      | 0 => F.app ψ (𝟙 i)
      | 1 => G.app ψ (𝟙 j))
    (fun {R S d} ψ {x y} f => by
      have hf := leOfHom f
      fin_cases x <;> fin_cases y
      · show 𝟙 _ ≫ F.app ψ (𝟙 i) = F.app ψ (𝟙 i) ≫ (tensorFormsHom (𝟙 _)).app d
        rw [Category.id_comp, tensorFormsHom_id]
        exact (Category.comp_id _).symm
      · exact h ψ
      · exact absurd hf (by decide)
      · show 𝟙 _ ≫ G.app ψ (𝟙 j) = G.app ψ (𝟙 j) ≫ (tensorFormsHom (𝟙 _)).app d
        rw [Category.id_comp, tensorFormsHom_id]
        exact (Category.comp_id _).symm)
    (fun {_ _ _ _} θ ψ x => match x with
      | 0 => F.app_map θ ψ (𝟙 i)
      | 1 => G.app_map θ ψ (𝟙 j))
    (fun R d x => match x with
      | 0 => (F.app_constants R d (𝟙 i)).trans (by
          rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _)
      | 1 => (G.app_constants R d (𝟙 j)).trans (by
          rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _))
    (fun {_ _ _ _} ψ φ x => match x with
      | 0 => (congrArg (F.app _) (Category.comp_id (𝟙 i)).symm).trans (F.app_comp ψ φ _ _)
      | 1 => (congrArg (G.app _) (Category.comp_id (𝟙 j)).symm).trans (G.app_comp ψ φ _ _))

variable {F G} {i : I} {j : J} (η : ∀ R, (F.obj R).obj i ⟶ (G.obj R).obj j)
  (h : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d),
    η R ≫ G.app ψ (𝟙 j) = F.app ψ (𝟙 i) ≫ (tensorFormsHom (η S)).app d)

/-- The source corner of the family of a natural map. -/
theorem corner_ofArrow_zero : (F.ofArrow G i j η h).corner 0 = F.corner i := by
  rw [← cornerMap_formsToAnimated, ← cornerMap_formsToAnimated]
  congr 1
  ext d S
  refine EnrichedFunctor.ext _ (fun a => rfl) (fun a b => (Category.comp_id _).trans ?_)
  ext l σ
  refine congrArg (mapsUnderFormsEquiv _ _ l).symm ?_
  show F.app _ (𝟙 i) ≫ (tensorFormsHom (𝟙 _)).app l = F.app _ (𝟙 i)
  rw [tensorFormsHom_id]
  exact Category.comp_id _

/-- The target corner of the family of a natural map. -/
theorem corner_ofArrow_one : (F.ofArrow G i j η h).corner 1 = G.corner j := by
  rw [← cornerMap_formsToAnimated, ← cornerMap_formsToAnimated]
  congr 1
  ext d S
  refine EnrichedFunctor.ext _ (fun a => rfl) (fun a b => (Category.comp_id _).trans ?_)
  ext l σ
  refine congrArg (mapsUnderFormsEquiv _ _ l).symm ?_
  show G.app _ (𝟙 j) ≫ (tensorFormsHom (𝟙 _)).app l = G.app _ (𝟙 j)
  rw [tensorFormsHom_id]
  exact Category.comp_id _

section Homotopy

variable (F : FormsFamily k I) {a b : I} (f : a ⟶ b)

/-- The edge of an arrow of the shape in its nerve. -/
abbrev shapeEdge : Δ[1] ⟶ nerve (AsSmall.{u + 1} I) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map f))

/-- The transformation of corners of an arrow of the shape. -/
def cornerHomotopy : DGAlgebra k ⊗ Δ[1] ⟶ animatedAlgebras k :=
  DGAlgebra k ◁ shapeEdge f ≫ F.animatedDiagram

/-- The transformation of an arrow starts at the corner of its source. -/
theorem ι₀_cornerHomotopy : SSet.ι₀ ≫ F.cornerHomotopy f = F.corner a := by
  rw [cornerHomotopy, corner, SSet.ι₀, lift_whiskerLeft_assoc, SSet.const_comp]
  congr 3

/-- The transformation of an arrow ends at the corner of its target. -/
theorem ι₁_cornerHomotopy : SSet.ι₁ ≫ F.cornerHomotopy f = F.corner b := by
  rw [cornerHomotopy, corner, SSet.ι₁, lift_whiskerLeft_assoc, SSet.const_comp]
  congr 3

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- The transformation of an arrow is invertible at an algebra where its map of connective
algebras is bijective on homology. -/
theorem isInvertibleEdge_cornerHomotopy [Algebra ℚ k] (R : (semifreeAlgebras k).Obj)
    (ha : ∀ n < 0, ((F.obj R).obj a).obj.deg n = ⊥)
    (hb : ∀ n < 0, ((F.obj R).obj b).obj.deg n = ⊥)
    (hf : IsHomologyBijective ((F.obj R).map f)) :
    InfinityCat.IsInvertibleEdge (SSet.Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (algebraVertex R)) (𝟙 Δ[1]) ≫ F.cornerHomotopy f))) := by
  let e := AsSmall.up.{0, 0, u + 1}.map f
  have hedge : SSet.yonedaEquiv (lift (SSet.const (algebraVertex R)) (𝟙 Δ[1]) ≫
        F.cornerHomotopy f) =
      (strictDiagram (F.obj R)).app (op ⦋1⦌) (ComposableArrows.mk₁ e) := by
    rw [← F.animatedDiagram_vertex R]
    have hS : lift (SSet.const (algebraVertex R)) (𝟙 Δ[1]) ≫ F.cornerHomotopy f =
        shapeEdge f ≫ lift (SSet.const (algebraVertex R)) (𝟙 _) ≫ F.animatedDiagram := by
      rw [cornerHomotopy, lift_whiskerLeft_assoc, ← Category.assoc (shapeEdge f), comp_lift,
        SSet.comp_const, Category.id_comp, Category.comp_id]
    rw [hS]
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  refine cast (congrArg (fun z => InfinityCat.IsInvertibleEdge (SSet.Edge.mk' z)) hedge.symm)
    (InfinityCat.isInvertibleEdge_fullSubcomplex _
      (InfinityCat.isInvertibleEdge_mk'_of_isInvertibleEdge ?_))
  change ((ihom (opIndex (PolynomialAlgebraCat k))).obj
    SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((strictDiagram (F.obj R) ≫ animatedAlgebras.ι k).app (op ⦋1⦌) (ComposableArrows.mk₁ e))
  rw [strictDiagram_ι]
  have hφ : (nerveMap (downDiagram (F.obj R) ⋙ formsPoints k)).app (op ⦋1⦌)
      ((shapeChains I).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) =
        ComposableArrows.mk₁ (cyclePointsMap ((F.obj R).map f)) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hinv := IsHomologyBijective.isInvertibleEdge_cyclePointsMap (f := (F.obj R).map f) ha hb hf
  rw [← hφ] at hinv
  exact hinv

/-- An arrow all of whose maps of connective algebras are bijective on homology gives equivalent
corners. -/
theorem areNaturallyEquivalent_corner [Algebra ℚ k]
    (ha : ∀ R, ∀ n < 0, ((F.obj R).obj a).obj.deg n = ⊥)
    (hb : ∀ R, ∀ n < 0, ((F.obj R).obj b).obj.deg n = ⊥)
    (hf : ∀ R, IsHomologyBijective ((F.obj R).map f)) :
    InfinityCat.AreNaturallyEquivalent (F.corner a) (F.corner b) := by
  refine ⟨F.cornerHomotopy f, F.ι₀_cornerHomotopy f, F.ι₁_cornerHomotopy f, fun v => ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = v := ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  exact F.isInvertibleEdge_cornerHomotopy f R (ha R) (hb R) (hf R)

end Homotopy

/-- A natural map of connective algebras bijective on homology gives equivalent corners. -/
theorem areNaturallyEquivalent_corner_of_natural [Algebra ℚ k]
    (ha : ∀ R, ∀ n < 0, ((F.obj R).obj i).obj.deg n = ⊥)
    (hb : ∀ R, ∀ n < 0, ((G.obj R).obj j).obj.deg n = ⊥)
    (hη : ∀ R, IsHomologyBijective (η R))
    (h : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d),
      η R ≫ G.app ψ (𝟙 j) = F.app ψ (𝟙 i) ≫ (tensorFormsHom (η S)).app d) :
    InfinityCat.AreNaturallyEquivalent (F.corner i) (G.corner j) := by
  rw [← corner_ofArrow_zero η h, ← corner_ofArrow_one η h]
  exact (F.ofArrow G i j η h).areNaturallyEquivalent_corner (homOfLE (Fin.zero_le 1)) ha hb hη

section Classes

variable {D : Type (u + 1)} [Category.{u} D] (P : (semifreeAlgebras k).Obj ⥤ D)

/-- The class of the first vertex of a map into forms. -/
def classMap {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) : P.obj R ⟶ P.obj S :=
  CoherentNerve.firstVertexMap P (d := d)
    (show (sHom R S).obj d from (mapsUnderFormsEquiv R.1 S.1 d).symm ψ)

variable {P} (hP : CoherentNerve.IsConstantOnEdges P)

include hP in
/-- The classes do not see the simplicial operators. -/
theorem classMap_map {R S : (semifreeAlgebras k).Obj} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) :
    classMap P (ψ ≫ (tensorForms S.1).map θ) = classMap P ψ := by
  refine Eq.trans (congrArg (CoherentNerve.firstVertexMap P) ?_)
    (CoherentNerve.firstVertexMap_map hP θ _)
  refine (mapsUnderFormsEquiv R.1 S.1 d').symm_apply_eq.2 ?_
  refine Eq.trans ?_ (mapsUnderFormsEquiv_map θ _).symm
  rw [Equiv.apply_symm_apply]

/-- The constants go to identities. -/
theorem classMap_constants (R : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
    classMap P (constants R.1 d) = 𝟙 (P.obj R) := by
  have h : (mapsUnderFormsEquiv R.1 R.1 d).symm (constants R.1 d) =
      CoherentNerve.constSimplex (𝟙 R) d := by
    refine (mapsUnderFormsEquiv R.1 R.1 d).symm_apply_eq.2 ?_
    refine Eq.trans ?_ (mapsUnderFormsEquiv_map (R := R.1) (S := R.1)
      (d.unop.const ⦋0⦌ 0).op (homEquiv' R R (𝟙 R))).symm
    rw [← homOfMap_id, mapsUnderFormsEquiv_homOfMap, Category.id_comp, constants_map]
  rw [classMap, h, CoherentNerve.firstVertexMap, CoherentNerve.map_constSimplex,
    CoherentNerve.constSimplex_zero, Equiv.symm_apply_apply, P.map_id]

/-- Composites go to composites. -/
theorem classMap_comp {R S T : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) (φ : S.1 ⟶ (tensorForms T.1).obj d) :
    classMap P (ψ ≫ descForms φ ((formsIncl T.1).app d)) = classMap P ψ ≫ classMap P φ := by
  let a := (mapsUnderFormsEquiv R.1 S.1 d).symm ψ
  let b := (mapsUnderFormsEquiv S.1 T.1 d).symm φ
  have h : (mapsUnderFormsEquiv R.1 T.1 d).symm (ψ ≫ descForms φ ((formsIncl T.1).app d)) =
      CoherentNerve.sComp (show (sHom R S).obj d from a) (show (sHom S T).obj d from b) :=
    (mapsUnderFormsEquiv R.1 T.1 d).symm_apply_eq.2 (by
      refine Eq.trans ?_ (underlyingMap_sHomComp a.1 b.2).symm
      show _ = mapsUnderFormsEquiv R.1 S.1 d a ≫
        descForms (mapsUnderFormsEquiv S.1 T.1 d b) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  rw [classMap, h, classMap, classMap, CoherentNerve.firstVertexMap,
    CoherentNerve.firstVertexMap, CoherentNerve.firstVertexMap, CoherentNerve.sComp_map,
    ← P.map_comp]
  refine congrArg P.map ((homEquiv' R T).symm_apply_eq.2 ?_)
  rw [CoherentNerve.homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The family of the algebras of classes. -/
def ofClasses (K : D ⥤ CommDGAlgCat.{u} k) : FormsFamily k (Fin 1) :=
  FormsFamily.ofVertices (fun R => ComposableArrows.mk₀ (K.obj (P.obj R)))
    (fun {_ S d} ψ _ => K.map (classMap P ψ) ≫ constants (K.obj (P.obj S)) d)
    (fun {R S d} ψ {_ _} f => by
      show 𝟙 (K.obj (P.obj R)) ≫ (K.map (classMap P ψ) ≫ constants (K.obj (P.obj S)) d) =
        (K.map (classMap P ψ) ≫ constants (K.obj (P.obj S)) d) ≫
          (tensorFormsHom (𝟙 (K.obj (P.obj S)))).app d
      rw [Category.id_comp, tensorFormsHom_id]
      exact (Category.comp_id _).symm)
    (fun {_ S d _} θ ψ _ => by
      rw [classMap_map hP θ ψ]
      exact (congrArg (K.map _ ≫ ·) (constants_map (R := K.obj (P.obj S)) θ).symm).trans
        (Category.assoc _ _ _).symm)
    (fun R d _ => by
      rw [classMap_constants, K.map_id]
      exact Category.id_comp _)
    (fun {_ S T d} ψ φ _ => by
      rw [classMap_comp, K.map_comp]
      exact (Category.assoc _ _ _).trans ((congrArg (K.map (classMap P ψ) ≫ ·)
        (constants_descForms (R := K.obj (P.obj S)) _ _).symm).trans (Category.assoc _ _ _).symm))

/-- The corner of a family of classes is the strict diagram on the classes of simplices. -/
theorem corner_ofClasses (K : D ⥤ CommDGAlgCat.{u} k) (p : DGAlgebra k ⟶ nerve D)
    (hp : ∀ (d : SimplexCategoryᵒᵖ) (S : (DGAlgebra k).obj d),
      p.app d S = CoherentNerve.toNerveApp hP d.unop.len S) :
    (ofClasses hP K).corner 0 = p ≫ formsDiagram K := by
  rw [← cornerMap_formsToAnimated, formsDiagram, ← Category.assoc, ← Category.assoc]
  congr 1
  ext d S
  show _ = (CoherentNerve.ofNerve (FormsObj k)).app d
    ((nerveMap (K ⋙ toFormsObj k)).app d (p.app d S))
  rw [hp]
  refine EnrichedFunctor.ext _ (fun a => rfl) (fun a b => (Category.comp_id _).trans ?_)
  ext l σ
  have hab : a.as ≤ b.as :=
    SimplicialThickening.Path.le ((σ : ComposableArrows (a ⟶ b) l.unop.len).obj 0)
  refine (mapsUnderFormsEquiv _ _ l).symm_apply_eq.2 ?_
  refine Eq.trans ?_ (underlyingMap_constSimplex ((toFormsObj k).map (K.map _)) l).symm
  refine Eq.trans ?_ (constants_tensorFormsHom _ l).symm
  show (K.map (classMap P _) ≫ constants _ l) ≫ (tensorFormsHom (𝟙 _)).app l = _
  rw [tensorFormsHom_id]
  refine (Category.comp_id _).trans (congrArg (fun t => K.map t ≫ constants _ l) ?_)
  show classMap P _ = P.map ((CoherentNerve.underlying S).map (CoherentNerve.edgePath a.as b.as hab))
  refine Eq.trans (congrArg (CoherentNerve.firstVertexMap P)
    ((mapsUnderFormsEquiv (S.obj a).1 (S.obj b).1 l).symm_apply_apply _)) ?_
  refine Eq.trans (congrArg (fun t => P.map ((homEquiv' (S.obj a) (S.obj b)).symm t))
    (NatTrans.naturality_apply (EnrichedFunctor.map S a b)
      (SimplexCategory.const ⦋0⦌ l.unop 0).op σ).symm) ?_
  exact CoherentNerve.map_app_vertex_eq_map_edgePath.{u, u, u + 1} hP S hab _

end Classes

end FormsFamily

end DerivedGeometry

end

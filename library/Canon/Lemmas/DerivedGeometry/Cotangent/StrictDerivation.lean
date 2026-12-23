import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation

/-!
# Derivations given by strict diagrams of functors to Kan complexes

Let `G` be a functor to Kan complexes on pairs of a polynomial algebra and a free module, with
values a pair `(B, M)`, and let `A₀` be a functor to Kan complexes on polynomial algebras.  A map
`s : A₀ ⟶ B` and a section `D : B ⟶ B ⊕ M` of the projection that agrees with the zero section on
`A₀` form a strict diagram of the shape of a derivation, hence a derivation of animated algebras.

## Main definitions

* `DerivedGeometry.kanPresheaves C`: strict functors to Kan complexes as functors to spaces.
* `DerivedGeometry.StrictDerivation`: the data.
* `DerivedGeometry.StrictDerivation.toDerivation`: the derivation of animated algebras.

## Main results

* `DerivedGeometry.StrictDerivation.toPair_toDerivation`: its pair is the given one.
* `DerivedGeometry.StrictDerivation.diagram_toDerivation`: its diagram is the strict one.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

section kanPresheaves

variable (C : Type) [Category.{u} C]

/-- Kan complexes, as spaces. -/
def kanToSpaces :
    (nerve InfinityCat.Kan.{u} : SSet.{u + 1}) ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  CoherentNerve.ofNerve InfinityCat.Kan.{u}

/-- Functors to Kan complexes, as functors to spaces. -/
def kanPresheaves :
    (nerve (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) : SSet.{u + 1}) ⟶
      (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} :=
  ofFunctorNerve Cᵒᵖ InfinityCat.Kan.{u} ≫
    (ihom (opIndex C)).map kanToSpaces

/-- The functor to spaces of a functor to Kan complexes. -/
theorem kanPresheaves_vertex (F : Cᵒᵖ ⥤ InfinityCat.Kan.{u}) :
    (kanPresheaves C).app (op ⦋0⦌) (ComposableArrows.mk₀ F) =
      SSet.diagramVertex (spacesOfFunctor F) := by
  refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex ?_)
  rw [kanPresheaves, ofFunctorNerve, ← curry_natural_right]
  refine (homOfVertex_curry _ _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)

end kanPresheaves

variable (k : Type u) [CommRing k]

open PolynomialModuleCat

/-- A pair given strictly by a functor to Kan complexes, with a map into its algebra and a
section of the trivial square-zero extension that is the zero section on that map. -/
structure StrictDerivation where
  /-- The pair, on pairs of a polynomial algebra and a free module. -/
  pair : (PolynomialModuleCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}
  /-- The pair preserves finite products. -/
  pair_preserves : IsProductPreservingModule k (spacesOfFunctor pair)
  /-- The algebra at the base. -/
  source : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}
  /-- The algebra at the base preserves finite products. -/
  source_preserves : IsProductPreservingAlgebra k (spacesOfFunctor source)
  /-- The map to the algebra of the pair. -/
  structureMap : source ⟶ (zeroModule k).op ⋙ pair
  /-- The derivation. -/
  derivation : (zeroModule k).op ⋙ pair ⟶ (differentials k).op ⋙ pair
  /-- The derivation is a section of the projection. -/
  derivation_projection :
    derivation ≫ Functor.whiskerRight (NatTrans.op (toDifferentials k)) pair = 𝟙 _
  /-- The derivation is trivial on the base. -/
  structureMap_derivation :
    structureMap ≫ Functor.whiskerRight (NatTrans.op (ofDifferentials k)) pair =
      structureMap ≫ derivation

namespace StrictDerivation

variable {k} (D : StrictDerivation k)

open DerivationShape

/-- The functors at the vertices of the shape. -/
def shapeObj (x : DerivationShape) : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u} :=
  match x with
  | .base => D.source
  | .overBase _ => (zeroModule k).op ⋙ D.pair
  | .extension => (differentials k).op ⋙ D.pair
  | .target => (zeroModule k).op ⋙ D.pair

/-- The maps between the vertices of the shape. -/
def shapeMap (x y : DerivationShape) (h : x ≤ y) : D.shapeObj x ⟶ D.shapeObj y :=
  match x, y, h with
  | .base, .base, _ => 𝟙 _
  | .base, .overBase _, _ => D.structureMap
  | .base, .extension, _ => D.structureMap ≫ D.derivation
  | .base, .target, _ => D.structureMap
  | .overBase true, .overBase true, _ => 𝟙 _
  | .overBase false, .overBase false, _ => 𝟙 _
  | .overBase true, .extension, _ => D.derivation
  | .overBase false, .extension, _ =>
      Functor.whiskerRight (NatTrans.op (ofDifferentials k)) D.pair
  | .overBase _, .target, _ => 𝟙 _
  | .extension, .extension, _ => 𝟙 _
  | .extension, .target, _ => Functor.whiskerRight (NatTrans.op (toDifferentials k)) D.pair
  | .target, .target, _ => 𝟙 _
  | .overBase true, .base, h => absurd h (by decide)
  | .overBase false, .base, h => absurd h (by decide)
  | .overBase true, .overBase false, h => absurd h (by decide)
  | .overBase false, .overBase true, h => absurd h (by decide)
  | .extension, .base, h => absurd h (by decide)
  | .extension, .overBase true, h => absurd h (by decide)
  | .extension, .overBase false, h => absurd h (by decide)
  | .target, .base, h => absurd h (by decide)
  | .target, .overBase true, h => absurd h (by decide)
  | .target, .overBase false, h => absurd h (by decide)
  | .target, .extension, h => absurd h (by decide)

theorem zeroSection_projection :
    Functor.whiskerRight (NatTrans.op (ofDifferentials k)) D.pair ≫
      Functor.whiskerRight (NatTrans.op (toDifferentials k)) D.pair = 𝟙 _ := by
  rw [← Functor.whiskerRight_comp, ← NatTrans.op_comp, toDifferentials_comp_ofDifferentials,
    NatTrans.op_id, Functor.whiskerRight_id']

/-- The diagram. -/
def shapeFunctor :
    ULift.{u + 1} DerivationShape ⥤ ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) where
  obj x := D.shapeObj x.down
  map {x y} f := D.shapeMap x.down y.down (leOfHom (X := ULift.{u + 1} DerivationShape) f)
  map_id := by
    rintro ⟨x⟩
    rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rfl
  map_comp := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ f g
    have hf : x ≤ y := (leOfHom f : (ULift.up x : ULift.{u + 1} DerivationShape) ≤ ULift.up y)
    have hg : y ≤ z := (leOfHom g : (ULift.up y : ULift.{u + 1} DerivationShape) ≤ ULift.up z)
    change D.shapeMap x z (hf.trans hg) = D.shapeMap x y hf ≫ D.shapeMap y z hg
    rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ | _ <;>
      rcases z with _ | ⟨_ | _⟩ | _ | _ <;>
      first
        | exact absurd hf (by decide)
        | exact absurd hg (by decide)
        | exact (Category.id_comp _).symm
        | exact (Category.comp_id _).symm
        | exact D.structureMap_derivation.symm
        | exact D.zeroSection_projection.symm
        | exact D.derivation_projection.symm
        | exact ((Category.assoc _ _ _).trans ((congrArg (D.structureMap ≫ ·)
            D.derivation_projection).trans (Category.comp_id _))).symm

/-- The diagram, as a map of nerves. -/
def shapeNerve : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) ⟶
    nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) where
  app _ := ↾fun x => x ⋙ D.shapeFunctor
  naturality _ _ _ := rfl

/-- The diagram in spaces. -/
def shapeDiagram : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) ⟶ algebraPresheaves k :=
  D.shapeNerve ≫ kanPresheaves (PolynomialAlgebraCat k)

/-- A vertex of the diagram is the functor to spaces there. -/
theorem shapeDiagram_vertex (x : ULift.{u + 1} DerivationShape) :
    D.shapeDiagram.app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      SSet.diagramVertex (spacesOfFunctor (D.shapeObj x.down)) := by
  rw [← kanPresheaves_vertex (PolynomialAlgebraCat k) (D.shapeObj x.down)]
  exact congrArg ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌))
    (ComposableArrows.ext₀ (F := D.shapeNerve.app (op ⦋0⦌) (ComposableArrows.mk₀ x))
      (G := ComposableArrows.mk₀ (D.shapeObj x.down)) rfl)

theorem sourceTriangle_shapeNerve :
    sourceTriangle.{u + 1} ≫ D.shapeNerve =
      SSet.stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm baseTargetEdge ≫ D.shapeNerve := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem algebraTriangle_shapeNerve :
    algebraTriangle.{u + 1} ≫ D.shapeNerve =
      SSet.stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm baseTargetEdge ≫ D.shapeNerve := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The pair as an animated module. -/
def pairVertex : (animatedModules k) _⦋0⦌ :=
  ⟨SSet.diagramVertex (spacesOfFunctor D.pair), fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    change IsProductPreservingModule k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact D.pair_preserves⟩

/-- The square-zero homotopy followed by the pair is the part of the diagram at `b ≤ e ≤ b'`. -/
theorem squareZeroHomotopy_pair :
    squareZeroHomotopy k ≫ spacesOfFunctor D.pair =
      (opIndex (PolynomialAlgebraCat k) ◁ (extensionTriangle ≫ D.shapeNerve)) ≫
        evalNerve (PolynomialAlgebraCat k)ᵒᵖ InfinityCat.Kan.{u} ≫
          kanToSpaces := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨y, i⟩ := x
  let y' : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := y
  let i' : Fin (d.unop.len + 1) →o Fin 3 := SSet.stdSimplex.asOrderHom i
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  let v : Fin 3 → DerivationShape := ![overBase false, extension, target]
  have hv : Monotone v := Fin.monotone_iff_le_succ.2 (by decide)
  have ho : ∀ (s : Fin 3) (R : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ),
      D.pair.obj (AsSmall.down.obj (((squareZeroChain k).obj s).obj R)) =
        (D.shapeObj (v s)).obj (AsSmall.down.obj R) := by
    intro s R
    fin_cases s <;> rfl
  refine CategoryTheory.Functor.hext (fun l => ho (i' l.down) (y'.obj l.down)) fun a b g => ?_
  have hm : ∀ {s t : Fin 3} (h : s ⟶ t) {R S : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ}
      (r : R ⟶ S),
      HEq (D.pair.map (AsSmall.down.map
          (((squareZeroChain k).map h).app R ≫ ((squareZeroChain k).obj t).map r)))
        ((D.shapeMap (v s) (v t) (hv (leOfHom h))).app (AsSmall.down.obj R) ≫
          (D.shapeObj (v t)).map (AsSmall.down.map r)) := by
    intro s t h R S r
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hle := leOfHom h
    fin_cases s <;> fin_cases t
    all_goals first
      | exact absurd hle (by decide)
      | (rw [Subsingleton.elim h (𝟙 _)]
         refine heq_of_eq ?_
         rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
           CategoryTheory.Functor.map_id]
         rfl)
      | (rw [Subsingleton.elim h (homOfLE (by decide))]
         refine heq_of_eq ?_
         rfl)
      | (rw [Subsingleton.elim h (homOfLE (Fin.zero_le (2 : Fin 3)))]
         refine heq_of_eq (congrArg (· ≫ _) ?_)
         refine (congrArg (fun t => D.pair.map (AsSmall.down.map (t.app R)))
           (squareZeroChain_comp k)).trans ?_
         exact ((congrArg D.pair.map (CategoryTheory.Functor.map_id AsSmall.down _)).trans
           (D.pair.map_id _)))
  exact hm (i'.monotone.functor.map ((CoherentNerve.down _).map g))
    (y'.map ((CoherentNerve.down _).map g))

/-- The triangle at `b, e, b'` of the diagram is the triangle of the square-zero extension. -/
theorem extensionTriangle_shapeDiagram :
    SSet.diagramVertex (extensionTriangle ≫ D.shapeDiagram) =
      (squareZeroTriangle k).app (op ⦋0⦌) D.pairVertex := by
  have hι : SSet.homOfVertex ((animatedModules.ι k).app (op ⦋0⦌) D.pairVertex) =
      spacesOfFunctor D.pair :=
    SSet.homOfVertex_diagramVertex_eq _
  rw [← SSet.diagramVertex_homOfVertex_eq ((squareZeroTriangle k).app (op ⦋0⦌) D.pairVertex)]
  refine congrArg SSet.diagramVertex ?_
  rw [squareZeroTriangle, homOfVertex_curry, ← curry_natural_left, shapeDiagram,
    kanPresheaves, ofFunctorNerve, ← curry_natural_right, ← curry_natural_left,
    ← curry_natural_left]
  refine congrArg curry ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← D.squareZeroHomotopy_pair, ← hι,
    SSet.homOfVertex]
  let H := squareZeroHomotopy k
  let X := D.pairVertex
  have e : (opIndex (PolynomialAlgebraCat k) ◁ lift (𝟙 (Δ[2] : SSet.{u + 1})) (SSet.const X)) ≫
      (α_ _ _ _).inv ≫ (H ▷ animatedModules k) ≫
        (opIndex (PolynomialModuleCat k) ◁ animatedModules.ι k) =
      lift H (SSet.const ((animatedModules.ι k).app _ X)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      simp only [Category.assoc, whiskerLeft_fst, whiskerRight_fst]
      rw [← Category.assoc, ← Category.assoc]
      convert Category.id_comp H using 2
      ext <;> simp
    · rw [lift_snd]
      simp
  rw [reassoc_of% e, MonoidalClosed.uncurry_eq, ← Category.assoc (lift _ _), ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev _).app _) ?_
  rw [lift_whiskerLeft, comp_lift, Category.comp_id, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
    SSet.comp_const]

/-- The functor at the target is the algebra of the pair. -/
theorem shapeDiagram_target :
    D.shapeDiagram.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up target)) =
      ((animatedModules.toAlgebra k).app (op ⦋0⦌) D.pairVertex).1 := by
  rw [shapeDiagram_vertex, ← SSet.diagramVertex_homOfVertex_eq
    ((animatedModules.toAlgebra k).app (op ⦋0⦌) D.pairVertex).1,
    animatedModules.homOfVertex_toAlgebra]
  refine congrArg SSet.diagramVertex ?_
  rw [show SSet.homOfVertex D.pairVertex.1 = spacesOfFunctor D.pair from
    SSet.homOfVertex_diagramVertex_eq _]
  rfl

theorem range_baseTarget_le :
    SSet.Subcomplex.range (SSet.yonedaEquiv.symm baseTargetEdge ≫ D.shapeDiagram) ≤
      InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}) {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} := by
  rintro n _ ⟨t, rfl⟩ v
  rw [← NatTrans.naturality_apply]
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u + 1}).map v.op t)
  rw [← hi]
  change IsProductPreservingAlgebra k (SSet.homOfVertex (D.shapeDiagram.app (op ⦋0⦌)
    ((SSet.yonedaEquiv.symm baseTargetEdge).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i))))
  rw [baseTargetEdge_vertex]
  fin_cases i
  · change IsProductPreservingAlgebra k (SSet.homOfVertex (D.shapeDiagram.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ULift.up base))))
    rw [shapeDiagram_vertex, SSet.homOfVertex_diagramVertex_eq]
    exact D.source_preserves
  · change IsProductPreservingAlgebra k (SSet.homOfVertex (D.shapeDiagram.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ULift.up target))))
    rw [shapeDiagram_target]
    have h := ((animatedModules.toAlgebra k).app (op ⦋0⦌) D.pairVertex).2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at h
    exact h

/-- The map of animated algebras from the base to the algebra of the pair. -/
def mapVertex : (animatedAlgebraMaps k) _⦋0⦌ :=
  SSet.diagramVertex (SSet.Subcomplex.lift (SSet.yonedaEquiv.symm baseTargetEdge ≫ D.shapeDiagram)
    D.range_baseTarget_le)

/-- The datum of the derivation. -/
def toData : (derivationData k) _⦋0⦌ :=
  (D.mapVertex, D.pairVertex, SSet.diagramVertex D.shapeDiagram)

theorem map_toData :
    (derivationData.map k).app (op ⦋0⦌) D.toData =
      SSet.diagramVertex (SSet.yonedaEquiv.symm baseTargetEdge ≫ D.shapeDiagram) :=
  map_diagramVertex_ι (animatedAlgebras.ι k) _

theorem toData_mem : D.toData ∈ (derivations k).obj (op ⦋0⦌) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((animatedModules.toAlgebra k).app (op ⦋0⦌) D.pairVertex).1 =
      (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
        ((derivationData.map k).app (op ⦋0⦌) D.toData)
    rw [map_toData, SSet.evalAt_app_diagramVertex]
    exact D.shapeDiagram_target.symm.trans
      (congrArg (D.shapeDiagram.app (op ⦋0⦌)) (baseTargetEdge_vertex 1).symm)
  · change ((pre sourceTriangle).app _).app _ (SSet.diagramVertex D.shapeDiagram) =
      ((pre (SSet.stdSimplex.σ 1)).app _).app _ ((derivationData.map k).app (op ⦋0⦌) D.toData)
    rw [map_toData, SSet.pre_app_diagramVertex, SSet.pre_app_diagramVertex]
    refine congrArg SSet.diagramVertex ?_
    rw [shapeDiagram, reassoc_of% D.sourceTriangle_shapeNerve]
  · change ((pre algebraTriangle).app _).app _ (SSet.diagramVertex D.shapeDiagram) =
      ((pre (SSet.stdSimplex.σ 1)).app _).app _ ((derivationData.map k).app (op ⦋0⦌) D.toData)
    rw [map_toData, SSet.pre_app_diagramVertex, SSet.pre_app_diagramVertex]
    refine congrArg SSet.diagramVertex ?_
    rw [shapeDiagram, reassoc_of% D.algebraTriangle_shapeNerve]
  · change ((pre extensionTriangle).app (algebraPresheaves k)).app (op ⦋0⦌)
        (SSet.diagramVertex D.shapeDiagram) =
      (squareZeroTriangle k).app (op ⦋0⦌) D.pairVertex
    rw [SSet.pre_app_diagramVertex]
    exact D.extensionTriangle_shapeDiagram

/-- The derivation of animated algebras. -/
def toDerivation : (derivations k : SSet.{u + 1}) _⦋0⦌ :=
  ⟨D.toData, D.toData_mem⟩

/-- The map of algebras of the derivation. -/
theorem toMap_toDerivation : (derivations.toMap k).app (op ⦋0⦌) D.toDerivation = D.mapVertex :=
  rfl

/-- The pair of the derivation. -/
theorem toPair_toDerivation : (derivations.toPair k).app (op ⦋0⦌) D.toDerivation = D.pairVertex :=
  rfl

/-- The diagram of the derivation. -/
theorem diagram_toDerivation :
    (derivationData.diagram k).app (op ⦋0⦌) D.toDerivation.1 = SSet.diagramVertex D.shapeDiagram :=
  rfl

end StrictDerivation

end DerivedGeometry

end

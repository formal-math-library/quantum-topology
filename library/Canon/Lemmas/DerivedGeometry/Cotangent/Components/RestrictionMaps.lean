import Canon.Lemmas.DerivedGeometry.Cotangent.Components.ShapeMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges

/-!
# Maps of components of pairs in square-zero triangles

An edge of pairs gives a natural map of components, and the edge it gives between square-zero
triangles has the restrictions of that map as components at the vertices.  The triangle of an
ordinary pair is a triangle of discrete functors, and every natural map of components into an
ordinary pair comes from an edge.

## Main results

* `DerivedGeometry.triangleComponents_squareZeroTriangle`.
* `DerivedGeometry.exists_squareZeroTriangle_ofModule`,
  `DerivedGeometry.exists_edge_pairComponents`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

/-- Restriction commutes with taking components. -/
theorem pre_componentsPresheaves {C D : Type} [Category.{u} C] [Category.{u} D] (G : C ⥤ D) :
    (pre (opIndexMap G)).app SSet.infinityCategoryOfSpaces.{u} ≫ componentsPresheaves C =
      componentsPresheaves D ≫
        nerveMap ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj G.op) := by
  have h : ofFunctorNerve Dᵒᵖ (Type u) ≫ (pre (opIndexMap G)).app (nerve (Type u) : SSet.{u + 1}) =
      nerveMap ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj G.op) ≫
        ofFunctorNerve Cᵒᵖ (Type u) := by
    rw [ofFunctorNerve, curry_pre_app, ofFunctorNerve, ← curry_natural_left]
    refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  have h' := congrArg (fun t => toFunctorNerve Dᵒᵖ (Type u) ≫ t ≫ toFunctorNerve Cᵒᵖ (Type u)) h
  simp only [Category.assoc, ofFunctorNerve_toFunctorNerve, Category.comp_id,
    reassoc_of% (toFunctorNerve_ofFunctorNerve (A := Dᵒᵖ) (D := Type u))] at h'
  rw [componentsPresheaves, componentsPresheaves, ← Category.assoc,
    ← (pre (opIndexMap G)).naturality, Category.assoc, Category.assoc, h']

variable {k : Type u} [CommRing k]

/-- The functors from polynomial algebras to pairs at the vertices of a square-zero triangle. -/
abbrev squareZeroVertexFunctor (k : Type u) [CommRing k] :
    Fin 3 → (PolynomialAlgebraCat k ⥤ PolynomialModuleCat k) :=
  ![PolynomialModuleCat.zeroModule k, PolynomialModuleCat.differentials k,
    PolynomialModuleCat.zeroModule k]

/-- Connected components of pairs. -/
abbrev pairComponents (k : Type u) [CommRing k] :
    animatedModules k ⟶ (nerve ((PolynomialModuleCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}) :=
  animatedModules.ι k ≫ componentsPresheaves (PolynomialModuleCat k)

/-- The components of square-zero triangles at a vertex are restrictions of those of pairs. -/
theorem squareZeroTriangle_triangleComponents (i : Fin 3) :
    squareZeroTriangle k ≫ triangleComponents (PolynomialAlgebraCat k)ᵒᵖ i =
      pairComponents k ≫
        nerveMap ((Functor.whiskeringLeft _ _ (Type u)).obj (squareZeroVertexFunctor k i).op) := by
  have e : nerveMap ((squareZeroChain k).obj i) = opIndexMap (squareZeroVertexFunctor k i) := by
    fin_cases i <;> rfl
  change squareZeroTriangle k ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) ≫
    componentsPresheaves (PolynomialAlgebraCat k) = _
  rw [reassoc_of% squareZeroTriangle_vertex k i, e, pre_componentsPresheaves, Category.assoc]

/-- The components at a vertex of the triangle of an edge of pairs. -/
theorem triangleComponents_squareZeroTriangle (i : Fin 3) {g : (animatedModules k) _⦋1⦌}
    {P Q : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u} {γ : P ⟶ Q}
    (hγ : (pairComponents k).app (op ⦋1⦌) g = ComposableArrows.mk₁ γ) :
    (triangleComponents (PolynomialAlgebraCat k)ᵒᵖ i).app (op ⦋1⦌)
        ((squareZeroTriangle k).app _ g) =
      ComposableArrows.mk₁ (Functor.whiskerLeft (squareZeroVertexFunctor k i).op γ) := by
  rw [← NatTrans.comp_app_apply, squareZeroTriangle_triangleComponents i,
    NatTrans.comp_app_apply]
  refine (congrArg ((nerveMap ((Functor.whiskeringLeft _ _ (Type u)).obj
    (squareZeroVertexFunctor k i).op)).app (op ⦋1⦌)) hγ).trans ?_
  exact nerveMap_app_mk₁ ((Functor.whiskeringLeft _ _ (Type u)).obj
    (squareZeroVertexFunctor k i).op) γ

/-- An edge of pairs has a map of components below it. -/
theorem exists_pairComponents_eq {X Y : (animatedModules k) _⦋0⦌} (g : SSet.Edge X Y) :
    ∃ γ : animatedModules.components X ⟶ animatedModules.components Y,
      (pairComponents k).app (op ⦋1⦌) g.edge = ComposableArrows.mk₁ γ :=
  ⟨arrowBelow (pairComponents k) g, (mk₁_arrowBelow _ g).symm⟩

/-- A map of components into a pair with discrete values comes from an edge. -/
theorem exists_edge_pairComponents_of_discrete {X Y : (animatedModules k) _⦋0⦌}
    (hY : ∃ w, Y.1 = (valueDiscrete (PolynomialModuleCat k)ᵒᵖ).app _ w)
    (γ : animatedModules.components X ⟶ animatedModules.components Y) :
    ∃ g : SSet.Edge X Y, (pairComponents k).app (op ⦋1⦌) g.edge = ComposableArrows.mk₁ γ := by
  obtain ⟨w, hw⟩ := hY
  obtain ⟨y, hy⟩ := Y
  obtain rfl : y = _ := hw
  obtain ⟨m, hm⟩ := (bijective_indexFunctor_components _ X.1 w).2 γ
  have : SSet.Quasicategory (valueFunctors.{u} (PolynomialModuleCat k)ᵒᵖ) :=
    (funQCat (smallNerve.{u} (PolynomialModuleCat k)ᵒᵖ) spacesQCat.{u}).property
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq
    (E := valueFunctors.{u} (PolynomialModuleCat k)ᵒᵖ) m
  obtain ⟨g, hg⟩ := exists_map_ι_eq (x := X) (y := ⟨_, hy⟩) e
  refine ⟨g, ?_⟩
  rw [indexFunctor_map] at hm
  rw [← hm]
  exact (congrArg ((valueComponents (PolynomialModuleCat k)ᵒᵖ).app (op ⦋1⦌))
    (congrArg SSet.Edge.edge hg)).trans (mk₁_arrowBelow _ e).symm

section ofModule

variable (B : Type u) [CommRing B] [Algebra k B] (N : Type u) [AddCommGroup N] [Module B N]

/-- The functor to spaces of an ordinary pair has discrete values. -/
theorem exists_ofModule_eq_valueDiscrete :
    ∃ w, (animatedModules.ofModule (k := k) B N).1 =
      (valueDiscrete (PolynomialModuleCat k)ᵒᵖ).app _ w :=
  ⟨ComposableArrows.mk₀ (PolynomialModuleCat.points B N),
    (discretePresheaves_vertex (PolynomialModuleCat k) _).symm⟩

/-- The triangle of an ordinary pair is a triangle of discrete functors. -/
theorem exists_squareZeroTriangle_ofModule :
    ∃ s, (squareZeroTriangle k).app _ (animatedModules.ofModule (k := k) B N) =
      triangleDiscrete (PolynomialAlgebraCat k)ᵒᵖ s := by
  refine ⟨SSet.yonedaEquiv
    (DerivationShape.extensionTriangle ≫ shapeNerve (k := k) (0 : Derivation B B N)), ?_⟩
  rw [← extensionTriangle_shapeDiagram (0 : Derivation B B N)]
  unfold triangleDiscrete
  rw [Equiv.symm_apply_apply]
  exact ((map_diagramVertex_ι _ _).trans
    (congrArg SSet.diagramVertex (Category.assoc _ _ _))).symm

/-- A map of components into an ordinary pair comes from an edge. -/
theorem exists_edge_pairComponents {X : (animatedModules k) _⦋0⦌}
    (γ : animatedModules.components X ⟶
      animatedModules.components (animatedModules.ofModule (k := k) B N)) :
    ∃ g : SSet.Edge X (animatedModules.ofModule (k := k) B N),
      (pairComponents k).app (op ⦋1⦌) g.edge = ComposableArrows.mk₁ γ :=
  exists_edge_pairComponents_of_discrete (exists_ofModule_eq_valueDiscrete B N) γ

end ofModule

/-- A map of nerves takes composites of edges to composites of arrows. -/
theorem comp_eq_mk₁_of_compStruct {S : SSet.{u + 1}} {B : Type (u + 1)} [Category.{u} B]
    (Φ : S ⟶ nerve B) {x y z : S _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z}
    {h : SSet.Edge x z} (s : SSet.Edge.CompStruct f g h) {a b c : B} {p : a ⟶ b} {q : b ⟶ c}
    (hp : Φ.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ p)
    (hq : Φ.app (op ⦋1⦌) g.edge = ComposableArrows.mk₁ q) :
    Φ.app (op ⦋1⦌) h.edge = ComposableArrows.mk₁ (p ≫ q) := by
  have h' : Φ.app (op ⦋2⦌) s.simplex = ComposableArrows.mk₂ p q := by
    refine eq_of_δ_two_of_δ_zero ?_ ?_
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ (2 : Fin 3)).op _).symm.trans
        ((congrArg _ s.d₂).trans (hp.trans (nerve.δ₂_mk₂_eq p q).symm))
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ (0 : Fin 3)).op _).symm.trans
        ((congrArg _ s.d₀).trans (hq.trans (nerve.δ₀_mk₂_eq p q).symm))
  exact (congrArg _ s.d₁).symm.trans
    ((NatTrans.naturality_apply Φ (SimplexCategory.δ (1 : Fin 3)).op _).trans
      ((congrArg _ h').trans (nerve.δ₁_mk₂_eq p q)))

/-- Edges over equal arrows have the same image in the category. -/
theorem indexFunctor_map_eq {S : SSet.{u + 1}} {B : Type (u + 1)} [Category.{u} B]
    (Φ : S ⟶ nerve B) {x y : S _⦋0⦌} {e e' : SSet.Edge x y}
    (h : Φ.app (op ⦋1⦌) e.edge = Φ.app (op ⦋1⦌) e'.edge) :
    (indexFunctor Φ).map (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) =
      (indexFunctor Φ).map (SSet.Truncated.HomotopyCategory.homMk e'.toTruncated) := by
  rw [indexFunctor_map, indexFunctor_map]
  exact mk₁_injective ((mk₁_arrowBelow _ e).trans (h.trans (mk₁_arrowBelow _ e').symm))

end DerivedGeometry

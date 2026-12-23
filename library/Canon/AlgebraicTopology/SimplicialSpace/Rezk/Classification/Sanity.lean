import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Classification

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra
open MonoidalClosed.FunctorCategory

namespace RezkClassificationSanity

section Pair

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

/-- The vertical arrows of `N(C, W)_m` are objectwise in `W`.
Catalogue: ht-con-classification-diagram. -/
theorem classificationDiagram_vertical_mem (m : ℕ)
    (x : (W.nerveClassificationDiagram.obj (op ⦋m⦌)) _⦋1⦌) (i : Fin (m + 1)) :
    W ((x.map' 0 1).hom.app i) :=
  (x.map' 0 1).property i

/-- Every arrow `f` of `C`, in `W` or not, is a point of `N(C, W)_1` (horizontal arrows are
arbitrary).
Catalogue: ht-con-classification-diagram. -/
theorem classificationDiagram_horizontal {a b : C} (f : a ⟶ b) :
    ∃ x : (W.nerveClassificationDiagram.obj (op ⦋1⦌)) _⦋0⦌,
      (nerveEquiv (C := WideSubcategory (W.functorCategory (Fin 2))) x).obj =
        ComposableArrows.mk₁ f :=
  ⟨nerveEquiv.symm ⟨ComposableArrows.mk₁ f⟩, rfl⟩

/-- Evaluation along `σ : [1] ⟶ I` puts `F(1)(σ 1)` (not `F(1)(σ 0)`) in row `1`.
Catalogue: ht-con-comparison-map-f-between-the-classification-diagram-of-a-dia. -/
theorem classificationEvaluationFunctor_obj_one {I : Type (max u v)} [Category.{max u v} I]
    (σ : ComposableArrows I 1)
    (F : WideSubcategory ((W.functorCategory I).functorCategory (Fin 2))) :
    ((W.classificationEvaluationFunctor σ).obj F).obj.obj 1 = (F.obj.obj 1).obj (σ.obj 1) :=
  rfl

/-- The evaluation `(σ, F) ↦ (i ↦ F(i)(σ i))` sends the level-`0` vertex `(i, const G)` to `G(i)`.
Catalogue: ht-con-comparison-map-f-between-the-classification-diagram-of-a-dia. -/
theorem classificationEvaluation_vertex {I : Type (max u v)} [Category.{max u v} I] (i : I)
    (G : I ⥤ C) :
    (nerveEquiv (((W.classificationEvaluation I).app (op ⦋0⦌)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ i, nerveEquiv.symm ⟨(Functor.const (Fin 1)).obj G⟩))).obj.obj 0 =
        G.obj i :=
  rfl

end Pair

/-- The vertical arrows of the classifying diagram `N C` are isomorphisms.
Catalogue: ht-con-classifying-diagram-of-a-category. -/
theorem classifyingDiagram_vertical_isIso {C : Type u} [Category.{v} C]
    (x : ((classifyingDiagram C).obj (op ⦋0⦌)) _⦋1⦌) : IsIso ((x.map' 0 1).hom.app 0) :=
  (x.map' 0 1).property 0

/-- In `N [1]` the non-invertible arrow `0 ≤ 1` is not a vertical arrow of `(N [1])_0`: every
vertical arrow has equal ends.
Catalogue: ht-con-classifying-diagram-of-a-category. -/
theorem classifyingDiagram_fin_two_vertical (x : ((classifyingDiagram (Fin 2)).obj (op ⦋0⦌)) _⦋1⦌) :
    (x.obj 0).obj.obj 0 = (x.obj 1).obj.obj 0 := by
  let g := x.map' 0 1 (Nat.zero_le 1) (le_refl 1)
  have h : IsIso (g.hom.app 0) := g.property 0
  exact le_antisymm (leOfHom (g.hom.app 0)) (leOfHom (inv (g.hom.app 0)))

/-- For a groupoid `C`, the constant diagrams `X ↦ const X : C ⥤ iso(C^{[m]})`, whose nerves are the
levels of `nerve C ⟶ N C`, form an equivalence of categories: a map `const X ⟶ const Y` has all
components equal to its `0`-th (naturality along `0 ≤ j`), and `F ≅ const (F 0)` via `F(0 ≤ j)`.
Catalogue: ht-con-classifying-diagram-of-a-category. -/
theorem classifyingDiagramConstFunctor_isEquivalence (C : Type u) [Groupoid.{v} C] (m : ℕ) :
    (classifyingDiagramConstFunctor C m).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => congrArg (fun g => g.hom.app 0) h⟩
  full := ⟨fun {_ _} g => ⟨g.hom.app 0, by
    ext j
    have := g.hom.naturality (homOfLE (Fin.zero_le j))
    simp only [classifyingDiagramConstFunctor, Functor.const_obj_obj, Functor.const_obj_map,
      Category.id_comp, Category.comp_id] at this
    exact this.symm⟩⟩
  essSurj := ⟨fun F => ⟨F.obj.obj 0, ⟨WideSubcategory.isoMk
    (NatIso.ofComponents (fun j =>
      { hom := F.obj.map (homOfLE (Fin.zero_le j))
        inv := Groupoid.inv (F.obj.map (homOfLE (Fin.zero_le j)))
        hom_inv_id := Groupoid.comp_inv _
        inv_hom_id := Groupoid.inv_comp _ })
      (fun {_ _} f => by
        change 𝟙 _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map f
        rw [Category.id_comp, ← Functor.map_comp]
        rfl))
    (fun _ => inferInstance) (fun _ => inferInstance)⟩⟩⟩

section Model

variable {M : Type u} [Category.{v} M] [CategoryWithWeakEquivalences M]
  [(weakEquivalences M).IsMultiplicative]

/-- The vertex of `class M` at an object `X`. -/
abbrev vertex (X : M) : (classificationSpace M) _⦋0⦌ := nerveEquiv.symm ⟨X⟩

/-- The vertex of `N(M)_0` at an object `X` (the constant functor `[0] ⟶ M`). -/
abbrev levelZeroVertex (X : M) : ((HomotopicalAlgebra.classificationDiagram M).obj (op ⦋0⦌)) _⦋0⦌ :=
  nerveEquiv.symm ⟨(Functor.const (Fin 1)).obj X⟩

/-- Every edge of `class M` is a weak equivalence.
Catalogue: ht-def-classification-space-of-a-model-category. -/
theorem classificationSpace_edge_mem (x : (classificationSpace M) _⦋1⦌) :
    weakEquivalences M (x.map' 0 1).hom :=
  (x.map' 0 1).property

/-- Every weak equivalence `X ⟶ Y` is an edge of `class M` from `X` to `Y`.
Catalogue: ht-def-classification-space-of-a-model-category. -/
theorem classificationSpace_edge_of_mem {X Y : M} (f : X ⟶ Y) (hf : weakEquivalences M f) :
    Nonempty ((classificationSpace M).Edge (vertex X) (vertex Y)) :=
  ⟨nerve.edgeMk (C := WideSubcategory (weakEquivalences M)) ⟨f, hf⟩⟩

/-- If `X ⟶ Y` is a weak equivalence, `Y` lies in the component `sc X`.
Catalogue: ht-def-component-of-the-classification-space-containing-an-object. -/
theorem vertex_mem_classificationSpaceComponent {X Y : M} (f : X ⟶ Y)
    (hf : weakEquivalences M f) : vertex Y ∈ (classificationSpaceComponent X).obj (op ⦋0⦌) := by
  intro j
  have hj : SimplexCategory.const ⦋0⦌ ⦋0⦌ j = 𝟙 _ := Subsingleton.elim _ _
  change SSet.π₀.mk ((classificationSpace M).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ j).op
    (vertex Y)) ∈ _
  rw [hj, op_id, CategoryTheory.Functor.map_id]
  exact (SSet.π₀.sound (nerve.edgeMk (C := WideSubcategory (weakEquivalences M)) ⟨f, hf⟩)).symm

/-- Every weak equivalence `X ⟶ Y` is a vertical arrow of `N(M)_0`.
Catalogue: ht-not-classification-diagram-of-a-model-category. -/
theorem classificationDiagram_edge_of_mem {X Y : M} (f : X ⟶ Y) (hf : weakEquivalences M f) :
    Nonempty (((HomotopicalAlgebra.classificationDiagram M).obj (op ⦋0⦌)).Edge
      (levelZeroVertex X) (levelZeroVertex Y)) :=
  ⟨nerve.edgeMk (C := WideSubcategory ((weakEquivalences M).functorCategory (Fin 1)))
    ⟨(Functor.const (Fin 1)).map f, fun _ => hf⟩⟩

/-- Every vertical arrow of `N(M)_0` is a weak equivalence.
Catalogue: ht-not-classification-diagram-of-a-model-category. -/
theorem classificationDiagram_vertical_weakEquivalence
    (x : ((HomotopicalAlgebra.classificationDiagram M).obj (op ⦋0⦌)) _⦋1⦌) :
    weakEquivalences M ((x.map' 0 1).hom.app 0) :=
  (x.map' 0 1).property 0

omit [(weakEquivalences M).IsMultiplicative] in
/-- A vertex `f : X ⟶ X` of `map_M(X, X)` lies in `haut X` iff `f` is a weak equivalence.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
theorem homEquiv'_mem_haut [SimplicialCategory M] {X : M} (f : X ⟶ X) :
    SimplicialCategory.homEquiv' X X f ∈ (haut X).obj (op ⦋0⦌) ↔ weakEquivalences M f := by
  have hj : ∀ j : Fin 1, SimplexCategory.const ⦋0⦌ ⦋0⦌ j = 𝟙 _ := fun _ => Subsingleton.elim _ _
  constructor
  · intro h
    simpa only [hj, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
      Equiv.symm_apply_apply] using h 0
  · intro h j
    simpa only [hj, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
      Equiv.symm_apply_apply] using h

/-- The identity vertex `𝟙 X` of `map_M(X, X)` lies in `haut X`.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
theorem id_mem_haut [SimplicialCategory M] (X : M) :
    SimplicialCategory.homEquiv' X X (𝟙 X) ∈ (haut X).obj (op ⦋0⦌) :=
  (homEquiv'_mem_haut (𝟙 X)).2 ((weakEquivalences M).id_mem X)

/-- The product of the simplicial monoid `haut X` on the vertices `f`, `g` is the vertex `f ≫ g`.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
theorem haut_mul_vertex [SimplicialCategory M] {X : M} (f g : X ⟶ X) (hf : weakEquivalences M f)
    (hg : weakEquivalences M g) :
    (haut X).ι.app (op ⦋0⦌) ((MonObj.mul (X := (haut X).toSSet)).app (op ⦋0⦌)
      (⟨SimplicialCategory.homEquiv' X X f, (homEquiv'_mem_haut f).2 hf⟩,
        ⟨SimplicialCategory.homEquiv' X X g, (homEquiv'_mem_haut g).2 hg⟩)) =
      SimplicialCategory.homEquiv' X X (f ≫ g) :=
  SimplicialCategory.sHomComp_app_homEquiv' f g

variable (R : SimplicialObject.FunctorialReedyFibrantReplacement.{max u v})

/-- `N^f(M)` is Reedy fibrant.
Catalogue: ht-con-functorial-reedy-fibrant-replacement-n-f-m-of-the-classifica. -/
theorem fibrantClassificationDiagram_isReedyFibrantSpace :
    (fibrantClassificationDiagram M R).IsReedyFibrantSpace :=
  R.reedyFibrant _

/-- There is a Reedy (levelwise) weak equivalence `N(M) ⟶ N^f(M)`.
Catalogue: ht-con-functorial-reedy-fibrant-replacement-n-f-m-of-the-classifica. -/
theorem classificationDiagram_to_fibrant_reedyWeakEquivalence :
    ∃ f : HomotopicalAlgebra.classificationDiagram M ⟶ fibrantClassificationDiagram M R,
      SimplicialObject.reedyWeakEquivalences f :=
  ⟨R.ι.app _, R.reedyWeakEquivalence _⟩

/-- The comparison map `f` sends the vertex `(i, const G)` of `discnerve I × N(M^I)` (transposed)
to the image in `N^f(M)` of a vertex of `N(M)_0` at `G(i)`.
Catalogue: ht-con-comparison-map-f-between-the-classification-diagram-of-a-dia. -/
theorem classificationComparison_vertex (I : Type (max u v)) [Category.{max u v} I] (i : I)
    (G : I ⥤ M) :
    ∃ x : ((weakEquivalences M).nerveClassificationDiagram.obj (op ⦋0⦌)) _⦋0⦌,
      (nerveEquiv x).obj.obj 0 = G.obj i ∧
        ((MonoidalClosed.uncurry (classificationComparison (M := M) (I := I) R)).app
          (op ⦋0⦌)).app (op ⦋0⦌)
            (ComposableArrows.mk₀ i, nerveEquiv.symm ⟨(Functor.const (Fin 1)).obj G⟩) =
          ((R.ι.app _).app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  refine ⟨((((weakEquivalences M).classificationEvaluation I).app (op ⦋0⦌)).app (op ⦋0⦌)
    (ComposableArrows.mk₀ i, nerveEquiv.symm ⟨(Functor.const (Fin 1)).obj G⟩)), rfl, ?_⟩
  rw [classificationComparison, MonoidalClosed.uncurry_curry]
  rfl

end Model

section DiscreteBool

/-- `Discrete Bool` with every morphism (only identities) a weak equivalence. -/
@[instance_reducible]
def discreteBoolWE : CategoryWithWeakEquivalences (Discrete Bool) := ⟨⊤⟩

attribute [local instance] discreteBoolWE

instance : (weakEquivalences (Discrete Bool)).IsMultiplicative :=
  inferInstanceAs (⊤ : MorphismProperty (Discrete Bool)).IsMultiplicative

/-- In `Discrete Bool` (weak equivalences `⊤`) no zigzag joins `false` and `true`, so the vertex
`false` is not in `sc true`.
Catalogue: ht-def-component-of-the-classification-space-containing-an-object. -/
theorem false_not_mem_classificationSpaceComponent_true :
    vertex (⟨false⟩ : Discrete Bool) ∉
      (classificationSpaceComponent (⟨true⟩ : Discrete Bool)).obj (op ⦋0⦌) := by
  simp only [classificationSpaceComponent, SSet.Subcomplex.ofComponents]
  intro h
  have h0 := h 0
  rw [Set.mem_singleton_iff] at h0
  have := congrArg (SSet.π₀.lift (X := classificationSpace (Discrete Bool))
    (fun x => (nerveEquiv x).obj.as)
    (fun _ _ e => Discrete.eq_of_hom (nerve.homEquiv e).hom)) h0
  simp only [SSet.π₀.lift_mk] at this
  exact Bool.false_ne_true this

end DiscreteBool

section ModelStructure

variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- In `M^[0]` the cofibrations are the maps whose component is a cofibration.
Catalogue: ht-con-reedy-type-model-structure-on-the-arrow-composable-chain-cat. -/
theorem composableCofibrations_zero_iff {X Y : ComposableArrows M 0} (f : X ⟶ Y) :
    composableCofibrations 0 f ↔ cofibrations M (f.app 0) :=
  ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩

/-- A cofibration of `M^[1]` has its latching map `X^1 ⊔_{X^0} Y^0 ⟶ Y^1` a cofibration.
Catalogue: ht-con-reedy-type-model-structure-on-the-arrow-composable-chain-cat. -/
theorem composableCofibrations_one_latching {X Y : ComposableArrows M 1} (f : X ⟶ Y)
    (hf : composableCofibrations 1 f) : cofibrations M (composableLatchingMap f 0 Nat.one_pos) :=
  hf.2 0 Nat.one_pos

/-- A cofibration of `M^[1]` is objectwise a cofibration (`f^1` factors through the cobase change
of `f^0` and the latching map).
Catalogue: ht-con-reedy-type-model-structure-on-the-arrow-composable-chain-cat. -/
theorem composableCofibrations_one_app_one {X Y : ComposableArrows M 1} (f : X ⟶ Y)
    (hf : composableCofibrations 1 f) : cofibrations M (f.app 1) := by
  have h₁ : cofibrations M (pushout.inl (X.map' 0 (0 + 1) (by omega) (by omega))
      (f.app ⟨0, by omega⟩)) :=
    MorphismProperty.of_isPushout (IsPushout.of_hasPushout _ _) hf.1
  have h₂ : cofibrations M (pushout.inl _ _ ≫ composableLatchingMap f 0 Nat.one_pos) :=
    (cofibrations M).comp_mem _ _ h₁ (hf.2 0 Nat.one_pos)
  have e : pushout.inl _ _ ≫ composableLatchingMap f 0 Nat.one_pos = f.app 1 :=
    pushout.inl_desc _ _ _
  rwa [e] at h₂

end ModelStructure

end RezkClassificationSanity


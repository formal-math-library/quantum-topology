import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Presheaves
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.DerivedGeometry.PolynomialTheory
import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Animated algebras

An animated `k`-algebra is a product-preserving functor to spaces on the opposite of the category
of polynomial algebras in finitely many variables; these functors form the free cocompletion of
that category under sifted colimits.

## Main definitions

* `DerivedGeometry.animatedAlgebras k`: the infinity-category of animated `k`-algebras.
* `DerivedGeometry.animatedAlgebras.ofAlgebra A`: the discrete animated algebra of an ordinary
  commutative algebra.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

/-- The opposite of a small category, as an index simplicial set of the size of the
infinity-category of spaces of the universe `u`. -/
abbrev opIndex (C : Type) [Category.{u} C] : SSet.{u + 1} :=
  nerve (AsSmall.{u + 1} Cᵒᵖ)

/-- The map of index simplicial sets that a functor induces. -/
def opIndexMap {C D : Type} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    opIndex C ⟶ opIndex D :=
  nerveMap (AsSmall.down ⋙ F.op ⋙ AsSmall.up)

/-- An object of `C`, as a vertex of the index. -/
def opVertex {C : Type} [Category.{u} C] (a : C) : (opIndex C) _⦋0⦌ :=
  ComposableArrows.mk₀ ((AsSmall.up (C := Cᵒᵖ)).obj (op a))

/-- A morphism of `C`, as an edge of the index from its target to its source. -/
def opEdge {C : Type} [Category.{u} C] {a b : C} (f : a ⟶ b) : (opIndex C) _⦋1⦌ :=
  ComposableArrows.mk₁ ((AsSmall.up (C := Cᵒᵖ)).map f.op)

section values

variable {C : Type} [Category.{u} C] (p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u})

/-- The space that a functor on the opposite of `C` assigns to an object. -/
def spaceAt (a : C) : SSet.{u} :=
  SSet.simplexSpace (p.app _ (opVertex a)) 0

/-- The space that an edge of the index starts at is the space at the source of the edge. -/
theorem spaceAt_source {a b : C} (f : a ⟶ b) :
    spaceAt p b = SSet.simplexSpace (p.app _ (opEdge f)) 0 := by
  have h := NatTrans.naturality_apply p (SimplexCategory.δ (1 : Fin 2)).op
    (opEdge f)
  have e : (opIndex C).map (SimplexCategory.δ (1 : Fin 2)).op
      (opEdge f) =
        opVertex b := ComposableArrows.ext₀ rfl
  rw [e] at h
  rw [spaceAt, h]
  rfl

/-- The space that an edge of the index ends at is the space at the target of the edge. -/
theorem spaceAt_target {a b : C} (f : a ⟶ b) :
    SSet.simplexSpace (p.app _ (opEdge f)) 1 = spaceAt p a := by
  have h := NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin 2)).op
    (opEdge f)
  have e : (opIndex C).map (SimplexCategory.δ (0 : Fin 2)).op
      (opEdge f) =
        opVertex a := ComposableArrows.ext₀ rfl
  rw [e] at h
  rw [spaceAt, h]
  rfl

/-- The map of spaces that a functor on the opposite of `C` assigns to a morphism. -/
noncomputable def spaceMap {a b : C} (f : a ⟶ b) : spaceAt p b ⟶ spaceAt p a :=
  eqToHom (spaceAt_source p f) ≫
    SSet.infinityCategoryOfSpaces.edgeMap (p.app _ (opEdge f)) ≫
      eqToHom (spaceAt_target p f)

/-- A functor on the opposite of `C` takes the two maps `i : a ⟶ c` and `j : b ⟶ c` to a product
decomposition: the map from the space at `c` to the product of the spaces at `a` and at `b` is a
homotopy equivalence. -/
def TakesToProduct {a b c : C} (i : a ⟶ c) (j : b ⟶ c) : Prop :=
  InfinityCat.IsHomotopyEquivalence (lift (spaceMap p i) (spaceMap p j))

/-- A functor on the opposite of `C` takes the object `a` to a contractible space. -/
def TakesToPoint (a : C) : Prop :=
  InfinityCat.IsHomotopyEquivalence (toUnit (spaceAt p a))

end values

/-- A set, as a discrete Kan complex. -/
def discreteKanComplex : Type u ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  ObjectProperty.lift _ (Functor.const SimplexCategoryᵒᵖ) SSet.kanComplex_const

section spacesOfFunctor

variable {C : Type} [Category.{u} C]
  (G : Cᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y)

/-- The map to spaces that a functor from the opposite of `C` to Kan complexes gives. -/
noncomputable def spacesOfFunctor : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun (x : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) d.unop.len) =>
    CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ x ⋙ AsSmall.down ⋙ G)
  naturality d d' g := by
    ext x
    exact CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
      (CoherentNerve.down.{u} _ ⋙ x ⋙ AsSmall.down ⋙ G)

theorem spaceAt_spacesOfFunctor (a : C) : spaceAt (spacesOfFunctor G) a = (G.obj (op a)).obj :=
  rfl

theorem edgeMap_spacesOfFunctor {a b : C} (f : a ⟶ b) :
    SSet.infinityCategoryOfSpaces.edgeMap ((spacesOfFunctor G).app _ (opEdge f)) =
      (G.map f.op).hom := by
  let x : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) 1 := opEdge f
  have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ x ⋙ AsSmall.down ⋙ G) (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
    (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  rw [CoherentNerve.underlying_map] at h
  rw [SSet.infinityCategoryOfSpaces.edgeMap]
  exact congrArg InducedCategory.Hom.hom h

theorem spaceMap_spacesOfFunctor {a b : C} (f : a ⟶ b) :
    spaceMap (spacesOfFunctor G) f = (G.map f.op).hom := by
  rw [spaceMap, edgeMap_spacesOfFunctor]
  exact (Category.id_comp _).trans (Category.comp_id _)

end spacesOfFunctor

variable (k : Type u) [CommRing k]

/-- A functor to spaces on the opposite of the category of polynomial algebras preserves finite
products: it takes the algebra in no variables to a contractible space and every coproduct of
polynomial algebras to a product.

See more: lurie-sag, Construction 25.1.1.1 -/
def IsProductPreservingAlgebra (p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    Prop :=
  TakesToPoint p ⟨0⟩ ∧ ∀ R S : PolynomialAlgebraCat k, TakesToProduct p (R.inl S) (R.inr S)

/-- The infinity-category of animated `k`-algebras: the functors from the opposite of the category
of polynomial `k`-algebras in finitely many variables to the infinity-category of spaces that
preserve finite products, as a full subcategory of all such functors.

See more: lurie-sag, Construction 25.1.1.1
Convention: k is any commutative ring; spaces are the Kan complexes of the universe of k; finite products are checked on no variables and on coproducts of two polynomial algebras. -/
noncomputable abbrev animatedAlgebras : SSet.{u + 1} :=
  (InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialAlgebraCat k))).obj
    SSet.infinityCategoryOfSpaces.{u}) {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} : SSet.{u + 1})

/-- The inclusion of animated algebras into all functors. -/
noncomputable def animatedAlgebras.ι :
    animatedAlgebras k ⟶ (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  SSet.Subcomplex.ι _

section ofAlgebra

variable {k} (A : Type u) [CommRing A] [Algebra k A]

/-- The functor of points of a commutative algebra on polynomial algebras. -/
noncomputable def pointsFunctor :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  PolynomialAlgebraCat.points A ⋙ discreteKanComplex

/-- A map of discrete simplicial sets given by a bijection is a homotopy equivalence. -/
theorem isHomotopyEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    InfinityCat.IsHomotopyEquivalence f :=
  ⟨inv f, by rw [IsIso.hom_inv_id]; exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩,
    by rw [IsIso.inv_hom_id]; exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩⟩

theorem bijective_restrict (R S : PolynomialAlgebraCat k) :
    Function.Bijective fun φ : (R.sum S).Ring →ₐ[k] A =>
      (φ.comp (R.inl S : R.Ring →ₐ[k] (R.sum S).Ring),
        φ.comp (R.inr S : S.Ring →ₐ[k] (R.sum S).Ring)) := by
  refine ⟨fun φ ψ h => ?_, fun x => ?_⟩
  · refine MvPolynomial.algHom_ext fun i => ?_
    refine i.addCases (fun i => ?_) fun i => ?_
    · simpa [PolynomialAlgebraCat.inl] using
        AlgHom.congr_fun (congrArg Prod.fst h) (MvPolynomial.X i)
    · simpa [PolynomialAlgebraCat.inr] using
        AlgHom.congr_fun (congrArg Prod.snd h) (MvPolynomial.X i)
  · refine ⟨MvPolynomial.aeval (Fin.append (fun i => x.1 (MvPolynomial.X i))
      fun i => x.2 (MvPolynomial.X i)), Prod.ext ?_ ?_⟩
    · refine MvPolynomial.algHom_ext fun i => ?_
      simp [PolynomialAlgebraCat.inl]
    · refine MvPolynomial.algHom_ext fun i => ?_
      simp [PolynomialAlgebraCat.inr]

theorem takesToPoint_pointsFunctor :
    TakesToPoint (spacesOfFunctor (pointsFunctor (k := k) A)) ⟨0⟩ := by
  have : IsIso (toUnit (spaceAt (spacesOfFunctor (pointsFunctor (k := k) A)) ⟨0⟩)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun φ ψ _ => MvPolynomial.algHom_ext fun i => i.elim0,
      fun x => ⟨MvPolynomial.aeval fun i => i.elim0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  exact isHomotopyEquivalence_of_isIso _

theorem takesToProduct_pointsFunctor (R S : PolynomialAlgebraCat k) :
    TakesToProduct (spacesOfFunctor (pointsFunctor (k := k) A)) (R.inl S) (R.inr S) := by
  rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
  have : IsIso (lift ((pointsFunctor (k := k) A).map (R.inl S).op).hom
      ((pointsFunctor (k := k) A).map (R.inr S).op).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact bijective_restrict A R S
  exact @isHomotopyEquivalence_of_isIso _ _ _ this

/-- The discrete animated algebra of an ordinary commutative `k`-algebra `A`: it takes a
polynomial algebra to the discrete space of its `k`-algebra maps to `A`.

See more: lurie-sag, Remark 25.1.1.3 -/
noncomputable def animatedAlgebras.ofAlgebra : (animatedAlgebras k) _⦋0⦌ :=
  ⟨SSet.diagramVertex (spacesOfFunctor (pointsFunctor (k := k) A)), fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    change IsProductPreservingAlgebra k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact ⟨takesToPoint_pointsFunctor A, takesToProduct_pointsFunctor A⟩⟩

end ofAlgebra

end DerivedGeometry

import Canon.DerivedGeometry.AnimatedModule
import Canon.DerivedGeometry.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesDetect
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.FunctorNerve

/-!
# Product preservation is invariant under equivalence

An invertible edge of functors to spaces gives an isomorphism of the functors of homotopy classes
of maps from any simplicial set into their values.  So if one end takes an object to a point or a
pair of maps to a product, so does the other.

## Main results

* `DerivedGeometry.exists_iso_valuesFunctor`.
* `DerivedGeometry.takesToPoint_of_invertible`, `DerivedGeometry.takesToProduct_of_invertible`.
* `DerivedGeometry.isProductPreservingModule_of_invertible`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open FunctorNerve (smallNerve toFunctorNerve ofFunctorNerve functorOfMap mapOfFunctor)

section

variable {A : Type} [Category.{u} A]

/-- The functor of a vertex of maps of nerves is the one of its map. -/
theorem nerveEquiv_toFunctorNerve {D : Type (u + 1)} [Category.{u} D]
    (v : ((ihom (smallNerve.{u} A)).obj (nerve D)) _⦋0⦌) :
    nerveEquiv ((toFunctorNerve A D).app _ v) = functorOfMap (SSet.homOfVertex v) := by
  have h : FunctorNerve.smallNerveMap.{u} (CategoryTheory.Prod.sectR (0 : Fin 1) A) ≫
      FunctorNerve.splitMap A 0 = lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) :=
    CartesianMonoidalCategory.hom_ext _ _
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans (Eq.trans ?_ (FunctorNerve.functorOfMap_comp
    (CategoryTheory.Prod.sectR (0 : Fin 1) A)
    (FunctorNerve.splitMap A 0 ≫ FunctorNerve.simplexMap v)).symm) (congrArg functorOfMap ?_)
  · rfl
  · rw [← Category.assoc, h]
    rfl

/-- An invertible edge of maps of nerves gives an isomorphism of their functors. -/
theorem exists_iso_functorOfMap {D : Type (u + 1)} [Category.{u} D]
    {v w : ((ihom (smallNerve.{u} A)).obj (nerve D)) _⦋0⦌} (e : SSet.Edge v w) (I : e.InvStruct) :
    Nonempty (functorOfMap (SSet.homOfVertex v) ≅ functorOfMap (SSet.homOfVertex w)) := by
  let J := I.map (toFunctorNerve A D)
  rw [← nerveEquiv_toFunctorNerve, ← nerveEquiv_toFunctorNerve]
  exact ⟨{ hom := nerve.homEquiv (e.map (toFunctorNerve A D))
           inv := nerve.homEquiv J.inv
           hom_inv_id := (nerve.homEquiv_comp J.homInvId).trans (nerve.homEquiv_id _)
           inv_hom_id := (nerve.homEquiv_comp J.invHomId).trans (nerve.homEquiv_id _) }⟩

/-- An invertible edge of functors to spaces gives an isomorphism of the functors of values of
an invariant. -/
theorem exists_iso_valuesFunctor {P : Kan.{u} ⥤ Type u} (hP : CoherentNerve.IsConstantOnEdges P)
    {v w : ((ihom (smallNerve.{u} A)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (e : SSet.Edge v w) (I : e.InvStruct) :
    Nonempty (valuesFunctor hP (SSet.homOfVertex v) ≅ valuesFunctor hP (SSet.homOfVertex w)) := by
  have h : ∀ z : ((ihom (smallNerve.{u} A)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌,
      SSet.homOfVertex (((ihom (smallNerve.{u} A)).map (invariantMap hP)).app _ z) =
        SSet.homOfVertex z ≫ invariantMap hP := fun z => by
    rw [SSet.homOfVertex, SSet.homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
      Category.assoc]
  obtain ⟨φ⟩ := exists_iso_functorOfMap (e.map ((ihom (smallNerve.{u} A)).map (invariantMap hP)))
    (I.map ((ihom (smallNerve.{u} A)).map (invariantMap hP)))
  rw [h, h] at φ
  exact ⟨φ⟩

end

section

variable {C : Type} [Category.{u} C]

variable {v w : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}

/-- The values of a functor to spaces are Kan complexes. -/
theorem kanComplex_spaceAt (p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}) (a : C) :
    KanComplex (spaceAt p a) :=
  (kanObj p (op a)).property

/-- Taking an object to a point is invariant under equivalence. -/
theorem takesToPoint_of_invertible (e : SSet.Edge v w) (I : e.InvStruct) {a : C}
    (h : TakesToPoint (SSet.homOfVertex v) a) : TakesToPoint (SSet.homOfVertex w) a := by
  have := kanComplex_spaceAt (SSet.homOfVertex w) a
  have hK : ∀ K : SSet.{u}, Nonempty (Unique (π₀ (sHom K (spaceAt (SSet.homOfVertex w) a)))) :=
    fun K => by
    obtain ⟨φ⟩ := exists_iso_valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) e I
    obtain ⟨hu⟩ := (isProductInvariant_homotopyClassesFunctor K).2.1
      (kanObj (SSet.homOfVertex v) (op a)) h
    exact ⟨@Equiv.unique _ _ hu (φ.app (op a)).toEquiv.symm⟩
  obtain ⟨g, -⟩ := classOf_surjective (𝟙_ SSet.{u}) (hK (𝟙_ SSet.{u})).some.default
  refine ⟨g, nonempty_homotopy_of_classOf_eq ?_, ⟨{ h := fst _ _, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · have := (hK (spaceAt (SSet.homOfVertex w) a)).some
    exact Subsingleton.elim _ _
  · exact toUnit_unique _ _
  · exact toUnit_unique _ _
  · ext _ ⟨⟨_, hx⟩, _⟩; simp at hx

/-- The action of the classes of maps into the values on a morphism. -/
theorem valuesFunctor_map_apply (K : SSet.{u}) (p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u})
    {a b : C} (f : a ⟶ b)
    (x : (valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) p).obj (op b)) :
    (valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) p).map f.op x =
      classMap K (spaceMap p f) x := by
  rw [valuesFunctor_map_op]
  rfl

/-- A pair of maps giving a product is one for an isomorphic functor. -/
theorem bijective_pair_of_iso {A : Type} [Category.{u} A] {F G : A ⥤ Type u} (φ : F ≅ G)
    {a b c : A} (f : c ⟶ a) (g : c ⟶ b)
    (h : Function.Bijective fun x => (F.map f x, F.map g x)) :
    Function.Bijective fun x => (G.map f x, G.map g x) := by
  have hcomm : (fun x => (G.map f x, G.map g x)) =
      ((φ.app a).toEquiv.prodCongr (φ.app b).toEquiv) ∘
        (fun x => (F.map f x, F.map g x)) ∘ (φ.app c).toEquiv.symm := by
    funext x
    obtain ⟨y, rfl⟩ := (φ.app c).toEquiv.surjective x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact Prod.ext (ConcreteCategory.congr_hom (φ.hom.naturality f) y).symm
      (ConcreteCategory.congr_hom (φ.hom.naturality g) y).symm
  rw [hcomm]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- Taking two maps to a product is invariant under equivalence. -/
theorem takesToProduct_of_invertible (e : SSet.Edge v w) (I : e.InvStruct) {a b c : C} {i : a ⟶ c}
    {j : b ⟶ c} (h : TakesToProduct (SSet.homOfVertex v) i j) :
    TakesToProduct (SSet.homOfVertex w) i j := by
  have := kanComplex_spaceAt (SSet.homOfVertex w) a
  have := kanComplex_spaceAt (SSet.homOfVertex w) b
  have := kanComplex_spaceAt (SSet.homOfVertex w) c
  have := HigherCat.kanComplex_tensor (spaceAt (SSet.homOfVertex w) a)
    (spaceAt (SSet.homOfVertex w) b)
  refine isHomotopyEquivalence_of_bijective_classMap fun K => ?_
  obtain ⟨φ⟩ := exists_iso_valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) e I
  have hv : Function.Bijective fun x : (valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K)
      (SSet.homOfVertex v)).obj (op c) =>
      ((valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) (SSet.homOfVertex v)).map i.op x,
        (valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) (SSet.homOfVertex v)).map
          j.op x) := by
    simp only [valuesFunctor_map_apply]
    exact bijective_classesOfProduct K h
  have hw := bijective_pair_of_iso φ i.op j.op hv
  simp only [valuesFunctor_map_apply] at hw
  refine ((bijective_classMap_prod K _ _).of_comp_iff' _).1 ?_
  have key : ∀ x, (fun c => (classMap K (fst _ _) c, classMap K (snd _ _) c))
      (classMap K (lift (spaceMap (SSet.homOfVertex w) i) (spaceMap (SSet.homOfVertex w) j)) x) =
      (classMap K (spaceMap (SSet.homOfVertex w) i) x,
        classMap K (spaceMap (SSet.homOfVertex w) j) x) := fun x => by
    obtain ⟨g, rfl⟩ := classOf_surjective K x
    simp only [classMap_classOf, Category.assoc, lift_fst, lift_snd]
  rw [show (fun c => (classMap K (fst _ _) c, classMap K (snd _ _) c)) ∘
    classMap K (lift (spaceMap (SSet.homOfVertex w) i) (spaceMap (SSet.homOfVertex w) j)) = _ from
      funext key]
  exact hw

end

variable {k : Type u} [CommRing k]

/-- Preservation of finite products by functors on pairs is invariant under equivalence. -/
theorem isProductPreservingModule_of_invertible
    {v w : ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (e : SSet.Edge v w) (I : e.InvStruct) (h : IsProductPreservingModule k (SSet.homOfVertex v)) :
    IsProductPreservingModule k (SSet.homOfVertex w) :=
  ⟨takesToPoint_of_invertible e I h.1, fun P Q => takesToProduct_of_invertible e I (h.2 P Q)⟩

end DerivedGeometry

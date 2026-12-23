import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProducts
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.NerveTensor
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Reflection
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.TwoVector
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Finite sets and matrices

Over a commutative semiring `R`, the free modules of finite rank are the finite sets and the
matrices with entries in `R`. For `R = ℕ` this is the homotopy category of 2-vector spaces.

Let `A` be a quasi-category whose objects are finite sets, by an equivalence `P` from `A` to the
nerve of a category of finite sets. Then `X ↦ R^X` is a functor on the opposite of `A`, and takes
products to tensor products.

## Main definitions

* `ComplementaryLemmas.Spectral.Matrices.finiteFree`: the category of finite sets and matrices.
* `ComplementaryLemmas.Spectral.Matrices.functionsOf`: the functor `X ↦ R^X`.
-/

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial SSet MonObj

noncomputable section

namespace ComplementaryLemmas.Spectral.Matrices

open NerveTensor TwoVector

section Points

variable {A : SSet.{max u v}} {D : Type u} [Category.{v} D] (P : A ⟶ nerve D) (F : D ⥤ Type w)

/-- The points of an object of a quasi-category, for a functor to a category of sets. -/
def points : hoFunctor.obj A ⥤ Type w :=
  (hoFunctor.map P).toFunctor ⋙ ofHo D ⋙ F

/-- The map of points along an edge. -/
theorem points_map {X Y : A _⦋0⦌} (f : Edge X Y) :
    (points P F).map (Truncated.HomotopyCategory.homMk f.toTruncated) =
      F.map (nerve.homEquiv (f.map P)) :=
  congrArg F.map (ofHo_map (f.map P))

variable [PreservesFiniteProducts F] {P} (hP : InfinityCat.IsEquivalence P)

include hP

/-- The points of finite products. -/
theorem preservesFiniteProducts_points : PreservesFiniteProducts (points P F) := by
  have := InfinityCat.isEquivalence_hoFunctor_map hP
  unfold points
  infer_instance

/-- The points of a product are the pairs of points. -/
theorem bijective_of_isProductCone {X Y Z : A _⦋0⦌} {p : Edge Z X} {q : Edge Z Y}
    (h : IsProductCone (BinaryFan.mk (Truncated.HomotopyCategory.homMk p.toTruncated)
      (Truncated.HomotopyCategory.homMk q.toTruncated))) :
    Function.Bijective fun z : F.obj (nerveEquiv (P.app _ Z)) =>
      (F.map (nerve.homEquiv (p.map P)) z, F.map (nerve.homEquiv (q.map P)) z) := by
  have := preservesFiniteProducts_points F hP
  obtain ⟨h⟩ := NerveProducts.nonempty_isLimit_of_isProductCone h
  have h := mapIsLimitOfPreservesOfIsLimit (points P F) _ _ h
  rw [points_map, points_map] at h
  exact (h.conePointUniqueUpToIso (Types.binaryProductLimit _ _)).toEquiv.bijective

/-- A final object has one point. -/
theorem nonempty_unique_of_isProductCone {T : A _⦋0⦌}
    (h : IsProductCone (asEmptyCone (show hoFunctor.obj A from Truncated.HomotopyCategory.mk T))) :
    Nonempty (Unique (F.obj (nerveEquiv (P.app _ T)))) := by
  have := preservesFiniteProducts_points F hP
  obtain ⟨h⟩ := NerveProducts.nonempty_isLimit_of_isProductCone h
  exact ⟨Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj (points P F) _ h)⟩

end Points

variable (R : Type u) [CommSemiring R]

/-- The free modules of finite rank: the category of finite sets and matrices. -/
def finiteFree : ObjectProperty (SemimoduleCat.{u} R) :=
  fun M => Module.Free R M ∧ Module.Finite R M

instance : (finiteFree R).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Free R R), inferInstanceAs (Module.Finite R R)⟩
  prop_tensor M N hM hN :=
    have := hM.1
    have := hM.2
    have := hN.1
    have := hN.2
    ⟨inferInstanceAs (Module.Free R (TensorProduct R M N)),
      inferInstanceAs (Module.Finite R (TensorProduct R M N))⟩

/-- The finite sets and matrices as an ∞-category. -/
def matrices : SSet.{u + 1} := nerve (finiteFree R).FullSubcategory

instance : (matrices R).Quasicategory :=
  inferInstanceAs (nerve (finiteFree R).FullSubcategory).Quasicategory

/-- The homotopy category of finite sets and matrices, as a category of modules. -/
def toModules : hoFunctor.obj (matrices R) ⥤ SemimoduleCat R :=
  ofHo _ ⋙ (finiteFree R).ι

instance : (toModules R).Full :=
  inferInstanceAs (ofHo _ ⋙ (finiteFree R).ι).Full

instance : (toModules R).Faithful :=
  inferInstanceAs (ofHo _ ⋙ (finiteFree R).ι).Faithful

instance : MonoidalCategory (hoFunctor.obj (matrices R)) :=
  monoidalHo (finiteFree R).FullSubcategory

instance : SymmetricCategory (hoFunctor.obj (matrices R)) :=
  symmetricHo (finiteFree R).FullSubcategory

instance : (toModules R).Braided :=
  letI := monoidalHo (finiteFree R).FullSubcategory
  letI := symmetricHo (finiteFree R).FullSubcategory
  letI := braidedOfHo (finiteFree R).FullSubcategory
  inferInstanceAs (ofHo _ ⋙ (finiteFree R).ι).Braided

/-- The functor that takes a finite set `X` to `R^X`, for the objects of a category. -/
def functionsOn {D : Type*} [Category* D] (F : D ⥤ Type u) [∀ d, Finite (F.obj d)] :
    Dᵒᵖ ⥤ (finiteFree R).FullSubcategory where
  obj d := ⟨functions R (F.obj d.unop), inferInstanceAs (Module.Free R (F.obj d.unop → R)),
    inferInstanceAs (Module.Finite R (F.obj d.unop → R))⟩
  map f := ObjectProperty.homMk (TwoVector.pullback (F.map f.unop))

section

variable {A : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D] (P : A ⟶ nerve D) (F : D ⥤ Type u)
  [∀ d, Finite (F.obj d)]

/-- The functor that takes a finite set `X` to `R^X`. -/
def functionsOf : A.op ⟶ matrices R :=
  opFunctor.map P ≫ (nerveOppositeIso D).inv ≫ nerveMap (functionsOn R F)

/-- The object `R^X` of the homotopy category of finite sets and matrices. -/
abbrev value (X : A _⦋0⦌) : hoFunctor.obj (matrices R) :=
  Truncated.HomotopyCategory.mk ((functionsOf R P F).app _ (opObjEquiv.symm X))

/-- The map `R^Y ⟶ R^X` along a map `X ⟶ Y`. -/
abbrev valueMap {X Y : A _⦋0⦌} (f : Edge X Y) : value R P F Y ⟶ value R P F X :=
  Truncated.HomotopyCategory.homMk ((InfinityCat.opEdge f).map (functionsOf R P F)).toTruncated

/-- A functor on the opposite of a category, on the edges of the nerve. -/
theorem homEquiv_opEdge_map {E : Type (u + 1)} [Category.{u} E] (G : Dᵒᵖ ⥤ E) {x y : (nerve D) _⦋0⦌}
    (g : Edge x y) :
    nerve.homEquiv ((InfinityCat.opEdge g).map ((nerveOppositeIso D).inv ≫ nerveMap G)) =
      G.map (nerve.homEquiv g).op := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
  rw [nerve.homEquiv_edgeMk]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The map `R^Y ⟶ R^X` is the pullback of functions. -/
theorem toModules_map_valueMap {X Y : A _⦋0⦌} (f : Edge X Y) :
    (toModules R).map (valueMap R P F f) =
      TwoVector.pullback (F.map (nerve.homEquiv (f.map P))) := by
  refine (congrArg (finiteFree R).ι.map (ofHo_map _)).trans ?_
  exact congrArg (finiteFree R).ι.map (homEquiv_opEdge_map (functionsOn R F) (f.map P))

instance (X : A _⦋0⦌) : MonObj ((toModules R).obj (value R P F X)) :=
  inferInstanceAs (MonObj (functions R (F.obj (nerveEquiv (P.app _ X)))))

instance (X : A _⦋0⦌) : IsCommMonObj ((toModules R).obj (value R P F X)) :=
  inferInstanceAs (IsCommMonObj (functions R (F.obj (nerveEquiv (P.app _ X)))))

/-- The algebra `R^X`. -/
instance (X : A _⦋0⦌) : MonObj (value R P F X) :=
  Reflection.monObj (toModules R) _

instance (X : A _⦋0⦌) : IsCommMonObj (value R P F X) :=
  Reflection.isCommMonObj (toModules R)

variable {R P F}

/-- The map `R^Y ⟶ R^X` is a map of algebras. -/
theorem isMonHom_valueMap {X Y : A _⦋0⦌} (f : Edge X Y) : IsMonHom (valueMap R P F f) :=
  Reflection.isMonHom (toModules R) (by
    rw [toModules_map_valueMap]
    exact inferInstanceAs (IsMonHom (TwoVector.pullback _)))

/-- `R^X` is dual to itself. -/
instance (X : A _⦋0⦌) : ExactPairing (value R P F X) (value R P F X) :=
  letI := Fintype.ofFinite (F.obj (nerveEquiv (P.app _ X)))
  letI := Classical.decEq (F.obj (nerveEquiv (P.app _ X)))
  letI : ExactPairing ((toModules R).obj (value R P F X)) ((toModules R).obj (value R P F X)) :=
    inferInstanceAs (ExactPairing (functions R (F.obj (nerveEquiv (P.app _ X))))
      (functions R (F.obj (nerveEquiv (P.app _ X)))))
  .ofFullyFaithful (toModules R) _ _

/-- A function on `X` as a map from the unit to `R^X`. -/
def ofFunction {X : A _⦋0⦌} (f : F.obj (nerveEquiv (P.app _ X)) → R) : 𝟙_ _ ⟶ value R P F X :=
  Reflection.ofUnit (toModules R) (TwoVector.ofFunction f)

/-- The maps from the unit to `R^X` are the functions on `X`. -/
theorem ofFunction_bijective {X : A _⦋0⦌} :
    Function.Bijective (ofFunction (R := R) (P := P) (F := F) (X := X)) :=
  (Reflection.ofUnit_bijective (toModules R)).comp
    ⟨TwoVector.ofFunction_injective, TwoVector.ofFunction_surjective⟩

/-- The constant function `1` is the unit of `R^X`. -/
theorem ofFunction_one {X : A _⦋0⦌} : ofFunction (1 : F.obj (nerveEquiv (P.app _ X)) → R) = η :=
  (congrArg (Reflection.ofUnit (toModules R)) TwoVector.ofFunction_one).trans
    (Reflection.ofUnit_one (toModules R))

/-- The product of functions is the product of `R^X`. -/
theorem ofFunction_mul {X : A _⦋0⦌} (f g : F.obj (nerveEquiv (P.app _ X)) → R) :
    ofFunction (f * g) = (λ_ _).inv ≫ (ofFunction f ⊗ₘ ofFunction g) ≫ μ :=
  (congrArg (Reflection.ofUnit (toModules R)) (TwoVector.ofFunction_mul f g)).trans
    (Reflection.ofUnit_mul (toModules R) _ _)

/-- Composites of functions are composites with `R^Y ⟶ R^X`. -/
theorem ofFunction_comp {X Y : A _⦋0⦌} (f : Edge X Y) (g : F.obj (nerveEquiv (P.app _ Y)) → R) :
    ofFunction (g ∘ F.map (nerve.homEquiv (f.map P))) = ofFunction g ≫ valueMap R P F f := by
  refine Eq.trans ?_ (Reflection.ofUnit_comp (toModules R) _ _)
  rw [toModules_map_valueMap]
  exact congrArg (Reflection.ofUnit (toModules R)) (TwoVector.ofFunction_comp _ g)

variable [PreservesFiniteProducts F] (hP : InfinityCat.IsEquivalence P)

include hP

/-- `R^(X × Y)` is the tensor product of `R^X` and `R^Y`. -/
theorem isIso_exterior {X Y Z : A _⦋0⦌} {p : Edge Z X} {q : Edge Z Y}
    (h : IsProductCone (BinaryFan.mk (Truncated.HomotopyCategory.homMk p.toTruncated)
      (Truncated.HomotopyCategory.homMk q.toTruncated))) :
    IsIso ((valueMap R P F p ⊗ₘ valueMap R P F q) ≫ μ) :=
  Reflection.isIso_exterior (toModules R) (by
    rw [toModules_map_valueMap, toModules_map_valueMap]
    exact TwoVector.isIso_exterior (bijective_of_isProductCone F hP h))

/-- For a set `T` with one element `R^T` is the unit. -/
theorem isIso_one {T : A _⦋0⦌}
    (h : IsProductCone (asEmptyCone (show hoFunctor.obj A from Truncated.HomotopyCategory.mk T))) :
    IsIso η[value R P F T] :=
  Reflection.isIso_one (toModules R) (by
    have := (nonempty_unique_of_isProductCone F hP h).some
    exact TwoVector.isIso_one (R := R) (X := F.obj (nerveEquiv (P.app _ T))))

end

end ComplementaryLemmas.Spectral.Matrices

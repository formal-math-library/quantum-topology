import Canon.InfinityCat.Models.TypeProductsFibre
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Types with the cartesian product form a symmetric monoidal ∞-category

The nerve of the category of finite families of types with the morphisms of the cartesian
product, with its map to the nerve of pointed finite sets, is a symmetric monoidal ∞-category:
the functor associated to the edge `ρ^i` out of `⟨n⟩` takes the member of index `i` of a family
of `n` types, and the product of these functors is the isomorphism between the nerve of the
category of `n`-tuples of types and the `n`-fold product of the nerve of the category of types.
The functor associated to the edge that folds `⟨n⟩` onto `⟨1⟩` is the product of the members.

## Main definitions and results

* `InfinityCat.TypeProd.evalHom i X`: the morphism from a family `X` of `n` types to the family
  with the one member `X i`, over the pointed map `ρ^i`; its edge is coCartesian
  (`InfinityCat.TypeProd.isCoCartesianEdge_evalHom`).
* `InfinityCat.TypeProd.isAssociatedFunctor_rho`: taking the member of index `i` is a functor
  associated to the edge `ρ^i`.
* `InfinityCat.TypeProd.isSymmetricMonoidal_proj`: the nerve of finite families of types with
  the morphisms of the cartesian product is a symmetric monoidal ∞-category.
* `InfinityCat.TypeProd.foldHom X`: the morphism from a family `X` of `n` types to the family
  with the one member `∀ i, X i`, the product of the family, over the fold map; its edge is
  coCartesian (`InfinityCat.TypeProd.isCoCartesianEdge_foldHom`).
* `InfinityCat.TypeProd.isCoCartesianEdge_prodHom`: the tensor product of two types is the type
  of pairs.
* `InfinityCat.TypeProd.isCoCartesianEdge_unitHom`: the unit object is the one-point type.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeProd

/-- The morphism from a family of `n` types to the one-member family of its member of index
`i`, over the pointed map `ρ^i`: the product over the fibre has the one factor `X i`. -/
def evalHom {n : ℕ} (i : Fin n) (X : Fin n → Type) :
    (fam n).obj X ⟶ single.obj (X i) :=
  ⟨FinPtd.rho.{1} n i, fun j x =>
    x i ((if_pos rfl).trans (congrArg some (Subsingleton.elim (0 : Fin 1) j)))⟩

/-- The map of the morphism to the member of index `i` is a bijection from the product over
the fibre, which has one factor. -/
theorem bijective_evalHom_map {n : ℕ} (i : Fin n) (X : Fin n → Type) (j : Fin 1) :
    Function.Bijective ((evalHom i X).map j) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hk : ∀ k : Fin n, FinPtd.rho.{1} n i k = some (0 : Fin 1) → k = i := by
    intro k hk
    by_contra hne
    rw [FinPtd.rho, if_neg hne] at hk
    exact absurd hk (by simp)
  refine ⟨fun x y h => ?_, fun a => ⟨fun k hk' => (hk k hk') ▸ a, rfl⟩⟩
  funext k hk'
  obtain rfl := hk k hk'
  exact h

/-- The edge of the morphism to the member of index `i` is coCartesian. -/
theorem isCoCartesianEdge_evalHom {n : ℕ} (i : Fin n) (X : Fin n → Type) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (evalHom i X)) :=
  isCoCartesianEdge_of_bijective _ (bijective_evalHom_map i X)

/-- The morphisms from the families of `n` types to their members of index `i` form a natural
transformation. -/
def evalTransformation (n : ℕ) (i : Fin n) :
    fam n ⟶ Pi.eval (fun _ : Fin n => Type) i ⋙ single where
  app X := evalHom i X
  naturality X Y f := by
    refine hom_ext (funext fun j => ?_) fun j x => ?_
    · change (some j).bind (FinPtd.rho.{1} n i) = (FinPtd.rho.{1} n i j).bind some
      exact (Option.bind_fun_some _).symm
    · rfl

/-- The natural transformation to the members of index `i` lies over the pointed map
`ρ^i`. -/
theorem transformationFunctor_evalTransformation_comp_index (n : ℕ) (i : Fin n) :
    transformationFunctor (evalTransformation n i) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → Type) ⋙
        ComposableArrows.mk₁ (FinPtd.rho.{1} n i) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.rho.{1} n i a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Taking the member of index `i` of a family of `n` types is a functor associated to the
edge `ρ^i`, under the identifications of the fibre over `⟨n⟩` with the nerve of `n`-tuples of
types and of the underlying ∞-category with the nerve of types. -/
theorem isAssociatedFunctor_rho (n : ℕ) (i : Fin n) :
    IsAssociatedFunctor proj (NFin.rho n i)
      ((fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => Type) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_evalTransformation_comp_index n i)
    (fun X => isCoCartesianEdge_evalHom i X)

/-- The nerve of the category of finite families of types with the morphisms of the cartesian
product, with its map to the nerve of pointed finite sets, is a symmetric monoidal ∞-category:
the types with the cartesian product as tensor product. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫
      underlyingIso.hom, fun i => isAssociatedFunctor_rho n i, ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => Type) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => Type) i)) ≫
            Limits.Pi.map (fun _ : Fin n => underlyingIso.hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    rw [h2]
    have : InnerFibration proj := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

/-- The morphism from a family of `n` types to the one-member family of its product, over the
pointed map that folds `⟨n⟩` onto `⟨1⟩`: the product over the fibre is the whole product. -/
def foldHom {n : ℕ} (X : Fin n → Type) : (fam n).obj X ⟶ single.obj (∀ i, X i) :=
  ⟨FinPtd.fold.{1} n, fun j x i => x i (congrArg some (Subsingleton.elim (0 : Fin 1) j))⟩

/-- The edge of the morphism to the product of a family is coCartesian: the tensor product of
`n` types is their cartesian product. -/
theorem isCoCartesianEdge_foldHom {n : ℕ} (X : Fin n → Type) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (foldHom X)) := by
  refine isCoCartesianEdge_of_bijective _ fun (j : Fin 1) => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨fun x y h => funext fun i => funext fun _ => congrFun h i,
    fun a => ⟨fun i _ => a i, rfl⟩⟩

/-- The morphism from a family `X` of two types to the one-member family of the type of pairs
`X 0 × X 1`, over the pointed map that folds `⟨2⟩` onto `⟨1⟩`. -/
def prodHom (X : Fin 2 → Type) : (fam 2).obj X ⟶ single.obj (X 0 × X 1) :=
  ⟨FinPtd.fold.{1} 2, fun j (x : ∀ i : Fin 2, FinPtd.fold.{1} 2 i = some j → X i) =>
    (x 0 (congrArg some (Subsingleton.elim (0 : Fin 1) j)),
      x 1 (congrArg some (Subsingleton.elim (0 : Fin 1) j)))⟩

/-- The edge of the morphism from a family of two types to their type of pairs is coCartesian:
the tensor product of two types is their cartesian product. -/
theorem isCoCartesianEdge_prodHom (X : Fin 2 → Type) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (prodHom X)) := by
  refine isCoCartesianEdge_of_bijective _ fun (j : Fin 1) => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨?_, fun a => ⟨fun i _ => match i with
    | ⟨0, _⟩ => a.1
    | ⟨1, _⟩ => a.2, rfl⟩⟩
  intro (x : ∀ i : Fin 2, FinPtd.fold.{1} 2 i = some 0 → X i)
    (y : ∀ i : Fin 2, FinPtd.fold.{1} 2 i = some 0 → X i) h
  funext i hi
  have h0 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h0 i with rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The morphism from the empty family of types to the one-member family of the type with one
element, over the pointed map from `⟨0⟩` to `⟨1⟩`. -/
def unitHom : (fam 0).obj (fun i => i.elim0) ⟶ single.obj PUnit :=
  ⟨fun i => i.elim0, fun _ _ => PUnit.unit⟩

/-- The edge of the morphism from the empty family to the type with one element is coCartesian:
the unit object of the cartesian product is the one-point type. -/
theorem isCoCartesianEdge_unitHom :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ unitHom) :=
  isCoCartesianEdge_of_bijective _ fun _ =>
    ⟨fun _ _ _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, rfl⟩⟩

end TypeProd

end InfinityCat

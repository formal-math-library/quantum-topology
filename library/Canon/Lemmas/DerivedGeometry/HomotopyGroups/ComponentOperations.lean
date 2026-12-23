import Canon.Lemmas.DerivedGeometry.HomotopyGroups.GroupMaps

/-!
# The operations on the components of an animated algebra

The algebra of components of an animated algebra is the set of components of its space at one
variable. Its tuples are the components of the spaces at several variables, and the polynomials act
on them through their maps of spaces.

## Main results

* `DerivedGeometry.AlgebraPresheaf.aeval_eq_operation`: the values of polynomials in the algebra of
  a presheaf.
* `DerivedGeometry.animatedAlgebras.exists_piZeroChain_equiv`: the operations on the components.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat FurtherNotions

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- In the algebra of a product-preserving presheaf a polynomial has the value that it operates
by. -/
theorem AlgebraPresheaf.aeval_eq_operation (F : (IsProductPreserving k).FullSubcategory) {n : ℕ}
    (a : Fin n → Carrier F) (p : MvPolynomial (Fin n) k) : MvPolynomial.aeval a p = eval F p a :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := MvPolynomial.aeval a) (g :=
    { toFun := fun p => eval F p a
      map_one' := eval_one F a
      map_mul' := eval_mul F a
      map_zero' := eval_zero F a
      map_add' := eval_add F a
      commutes' := eval_C F a }) fun i => (MvPolynomial.aeval_X a i).trans (eval_X F a i).symm) p

variable {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)

/-- **The algebras `π₀` along a simplex are the sets of components of the spaces at one variable,
with the polynomials as operations.** Each polynomial in `n` variables gives a map from the space at
`n` variables to that at one variable. The maps of the variables identify the components of the
space at `n` variables with the `n`-tuples of elements of `π₀`. On the components the map of a
polynomial takes a tuple to the value of the polynomial. The maps of the algebras are those that the
maps of the spaces at one variable induce on the components. -/
theorem animatedAlgebras.exists_piZeroChain_equiv :
    ∃ e : ∀ i, π₀ (lineValue σ i) ≃ (piZeroChain σ).obj i,
      (∀ (i : Fin (m.unop.len + 1)) (n : ℕ), ∃ f : MvPolynomial (Fin n) k →
          ((kanObj (simplexValues σ) (i, op (⟨n⟩ : PolynomialAlgebraCat k))).obj ⟶ lineValue σ i),
        (∀ p, f p ≍ SSet.infinityCategoryOfSpaces.edgeMap ((simplexValues σ).app (op ⦋1⦌)
          (nerve.edgeMk
            (AsSmall.up.map (Prod.mkHom (𝟙 i) (AlgebraPresheaf.element p).op))).edge)) ∧
        (Function.Bijective fun c j => e i (mapπ₀ (f (.X j)) c)) ∧
        ∀ p c, e i (mapπ₀ (f p) c) =
          MvPolynomial.aeval (fun j => e i (mapπ₀ (f (.X j)) c)) p) ∧
      ∀ (i j : Fin (m.unop.len + 1)) (h : i ≤ j), ∃ g : lineValue σ i ⟶ lineValue σ j,
        g ≍ SSet.infinityCategoryOfSpaces.edgeMap (lineEdge σ h) ∧
        ∀ c, ((piZeroChain σ).map (homOfLE h)).hom (e i c) = e j (mapπ₀ g c) := by
  refine ⟨fun i => Equiv.refl _, fun i n => ?_, fun i j h => ?_⟩
  · choose f hf he using fun p : MvPolynomial (Fin n) k => exists_kanHom (simplexValues σ)
      (Prod.mkHom (𝟙 i) (AlgebraPresheaf.element p).op)
    let F := (modelChain isProductInvariant_componentsFunctor σ).obj i
    have h : ∀ p (c : F.obj.obj (op ⟨n⟩)), F.obj.map (AlgebraPresheaf.element p).op c =
        mapπ₀ (f p).hom c := fun p c =>
      congrArg (fun φ => φ c) (hf p componentsFunctor isProductInvariant_componentsFunctor.constant)
    have hc : (fun (c : F.obj.obj (op ⟨n⟩)) j => mapπ₀ (f (.X j)).hom c) =
        AlgebraPresheaf.coords F n := funext fun c => funext fun j => (h (.X j) c).symm
    refine ⟨fun p => (f p).hom, he, ?_, fun p c => ?_⟩
    · exact hc ▸ AlgebraPresheaf.coords_bijective F n
    · refine (h p c).symm.trans (.trans ?_ (AlgebraPresheaf.aeval_eq_operation F _ p).symm)
      exact congrArg (F.obj.map (AlgebraPresheaf.element p).op)
        ((AlgebraPresheaf.coords_bijective F n).1
          ((congrFun hc c).symm.trans (AlgebraPresheaf.coords_combine F _).symm))
  · obtain ⟨g, hg, he⟩ := exists_kanHom (simplexValues σ) (lineIndex (k := k) h)
    exact ⟨g.hom, he, fun c =>
      congrArg (fun φ => φ c) (hg _ isProductInvariant_componentsFunctor.constant)⟩

end DerivedGeometry

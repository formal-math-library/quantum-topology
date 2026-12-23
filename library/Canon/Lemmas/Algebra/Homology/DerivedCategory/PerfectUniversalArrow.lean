import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.CategoryTheory.Triangulated.PerfectCorepresentation
import Canon.Lemmas.RingTheory.Filtered.ExtTop

/-!
# Universal arrows out of compact objects to functors on modules

Let `R` be a ring whose opposite is noetherian of finite global dimension and let `G` be an exact
functor on the derived category of `R`-modules that preserves coproducts. A compact object `X`
whose groups `Hom(X, G(R⟦n⟧))` are finitely generated under the right action of `R` and vanish
outside finitely many degrees has a universal arrow to the image of a perfect complex: the partial
left adjoint of `G` is defined at `X` and takes it to a compact object.

## Main results

* `DerivedCategory.scalarEquiv`: the endomorphisms of the free module of rank one.
* `DerivedCategory.exists_perfect_universal`: the universal arrow.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated

universe u

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

variable (R) in
/-- The free module of rank one in degree zero. -/
abbrev freeObject : DerivedCategory (ModuleCat.{u} R) :=
  (singleFunctor _ 0).obj (ModuleCat.of R R)

variable (R) in
/-- The endomorphisms of the free module in the derived category are the right multiplications. -/
def scalarEquiv : Rᵐᵒᵖ ≃+* End (freeObject R) :=
  RingEquiv.ofBijective
    ({ toFun := fun a => (singleFunctor _ 0).map (FilteredAlgebra.rightScalar a)
       map_one' := by
         rw [FilteredAlgebra.rightScalar_one, CategoryTheory.Functor.map_id]
         rfl
       map_mul' := fun a b => by
         rw [FilteredAlgebra.rightScalar_mul, CategoryTheory.Functor.map_comp]
         rfl
       map_zero' := by rw [FilteredAlgebra.rightScalar_zero, CategoryTheory.Functor.map_zero]
       map_add' := fun a b => by
         rw [FilteredAlgebra.rightScalar_add, CategoryTheory.Functor.map_add] } :
        Rᵐᵒᵖ →+* End (freeObject R))
    ⟨fun a b hab => MulOpposite.unop_injective (by
        have h : FilteredAlgebra.rightScalar a = FilteredAlgebra.rightScalar b :=
          (singleFunctor _ 0).map_injective hab
        simpa [FilteredAlgebra.rightScalar] using
          LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)),
      fun f => by
        obtain ⟨g, rfl⟩ := (singleFunctor (ModuleCat.{u} R) 0).map_surjective f
        refine ⟨MulOpposite.op (g.hom (1 : R)), congrArg (singleFunctor _ 0).map ?_⟩
        exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp [FilteredAlgebra.rightScalar]))⟩

/-- The free module has no maps to other translates of a module in degree zero. -/
theorem free_shift_hom_single_eq_zero {M : ModuleCat.{u} R} {a b : ℤ} (hab : a ≠ b)
    (f : (freeObject R)⟦a⟧ ⟶ ((singleFunctor _ 0).obj M)⟦b⟧) : f = 0 := by
  let U := freeObject R
  let N := (singleFunctor (ModuleCat.{u} R) 0).obj M
  suffices h : ∀ (d : ℤ), d ≠ 0 → ∀ g : U ⟶ N⟦d⟧, g = 0 by
    let e := (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) (b - a) a b (by omega)).app N
    obtain ⟨g, hg⟩ := (shiftFunctor _ a).map_surjective (f ≫ e.hom)
    rw [← cancel_mono e.hom, zero_comp, ← hg, h (b - a) (by omega) g,
      CategoryTheory.Functor.map_zero]
  intro d hd g
  refine (existsUnique_map_homologyFunctor _).unique rfl ?_
  have hz : IsZero ((homologyFunctor (ModuleCat.{u} R) 0).obj (N⟦d⟧)) := by
    refine IsZero.of_iso ?_ (((homologyFunctor (ModuleCat.{u} R) 0).shiftIso d 0 d
      (add_zero d)).app N)
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact isZero_of_isGE N 0 d hlt
    · exact isZero_of_isLE N 0 d hgt
  exact hz.eq_of_tgt _ _

/-- The free module has no maps to its other translates. -/
theorem free_shift_hom_eq_zero {a b : ℤ} (hab : a ≠ b)
    (f : (freeObject R)⟦a⟧ ⟶ (freeObject R)⟦b⟧) : f = 0 :=
  free_shift_hom_single_eq_zero hab f

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{u} C]
  (G : DerivedCategory (ModuleCat.{u} R) ⥤ C) [G.CommShift ℤ] [G.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]

/-- **A universal arrow to the image of a perfect complex.** -/
theorem exists_perfect_universal [IsNoetherianRing Rᵐᵒᵖ] {N : ℕ}
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M],
      HasProjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ M) N)
    {X : C} (hX : CompactThick.factorsFiniteSums.{u} C X)
    (hfin : ∀ n : ℤ, ∃ (p : ℕ) (y : Fin p → (X ⟶ G.obj ((freeObject R)⟦n⟧))),
      ∀ x, ∃ r : Fin p → R, x = ∑ i, y i ≫ G.map
        ((shiftFunctor _ n).map ((singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (MulOpposite.op (r i))))))
    (a b : ℤ) (hlow : ∀ n < a, ∀ x : X ⟶ G.obj ((freeObject R)⟦n⟧), x = 0)
    (hhigh : ∀ n, b < n → ∀ x : X ⟶ G.obj ((freeObject R)⟦n⟧), x = 0) :
    ∃ (A : DerivedCategory (ModuleCat.{u} R)) (η : X ⟶ G.obj A),
      (∀ Y, Function.Bijective fun φ : A ⟶ Y => η ≫ G.map φ) ∧
      CompactThick.factorsFiniteSums.{u} _ A ∧
      ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) [P.IsTriangulated]
        [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts], P (freeObject R) → P A := by
  have := IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
    (C := DerivedCategory (ModuleCat.{u} R))
  obtain ⟨A, η, hη, hA⟩ := PerfectCorepresentation.exists_universalAt G (scalarEquiv R)
    (fun a b hab => free_shift_hom_eq_zero hab) hR (fun n => by
      obtain ⟨p, y, hy⟩ := hfin n
      refine ⟨p, y, fun x => ?_⟩
      obtain ⟨r, hr⟩ := hy x
      exact ⟨fun i => MulOpposite.op (r i), by exact hr⟩) a b hlow hhigh
  let compact := CompactThick.factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
  have : compact.IsStableUnderRetracts := ⟨fun h hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (h.r ≫ f)
    exact ⟨s, by rw [← cancel_epi h.r, ← assoc, hs]⟩⟩
  have hAc : compact A := hA compact factorsFiniteSums_free
  refine ⟨A, η, fun Y => G.bijective_comp_map_of_universalAt η ?_, hAc, hA⟩
  have := G.prop_universalAt_sigma η hX hAc
  exact CompactLocalizing.prop_of_compact_generators (G.universalAt η)
    (fun _ : PUnit.{u + 1} => freeObject R) (fun _ n => finitelySupported_free_shift n)
    (fun _ => hη) (fun Z h => isZero_of_free_shift (h PUnit.unit)) Y

end DerivedCategory

end

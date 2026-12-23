import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits
import Canon.FurtherNotions.IntervalBar

/-!
# The two-sided bar construction exists and is unique

The families `(M, A, …, A, N)` of two modules over one algebra in a symmetric monoidal ∞-category
can be tensored, naturally in the simplicial direction, so the two-sided bar construction exists.
It is unique up to equivalence.

## Main results

* `ComparisonTheorems.IntervalModules.isIso_simplexMap`: the two nerves of the opposite of the simplex
  category are isomorphic.
* `ComparisonTheorems.IntervalModules.exists_isBarConstruction`
* `ComparisonTheorems.IntervalModules.IsBarConstruction.areNaturallyEquivalent`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial InfinityCat
  ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

/-- The simplex category with lifted morphisms, from that with lifted objects only. -/
def toSmallSimplex : (DeltaN.{u} 1)ᵒᵖ ⥤ AsSmall.{u} SimplexCategoryᵒᵖ where
  obj I := AsSmall.up.obj (op (I.unop.shape 0))
  map f := AsSmall.up.map (f.unop 0).op

/-- The simplex category with lifted objects only, from that with lifted morphisms. -/
def ofSmallSimplex : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ where
  obj I := op (DeltaN.of fun _ => (AsSmall.down.obj I).unop)
  map f := Quiver.Hom.op (X := DeltaN.of _) (Y := DeltaN.of _) fun _ => (AsSmall.down.map f).unop

/-- The two functors between the small copies of the simplex category are inverse to each other. -/
theorem toSmallSimplex_comp_ofSmallSimplex : toSmallSimplex.{u} ⋙ ofSmallSimplex = 𝟭 _ := by
  have key : ∀ X : (DeltaN.{u} 1)ᵒᵖ, ∃ a, X = op (DeltaN.of fun _ => a) := fun X =>
    ⟨X.unop.shape 0, congrArg (fun I => op (DeltaN.of I))
      (funext fun k => congrArg X.unop.shape (Subsingleton.elim k 0))⟩
  refine CategoryTheory.Functor.hext (fun X => (key X).elim fun a h => by subst h; rfl)
    fun X Y f => ?_
  obtain ⟨a, rfl⟩ := key X
  obtain ⟨b, rfl⟩ := key Y
  exact heq_of_eq (Quiver.Hom.unop_inj (funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    rfl))

/-- The two nerves of the opposite of the simplex category are isomorphic. -/
instance isIso_simplexMap : IsIso simplexMap.{u} :=
  ⟨{ app := fun _ => ↾fun X => (ofSmallSimplex.mapComposableArrows _).obj X },
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun X => congrArg
      (fun F => (show ComposableArrows (DeltaN.{u} 1)ᵒᵖ d.unop.len from X) ⋙ F)
      toSmallSimplex_comp_ofSmallSimplex, rfl⟩

/-- Homotopies of maps to `{*, 1}` that send only the base point to the base point are equal if
their starts and their ends are. -/
theorem foldHomotopy_ext {K : SSet.{u}} {H H' : K ⊗ Δ[1] ⟶ NFin.{u}} (h₀ : ι₀ ≫ H = ι₀ ≫ H')
    (h₁ : ι₁ ≫ H = ι₁ ≫ H')
    (h : ∀ k, ∃ n, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) = (NFin.fold n).edge)
    (h' : ∀ k, ∃ n, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H') = (NFin.fold n).edge) :
    H = H' := by
  have : NFin.{u}.IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  refine cylinder_hom_ext h₀ h₁ fun k => ?_
  rw [← component_eq_app_σ, ← component_eq_app_σ]
  obtain ⟨n, hn⟩ := h k
  obtain ⟨n', hn'⟩ := h' k
  have key := (δ_one_component H k).trans ((congrArg (fun F => F.app _ k) h₀).trans
    (δ_one_component H' k).symm)
  rw [hn, hn'] at key
  obtain rfl : n = n' := congrArg (fun x : NFin.{u} _⦋0⦌ => x.left.card)
    ((NFin.fold n).src_eq.symm.trans (key.trans (NFin.fold n').src_eq))
  rw [hn, hn']

/-- The maps of pointed finite sets that tensor the members of the families `(M, A, …, A, N)`. -/
def barFold : toSmallSimplex.{u} ⋙ barFunctor ⋙ AssocRL.Operators.forget ⟶
    (Functor.const _).obj (FinPtd.of 1) where
  app _ := FinPtd.fold _

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {E : assocRL.{u}.1 ⟶ V}

/-- **The two-sided bar construction exists.** -/
theorem exists_isBarConstruction (hq : InfinityCat.IsSymmetricMonoidal q)
    (hE : IsOperadMap assocRL.2 q E) : ∃ S, IsBarConstruction q E S := by
  obtain ⟨G, hGq, hG₀, hG⟩ := hq.isCoCartesianFibration.exists_coCartesian_homotopy
    (simplexMap ≫ barFamilies ≫ E) (nerveHomotopy barFold) ((ι₀_nerveHomotopy barFold).trans
      (congrArg (fun F => simplexMap ≫ barFamilies ≫ F) hE.1).symm)
  have h₁ : (ι₁ ≫ G) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hGq]
    exact (ι₁_nerveHomotopy barFold).trans (nerveMap_const _)
  refine ⟨inv simplexMap ≫ Subcomplex.lift (ι₁ ≫ G) (range_le_fibre q _ _ h₁), hq, hE,
    inv simplexMap ▷ Δ[1] ≫ G, ?_, ?_, fun I => ?_⟩
  · rw [ι₀_comp_assoc, hG₀, IsIso.inv_hom_id_assoc]
  · rw [ι₁_comp_assoc, Category.assoc, Subcomplex.lift_ι]
  · rw [HoCat.component_whiskerRight]
    obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective ((inv simplexMap).app _ I)
    rw [← hX]
    refine ⟨hG _, (X.unop.shape 0).len + 2, ?_⟩
    refine (component_comp G q (nerveEquiv.symm X)).symm.trans ?_
    rw [hGq]
    exact component_nerveHomotopy barFold X

/-- **The two-sided bar construction is unique**: algebras with equivalent families
`(M, A, …, A, N)` have equivalent bar constructions. -/
theorem IsBarConstruction.areNaturallyEquivalent {E' : assocRL.{u}.1 ⟶ V}
    {S S' : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})}
    (h : IsBarConstruction q E S) (h' : IsBarConstruction q E' S')
    (e : AreNaturallyEquivalentOver q (barFamilies ≫ E) (barFamilies ≫ E')) :
    AreNaturallyEquivalent S S' := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨hq, hE, G, h₀, h₁, hG⟩ := h
  obtain ⟨-, hE', G', h₀', h₁', hG'⟩ := h'
  refine SatakeTheory.areNaturallyEquivalent_of_fibre ?_
  rw [← h₁, ← h₁']
  refine hq.isCoCartesianFibration.areNaturallyEquivalentOver_ends G G' (foldHomotopy_ext ?_ ?_
    (fun k => (hG k).2) fun k => (hG' k).2) (fun k => (hG k).1) (fun k => (hG' k).1) ?_
  · rw [reassoc_of% h₀, reassoc_of% h₀', hE.1, hE'.1]
  · rw [reassoc_of% h₁, reassoc_of% h₁', fibre_ι_comp, comp_const, comp_const]
  · rw [h₀, h₀']
    exact e

end ComparisonTheorems.IntervalModules

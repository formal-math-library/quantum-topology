/-
Pushing basics along identities.
-/
import Canon.Lemmas.ChainFactorization.RestrictStructure
import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# Pushing basics along identities

A strict cocone on the vertex of a singular manifold with identities as legs moves no basic over
it, so that the structure restricted along it is the structure itself.

## Main results

* `ChainFactorization.pushBasics_vertex_eq_id`, `ChainFactorization.pushBasics_comp_heq`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology
open CoherentNerve InfinityCat SimplicialCategory

noncomputable section

namespace ChainFactorization

/-- A capping by an identity at the top leaves a value, if the values between two vertices at
the top are identities. -/
theorem sigma_capApp_eq_self {C : Type*} [Category.{0} C] [SimplicialCategory C] {X x y : C}
    {d : SimplexCategoryᵒᵖ} (ε ε' : Fin 2) (hle : ε ≤ ε') (g : ε' = 1 → (y ⟶ X))
    (w : (sHom x y).obj d) (hg : ∀ h, (⟨y, g h⟩ : Σ A : C, A ⟶ X) = ⟨X, 𝟙 X⟩)
    (hw : ε = 1 → (⟨x, y, w⟩ : Σ A B : C, (sHom A B).obj d) = ⟨X, X, sId X d⟩) :
    (⟨_, _, capApp ε ε' hle g w⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, y, w⟩ := by
  fin_cases ε <;> fin_cases ε'
  · rfl
  · obtain rfl : y = X := congrArg Sigma.fst (hg rfl)
    have h : g rfl = 𝟙 y := eq_of_heq (Sigma.mk.inj (hg rfl)).2
    show (⟨x, y, sComp w (constSimplex (g rfl) d)⟩ : Σ A B : C, (sHom A B).obj d) = _
    rw [h, constSimplex_id, sComp_id]
  · exact absurd hle (by decide)
  · exact (hw rfl).symm

/-- Along a strict cocone on a vertex whose legs are identities nothing moves. -/
theorem pushBasics_vertex_eq_id {X : SnglrInfty}
    (c : StrictCocone (yonedaEquiv.symm (snglrNerve.vertex X) : (Δ[0] : SSet.{1}) ⟶ snglrNerve) X)
    (hc : ∀ d x i, (⟨_, c.leg d x i⟩ : Σ A : SnglrInfty, A ⟶ X) = ⟨X, 𝟙 X⟩) :
    pushBasics c = 𝟙 _ := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨⟨b, a, H⟩, h₀, h₁⟩ := z
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  show (topCocone c h₁).nerveMap = H
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w =>
    sigma_capApp_eq_self _ _ _ _ _ (fun hj => (sigma_eqToHom_comp _ _).trans (hc _ _ _))
      fun hi => (cylinder_top h₁ x i j w hi).trans ?_
  let k := a.app d x.1
  show (⟨((SimplicialNerve SnglrInfty).map (stdSimplex.objEquiv k).op (snglrNerve.vertex X)).obj _,
    _, _⟩ : Σ A B : SnglrInfty, (sHom A B).obj d') = _
  rw [eq_vertexOf (snglrNerve.vertex X)]
  exact vertexOf_sigma X _ _ (Chains.push (stdSimplex.objEquiv k).toOrderHom.uliftMap w)

/-- A structure on `X` pushed along identities of a simplex that is the vertex of `X` is the
structure itself. -/
theorem pushBasics_comp_heq {X : SnglrInfty} {σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve}
    (e : σ = yonedaEquiv.symm (snglrNerve.vertex X)) (c : StrictCocone σ X)
    (hc : ∀ d x i, (⟨_, c.leg d x i⟩ : Σ A : SnglrInfty, A ⟶ X) = ⟨X, 𝟙 X⟩) {B : SSet.{1}}
    (g : BManifold.basicsOver (yonedaEquiv.symm (snglrNerve.vertex X)) ⟶ B) :
    HEq (pushBasics c ≫ g) g := by
  subst e
  rw [pushBasics_vertex_eq_id c hc, Category.id_comp]

end ChainFactorization

end

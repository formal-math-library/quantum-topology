import Canon.Bridge.Proofs.InfinityCat.CoherentColimit.Criterion
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOverColimit
import Canon.Lemmas.InfinityCat.SliceFamily

/-!
# Cocones under a point of a coherent nerve

For a strict cocone of identities on the point, the maps out of its apex are, up to weak
equivalence, the cocones with their targets as vertices.

## Main results

* `CoherentNerve.StrictCocone.isWeakEquivalence_postcompFibre_point`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet Limits
  InfinityCat InfinityCat.KanExtensions
open CartesianMonoidalCategory (fst snd lift)

namespace CoherentNerve.StrictCocone

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {p : SSet.uliftFunctor.{u, v}.obj (Δ[0] : SSet.{v}) ⟶ SimplicialNerve C} {a : C}

/-- The point in two universes. -/
noncomputable def pointIso :
    SSet.uliftFunctor.{u, v}.obj (Δ[0] : SSet.{v}) ≅ (Δ[0] : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun z => stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down)
      invFun := fun z => ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- The maps out of the apex of a strict cocone of identities on the point are its cocones. -/
theorem isWeakEquivalence_postcompFibre_point (U : StrictCocone p a)
    (hp : p = SSet.const (vertexOf a))
    (hU : ∀ (e : SimplexCategoryᵒᵖ) (σ : (Δ[0] : SSet.{v}).obj e)
      (j : ULift.{v} (Fin (e.unop.len + 1))) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d),
      (⟨_, U.app σ j s⟩ : Σ x : C, (sHom x a).obj d) = ⟨a, sId a d⟩) (b : C) :
    HigherCat.IsWeakEquivalence (U.postcompFibre b) := by
  obtain ⟨g, k, ν, h₀, h₁, hν, rfl, hk, hkw⟩ := exists_sliceUnit (P := a) b
  have h : pointIso.hom ≫ (SSet.const (vertexOf a) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
      = p := (comp_const _ _).trans hp.symm
  have := sliceOver.isIso_restrict (π := (SSet.const (vertexOf b) : Δ[0] ⟶ SimplicialNerve C))
    pointIso.hom h
  suffices e : k ≫ sliceOver.restrict _ pointIso.hom h = U.postcompFibre b by
    rw [← e]
    exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (((HigherCat.Bridge.isWeakEquivalence_iff _).2 hkw).comp (.of_isIso _))
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  subst h
  rw [Category.assoc, sliceOver.restrict, pullback.lift_fst, postcompFibre, pullback.lift_fst,
    eqToHom_refl, Category.comp_id, reassoc_of% hk, altSlice.lift_restrict]
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine altSlice.obj_ext ?_ (comp_const _ _)
  refine Eq.trans ?_ (U.precompCylinder_family hν (m := n.unop) f
    (by rw [ι₀_comp_assoc, h₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]))
  refine Eq.trans ?_ (congrArg
    (fun g => lowerPrism _ n.unop ▷ Δ[1] ≫ lowerCylinder ((Δ[0] : SSet.{v}) ⊗ _) ≫ g)
    (glue_eq_self ((U.comap (fst (Δ[0] : SSet.{v}) (stdSimplex.obj n.unop))).comap (fst _ Δ[1]))
      (by simp only [comp_const]) (fun e σ => hU e _) _).symm)
  rfl

end CoherentNerve.StrictCocone

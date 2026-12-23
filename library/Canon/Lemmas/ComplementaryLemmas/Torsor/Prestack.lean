import Canon.AlgebraicGeometry.Stack.LocalSystem.Moduli
import Canon.Lemmas.ComplementaryLemmas.Torsor.Product

/-!
# Two forms of torsors over functors on algebras

Under a group whose points glue and that turns finite products of algebras into products, a torsor
in the sense of `AlgebraicGeometry.Prestack.IsTorsor` is a torsor in the sense of
`AlgebraicGeometry.PrestackTorsor`, and conversely.

## Main definitions

* `ComplementaryLemmas.Torsor.prestackTorsor`: the torsor over a prestack given by a map of functors.

## Main results

* `ComplementaryLemmas.Torsor.existsUnique_smul_eq`: the group acts simply transitively on the fibres.
* `ComplementaryLemmas.Torsor.glues_proj`, `ComplementaryLemmas.Torsor.isTorsor_proj`: the converse.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Prestack

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

section

variable {E X : CommAlgCat.{u} k ⥤ Type u} {π : E ⟶ X} [∀ R, MulAction (G.obj R) (E.obj R)]

/-- The group acts simply transitively on the points of a torsor above a point of the base, when
the points of the group glue. -/
theorem existsUnique_smul_eq [IsTorsor G π] (hG : GluesPoints (G ⋙ forget GrpCat.{u}))
    {R : CommAlgCat.{u} k} {e e' : E.obj R} (h : π.app R e = π.app R e') :
    ∃! g : G.obj R, g • e = e' := by
  obtain ⟨S, φ, hφ, -, hS⟩ := exists_existsUnique_smul_eq G (ρ := π) R (π.app R e)
  have hn : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (p : E.obj R),
      π.app S (E.map φ p) = X.map φ (π.app R p) := fun φ p ↦ NatTrans.naturality_apply π φ p
  have hg : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R) (p : E.obj R),
      E.map φ (g • p) = (G.map φ).hom g • E.map φ p := IsTorsor.map_smul (π := π)
  obtain ⟨g, hge, hgu⟩ := hS S (𝟙 S) (E.map φ e) (E.map φ e') (by rw [hn, Category.comp_id])
    (by rw [hn, h, Category.comp_id])
  obtain ⟨g₀, hg₀, hu⟩ := hG φ hφ g fun T a b hab ↦ by
    have hc : ∀ c : S ⟶ T, φ ≫ c = φ ≫ a →
        (G.map c).hom g • E.map (φ ≫ a) e = E.map (φ ≫ a) e' := fun c hc ↦ by
      rw [← hc, Functor.map_comp_apply, Functor.map_comp_apply, ← hg]
      exact congrArg (E.map c) hge
    exact (hS T a _ _ (hn _ e) ((hn _ e').trans (congrArg _ h.symm))).unique (hc a rfl)
      (hc b hab.symm)
  have hφg : ∀ g : G.obj R, (G.map φ).hom g • E.map φ e = E.map φ (g • e) := fun g ↦ (hg φ g e).symm
  refine ⟨g₀, (IsTorsor.glues hG).eq_of_map_eq hφ ((IsTorsor.app_smul g₀ e).trans h) ?_,
    fun g' hg' ↦ hu g' ?_⟩
  · rw [← hφg]
    exact (congrArg (fun g : G.obj S ↦ g • E.map φ e) hg₀).trans hge
  · exact hgu _ ((hφg g').trans (congrArg (E.map φ) hg'))

/-- The torsor over a prestack that a map of functors gives, under a group whose points glue and
that turns finite products of algebras into products. -/
def prestackTorsor (π : E ⟶ X) [IsTorsor G π] [PreservesFiniteProducts (G ⋙ forget GrpCat.{u})]
    (hG : GluesPoints (G ⋙ forget GrpCat.{u})) : PrestackTorsor G X where
  total := E
  proj := π
  act _ g e := g • e
  act_one _ := one_smul _
  act_mul _ := mul_smul
  map_act := IsTorsor.map_smul (π := π)
  proj_act _ := IsTorsor.app_smul
  existsUnique_act _ _ _ := existsUnique_smul_eq hG
  locallyTrivial R x := by
    obtain ⟨S, φ, hφ, q, hq, -⟩ := IsTorsor.locallyTrivial (G := G) (π := π) R x
    exact ⟨S, φ, hφ, q, hq⟩
  descent φ hφ x e he h := IsTorsor.glues hG φ hφ x e he h
  descent_zero := existsUnique_app_eq_of_subsingleton G
  descent_prod _ _ x _ _ h₁ h₂ := existsUnique_app_eq_of_prod G (IsTorsor.glues hG) x h₁ h₂

end

variable {X : CommAlgCat.{u} k ⥤ Type u} (P : PrestackTorsor G X)

/-- The action of the group on the points of a torsor over a prestack. -/
abbrev mulAction (R : CommAlgCat.{u} k) : MulAction (G.obj R) (P.total.obj R) where
  smul := P.act R
  one_smul := P.act_one R
  mul_smul := P.act_mul R

attribute [local instance] mulAction

/-- The points of a torsor over a prestack glue. -/
theorem glues_proj : Glues P.proj := fun _ _ φ hφ x e he h ↦ P.descent φ hφ x e he h

/-- The projection of a torsor over a prestack is a torsor. -/
theorem isTorsor_proj : IsTorsor G P.proj where
  map_smul := P.map_act
  app_smul := P.proj_act _
  locallyTrivial R x := by
    obtain ⟨S, φ, hφ, q, hq⟩ := P.locallyTrivial R x
    refine ⟨S, φ, hφ, q, hq, fun T ψ e he ↦ P.existsUnique_act T _ e (.trans ?_ he.symm)⟩
    rw [Functor.map_comp_apply, ← hq]
    exact NatTrans.naturality_apply P.proj ψ q
  glues _ := glues_proj P

end ComplementaryLemmas.Torsor

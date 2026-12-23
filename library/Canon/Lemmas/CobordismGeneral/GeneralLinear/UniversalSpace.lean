import Canon.Lemmas.CobordismGeneral.GeneralLinear.Basic
import Canon.Lemmas.HigherCat.UniversalSpaceFiller

/-!
# Semilinear maps to universal spaces

Along a homomorphism of simplicial groups `φ : H ⟶ G` the group `H` acts on the universal space
of `G`, which fills all boundaries; so a simplicial set with a free action of `H` maps to it
semilinearly.

## Main results

* `CobordismGeneral.exists_isSemilinear_universalSpace`: the semilinear map to the universal
  space.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat

open HigherCat.homotopyFixedPoints (universalSpace)

namespace CobordismGeneral

variable {H G : SSet.{u}} [GrpObj H] [GrpObj G]

/-- A simplicial set with a free action of `H` has a semilinear map to the universal space of
`G` along every homomorphism `φ : H ⟶ G`. -/
theorem exists_isSemilinear_universalSpace (φ : H ⟶ G) [IsMonHom φ] (P : SSet.{u}) [ModObj H P]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun h : H.obj c => smulApp H P h p) :
    ∃ e : P ⟶ universalSpace G, IsSemilinear φ e := by
  let _ : ModObj H (universalSpace G) := Mod.scalarRestriction φ (universalSpace G)
  obtain ⟨a⟩ := nonempty_equivariantHom_of_free hfree (exists_universalSpace_boundary_filler G)
  refine ⟨{ app := fun c => ↾fun p => a.1.app c (c.unop.const ⦋0⦌ 0).op p
            naturality := fun c d θ => ?_ }, fun c h p => a.2 c _ h p⟩
  ext p
  have hd : (d.unop.const ⦋0⦌ 0).op = (c.unop.const ⦋0⦌ 0).op ≫ θ :=
    congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  exact (congrArg (fun b => a.1.app d b (P.map θ p)) hd).trans (ihom_app_map a.1 _ θ p)

end CobordismGeneral

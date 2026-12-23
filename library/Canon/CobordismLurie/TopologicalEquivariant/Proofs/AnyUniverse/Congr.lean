import Canon.HigherCat.Equivariant

/-!
# Equivariant maps and changes of the group and of the source along isomorphisms

Equivariant maps depend on the acting monoid only through its action, so an isomorphism of
sources that carries one action to the other identifies the two sets of equivariant maps.

## Main definitions

* `CobordismLurie.TopEq.equivariantHomCongr`: the identification.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.TopEq

variable {G G' P P' Y : SSet.{w}} [MonObj G] [MonObj G'] [ModObj G P] [ModObj G' P'] [ModObj G Y]
  [ModObj G' Y] (γ : ∀ c, G'.obj c → G.obj c) (ψ : P' ≅ P)

/-- Composition with an isomorphism of sources that carries the action of one monoid to the
action of another, both acting on the same target compatibly. -/
def equivariantHomCongr (hγ : ∀ c, Function.Surjective (γ c))
    (hψ : ∀ c (g : G'.obj c) (p : P'.obj c),
      ψ.hom.app c (smulApp G' P' g p) = smulApp G P (γ c g) (ψ.hom.app c p))
    (hY : ∀ c (g : G'.obj c) (y : Y.obj c), smulApp G' Y g y = smulApp G Y (γ c g) y) :
    (equivariantHom G P Y).toSSet ≅ (equivariantHom G' P' Y).toSSet :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun a =>
        ⟨{ app := fun c b => ψ.hom.app c ≫ a.1.app c b
           naturality := fun {c d} θ b => by
             rw [← Category.assoc, ψ.hom.naturality, Category.assoc, a.1.naturality θ b,
               Category.assoc] },
          fun c b g p => by
            show a.1.app c b (ψ.hom.app c (smulApp G' P' g p)) = _
            rw [hψ, a.2 c b, hY]
            rfl⟩
      invFun := fun a =>
        ⟨{ app := fun c b => ψ.inv.app c ≫ a.1.app c b
           naturality := fun {c d} θ b => by
             rw [← Category.assoc, ψ.inv.naturality, Category.assoc, a.1.naturality θ b,
               Category.assoc] },
          fun c b g p => by
            obtain ⟨g', rfl⟩ := hγ c g
            show a.1.app c b (ψ.inv.app c (smulApp G P (γ c g') p)) =
              smulApp G Y (γ c g') (a.1.app c b (ψ.inv.app c p))
            rw [← hY, ← a.2 c b g']
            refine congrArg (a.1.app c b) ?_
            have h := congrArg (ψ.inv.app c) (hψ c g' (ψ.inv.app c p))
            simp only [Iso.hom_inv_id_app_apply, Iso.inv_hom_id_app_apply] at h
            exact h.symm⟩
      left_inv := fun a => Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => by
        change ψ.inv.app c ≫ ψ.hom.app c ≫ a.1.app c b = a.1.app c b
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]))
      right_inv := fun a => Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => by
        change ψ.hom.app c ≫ ψ.inv.app c ≫ a.1.app c b = a.1.app c b
        rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp])) }) fun _ => rfl

end CobordismLurie.TopEq

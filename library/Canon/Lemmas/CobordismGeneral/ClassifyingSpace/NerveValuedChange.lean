import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.NerveValued

/-!
# Changing the parameters of a nerve-valued family

The passages along arrows of a reparametrised coherent family with values in nerves are those of
the family at the image parameters.

## Main results

* `CobordismGeneral.NerveFamily.transport_comap_heq`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace CobordismGeneral.NerveFamily

open HigherCat

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{0}} {A : D ⥤ Cat.{0, 0}}
  {K K' : SSet.{0}} {φ : CoherentFamily F (A ⋙ nerveFunctor) K}

/-- The passage of a reparametrised family is that at the image parameter. -/
theorem transport_comap_heq (hφ : φ.IsCoherent) (κ : K' ⟶ K) {d d' : D} (g : d ⟶ d')
    {x : (F.obj d) _⦋0⦌} {y : (F.obj d') _⦋0⦌} (h : (F.map g).app _ x = y) (k : K' _⦋0⦌) :
    HEq (transport (hφ.comap κ) g h k) (transport hφ g h (κ.app _ k)) := by
  unfold transport
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
  let e := chainEdge (n := 1) x (κ.app _ k) (Fin.zero_le (1 : Fin 2))
  have he : (F.obj d ◁ Δ[1] ◁ κ).app (op ⦋1⦌) (chainEdge x k (Fin.zero_le (1 : Fin 2))).edge =
      e.edge :=
    Prod.ext rfl (Prod.ext rfl (congrArg Edge.edge (Edge.map_id k κ)))
  exact (valueHom_heq _ _).trans ((congr_arg_heq
    (fun u : ComposableArrows (A.obj d') 1 => u.hom)
      (congrArg (fun z => (φ 1 (ComposableArrows.mk₁ g)).app (op ⦋1⦌) z) he)).trans
        (valueHom_heq _ e).symm)

end CobordismGeneral.NerveFamily

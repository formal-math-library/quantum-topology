import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.CocharacterTorus
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualTori

/-!
# The Levi subgroups of the cocharacters of a torus

Over an infinite field the centraliser of a cocharacter of a maximal torus consists of the points
that commute with the values of the cocharacter.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas.DualTori

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {φ : H →ₐc[k] H} {φ' : H' →ₐc[k] H'} {ι X Y : Type u} [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (P : DualTori φ φ' ι X Y)

/-- The value of the cocharacter `y` at `a`, by the values of the characters. -/
def value (y : Y) (a : kˣ) : Multiplicative X →* k :=
  (Units.coeHom k).comp ((zpowersHom kˣ a).comp
    (P.splitting.rootDatum.toLinearMap.flip y).toAddMonoidHom.toMultiplicative)

theorem value_apply (y : Y) (a : kˣ) (x : X) :
    P.value y a (.ofAdd x) = ((a ^ P.splitting.rootDatum.toLinearMap x y : kˣ) : k) := rfl

theorem mem_levi_iff [Infinite k] {y : Y} {g : Points k H k} :
    g ∈ P.levi y ↔ ∀ a : kˣ, Commute (P.point (P.value y a)) g := by
  have h (a : kˣ) : torusPoint
      (((P.splitting.cocharacter y).comp P.splitting.torus : H →ₐc[k] AddMonoidAlgebra k ℤ) :
        H →ₐ[k] AddMonoidAlgebra k ℤ) ((Units.coeHom k).comp (zpowersHom kˣ a)) =
      P.point (P.value y a) := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
    change AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp (zpowersHom kˣ a))
      (AddMonoidAlgebra.mapDomain (P.splitting.rootDatum.toLinearMap.flip y).toAddMonoidHom
        (P.splitting.torus x)) = AddMonoidAlgebra.lift k k X (P.value y a) (P.splitting.torus x)
    generalize P.splitting.torus x = b
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, AddMonoidAlgebra.mapDomain_add]
    | single x r =>
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single,
        AddMonoidAlgebra.lift_single]
      rfl
  simp only [← h]
  exact mem_dynamicLevi_iff_forall_commute _

variable [Infinite k]

theorem levi_zero : P.levi 0 = ⊤ := top_unique fun g _ => P.mem_levi_iff.2 fun a => by
  have h : P.value 0 a = 1 := MonoidHom.ext fun x => by
    simpa using P.value_apply 0 a x.toAdd
  have h1 : P.point 1 = 1 := torusPoint_one P.splitting.torus
  rw [h, h1]
  exact Commute.one_left g

end ComplementaryLemmas.DualTori

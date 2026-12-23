/-
The extended category of an open theory.
-/
import Canon.ChainFactorization.TCFT
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Cyclic
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Pairing
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Units

/-!
# The extended category of an open theory

An open theory is evaluated on the objects of sequences of intervals and on the generators of
`O^d_Λ`: the identifications of sequences and the discs beside strips.

## Main definitions

* `ChainFactorization.TheoryCalabiYau.extendedCategory`: the functor from open theories to unital
  extended Calabi–Yau A∞ categories.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The extended category of an open theory `Φ`: its complex at a sequence `α` of intervals is
`Φ(α)`, with the comparison maps of `Φ`, and its operations, units, pairing and inverse pairing are
the values of `Φ` at the generating discs placed beside the identity strips of `α`. -/
def extendedCategory : OpenTCFT K d L ⥤ UnitalExtendedCalabiYau.{u, u, u} K L d where
  obj Φ :=
    { toIntervalFunctor := intervalFunctor Φ.obj Φ.property
      act := discMap Φ.obj
      act_mem := act_mem Φ.obj
      d_act := d_act Φ.obj Φ.property
      act_perm := act_perm Φ.obj
      act_comparison := act_comparison Φ.obj
      act_act := act_act Φ.obj Φ.property
      mult_unit_right := mult_unit_right Φ.obj Φ.property
      mult_unit_left := mult_unit_left Φ.obj Φ.property
      mult_unit_higher := mult_unit_higher Φ.obj Φ.property
      pairing_symm := pairing_symm Φ.obj
      zigzag := zigzag Φ.obj Φ.property
      cyclic := cyclic Φ.obj Φ.property }
  map {Φ Ψ} φ :=
    { app := fun α => φ.hom.app (openObject α)
      app_mem := fun h => φ.hom.app_mem h
      d_app := fun x => φ.hom.d_app x
      app_perm := fun σ x => φ.hom.app_act (permHom σ) x
      app_comparison := fun x y =>
        (φ.hom.app_act (appendHom _ _) _).trans (congrArg _ (φ.hom.app_μ x y))
      app_act := fun g α x =>
        ((φ.hom.app (openObject (α ++ g.target))).map_smul _ _).trans
          (congrArg _ (φ.hom.app_act (discHom g α) x)) }

end ChainFactorization.TheoryCalabiYau

end

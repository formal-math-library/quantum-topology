import Canon.Lemmas.ComplementaryLemmas.PeriodicHomology.Discrete
import Canon.Lemmas.ComplementaryLemmas.PeriodicHomology.Kunneth
import Canon.Lemmas.SimplicialPresheaf.Discrete
import Mathlib.Data.ZMod.Basic

/-!
# Periodic homology of spaces

Homology with coefficients in the graded field `k[t, 1/t]`, with `t` in degree two, is the sum of
the homology groups of all even, respectively all odd, degrees.  It is a functor on the homotopy
category of spaces with a Künneth isomorphism, and its value on a discrete space is the free module
on the points, in even degrees.

## Main definitions and results

* `ComplementaryLemmas.PeriodicHomology.periodicHomology`: the functor, in even and in odd degrees.
* `ComplementaryLemmas.PeriodicHomology.periodicKunnethIso`: the Künneth isomorphism.
* `ComplementaryLemmas.PeriodicHomology.periodicDiscreteIso`,
  `ComplementaryLemmas.PeriodicHomology.isZero_periodicHomology_discrete`: the values on discrete spaces.
-/

universe u

open CategoryTheory Limits InfinityCat

noncomputable section

namespace ComplementaryLemmas.PeriodicHomology

variable (k : Type u) [Field k]

/-- The homology of spaces with coefficients in `k[t, 1/t]`, in the degrees of one parity. -/
def periodicHomology (i : ZMod 2) : HomotopySpaces.{u} ⥤ ModuleCat.{u} k :=
  fold (Nat.castAddMonoidHom (ZMod 2)) (homology k) i

/-- **The Künneth isomorphism** for periodic homology. -/
def periodicKunnethIso (i : ZMod 2) :
    tensorFunctor (periodicHomology k) (periodicHomology k) i ≅
      productFunctor ⋙ periodicHomology k i :=
  foldTensor (Nat.castAddMonoidHom (ZMod 2)) (homology k) (homology k) i ≪≫
    foldIso (Nat.castAddMonoidHom (ZMod 2)) (kunnethIso k) i

/-! ### Discrete spaces -/

/-- The Kan complex of a discrete space. -/
def discreteKan (T : Type u) : InfinityCat.Kan.{u} :=
  ⟨const.obj T, DiscretePresheaf.kanComplex_disc T⟩

/-- The map of discrete spaces of a function. -/
def discreteMap {T T' : Type u} (f : T ⟶ T') : discreteKan T ⟶ discreteKan T' :=
  ObjectProperty.homMk (const.map f)

/-- The discrete space of a type. -/
def discreteSpace : Type u ⥤ HomotopySpaces.{u} where
  obj T := homotopyObj (CoherentNerve.vertexOf (discreteKan T))
  map f := homotopyHom (SpacesProduct.edgeOfHom (discreteMap f))
  map_id T := SpacesProduct.homotopyHom_eq_id_of_edgeOfHom
    (SpacesProduct.edgeOfHom (𝟙 (discreteKan T))) rfl
  map_comp f g :=
    (SpacesProduct.homotopyHom_edgeOfHom_comp (discreteMap f) (discreteMap g)).symm

/-- The homology of discrete spaces is that of constant simplicial sets. -/
def discreteHomologyIso (n : ℕ) :
    const ⋙ simplicialHomology k n ≅ discreteSpace ⋙ homology k n :=
  NatIso.ofComponents (fun T => Iso.refl ((simplicialHomology k n).obj (const.obj T))) fun f =>
    (Category.comp_id _).trans ((invariantFunctor_map_homotopyHom (kanHomology_map_eq k n)
      (SpacesProduct.edgeOfHom (discreteMap f)) (discreteMap f) rfl).symm.trans
        (Category.id_comp _).symm)

/-- The homology of a discrete space vanishes in positive degrees. -/
theorem isZero_homology_discrete {n : ℕ} (hn : n ≠ 0) (T : Type u) :
    IsZero ((discreteSpace ⋙ homology k n).obj T) :=
  (isZero_constHomology k T hn).of_iso ((discreteHomologyIso k n).app T).symm

/-- The periodic homology of a discrete space in even degrees is free on its points. -/
def periodicDiscreteIso : ModuleCat.free k ≅ discreteSpace ⋙ periodicHomology k 0 :=
  constHomologyIso k ≪≫ discreteHomologyIso k 0 ≪≫
    foldSingle (Nat.castAddMonoidHom (ZMod 2)) (fun n => discreteSpace ⋙ homology k n)
      ⟨0, map_zero _⟩ fun _ hj => isZero_homology_discrete k fun h => hj (Subtype.ext h)

/-- The periodic homology of a discrete space vanishes in odd degrees. -/
theorem isZero_periodicHomology_discrete (T : Type u) :
    IsZero ((discreteSpace ⋙ periodicHomology k 1).obj T) := by
  refine ModuleCat.isZero_of_iff_subsingleton.2 ⟨fun x y => DFinsupp.ext fun j => ?_⟩
  have hj : (j : ℕ) ≠ 0 := fun h => zero_ne_one
    ((map_zero (Nat.castAddMonoidHom (ZMod 2))).symm.trans ((congrArg _ h).symm.trans j.2))
  exact (ModuleCat.subsingleton_of_isZero (isZero_homology_discrete k hj T)).elim _ _

end ComplementaryLemmas.PeriodicHomology

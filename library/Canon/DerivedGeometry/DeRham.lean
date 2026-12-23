import Canon.DerivedGeometry.DeRhamPrestack
import Canon.Lemmas.DerivedGeometry.QCohPullback

/-!
# D-modules on prestacks

D-modules on a prestack `Y` are the quasi-coherent sheaves on its de Rham prestack `Y_dR`, and a
map of prestacks pulls them back along the map of de Rham prestacks.

## Main definitions

* `DerivedGeometry.Prestack.DMod Y` and `DerivedGeometry.Prestack.dmodPullback f`.
* `DerivedGeometry.Prestack.DMod.functor k`: the functor `Y ↦ D-mod(Y)`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The infinity-category `D-mod(Y)` of D-modules on a prestack `Y`: the quasi-coherent sheaves
on `Y_dR`.  Here `k` may be any ring that contains `ℚ`; the source has a field of characteristic
zero.  The source's `D-mod(Y)` is a DG category; the action of complexes is no part of `DMod Y`, it
is given with the module `sheafModule (deRham Y)`.

See more: gaitsgory-outline-gl2 p.28
Convention: quasi-coherent sheaves are taken with the library's model of modules over animated algebras by dg algebras, for k containing ℚ. -/
abbrev DMod (Y : Prestack k) : (DModTensor Y : SSet.{u + 1}).Subcomplex :=
  QCoh (deRham Y)

/-- The pullback `f†` of D-modules along a map of prestacks: pullback of quasi-coherent sheaves
along `f_dR`.  Here too `k` may be any ring that contains `ℚ`, where the source has a field of
characteristic zero, and the action of complexes, which `f†` respects, is no part of it.

See more: gaitsgory-outline-gl2 p.28
Convention: the functor is given with its action on tensor products, on the total simplicial sets of the symmetric monoidal structures; on single D-modules it is the action of `DMod.functor`. -/
def dmodPullback {X Y : Prestack k} (f : X ⟶ Y) :
    (DModTensor Y : SSet.{u + 1}) ⟶ DModTensor X :=
  pullback (deRhamMap f)

/-- Pullback of D-modules lies over pointed finite sets. -/
theorem dmodPullback_proj {X Y : Prestack k} (f : X ⟶ Y) :
    dmodPullback f ≫ dmodProj X = dmodProj Y :=
  pullback_proj (deRhamMap f)

/-- Pullback of D-modules carries single D-modules to single D-modules. -/
theorem range_dmodPullback_le {X Y : Prestack k} (f : X ⟶ Y) :
    Subcomplex.range ((DMod Y).ι ≫ dmodPullback f) ≤ DMod X :=
  InfinityCat.range_le_fibre _ _ _ (by
    rw [Category.assoc, dmodPullback_proj, InfinityCat.fibre_ι_comp])

/-- Pullback of D-modules along the identity is the identity. -/
theorem dmodPullback_id (Y : Prestack k) : dmodPullback (𝟙 Y) = 𝟙 _ :=
  pullback_id _

/-- Pullback of D-modules along a composite is the composite of the pullbacks. -/
theorem dmodPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dmodPullback (f ≫ g) = dmodPullback g ≫ dmodPullback f :=
  pullback_comp (deRhamMap f) (deRhamMap g)

variable (k) in
/-- The functor `Y ↦ D-mod(Y)` on prestacks, in which a map `f` acts by `f†`. -/
def DMod.functor : (Prestack k)ᵒᵖ ⥤ SSet.{u + 1} where
  obj Y := DMod Y.unop
  map f := Subcomplex.lift ((DMod _).ι ≫ dmodPullback f.unop) (range_dmodPullback_le f.unop)
  map_id Y := by
    rw [← cancel_mono (DMod _).ι, Subcomplex.lift_ι]
    exact congrArg ((DMod _).ι ≫ ·) (dmodPullback_id Y.unop)
  map_comp f g := by
    rw [← cancel_mono (DMod _).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc]
    exact congrArg ((DMod _).ι ≫ ·) (dmodPullback_comp g.unop f.unop)

end DerivedGeometry.Prestack

end

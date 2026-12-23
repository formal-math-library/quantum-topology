import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FurtherTheory.DerivedGeometry.QCPullbackMonoidal

/-!
# Pullback of quasi-coherent sheaves as a monoidal functor, over any commutative ring

Pullback of quasi-coherent sheaves along a map of prestacks is a symmetric monoidal functor: over
pointed finite sets it carries coCartesian edges to coCartesian edges.  Base changed to a
simplicial set `S` over `N(Fin_*)` it is a functor over `S`: for `N(Fin_*)` itself the symmetric
monoidal functor, for `N(Δᵒᵖ)` with the cut functor the monoidal functor underlying it.  The
latter makes the quasi-coherent sheaves on a prestack over `Y` a module over those on `Y`, these
being an associative algebra as they are a commutative one.

## Main definitions

* `DerivedGeometry.Prestack.qcMonoidalPullback f`: this functor.
-/

universe u

open CategoryTheory Simplicial Limits SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Pullback of quasi-coherent sheaves along a map of prestacks over any commutative ring, as a
monoidal functor: the symmetric monoidal functor `qcPullback f`, base changed along the cut functor
from `N(Δᵒᵖ)` to `N(Fin_*)` or, if a simplicial set `S` over `N(Fin_*)` is given, along its
structure map.  For `S = N(Fin_*)` it is the symmetric monoidal functor itself.

See more: ben-zvi-francis-nadler-integral-transforms p.4 ; ben-zvi-francis-nadler-integral-transforms p.17 ; ben-zvi-francis-nadler-integral-transforms p.6
Convention: monoidal infinity-categories are taken over `N(Δᵒᵖ)`, by restriction along the cut functor, as QC(Y) is in particular an associative algebra; this is the default, and it forgets the symmetry, which `qcPullback f` and `S = N(Fin_*)` keep. -/
noncomputable def qcMonoidalPullback {X Y : Prestack k} (f : X ⟶ Y)
    (S : Option (Over InfinityCat.NFin) := none) :
    match S with
    | none => InfinityCat.associativeMonoidalTotal (qcProj Y) ⟶
        InfinityCat.associativeMonoidalTotal (qcProj X)
    | some S => pullback (qcProj Y) S.hom ⟶ pullback (qcProj X) S.hom :=
  have h : InfinityCat.IsSymMonFunctor (qcProj Y) (qcProj X) (qcPullback f) :=
    FurtherTheory.QCPullback.isSymMonFunctor f
  let F {K : SSet} (c : K ⟶ InfinityCat.NFin) : pullback (qcProj Y) c ⟶ pullback (qcProj X) c :=
    pullback.lift (pullback.fst _ _ ≫ qcPullback f) (pullback.snd _ _)
      (by rw [Category.assoc, h.1, pullback.condition])
  match S with
  | none => F (InfinityCat.NDelta.cut 1)
  | some S => F S.hom

/-- Monoidal pullback lies over `N(Δᵒᵖ)`. -/
theorem qcMonoidalPullback_proj {X Y : Prestack k} (f : X ⟶ Y) :
    qcMonoidalPullback f ≫ InfinityCat.associativeMonoidal (qcProj X) =
      InfinityCat.associativeMonoidal (qcProj Y) :=
  pullback.lift_snd _ _ _

end DerivedGeometry.Prestack

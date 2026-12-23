import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.InfinityCat.MonoLocal

/-!
# The base is Postnikov local

Animated algebras over themselves are Postnikov local, so with them a self-intersection of a point
of a Postnikov local prestack is Postnikov local.

## Main results

* `DerivedGeometry.isPostnikovLocal_base`
* `DerivedGeometry.IsPostnikovLocal.pointSelfIntersection`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (leftFibrations)

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **Animated algebras over themselves are Postnikov local.** -/
theorem isPostnikovLocal_base :
    IsPostnikovLocal (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) := by
  have hbase : ∀ {T T' : Over (animatedAlgebras k : SSet.{u + 1})} (g : T ⟶ T'),
      SSet.IsLocalAlong g (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) := fun {T T'} g => by
    have : Mono (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
      inferInstanceAs (Mono (𝟙 (animatedAlgebras k : SSet.{u + 1})))
    exact SSet.isLocalAlong_of_mono g (MorphismProperty.rlp_of_isIso _ (𝟙 _))
      fun _ => ⟨Over.homMk T'.hom⟩
  exact ⟨fun A hA _ => ⟨hbase _, fun n => hbase _⟩, fun T _ _ N _ _ _ _ _ _ m => hbase _⟩

variable {k}

/-- **The self-intersection of a point of a Postnikov local prestack is Postnikov local.** -/
theorem IsPostnikovLocal.pointSelfIntersection {Y : Over (animatedAlgebras k : SSet.{u + 1})}
    (hY : leftFibrations Y.hom) (h : IsPostnikovLocal Y)
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Y) :
    IsPostnikovLocal (InfinityCat.pathFibreProduct o o) :=
  have hid : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  IsPostnikovLocal.pathFibreProduct hid hid hY (isPostnikovLocal_base k) (isPostnikovLocal_base k)
    h o o

end DerivedGeometry

end

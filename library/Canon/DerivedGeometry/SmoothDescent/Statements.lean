import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.AtlasAmplitude
import Canon.DerivedGeometry.CechPrestack
import Canon.DerivedGeometry.DiagramModules
import Canon.DerivedGeometry.ModuleDescent
import Canon.InfinityCat.TStructure

/-!
# Smooth descent for quasi-coherent sheaves on Artin stacks

The step of geometric Langlands on quasi-coherent sheaves on an Artin stack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat Opposite

namespace DerivedGeometry

/-- Quasi-coherent sheaves on an Artin stack.  Let `k` be a field of characteristic zero and `Y`
an Artin stack over `k`.  For every smooth atlas `U ⟶ Y`, given by a small family of points, the
restriction of `QCoh(Y)` to all levels of the Čech nerve of `U ⟶ Y` is an equivalence with the
limit of the modules over them; so are the restrictions to the affines smooth over `Y` with all
maps over `Y`, and to those affines with the smooth maps only.  `QCoh(Y)` has one t-structure
whose two halves are, for every atlas, the sheaves with connective, resp. coconnective, pullback
to it.  If the algebras of an atlas are discrete, the heart is equivalent to the category of
descent data of modules along the atlas, a sheaf going to the degree-zero homology of its
pullback with its module structure and its gluing.

Catalogue: qt-thm-w-gl-smooth-descent-on-artin-stacks
First proved or stated (we believe): Lurie (2004), Derived Algebraic Geometry. -/
theorem qcoh_smoothDescent_artinStack (k : Type u) [Field k] [CharZero k] (Y : Prestack k)
    (hY : Prestack.IsArtinStack Y) :
    (∀ (ι : Type (u + 1)) [Small.{u} ι] (v : ι → Y.points _⦋0⦌), Prestack.IsSmoothAtlas Y v →
      InfinityCat.IsEquivalence
        (Prestack.diagramRestriction Y (cechNerve.augmentation (atlasPoints.proj v)))) ∧
    InfinityCat.IsEquivalence (Prestack.diagramRestriction Y (Prestack.smoothAffines Y).ι) ∧
    InfinityCat.IsEquivalence
      (Prestack.diagramRestriction Y (Prestack.smoothAffinesSmoothMaps Y).ι) ∧
    ∃ P Q : Set ((Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌),
      IsTStructure (Prestack.QCoh Y : SSet.{u + 1}) P Q ∧
      ∀ (ι : Type (u + 1)) [Small.{u} ι] (v : ι → Y.points _⦋0⦌), Prestack.IsSmoothAtlas Y v →
        P = Prestack.atlasConnective Y v ∧ Q = Prestack.atlasCoconnective Y v ∧
        ((∀ i, animatedAlgebras.IsTruncated 0 (Y.proj.app _ (v i))) →
          ∃ e : (fullSubcomplex (Prestack.QCoh Y : SSet.{u + 1}) (P ∩ Q) : SSet.{u + 1}) ⟶
              nerve (ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v),
            InfinityCat.IsEquivalence e ∧
            ∀ F, Prestack.IsDegreeZeroPullback Y v F.1
              (nerveEquiv (e.app (op ⦋0⦌) F))) := sorry

end DerivedGeometry

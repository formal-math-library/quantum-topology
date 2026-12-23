import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.SchematicMap
import Canon.DerivedGeometry.SmoothStack
import Canon.DerivedGeometry.SupportCompatibility
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.InfinityCat.FibrewisePaths

/-!
# Support conditions on global complete intersection stacks

The step of geometric Langlands that identifies ind-coherent sheaves with prescribed singular
support on a global complete intersection stack with the Ind-completion of the coherent ones.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

/-- Support conditions on global complete intersection stacks.  Over a field `k` of characteristic
zero, let `X`, `U` and `V` be quasi-compact Artin stacks with affine diagonal, almost of finite
type, `X` and `U` smooth, `f : V ⟶ X` smooth, schematic and separated, `s` a section of it,
`g : U ⟶ V` any map and `Y = X ×_V U`.  For a closed conical support condition `N` on `Y`
compatible with smooth maps, the coherent modules supported in `N` on the affines smooth over
`Y` have a fibrewise Ind-completion, and for any such, `IndCoh_N(Y)` is its infinity-category of
coCartesian sections.  The functor that restricts a sheaf in `Coh_N(Y)` to these affines lands
there and exhibits `IndCoh_N(Y)` as the Ind-completion of `Coh_N(Y)`, and the compact objects are
those equivalent to one coming from `Coh_N(Y)`.

Catalogue: qt-thm-w-gl-support-conditions-on-complete-intersection-stacks
First proved or stated (we believe): Arinkin, Gaitsgory (2015), Singular support of coherent sheaves and the geometric Langlands conjecture.
See more: arinkin-gaitsgory-singular-support p.88
Convention: quasi-compact is an atlas by one affine; animated algebras are the free sifted cocompletion of polynomial algebras; a limit of infinity-categories is that of coCartesian sections; that `s` is a section holds up to equivalence over algebras. -/
theorem indCoh_support_conditions {k : Type u} [Field k] [CharZero k] (X U V : Prestack k)
    (hstacks : ∀ Z : Prestack k, Z = X ∨ Z = U ∨ Z = V → IsArtinStack Z ∧
      IsLocallyAlmostOfFiniteType Z ∧
        ∃ u : PUnit.{u + 2} → Z.points _⦋0⦌, IsSmoothAtlas Z u)
    (hX : IsSmoothStack X) (hU : IsSmoothStack U) (f : V ⟶ X) (hf : IsSmoothSchematic f)
    (hfsep : IsSeparatedMap f) (s : X ⟶ V)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (g : U ⟶ V) (Y : Prestack k) (hY : Y.obj = pathFibreProduct s.hom g.hom)
    (N : SupportCondition Y) (hN : IsConicalSupportCondition Y N) :
    (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) ∧
    ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
          IsIndCompletion.{u} Θ ∧
          ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
            ∃ a, Nonempty (SSet.hoObj (Θ.app (op ⦋0⦌) a) ≅ SSet.hoObj x) :=
  sorry

end DerivedGeometry.Prestack

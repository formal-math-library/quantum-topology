import Canon.Lemmas.FurtherNotions.BorelBundle.InducedFamilies
import Canon.Lemmas.FurtherNotions.SquareRootDet.Fibre

/-!
# The determinant bundle on the bundles with a fixed torus bundle

Let `B` be a Borel subgroup of a connected reductive group `G` with maximal torus `T`, and let `F`
be a `T`-bundle on a smooth projective curve. On the stack `Bun_{N,F}` of `B`-bundles whose
`T`-bundle is identified with `F` the determinant bundle of `Bun_G` is constant. The value is the
one at the `G`-bundle that `F` induces.

## Main statements

* `ComplementaryLemmas.nonempty_pullback_iso_const_of_comp`: modules that are constant along a map of
  stacks are constant along all maps that factor through it.
* `ComplementaryLemmas.nonempty_detRestriction_obj_iso`: the determinant bundle at the induced bundle.
-/

noncomputable section

universe u v w v' w' v'' w''

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra FurtherNotions.BorelBundle

namespace ComplementaryLemmas

/-- If the inverse image of a module along a map of stacks is constant, then so is that along every
map that factors through it, with an isomorphic value. -/
theorem nonempty_pullback_iso_const_of_comp {B : Scheme.{u}} {Y : Type w} [Category.{v} Y]
    {π : Y ⥤ Over B} {Z : Type w'} [Category.{v'} Z] {W : Type w''} [Category.{v''} W]
    {L : StackModule π} {M M' : B.Modules} {_ : M.IsQuasicoherent} {_ : M'.IsQuasicoherent}
    {G : Z ⥤ Y} (F : W ⥤ Z) {K : W ⥤ Y} (h : F ⋙ G = K)
    (e : L.pullback G ≅ StackModule.const _ M) (i : M ≅ M') :
    Nonempty (L.pullback K ≅ StackModule.const _ M') := by
  subst h
  rw [L.pullback_comp F G]
  exact ⟨(StackModule.pullbackFunctor F).mapIso (e ≪≫ StackModule.constIso _ i) ≪≫
    eqToIso (StackModule.pullback_const M' F)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The value at `F` of the restriction of the determinant bundle to `Bun_T` is the determinant
bundle at the `G`-bundle induced from `F`. -/
theorem nonempty_detRestriction_obj_iso (hG : IsReductive k H) (P : BorelTorus k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (F : SchemeTorsor P.torusGroup C) : Nonempty ((P.detRestriction C).obj (Bun.ofTorsor F) ≅
      (Bun.detAdjoint H C).obj ((torusToGroup P C).obj (Bun.ofTorsor F))) := by
  have h : Nonempty ((Bun.detAdjoint H C).pullbackAlong
        (BorelTorus.BunInduced.toBunGroupOverTorus (P := P)) rfl ≅
      (P.detRestriction C).pullbackAlong BorelTorus.BunInduced.toBunTorus rfl) :=
    FurtherNotions.nonempty_detAdjoint_bunInduced_iso hG P C
  obtain ⟨i⟩ : Nonempty ((Bun.detAdjoint H C).pullbackAlong (torusToGroup P C) rfl ≅
      (P.detRestriction C).pullbackAlong (𝟭 _) rfl) :=
    nonempty_pullbackAlong_iso h (torusWithInduced hG P) rfl rfl rfl rfl rfl
  exact ⟨StackModule.isoApp i.symm (Bun.ofTorsor F)⟩

end ComplementaryLemmas

end

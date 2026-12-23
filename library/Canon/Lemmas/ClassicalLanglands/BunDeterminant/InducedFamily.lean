import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.MainEquivalence.LeviTwist.Induction

/-!
# Determinants of cohomology along a change of the structure group

A homomorphism of affine groups `G' → G` sends a family `P` of `G'`-bundles on `C` to the family
`P ×^{G'} G` of `G`-bundles. Along this map of stacks the inverse image of the module of the
determinants of cohomology of a representation `V` of `G` is that of `V` as a representation of
`G'`. So for a representation `ρ : G' → SL(E)` the determinants `det RΓ(C, P ×^{G'} E)` form the
inverse image of the determinant bundle of `Bun_SL(E)`.

## Main results

* `ClassicalLanglands.Bun.nonempty_pullbackAlong_detCohomologyModule_iso`

See more: Heinloth, *Uniformization of G-bundles*, p. 21.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.DetCohomology

/-- A square of isomorphisms of modules gives one of determinants of cohomology. -/
theorem AlgebraicGeometry.DetCohomology.detCohomologyHom_square {k : Type u} [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
    {E₁ E₂ E₃ E₄ : (Total f S).Modules} (u : E₁ ≅ E₂) {v : E₂ ⟶ E₄} (hv : IsIso v) {v' : E₁ ⟶ E₃}
    (hv' : IsIso v') (w : E₃ ≅ E₄) (h : u.hom ≫ v = v' ≫ w.hom) :
    detCohomologyMap u ≫ detCohomologyHom v = detCohomologyHom v' ≫ detCohomologyMap w := by
  rw [detCohomologyHom_of_isIso, detCohomologyHom_of_isIso, ← detCohomologyMap_comp,
    ← detCohomologyMap_comp]
  exact congrArg _ (Iso.ext h)

namespace ClassicalLanglands.Bun

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] (π : H →ₐc[k] H') {C : Over (Spec (CommRingCat.of k))}

/-- **The determinants of cohomology are an inverse image.** Along the map `P ↦ P ×^{G'} G` of
stacks of bundles, the inverse image of `P ↦ D(V_P ⊗ L)` on `Bun_G` is the module on `Bun_G'` of
the restriction of `V`. -/
theorem nonempty_pullbackAlong_detCohomologyModule_iso (V : FDComod.{u, u} k H)
    (L : C.left.Modules) :
    Nonempty ((detCohomologyModule V L).pullbackAlong
        (StatementNotions.inducedBundle C (algHomEquivSpec (π : H →ₐ[k] H'))) (π' := Bun.toBase) rfl ≅
      detCohomologyModule (V.restrict π.toCoalgHom) L) := by
  let e (a) := MainEquivalence.LeviTwist.inducedBundleIso π V (perfectTwist L) (C := C) a
  refine ⟨StackModule.isoMk (fun a => @asIso _ _ _ _ (detCohomologyMap (e a))
    (isIso_detCohomologyMap (e a))) fun {a b} f => ?_⟩
  let φ := (StatementNotions.inducedBundle C (algHomEquivSpec (π : H →ₐ[k] H'))).map f
  have hb := isBundleFamily_twistedBundle V L
    ((StatementNotions.inducedBundle C (algHomEquivSpec (π : H →ₐ[k] H'))).obj b)
  have hb' := isBundleFamily_twistedBundle (V.restrict π.toCoalgHom) L b
  have hn := isDetBaseChange_natural f.base (e b) hb.exists_resolution
    (hb.isQuasiIso_pullback f.base) hb'.exists_resolution (hb'.isQuasiIso_pullback f.base)
    (isDetBaseChange_detBaseChange hb) (isDetBaseChange_detBaseChange hb')
  have hs := MainEquivalence.LeviTwist.inducedBundleIso_natural π V (perfectTwist L) f
  have hm : detCohomologyMap ((Scheme.Modules.pullback (totalMap C.hom f.base)).mapIso (e b)) ≫
        detCohomologyHom (twistedBundleMap (V.restrict π.toCoalgHom) L f) =
      detCohomologyHom (twistedBundleMap V L φ) ≫ detCohomologyMap (e a) :=
    detCohomologyHom_square _ (isIso_twistedBundleMap _ L f) (isIso_twistedBundleMap V L φ) _ hs
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans (Category.assoc _ _ _).symm)))

end ClassicalLanglands.Bun

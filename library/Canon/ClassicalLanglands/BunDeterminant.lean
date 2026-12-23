import Canon.ClassicalLanglands.BunDeterminant.BaseChange
import Canon.ClassicalLanglands.BunDeterminant.TwistedBundle
import Canon.ClassicalLanglands.StackLineBundle.Tensor
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectAlong
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Invertible
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunComparison
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# Determinant line bundles on moduli stacks of bundles

For a scheme `C` and an affine group `G = Spec H` over a field `k`, a representation `V` of `G` and
a module `L` on `C`, the determinants of cohomology `D(V_P ⊗ L)` of the families of `G`-bundles
`P` form a module on the stack `Bun_G`; divided by the fixed line `D(V ⊗ L)` they give the
normalised determinant bundle.

## Main definitions

* `ClassicalLanglands.Bun.detCohomologyModule`: `P ↦ D(V_P ⊗ L)` as a module on `Bun_G`.
* `ClassicalLanglands.Bun.normalisedDet`: `P ↦ D(V_P ⊗ L) ⊗ D(V ⊗ L)⁻¹`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- `L` is a vector bundle, and `C` a smooth projective curve over an algebraically closed field or
a point: the direct images of the modules `E ⊗ L`, for vector bundles `E` on products `C × S`, are
then perfect and commute with base change. -/
def IsPerfectTwist (L : C.left.Modules) : Prop :=
  L.IsVectorBundle ∧ DetCohomology.IsCurveOrPoint C.hom

open scoped Classical ZeroObject in
/-- The module `L` itself if it is a perfect twist, and zero otherwise. -/
def perfectTwist (L : C.left.Modules) : C.left.Modules :=
  if IsPerfectTwist L then L else 0

variable {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

theorem isBundleFamily_twistedBundle (V : FDComod.{u, u} k H) (L : C.left.Modules)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    DetCohomology.IsBundleFamily (twistedBundle V (perfectTwist L) P) := by
  rw [perfectTwist]
  split_ifs with h
  · exact .inl ⟨(isVectorBundle_associatedBundle P V).tensorObj (h.1.pullback _), h.2⟩
  · exact .inr (Scheme.Modules.isZero_tensorObj _ (Functor.map_isZero _ (isZero_zero _)))

/-- Along a map of families, the comparison of the bundles `V_P ⊗ L`, where `L` is replaced by zero
if it is no perfect twist. -/
def twistedBundleMap (V : FDComod.{u, u} k H) (L : C.left.Modules) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).obj (twistedBundle V (perfectTwist L) b) ⟶
      twistedBundle V (perfectTwist L) a :=
  twistedBundleComparison V (perfectTwist L) φ

instance isIso_twistedBundleMap (V : FDComod.{u, u} k H) (L : C.left.Modules) (φ : a ⟶ b) :
    IsIso (twistedBundleMap V L φ) :=
  inferInstanceAs (IsIso (twistedBundleComparison V (perfectTwist L) φ))

/-- The module `P ↦ D(V_P ⊗ L)` on `Bun_G`, for a representation `V` of `G` and a module `L` on
`C`. The comparison maps are the base change isomorphisms followed by the action of the comparison
of the bundles. On a curve its fibre at a `G`-bundle `P` is the line `det RΓ(C, V_P ⊗ L)`; it is the
inverse image of the determinant bundle of `Bun_{GL(V)}` along the map that `V` induces.

See more: glc-i-construction-functor p.11
See more: beilinson-drinfeld-hitchin p.149
See more: heinloth-uniformization-g-bundles p.21
Convention: `G` is constant and acts on `E = V ⊗ L` through any representation `V`; the inverse image of `L_det` from `Bun_SL(E)` is written out, as `P ↦ det RΓ(C, P ×^G E)`. `L` counts as zero unless it is a vector bundle and `C` a smooth projective curve over an algebraically closed field, or a point. -/
def detCohomologyModule (V : FDComod.{u, u} k H) (L : C.left.Modules) :
    StackModule
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) where
  obj P := detCohomology C.hom P.base (twistedBundle V (perfectTwist L) P)
  map φ := detBaseChange φ.base (isBundleFamily_twistedBundle V L _) ≫
    detCohomologyHom (twistedBundleMap V L φ)
  isIso_map _ := IsIso.comp_isIso' (isIso_detBaseChange _) (isIso_detCohomologyHom _)
  map_comp φ ψ := Scheme.Modules.IsPullbackComp.map_comp
    (isPullbackComp_detBaseChange (rfl : φ.base ≫ ψ.base = (φ ≫ ψ).base)
      (isBundleFamily_twistedBundle V L _) (isBundleFamily_twistedBundle V L _)
      (twistedBundleComparison_comp V (perfectTwist L) φ ψ))
  isQuasicoherent P := (DetCohomology.isInvertible_detCohomology
    (isBundleFamily_twistedBundle V L P).exists_resolution).isQuasicoherent

variable (C)

/-- The fixed line `D(V ⊗ L)` on `Spec k`: the determinant of cohomology of the trivial bundle
with fibre `V`, tensored with `L`. -/
def trivialDet (V : FDComod.{u, u} k H) (L : C.left.Modules) :
    (Spec (CommRingCat.of k)).Modules :=
  detCohomology C.hom (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    (Scheme.Modules.tensorObj (SheafOfModules.free (ULift.{u} (Fin (Module.finrank k V))))
      ((Scheme.Modules.pullback (pullback.fst C.hom (𝟙 (Spec (CommRingCat.of k))))).obj L))

variable {C}

theorem isInvertible_trivialDet_perfectTwist (V : FDComod.{u, u} k H) (L : C.left.Modules) :
    (trivialDet C V (perfectTwist L)).IsInvertible := by
  refine DetCohomology.isInvertible_detCohomology
    (DetCohomology.IsBundleFamily.exists_resolution ?_)
  rw [perfectTwist]
  split_ifs with h
  · exact .inl ⟨(Scheme.Modules.isVectorBundle_freeModule _ _).tensorObj (h.1.pullback _), h.2⟩
  · exact .inr (Scheme.Modules.isZero_tensorObj _ (Functor.map_isZero _ (isZero_zero _)))

instance (V : FDComod.{u, u} k H) (L : C.left.Modules) :
    (Scheme.Modules.dual (trivialDet C V (perfectTwist L))).IsQuasicoherent :=
  (isInvertible_trivialDet_perfectTwist V L).dual.isQuasicoherent

/-- The normalised determinant bundle `P ↦ D(V_P ⊗ L) ⊗ D(V ⊗ L)⁻¹` on `Bun_G`; the inverse of
the line is its dual. For the adjoint representation and `L = O_C` this is the determinant line
bundle `det_G` of `Bun_G`.

See more: glc-i-construction-functor p.11; beilinson-drinfeld-hitchin p.149
See more: glc-i-construction-functor p.9
Convention: the trivial bundle with fibre `V` is taken as the free module of rank `dim V`; the representation `V`, the module `L` and the scheme `C` are any, where the sources fix the representation and take a line bundle on a curve or no twist. As in `detCohomologyModule`, `L` is replaced by zero if it is no perfect twist. -/
def normalisedDet (V : FDComod.{u, u} k H) (L : C.left.Modules) :
    StackModule
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :=
  (detCohomologyModule V L).tensor
    (StackModule.const _ (Scheme.Modules.dual (trivialDet C V (perfectTwist L))))

end ClassicalLanglands.Bun

end

import Canon.AlgebraicGeometry.Prestack.ShvCat
import Canon.DerivedGeometry.Etale
import Canon.DerivedGeometry.PrestackProduct
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.ComplementaryLemmas.ShvCat.RegularModules

/-!
# Gerbes and the 2-Fourier–Mukai transform

A gerbe for the multiplicative group on a product `Y₁ × Y₂` of prestacks gives a functor from
sheaves of categories on `Y₁` to those on `Y₂`: pull back, twist by the gerbe and push forward.

## Main definitions

* `ComplementaryLemmas.GmGerbe Q Y`: gerbes for the multiplicative group on a prestack `Y`.
* `ComplementaryLemmas.GmGerbe.IsTwoFourierMukai G Φ`: `Φ` is the 2-Fourier–Mukai transform given by `G`.
* `ComplementaryLemmas.GmGerbe.IsOfTwoFourierMukaiType G`: this transform is an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {Q : ModuleFunctor k} {Y : Prestack k}

/-- A map `e` of points of a prestack, from a point over an algebra `A` to its restriction to an
algebra `B`, is an *étale covering* if `A ⟶ B` is étale and faithfully flat. -/
def IsEtalePointCover
    (e : Δ[1] ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)) : Prop :=
  let f := ((simplicialPointsOf Y).ι ≫ fst _ _ ≫ Y.proj).app _ (yonedaEquiv e).down
  animatedAlgebras.IsEtale f ∧ animatedAlgebras.IsFaithfullyFlat f

/-- Let `F` and `G` be maps from `B` to `D`, and `q` a map from `D` to a base.  The map `h` is a
*natural equivalence of `F` with `G` over the base* if it is a transformation from `F` to `G` that
has invertible components and lies over the constant transformation.

See more: standard textbooks -/
structure IsNaturalEquivalenceOver {B D S : SSet.{u}} (q : D ⟶ S) (F G : B ⟶ D)
    (h : B ⊗ Δ[1] ⟶ D) : Prop where
  source : ι₀ ≫ h = F
  target : ι₁ ≫ h = G
  over : h ≫ q = fst _ _ ≫ F ≫ q
  invertible : IsInvertibleTransformation h

variable (Q Y) in
/-- The categories of quasi-coherent sheaves at the points of `Y`: at a point over an algebra `A`,
all `A`-modules, as a category on which they act themselves. -/
def quasiCoherentSheaves : SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y) ⟶
    commutativeModules PrLTensor.proj.{u, u + 1} :=
  lift (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y) ≫ Q.functor)
    (SSet.const (NFin.pt 1)) ≫ regularModules PrLTensor.proj

/-- The map `h` is a *trivialisation* of the sheaf of categories `L` along a family `a` of points of
`Y`: an equivalence of the categories of quasi-coherent sheaves there with those of `L`, linear over
the functions. -/
abbrev IsTrivialisation (L : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌) {B : SSet.{u + 2}}
    (a : B ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y))
    (h : B ⊗ Δ[1] ⟶ commutativeModules PrLTensor.proj.{u, u + 1}) : Prop :=
  IsNaturalEquivalenceOver (commutativeModules.proj PrLTensor.proj) (a ≫ quasiCoherentSheaves Q Y)
    (a ≫ ShvCat.family L) h

variable (Q Y) in
/-- A *gerbe for the multiplicative group* `𝔾_m` on a prestack `Y`, that is, a map from `Y` to the
second classifying stack of `𝔾_m`.  It is given by its twisted sheaves: an object of the gerbe over
a point of `Y` is an equivalence of the category of quasi-coherent sheaves there with that of
twisted ones.  Objects exist on an étale covering, they can be restricted, and any two of them are
isomorphic on a covering.  The automorphisms of an object are the invertible functions.

See more: standard textbooks
Convention: only some of the equivalences are objects, as two that differ by a shift are nowhere isomorphic; objects glued from given ones need not be listed. -/
structure GmGerbe where
  /-- The sheaf of categories of quasi-coherent sheaves twisted by the gerbe. -/
  twisted : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌
  /-- The objects of the gerbe over a point `y`, as the equivalences of the category of
  quasi-coherent sheaves with that of twisted ones which they give. -/
  obj (y : Δ[0] ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)) :
    Set (Δ[0] ⊗ Δ[1] ⟶ commutativeModules PrLTensor.proj.{u, u + 1})
  locally_nonempty (y) : ∃ e, stdSimplex.δ 1 ≫ e = y ∧ IsEtalePointCover e ∧
    (obj (stdSimplex.δ 0 ≫ e)).Nonempty
  isTrivialisation {y} {i} : i ∈ obj y → IsTrivialisation twisted y i
  exists_restriction {e} {i} : i ∈ obj (stdSimplex.δ 1 ≫ e) →
    ∃ h, IsTrivialisation twisted e h ∧ stdSimplex.δ 1 ▷ Δ[1] ≫ h = i ∧
      stdSimplex.δ 0 ▷ Δ[1] ≫ h ∈ obj (stdSimplex.δ 0 ≫ e)
  locally_isomorphic {y} {i j} : i ∈ obj y → j ∈ obj y → ∃ e h h',
    stdSimplex.δ 1 ≫ e = y ∧ IsEtalePointCover e ∧
      IsTrivialisation twisted e h ∧ stdSimplex.δ 1 ▷ Δ[1] ≫ h = i ∧
        IsTrivialisation twisted e h' ∧ stdSimplex.δ 1 ▷ Δ[1] ≫ h' = j ∧
          stdSimplex.δ 0 ▷ Δ[1] ≫ h = stdSimplex.δ 0 ▷ Δ[1] ≫ h'

namespace GmGerbe

variable {Y₁ Y₂ : Prestack k} (G : GmGerbe Q (prod Y₁ Y₂))

/-- A functor `Φ` is the *2-Fourier–Mukai transform* given by a gerbe `G` on `Y₁ × Y₂` if it takes
a sheaf of categories on `Y₁` to the push-forward to `Y₂` of its pullback to `Y₁ × Y₂`, twisted by
`G`.  Here the twist is the tensor product `T` with the twisted sheaves of `G`, and the push-forward
`P` is right adjoint to pullback.

See more: Gaitsgory and Raskin, Proof of the geometric Langlands conjecture V, 8.1.2 -/
def IsTwoFourierMukai (Φ : (ShvCat Q Y₁ : SSet.{u + 2}) ⟶ ShvCat Q Y₂) : Prop :=
  ∃ (hS : IsSymmetricMonoidal (shvCatProj Q (prod Y₁ Y₂)))
    (T : (ShvCat Q (prod Y₁ Y₂) : SSet.{u + 2}) ⊗ (ShvCat Q (prod Y₁ Y₂) : SSet.{u + 2}) ⟶
      ShvCat Q (prod Y₁ Y₂))
    (P : (ShvCat Q (prod Y₁ Y₂) : SSet.{u + 2}) ⟶ ShvCat Q Y₂),
    SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, _, hS⟩ T ∧
      IsLeftAdjoint (shvCatPullback Q (prod.snd Y₁ Y₂)) P ∧
      AreNaturallyEquivalent Φ (shvCatPullback Q (prod.fst Y₁ Y₂) ≫
        lift (𝟙 _) (const G.twisted) ≫ T ≫ P)

/-- A gerbe on `Y₁ × Y₂`, or the map to the second classifying stack of `𝔾_m` that it is, is *of
2-Fourier–Mukai type* if its transform is an equivalence from the sheaves of categories on `Y₁` to
those on `Y₂`.

See more: Gaitsgory and Raskin, Proof of the geometric Langlands conjecture V, 8.1.2 -/
def IsOfTwoFourierMukaiType : Prop :=
  ∃ Φ, G.IsTwoFourierMukai Φ ∧ IsEquivalence Φ

end GmGerbe

end ComplementaryLemmas

end

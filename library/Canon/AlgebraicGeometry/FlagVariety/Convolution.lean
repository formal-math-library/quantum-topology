import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Skein.Teichmuller.FockGoncharov.FlagGeneric
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Defs


universe w

noncomputable section
open CategoryTheory ContDiff

set_option quotPrecheck false in
local notation "Vect" => ModuleCat.{0} ℂ

abbrev TopCat.Sheaf.HasDerived {X Y : TopCat.{0}} [HasDerivedCategory.{w} (Y.Sheaf Vect)]
    (Φ : X.Sheaf Vect ⥤ Y.Sheaf Vect) [Φ.PreservesZeroMorphisms] : Prop :=
  (Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

def TopCat.Sheaf.derivedFunctor {X Y : TopCat.{0}} [HasDerivedCategory.{w} (X.Sheaf Vect)]
    [HasDerivedCategory.{w} (Y.Sheaf Vect)] (Φ : X.Sheaf Vect ⥤ Y.Sheaf Vect)
    [Φ.PreservesZeroMorphisms] [HasDerived.{w} Φ] :
    DerivedCategory (X.Sheaf Vect) ⥤ DerivedCategory (Y.Sheaf Vect) :=
  (Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerived
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

namespace FlagVariety

open TopCat.Sheaf

variable {G : Type} [Group G] [TopologicalSpace G] {B : Subgroup G} (P : Subgroup G)

/-- The pairs of distinct points of `G/B` with the same image in `G/P`. The diagonal is left out, as
in the source: for a minimal parabolic subgroup `P` convolution along this set is a generator of the
braid group action, not the composite of the direct and the inverse image along `G/B → G/P`.

See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I, p. 732. -/
def convolutionLocus (h : B ≤ P) : Set (FlagVariety B × FlagVariety B) :=
  {p | Subgroup.quotientMapOfLE h p.1 = Subgroup.quotientMapOfLE h p.2 ∧ p.1 ≠ p.2}

def convolutionProj (h : B ≤ P) (i : Fin 2) :
    TopCat.of (convolutionLocus P h) ⟶ TopCat.of (FlagVariety B) :=
  TopCat.ofHom ⟨fun p => if i = 0 then p.1.1 else p.1.2,
    continuous_if_const _ (fun _ => by fun_prop) (fun _ => by fun_prop)⟩

/-- The direct image in `G/B × G/B` of the constant sheaf on the pairs of distinct points with the
same image in `G/P`. It is the derived direct image, which the source does not say.

See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I, p. 732. -/
def convolutionKernel (h : B ≤ P)
    [HasDerivedCategory.{w} ((TopCat.of (convolutionLocus P h)).Sheaf Vect)]
    [HasDerivedCategory.{w} ((TopCat.of (FlagVariety B × FlagVariety B)).Sheaf Vect)]
    [HasDerived.{w} (pushforward Vect (TopCat.ofHom ⟨_, continuous_subtype_val⟩ :
      TopCat.of (convolutionLocus P h) ⟶ TopCat.of _))] :
    DerivedCategory ((TopCat.of (FlagVariety B × FlagVariety B)).Sheaf Vect) :=
  (derivedFunctor.{w} (pushforward Vect (TopCat.ofHom ⟨_, continuous_subtype_val⟩ :
    TopCat.of (convolutionLocus P h) ⟶ TopCat.of _))).obj
    ((DerivedCategory.singleFunctor _ 0).obj ((constantSheaf _ _).obj (ModuleCat.of ℂ ℂ)))

/-- Convolution with `convolutionKernel`: the inverse image along the first projection of the pairs
of distinct points, followed by the derived direct image along the second one.

See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I, p. 732. -/
def convolutionFunctor (h : B ≤ P)
    [HasDerivedCategory.{w} ((TopCat.of (FlagVariety B)).Sheaf Vect)]
    [HasDerivedCategory.{w} ((TopCat.of (convolutionLocus P h)).Sheaf Vect)]
    [HasDerived.{w} (pullback Vect (convolutionProj P h 0))]
    [HasDerived.{w} (pushforward Vect (convolutionProj P h 1))] :
    DerivedCategory ((TopCat.of (FlagVariety B)).Sheaf Vect) ⥤
      DerivedCategory ((TopCat.of (FlagVariety B)).Sheaf Vect) :=
  derivedFunctor.{w} (pullback Vect (convolutionProj P h 0)) ⋙
    derivedFunctor.{w} (pushforward Vect (convolutionProj P h 1))

def schubertStratum (x : FlagVariety B) : Set (FlagVariety B) := MulAction.orbit B x

variable (B) in
def schubertConstructible [HasDerivedCategory.{w} ((TopCat.of (FlagVariety B)).Sheaf Vect)] :
    ObjectProperty (DerivedCategory ((TopCat.of (FlagVariety B)).Sheaf Vect)) :=
  fun K => DerivedCategory.TStructure.t.bounded K ∧ ∀ (n : ℤ) (x : FlagVariety B),
    ((DerivedCategory.homologyFunctor _ n).obj K).IsLocalSystemOn (schubertStratum x)

variable {G : Type*} [Group G] (B : Subgroup G) (R : Type*) [CommRing R]

def hallHeckeModule : Submodule R (G → R) where
  carrier := {f | ∀ b ∈ B, ∀ b' ∈ B, ∀ g, f (b * g * b') = f g}
  add_mem' hf hg b hb b' hb' x := by simp only [Pi.add_apply, hf b hb b' hb' x, hg b hb b' hb' x]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c f hf b hb b' hb' x := by simp only [Pi.smul_apply, hf b hb b' hb' x]

variable {B R} in
def hallHeckeMul (f g : G → R) : G → R :=
  fun x => ∑ᶠ c : FlagVariety B, f (Quotient.out c) * g ((Quotient.out c)⁻¹ * x)

def hallHeckeBasis (w : G) : G → R := (DoubleCoset.doubleCoset w (B : Set G) B).indicator 1

end FlagVariety

abbrev Matrix.SpecialLinearGroup.typeAHallHecke (n : ℕ) (K : Type*) [Field K] [Fintype K] :=
  FlagVariety.hallHeckeModule (upperBorel (n := Fin n) (R := K)) ℤ

namespace Matrix.SpecialLinearGroup

variable {n : ℕ} {K : Type*} [Field K]

local notation "𝔤𝔩" => Matrix (Fin (n + 1)) (Fin (n + 1))

variable (n K) in
def lowerBandwidth (k : ℕ) : Submodule K (𝔤𝔩 K) where
  carrier := {X | ∀ i j : Fin (n + 1), j.val + k < i.val → X i j = 0}
  add_mem' hX hY i j h := by simp only [add_apply, hX i j h, hY i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c X hX i j h := by simp only [smul_apply, hX i j h, smul_zero]

def FlagVariety.conjAt (x : FlagVariety n K) : 𝔤𝔩 K →ₗ[K] 𝔤𝔩 K :=
  (LinearMap.mulLeft K (((Quotient.out x)⁻¹ : SpecialLinearGroup (Fin (n + 1)) K) : 𝔤𝔩 K)).comp
    (LinearMap.mulRight K ((Quotient.out x : SpecialLinearGroup (Fin (n + 1)) K) : 𝔤𝔩 K))

def FlagVariety.borelAt (x : FlagVariety n K) : Submodule K (𝔤𝔩 K) :=
  (lowerBandwidth n K 0).comap x.conjAt

abbrev FlagVariety.Tangent (x : FlagVariety n K) : Type _ := 𝔤𝔩 K ⧸ x.borelAt

def FlagVariety.canonicalDistribution (x : FlagVariety n K) : Submodule K x.Tangent :=
  ((lowerBandwidth n K 1).comap x.conjAt).map x.borelAt.mkQ

def rightLogDeriv (γ : ℝ → SpecialLinearGroup (Fin (n + 1)) ℝ) (t : ℝ) : 𝔤𝔩 ℝ :=
  Matrix.of (fun i j => deriv (fun s => (γ s : 𝔤𝔩 ℝ) i j) t) * ((γ t)⁻¹ : SpecialLinearGroup _ ℝ)

def FlagVariety.IsIntegralCurve (c : ℝ → FlagVariety n ℝ) : Prop :=
  ∀ t₀ : ℝ, ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ ∃ γ : ℝ → SpecialLinearGroup (Fin (n + 1)) ℝ,
    (∀ i j, ContDiffOn ℝ ∞ (fun s => (γ s : 𝔤𝔩 ℝ) i j) U) ∧
    ∀ t ∈ U, (QuotientGroup.mk (γ t) : FlagVariety n ℝ) = c t ∧
      (c t).borelAt.mkQ (rightLogDeriv γ t) ∈ (c t).canonicalDistribution

/-- The loop `β` in the real flag variety is an **oper**, as the source uses the word: it is smooth
and tangent to the canonical distribution. Nothing is asked of the components of its derivative
along the simple roots. Beilinson and Drinfeld want them to be non-zero, so for them constant loops
are no opers, while here they are.

See more: Fock and Goncharov, Moduli spaces of local systems and higher Teichmüller theory, p. 111. -/
def IsOper (β : AddCircle (1 : ℝ) → FlagVariety n ℝ) : Prop :=
  FlagVariety.IsIntegralCurve (β ∘ ((↑) : ℝ → AddCircle (1 : ℝ)))

end Matrix.SpecialLinearGroup

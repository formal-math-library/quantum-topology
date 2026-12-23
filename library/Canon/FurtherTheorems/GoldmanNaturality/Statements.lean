/-
Outer automorphisms of a surface group and Goldman's symplectic form: statement.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.FurtherTheory.Symplectomorphism
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.GroupTheory.OuterHomology
import Canon.FurtherTheorems.GoldmanNaturality.SymplecticStructure
import Canon.StatementNotions.PairingForm
import Canon.Surface.HomeoModOuterAction
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RepresentationTheory.Invariants

/-!
# Naturality of Goldman's symplectic form: statement

* `FurtherTheorems.GoldmanNaturality.goldmanForm_natural`: the outer automorphisms of the group of a
  closed oriented surface act on the space of classes of representations, and pull Goldman's form
  back to itself or to its negative, as they act on the second homology of the group.  The space
  with its form depends functorially on the Lie group with its invariant form.
-/

open CategoryTheory Goldman groupCohomology
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open Manifold (pullbackTwoForm)
open StatementNotions (IsPairingForm)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.GoldmanNaturality

open Classical in
/-- **Naturality of Goldman's symplectic form.**  Let `S` be a closed connected oriented surface of
genus `g ≥ 1` with fundamental group `π`, and let `B` be a nondegenerate symmetric invariant form on
the Lie algebra of a Lie group `G`.  Let `W` be the set of representations `φ` of `π` in `G` whose
infinitesimal centraliser, the vectors fixed by every `Ad (φ γ)`, is the centre of the Lie algebra.

* An automorphism `α` of `π` carries `φ` to `φ ∘ α⁻¹`.  This commutes with conjugation by elements
  of `G`, and an inner automorphism fixes every conjugacy class, so `Out(π)` acts on the classes.
  The set `W` is invariant.
* The second homology of `π` is infinite cyclic.  All mapping classes of `S`, those that reverse the
  orientation included, form the group `Out(π)` (Nielsen).  The mapping class group of `S`, which
  preserves the orientation, is the subgroup `Out⁺(π)` that acts trivially on second homology.  Let
  `s` be `1` on `Out⁺(π)` and `-1` on the other classes.
* Goldman's form, the cup product of cocycles on the fundamental class, is a symplectic structure on
  the whole space of classes: also at a singular class it is nondegenerate on the Zariski tangent
  space, and on every stratum it is closed.  A class `a` in `Out(π)` multiplies it by `s a`.
* Let `U` be an open part of `W`, invariant under `G` and `Aut(π)`, with a manifold `M` as smooth
  quotient by `G`.  There is exactly one Goldman form on `M`, and it is symplectic.  Each class `a`
  in `Out(π)` acts on `M` by a diffeomorphism that pulls the form back to its product with `s a`.
  So `Out⁺(π)` acts by symplectomorphisms, and if `M` is not empty and of positive dimension, then
  no other class preserves the form.
* Let `f` be a homomorphism from `G` to a Lie group with an invariant form that restricts to `B`
  along `f`.  Composition with `f` commutes with the action of `Out(π)` and carries the Goldman form
  at every representation to the one at its image, and between manifolds of classes as above it
  gives a smooth map that pulls one form back to the other.

Catalogue: qt-thm-w-part-goldman-bracket-skein-quantisation-1
Convention: `π` has the product that runs through the first loop first; the manifolds are Hausdorff. -/
theorem goldmanForm_natural
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G) :
    let π := FundamentalGroup.Concat S x
    let act : MulAut π → (π →* G) → π →* G := fun α φ => φ.comp (α⁻¹ : MulAut π).toMonoidHom
    let W : Set (π →* G) :=
      {φ | Representation.invariants ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ) =
        (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)).toSubmodule}
    let cl : (π →* G) → HomConj π G := HomConj.mk
    let P : Subgroup (OuterMulAut π) := OuterMulAut.secondHomologyFixing π
    let s : OuterMulAut π → ℝ := fun a => if a ∈ P then 1 else -1
    let cup := cupPairing 𝓘(ℝ, E) (π := π) B.form
    (∀ (α : MulAut π) (h : G) (φ : π →* G),
      act α ((MulAut.conj h).toMonoidHom.comp φ) = (MulAut.conj h).toMonoidHom.comp (act α φ)) ∧
    (∀ (a : π) (φ : π →* G), cl (act (MulAut.conj a) φ) = cl φ) ∧
    (∀ (α : MulAut π) (φ : π →* G),
      outAction (QuotientGroup.mk α) (cl φ) = cl (act α φ)) ∧
    (∀ y : HomConj π G, outAction 1 y = y) ∧
    (∀ (a b : OuterMulAut π) (y : HomConj π G),
      outAction (a * b) y = outAction a (outAction b y)) ∧
    (∀ α : MulAut π, ∀ φ ∈ W, act α φ ∈ W) ∧
    Nonempty (groupHomology (Rep.trivial ℤ π ℤ) 2 ≅ ModuleCat.of ℤ ℤ) ∧
    Function.Bijective (MappingClassGroup.toOuterMulAut x) ∧
    Function.Injective (Surface.HomeoMod.outerAction oS x) ∧
    (Surface.HomeoMod.outerAction oS x).range = P ∧
    (∃ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c) ∧
    (∀ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c →
      IsSymplecticStructure 𝓘(ℝ, E) (fun φ => cup φ c) ∧
      ∀ (α : MulAut π) (φ : π →* G)
        (u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))),
        cup (act α φ) c (u ∘ (α⁻¹ : MulAut π)) (v ∘ (α⁻¹ : MulAut π)) =
          s (QuotientGroup.mk α) * cup φ c u v) ∧
    (∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (U : Set (π →* G)) (p : U → M), U ⊆ W → IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p →
      (∀ α : MulAut π, ∀ φ ∈ U, act α φ ∈ U) →
      ∃ (σ : SymplecticForm (𝓡 d) M)
        (Ω : (y : M) → TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y →L[ℝ] ℝ),
        (∀ w, IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B.form p w ↔ w = σ.toFun) ∧
        (∀ y v w, Ω y v w = σ.toFun y ![v, w]) ∧
        ∀ a : OuterMulAut π, ∃ F : M ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ M,
          (∀ φ φ' : U, F (p φ) = p φ' ↔ outAction a (cl φ.1) = cl φ'.1) ∧
          pullbackTwoForm (𝓡 d) (𝓡 d) F σ.toFun = s a • σ.toFun ∧
          (a ∈ P → FurtherTheory.IsSymplectomorphism Ω Ω F) ∧
          (0 < d → Nonempty M → FurtherTheory.IsSymplectomorphism Ω Ω F → a ∈ P)) ∧
    ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      {G' : Type u} [TopologicalSpace G']
      [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
      (B' : LieGroup.OrthogonalStructure 𝓘(ℝ, E') G') (f : G →* G'),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f →
      B'.form.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1).toLinearMap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1).toLinearMap = B.form →
      (∀ (a : OuterMulAut π) (φ φ' : π →* G), outAction a (cl φ) = cl φ' →
        outAction a (HomConj.mk (f.comp φ)) = HomConj.mk (f.comp φ')) ∧
      (∀ (φ : π →* G) (c : π × π →₀ ℤ) (u v : π → GroupLieAlgebra 𝓘(ℝ, E) G),
        cupPairing 𝓘(ℝ, E') B'.form (f.comp φ) c (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1 ∘ u)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f 1 ∘ v) = cup φ c u v) ∧
      ∀ (d d' : ℕ) (M M' : Type u) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
        [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin d')) M']
        [IsManifold (𝓡 d') ∞ M'] (U : Set (π →* G)) (U' : Set (π →* G')) (p : U → M)
        (p' : U' → M') (w : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ)
        (w' : (y : M') → TangentSpace (𝓡 d') y [⋀^Fin 2]→L[ℝ] ℝ),
        IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B.form p w →
        IsPairingForm 𝓘(ℝ, E') (𝓡 d') oS B'.form p' w' →
        (∀ φ ∈ U, f.comp φ ∈ U') →
        ∃ F : M → M', ContMDiff (𝓡 d) (𝓡 d') ∞ F ∧
          (∀ (φ : U) (φ' : U'), φ'.1 = f.comp φ.1 → F (p φ) = p' φ') ∧
          pullbackTwoForm (𝓡 d) (𝓡 d') F w' = w :=
  sorry

end FurtherTheorems.GoldmanNaturality

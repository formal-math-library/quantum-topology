/-
Flips and mapping classes on the principal bundle of an ideal triangulation.
-/
import Canon.FurtherTheorems.PennerBundle
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Surface.Punctured
import Canon.Teichmuller.PositiveDiffeomorphism
import Canon.Teichmuller.TwistCoordinate.DecoratedForm
import Canon.Teichmuller.TwistCoordinate.Orientation
import Canon.Teichmuller.TwoFormPullback
import Canon.TopManifold.OrientationPreserving

/-!
# Flips and mapping classes preserve the two-form and the fibre action

## Main statements

* `FurtherTheorems.PennerBundle.flip_mappingClass_preserve`: what the Ptolemy maps and the maps of the
  mapping classes preserve.
-/

open Teichmuller FurtherTheory

namespace FurtherTheorems.PennerBundle

universe u

variable {S Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Flips and mapping classes preserve the two-form and the fibre action.**  Let `V` be the set
of the `n ≥ 1` punctures of a surface `S` of genus `g` with `2g - 2 + n > 0`, and `τ` the set of the
ideal arcs of an ideal triangulation `T`, which orients `S`.  The space `ℝ_{>0}^τ` has the two-form
of `T` and the action of `ℝ_{>0}^V`.

* Let `σ` arise from `τ` by a flip, so that a Ptolemy move leads from numbers on `τ` to numbers on
  `σ`.  The Ptolemy map `P` from `ℝ_{>0}^τ` to `ℝ_{>0}^σ` is a morphism of the principal bundles
  formed by the orbits.  There are ideal triangulations `T'` with the arcs `σ` that orient `S` as `T`
  does, and `P` pulls the two-form of each of them back to that of `T`.
* For every mapping class `m` the map `ρ` of `ℝ_{>0}^τ` commutes with the action of `ℝ_{>0}^V` up
  to the permutation `π` of the punctures that `m` induces, `ρ (f • x) = (f ∘ π⁻¹) • ρ x`, and it
  preserves the two-form of `T` when `m` preserves the orientation.

Both maps are real-analytic diffeomorphisms, and forms are pulled back along their extensions `Φ`
to real functions.

Catalogue: qt-thm-w-part-penner-decorated-teichmuller-1
Convention: mapping classes of the source preserve the orientation, and only for these is the two-form said to be preserved: the others change its sign; positive charts are continuous charts of local degree one, so that two triangulations have the same ones as soon as they give one orientation. -/
theorem flip_mappingClass_preserve (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) {F : Type} [Fintype F] {τ : Set (IsotopyClass S)} [Fintype τ]
    (T : Surface.IdealTriangulation S F τ) (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) :
    let V := {q : Sbar // q ∉ Set.range ι}
    let Pos := {r : ℝ // 0 < r}
    letI act (σ : Set (IsotopyClass S)) : MulAction (V → Pos) (σ → Pos) := fibreAction ι σ
    let orbit (σ : Set (IsotopyClass S)) : (σ → Pos) → _ :=
      Quotient.mk (MulAction.orbitRel (V → Pos) (σ → Pos))
    (∀ (σ : Set (IsotopyClass S)) [Fintype σ],
      (∃ x y, IsotopyClass.IsPtolemyMove ⟨τ, x⟩ ⟨σ, y⟩) →
      let OrientsAsT {F' : Type} (T' : Surface.IdealTriangulation S F' σ) : Prop :=
        (∀ c : σ, IsotopyClass.mk (T'.edgeSet c) = c) ∧ positiveCharts T' = positiveCharts T
      (∃ (F' : Type) (T' : Surface.IdealTriangulation S F' σ), OrientsAsT T') ∧
      ∃ P : (τ → Pos) → σ → Pos,
        IsPtolemyMap P ∧ IsPositiveAnalyticDiffeomorphism P ∧
        IsPrincipalBundleMorphism (V → Pos) (orbit τ) (orbit σ) P ∧
        (∃ (F' : Type) (_ : Fintype F') (T' : Surface.IdealTriangulation S F' σ),
          (∀ c : σ, IsotopyClass.mk (T'.edgeSet c) = c) ∧ positiveCharts T' = positiveCharts T) ∧
        ∀ (F' : Type) [Fintype F'] (T' : Surface.IdealTriangulation S F' σ),
          (∀ c : σ, IsotopyClass.mk (T'.edgeSet c) = c) → positiveCharts T' = positiveCharts T →
          ∀ Φ : (τ → ℝ) → σ → ℝ, (∀ x c, Φ (fun e => x e) c = P x c) → ∀ (x : τ → Pos) v w,
            pullbackTwoForm Φ (triangleTwoForm T') (fun e => x e) v w =
              triangleTwoForm T (fun e => x e) v w) ∧
    ∃ ρ : Homeomorph.MappingClassGroup S → (τ → Pos) → τ → Pos, ∀ m : S ≃ₜ S,
      IsMappingClassMap ι m (some τ) (ρ (.mk m)) ∧ IsPositiveAnalyticDiffeomorphism (ρ (.mk m)) ∧
      (∃ π : Equiv.Perm V, IsPuncturePermutation ι m π ∧
        ∀ (f : V → Pos) (x : τ → Pos), ρ (.mk m) (f • x) = (f ∘ π.symm) • ρ (.mk m) x) ∧
      ∀ o : TopManifold.Orientation 2 S, o.PreservesOn o m Set.univ →
        ∀ Φ : (τ → ℝ) → τ → ℝ, (∀ x c, Φ (fun e => x e) c = ρ (.mk m) x c) →
          ∀ (x : τ → Pos) v w,
            pullbackTwoForm Φ (triangleTwoForm T) (fun e => x e) v w =
              triangleTwoForm T (fun e => x e) v w :=
  sorry

end FurtherTheorems.PennerBundle

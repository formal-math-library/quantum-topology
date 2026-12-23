/-
The preimage of a regular value of a map between Banach spaces, near one of its points.
-/
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Regular levels of maps between Banach spaces

Let `f` be a map of class `C^r`, `r ≠ 0`, on an open subset of a Banach space `X` with values in a
Banach space `Y`, and `a` a point at which the derivative is surjective with complemented kernel
`K`.  A local diffeomorphism of class `C^r` of `X` carries the level of `f` through `a` onto an
open piece of the slice `K`.  If the derivative is Fredholm of index `n`, then `K` has dimension
`n`; so a regular level of a map of negative index is empty.

## Main results

* `FloerAnalysis.exists_levelChart`: the chart of the level.
* `FloerAnalysis.exists_levelChart_of_isFredholm`: the chart, with the dimension of the slice.
* `FloerAnalysis.regularLevel_eq_empty_of_index_neg`: no regular points in negative index.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace FloerAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Where all derivatives have negative index, a level without critical points is empty. -/
theorem regularLevel_eq_empty_of_index_neg {U : Set X} {f : X → Y} {n : ℤ} (hn : n < 0)
    (hind : ∀ x ∈ U, LinearMap.index (fderiv ℝ f x : X →ₗ[ℝ] Y) = n) {c : Y}
    (hc : ∀ x ∈ U, f x = c → Function.Surjective (fderiv ℝ f x)) : U ∩ f ⁻¹' {c} = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := LinearMap.index_of_surjective (f := (fderiv ℝ f x : X →ₗ[ℝ] Y)) (hc x hx.1 hx.2)
  rw [hind x hx.1] at h
  omega

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Chart of a regular level.**  Near a point `a` at which the derivative of `f` is surjective
with complemented kernel, a local diffeomorphism `Φ` of class `C^r`, zero at `a`, maps the level
of `f` through `a` onto the slice by the kernel. -/
theorem exists_levelChart {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set X} (hU : IsOpen U) {f : X → Y}
    (hf : ContDiffOn ℝ r f U) {a : X} (ha : a ∈ U) (hsurj : Function.Surjective (fderiv ℝ f a))
    (hker : (fderiv ℝ f a).ker.ClosedComplemented) :
    ∃ Φ : OpenPartialHomeomorph X X,
      a ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ a = 0 ∧
      ContDiffOn ℝ r Φ Φ.source ∧ ContDiffOn ℝ r Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, Function.Surjective (fderiv ℝ f x)) ∧
      (∀ x ∈ Φ.source, f x = f a ↔ Φ x ∈ (fderiv ℝ f a).ker) ∧
      Φ '' (Φ.source ∩ f ⁻¹' {f a}) = Φ.target ∩ (fderiv ℝ f a).ker := by
  set L := fderiv ℝ f a with hLdef
  have hrange : L.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  obtain ⟨Φ₀, haΦ, hΦU, hΦ, hΦsymm, hΦ₁, hΦa, hΦsurj⟩ :=
    exists_straightening hr hU hf ha hrange hker
  obtain ⟨e, he₁, -⟩ := exists_kerProdEquiv L hrange hker
  -- translate `(f a, 0)` to the origin and return to `X` by the linear equivalence
  let τ : Y × L.ker ≃ₜ X := (Homeomorph.subRight (f a, (0 : L.ker))).trans e.symm.toHomeomorph
  let Φ : OpenPartialHomeomorph X X := Φ₀.transHomeomorph τ
  have hsrc : Φ.source = Φ₀.source := by rfl
  have hmem : ∀ p : Y × L.ker, τ p ∈ L.ker ↔ p.1 = f a := by
    intro p
    change L (e.symm (p - (f a, 0))) = 0 ↔ _
    rw [← he₁, e.apply_symm_apply]
    exact sub_eq_zero
  have hlevel : ∀ x ∈ Φ.source, f x = f a ↔ Φ x ∈ L.ker := by
    intro x hx
    rw [hsrc] at hx
    exact (by rw [hΦ₁ x hx] : (Φ₀ x).1 = f a ↔ f x = f a).symm.trans (hmem (Φ₀ x)).symm
  refine ⟨Φ, by rwa [hsrc], by rwa [hsrc], ?_, ?_, ?_, by rwa [hsrc], hlevel, ?_⟩
  · change e.symm (Φ₀ a - (f a, 0)) = 0
    rw [hΦa, sub_self, map_zero]
  · rw [hsrc]
    exact e.symm.contDiff.comp_contDiffOn (hΦ.sub contDiffOn_const)
  · exact hΦsymm.comp (f := fun b => e b + (f a, 0))
      (e.contDiff.add contDiff_const).contDiffOn (fun b hb => hb)
  · ext b
    constructor
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      exact ⟨Φ.map_source hx, (hlevel x hx).1 hfx⟩
    · rintro ⟨hb, hbK⟩
      refine ⟨Φ.symm b, ⟨Φ.map_target hb, ?_⟩, Φ.right_inv hb⟩
      refine (hlevel _ (Φ.map_target hb)).2 ?_
      rw [Φ.right_inv hb]
      exact hbK

/-- **Chart of a regular level of a Fredholm map.**  At a point where the derivative is surjective
and Fredholm of index `n`, the slice of the chart is a subspace of dimension `n`. -/
theorem exists_levelChart_of_isFredholm {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set X} (hU : IsOpen U)
    {f : X → Y} (hf : ContDiffOn ℝ r f U) {a : X} (ha : a ∈ U)
    (hfred : (fderiv ℝ f a).IsFredholm) {n : ℤ}
    (hind : LinearMap.index (fderiv ℝ f a : X →ₗ[ℝ] Y) = n)
    (hsurj : Function.Surjective (fderiv ℝ f a)) :
    ∃ (K : Submodule ℝ X) (Φ : OpenPartialHomeomorph X X),
      FiniteDimensional ℝ K ∧ (finrank ℝ K : ℤ) = n ∧ K.ClosedComplemented ∧
      a ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ a = 0 ∧
      ContDiffOn ℝ r Φ Φ.source ∧ ContDiffOn ℝ r Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, f x = f a ↔ Φ x ∈ K) ∧
      Φ '' (Φ.source ∩ f ⁻¹' {f a}) = Φ.target ∩ K := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅, -, h₆, h₇⟩ :=
    exists_levelChart hr hU hf ha hsurj hfred.closedComplemented_ker
  exact ⟨_, Φ, hfred.finite_ker, (LinearMap.index_of_surjective (f := (fderiv ℝ f a : X →ₗ[ℝ] Y)) hsurj).symm.trans hind,
    hfred.closedComplemented_ker, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

end FloerAnalysis

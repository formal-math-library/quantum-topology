/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComparisonTheorems.PennerAnalytic.CurveLengths
import Canon.Lemmas.Checks.Surface.Triangulable
import Canon.Lemmas.Teichmuller.Penner.MappingClassAction
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Teichmuller.PtolemyComposite
import Mathlib.Algebra.Order.Positive.Ring

/-!
# Changes of triangulation in lambda lengths

The lambda lengths `exp (δ / 2)` of a decorated metric on two ideal triangulations are joined by a
composite of Ptolemy maps `f = (a c + b d) / e` along flips, and those on the second are analytic
functions of those on the first.  Ptolemy's relation is homogeneous, so it does not see the factor
`√2` that some authors give to lambda lengths.

## Main statements

* `ComparisonTheorems.PennerAnalytic.isPtolemyComposite_pennerCoordinate_iff`,
  `ComparisonTheorems.PennerAnalytic.isPtolemyComposite_range_iff`: the composites.
* `ComparisonTheorems.PennerAnalytic.exists_analyticOnNhd_pennerCoordinate`: the change is analytic.
* `ComparisonTheorems.PennerAnalytic.exists_idealTriangulation`: ideal triangulations exist.
-/

open Topology Teichmuller Teichmuller.IsotopyClass

noncomputable section

namespace ComparisonTheorems.PennerAnalytic

universe u

variable {S : Type u} {Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar}
  {g k : ℕ} {F K : Type*}

/-- The numbers on a family of classes, all multiplied by `s`. -/
def scaleWeights (s : {r : ℝ // 0 < r}) (a : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}) :
    Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r} :=
  ⟨a.1, fun c => s * a.2 c⟩

/-- The number on a class is multiplied by `s`. -/
theorem weightValue_scaleWeights (s : {r : ℝ // 0 < r})
    (a : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}) (c : IsotopyClass S) :
    weightValue (scaleWeights s a) c = s * weightValue a c := by
  by_cases h : c ∈ a.1
  · have h' : c ∈ (scaleWeights s a).1 := h
    rw [weightValue, weightValue, dif_pos h, dif_pos h']
    rfl
  · have h' : c ∉ (scaleWeights s a).1 := h
    rw [weightValue, weightValue, dif_neg h, dif_neg h', mul_zero]

/-- **Ptolemy moves are homogeneous.** -/
theorem isPtolemyMove_scaleWeights (s : {r : ℝ // 0 < r})
    {a b : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}} (h : IsPtolemyMove a b) :
    IsPtolemyMove (scaleWeights s a) (scaleWeights s b) := by
  obtain ⟨F, E, T, T', f₁, f₂, k₁, k₂, x, y, hne, hex, ha, hb, hx, hy, hother, hdiag⟩ := h
  refine ⟨F, E, T, T', f₁, f₂, k₁, k₂, fun e => s * x e, fun e => s * y e, hne, hex, ha, hb,
    fun e => ?_, fun e => ?_, fun e he => ?_, ?_⟩
  · rw [weightValue_scaleWeights, hx]
  · rw [weightValue_scaleWeights, hy]
  · exact congrArg ((s : ℝ) * ·) (hother e he)
  · have hs : (s : ℝ) ≠ 0 := s.2.ne'
    simp only [hdiag]
    rw [← mul_div_assoc, ← mul_div_mul_left _ _ hs]
    ring_nf

/-- Composites of Ptolemy maps are homogeneous. -/
theorem isPtolemyComposite_scaleWeights (s : {r : ℝ // 0 < r})
    {a b : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}} (h : IsPtolemyComposite a b) :
    IsPtolemyComposite (scaleWeights s a) (scaleWeights s b) :=
  Relation.ReflTransGen.lift (scaleWeights s) (fun _ _ h => isPtolemyMove_scaleWeights s h) _ _ h

/-- **The change of triangulation.**  Composites of Ptolemy maps send the lambda lengths of a
decorated metric on one ideal triangulation to exactly its lambda lengths on the other. -/
theorem isPtolemyComposite_pennerCoordinate_iff (hS : Surface.IsPuncturedSurface j g k)
    {σ τ : Set (IsotopyClass S)} (hσ : IsIdealTriangulation σ) (hτ : IsIdealTriangulation τ)
    (x : DecoratedSpace j) {y : σ → {r : ℝ // 0 < r}}
    (hy : ∀ A (hA : IsotopyClass.mk A ∈ σ), (y ⟨_, hA⟩ : ℝ) = DecoratedSpace.pennerCoordinate x A)
    (z : τ → {r : ℝ // 0 < r}) :
    IsPtolemyComposite ⟨σ, y⟩ ⟨τ, z⟩ ↔
      ∀ A (hA : IsotopyClass.mk A ∈ τ), (z ⟨_, hA⟩ : ℝ) = DecoratedSpace.pennerCoordinate x A := by
  have hptol : DecoratedSpace.HasPtolemyRelation j := fun _ _ _ T T' _ _ _ _ hne hex p =>
    DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hex p
  let s : {r : ℝ // 0 < r} := ⟨Real.sqrt 2, Real.sqrt_pos.2 two_pos⟩
  let s' : {r : ℝ // 0 < r} := ⟨(Real.sqrt 2)⁻¹, inv_pos.2 (Real.sqrt_pos.2 two_pos)⟩
  have hs : ∀ {υ : Set (IsotopyClass S)} (w : υ → {r : ℝ // 0 < r}),
      scaleWeights s' (scaleWeights s ⟨υ, w⟩) = ⟨υ, w⟩ := fun w => by
    refine congrArg (Sigma.mk _) (funext fun c => Subtype.ext ?_)
    exact inv_mul_cancel_left₀ s.2.ne' _
  have hval : ∀ {υ : Set (IsotopyClass S)} (w : υ → {r : ℝ // 0 < r}),
      (∀ A (hA : IsotopyClass.mk A ∈ υ),
        (w ⟨_, hA⟩ : ℝ) = DecoratedSpace.pennerCoordinate x A) ↔
        (fun c => s * w c) = DecoratedSpace.lambdaCoord υ x := by
    refine fun {υ} w => ⟨fun h => funext fun c => ?_, fun h A hA => ?_⟩
    · obtain ⟨c, hc⟩ := c
      obtain ⟨A, rfl⟩ := Quot.exists_rep c
      refine Subtype.ext (Eq.trans ?_ (DecoratedSpace.coe_lambdaCoord hS υ x hc).symm)
      exact congrArg (Real.sqrt 2 * ·) (h A hc)
    · have h1 := congrArg Subtype.val (congrFun h ⟨_, hA⟩)
      rw [DecoratedSpace.coe_lambdaCoord hS υ x hA] at h1
      exact mul_left_cancel₀ s.2.ne' h1
  have key : IsPtolemyComposite (scaleWeights s ⟨σ, y⟩) (scaleWeights s ⟨τ, z⟩) ↔
      (fun c => s * z c) = DecoratedSpace.lambdaCoord τ x := by
    rw [← DecoratedSpace.reflTransGen_isPtolemyMove_iff hS hptol hσ hτ x,
      DecoratedSpace.lambdaPoint, ← (hval y).1 hy]
    rfl
  rw [hval z, ← key]
  refine ⟨isPtolemyComposite_scaleWeights s, fun h => ?_⟩
  have := isPtolemyComposite_scaleWeights s' h
  rwa [hs, hs] at this

/-- The classes of the edges of an ideal triangulation, whatever the indices of faces and edges. -/
theorem isIdealTriangulation_range (T : Surface.IdealTriangulation S F K) :
    IsIdealTriangulation (Set.range fun e => IsotopyClass.mk (T.edgeSet e)) := by
  have : Finite F := T.finite_faces
  have : Finite K := T.finite_edges
  obtain ⟨m, ⟨α⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨N, ⟨σ⟩⟩ := Finite.exists_equiv_fin K
  refine ⟨Fin m, Fin N, T.reindexBoth α.symm σ.symm, ?_⟩
  simp only [Surface.IdealTriangulation.reindexBoth_edgeSet]
  exact (σ.symm.surjective.range_comp fun e => IsotopyClass.mk (T.edgeSet e)).symm

/-- Numbers on the classes of the edges that are lambda lengths of the edges are lambda lengths of
all members of the classes. -/
theorem eq_pennerCoordinate_of_forall_edgeSet (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K)
    (a : Set.range (fun e => IsotopyClass.mk (T.edgeSet e)) → {r : ℝ // 0 < r})
    {x : DecoratedSpace j}
    (h : ∀ e, (a ⟨_, e, rfl⟩ : ℝ) = DecoratedSpace.pennerCoordinate x (T.edgeSet e)) (A : Set S)
    (hA : IsotopyClass.mk A ∈ Set.range fun e => IsotopyClass.mk (T.edgeSet e)) :
    (a ⟨_, hA⟩ : ℝ) = DecoratedSpace.pennerCoordinate x A := by
  obtain ⟨e, he⟩ := id hA
  have h1 : a ⟨_, hA⟩ = a ⟨_, e, rfl⟩ := congrArg a (Subtype.ext he.symm)
  rw [h1, h e, DecoratedSpace.pennerCoordinate, DecoratedSpace.pennerCoordinate,
    DecoratedSpace.signedLength_eq_of_mk_eq hS x he]

/-- **The change of triangulation on two given triangulations.**  Composites of Ptolemy maps join
positive numbers on the classes of the edges exactly when both are lambda lengths of one decorated
metric. -/
theorem isPtolemyComposite_range_iff {F' K' : Type*} (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K) (T' : Surface.IdealTriangulation S F' K')
    (a : Set.range (fun e => IsotopyClass.mk (T.edgeSet e)) → {r : ℝ // 0 < r})
    (b : Set.range (fun e => IsotopyClass.mk (T'.edgeSet e)) → {r : ℝ // 0 < r}) :
    IsPtolemyComposite ⟨_, a⟩ ⟨_, b⟩ ↔ ∃ x : DecoratedSpace j,
      (∀ e, (a ⟨_, e, rfl⟩ : ℝ) = DecoratedSpace.pennerCoordinate x (T.edgeSet e)) ∧
        ∀ e, (b ⟨_, e, rfl⟩ : ℝ) = DecoratedSpace.pennerCoordinate x (T'.edgeSet e) := by
  constructor
  · intro h
    obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength hS T
    obtain ⟨x, hx⟩ := Φ.surjective fun e => a ⟨_, e, rfl⟩
    have ha : ∀ e, (a ⟨_, e, rfl⟩ : ℝ) = DecoratedSpace.pennerCoordinate x (T.edgeSet e) :=
      fun e => (congrArg (fun v => (v e : ℝ)) hx).symm.trans (hΦ x e)
    exact ⟨x, ha, fun e => (isPtolemyComposite_pennerCoordinate_iff hS
      (isIdealTriangulation_range T) (isIdealTriangulation_range T') x
      (eq_pennerCoordinate_of_forall_edgeSet hS T a ha) b).1 h _ _⟩
  · rintro ⟨x, ha, hb⟩
    exact (isPtolemyComposite_pennerCoordinate_iff hS (isIdealTriangulation_range T)
      (isIdealTriangulation_range T') x (eq_pennerCoordinate_of_forall_edgeSet hS T a ha) b).2
      (eq_pennerCoordinate_of_forall_edgeSet hS T' b hb)

/-- **The change of triangulation is analytic.** -/
theorem exists_analyticOnNhd_pennerCoordinate [Fintype K] (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S F K) (A : Set S) :
    ∃ G : (K → ℝ) → ℝ, AnalyticOnNhd ℝ G {y | ∀ e, 0 < y e} ∧ ∀ x : DecoratedSpace j,
      DecoratedSpace.pennerCoordinate x A =
        G fun e => DecoratedSpace.pennerCoordinate x (T.edgeSet e) := by
  obtain ⟨t, ht, hx⟩ := DecoratedSpace.exists_isLaurent_exp_signedLength hS T A
  exact ⟨t, analyticOnNhd_of_isLaurent ht, hx⟩

/-- **A punctured surface of negative Euler characteristic has an ideal triangulation.** -/
theorem exists_idealTriangulation (hS : Surface.IsPuncturedSurface j g k) (hk : 1 ≤ k)
    (hgk : 2 < 2 * g + k) : ∃ F E : Type, Nonempty (Surface.IdealTriangulation S F E) :=
  (Checks.Triangulable.nonempty_idealTriangulation_iff hS.isOfType).2 ⟨hk, by omega⟩

end ComparisonTheorems.PennerAnalytic

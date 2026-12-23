/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Family
import Canon.Bridge.Proofs.MullerBasisProof.Normal.MemberDiagram
import Canon.Lemmas.Skein.MullerBasisProof.Corners.NormalCorners
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers

/-!
# The totals of a diagram

The curves and arcs of an input of fans have *totals* `tot` when their closing is normalised to a
system with `tot l` points on the edge with the old label `l`.  The class of a diagram over
such an input depends only on its totals and on the states of the strands, with the states `+`
it is that of a plus normal tangle of the type `(tot, 0)`, and the arcs around the fan of a cusp
on the boundary are read off the totals: they are those whose rank on the side leaving the cusp
is less than half the excess of the totals at all corners of the fan.

## Main definitions

* `Surface.cornerExcess`: the excess of edge numbers at a corner, twice its corner number.
* `Surface.ClosurePattern.HasTotals`: the totals of the curves and arcs of an input of fans.

## Main statements

* `Surface.ClosurePattern.IsFanInput.exists_hasTotals`, `Surface.ClosurePattern.HasTotals.num_eq`.
* `Surface.ClosurePattern.HasTotals.mk_eq_mk`: the class depends on the totals and the states.
* `Surface.ClosurePattern.HasTotals.exists_isPlusNormal`: the states `+`.
* `Surface.ClosurePattern.HasTotals.exists_fanPath_iff`: the arcs around a fan.
-/

universe u t

open scoped Manifold ContDiff unitInterval
open Set Skein

noncomputable section

namespace Surface

/-- The excess of edge numbers at a corner `(f, k)`: the sum of the numbers of the two sides of
the corner less that of the third side. -/
def cornerExcess {F E : Type*} (side : F → Fin 3 → E) : (E → ℤ) →+ F × Fin 3 → ℤ where
  toFun ν c := ν (side c.1 c.2) + ν (side c.1 (c.2 + 2)) - ν (side c.1 (c.2 + 1))
  map_zero' := by
    funext c
    simp
  map_add' ν ν' := by
    funext c
    simp only [Pi.add_apply]
    ring

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  [Finite F] {P : ClosurePattern side₀} {n m : ℕ} {e : Fin m × Bool ≃ P.End}
  {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {tot : E → ℕ}

/-- The curves `c` and arcs `γ` of an input of fans *have the totals* `tot`: a closing of them is
freely homotopic to a normal system which closes curves and arcs of the surface homotopic to
them, running with constant speed in it, and has `tot l` points on the edge of the old label
`l`. -/
structure HasTotals (hsurj : ∀ e, ∃ f k, side₀ f k = e) (c : Fin n → ℝ → IdealRealization side₀)
    (γ : Fin m → ℝ → IdealRealization side₀) (e : Fin m × Bool ≃ P.End) (tot : E → ℕ) : Prop where
  /-- The curves and arcs are an input of fans. -/
  isFanInput : P.IsFanInput hsurj c γ e
  /-- The normal closing. -/
  exists_closing : ∃ (N : ℕ) (U U' : Fin N → ℝ → IdealRealization P.side)
    (β : P.StrandArc → ℝ → ModelTriangle.{u}) (c' : Fin n → ℝ → IdealRealization side₀)
    (γ' : Fin m → ℝ → IdealRealization side₀),
    P.IsClosing e c γ U β ∧ P.IsClosing e c' γ' U' β ∧ (P.triangulation hsurj).IsNormalSystem U' ∧
      (∀ i, LoopHomotopic (U i) (U' i)) ∧
      (∀ k b, γ' k (endParam b) = γ k (endParam b)) ∧
      (∀ k, (∃ (i : Fin N) (s₀ d : ℝ), d ≠ 0 ∧
          ∀ x ∈ Icc (0 : ℝ) 1, P.incl (γ' k x) = U' i (s₀ + x * d)) ∧
        ∃ G : ℝ × ℝ → IdealRealization side₀, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) = γ' k x) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1) ∧
      ∀ l, ((⋃ i, range (U' i)) ∩ (P.triangulation hsurj).edgeSet (Label.old l)).ncard = tot l

variable {hsurj : ∀ e, ∃ f k, side₀ f k = e}

/-- An input of fans without trivial components has totals. -/
theorem IsFanInput.exists_hasTotals (h : P.IsFanInput hsurj c γ e)
    (harc : ¬ ∃ (k : Fin m) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) ∈ sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1)
    (hloop : ¬ ∃ (j : Fin n) (x : IdealRealization side₀), LoopHomotopic (c j) fun _ => x) :
    ∃ tot, HasTotals hsurj c γ e tot := by
  obtain ⟨N, U, U', β, c', γ', hC, hC', hn, hH, hend, hhom⟩ := h.exists_isClosing_normal harc hloop
  exact ⟨_, h, N, U, U', β, c', γ', hC, hC', hn, hH, hend, hhom, fun l => rfl⟩

namespace HasTotals

/-- The numbers of the ends on the boundary sides are the totals there. -/
theorem num_eq (h : HasTotals hsurj c γ e tot) (b : BoundarySide side₀) :
    P.num b = tot (side₀ b.1.1 b.1.2) := by
  obtain ⟨N, U, U', β, c', γ', -, hC', -, -, -, -, htot⟩ := h.exists_closing
  rw [← htot]
  exact (hC'.ncard_inter_edgeSet_old hsurj b).symm

/-- **The class depends only on the totals and on the states of the strands.** -/
theorem mk_eq_mk {n₁ m₁ : ℕ} {e₁ : Fin m₁ × Bool ≃ P.End}
    {c₁ : Fin n₁ → ℝ → IdealRealization side₀} {γ₁ : Fin m₁ → ℝ → IdealRealization side₀}
    (h : HasTotals hsurj c γ e tot) (h₁ : HasTotals hsurj c₁ γ₁ e₁ tot) (R : Type*) [CommRing R]
    (r : Rˣ) (s : P.End → ℤˣ)
    {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i))
    (hζp : ∀ i, Function.Periodic (ζ i) 1) (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1))
    (hT : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c i) (ζ i) ρ) (fun k => verticalBand (γ k) (η k) ρ))
    (hord : ∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      η q'.1 (endParam q'.2) < η q.1 (endParam q.2))
    {ζ₁ : Fin n₁ → ℝ → ℝ} {η₁ : Fin m₁ → ℝ → ℝ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hζ₁ : ∀ i, ContDiff ℝ ∞ (ζ₁ i)) (hζp₁ : ∀ i, Function.Periodic (ζ₁ i) 1)
    (hη₁ : ∀ k, ContDiffOn ℝ ∞ (η₁ k) (Icc 0 1))
    (hT₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c₁ i) (ζ₁ i) ρ₁) (fun k => verticalBand (γ₁ k) (η₁ k) ρ₁))
    (hord₁ : ∀ q q' : Fin m₁ × Bool, (e₁ q).1 = (e₁ q').1 → ((e₁ q).2 : ℕ) < (e₁ q').2 →
      η₁ q'.1 (endParam q'.2) < η₁ q.1 (endParam q.2)) :
    StatedSkein.mk (orientation (side := side₀)) R r
        (StatedTangle.ofParam hT fun k b => s (e (k, b))) =
      StatedSkein.mk (orientation (side := side₀)) R r
        (StatedTangle.ofParam hT₁ fun k b => s (e₁ (k, b))) := by
  have := (P.triangulation hsurj).t2Space
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  have hχ := IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs₀.out
  obtain ⟨Φ, hΦ⟩ := P.exists_linearMap_forall_mk_eq_apply_curveClass hsurj R r s
  obtain ⟨N, U, U', β, c', γ', hC, hC', hn, hH, hend, -, htot⟩ := h.exists_closing
  obtain ⟨N₁, U₁, U₁', β₁, c₁', γ₁', hC₁, hC₁', hn₁, hH₁, hend₁, -, htot₁⟩ := h₁.exists_closing
  obtain ⟨hcl, -⟩ := hC'.exists_isPlusNormal hsurj hn hχ fun q q' hb hlt => by
    rw [hend, hend]
    exact h.isFanInput.sidePos_lt hb hlt
  obtain ⟨hcl₁, -⟩ := hC₁'.exists_isPlusNormal hsurj hn₁ hχ fun q q' hb hlt => by
    rw [hend₁, hend₁]
    exact h₁.isFanInput.sidePos_lt hb hlt
  have hk := IsClosed.eq_of_old _ hcl hcl₁ fun l => by simp only [htot, htot₁]
  rw [hΦ hC hρ hζ hζp hη hT hord, hΦ hC₁ hρ₁ hζ₁ hζp₁ hη₁ hT₁ hord₁,
    curveClass_eq_of_loopHomotopic hsurj hC.isCurveSystem hn hH,
    curveClass_eq_of_loopHomotopic hsurj hC₁.isCurveSystem hn₁ hH₁]
  exact congrArg Φ (IdealTriangulation.IsNormalCurve.curveClass_eq hlam R (r ^ 2)
    ⟨N, U', hn, rfl, fun l => rfl⟩ ⟨N₁, U₁', hn₁, rfl, fun l => congrFun hk l⟩)

/-- **The class with all states `+`** is that of a plus normal tangle of the type `(tot, 0)`. -/
theorem exists_isPlusNormal (h : HasTotals hsurj c γ e tot)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i))
    (hζp : ∀ i, Function.Periodic (ζ i) 1) (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1))
    (hT : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c i) (ζ i) ρ) (fun k => verticalBand (γ k) (η k) ρ))
    (hord : ∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) :
    ∃ X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀),
      IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ X (fun l => (tot l, 0)) ∧
      X.1.2 (-1) = ∅ ∧ (IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' X.1.1) ∧
        (∀ z, {h : ℝ | (z, h) ∈ X.1.1}.OrdConnected) ∧
        X.IsPositivelyOrdered (orientation (side := side₀))) ∧
      ∀ (R : Type*) [CommRing R] (r : Rˣ),
        StatedSkein.mk (orientation (side := side₀)) R r
            (StatedTangle.ofParam hT fun _ _ => (1 : ℤˣ)) =
          StatedSkein.mk (orientation (side := side₀)) R r X := by
  obtain ⟨N, U, U', β, c', γ', hC, hC', hn, hH, hend, -, htot⟩ := h.exists_closing
  obtain ⟨-, ζ', η', hζ', hζp', hη', h', hord', hν, hneg, gC, hmono, hB⟩ :=
    hC'.exists_isPlusNormal hsurj hn hχ fun q q' hb hlt => by
      rw [hend, hend]
      exact h.isFanInput.sidePos_lt hb hlt
  simp only [htot] at hν
  have hproj : Prod.fst '' (StatedTangle.ofParam h' fun _ _ => (1 : ℤˣ)).1.1 =
      P.incl ⁻¹' ⋃ i, range (U' i) := by
    rw [hB]
    ext z
    exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp.1, fun hz => ⟨(z, gC (P.incl z)), ⟨hz, by simp⟩, rfl⟩⟩
  refine ⟨_, hν, hneg, ⟨hproj ▸ isSimpleDiagram_preimage_incl (hsurj := hsurj)
      (⟨N, U', hn, rfl, fun l => rfl⟩ :
        (P.triangulation hsurj).IsNormalCurve (⋃ i, range (U' i)) fun l =>
          (((⋃ i, range (U' i)) ∩ (P.triangulation hsurj).edgeSet l).ncard : ℤ)),
      ordConnected_of_preimage_incl hB, isPositivelyOrdered_of_preimage_incl hsurj hmono hB⟩,
    fun R _ r => ?_⟩
  have := (P.triangulation hsurj).t2Space
  obtain ⟨Φ, hΦ⟩ := P.exists_linearMap_forall_mk_eq_apply_curveClass hsurj R r fun _ => 1
  rw [hΦ hC' one_pos hζ' hζp' hη' h' hord', hΦ hC hρ hζ hζp hη hT hord,
    curveClass_eq_of_loopHomotopic hsurj hC.isCurveSystem hn hH]

/-- The totals have non-negative even excesses. -/
theorem exists_cornerExcess_eq (h : HasTotals hsurj c γ e tot) (a : F × Fin 3) :
    ∃ x : ℕ, cornerExcess side₀ (fun l => (tot l : ℤ)) a = 2 * x := by
  obtain ⟨N, U, U', β, c', γ', -, -, hn, -, -, -, htot⟩ := h.exists_closing
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  obtain ⟨x, hx⟩ := IdealTriangulation.IsNormalCurve.exists_cornerNumbers hlam
    (⟨N, U', hn, rfl, fun l => rfl⟩ :
      (P.triangulation hsurj).IsNormalCurve (⋃ i, range (U' i)) fun l =>
        (((⋃ i, range (U' i)) ∩ (P.triangulation hsurj).edgeSet l).ncard : ℤ))
  have key : ∀ j, (tot (side₀ a.1 j) : ℤ) = x (Sum.inl a.1) j + x (Sum.inl a.1) (j + 1) :=
    fun j => by rw [← hx, ← htot]; rfl
  refine ⟨x (Sum.inl a.1) a.2, ?_⟩
  change (tot (side₀ a.1 a.2) : ℤ) + tot (side₀ a.1 (a.2 + 2)) - tot (side₀ a.1 (a.2 + 1)) = _
  rw [key, key, key, add_assoc a.2 2 1, add_assoc a.2 1 1,
    show (2 + 1 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl, add_zero]
  ring

/-- **The arcs around a fan.**  An arc, read from an end of rank `r` on the side which leaves a
cusp, is homotopic with fixed ends to a path around the fan of the cusp exactly when `2 r` is
less than the excesses of the totals at the corners of the fan; then its other end has the
number `r` on the last side of the fan. -/
theorem exists_fanPath_iff (h : HasTotals hsurj c γ e tot) (q : Fin m × Bool)
    {c₀ : (F ⊕ F) × Fin 3} {n' : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
    (hfan : IsBoundaryFan hs₀.out c₀ n' a k) (hb : (e q).1.1 = (a 0, k 0)) {r : ℕ}
    (hr : r + (e q).2 + 1 = P.num (e q).1) :
    ((∀ i < n', 2 * (r : ℤ) < cornerExcess side₀ (fun l => (tot l : ℤ)) (a i, k i)) →
      (∃ (g : ℝ → IdealRealization side₀) (h₁ h₂ : C(I, IdealRealization side₀)),
        IsFanPath side₀ n' a k g ∧ (∀ s : I, h₁ s = g s) ∧
          (∀ s : I, h₂ s = IdealTriangulation.arcEnd γ q s) ∧ h₁.HomotopicRel h₂ {0, 1}) ∧
      (e (q.1, !q.2)).1.1 = (a (n' - 1), k (n' - 1) + 2) ∧ ((e (q.1, !q.2)).2 : ℕ) = r) ∧
    ∀ (g : ℝ → IdealRealization side₀) (h₁ h₂ : C(I, IdealRealization side₀)),
      IsFanPath side₀ n' a k g → (∀ s : I, h₁ s = g s) →
        (∀ s : I, h₂ s = IdealTriangulation.arcEnd γ q s) → h₁.HomotopicRel h₂ {0, 1} →
          ∀ i < n', 2 * (r : ℤ) < cornerExcess side₀ (fun l => (tot l : ℤ)) (a i, k i) := by
  obtain ⟨N, U, U', β, c', γ', -, hC', hn, -, hend, hhom, htot⟩ := h.exists_closing
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  obtain ⟨x, hx⟩ := IdealTriangulation.IsNormalCurve.exists_cornerNumbers hlam
    (⟨N, U', hn, rfl, fun l => rfl⟩ :
      (P.triangulation hsurj).IsNormalCurve (⋃ i, range (U' i)) fun l =>
        (((⋃ i, range (U' i)) ∩ (P.triangulation hsurj).edgeSet l).ncard : ℤ))
  have hx' : ∀ f j, ((P.triangulation hsurj).sideParams (⋃ i, range (U' i)) f j).ncard =
      x f j + x f (j + 1) := fun f j => by
    rw [IdealTriangulation.ncard_sideParams]
    exact_mod_cast hx f j
  have key : ∀ i, cornerExcess side₀ (fun l => (tot l : ℤ)) (a i, k i) =
      2 * (x (Sum.inl (a i)) (k i) : ℤ) := by
    intro i
    have key : ∀ j, (tot (side₀ (a i) j) : ℤ) = x (Sum.inl (a i)) j + x (Sum.inl (a i)) (j + 1) :=
      fun j => by rw [← hx, ← htot]; rfl
    change (tot (side₀ (a i) (k i)) : ℤ) + tot (side₀ (a i) (k i + 2)) -
      tot (side₀ (a i) (k i + 1)) = _
    rw [key, key, key, add_assoc (k i) 2 1, add_assoc (k i) 1 1,
      show (2 + 1 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl, add_zero]
    ring
  have key' : ∀ i, 2 * (r : ℤ) < cornerExcess side₀ (fun l => (tot l : ℤ)) (a i, k i) ↔
      r < x (Sum.inl (a i)) (k i) := fun i => by
    rw [key]
    omega
  simp only [key']
  obtain ⟨h₁, h₂⟩ :=
    h.isFanInput.exists_fanPath_iff hC' hn hend q (hhom q.1).1 (hhom q.1).2 hx' hfan hb hr
  exact ⟨fun hlt => ⟨(h₁ hlt).1, (h₁ hlt).2.1, (h₁ hlt).2.2.1⟩, h₂⟩

/-- **A single arc around a fan of `n'` corners meets the edges at most `n' + 1` times.** -/
theorem sum_tot_le [Fintype E] {c : Fin 0 → ℝ → IdealRealization side₀}
    {γ : Fin 1 → ℝ → IdealRealization side₀} {e : Fin 1 × Bool ≃ P.End}
    (h : HasTotals hsurj c γ e tot) (q : Fin 1 × Bool)
    {c₀ : (F ⊕ F) × Fin 3} {n' : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
    (hfan : IsBoundaryFan hs₀.out c₀ n' a k) (hb : (e q).1.1 = (a 0, k 0)) {r : ℕ}
    (hr : r + (e q).2 + 1 = P.num (e q).1)
    (hlt : ∀ i < n', 2 * (r : ℤ) < cornerExcess side₀ (fun l => (tot l : ℤ)) (a i, k i)) :
    ∑ l, tot l ≤ n' + 1 := by
  classical
  obtain ⟨N, U, U', β, c', γ', -, hC', hn, -, hend, hhom, htot⟩ := h.exists_closing
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  obtain ⟨x, hx⟩ := IdealTriangulation.IsNormalCurve.exists_cornerNumbers hlam
    (⟨N, U', hn, rfl, fun l => rfl⟩ :
      (P.triangulation hsurj).IsNormalCurve (⋃ i, range (U' i)) fun l =>
        (((⋃ i, range (U' i)) ∩ (P.triangulation hsurj).edgeSet l).ncard : ℤ))
  have hx' : ∀ f j, ((P.triangulation hsurj).sideParams (⋃ i, range (U' i)) f j).ncard =
      x f j + x f (j + 1) := fun f j => by
    rw [IdealTriangulation.ncard_sideParams]
    exact_mod_cast hx f j
  obtain ⟨h₁, -⟩ :=
    h.isFanInput.exists_fanPath_iff hC' hn hend q (hhom q.1).1 (hhom q.1).2 hx' hfan hb hr
  obtain ⟨-, -, -, T, hT, hcard, hsubT⟩ := h₁ fun i hi => by
    have key : ∀ j, (tot (side₀ (a i) j) : ℤ) = x (Sum.inl (a i)) j + x (Sum.inl (a i)) (j + 1) :=
      fun j => by rw [← hx, ← htot]; rfl
    have := hlt i hi
    change 2 * (r : ℤ) < (tot (side₀ (a i) (k i)) : ℤ) + tot (side₀ (a i) (k i + 2)) -
      tot (side₀ (a i) (k i + 1)) at this
    rw [key, key, key, add_assoc (k i) 2 1, add_assoc (k i) 1 1,
      show (2 + 1 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl, add_zero] at this
    omega
  refine le_trans ?_ hcard
  set A : E → Set (IdealRealization P.side) := fun l =>
    (⋃ i, range (U' i)) ∩ (P.triangulation hsurj).edgeSet (Label.old l) with hA
  -- the points of the old edges lie on the arc
  have hsub : ∀ l, A l ⊆ T := by
    rintro l z ⟨hz, hzl⟩
    obtain ⟨f₁, j₁, t, he, hsp⟩ := IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 hzl
    obtain ⟨f, j, hfj⟩ := hsurj l
    obtain ⟨τ, hτ⟩ : ∃ τ, (P.triangulation hsurj).IsSidePoint (Sum.inl f) j τ z := by
      by_cases hfk : (f₁, j₁) = (Sum.inl f, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfk
        exact ⟨t, hsp⟩
      · exact ⟨1 - t, hsp.opposite hfk (he.trans (congrArg Label.old hfj.symm))⟩
    obtain ⟨w, rfl⟩ : z ∈ range P.incl := by
      obtain ⟨X, -, -, hX⟩ := hτ
      exact ⟨IdealRealization.mk side₀ f X, (incl_mk _ _ _).trans hX⟩
    obtain hw | hw := hC'.preimage_incl.le hz
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hw
      exact hsubT ⟨⟨w, by rw [Subsingleton.elim q.1 j]; exact hj, rfl⟩, mem_iUnion.2 ⟨_, hzl⟩⟩
  have hfin : ∀ l, (A l).Finite := fun l => hT.subset (hsub l)
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun l l' hne =>
    Set.disjoint_left.2 fun z hz hz' =>
      hne (Label.old.inj (IdealTriangulation.eq_of_mem_edgeSet hz.2 hz'.2))
  calc ∑ l, tot l = ∑ l, (A l).ncard := by simp only [hA, htot]
    _ = (⋃ l, A l).ncard := by
      rw [ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype]
    _ ≤ T.ncard := ncard_le_ncard (iUnion_subset hsub) hT

end HasTotals

end ClosurePattern

end Surface

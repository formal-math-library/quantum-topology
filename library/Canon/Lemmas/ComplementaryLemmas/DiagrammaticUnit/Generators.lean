import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Layers
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Relations

/-!
# Dots, trivalent vertices and boxes map coordinates to coordinates

The localization matrices of the generators with strands of one colour, and of the boxes, map the
coordinates of elements of Bott–Samelson bimodules to such coordinates.
-/

noncomputable section

open Module CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- Boxes map coordinates to coordinates. -/
theorem preservesCoordinates_box (i : ℤ)
    (p : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    PreservesCoordinates cs (.box i p : P.Generator) := by
  intro r n v hv
  have h2 : n + (Generator.box i p : P.Generator).degree +
      ((Generator.box i p : P.Generator).top.length : ℤ) -
        ((Generator.box i p : P.Generator).bottom.length : ℤ) = i + n := by
    change n + i + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = i + n
    push_cast; ring
  rw [h2]
  refine (IsCoordinate.polynomial_mul hv p.2).congr fun e he => ?_
  change _ = ∑ f ∈ bitLists 0, v (f ++ e.drop 0) *
    (Generator.box i p : P.Generator).entry cs f (e.take 0)
  rw [bitLists, Finset.sum_singleton, mul_comm]
  rfl

/-- Start dots map coordinates to coordinates. -/
theorem preservesCoordinates_startDot (s : B) :
    PreservesCoordinates cs (.startDot s : P.Generator) := by
  intro r n v hv
  have h1 := IsCoordinate.polynomial_mul hv (P.root_mem_doubledIntGrading s)
  have h2 : n + (Generator.startDot s : P.Generator).degree +
      ((Generator.startDot s : P.Generator).top.length : ℤ) -
        ((Generator.startDot s : P.Generator).bottom.length : ℤ) = 2 + n := by
    change n + 1 + ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 2 + n
    push_cast; ring
  rw [h2]
  refine ⟨_, v, h1, ?_, fun e he => ⟨?_, ?_⟩⟩
  · rw [add_sub_cancel_left]; exact hv
  · change ∑ f ∈ bitLists 0, v (f ++ e) *
      (Generator.startDot s : P.Generator).entry cs f [false] = _
    rw [bitLists, Finset.sum_singleton, mul_comm]
    rfl
  · change ∑ f ∈ bitLists 0, v (f ++ e) *
      (Generator.startDot s : P.Generator).entry cs f [true] = _
    rw [bitLists, Finset.sum_singleton, fractionRoot, sub_self, map_zero]
    exact mul_zero _

/-- End dots map coordinates to coordinates. -/
theorem preservesCoordinates_endDot (s : B) :
    PreservesCoordinates cs (.endDot s : P.Generator) := by
  intro r n v hv
  have h2 : n + (Generator.endDot s : P.Generator).degree +
      ((Generator.endDot s : P.Generator).top.length : ℤ) -
        ((Generator.endDot s : P.Generator).bottom.length : ℤ) = n := by
    change n + 1 + ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = n
    push_cast; ring
  rw [h2]
  obtain ⟨f, u, hf, hu, hv⟩ := hv
  refine hf.congr fun e he => ?_
  change _ = ∑ f ∈ bitLists (0 + 1), v (f ++ e) *
    (Generator.endDot s : P.Generator).entry cs f []
  rw [sum_bitLists_succ, bitLists, Finset.sum_singleton, Finset.sum_singleton]
  change _ = v (false :: e) * 1 + v (true :: e) * 0
  rw [mul_one, mul_zero, add_zero, (hv e he).1]

/-- Split vertices map coordinates to coordinates. -/
theorem preservesCoordinates_split (s : B) :
    PreservesCoordinates cs (.split s : P.Generator) := by
  intro r n v hv
  have h2 : n + (Generator.split s : P.Generator).degree +
      ((Generator.split s : P.Generator).top.length : ℤ) -
        ((Generator.split s : P.Generator).bottom.length : ℤ) = n := by
    change n + -1 + ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = n
    push_cast; ring
  rw [h2]
  have hv' := hv
  obtain ⟨f, u, hf, hu, hv⟩ := hv
  have key : ∀ (a b : Bool) (e : List Bool),
      ∑ f ∈ bitLists (0 + 1), v (f ++ e) * (Generator.split s : P.Generator).entry cs f [a, b] =
        v (xor a b :: e) := by
    intro a b e
    rw [sum_bitLists_succ, bitLists, Finset.sum_singleton, Finset.sum_singleton]
    change v (false :: e) * (if xor a b = false then 1 else 0) +
      v (true :: e) * (if xor a b = true then 1 else 0) = _
    cases xor a b <;> simp
  refine ⟨v, fun e => bif e.headD false then P.fractionAction cs (cs.simple s) (u e.tail)
    else u e.tail, hv', ⟨u, fun _ => 0, hu, isCoordinate_zero _ _, fun e he => ⟨rfl, by simp⟩⟩,
    fun e he => ?_⟩
  obtain ⟨b, e, rfl⟩ := List.exists_cons_of_length_eq_add_one he
  have he' : e.length = r.length := by simpa using he
  refine ⟨(key false b e).trans (by simp), (key true b e).trans ?_⟩
  cases b
  · simp [(hv e he').1, (hv e he').2]
  · simp [(hv e he').1, (hv e he').2, fractionAction_simple_simple, fractionAction_simple_root]

/-- Merge vertices map coordinates to coordinates. -/
theorem preservesCoordinates_merge {s : B} (hs : P.fractionRoot s ≠ 0) :
    PreservesCoordinates cs (.merge s : P.Generator) := by
  intro r n v hv
  have h2 : n + (Generator.merge s : P.Generator).degree +
      ((Generator.merge s : P.Generator).top.length : ℤ) -
        ((Generator.merge s : P.Generator).bottom.length : ℤ) = n - 2 := by
    change n + -1 + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = n - 2
    push_cast; ring
  rw [h2]
  obtain ⟨f, u, ⟨f₀, f₁, hf₀, hf₁, hf⟩, ⟨u₀, u₁, hu₀, hu₁, hu⟩, hv⟩ := hv
  have key : ∀ (c : Bool) (e : List Bool),
      ∑ f ∈ bitLists (0 + 1 + 1), v (f ++ e) * (Generator.merge s : P.Generator).entry cs f [c] =
        (v (false :: c :: e) - v (true :: (!c) :: e)) / P.fractionRoot s := by
    intro c e
    rw [sum_bitLists_succ, sum_bitLists_succ, sum_bitLists_succ, bitLists, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    change v (false :: false :: e) * (if false = c then (P.fractionRoot s)⁻¹ else 0) +
        v (false :: true :: e) * (if true = c then (P.fractionRoot s)⁻¹ else 0) +
      (v (true :: false :: e) * (if true = c then -(P.fractionRoot s)⁻¹ else 0) +
        v (true :: true :: e) * (if false = c then -(P.fractionRoot s)⁻¹ else 0)) = _
    cases c
    · simp only [if_true, reduceCtorEq, if_false, Bool.not_false]
      ring
    · simp only [if_true, reduceCtorEq, if_false, Bool.not_true]
      ring
  have h3 := IsCoordinate.polynomial_mul hu₁ (P.root_mem_doubledIntGrading s)
  rw [show 2 + (n - 2 - 2) = n - 2 by ring] at h3
  change IsCoordinate P cs r (n - 2) (fun e => P.fractionRoot s * u₁ e) at h3
  refine ⟨_, u₁, (hf₁.sub hu₀).add h3, hu₁, fun e he => ⟨(key false e).trans ?_,
    (key true e).trans ?_⟩⟩
  · rw [div_eq_iff hs, (hv (false :: e) (by simp [he])).1, Bool.not_false,
      (hv (true :: e) (by simp [he])).2, (hf e he).1, (hf e he).2, (hu e he).2, map_sub, map_mul,
      fractionAction_simple_simple, fractionAction_simple_simple, fractionAction_simple_root]
    ring
  · rw [div_eq_iff hs, (hv (true :: e) (by simp [he])).1, Bool.not_true,
      (hv (false :: e) (by simp [he])).2, (hf e he).1, (hf e he).2, (hu e he).1]
    simp only [map_sub, map_add, map_mul, fractionAction_simple_root]
    ring

end ComplementaryLemmas.DiagrammaticUnit

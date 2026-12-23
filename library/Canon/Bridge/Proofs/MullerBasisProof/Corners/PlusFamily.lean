/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Totals
import Canon.Bridge.Proofs.MullerBasisProof.Normal.MemberClass
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Exponent
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# The family of the diagrams with all states `+`

The positively ordered diagrams without the state `-` over simple diagrams of a glued space of
ideal triangles give one element of the reduced stated skein algebra for every totals which one
of them has.  These elements are linearly independent, one of them is `1`, and when a product of
two of them is, up to a unit, a third one, the totals add up.

## Main definitions

* `Skein.IsPlusDiagram`: the diagrams.
* `Skein.HasPlusType`: an element is the class of such a diagram with given totals.
* `Skein.plusTypes`, `Skein.plusClass`: the totals and the family.

## Main statements

* `Skein.IsPlusDiagram.exists_hasPlusType`, `Skein.HasPlusType.eq_plusClass`.
* `Skein.linearIndependent_plusClass`, `Skein.hasPlusType_one`.
* `Skein.HasPlusType.eq_add_of_mul_mem_orbit`: the totals of a product.
-/

universe u t

open scoped Manifold ContDiff
open Set Surface Surface.IdealRealization MulAction

noncomputable section

namespace Skein

variable {F : Type u} {E : Type t} [Finite F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- A positively ordered stated tangle without the state `-` which stands vertically over a
simple diagram. -/
def IsPlusDiagram (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) : Prop :=
  IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1) ∧
    (∀ z, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧
    T.IsPositivelyOrdered (orientation (side := side)) ∧ T.1.2 (-1) = ∅

variable (hsurj : ∀ e, ∃ f k, side f k = e) {R : Type*} [CommRing R] (r : Rˣ)

/-- The class of `T` in the reduced stated skein algebra. -/
def reducedClass (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) :
    ReducedStatedSkein (orientation (side := side)) R r :=
  ReducedStatedSkein.ofStatedSkein orientation R r (StatedSkein.mk orientation R r T)

/-- The element `z` is the class of a diagram without the state `-` which has the class of a plus
normal tangle with the totals `ν`. -/
def HasPlusType (z : ReducedStatedSkein (orientation (side := side)) R r) (ν : E → ℤ) : Prop :=
  ∃ (T X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) (tot : E → ℕ),
    IsPlusDiagram T ∧ z = reducedClass r T ∧ (ν = fun e => (tot e : ℤ)) ∧
      IsPlusNormal (IdealTriangulation.ofSide side hsurj hs.out)
        (fun f => IdealRealization.map (fun _ => f) (fun _ _ _ => Subsingleton.elim _ _) (side f)
          fun _ _ => rfl) X (fun e => (tot e, 0)) ∧
      StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r X

/-- The totals of the diagrams without the state `-`. -/
def plusTypes : Set (E → ℤ) := {ν | ∃ z, HasPlusType hsurj r z ν}

open scoped Classical in
/-- The class of the diagrams with the totals `ν` without the state `-`, and `0` if there is
none. -/
def plusClass (ν : E → ℤ) : ReducedStatedSkein (orientation (side := side)) R r :=
  if h : ∃ z, HasPlusType hsurj r z ν then h.choose else 0

variable {hsurj r}

/-- A diagram without the state `-` has a type. -/
theorem IsPlusDiagram.exists_hasPlusType {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}
    (h : IsPlusDiagram T) : ∃ ν, HasPlusType hsurj r (reducedClass r T) ν := by
  obtain ⟨f, hf⟩ := ClosurePattern.exists_forall_simpleDiagram_mk_eq hsurj
    (IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out) R r
  obtain ⟨⟨X, tot, hX, -, hmk, -⟩, -⟩ := hf T h.1 h.2.1 h.2.2.1 h.2.2.2
  exact ⟨_, T, X, tot, h, rfl, rfl, hX, hmk⟩

/-- Equal totals give equal classes, over a nontrivial ring. -/
theorem HasPlusType.eq [Nontrivial R]
    {z z' : ReducedStatedSkein (orientation (side := side)) R r} {ν : E → ℤ}
    (h : HasPlusType hsurj r z ν) (h' : HasPlusType hsurj r z' ν) : z = z' := by
  obtain ⟨T, X, tot, hT, rfl, rfl, hX, hmk⟩ := h
  obtain ⟨T', X', tot', hT', rfl, htot, hX', hmk'⟩ := h'
  obtain rfl : tot = tot' := funext fun e => Nat.cast_injective (congrFun htot e)
  have hχ := IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out
  obtain ⟨f, hf⟩ := ClosurePattern.exists_forall_simpleDiagram_mk_eq hsurj hχ R r
  have key : ∀ T X, IsPlusDiagram T → IsPlusNormal (IdealTriangulation.ofSide side hsurj hs.out)
      (fun f => IdealRealization.map (fun _ => f) (fun _ _ _ => Subsingleton.elim _ _) (side f)
        fun _ _ => rfl) X (fun e => (tot e, 0)) →
      StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r X →
      StatedSkein.mk orientation R r T = f tot := fun T X hT hX hmk => by
    obtain ⟨⟨X₁, tot₁, hX₁, -, hmk₁, hf₁⟩, -⟩ := hf T hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
    have e := eq_of_ofStatedSkein_mk_eq_of_isPlusNormal hsurj r hχ hX hX₁ (fun _ => rfl)
      (fun _ => rfl) (congrArg _ (hmk.symm.trans hmk₁))
    rw [hf₁, show tot₁ = tot from funext fun l => (congrArg Prod.fst (congrFun e l)).symm]
  rw [reducedClass, reducedClass, key T X hT hX hmk, key T' X' hT' hX' hmk']

/-- The class of a diagram is that of its totals in the family. -/
theorem HasPlusType.eq_plusClass [Nontrivial R]
    {z : ReducedStatedSkein (orientation (side := side)) R r} {ν : E → ℤ}
    (h : HasPlusType hsurj r z ν) : z = plusClass hsurj r ν := by
  classical
  have hz : ∃ z, HasPlusType hsurj r z ν := ⟨z, h⟩
  rw [plusClass, dif_pos hz]
  exact h.eq hz.choose_spec

/-- The members of the family have their types. -/
theorem hasPlusType_plusClass {ν : E → ℤ} (h : ν ∈ plusTypes hsurj r) :
    HasPlusType hsurj r (plusClass hsurj r ν) ν := by
  classical
  rw [plusClass, dif_pos (show ∃ z, HasPlusType hsurj r z ν from h)]
  exact Exists.choose_spec h

/-- **The family is linearly independent.** -/
theorem linearIndependent_plusClass [Nontrivial R] :
    LinearIndependent R fun ν : plusTypes hsurj r => plusClass hsurj r ν.1 := by
  choose T X tot hT hz hν hX hmk using fun ν : plusTypes hsurj r => hasPlusType_plusClass ν.2
  refine Eq.subst (motive := fun g => LinearIndependent R g) (funext fun ν => ?_)
    (linearIndependent_ofStatedSkein_mk_of_isPlusNormal hsurj r
      (IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out) X (fun ν e => (tot ν e, 0))
      (fun ν ν' he => Subtype.ext (by
        rw [hν ν, hν ν']
        funext e
        exact congrArg Nat.cast (Prod.mk.inj (congrFun he e)).1))
      hX fun _ _ => rfl)
  rw [hz ν, reducedClass, hmk ν]

/-- **The totals of a product add up.** -/
theorem HasPlusType.eq_add_of_mul_mem_orbit [Nontrivial R]
    {x y z : ReducedStatedSkein (orientation (side := side)) R r} {a b c : E → ℤ}
    (hx : HasPlusType hsurj r x a) (hy : HasPlusType hsurj r y b) (hz : HasPlusType hsurj r z c)
    (h : x * y ∈ orbit Rˣ z) : c = a + b := by
  obtain ⟨T, X, tot, -, rfl, rfl, hX, hmk⟩ := hx
  obtain ⟨T', X', tot', -, rfl, rfl, hX', hmk'⟩ := hy
  obtain ⟨T'', X'', tot'', -, rfl, rfl, hX'', hmk''⟩ := hz
  simp only [reducedClass, hmk, hmk', hmk''] at h
  funext e
  have := total_eq_add_of_mul_mem_orbit hsurj r
    (IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out) hX hX' hX'' h e
  simp only [Pi.add_apply, this, Nat.cast_add]

omit [Finite F] in
/-- The empty tangle is a diagram without the state `-`. -/
theorem isPlusDiagram_empty :
    IsPlusDiagram (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side)) ℤˣ) := by
  have h0 : (Prod.fst '' (StatedTangle.empty (𝓡∂ 2)
      ((𝓡∂ 2).boundary (IdealRealization side)) ℤˣ).1.1) = ∅ := image_empty _
  refine ⟨⟨?_, fun y hy => ?_⟩, fun z => ordConnected_empty, fun p hp => hp.elim, rfl⟩
  · rw [h0, empty_inter]
    exact ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, by simp, by simp⟩
  · rw [h0, connectedComponentIn_eq_empty (notMem_empty y)] at hy
    obtain ⟨ψ, -, -, -, himg⟩ := hy
    have hmem : arch (fun t => 2 * t - 1) 0 ∈ cornerCurve := by
      rw [TwoPunctures.cornerCurve_eq_image_arch]
      exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    rw [Set.image_eq_empty.1 himg] at hmem
    exact hmem

/-- **The unit is the class of the empty diagram**, with the totals `0`. -/
theorem hasPlusType_one [Nontrivial R] :
    HasPlusType hsurj r (1 : ReducedStatedSkein (orientation (side := side)) R r) 0 := by
  obtain ⟨ν, hν⟩ := (isPlusDiagram_empty (side := side)).exists_hasPlusType
    (hsurj := hsurj) (r := r)
  rw [reducedClass, ← StatedSkein.one_def, map_one] at hν
  have h := hν.eq_add_of_mul_mem_orbit hν hν (by rw [mul_one]; exact mem_orbit_self _)
  rwa [left_eq_add.1 h] at hν

end Skein

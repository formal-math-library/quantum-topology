/-
Connected sums of a bounding manifold with a closed manifold, formed in the interior.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.SeamSignature

/-!
# Interior sums of bounding manifolds

A bounding manifold `W'` of `P` is the sum of the bounding manifold `W` of `P` with a closed
manifold `Q` at a ball of each when the complements of the two centres map into it as open
pieces, glued along the punctured balls by the inversion, and the boundary is carried to the
boundary.  An open and closed part of `W` has a part of the sum over it: it takes up `Q` if it
contains the ball.

## Main definitions

* `BordismB.Bounding.IsSum`: interior sums.
* `BordismB.Bounding.sumPart`: the part of the sum over a part of the summand.

## Main results

* `BordismB.Bounding.IsSum.isClopen_sumPart`: the part over a clopen set is clopen.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module

noncomputable section

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {W W' : Bounding I P o}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Q]
  [IsManifold ((𝓡∂ 1).prod I) ∞ Q] {oQ : Manifold.Orientation ((𝓡∂ 1).prod I) Q}
  {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → Q}
  {j₁ : W.carrier → W'.carrier} {j₂ : Q → W'.carrier}

/-- The maps `i₁`, `i₂`, `j₁`, `j₂` exhibit `W'` as the sum of `W` with the oriented manifold `Q`
at the balls `i₁`, `i₂`, with the boundary unchanged. -/
structure IsSum (oQ : Manifold.Orientation ((𝓡∂ 1).prod I) Q) (W W' : Bounding I P o)
    (i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier) (i₂ : EuclideanSpace ℝ (Fin 4) → Q)
    (j₁ : W.carrier → W'.carrier) (j₂ : Q → W'.carrier) : Prop where
  left : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡∂ 1).prod I) ∞ i₁
  left_inj : Injective i₁
  right : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡∂ 1).prod I) ∞ i₂
  right_inj : Injective i₂
  smooth₁ : ∀ x, x ≠ i₁ 0 → IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j₁ x ∧
    W.orientation.PreservesAt W'.orientation j₁ x
  smooth₂ : ∀ y, y ≠ i₂ 0 → IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j₂ y ∧
    oQ.PreservesAt W'.orientation j₂ y
  injOn₁ : InjOn j₁ {i₁ 0}ᶜ
  injOn₂ : InjOn j₂ {i₂ 0}ᶜ
  cover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  eq_iff : ∀ x y, x ≠ i₁ 0 → y ≠ i₂ 0 → (j₁ x = j₂ y ↔
    ∃ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 ∧ x = i₁ v ∧
      y = i₂ (EuclideanGeometry.inversion 0 1 v))
  boundary : ∀ y : P,
    W'.collar (Manifold.halfLineMk 0, y) = j₁ (W.collar (Manifold.halfLineMk 0, y))

/-- The part of a sum over the set `U` of points of the summand `W`: it takes up `Q` if `U`
contains the centre. -/
def sumPart (i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier) (i₂ : EuclideanSpace ℝ (Fin 4) → Q)
    (j₁ : W.carrier → W'.carrier) (j₂ : Q → W'.carrier) (U : Set W.carrier) :
    Set W'.carrier :=
  j₁ '' (U ∩ {i₁ 0}ᶜ) ∪ j₂ '' {y | y ≠ i₂ 0 ∧ i₁ 0 ∈ U}

/-- A clopen set contains all or nothing of a ball. -/
theorem mem_iff_center_mem (hi : Continuous i₁) {U : Set W.carrier} (hU : IsClopen U)
    (v : EuclideanSpace ℝ (Fin 4)) : i₁ v ∈ U ↔ i₁ 0 ∈ U := by
  rcases isClopen_iff.1 (hU.preimage hi) with h | h
  · exact ⟨fun hv => (Set.ext_iff.1 h v).1 hv |>.elim, fun hv => (Set.ext_iff.1 h 0).1 hv |>.elim⟩
  · exact ⟨fun _ => (Set.ext_iff.1 h 0).2 trivial, fun _ => (Set.ext_iff.1 h v).2 trivial⟩

variable (hs : IsSum oQ W W' i₁ i₂ j₁ j₂)

include hs

/-- The first ball lies in the interior. -/
theorem IsSum.mem_core (v : EuclideanSpace ℝ (Fin 4)) : i₁ v ∈ W.core := fun h =>
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (i₁ v)).1
    (((hs.left v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) h

/-- Off the centre the first map keeps the interior. -/
theorem IsSum.mem_core_iff {x : W.carrier} (hx : x ≠ i₁ 0) :
    j₁ x ∈ W'.core ↔ x ∈ W.core := by
  refine not_congr ?_
  show ((𝓡∂ 1).prod I).IsBoundaryPoint (j₁ x) ↔ ((𝓡∂ 1).prod I).IsBoundaryPoint x
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact ((hs.smooth₁ x hx).1.isInteriorPoint_iff (by simp)).symm

/-- A part over an open set is open. -/
theorem IsSum.isOpen_sumPart [T2Space Q] {U : Set W.carrier} (hU : IsOpen U) :
    IsOpen (sumPart i₁ i₂ j₁ j₂ U) := by
  refine IsOpen.union (IsLocalDiffeomorphAt.isOpen_image_of_forall
      (hU.inter isOpen_compl_singleton) fun x hx => (hs.smooth₁ x hx.2).1)
    (IsLocalDiffeomorphAt.isOpen_image_of_forall ?_ fun y hy => (hs.smooth₂ y hy.1).1)
  by_cases h : i₁ 0 ∈ U
  · simp only [h, and_true]
    exact isOpen_compl_singleton
  · simp only [h, and_false, ofPred_false]
    exact isOpen_empty

/-- The parts over a clopen set and over its complement are complementary. -/
theorem IsSum.compl_sumPart {U : Set W.carrier} (hU : IsClopen U) :
    (sumPart i₁ i₂ j₁ j₂ U)ᶜ = sumPart i₁ i₂ j₁ j₂ Uᶜ := by
  have hball := mem_iff_center_mem hs.left.contMDiff.continuous hU
  refine Subset.antisymm (fun z hz => ?_) ?_
  · rcases hs.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, ⟨fun hxU => hz (Or.inl ⟨x, ⟨hxU, hx⟩, rfl⟩), hx⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hy, fun hp => hz (Or.inr ⟨y, ⟨hy, hp⟩, rfl⟩)⟩, rfl⟩
  · rintro z (⟨x, ⟨hxU, hx⟩, rfl⟩ | ⟨y, ⟨hy, hp⟩, rfl⟩) (⟨a, ⟨haU, ha⟩, e⟩ | ⟨b, ⟨hb, hb'⟩, e⟩)
    · exact hxU (hs.injOn₁ ha hx e ▸ haU)
    · obtain ⟨v, -, rfl, -⟩ := (hs.eq_iff x b hx hb).1 e.symm
      exact hxU ((hball v).2 hb')
    · obtain ⟨v, -, rfl, -⟩ := (hs.eq_iff a y ha hy).1 e
      exact hp ((hball v).1 haU)
    · exact hp hb'

/-- The part over a clopen set is clopen. -/
theorem IsSum.isClopen_sumPart [T2Space Q] {U : Set W.carrier} (hU : IsClopen U) :
    IsClopen (sumPart i₁ i₂ j₁ j₂ U) :=
  ⟨isOpen_compl_iff.1 (hs.compl_sumPart hU ▸ hs.isOpen_sumPart hU.1.isOpen_compl),
    hs.isOpen_sumPart hU.2⟩

/-- A boundary point lies in the part over a clopen set when it lies in that set. -/
theorem IsSum.collar_mem_sumPart_iff {U : Set W.carrier} (hU : IsClopen U) (y : P) :
    W'.collar (Manifold.halfLineMk 0, y) ∈ sumPart i₁ i₂ j₁ j₂ U ↔
      W.collar (Manifold.halfLineMk 0, y) ∈ U := by
  have hne : W.collar (Manifold.halfLineMk 0, y) ≠ i₁ 0 := fun e => hs.mem_core 0
    (e ▸ (W.collar_mem_boundary_iff _ y).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  rw [hs.boundary y]
  refine ⟨?_, fun h => Or.inl ⟨_, ⟨h, hne⟩, rfl⟩⟩
  rintro (⟨a, ⟨haU, ha⟩, e⟩ | ⟨b, ⟨hb, hb'⟩, e⟩)
  · exact hs.injOn₁ ha hne e ▸ haU
  · obtain ⟨v, -, hv, -⟩ := (hs.eq_iff _ b hne hb).1 e.symm
    exact hv ▸ (mem_iff_center_mem hs.left.contMDiff.continuous hU v).2 hb'

end BordismB.Bounding

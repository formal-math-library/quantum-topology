/-
Two rows with the same bimodule under different names.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Windows
import Canon.Lemmas.BorderedKnot.Invariance.ShortBox

/-!
# Two pieces with the same bimodule

When the bimodules of two short windows of pieces have the same operations up to the names of
their generators and of the sets of upward points, they carry the same pairings.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.isRelabelledTo_retarget`: renamings across equal sets of points.
* `BorderedKnot.DAOperations.IsRelabelledTo.isGradedBy`: renamed bimodules and arcs.
* `BorderedKnot.DAOperations.box_op_single_only`: products through one input.
-/

namespace BorderedKnot

open SliceAlgebra Coefficients Diagram

namespace DAOperations

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ m k : ℕ} {S₃ S₃' S₂ S₁ S : Finset ℕ}

/-- An element read over an equal set of upward points. -/
noncomputable def castAlgebra (h : S₃ = S₃') :
    SliceAlgebra m₃ k₃ S₃ →ₗ[ZMod 2] SliceAlgebra m₃ k₃ S₃' :=
  h ▸ LinearMap.id

/-- Reading an element over an equal set keeps its data. -/
@[simp]
theorem castAlgebra_ofData (h : S₃ = S₃') (x y : IdemState m₃ k₃) (W : ℕ → ℕ) (J : Finset ℕ) :
    castAlgebra h (ofOption (PureElement.ofData x y W J)) =
      ofOption (PureElement.ofData x y W J) := by
  subst h
  rfl

/-- Renamings onto a bimodule whose upward points are given differently. -/
theorem isRelabelledTo_retarget (h : S₃ = S₃') {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    {Y : DAOperations m₃ k₃ S₃' m₂ k₂ S₂} (e : X.Gen ≃ Y.Gen)
    (hl : ∀ g, Y.left (e g) = X.left g) (hr : ∀ g, Y.right (e g) = X.right g)
    (hM : ∀ g, Y.maslov (e g) = X.maslov g) (hA : ∀ g, Y.alexander (e g) = X.alexander g)
    (hop : ∀ g as g', Y.op (e g) as (e g') = castAlgebra h (X.op g as g')) :
    (X.retarget h).IsRelabelledTo Y := by
  subst h
  exact ⟨e, ⟨hl, hr, hM, hA, hop⟩⟩

/-- A renamed bimodule is graded by the same arcs. -/
theorem IsRelabelledTo.isGradedBy {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (h : P.IsRelabelledTo Q) (hQ : Q.IsGradedBy W) : P.IsGradedBy W := by
  obtain ⟨e, he⟩ := h
  obtain ⟨hW, hM, gr, harc, hA, hbal⟩ := hQ
  refine ⟨hW, fun x as y b hb => ?_, fun x => gr (e x), fun x => harc (e x), fun x => ?_,
    fun x as y b hb => hbal (e x) as (e y) b (by rwa [he.op])⟩
  · have := hM (e x) as (e y) b (by rwa [he.op])
    rwa [he.maslov, he.maslov] at this
  · rw [← he.alexander]
    exact hA (e x)

namespace Carries

/-- What is read with another name for its upward points below carries the same pairings. -/
theorem of_retarget {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {f g : ℕ → ℕ}
    {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {S₂' : Finset ℕ} {h : S₂ = S₂'}
    (hX : (X.retarget h).Carries W f g) : X.Carries W f g := by
  subst h
  exact hX

/-- Only the values on the points below count. -/
theorem congr {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {f g g' : ℕ → ℕ} {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (hX : X.Carries W f g) (hg : ∀ t ∈ Finset.Icc 1 m₂, g' t = g t) : X.Carries W f g' := by
  refine ⟨hX.bimodule, hX.adapted, hX.points, fun p hp => ?_,
    fun t ht => hg t ht ▸ hX.out t ht, hX.leave⟩
  rcases p with t | t
  · have ht := Finset.inl_mem_disjSum.1 hp
    have := hX.matching _ hp
    obtain ⟨h1, -⟩ := pairing_spec hX.matching ht
    simp only [Sum.map_inl, Sum.map_inr] at this ⊢
    rw [hg t ht, hg _ h1]
    exact this
  · simp [boundaryPoints] at hp

end Carries

variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {P : DAOperations m₂ k₂ S₂ m k S}

/-- Only one step inside contributes between generators of the outer bimodule without operations
of no or two inputs. -/
theorem box_op_single_only (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0)
    {g g' : (X.box P).Gen} (as : List (PureElement m k S)) (h0 : X.op g.1.1 [] g'.1.1 = 0)
    (h2 : ∀ b b', X.op g.1.1 [b, b'] g'.1.1 = 0) :
    (X.box P).op g as g' = extend (fun b => X.op g.1.1 [b] g'.1.1) (P.op g.1.2 as g'.1.2) := by
  rw [box_op_of_length_two hX, h0, ite_self, zero_add, splitSum_congr as (g := fun _ _ => 0)
    fun u v => Finset.sum_eq_zero fun z _ => ?_, splitSum_zero, add_zero]
  refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) _
  simp only [extend_basisElem, LinearMap.zero_apply]
  refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b' => ?_) _
  simp [h2]

end DAOperations

end BorderedKnot

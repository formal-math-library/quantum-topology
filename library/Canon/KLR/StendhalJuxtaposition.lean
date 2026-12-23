import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.StendhalBlock
import Canon.Lemmas.PiTensorProduct.LiftNonUnital

/-!
# Diagrams of Khovanov–Lauda–Rouquier algebras placed between the red strands

For a list `lam = (λ₁, …, λ_ℓ)` of weights and a tuple `ν = (ν₀, …, ν_ℓ)` of multisets of
labels, this file defines the map `℘_ν : R(ν₀) ⊗ ⋯ ⊗ R(ν_ℓ) → T̃^λ` of Webster that places
diagrams of Khovanov–Lauda–Rouquier algebras side by side and puts a vertical red strand
between each two neighbours.

## Main definitions

* `KLR.StendhalAlgebra.ofTensorKLR.segStart ν j`: the number of black strands on the left of
  the `j`-th diagram.
* `KLR.StendhalAlgebra.ofTensorKLR.splitTriples lam ν`: the arrangements of strands at the
  bottom and at the top of the diagrams in the image.
* `KLR.StendhalAlgebra.ofTensorKLR.segmentHom Q lam ν j`: the `j`-th diagram among vertical
  strands.
* `KLR.StendhalAlgebra.ofTensorKLR Q lam ν`: the map `℘_ν`.
-/

universe u v

open Finset

open scoped TensorProduct

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Fin (l + 1) → Multiset I)

namespace ofTensorKLR

/-- The number of black strands of the diagrams on the left of the `j`-th one: the sum of the
sizes of `ν j'` over `j' < j`. -/
def segStart (j : Fin (l + 1)) : ℕ :=
  ∑ j' ∈ Finset.Iio j, Multiset.card (ν j')

/-- The strands of the diagrams up to the `j`-th one are among the black strands. -/
theorem segStart_add_card_le (j : Fin (l + 1)) :
    segStart ν j + Multiset.card (ν j) ≤ Multiset.card (∑ j, ν j) := by
  unfold segStart
  rw [Multiset.card_sum, add_comm,
    ← Finset.sum_insert (f := fun j' => Multiset.card (ν j')) (by simp : j ∉ Finset.Iio j),
    Finset.Iio_insert]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The strands of the `j`-th diagram lie on the left of those of a later diagram. -/
theorem segStart_add_card_le_segStart {j j' : Fin (l + 1)} (h : j < j') :
    segStart ν j + Multiset.card (ν j) ≤ segStart ν j' := by
  unfold segStart
  rw [add_comm,
    ← Finset.sum_insert (f := fun j' => Multiset.card (ν j')) (by simp : j ∉ Finset.Iio j),
    Finset.Iio_insert]
  exact Finset.sum_le_sum_of_subset fun _ hx =>
    Finset.mem_Iio.2 (lt_of_le_of_lt (Finset.mem_Iic.1 hx) h)

theorem segStart_le_segStart {j j' : Fin (l + 1)} (h : j ≤ j') : segStart ν j ≤ segStart ν j' :=
  Finset.sum_le_sum_of_subset fun _ hx =>
    Finset.mem_Iio.2 (lt_of_lt_of_le (Finset.mem_Iio.1 hx) h)

open Classical in
/-- The triples at the bottom and at the top of diagrams placed side by side: the `m`-th red
strand has exactly the black strands of the diagrams `0, …, m` on its left, and for each `j`
the black strands number `segStart ν j, …, segStart ν j + |ν j| - 1` carry labels of content
`ν j`. -/
noncomputable def splitTriples : Finset (StendhalTriple lam (∑ j, ν j)) :=
  Finset.univ.filter fun s => (∀ m : Fin l, (s.kappa m : ℕ) = segStart ν m.succ) ∧
    ∀ j, (Finset.univ : Finset (Fin (Multiset.card (ν j)))).val.map
      (fun a => s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a)) = ν j

variable {lam ν} in
theorem mem_splitTriples {s : StendhalTriple lam (∑ j, ν j)} :
    s ∈ splitTriples lam ν ↔ (∀ m : Fin l, (s.kappa m : ℕ) = segStart ν m.succ) ∧
      ∀ j, (Finset.univ : Finset (Fin (Multiset.card (ν j)))).val.map
        (fun a => s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a)) = ν j := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s))

/-- In the triples of `splitTriples lam ν` the black strands of the `j`-th diagram form a
block: no red strand stands between two of them, their labels have content `ν j`, and the
labels of two neighbours among them may be exchanged. -/
theorem isBlock_splitTriples (j : Fin (l + 1)) :
    IsBlock lam (ν j) (splitTriples lam ν) (segStart ν j) := by
  refine ⟨segStart_add_card_le ν j, fun s hs a m => ?_, fun s hs a => ?_, fun s hs =>
    (mem_splitTriples.1 hs).2 j⟩
  · have hκ := (mem_splitTriples.1 hs).1 m
    have ha := a.isLt
    change (s.kappa m : ℕ) ≠ segStart ν j + a + 1
    rw [hκ]
    rcases le_or_gt m.succ j with h | h
    · have := segStart_le_segStart ν h
      omega
    · have := segStart_add_card_le_segStart ν h
      omega
  · rw [mem_splitTriples] at hs ⊢
    refine ⟨hs.1, fun j' => ?_⟩
    refine Eq.trans ?_ (hs.2 j')
    rcases lt_trichotomy j' j with h | rfl | h
    · exact congrArg (fun f => Multiset.map f _) (funext fun b =>
        swap_blockPair_apply_blockPos _ _ _ (Or.inl (segStart_add_card_le_segStart ν h)) b a)
    · exact map_blockPos_swap_self _ _ _ a
    · exact congrArg (fun f => Multiset.map f _) (funext fun b =>
        swap_blockPair_apply_blockPos _ _ _ (Or.inr (segStart_add_card_le_segStart ν h)) b a)

/-- The `j`-th diagram among vertical strands: the multiplicative linear map
`R(ν j) → T̃^λ` that draws a diagram of `R(ν j)` on the black strands number
`segStart ν j, …, segStart ν j + |ν j| - 1` of the triples in `splitTriples lam ν`, all other
strands being vertical. An idempotent, a dot or a crossing goes to the sum, over the triples
whose strands at these positions carry the labels of the idempotent, of the idempotent, of the
dot on the same strand, or of the crossing of the same two strands. -/
noncomputable def segmentHom (j : Fin (l + 1)) :
    KLRAlgebra Q (ν j) →ₙₐ[k] StendhalAlgebra Q lam (∑ j, ν j) :=
  blockHom Q (isBlock_splitTriples lam ν j)

/-- Diagrams drawn at two different places commute. -/
theorem segmentHom_commute {j j' : Fin (l + 1)} (h : j ≠ j') (x : KLRAlgebra Q (ν j))
    (y : KLRAlgebra Q (ν j')) : Commute (segmentHom Q lam ν j x) (segmentHom Q lam ν j' y) :=
  blockHom_commute Q (isBlock_splitTriples lam ν j) (isBlock_splitTriples lam ν j')
    ((lt_or_gt_of_ne h).imp (segStart_add_card_le_segStart ν) (segStart_add_card_le_segStart ν))
    x y

end ofTensorKLR

open ofTensorKLR

/-- The map `℘_ν : R(ν₀) ⊗ ⋯ ⊗ R(ν_ℓ) → T̃^λ` that places diagrams of Khovanov–Lauda–Rouquier
algebras side by side between the red strands. A pure tensor `r₀ ⊗ ⋯ ⊗ r_ℓ` goes to the
product, from `j = 0` to `j = ℓ`, of the diagrams `segmentHom Q lam ν j r_j`: there `r_j` is
drawn on the black strands that follow the strands of `r₀, …, r_{j-1}`, every other strand is
vertical, and each red strand has the black strands of `r₀, …, r_m` on its left, where `m` is
its number counted from `0`. The map is linear and multiplicative. An idempotent, a dot or a
crossing of a factor goes to the same idempotent, dot or crossing of Stendhal diagrams, summed
over the labels of the strands of the other factors, without a sign. The unit goes to the sum
of the idempotents of the triples in `splitTriples lam ν`.

See more: webster-knot-invariants-higher-rep p.35
See more: webster-knot-invariants-higher-rep p.35
Convention: the values lie in the block of T̃^λ whose black strands carry the labels of ν 0 + ⋯ + ν ℓ; each ν j is a multiset of labels, a sum of simple roots; indices start at 0, so the red strand m carries λ_{m+1}; crossings are those of KLRAlgebra, minus Rouquier's τ; the unit is not preserved. -/
noncomputable def ofTensorKLR :
    (⨂[k] j, KLRAlgebra Q (ν j)) →ₙₐ[k] StendhalAlgebra Q lam (∑ j, ν j) :=
  PiTensorProduct.liftNonUnitalAlgHom (segmentHom Q lam ν) fun _ _ h =>
    segmentHom_commute Q lam ν h

end StendhalAlgebra

end KLR

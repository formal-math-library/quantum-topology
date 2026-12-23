/-
The Euler characteristic of a surface and the degree of its record, piece by piece.
-/
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PiecesComp
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Degree
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value
import Canon.Lemmas.SingularHomology.EulerParts

/-!
# Euler characteristic and degree, piece by piece

The Euler characteristic of a set with finitely many components is the sum of theirs, and so the
degree of the dotted cobordism that records a surface is the Euler characteristic of the surface
minus half the number of boundary points and twice the number of dots.

## Main results

* `ComparisonTheorems.WehrliEmbedded.eulerCharacteristic_eq_sum_pieces`
* `ComparisonTheorems.WehrliEmbedded.Pieces.deg_record_eq`
-/

open Set Topology AlgebraicTopology FurtherNotions BarNatan

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- **The Euler characteristic of a set with finitely many components** is the sum of theirs. -/
theorem eulerCharacteristic_eq_sum_pieces {E : Type} [TopologicalSpace E] {S : Set E}
    [LocallyConnectedSpace S] [Fintype (pieces S)] {N : ℕ} (h : IsHomologyFinite S N) :
    eulerCharacteristic S = ∑ K : pieces S, eulerCharacteristic (K : Set E) := by
  have hsub : ∀ K : pieces S, (K : Set E) ⊆ S := fun K => subset_of_mem_pieces K.2
  have ho : ∀ K : pieces S, IsOpen (Subtype.val ⁻¹' (K : Set E) : Set S) := by
    rintro ⟨K, x, hx, rfl⟩
    have : (Subtype.val ⁻¹' connectedComponentIn S x : Set S) = connectedComponent ⟨x, hx⟩ := by
      rw [connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
    rw [this]
    exact isOpen_connectedComponent
  have hd : Pairwise (Function.onFun Disjoint fun K : pieces S =>
      (Subtype.val ⁻¹' (K : Set E) : Set S)) := by
    rintro ⟨K, x, hx, rfl⟩ ⟨L, y, hy, rfl⟩ hKL
    refine disjoint_left.2 fun z hz hz' => hKL (Subtype.ext ?_)
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  have hcov : ⋃ K : pieces S, (Subtype.val ⁻¹' (K : Set E) : Set S) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2
      ⟨⟨_, mem_image_of_mem _ x.2⟩, mem_connectedComponentIn x.2⟩
  have hcl : ∀ K : pieces S, IsClopen (Subtype.val ⁻¹' (K : Set E) : Set S) := fun K => by
    refine ⟨?_, ho K⟩
    have : (Subtype.val ⁻¹' (K : Set E) : Set S)ᶜ =
        ⋃ L : {L : pieces S // L ≠ K}, Subtype.val ⁻¹' (L : Set E) := by
      ext x
      constructor
      · intro hx
        obtain ⟨L, hL⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
        exact mem_iUnion.2 ⟨⟨L, fun h => hx (h ▸ hL)⟩, hL⟩
      · intro hx hxK
        obtain ⟨L, hL⟩ := mem_iUnion.1 hx
        exact (hd L.2).le_bot ⟨hL, hxK⟩
    rw [← isOpen_compl_iff, this]
    exact isOpen_iUnion fun L => ho L
  rw [eulerCharacteristic_eq_sum_of_parts _ ho hd hcov fun K => h.of_isClopen (hcl K)]
  exact Finset.sum_congr rfl fun K _ => eulerCharacteristic_eq_of_homeomorph
    (SingularHomology.subspaceHomeomorph _ (hsub K) fun x => Iff.rfl)

namespace Pieces

variable {k : ℕ} {O O' : Smoothing k} {I : Type*} [Fintype I]

/-- The pieces share out the boundary points. -/
theorem sum_pointCount_div_two (P : Pieces O O' I) : ∑ i, pointCount (P.ports i) / 2 = k / 2 := by
  classical
  have h := P.record.toCobordism.sum_pointCount_cls_div_two
  rw [sum_image_cls] at h
  rw [← h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  have : P.ports i = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
    hi (Finset.mem_image.2 ⟨x, Finset.mem_univ x, P.mem_ports.1 hx⟩)
  simp [this, pointCount]

/-- **The degree of a record**: the sum of the Euler characteristics of the pieces, minus half the
number of boundary points and twice the number of dots. -/
theorem deg_record_eq (P : Pieces O O' I) :
    P.record.deg = ∑ i, (2 - 2 * (P.genus i : ℤ) - circleCount O O' (P.ports i)) - (k / 2 : ℕ) -
      2 * ∑ i, (P.dots i : ℤ) := by
  rw [deg_record, ← P.sum_pointCount_div_two, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rfl

end Pieces

end ComparisonTheorems.WehrliEmbedded

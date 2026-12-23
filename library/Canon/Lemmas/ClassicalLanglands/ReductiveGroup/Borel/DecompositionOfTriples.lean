/-
A root decomposition from one triple in each root line.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Mathlib.SetTheory.Cardinal.Order

/-!
# Root decompositions from triples

Suppose each root `α` of a root datum has a vector `e` and a vector `f` of `-α` whose bracket is
the coroot, the space of each root is the line of its `e`, and these lines span `Lie G` with the
torus.  Then choosing `e` for one root of each pair `±α` and `f` for the other gives a root
decomposition.

## Main results

* `HopfAlgebra.RootDecomposition.nonempty_of_triples`: the decomposition.
-/

noncomputable section

open RootPairing Set

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {R : RootDatum ι X Y}

/-- Triples in root lines that span with the torus give a root decomposition. -/
theorem RootDecomposition.nonempty_of_triples (hφ : Function.Surjective φ)
    (e f : ι → PointDerivation k H) (he0 : ∀ i, e i ≠ 0) (hf0 : ∀ i, f i ≠ 0)
    (he : ∀ i, ∀ l : X →+ k, ⁅torusLie φ l, e i⁆ = l (R.root i) • e i)
    (hf : ∀ i, ∀ l : X →+ k, ⁅torusLie φ l, f i⁆ = l (-R.root i) • f i)
    (hef : ∀ i, ⁅e i, f i⁆ = torusLie φ (corootMap k R i))
    (hline : ∀ i, ∀ v : PointDerivation k H,
      (∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l (R.root i) • v) → v ∈ Submodule.span k {e i})
    (htop : LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (range e) = ⊤) :
    Nonempty (RootDecomposition φ R) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let neg : ι → ι := fun i => R.reflectionPerm i i
  have hneg : ∀ i, R.root (neg i) = -R.root i := fun i => by
    rw [root_reflectionPerm, reflection_apply_self]
  have hnn : ∀ i, neg (neg i) = i := fun i =>
    R.root.injective (by rw [hneg, hneg, neg_neg])
  have hne : ∀ i, neg i ≠ i := fun i h => by
    have h' := hneg i
    rw [h] at h'
    have h2 : R.coroot' i (R.root i) = R.coroot' i (-R.root i) := congrArg _ h'
    rw [map_neg, root_coroot'_eq_pairing, pairing_same] at h2
    omega
  have hcneg : ∀ i, corootMap k R (neg i) = -corootMap k R i := fun i => by
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.neg_apply, corootMap_apply, corootMap_apply,
      show R.coroot' (neg i) = -R.coroot' i by
        simp [neg, RootPairing.coroot', RootPairing.coroot_reflectionPerm]]
    simp
  let v : ι → PointDerivation k H := fun i => if i < neg i then e i else f (neg i)
  have hvlie : ∀ i, ∀ l : X →+ k, ⁅torusLie φ l, v i⁆ = l (R.root i) • v i := fun i l => by
    simp only [v]
    split_ifs
    · exact he i l
    · simpa [hneg] using hf (neg i) l
  have hv0 : ∀ i, v i ≠ 0 := fun i => by
    simp only [v]
    split_ifs
    · exact he0 i
    · exact hf0 _
  have hev : ∀ i, e i ∈ Submodule.span k {v i} := fun i => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hline i (v i) (hvlie i))
    have ha0 : a ≠ 0 := fun h => hv0 i (by rw [← ha, h, zero_smul])
    exact Submodule.mem_span_singleton.2 ⟨a⁻¹, by rw [← ha, inv_smul_smul₀ ha0]⟩
  refine ⟨⟨v, hφ, hv0, fun l i => hvlie i l, fun i => ?_, top_le_iff.1 ?_⟩⟩
  · show ⁅v i, v (neg i)⁆ = _
    rcases lt_or_gt_of_ne (hne i).symm with h | h
    · have h' : ¬neg i < neg (neg i) := by rw [hnn]; exact lt_asymm h
      simp only [v, if_pos h, if_neg h', hnn]
      exact hef i
    · have h' : neg i < neg (neg i) := by rw [hnn]; exact h
      simp only [v, if_pos h', if_neg (lt_asymm h)]
      rw [← lie_skew, hef, hcneg, ← torusLieHom_apply, ← map_neg, neg_neg, torusLieHom_apply]
  · rw [← htop]
    refine sup_le_sup le_rfl (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_mono (singleton_subset_iff.2 (mem_range_self i)) (hev i)

end HopfAlgebra

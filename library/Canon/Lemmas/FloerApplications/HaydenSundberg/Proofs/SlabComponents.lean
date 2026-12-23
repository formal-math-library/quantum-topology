/-
An inner slab of simply connected pieces, each holding one piece of the middle column.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.OutsideHomology

/-!
# An inner slab of pieces

When finitely many disjoint open sets split the inner slab into simply connected pieces and the
middle column into connected ones, the slab has no first homology and its components correspond
to those of the column: these are the hypotheses on the inner slab in the homology of a tower
domain.

## Main results

* `FarFloer.HaydenSundberg.slab_of_pieces`.
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace FarFloer.HaydenSundberg

open SingularHomology

/-- The first integral homology functor. -/
private abbrev F₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- Homeomorphic spaces have first homology that is trivial for both or for neither. -/
private theorem subsingleton_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : Subsingleton (F₁.obj (TopCat.of Y))) :
    Subsingleton (F₁.obj (TopCat.of X)) :=
  (F₁.mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) e)).toLinearEquiv
    |>.injective.subsingleton

/-- **An inner slab of simply connected pieces.** -/
theorem slab_of_pieces {S : Type} [TopologicalSpace S] {D K : Set S} {ι : Type*} [Fintype ι]
    [Nonempty ι] (X : ι → Set S) (hKD : K ⊆ D) (hX : ∀ i, IsOpen (X i))
    (hXd : Pairwise fun i j => Disjoint (X i) (X j)) (hcov : D ⊆ ⋃ i, X i)
    (hDX : ∀ i, IsSimplyConnected (D ∩ X i)) (hKX : ∀ i, IsPathConnected (K ∩ X i)) :
    Subsingleton (F₁.obj (TopCat.of D)) ∧
      (∀ u ∈ K, ∀ v ∈ K, JoinedIn D u v → JoinedIn K u v) ∧
      ∀ u ∈ D, ∃ v ∈ K, JoinedIn D u v := by
  -- a path in `D` stays in one piece
  have hside : ∀ {u v : S} {i : ι}, JoinedIn D u v → u ∈ X i → v ∈ X i := by
    intro u v i h hu
    obtain ⟨γ, hγ⟩ := h
    have hc : IsClopen (γ ⁻¹' X i) := by
      refine ⟨?_, (hX i).preimage γ.continuous⟩
      have : γ ⁻¹' X i = (γ ⁻¹' ⋃ j ∈ {j | j ≠ i}, X j)ᶜ := Set.ext fun t =>
        ⟨fun ht hy => by
          obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hy
          exact (hXd hj).ne_of_mem hj' ht rfl,
        fun ht => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (hγ t))
          rcases eq_or_ne j i with rfl | hne
          · exact hj
          · exact absurd (mem_iUnion₂.2 ⟨j, hne, hj⟩) ht⟩
      rw [this]
      exact ((isOpen_biUnion fun j _ => hX j).preimage γ.continuous).isClosed_compl
    rcases isClopen_iff.1 hc with h0 | h0
    · exact absurd (show (0 : unitInterval) ∈ γ ⁻¹' X i by simpa using hu) (by simp [h0])
    · simpa using (show (1 : unitInterval) ∈ γ ⁻¹' X i by simp [h0])
  refine ⟨?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩
  · classical
    let A : ι → Set D := fun i => Subtype.val ⁻¹' X i
    have hA : ∀ i, IsOpen (A i) := fun i => (hX i).preimage continuous_subtype_val
    have hsub : ∀ i, Subsingleton (F₁.obj (TopCat.of (A i))) := fun i => by
      have := (hDX i).simplyConnectedSpace
      let e : ↥(A i) ≃ₜ ↥(D ∩ X i) :=
        { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact subsingleton_of_homeomorph e
        (Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv)
    have key : ∀ s : Finset ι, s.Nonempty →
        Subsingleton (F₁.obj (TopCat.of ↥(⋃ i ∈ s, A i))) := fun s hs => by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        rw [show (⋃ i ∈ ({a} : Finset ι), A i) = A a by simp]
        exact hsub a
      | cons a s has hs ih =>
        rw [show (⋃ i ∈ Finset.cons a s has, A i) = A a ∪ ⋃ i ∈ s, A i by simp]
        refine (surjective_homology_one_union (hA a) (isOpen_biUnion fun i _ => hA i) (hsub a)
          fun y hy => ?_).subsingleton
        obtain ⟨i, hi, hy'⟩ := mem_iUnion₂.1 hy.2
        exact absurd rfl
          ((hXd (show a ≠ i from fun h => has (h ▸ hi))).ne_of_mem hy.1 hy')
    have hall : (⋃ i ∈ (Finset.univ : Finset ι), A i) = univ :=
      eq_univ_of_forall fun y => by simpa [A] using mem_iUnion.1 (hcov y.2)
    have := key Finset.univ Finset.univ_nonempty
    rw [hall] at this
    exact subsingleton_of_homeomorph (Homeomorph.Set.univ D).symm this
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hKD hu))
    exact ((hKX i).joinedIn u ⟨hu, hi⟩ v ⟨hv, hside huv hi⟩).mono inter_subset_left
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hu)
    obtain ⟨v, hv⟩ := (hKX i).nonempty
    exact ⟨v, hv.1, ((hDX i).isPathConnected.joinedIn u ⟨hu, hi⟩ v
      ⟨hKD hv.1, hv.2⟩).mono inter_subset_left⟩

end FarFloer.HaydenSundberg

end

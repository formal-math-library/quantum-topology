import Canon.FactorizationHomology.Manifold
import Canon.Lemmas.Disproofs.FactorizationHomology.MonotoneUnion

/-!
# Telescopes of open embeddings

The telescope of an open embedding `g : V → V` is the union of an increasing sequence of open
copies of `V`, each contained in the next one by `g`.  When `V` has a finite open cover that is
preserved by `g`, and `g` sends every non-empty intersection of its members into an open cell of
this intersection, the telescope is a finitary manifold.

## Main results

* `Disproofs.exists_telescope`: the telescope exists.
* `Disproofs.isFinitaryManifold_of_telescope`: it is a finitary manifold.
-/

open Set Topology TopologicalSpace Function

namespace Disproofs

universe u v

/-- The relation on the copies of `V` whose quotient is the telescope. -/
theorem equivalence_telescope {V : Type u} {g : V → V} (hg : Injective g) :
    Equivalence fun p q : Σ _ : ℕ, V => g^[q.1] p.2 = g^[p.1] q.2 where
  refl _ := rfl
  symm h := h.symm
  trans {p q r} h h' := by
    refine hg.iterate q.1 ?_
    rw [← iterate_add_apply, add_comm, iterate_add_apply, h, ← iterate_add_apply, add_comm,
      iterate_add_apply, h', ← iterate_add_apply, add_comm, iterate_add_apply]

/-- Consecutive copies of `V` in a telescope are nested. -/
theorem monotone_image_telescope {V : Type u} {g : V → V} {M : Type v} {ι : ℕ → V → M}
    (hι : ∀ i x, ι (i + 1) (g x) = ι i x) {A : Set V} (hA : MapsTo g A A) :
    Monotone fun i => ι i '' A :=
  monotone_nat_of_le_succ fun i => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, hA hx, hι i x⟩

variable {V : Type u} [TopologicalSpace V] {g : V → V}

/-- **The telescope of an open embedding.** -/
theorem exists_telescope [T2Space V] (hg : IsOpenEmbedding g) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (ι : ℕ → V → M), T2Space M ∧
      (∀ i, IsOpenEmbedding (ι i)) ∧ (∀ i x, ι (i + 1) (g x) = ι i x) ∧
        ⋃ i, range (ι i) = univ := by
  let s : Setoid (Σ _ : ℕ, V) := ⟨_, equivalence_telescope hg.injective⟩
  let ι (i : ℕ) (x : V) : Quotient s := ⟦⟨i, x⟩⟧
  have hgi (i : ℕ) : IsOpenEmbedding g^[i] := by
    induction i with
    | zero => exact .id
    | succ i ih => exact ih.comp hg
  have hι (i : ℕ) : IsOpenEmbedding (ι i) := by
    refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_sigmaMk)
      (fun x y h => hg.injective.iterate i (Quotient.exact h)) fun U hU => ?_
    refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_sigma_iff.2 fun j => ?_)
    convert ((hgi j).isOpenMap U hU).preimage (hgi i).continuous using 1
    ext y
    exact exists_congr fun x => and_congr_right fun _ => Quotient.eq
  have hs (i : ℕ) (x : V) : ι (i + 1) (g x) = ι i x := Quotient.sound (by
    change g^[i] (g x) = g^[i + 1] x
    rw [iterate_succ_apply])
  have hu : ⋃ i, range (ι i) = univ := eq_univ_of_forall fun p => by
    induction p using Quotient.inductionOn with
    | h p => exact mem_iUnion.2 ⟨p.1, p.2, rfl⟩
  refine ⟨Quotient s, inferInstance, ι, ⟨fun p q hpq => ?_⟩, hι, hs, hu⟩
  have hm : Monotone fun i => range (ι i) := by
    simpa only [image_univ] using monotone_image_telescope hs (mapsTo_univ g univ)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hu ▸ mem_univ p)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hu ▸ mem_univ q)
  obtain ⟨x, rfl⟩ := hm (le_max_left i j) hi
  obtain ⟨y, rfl⟩ := hm (le_max_right i j) hj
  obtain ⟨U, W, hU, hW, hx, hy, hUW⟩ := t2_separation fun h => hpq (congrArg _ h)
  exact ⟨_, _, (hι _).isOpenMap U hU, (hι _).isOpenMap W hW, mem_image_of_mem _ hx,
    mem_image_of_mem _ hy, disjoint_image_of_injective (hι _).injective hUW⟩

/-- **The telescope of an open embedding that preserves a good cover is a finitary manifold.**
The intersections of the members of the cover need not be cells: it is enough that the embedding
sends each non-empty one into an open cell that it contains. -/
theorem isFinitaryManifold_of_telescope {M : Type v} [TopologicalSpace M] [T2Space M]
    {ι : ℕ → V → M} (hι : ∀ i, IsOpenEmbedding (ι i)) (hs : ∀ i x, ι (i + 1) (g x) = ι i x)
    (hu : ⋃ i, range (ι i) = univ) {n m : ℕ} {A : Fin m → Set V} (hA : ∀ i, IsOpen (A i))
    (hAu : ⋃ i, A i = univ) (hgA : ∀ i, MapsTo g (A i) (A i))
    (hB : ∀ s : Finset (Fin m), s.Nonempty → (⋂ i ∈ s, A i).Nonempty →
      ∃ B ⊆ ⋂ i ∈ s, A i, IsOpen B ∧ Nonempty (B ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
        MapsTo g (⋂ i ∈ s, A i) B) :
    FactorizationHomology.IsFinitaryManifold n M := by
  have hm {C : Set V} (hC : MapsTo g C C) := monotone_image_telescope hs hC
  have hU (i : Fin m) : IsOpen (⋃ k, ι k '' A i) := isOpen_iUnion fun k => (hι k).isOpenMap _ (hA i)
  refine ⟨inferInstance, m, fun i => ⟨_, hU i⟩, top_le_iff.1 fun p _ => ?_, fun s hs' hne => ?_⟩
  · obtain ⟨k, x, rfl⟩ := mem_iUnion.1 (hu ▸ mem_univ p)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAu ▸ mem_univ x)
    exact Opens.mem_iSup.2 ⟨i, mem_iUnion.2 ⟨k, x, hi, rfl⟩⟩
  · have hUA : ⋂ i ∈ s, ⋃ k, ι k '' A i = ⋃ k, ι k '' ⋂ i ∈ s, A i := by
      have h := iUnion_iInter_of_monotone fun i : (s : Set (Fin m)) => hm (hgA i)
      refine (biInter_eq_iInter (s : Set (Fin m)) fun i _ => ⋃ k, ι k '' A i).trans
        (h.symm.trans (iUnion_congr fun k => ?_))
      rw [(hι k).injective.injOn.image_biInter_eq hs']
      exact (biInter_eq_iInter (s : Set (Fin m)) fun i _ => ι k '' A i).symm
    change (⋂ i ∈ s, ⋃ k, ι k '' A i).Nonempty at hne
    change Nonempty ((⋂ i ∈ s, ⋃ k, ι k '' A i : Set M) ≃ₜ _)
    rw [hUA] at hne ⊢
    obtain ⟨_, _, ⟨k, rfl⟩, x, hx, -⟩ := hne
    obtain ⟨B, hBA, hBo, ⟨e⟩, hgB⟩ := hB s hs' ⟨x, hx⟩
    have hAB : ⋃ k, ι k '' ⋂ i ∈ s, A i = ⋃ k, ι k '' B := by
      refine (iUnion_subset fun k => ?_).antisymm (iUnion_mono fun k => image_mono hBA)
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨k + 1, g x, hgB hx, hs k x⟩
    rw [hAB]
    exact (nonempty_homeomorph_iUnion (fun k => (hι k).isOpenMap _ hBo) (hm (hgB.mono_left hBA))
      fun k => ⟨e.symm.trans ((hι k).isEmbedding.homeomorphImage B)⟩).map Homeomorph.symm

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

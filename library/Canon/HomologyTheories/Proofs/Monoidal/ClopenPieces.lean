/-
Disk-like sets under clopen embeddings and in finite disjoint unions.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite disjoint unions of copies of a connected space under clopen embeddings

Let `E` be a connected space. A subset homeomorphic to `Fin m × E` pulls back along an embedding
with open and closed image to a subset of this form, since an open and closed subset of
`Fin m × E` is a union of copies of `E`, and such subsets of the members of a finite disjoint
union together make one of the union.

## Main results

* `HomologyTheories.exists_homeomorph_fin_prod_of_isClopen`
* `HomologyTheories.exists_homeomorph_preimage_fin_prod`
* `HomologyTheories.exists_homeomorph_iUnion_fin_prod`
-/

universe u

open Set Topology

namespace HomologyTheories

variable {E : Type*} [TopologicalSpace E]

/-- An open and closed subset of finitely many copies of a preconnected space consists of
finitely many copies of it. -/
theorem exists_homeomorph_fin_prod_of_isClopen [PreconnectedSpace E] {m : ℕ}
    {S : Set (Fin m × E)} (hS : IsClopen S) : ∃ m' : ℕ, Nonempty (S ≃ₜ Fin m' × E) := by
  have h : S = (Prod.fst '' S) ×ˢ (univ : Set E) := by
    refine Subset.antisymm (fun p hp => ⟨⟨p, hp, rfl⟩, mem_univ _⟩) ?_
    rintro ⟨a, y⟩ ⟨⟨⟨a', y'⟩, hy', rfl⟩, -⟩
    have hc : IsClopen (Prod.mk a' ⁻¹' S) := hS.preimage (Continuous.prodMk_right a')
    exact (hc.eq_univ ⟨y', hy'⟩).ge (mem_univ y)
  exact ⟨Nat.card (Prod.fst '' S), ⟨(Homeomorph.setCongr h).trans
    ((Homeomorph.Set.prod _ _).trans (Homeomorph.prodCongr
      (Finite.equivFin _).toHomeomorphOfDiscrete (Homeomorph.Set.univ E)))⟩⟩

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- The preimage of finitely many copies of a preconnected space under an embedding with open
and closed image consists of finitely many copies of it. -/
theorem exists_homeomorph_preimage_fin_prod [PreconnectedSpace E] {f : A → B} (hf : IsEmbedding f)
    (hc : IsClopen (range f)) {V : Set B} (hV : ∃ m : ℕ, Nonempty (V ≃ₜ Fin m × E)) :
    ∃ m : ℕ, Nonempty (↥(f ⁻¹' V) ≃ₜ Fin m × E) := by
  obtain ⟨m, ⟨e⟩⟩ := hV
  have hW : IsClopen (e '' (Subtype.val ⁻¹' range f : Set V)) := by
    rw [e.image_eq_preimage_symm]
    exact (hc.preimage continuous_subtype_val).preimage e.symm.continuous
  obtain ⟨m', ⟨e'⟩⟩ := exists_homeomorph_fin_prod_of_isClopen hW
  have hg : IsEmbedding (fun x : f ⁻¹' V => (⟨f x.1, x.2⟩ : V)) :=
    IsEmbedding.of_comp ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (hf.comp IsEmbedding.subtypeVal)
  have hr : range (fun x : f ⁻¹' V => (⟨f x.1, x.2⟩ : V)) = Subtype.val ⁻¹' range f := by
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, show f x ∈ V from hx ▸ v.2⟩, Subtype.ext hx⟩
  exact ⟨m', ⟨hg.toHomeomorph.trans ((Homeomorph.setCongr hr).trans ((e.image _).trans e'))⟩⟩

/-- The images of sets made of finitely many copies of a space, one in each member of a finite
family of open embeddings with disjoint images, together consist of finitely many copies of it. -/
theorem exists_homeomorph_iUnion_fin_prod {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] {f : ∀ i, M i → B} (hf : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) {U : ∀ i, Set (M i)}
    (hU : ∀ i, IsOpen (U i)) (hE : ∀ i, ∃ m : ℕ, Nonempty (U i ≃ₜ Fin m × E)) :
    ∃ m : ℕ, Nonempty (↥(⋃ i, f i '' U i) ≃ₜ Fin m × E) := by
  choose k hk using hE
  have he : IsHomeomorph (Sigma.map id fun i x => (hk i).some x :
      (Σ i, ↥(U i)) → Σ i, Fin (k i) × E) :=
    IsHomeomorph.sigmaMap Function.bijective_id fun i => (hk i).some.isHomeomorph
  let e : (Σ i, ↥(U i)) ≃ₜ Fin (Nat.card (Σ i, Fin (k i))) × E :=
    (he.homeomorph _).trans (Homeomorph.sigmaProdDistrib.symm.trans
      (Homeomorph.prodCongr (Finite.equivFin _).toHomeomorphOfDiscrete (Homeomorph.refl E)))
  let g : (Σ i, ↥(U i)) → B := fun p => f p.1 p.2.1
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_sigma fun i => (hf i).continuous.comp continuous_subtype_val
    · rintro ⟨i, a⟩ ⟨j, b⟩ hab
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨a.1, rfl⟩ ⟨b.1, hab.symm⟩
      exact congrArg _ (Subtype.ext ((hf i).injective hab))
    · exact isOpenMap_sigma.2 fun i => (hf i).isOpenMap.comp (hU i).isOpenMap_subtype_val
  have hr : range g = ⋃ i, f i '' U i := by
    ext z
    simp [g]
  exact ⟨_, ⟨((hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm).trans e⟩⟩

end HomologyTheories

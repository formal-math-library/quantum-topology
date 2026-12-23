import Canon.Lemmas.RelativeCohomology.CofibreSequence

/-!
# The exact cohomology sequence of an embedding

For an embedding `i : B → X` the homomorphisms `H^n(X, i(B)) → H^n(X)` and `H^n(X) → H^n(B)` and the
connecting homomorphism `H^n(B) → H^(n + 1)(X, i(B))` form an exact sequence. The cohomology of a
space is here that of its pair with any subset that is empty.

## Main definition

* `ComplementaryLemmas.SingularTheory.connecting`: the connecting homomorphism.

## Main results

* `ComplementaryLemmas.SingularTheory.exact_map_id_map`, `ComplementaryLemmas.SingularTheory.exact_map_connecting`
  and `ComplementaryLemmas.SingularTheory.exact_connecting_map_id`: exactness.
* `ComplementaryLemmas.SingularTheory.map_connecting`: naturality.
-/

universe u v w

open AlgebraicTopology Topology

namespace ComplementaryLemmas.SingularTheory

variable (R : Type w) [CommRing R] (G : Type v) [AddCommGroup G] [Module R G]
  {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] (i : C(B, X)) (hi : IsEmbedding i)

omit [TopologicalSpace X] in
/-- The empty part of a subspace maps into every subset. -/
theorem mapsTo_preimage_empty {Z : Type u} (A : Set X) (g : A → Z) (T : Set Z) :
    Set.MapsTo g (Subtype.val ⁻¹' (∅ : Set X)) T :=
  fun _ h => h.elim

/-- The inverse of an embedding induces a bijection on the cohomology of the source. -/
theorem bijective_map_rangeInverse {T : Set B} (hT : T = ∅) (n : ℕ) :
    Function.Bijective (relativeCohomology.map R G n (rangeInverse i hi)
      (mapsTo_preimage_empty (Set.range i) (rangeInverse i hi) T)) := by
  subst hT
  exact relativeCohomology.bijective_map_of_inverse R G n (rangeInverse i hi) (toRange i) _
    (Set.mapsTo_empty _ _) (toRange_comp_rangeInverse i hi) (rangeInverse_comp_toRange i hi)

/-- Restriction along an embedding, seen on its range. -/
theorem map_rangeInverse_map {T : Set B} {S : Set X} (n : ℕ) (h : Set.MapsTo i T S)
    (c : relativeCohomology R X G S n) :
    relativeCohomology.map R G n (rangeInverse i hi) (mapsTo_preimage_empty (Set.range i) _ T)
        (relativeCohomology.map R G n i h c) =
      relativeCohomology.map R G n ((ContinuousMap.id X).restrict (Set.range i))
        (mapsTo_preimage_empty (Set.range i) _ S) c := by
  rw [relativeCohomology.map_map R G n i (rangeInverse i hi) h
    (mapsTo_preimage_empty (Set.range i) _ T) c (mapsTo_preimage_empty (Set.range i) _ S)]
  have e : i.comp (rangeInverse i hi) = (ContinuousMap.id X).restrict (Set.range i) :=
    ContinuousMap.ext fun s => congrArg Subtype.val (toRange_rangeInverse i hi s)
  exact LinearMap.congr_fun (relativeCohomology.map_congr R G n _ _ e) c

/-- The connecting homomorphism of an embedding. -/
noncomputable def connecting (T : Set B) (n : ℕ) :
    relativeCohomology R B G T n →ₗ[R] relativeCohomology R X G (Set.range i) (n + 1) :=
  (relativeCohomology.connecting R G (Set.range i) (Subtype.val ⁻¹' (∅ : Set X)) n).comp
    (relativeCohomology.map R G n (rangeInverse i hi) (mapsTo_preimage_empty (Set.range i) _ T))

variable {T : Set B} {S : Set X}

include hi in
/-- Exactness at the cohomology of the whole space. -/
theorem exact_map_id_map (hS : S = ∅) (hT : T = ∅) (n : ℕ)
    (h₁ : Set.MapsTo (ContinuousMap.id X) S (Set.range i)) (h₂ : Set.MapsTo i T S) :
    Function.Exact (relativeCohomology.map R G n (ContinuousMap.id X) h₁)
      (relativeCohomology.map R G n i h₂) := by
  subst hS
  refine fun c => ⟨fun hc => ?_, ?_⟩
  · refine relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R G n h₁
      (mapsTo_preimage_empty (Set.range i) _ _) c ?_
    have h := map_rangeInverse_map R G i hi n h₂ c
    rw [hc, map_zero] at h
    exact h.symm
  · rintro ⟨c, rfl⟩
    refine (bijective_map_rangeInverse R G i hi hT n).1 ?_
    rw [map_zero, map_rangeInverse_map]
    exact relativeCohomology.map_restrict_map_id R G n h₁
      (mapsTo_preimage_empty (Set.range i) _ _) c

/-- Exactness at the cohomology of the source. -/
theorem exact_map_connecting (hS : S = ∅) (hT : T = ∅) (n : ℕ) (h : Set.MapsTo i T S) :
    Function.Exact (relativeCohomology.map R G n i h) (connecting R G i hi T n) := by
  subst hS
  refine fun c => ⟨fun hc => ?_, ?_⟩
  · rw [connecting, LinearMap.comp_apply] at hc
    obtain ⟨d, hd⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero R G n
      (Set.empty_subset (Set.range i)) (mapsTo_preimage_empty (Set.range i) _ _) _ hc
    exact ⟨d, (bijective_map_rangeInverse R G i hi hT n).1
      ((map_rangeInverse_map R G i hi n h d).trans hd)⟩
  · rintro ⟨c, rfl⟩
    rw [connecting, LinearMap.comp_apply, map_rangeInverse_map]
    exact relativeCohomology.connecting_map_restrict R G n
      (mapsTo_preimage_empty (Set.range i) _ _) c

/-- Exactness at the cohomology of the pair. -/
theorem exact_connecting_map_id (hS : S = ∅) (hT : T = ∅) (n : ℕ)
    (h : Set.MapsTo (ContinuousMap.id X) S (Set.range i)) :
    Function.Exact (connecting R G i hi T n)
      (relativeCohomology.map R G (n + 1) (ContinuousMap.id X) h) := by
  subst hS
  refine fun c => ⟨fun hc => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R G n h c hc
    obtain ⟨d, rfl⟩ := (bijective_map_rangeInverse R G i hi hT n).2 d
    exact ⟨d, rfl⟩
  · rintro ⟨c, rfl⟩
    exact relativeCohomology.map_id_connecting R G n h _

/-- Naturality of the connecting homomorphism. -/
theorem map_connecting {X' B' : Type u} [TopologicalSpace X'] [TopologicalSpace B'] (i' : C(B', X'))
    (hi' : IsEmbedding i') {T' : Set B'} (f : C(X, X')) (g : C(B, B')) (hfg : f.comp i = i'.comp g)
    (hf : Set.MapsTo f (Set.range i) (Set.range i')) (hg : Set.MapsTo g T T') (n : ℕ)
    (c : relativeCohomology R B' G T' n) :
    relativeCohomology.map R G (n + 1) f hf (connecting R G i' hi' T' n c) =
      connecting R G i hi T n (relativeCohomology.map R G n g hg c) := by
  have h (s : Set.range i) :
      ((toRange i').comp (g.comp (rangeInverse i hi)) s : X') = f s :=
    (congrArg (fun k => k (rangeInverse i hi s)) hfg).symm.trans
      (congrArg (fun s => f (Subtype.val s)) (toRange_rangeInverse i hi s))
  rw [connecting, connecting, LinearMap.comp_apply, LinearMap.comp_apply,
    relativeCohomology.map_connecting R G f hf _ h (mapsTo_preimage_empty (Set.range i) _ _) n]
  refine congrArg _ ?_
  rw [relativeCohomology.map_map R G n (rangeInverse i' hi') _ _ _ c
      (mapsTo_preimage_empty (Set.range i) _ _),
    relativeCohomology.map_map R G n g (rangeInverse i hi) hg _ c
      (mapsTo_preimage_empty (Set.range i) _ _)]
  have e : (rangeInverse i' hi').comp ((toRange i').comp (g.comp (rangeInverse i hi))) =
      g.comp (rangeInverse i hi) :=
    ContinuousMap.ext fun s => rangeInverse_toRange i' hi' _
  exact LinearMap.congr_fun (relativeCohomology.map_congr R G n _ _ e) c

end ComplementaryLemmas.SingularTheory

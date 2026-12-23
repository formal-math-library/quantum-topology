/-
The Euler characteristic of unions of components of curves and surfaces.
-/
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.Reading.Basic
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace

/-!
# Euler characteristics of unions of components

The Euler characteristic of a union of components of a surface is the sum of the weights of the
components of the cobordism that describes it, plus half the number of boundary points.  That of a
union of components of a curve is half the number of boundary points.

## Main results

* `BarNatan.Reading.eulerCharacteristic_iUnion_part`: unions of components of a curve.
* `BarNatan.Reading.IsUnderlying.eulerCharacteristic_iUnion`: unions of components of a surface.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Reading

open CylinderCobordism
open Underlying (component eq_of_mem_pieces eulerCharacteristic_biUnion)

/-- Half the number of boundary points in a set of ports that contains both ends of every arc. -/
theorem pointCount_div_two {k : ℕ} (O : Smoothing k) {α : Type} [DecidableEq α]
    (T : Finset (Fin k ⊕ α)) (hT : ∀ i, Sum.inl i ∈ T → Sum.inl (O.pair i) ∈ T) :
    pointCount T / 2 = (Finset.univ.filter fun i : Fin k => Even (i : ℕ) ∧ Sum.inl i ∈ T).card := by
  have h := O.card_filter_eq_two_mul (fun i => Sum.inl i ∈ T) hT
  rw [pointCount, h, Nat.mul_div_cancel_left _ two_pos]
  simp only [and_comm]

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ} (hS : IsReading b S O l)
  (hS' : IsReading b S' O' l')

include hS in
/-- **Arcs** have Euler characteristic one and **loops** have Euler characteristic zero. -/
theorem eulerCharacteristic_part (m : Fin k ⊕ O.Loop) :
    eulerCharacteristic ↥(part b S l m) = if m.isLeft then 1 else 0 := by
  rcases m with i | a
  · exact hS.eulerCharacteristic_arc _ (hS.part_mem_pieces (Sum.inl i)) (not_disjoint_iff.2
      ⟨b i, hS.mem_part_inl i, mem_sphere_zero_iff_norm.2 (hS.mem i).2⟩)
  · exact hS.eulerCharacteristic_loop _ (hS.loop_mem a).1 (hS.loop_mem a).2

include hS in
/-- **The Euler characteristic of a union of components of a curve** is half the number of its
boundary points. -/
theorem eulerCharacteristic_iUnion_part (T : Finset (Fin k ⊕ O.Loop))
    (hT : ∀ i, Sum.inl i ∈ T → Sum.inl (O.pair i) ∈ T) :
    (∃ N, IsHomologyFinite ↥(⋃ m ∈ T, part b S l m) N) ∧
      eulerCharacteristic ↥(⋃ m ∈ T, part b S l m) = (pointCount T / 2 : ℕ) := by
  classical
  -- one end of every arc has an even number
  set s := T.filter fun m => ∀ i : Fin k, m = Sum.inl i → Even (i : ℕ)
  have hU : ⋃ m ∈ T, part b S l m = ⋃ m ∈ s, part b S l m := by
    refine Subset.antisymm (iUnion₂_subset fun m hm => ?_)
      (biUnion_mono (Finset.filter_subset _ _) fun m _ => subset_rfl)
    rcases m with i | a
    · by_cases hi : Even (i : ℕ)
      · exact subset_iUnion₂_of_subset (Sum.inl i) (Finset.mem_filter.2 ⟨hm, by
          rintro _ ⟨⟩
          exact hi⟩) subset_rfl
      · refine subset_iUnion₂_of_subset (Sum.inl (O.pair i))
          (Finset.mem_filter.2 ⟨hT i hm, ?_⟩)
          (hS.part_eq_part_iff.2 (Or.inr ⟨i, rfl, rfl⟩)).subset
        rintro _ ⟨⟩
        exact (O.even_pair_iff i).2 hi
    · exact subset_iUnion₂_of_subset (Sum.inr a) (Finset.mem_filter.2 ⟨hm, by simp⟩) subset_rfl
  have hχ := eulerCharacteristic_biUnion (s := s) (K := part b S l)
    (fun m _ => hS.isCompact_part m)
    (fun m hm m' hm' h => disjoint_left.2 fun x hx hx' => h ?_)
    fun m _ => hS.isHomologyFinite _ (hS.part_mem_pieces m)
  · rw [hU]
    refine ⟨hχ.1, hχ.2.trans ?_⟩
    simp only [eulerCharacteristic_part hS, Finset.sum_boole]
    have h : s.filter (fun m => m.isLeft) =
        (Finset.univ.filter fun i : Fin k => Even (i : ℕ) ∧ Sum.inl i ∈ T).map Embedding.inl := by
      ext m
      rcases m with i | a <;> simp [s, and_comm]
    rw [pointCount_div_two O T hT, h, Finset.card_map]
  · rcases hS.part_eq_part_iff.1 (eq_of_mem_pieces (hS.part_mem_pieces m)
      (hS.part_mem_pieces m') hx hx') with rfl | ⟨i, rfl, rfl⟩
    · rfl
    · exact absurd ((Finset.mem_filter.1 hm).2 i rfl)
        ((O.even_pair_iff i).1 ((Finset.mem_filter.1 hm').2 _ rfl))

variable {X : Cobordism O O'}

include hS hS' in
/-- **The Euler characteristic of a union of components of a surface** is the sum of the weights of
the components of the cobordism that describes it, plus half the number of boundary points. -/
theorem IsUnderlying.eulerCharacteristic_iUnion (hX : IsUnderlying b l l' C X)
    (hC : IsSurface b S S' C) (T : Finset (Port O O')) (hT : ∀ p ∈ T, ∀ q, X.rel.r p q → q ∈ T) :
    (∃ N, IsHomologyFinite ↥(⋃ p ∈ T, component C (edge b l l' p)) N) ∧
      eulerCharacteristic ↥(⋃ p ∈ T, component C (edge b l l' p)) =
        ∑ r ∈ T.image X.cls, partWeight O O' (r.sup X.genus) r + (pointCount T / 2 : ℕ) := by
  have := hC.locallyConnectedSpace
  have hp := component_edge_mem_pieces hS hS' hC
  have hcls : ∀ p, ⋃ q ∈ X.cls p, component C (edge b l l' q) = component C (edge b l l' p) :=
    fun p => by
      refine Subset.antisymm (iUnion₂_subset fun q hq => ((hX.rel_iff p q).1 (X.mem_cls.1 hq)).ge)
        (subset_iUnion₂_of_subset p (X.mem_cls.2 (X.rel.refl p)) subset_rfl)
  have hU : ⋃ p ∈ T, component C (edge b l l' p) =
      ⋃ r ∈ T.image X.cls, ⋃ q ∈ r, component C (edge b l l' q) := by
    rw [Finset.set_biUnion_finset_image]
    exact iUnion₂_congr fun p _ => (hcls p).symm
  have hpc : ∀ p, IsCompact (component C (edge b l l' p)) := fun p =>
    hC.isCompact.of_isClosed_subset (isClosed_of_mem_pieces hC.isCompact.isClosed (hp p))
      (subset_of_mem_pieces (hp p))
  have hχ := eulerCharacteristic_biUnion (s := T.image X.cls)
    (K := fun r => ⋃ q ∈ r, component C (edge b l l' q)) (fun r hr => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
      exact (hcls p).symm ▸ hpc p) (fun r hr r' hr' h => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hr'
      simp only [Function.onFun, hcls]
      exact disjoint_left.2 fun x hx hx' => h (X.cls_eq_of_rel ((hX.rel_iff p p').2
        (eq_of_mem_pieces (hp p) (hp p') hx hx')))) fun r hr => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
      exact (hcls p).symm ▸ hC.isHomologyFinite _ (hp p)
  rw [hU]
  refine ⟨hχ.1, hχ.2.trans ?_⟩
  have h1 : ∀ r ∈ T.image X.cls, eulerCharacteristic ↥(⋃ q ∈ r, component C (edge b l l' q)) =
      partWeight O O' (r.sup X.genus) r + (pointCount r / 2 : ℕ) := fun r hr => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    rw [hcls, hX.euler_eq, X.sup_genus_cls, partWeight]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  have h2 := sum_card_image_filter_cls X.rel T hT
    (Finset.univ.filter fun i : Fin k => Even (i : ℕ)) (Sum.inl : Fin k → Port O O') id
    (fun b b' (h : b = b') => h ▸ X.rel.refl _)
  simp only [Finset.image_id, Finset.filter_filter] at h2
  rw [pointCount_div_two O T fun i hi => hT _ hi _ (X.rel_pair i), ← h2, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
  exact congrArg Nat.cast (pointCount_div_two O (X.cls p) fun i hi =>
    X.mem_cls.2 (X.rel.trans (X.mem_cls.1 hi) (X.rel_pair i)))

end BarNatan.Reading

end

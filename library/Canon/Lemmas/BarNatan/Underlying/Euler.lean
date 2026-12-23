/-
The Euler characteristic of unions of components.
-/
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.Underlying.Surface
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace

/-!
# Euler characteristics of unions of components

The Euler characteristic of a union of components of a surface is the sum of the weights of the
components of the underlying cobordism, plus half the number of boundary points.  That of a union of
components of a curve is half the number of boundary points.

## Main results

* `BarNatan.Underlying.eulerCharacteristic_part`: arcs and loops.
* `BarNatan.Underlying.eulerCharacteristic_iUnion_part`: unions of components of a curve.
* `BarNatan.Underlying.IsUnderlying.eulerCharacteristic_iUnion`: unions of components of a surface.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}
  {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
  {hS' : IsSmoothing (range b) S'}

/-- **Arcs** have Euler characteristic one and **loops** have Euler characteristic zero. -/
theorem eulerCharacteristic_part (m : Fin k ⊕ (smoothing hb hS).Loop) :
    eulerCharacteristic ↥(part hb hS m) = if m.isLeft then 1 else 0 := by
  obtain ⟨hn, hc, hK, hsub, hf⟩ := isNeatCurve_of_mem_pieces hS (part_mem_pieces hb hS m)
  rcases m with i | K
  · obtain ⟨hi, hi1⟩ := mem_of_isSmoothing hS i
    have := (exists_ends hn hc hK hsub hf ⟨b i, mem_connectedComponentIn hi,
      mem_sphere_zero_iff_norm.2 hi1⟩).2
    exact Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace _
  · obtain ⟨e⟩ := nonempty_homeomorph_circle_of_disjoint hn hc hK hsub K.2.2
    obtain ⟨f, -⟩ := isCollapse_shrink.exists_homotopyEquiv (range_shrink ▸ hsub)
    rw [← eulerCharacteristic_eq_of_homotopyEquiv f, ← eulerCharacteristic_eq_of_homeomorph e]
    rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.prodPUnit Circle),
      (Manifold.eulerCharacteristic_circle_prod_eq_zero
        (isHomologyFinite_of_contractibleSpace (X := PUnit))).2]
    rfl

/-- Half the number of boundary points in a set of ports that contains both ends of every arc. -/
theorem pointCount_div_two {k : ℕ} (O : Smoothing k) {α : Type} [DecidableEq α]
    (T : Finset (Fin k ⊕ α)) (hT : ∀ i, Sum.inl i ∈ T → Sum.inl (O.pair i) ∈ T) :
    pointCount T / 2 = (Finset.univ.filter fun i : Fin k => Even (i : ℕ) ∧ Sum.inl i ∈ T).card := by
  have h := O.card_filter_eq_two_mul (fun i => Sum.inl i ∈ T) hT
  rw [pointCount, h, Nat.mul_div_cancel_left _ two_pos]
  simp only [and_comm]

/-- **The Euler characteristic of a union of components of a curve** is half the number of its
boundary points. -/
theorem eulerCharacteristic_iUnion_part (T : Finset (Fin k ⊕ (smoothing hb hS).Loop))
    (hT : ∀ i, Sum.inl i ∈ T → Sum.inl ((smoothing hb hS).pair i) ∈ T) :
    (∃ N, IsHomologyFinite ↥(⋃ m ∈ T, part hb hS m) N) ∧
      eulerCharacteristic ↥(⋃ m ∈ T, part hb hS m) = (pointCount T / 2 : ℕ) := by
  classical
  -- one end of every arc has an even number
  set s := T.filter fun m => ∀ i : Fin k, m = Sum.inl i → Even (i : ℕ)
  have hU : ⋃ m ∈ T, part hb hS m = ⋃ m ∈ s, part hb hS m := by
    refine Subset.antisymm (iUnion₂_subset fun m hm => ?_)
      (biUnion_mono (Finset.filter_subset _ _) fun m _ => subset_rfl)
    rcases m with i | K
    · by_cases hi : Even (i : ℕ)
      · exact subset_iUnion₂_of_subset (Sum.inl i) (Finset.mem_filter.2 ⟨hm, by
          rintro _ ⟨⟩
          exact hi⟩) subset_rfl
      · refine subset_iUnion₂_of_subset (Sum.inl ((smoothing hb hS).pair i))
          (Finset.mem_filter.2 ⟨hT i hm, ?_⟩)
          (component_otherEnd (injective_of_strictMono_arg hb) hS i).symm.subset
        rintro _ ⟨⟩
        exact ((smoothing hb hS).even_pair_iff i).2 hi
    · exact subset_iUnion₂_of_subset (Sum.inr K) (Finset.mem_filter.2 ⟨hm, by simp⟩) subset_rfl
  have hp := fun m => isNeatCurve_of_mem_pieces hS (part_mem_pieces hb hS m)
  have hχ := eulerCharacteristic_biUnion (s := s) (K := part hb hS) (fun m _ => (hp m).2.1)
    (fun m hm m' hm' h => disjoint_left.2 fun x hx hx' => h ?_)
    fun m _ => exists_isHomologyFinite_of_isNeatCurve (hp m).1 (hp m).2.1 (hp m).2.2.2.1
  · rw [hU]
    refine ⟨hχ.1, hχ.2.trans ?_⟩
    simp only [eulerCharacteristic_part, Finset.sum_boole]
    have h : s.filter (fun m => m.isLeft) =
        (Finset.univ.filter fun i : Fin k => Even (i : ℕ) ∧ Sum.inl i ∈ T).map Embedding.inl := by
      ext m
      rcases m with i | K <;> simp [s, and_comm]
    rw [pointCount_div_two (smoothing hb hS) T hT, h, Finset.card_map]
  · have heq := eq_of_mem_pieces (part_mem_pieces hb hS m) (part_mem_pieces hb hS m') hx hx'
    have hmem := fun i => mem_connectedComponentIn (mem_of_isSmoothing hS i).1
    have hloop : ∀ i (K : (smoothing hb hS).Loop), part hb hS (Sum.inl i) ≠ K.1 := fun i K h =>
      disjoint_left.1 K.2.2 (h ▸ hmem i) (mem_sphere_zero_iff_norm.2 (mem_of_isSmoothing hS i).2)
    rcases m with i | K <;> rcases m' with j | K'
    · have hi := (Finset.mem_filter.1 hm).2 i rfl
      have hj := (Finset.mem_filter.1 hm').2 j rfl
      rcases (mem_component_iff (injective_of_strictMono_arg hb) hS (i := i)).1
        (heq.symm.subset (hmem j)) with h | h
      · rw [h]
      · rw [h] at hj
        exact absurd hi (((smoothing hb hS).even_pair_iff i).1 hj)
    · exact (hloop i K' heq).elim
    · exact (hloop j K heq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext heq)

/-- **The Euler characteristic of a union of components of a surface** is the sum of the weights of
the components of the underlying cobordism, plus half the number of boundary points. -/
theorem IsUnderlying.eulerCharacteristic_iUnion {X : Cobordism (smoothing hb hS) (smoothing hb hS')}
    (hX : IsUnderlying hb hS hS' C X) (hC : IsCobordism (range b) S' S C)
    (T : Finset (Port (smoothing hb hS) (smoothing hb hS')))
    (hT : ∀ p ∈ T, ∀ q, X.rel.r p q → q ∈ T) :
    (∃ N, IsHomologyFinite ↥(⋃ p ∈ T, component C (edge hb hS hS' p)) N) ∧
      eulerCharacteristic ↥(⋃ p ∈ T, component C (edge hb hS hS' p)) =
        ∑ r ∈ T.image X.cls, partWeight (smoothing hb hS) (smoothing hb hS') (r.sup X.genus) r +
          (pointCount T / 2 : ℕ) := by
  have := locallyConnectedSpace_of_isNeatSurface hC.2.2.2.2.1 hC.2.2.1.isClosed hC.2.2.2.1
  have hp := fun p => component_mem_pieces (isConnected_edge hb hS hS' p) (edge_subset hb hS hC p)
  have hcls : ∀ p, ⋃ q ∈ X.cls p, component C (edge hb hS hS' q) =
      component C (edge hb hS hS' p) := fun p => by
    refine Subset.antisymm (iUnion₂_subset fun q hq => ((hX.rel_iff p q).1 (X.mem_cls.1 hq)).ge)
      (subset_iUnion₂_of_subset p (X.mem_cls.2 (X.rel.refl p)) subset_rfl)
  have hU : ⋃ p ∈ T, component C (edge hb hS hS' p) =
      ⋃ r ∈ T.image X.cls, ⋃ q ∈ r, component C (edge hb hS hS' q) := by
    rw [Finset.set_biUnion_finset_image]
    exact iUnion₂_congr fun p _ => (hcls p).symm
  have hpc : ∀ p, IsCompact (component C (edge hb hS hS' p)) := fun p =>
    hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces hC.2.2.1.isClosed (hp p))
      (subset_of_mem_pieces (hp p))
  have hpf : ∀ p, ∃ N, IsHomologyFinite ↥(component C (edge hb hS hS' p)) N := fun p =>
    exists_isHomologyFinite_of_isNeatSurface (isNeatSurface_of_isClosed_sdiff hC.2.2.2.2.1
      (subset_of_mem_pieces (hp p)) (isClosed_sdiff_of_mem_pieces hC.2.2.1.isClosed (hp p)))
      (hpc p) ((subset_of_mem_pieces (hp p)).trans hC.2.2.2.1)
  have hχ := eulerCharacteristic_biUnion (s := T.image X.cls)
    (K := fun r => ⋃ q ∈ r, component C (edge hb hS hS' q)) (fun r hr => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
      exact (hcls p).symm ▸ hpc p) (fun r hr r' hr' h => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hr'
      simp only [Function.onFun, hcls]
      exact disjoint_left.2 fun x hx hx' => h (X.cls_eq_of_rel ((hX.rel_iff p p').2
        (eq_of_mem_pieces (hp p) (hp p') hx hx')))) fun r hr => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
      exact (hcls p).symm ▸ hpf p
  rw [hU]
  refine ⟨hχ.1, hχ.2.trans ?_⟩
  have h1 : ∀ r ∈ T.image X.cls,
      eulerCharacteristic ↥(⋃ q ∈ r, component C (edge hb hS hS' q)) =
        partWeight (smoothing hb hS) (smoothing hb hS') (r.sup X.genus) r +
          (pointCount r / 2 : ℕ) := fun r hr => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    rw [hcls, hX.euler_eq, X.sup_genus_cls, partWeight]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  have h2 := sum_card_image_filter_cls X.rel T hT
    (Finset.univ.filter fun i : Fin k => Even (i : ℕ))
    (Sum.inl : Fin k → Port (smoothing hb hS) (smoothing hb hS')) id
    (fun b b' (h : b = b') => h ▸ X.rel.refl _)
  simp only [Finset.image_id, Finset.filter_filter] at h2
  rw [pointCount_div_two (smoothing hb hS) T fun i hi => hT _ hi _ (X.rel_pair i), ← h2,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
  exact congrArg Nat.cast (pointCount_div_two (smoothing hb hS) (X.cls p) fun i hi =>
    X.mem_cls.2 (X.rel.trans (X.mem_cls.1 hi) (X.rel_pair i)))

end BarNatan.Underlying

end

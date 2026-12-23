/-
The crossings on a disc of the zeros of one function in a tetrahedron.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Arcs
import Canon.Bridge.Proofs.KneserMilnor.Count.Position
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The rim of a disc in a tetrahedron

A zero common to two triangles is a crossing.  So when a component of the zeros in a tetrahedron is
a disc, its crossings are linked along its rim by partners on the facets of the tetrahedron.

* `KneserMilnor.exists_side_of_mem`, `KneserMilnor.isCrossing_of_mem_two`.
* `KneserMilnor.reflTransGen_of_rim`.
-/

open Set Metric Topology Geometry Canon Canon.Chartwise

noncomputable section

namespace KneserMilnor

/-- The components of a closed set are closed. -/
theorem isClosed_componentIn {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F)
    (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A crossing in a face is on a side of it. -/
theorem exists_side_of_mem (hf : IsTransverseTo K f) {s : Finset E} (hs : s ∈ K.faces) {a : E}
    (ha : IsCrossing K f a) (has : a ∈ convexHull ℝ (s : Set E)) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := by
  obtain ⟨h0, t, ht, h2, hat⟩ := ha
  have hsub := edge_subset hf ht h2 hs h0 hat has
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
  rw [Finset.coe_pair, convexHull_pair] at hat
  exact ⟨p, hsub (by simp), q, hsub (by simp), hpq, hat⟩

omit [FiniteDimensional ℝ E] in
/-- A zero in two different triangles is a crossing. -/
theorem isCrossing_of_mem_two (hf : IsTransverseTo K f) {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (hst : (s ∩ t).card ≤ 2) {z : E} (h0 : f z = 0)
    (hzs : z ∈ convexHull ℝ (s : Set E)) (hzt : z ∈ convexHull ℝ (t : Set E)) :
    IsCrossing K f z := by
  have hz := K.inter_subset_convexHull hs ht ⟨hzs, hzt⟩
  rw [← Finset.coe_inter] at hz
  have hne : (s ∩ t).Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨z, hz⟩
  have hK : s ∩ t ∈ K.faces := K.down_closed hs Finset.inter_subset_left hne
  refine ⟨h0, s ∩ t, hK, le_antisymm hst (Nat.succ_le_of_lt (lt_of_le_of_ne
    (Finset.card_pos.2 hne) fun h1 => ?_)), hz⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1.symm
  rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hz
  exact hf.apply_vertex_ne_zero (hv ▸ hK) (hz ▸ h0)

/-- The crossings on a disc of the zeros in a tetrahedron are linked along its rim by partners on
the facets. -/
theorem reflTransGen_of_rim (hf : IsTransverseTo K f) (hd : IsSmoothNear K f) {T : Finset E}
    (hT : T ∈ K.faces) (h4 : T.card = 4) {a b : E} (ha : IsCrossing K f a) (hb : IsCrossing K f b)
    (e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) a)
    (he : ∀ z, (∃ v ∈ T, (e z).1 ∈ convexHull ℝ ((T : Set E) \ {v})) ↔ ‖z.1‖ = 1)
    (hab : b ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) a) :
    Relation.ReflTransGen
      (fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ s ⊆ T ∧ ArePartners (fun _ => f) 1 s x y) a b := by
  set R := fun x y => ∃ s ∈ K.faces, s.card = 3 ∧ s ⊆ T ∧ ArePartners (fun _ => f) 1 s x y
  let tr : E → Set E := fun v => {z | f z = 0} ∩ convexHull ℝ (((T.erase v) : Finset E) : Set E)
  have hfacet : ∀ v ∈ T, T.erase v ∈ K.faces ∧ (T.erase v).card = 3 := fun v hv => by
    have h3 : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, h4]
    exact ⟨K.down_closed hT (T.erase_subset v) (Finset.card_pos.1 (by omega)), h3⟩
  have hedge : ∀ z ∈ convexHull ℝ (T : Set E), IsCrossing K f z → ∃ v ∈ T, z ∈ tr v := by
    intro z hzT hz
    obtain ⟨p, hp', q, hq', hpq, hzpq⟩ := exists_side_of_mem hf hT hz hzT
    obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({p, q} : Finset E).card < T.card by rw [Finset.card_pair hpq, h4]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    exact ⟨v, hv, hz.1, segment_subset_convexHull (Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨Ne.symm hv'.1, hp'⟩)) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hv'.2, hq'⟩)) hzpq⟩
  -- two crossings on one trace are equal or partners
  have hlink : ∀ {v z c d}, v ∈ T → IsCrossing K f c → IsCrossing K f d →
      c ∈ connectedComponentIn (tr v) z → d ∈ connectedComponentIn (tr v) z →
      Relation.ReflTransGen R c d := by
    intro v z c d hv hc hd hcz hdz
    rcases eq_or_ne c d with rfl | hne
    · exact .refl
    exact .single ⟨T.erase v, (hfacet v hv).1, (hfacet v hv).2, T.erase_subset v, hne,
      (connectedComponentIn_eq hcz).le hdz,
      exists_side_of_mem hf (hfacet v hv).1 hc (connectedComponentIn_subset _ _ hcz).2,
      exists_side_of_mem hf (hfacet v hv).1 hd (connectedComponentIn_subset _ _ hdz).2⟩
  set M : Set E := (fun z => (e z).1) '' {z : closedBall (0 : ℂ) 1 | ‖z.1‖ = 1}
  have hMc : IsPreconnected M := by
    have hsph : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖z.1‖ = 1} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1 using 1
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ mem_sphere_zero_iff_norm.2 hw, fun hz =>
        ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩⟩
    exact hsph.image _ (continuous_subtype_val.comp e.continuous).continuousOn
  have hM : ∀ z ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) a,
      IsCrossing K f z → ∃ v ∈ T, z ∈ tr v ∧ z ∈ M := fun z hz hzc =>
    let ⟨v, hv, hzv⟩ := hedge z (connectedComponentIn_subset _ _ hz).2 hzc
    ⟨v, hv, hzv, e.symm ⟨z, hz⟩,
      (he _).1 ⟨v, hv, by rw [e.apply_symm_apply, ← Finset.coe_erase]; exact hzv.2⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
  set A : Set (Set E) := ⋃ v ∈ T, connectedComponentIn (tr v) '' tr v
  have hA : A.Finite := T.finite_toSet.biUnion fun v hv =>
    hf.finite_components hd (hfacet v hv).1 (hfacet v hv).2
  have hclosed : ∀ C ∈ A, IsClosed C := by
    intro C hC
    obtain ⟨v, hv, y, -, rfl⟩ := mem_iUnion₂.1 hC
    refine isClosed_componentIn ?_ _
    simp only [tr]
    rw [inter_comm]
    exact (hd.continuousOn.mono (K.convexHull_subset_space (hfacet _ hv).1)
      ).preimage_isClosed_of_isClosed ((T.erase v).finite_toSet.isCompact_convexHull
        (𝕜 := ℝ)).isClosed isClosed_singleton
  have hcov : M ⊆ ⋃ C ∈ A, C := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hv'⟩ := (he w).2 hw
    rw [← Finset.coe_erase] at hv'
    have hwv : (e w).1 ∈ tr v := ⟨(connectedComponentIn_subset _ _ (e w).2).1, hv'⟩
    exact mem_biUnion (mem_iUnion₂.2 ⟨v, hv, mem_image_of_mem _ hwv⟩)
      (mem_connectedComponentIn hwv)
  -- two traces meet in crossings only
  have hrel : ∀ C ∈ A, ∀ D ∈ A, (M ∩ (C ∩ D)).Nonempty →
      C = D ∨ ∃ z, IsCrossing K f z ∧ z ∈ C ∧ z ∈ D := by
    rintro _ hC _ hD ⟨z, -, hzC, hzD⟩
    obtain ⟨v, hv, y, -, rfl⟩ := mem_iUnion₂.1 hC
    obtain ⟨w, hw, y', -, rfl⟩ := mem_iUnion₂.1 hD
    rcases eq_or_ne v w with rfl | hvw
    · exact .inl ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzD).symm)
    have hcard : (T.erase v ∩ T.erase w).card ≤ 2 := by
      rw [Finset.inter_erase, Finset.inter_eq_left.2 (T.erase_subset v),
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hvw.symm, hw⟩), (hfacet v hv).2]
    exact .inr ⟨z, isCrossing_of_mem_two hf (hfacet v hv).1 (hfacet w hw).1 hcard
      (connectedComponentIn_subset _ _ hzC).1 (connectedComponentIn_subset _ _ hzC).2
      (connectedComponentIn_subset _ _ hzD).2, hzC, hzD⟩
  obtain ⟨va, hva, haa, haM⟩ := hM a
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩)) ha
  obtain ⟨vb, hvb, hbb, hbM⟩ := hM b hab hb
  have hCa : connectedComponentIn (tr va) a ∈ A :=
    mem_iUnion₂.2 ⟨va, hva, mem_image_of_mem _ haa⟩
  have hCb : connectedComponentIn (tr vb) b ∈ A :=
    mem_iUnion₂.2 ⟨vb, hvb, mem_image_of_mem _ hbb⟩
  have hchain := reflTransGen_of_isPreconnected (F := id)
    (R := fun C D => D ∈ A ∧ (C = D ∨ ∃ z, IsCrossing K f z ∧ z ∈ C ∧ z ∈ D)) hMc hA hclosed hcov
    (fun C hC D hD h => ⟨hD, hrel C hC D hD h⟩) hCa hCb ⟨a, haM, mem_connectedComponentIn haa⟩
    ⟨b, hbM, mem_connectedComponentIn hbb⟩
  -- the crossings on a linked trace are linked with the first
  suffices key : ∀ D, Relation.ReflTransGen
      (fun C D => D ∈ A ∧ (C = D ∨ ∃ z, IsCrossing K f z ∧ z ∈ C ∧ z ∈ D))
      (connectedComponentIn (tr va) a) D → ∀ w ∈ D, IsCrossing K f w → Relation.ReflTransGen R a w
    from key _ hchain b (mem_connectedComponentIn hbb) hb
  intro D hD
  induction hD with
  | refl => exact fun w hw hwc => hlink hva ha hwc (mem_connectedComponentIn haa) hw
  | @tail C D _ h ih =>
    rcases h with ⟨hDA, rfl | ⟨z, hz, hzC, hzD⟩⟩
    · exact ih
    obtain ⟨v, hv, y, -, rfl⟩ := mem_iUnion₂.1 hDA
    exact fun w hw hwc => (ih z hzC hz).trans (hlink hv hz hwc hzD hw)

end KneserMilnor

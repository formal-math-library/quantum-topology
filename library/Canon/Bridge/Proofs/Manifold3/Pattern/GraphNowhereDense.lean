/-
The traces are nowhere dense in the boundary.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.MarkedCut
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Boundary

/-!
# Graphs in the boundary surface

A union of edges of a finite complex contains no open piece of the boundary surface, by invariance
of dimension. So the patterned part of a marked complex is not all traces unless it is empty, as a
ball of a tower of cuts demands.

## Main results

* `Manifold3.Pattern.boundary_subset_closure_diff`: the boundary off the graph is dense in it.
* `Manifold3.Pattern.patterned_diff_traces_nonempty`: the condition on balls.
-/

noncomputable section

open Set Geometry TopManifold

namespace Manifold3.Pattern

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E} {G : Set E}

/-- No open piece of the plane goes injectively into a segment. -/
theorem not_mapsTo_segment {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContinuousOn f U) (hinj : InjOn f U) (a b : E) :
    ¬ MapsTo f U (segment ℝ a b) := by
  intro hm
  obtain ⟨φ, hφ⟩ : ∃ φ : StrongDual ℝ E, ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ a b,
      φ x = φ y → x = y := by
    by_cases hab : b - a = 0
    · refine ⟨0, fun x hx y hy _ => ?_⟩
      rw [sub_eq_zero.1 hab, segment_same, mem_singleton_iff] at hx hy
      rw [hx, hy]
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hab
    refine ⟨φ, fun x hx y hy hxy => ?_⟩
    rw [segment_eq_image'] at hx hy
    obtain ⟨t, -, rfl⟩ := hx
    obtain ⟨t', -, rfl⟩ := hy
    simp only [map_add, map_smul, hφ, smul_eq_mul, mul_one, add_right_inj] at hxy
    rw [hxy]
  have h := Brouwer.finrank_le_of_continuousOn_injOn hU hne (f := fun v => φ (f v))
    (φ.continuous.comp_continuousOn hf)
    fun v hv w hw h => hinj hv hw (hφ _ (hm hv) _ (hm hw) h)
  simp at h

/-- An open piece of the plane avoids finitely many closed sets of which none contains an open
piece of it. -/
theorem exists_open_avoiding {Y ι : Type*} [TopologicalSpace Y] {s : Set ι} (hs : s.Finite)
    {C : ι → Set Y} (hC : ∀ i ∈ s, IsClosed (C i)) {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ i ∈ s, ∀ V : Set Y, IsOpen V → V.Nonempty → V ⊆ U → ¬ V ⊆ C i) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ i ∈ s, Disjoint V (C i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨U, hU, hne, subset_rfl, fun i hi => hi.elim⟩
  | @insert i t _ _ ih =>
    obtain ⟨V, hV, hVne, hVU, hd⟩ := ih (fun j hj => hC j (mem_insert_of_mem i hj))
      fun j hj => h j (mem_insert_of_mem i hj)
    refine ⟨V \ C i, hV.sdiff (hC i (mem_insert i t)), ?_, sdiff_subset.trans hVU, ?_⟩
    · rw [sdiff_nonempty]
      exact h i (mem_insert i t) V hV hVne hVU
    · rintro j (rfl | hj)
      exacts [disjoint_sdiff_left, (hd j hj).mono_left sdiff_subset]

/-- **The boundary off an edge union is dense in the boundary.** -/
theorem boundary_subset_closure_diff (hK : K.faces.Finite) (hG : IsEdgeUnion K G) :
    boundary 3 K.space ⊆ closure (boundary 3 K.space \ Subtype.val ⁻¹' G) := by
  classical
  intro x hx
  rw [mem_closure_iff]
  intro O hO hxO
  obtain ⟨Φ, hΦ, h0⟩ := hx
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 3 :=
    fun u => ⟨WithLp.toLp 2 ![0, u 0, u 1], by simp⟩
  have hg : Continuous g := (show Continuous fun u : EuclideanSpace ℝ (Fin 2) =>
    (WithLp.toLp 2 ![0, u 0, u 1] : EuclideanSpace ℝ (Fin 3)) by fun_prop).subtype_mk _
  have hginj : Function.Injective g := fun u v huv => by
    have h := congrArg Subtype.val huv
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simpa [g] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
    · simpa [g] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h
  let U : Set (EuclideanSpace ℝ (Fin 2)) := g ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' O)
  have hU : IsOpen U := (Φ.isOpen_inter_preimage_symm hO).preimage hg
  have hne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 ![(Φ x).1 1, (Φ x).1 2], ?_⟩
    have hgx : g (WithLp.toLp 2 ![(Φ x).1 1, (Φ x).1 2]) = Φ x := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [g, h0]
    exact ⟨hgx ▸ Φ.map_source hΦ, by
      rw [mem_preimage, hgx, Φ.left_inv hΦ]; exact hxO⟩
  let f : EuclideanSpace ℝ (Fin 2) → E := fun u => (Φ.symm (g u) : K.space)
  have hf : ContinuousOn f U := continuous_subtype_val.comp_continuousOn
    (Φ.continuousOn_symm.comp hg.continuousOn fun u hu => hu.1)
  have hinj : InjOn f U := fun u hu v hv huv =>
    hginj (Φ.symm.injOn hu.1 hv.1 (Subtype.ext huv))
  let s := {t ∈ K.faces | t.card ≤ 2 ∧ convexHull ℝ (t : Set E) ⊆ G}
  have hsub : ∀ t ∈ s, ∀ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V → V.Nonempty → V ⊆ U →
      ¬ MapsTo f V (convexHull ℝ (t : Set E)) := by
    rintro t ⟨ht, h2, -⟩ V hV hVne hVU hm
    obtain ⟨a, b, rfl⟩ : ∃ a b, t = {a, b} := by
      rcases Nat.le_iff_lt_or_eq.1 h2 with h | h
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
          (le_antisymm (Nat.le_of_lt_succ h) (K.nonempty_of_mem_faces ht).card_pos)
        exact ⟨a, a, by simp⟩
      · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
        exact ⟨a, b, rfl⟩
    refine not_mapsTo_segment hV hVne (hf.mono hVU) (hinj.mono hVU) a b ?_
    rwa [← convexHull_pair, ← Finset.coe_pair]
  have hfU : Continuous fun u : U => f u := hf.domRestrict
  obtain ⟨V, hV, ⟨u, hu⟩, -, hd⟩ := exists_open_avoiding (hK.sep _ : s.Finite)
    (C := fun t => (fun u : U => f u) ⁻¹' convexHull ℝ (t : Set E))
    (fun t _ => (t.finite_toSet.isClosed_convexHull ℝ).preimage hfU) isOpen_univ
    (@univ_nonempty U hne.to_subtype) fun t ht V hV hVne _ hVt =>
      hsub t ht (Subtype.val '' V) (hU.isOpenMap_subtype_val V hV) (hVne.image _)
        (Subtype.coe_image_subset U V) fun z ⟨w, hw, hwz⟩ => hwz ▸ hVt hw
  have hgu : g u ∈ Φ.target ∧ Φ.symm (g u) ∈ O := u.2
  refine ⟨Φ.symm (g u), hgu.2, (mem_boundary_iff_of_mem_source Φ (Φ.map_target hgu.1)).2 ?_,
    fun hG' => ?_⟩
  · rw [Φ.right_inv hgu.1]
    simp [g]
  · obtain ⟨t, ht, hft⟩ := mem_iUnion₂.1 (hG.symm.subset (show f u ∈ G from hG'))
    exact Set.disjoint_left.1 (hd t ht) hu hft

/-- **The patterned part of a marked complex is not all traces**, once it is not empty. -/
theorem patterned_diff_traces_nonempty (hK : K.faces.Finite) {cusp sides : Set E}
    {left : Set ((unitInterval → E) × (unitInterval → E))}
    (hG : IsEdgeUnion K G) (hcusp : IsClosed cusp)
    (h : ¬ boundary 3 K.space ⊆ Subtype.val ⁻¹' cusp) :
    ((complexMarking K cusp sides G left).patterned \
      (complexMarking K cusp sides G left).traces).Nonempty := by
  obtain ⟨x, hx, hxc⟩ := not_subset.1 h
  obtain ⟨y, hyc, hy, hyG⟩ := mem_closure_iff.1 (boundary_subset_closure_diff hK hG hx)
    (Subtype.val ⁻¹' cusp)ᶜ (hcusp.preimage continuous_subtype_val).isOpen_compl hxc
  exact ⟨y, subset_closure ⟨hy, hyc⟩, hyG⟩

end Manifold3.Pattern

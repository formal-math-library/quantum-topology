/-
The pieces of an arc placed diagram each hold one of its further points.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairFrame
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcEnds

/-!
# Further points of arc placed diagrams

From every further point the knot runs in the side to a basepoint and arrives from outside the
closed side from a basepoint.  The shadows of these arcs join the further points to the basepoints
in the pieces off the lower and off the upper circles, so each piece holds one further point.

## Main results

* `FloerAnalysis.BP.IsArcPlaced.isFurtherPoints`.
* `FloerAnalysis.BP.IsArcPlaced.hasPointEach_lower`, `.hasPointEach_upper`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Real

namespace FloerAnalysis.BP

open Canon MOV

/-- The angles in a half open turn at which an injective loop is in a finite set are finitely
many. -/
theorem finite_angles {X : Type*} {K : Circle → X} (hK : Injective K) {F : Set X} (hF : F.Finite)
    (a : ℝ) : {s ∈ Ioc a (a + 2 * π) | K (Circle.exp s) ∈ F}.Finite :=
  Finite.of_finite_image ((hF.preimage hK.injOn).subset fun _ ⟨_, hs, hu⟩ => hu ▸ hs.2)
    fun s hs t ht he => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have := Real.pi_pos
      obtain rfl : m = 0 := by
        have h1 : (m : ℝ) < 1 := by nlinarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
        have h2 : (-1 : ℝ) < m := by nlinarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
        have h1' : m < 1 := by exact_mod_cast h1
        have h2' : -1 < m := by exact_mod_cast h2
        omega
      simpa using hm

/-- A loop at a point of a finite set returns to the set after an interval off it, and left it
before one. -/
theorem exists_next_prev {X : Type*} {K : Circle → X} (hK : Injective K) {F : Set X}
    (hF : F.Finite) {θ : ℝ} (hθ : K (Circle.exp θ) ∈ F) :
    (∃ θ', θ < θ' ∧ K (Circle.exp θ') ∈ F ∧ ∀ s ∈ Ioo θ θ', K (Circle.exp s) ∉ F) ∧
      ∃ θ', θ' < θ ∧ K (Circle.exp θ') ∈ F ∧ ∀ s ∈ Ioo θ' θ, K (Circle.exp s) ∉ F := by
  have h2 := Real.two_pi_pos
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ⟨ht, htF⟩, hmin⟩ := Set.exists_min_image _ id (finite_angles hK hF θ)
      ⟨θ + 2 * π, ⟨by linarith, le_rfl⟩, by rwa [Circle.periodic_exp θ]⟩
    exact ⟨t, ht.1, htF, fun s hs hsF => absurd (hmin s ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hsF⟩)
      (not_le.2 hs.2)⟩
  · -- turn the loop round
    obtain ⟨t, ⟨ht, htF⟩, hmin⟩ := Set.exists_min_image _ id
      (finite_angles (hK.comp inv_injective) hF (-θ))
      ⟨-θ + 2 * π, ⟨by linarith, le_rfl⟩, by
        simpa [Circle.periodic_exp (-θ)] using hθ⟩
    refine ⟨-t, by linarith [ht.1], by simpa using htF, fun s hs hsF => ?_⟩
    refine absurd (hmin (-s) ⟨⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩, by simpa using hsF⟩) ?_
    simp only [id, not_le]
    linarith [hs.1]

/-- An interval of a loop off the frontier of a set is in it or outside its closure, as one
point is. -/
theorem forall_mem_or_notMem_closure {X : Type*} [TopologicalSpace X] {K : Circle → X}
    (hK : Continuous K) {U : Set X} (hU : IsOpen U) {a b : ℝ}
    (hoff : ∀ s ∈ Ioo a b, K (Circle.exp s) ∉ frontier U) {t : ℝ} (ht : t ∈ Ioo a b) :
    (K (Circle.exp t) ∈ U → ∀ s ∈ Ioo a b, K (Circle.exp s) ∈ U) ∧
      (K (Circle.exp t) ∉ closure U → ∀ s ∈ Ioo a b, K (Circle.exp s) ∉ closure U) := by
  have hpre : IsPreconnected ((fun s => K (Circle.exp s)) '' Ioo a b) :=
    isPreconnected_Ioo.image _ (hK.comp Circle.exp.continuous).continuousOn
  have hcases : (fun s => K (Circle.exp s)) '' Ioo a b ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    refine or_iff_not_imp_right.2 fun hc => by_contra fun hn => hoff s hs ?_
    rw [frontier, hU.interior_eq]
    exact ⟨not_not.1 hc, hn⟩
  have hd : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
  refine ⟨fun h s hs => hpre.subset_left_of_subset_union hU isClosed_closure.isOpen_compl hd hcases
    ⟨_, mem_image_of_mem _ ht, h⟩ (mem_image_of_mem _ hs), fun h s hs =>
    hpre.subset_right_of_subset_union hU isClosed_closure.isOpen_compl hd hcases
      ⟨_, mem_image_of_mem _ ht, h⟩ (mem_image_of_mem _ hs)⟩

/-- When each piece holds one basepoint, each basepoint has a point of `Z` in its piece and these
points are all of `Z`, then each piece holds one point of `Z`. -/
theorem hasPointEach_of_selection {X : Type*} [TopologicalSpace X] {n k : ℕ}
    {γ : Fin n → Circle → X} {w : Fin k → X} {Z : Set X} {f : Fin k → X}
    (hone : ∀ q ∉ ⋃ i, range (γ i),
      ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ q)
    (hf : ∀ m, f m ∈ Z ∧ f m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ (w m))
    (hsurj : ∀ x ∈ Z, ∃ m, f m = x) : HasPointEach γ Z := by
  intro q hq
  obtain ⟨m, hm, hu⟩ := hone q hq
  refine ⟨f m, ⟨(hf m).1, connectedComponentIn_eq hm ▸ (hf m).2⟩, ?_⟩
  rintro x ⟨hx, hxq⟩
  obtain ⟨j, rfl⟩ := hsurj x hx
  refine congrArg f (hu j ?_)
  rw [connectedComponentIn_eq hxq, ← connectedComponentIn_eq (hf j).2]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, (hf j).2⟩)

variable {M : ClosedOrientedManifold 3} {D : PointedDiagram} {z : Set D.Surface}
  {K : Circle → M.carrier} {U : Set M.carrier} {e : D.Surface → M.carrier}

/-- The ends of a shadow are in one piece off what it avoids. -/
theorem HasShadow.mem_component {S : Type*} [TopologicalSpace S] {A : Set M.carrier}
    {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ} (h : HasShadow K A e avoid θ θ')
    (he : Injective e) {x y : S} (hx : K (Circle.exp θ) = e x) (hy : K (Circle.exp θ') = e y) :
    x ∈ connectedComponentIn avoidᶜ y ∧ y ∈ connectedComponentIn avoidᶜ x := by
  obtain ⟨σ, G, hσ, -, hav, hends, hside, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain rfl : σ 0 = x := he ((hends 0 h0).1.symm.trans ((hside 0 h0).1.trans hx))
  obtain rfl : σ 1 = y := he ((hends 1 h1).1.symm.trans ((hside 0 h0).2.trans hy))
  have hp := isPreconnected_Icc.image σ hσ
  have hsub : σ '' Icc 0 1 ⊆ avoidᶜ := image_subset_iff.2 hav
  exact ⟨hp.subset_connectedComponentIn (mem_image_of_mem σ h1) hsub (mem_image_of_mem σ h0),
    hp.subset_connectedComponentIn (mem_image_of_mem σ h0) hsub (mem_image_of_mem σ h1)⟩

namespace IsArcPlaced

/-- The further points are off the circles and are no basepoints. -/
theorem isFurtherPoints (h : IsArcPlaced D z K U e) (hK : Injective K) (hz : z.Finite) :
    IsFurtherPoints D z := by
  refine ⟨hz, disjoint_left.2 fun x hx hm => ?_⟩
  rcases hm with hm | ⟨i, rfl⟩
  · exact h.notMem_circles hx hm
  · obtain ⟨a, ha, hin⟩ := h.crossesIn _ hx
    obtain ⟨b, hb, hout⟩ := h.crossesOut i
    obtain ⟨u, ⟨hu, -⟩, hu', -⟩ := (hin.and hout).exists
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK (hb.trans ha.symm))
    refine hu' (subset_closure ?_)
    rwa [hm, add_right_comm, IsArcIn.apply_add_turn K]

/-- From each further point an arc in the side runs to a basepoint, and to each one an arc
outside the closed side runs from a basepoint. -/
theorem exists_arcs_at (h : IsArcPlaced D z K U e) (hK : IsEmbedding K) (hz : z.Finite)
    {x : D.Surface} (hx : x ∈ z) :
    (∃ i θ θ', K (Circle.exp θ) = e x ∧ K (Circle.exp θ') = e (D.w i) ∧ IsArcIn K U θ θ') ∧
      ∃ i θ θ', K (Circle.exp θ) = e (D.w i) ∧ K (Circle.exp θ') = e x ∧
        IsArcIn K (closure U)ᶜ θ θ' := by
  obtain ⟨θ, hθ, hev⟩ := h.crossesIn x hx
  have hU := isOpen_of_isSide h.isSide
  have hFin : (range K ∩ frontier U).Finite := by
    rw [h.inter_eq]
    exact ((finite_range D.w).union hz).image e
  have hmem : K (Circle.exp θ) ∈ range K ∩ frontier U := by
    rw [h.inter_eq, hθ]
    exact mem_image_of_mem e (Or.inr hx)
  obtain ⟨⟨t, hlt, ht, hgap⟩, t', hlt', ht', hgap'⟩ := exists_next_prev hK.injective hFin hmem
  have hin : ∀ s ∈ Ioo θ t, K (Circle.exp s) ∈ U := by
    obtain ⟨u, ⟨hu, -⟩, hu'⟩ := (hev.and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
    exact (forall_mem_or_notMem_closure hK.continuous hU
      (fun s hs hf => hgap s hs ⟨mem_range_self _, hf⟩)
      (t := θ + u) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩).1 hu
  have hout : ∀ s ∈ Ioo t' θ, K (Circle.exp s) ∉ closure U := by
    obtain ⟨u, ⟨-, hu⟩, hu'⟩ := (hev.and (Ioo_mem_nhdsGT (sub_pos.2 hlt'))).exists
    exact (forall_mem_or_notMem_closure hK.continuous hU
      (fun s hs hf => hgap' s hs ⟨mem_range_self _, hf⟩)
      (t := θ - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩).2 hu
  rw [h.inter_eq] at ht ht'
  obtain ⟨a, ha, hat⟩ := ht
  obtain ⟨b, hb, hbt⟩ := ht'
  refine ⟨?_, ?_⟩
  · rcases ha with ⟨i, rfl⟩ | ha
    · exact ⟨i, θ, t, hθ, hat.symm, h.isArcIn hlt hθ hat.symm hin⟩
    · obtain ⟨c, hc, hevc⟩ := h.crossesIn a ha
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK.injective (hc.trans hat))
      obtain ⟨u, ⟨-, hu⟩, hu'⟩ := (hevc.and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
      rw [hm, add_sub_right_comm, IsArcIn.apply_add_turn K] at hu
      exact absurd (subset_closure (hin (t - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩)) hu
  · rcases hb with ⟨i, rfl⟩ | hb
    · exact ⟨i, t', θ, hbt.symm, hθ, h.isArcIn_compl hlt' hbt.symm hθ hout⟩
    · obtain ⟨c, hc, hevc⟩ := h.crossesIn b hb
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK.injective (hc.trans hbt))
      obtain ⟨u, ⟨hu, -⟩, hu'⟩ := (hevc.and (Ioo_mem_nhdsGT (sub_pos.2 hlt'))).exists
      rw [hm, add_right_comm, IsArcIn.apply_add_turn K] at hu
      exact absurd (subset_closure hu) (hout (t' + u) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)

/-- Each piece off the lower circles holds one further point. -/
theorem hasPointEach_lower (h : IsArcPlaced D z K U e) (hK : IsEmbedding K) (hz : z.Finite) :
    HasPointEach D.lower z := by
  choose θ θ' hlt h0 h1 hopen hsh using h.lower_arc
  choose f hf hfθ using h0
  refine hasPointEach_of_selection D.lower_component (f := f) (fun i => ⟨hf i,
    ((hsh i).mem_component h.isEmbedding.injective (hfθ i).symm (h1 i)).1⟩) fun x hx => ?_
  obtain ⟨i, φ, φ', hφ, hφ', harc⟩ := (h.exists_arcs_at hK hz hx).1
  obtain ⟨m, hm, -⟩ := IsArcIn.eq_turn_of_right hK.injective
    (h.isArcIn (hlt i) (hfθ i).symm (h1 i) (hopen i)) harc (hφ'.trans (h1 i).symm)
  refine ⟨i, h.isEmbedding.injective ?_⟩
  rw [← hφ, hm, IsArcIn.apply_add_turn K, hfθ i]

/-- Each piece off the upper circles holds one further point. -/
theorem hasPointEach_upper (h : IsArcPlaced D z K U e) (hK : IsEmbedding K) (hz : z.Finite) :
    HasPointEach D.upper z := by
  choose θ θ' hlt h0 h1 hopen hsh using h.upper_arc
  choose f hf hfθ using h0
  refine hasPointEach_of_selection D.upper_component (f := f) (fun i => ⟨hf i,
    ((hsh i).mem_component h.isEmbedding.injective (h1 i) (hfθ i).symm).2⟩) fun x hx => ?_
  obtain ⟨i, φ, φ', hφ, hφ', harc⟩ := (h.exists_arcs_at hK hz hx).2
  obtain ⟨m, -, hm⟩ := IsArcIn.eq_turn_of_left hK.injective
    (h.isArcIn_compl (hlt i) (h1 i) (hfθ i).symm (hopen i)) harc (hφ.trans (h1 i).symm)
  refine ⟨i, h.isEmbedding.injective ?_⟩
  rw [← hφ', hm, IsArcIn.apply_add_turn K, hfθ i]

end IsArcPlaced

end FloerAnalysis.BP

end

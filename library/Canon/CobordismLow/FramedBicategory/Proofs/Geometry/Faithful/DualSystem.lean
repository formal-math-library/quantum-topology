import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Pairs
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleSystem
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.CrossedBands

/-!
# Dual curves, vector fields and paths between the ends

A system of disjoint curves that does not separate has disjoint duals, each crossing its own
curve once and missing the others, such that curves and duals together do not separate. On a
capped surface the ends are joined by paths that run straight into the discs and avoid a
neighbourhood of a given compact set with connected complement, and a coframing supplies a
continuous field of nonzero tangent vectors along them.

## Main results

* `CobordismLow.exists_dual_curves`
* `CobordismLow.IsCoframing.exists_continuous_section`
* `CobordismLow.EndCapping.exists_end_paths`
-/

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A system of curves which does not separate has a dual system such that both together do not
separate. -/
theorem exists_dual_curves (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    (a : ι → SimpleClosedCurve (𝓡 2) F)
    (ha : Pairwise fun i j ↦ Disjoint (a i).range (a j).range)
    (hna : IsPreconnected (⋃ i, (a i).range)ᶜ) :
    ∃ b : ι → SimpleClosedCurve (𝓡 2) F,
      (∀ i, (a i).IsTransverse (b i)) ∧ (∀ i, ((a i).range ∩ (b i).range).ncard = 1) ∧
      (∀ i j, j ≠ i → Disjoint (a j).range (b i).range) ∧
      (Pairwise fun i j ↦ Disjoint (b i).range (b j).range) ∧
      IsPreconnected ((⋃ i, (a i).range)ᶜ \ ⋃ i, (b i).range) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ b : ι → SimpleClosedCurve (𝓡 2) F,
      (∀ i ∈ s, (a i).IsTransverse (b i) ∧ ((a i).range ∩ (b i).range).ncard = 1 ∧
        ∀ j, j ≠ i → Disjoint (a j).range (b i).range) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (b i).range (b j).range) ∧
      IsPreconnected ((⋃ i, (a i).range)ᶜ \ ⋃ i ∈ s, (b i).range) by
    obtain ⟨b, hb, hbd, hbc⟩ := h Finset.univ
    exact ⟨b, fun i ↦ (hb i (Finset.mem_univ i)).1, fun i ↦ (hb i (Finset.mem_univ i)).2.1,
      fun i ↦ (hb i (Finset.mem_univ i)).2.2,
      fun i j ↦ hbd i (Finset.mem_univ i) j (Finset.mem_univ j), by simpa using hbc⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨a, by simp, by simp, by simpa using hna⟩
  | insert k s hk ih =>
    obtain ⟨b, hb, hbd, hbc⟩ := ih
    -- the complement of the other curves and of the duals chosen so far
    set V : Set F := ((⋃ j : {j // j ≠ k}, (a j).range) ∪ ⋃ i ∈ s, (b i).range)ᶜ
    have hV : IsOpen V := ((isClosed_iUnion_of_finite fun j : {j // j ≠ k} ↦
      (a j).isCompact_range.isClosed).union
        (s.finite_toSet.isClosed_biUnion fun i _ ↦ (b i).isCompact_range.isClosed)).isOpen_compl
    have hkV : (a k).range ⊆ V := fun x hx hm ↦ by
      rcases hm with hm | hm
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact disjoint_left.1 (ha j.2) hj hx
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 ((hb i hi).2.2 k fun h ↦ hk (by rw [h]; exact hi)) hx hxi
    have hVk : V \ (a k).range = (⋃ i, (a i).range)ᶜ \ ⋃ i ∈ s, (b i).range := by
      ext x
      simp only [V, Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      refine ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨fun i ↦ ?_, h₂⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨⟨fun j ↦ h₁ j, h₂⟩, h₁ k⟩⟩
      rcases eq_or_ne i k with rfl | hik
      · exact h₃
      · exact h₁ ⟨i, hik⟩
    obtain ⟨d, hdV, hdt, hd1⟩ := exists_dual o hV hkV (hVk ▸ hbc)
    have hne : ∀ i ∈ s, update b k d i = b i := fun i hi ↦
      update_of_ne (fun h ↦ hk (by rw [← h]; exact hi)) _ _
    have hdb : ∀ i ∈ s, Disjoint d.range (b i).range := fun i hi ↦ disjoint_left.2 fun x hx hxi ↦
      hdV hx (.inr (mem_iUnion₂.2 ⟨i, hi, hxi⟩))
    refine ⟨update b k d, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [update_self]
        exact ⟨hdt, hd1, fun j hj ↦ disjoint_left.2 fun x hxa hxd ↦
          hdV hxd (.inl (mem_iUnion.2 ⟨⟨j, hj⟩, hxa⟩))⟩
      · rw [hne i hi]
        exact hb i hi
    · rw [Finset.mem_insert] at hi hj
      by_cases hik : i = k
      · subst hik
        have hjs := hj.resolve_left (Ne.symm hij)
        rw [update_self, hne j hjs]
        exact hdb j hjs
      · have his := hi.resolve_left hik
        rw [hne i his]
        by_cases hjk : j = k
        · subst hjk
          rw [update_self]
          exact (hdb i his).symm
        · have hjs := hj.resolve_left hjk
          rw [hne j hjs]
          exact hbd i his j hjs hij
    · have hU : (⋃ i ∈ insert k s, (update b k d i).range) = d.range ∪ ⋃ i ∈ s, (b i).range := by
        simp only [Finset.set_biUnion_insert, update_self]
        congr 1
        exact iUnion₂_congr fun i hi ↦ by rw [hne i hi]
      rw [hU, union_comm, ← Set.sdiff_sdiff, ← hVk]
      exact isPreconnected_diff_diff_of_meetsOnce o hV hkV hdV hdt hd1 (hVk ▸ hbc)

omit [T2Space F] in
/-- The value of a coframing at the zero vector is zero, so a vector of nonzero value is nonzero. -/
theorem IsCoframing.snd_ne_zero {Θ : TangentBundle (𝓡 2) F → ℂ} (hΘ : IsCoframing Θ)
    {w : TangentBundle (𝓡 2) F} (hw : Θ w ≠ 0) : w.2 ≠ 0 := fun h ↦ hw <| by
  obtain ⟨p, v⟩ := w
  have := hΘ.map_smul p 0 v
  rw [zero_smul, zero_smul] at this
  rw [show v = 0 from h]
  exact this

omit [T2Space F] in
/-- The vectors of value one of a coframing are a continuous field of tangent vectors. -/
theorem IsCoframing.exists_continuous_section {Θ : TangentBundle (𝓡 2) F → ℂ}
    (hΘ : IsCoframing Θ) :
    ∃ v : F → TangentBundle (𝓡 2) F, Continuous v ∧ ∀ p, (v p).proj = p ∧ Θ (v p) = 1 := by
  have hex : ∀ p : F, ∃ v : TangentSpace (𝓡 2) p, Θ ⟨p, v⟩ = 1 := fun p ↦ by
    let L : TangentSpace (𝓡 2) p →ₗ[ℝ] ℂ :=
      { toFun := fun v ↦ Θ ⟨p, v⟩, map_add' := hΘ.map_add p, map_smul' := hΘ.map_smul p }
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 (hΘ.eq_zero p)
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = Module.finrank ℝ ℂ := by
      rw [Complex.finrank_real_complex]
      exact finrank_euclideanSpace_fin
    have : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj 1
  choose u hu using hex
  refine ⟨fun p ↦ ⟨p, u p⟩, continuous_iff_continuousAt.2 fun p₀ ↦ ?_, fun p ↦ ⟨rfl, hu p⟩⟩
  set t := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p₀
  have hp₀ : p₀ ∈ t.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (F := EuclideanSpace ℝ (Fin 2))
      (E := TangentSpace (𝓡 2)) p₀
  set E₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set E₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set A : EuclideanSpace ℝ (Fin 2) → F → ℂ := fun w p ↦ Θ ⟨p, t.symm p w⟩
  have hA : ∀ w, ContinuousOn (A w) t.baseSet := fun w ↦ by
    have h := t.continuousOn_symm.comp (f := fun p : F ↦ (p, w))
      (continuousOn_id.prodMk continuousOn_const) (s := t.baseSet) fun p hp ↦ ⟨hp, mem_univ w⟩
    exact hΘ.continuous.comp_continuousOn h
  -- the coordinates of the vector of value one
  set a : F → ℂ := A E₀
  set b : F → ℂ := A E₁
  set D : F → ℝ := fun p ↦ (starRingEnd ℂ (a p) * b p).im
  have hlin : ∀ p ∈ t.baseSet, ∀ x y : ℝ,
      Θ ⟨p, t.symm p (x • E₀ + y • E₁)⟩ = x • a p + y • b p := fun p hp x y ↦ by
    have h : ∀ w, t.symm p w = t.symmL ℝ p w := fun w ↦ (t.symmL_apply (R := ℝ) hp w).symm
    change Θ ⟨p, t.symm p (x • E₀ + y • E₁)⟩ =
      x • Θ ⟨p, t.symm p E₀⟩ + y • Θ ⟨p, t.symm p E₁⟩
    rw [h, h, h, ← hΘ.map_smul, ← hΘ.map_smul, ← hΘ.map_add]
    congr 2
    exact ((t.symmL ℝ p).map_add _ _).trans
      (congrArg₂ (· + ·) ((t.symmL ℝ p).map_smul x E₀) ((t.symmL ℝ p).map_smul y E₁))
  have hzero : ∀ p ∈ t.baseSet, ∀ w, A w p = 0 → w = 0 := fun p hp w hw ↦ by
    have h0 : t.symm p w = 0 := hΘ.eq_zero p _ hw
    rw [← t.symmL_apply (R := ℝ) hp] at h0
    have := congrArg (t.continuousLinearMapAt ℝ p) h0
    rwa [t.continuousLinearMapAt_symmL hp, map_zero] at this
  have hD : ∀ p ∈ t.baseSet, D p ≠ 0 := fun p hp h ↦ by
    have ha : a p ≠ 0 := fun h' ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hzero p hp E₀ h')
      simp [E₀] at this
    obtain ⟨x, y, hy, hxy⟩ := exists_combination_eq_zero ha h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (hzero p hp (x • E₀ + y • E₁) ((hlin p hp x y).trans hxy))
    simp [E₀, E₁, hy] at this
  set w₁ : F → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ ((b p).im / D p) • E₀ + (-(a p).im / D p) • E₁
  have hsol : ∀ p ∈ t.baseSet, t.symm p (w₁ p) = u p := fun p hp ↦ by
    refine sub_eq_zero.1 (hΘ.eq_zero p _ ?_)
    have hval : Θ ⟨p, t.symm p (w₁ p)⟩ = 1 := by
      have hD' := hD p hp
      rw [hlin p hp]
      simp only [D, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hD' ⊢
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul, Complex.one_re, Complex.one_im]
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD']
        ring
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
        left; ring
    have h' := hΘ.map_add p (t.symm p (w₁ p) - u p) (u p)
    rw [sub_add_cancel, hval, hu] at h'
    simpa using h'
  have hw₁ : ContinuousOn w₁ t.baseSet := by
    have hDc : ContinuousOn D t.baseSet := Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (hA E₀)).mul (hA E₁))
    exact (((Complex.continuous_im.comp_continuousOn (hA E₁)).div hDc hD).smul
      continuousOn_const).add
      (((Complex.continuous_im.comp_continuousOn (hA E₀)).neg.div hDc hD).smul continuousOn_const)
  have hcont : ContinuousOn
      (fun p ↦ (⟨p, t.symm p (w₁ p)⟩ : TangentBundle (𝓡 2) F)) t.baseSet :=
    t.continuousOn_symm.comp (f := fun p : F ↦ (p, w₁ p)) (continuousOn_id.prodMk hw₁)
      fun p hp ↦ ⟨hp, mem_univ _⟩
  refine (hcont.continuousAt (t.open_baseSet.mem_nhds hp₀)).congr ?_
  filter_upwards [t.open_baseSet.mem_nhds hp₀] with p hp
  rw [hsol p hp]

namespace EndCapping

variable {ι : Type} [Finite ι] (C : EndCapping F ι)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [Finite ι] in
/-- The inclusion of the surface in the capped one is an embedding. -/
theorem isEmbedding_incl : IsEmbedding C.incl :=
  (C.isLocalDiffeomorph_incl.isLocalHomeomorph.isOpenEmbedding_of_injective
    C.injective_incl).isEmbedding

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Every end is joined to a given one by a path which avoids a neighbourhood of a compact set
with connected complement and tends to the centres of the two discs. -/
theorem exists_end_paths {X : Set F} (hX : IsCompact X) [T2Space F] (hXc : IsPreconnected Xᶜ)
    (l' : ι) :
    ∃ O, IsOpen O ∧ X ⊆ O ∧ ∀ l, ∃ γ : ℝ → F, Continuous γ ∧ (∀ t, γ t ∉ O) ∧
      Tendsto (fun t ↦ C.incl (γ t)) atBot (𝓝 (C.disc l 0)) ∧
      Tendsto (fun t ↦ C.incl (γ t)) atTop (𝓝 (C.disc l' 0)) := by
  classical
  have hincl : Continuous C.incl := C.isLocalDiffeomorph_incl.contMDiff.continuous
  have hdisc : ∀ l, Continuous (C.disc l) := fun l ↦
    (C.isLocalDiffeomorph_disc l).contMDiff.continuous
  -- closed discs at the ends missing the compact set
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ∀ l v, ‖v‖ ≤ ε → C.disc l v ∉ C.incl '' X := by
    have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ l, C.disc l v ∉ C.incl '' X :=
      eventually_all.2 fun l ↦ (hdisc l).continuousAt.eventually
        ((hX.image hincl).isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ ↦
          C.incl_ne_disc_zero x l hx)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ / 2, half_pos hδ, fun l v hv ↦ h (by rw [dist_zero_right]; linarith) l⟩
  set v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ε
  have hv₀ : ‖v₀‖ = ε := by simp [v₀, abs_of_pos hε]
  have hv₀0 : v₀ ≠ 0 := norm_pos_iff.1 (hv₀.symm ▸ hε)
  choose z hz using fun l ↦ C.disc_mem_range l hv₀0
  have hzX : ∀ l, z l ∈ Xᶜ := fun l h ↦ hsmall l v₀ hv₀.le ⟨_, h, hz l⟩
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hpc : IsPathConnected Xᶜ :=
    (hX.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨⟨_, hzX l'⟩, hXc⟩
  choose p hp using fun l ↦ hpc.joinedIn (z l) (hzX l) (z l') (hzX l')
  -- the compact set swept by a path and the two discs at its ends
  set K : ι → Set C.surface.carrier := fun l ↦ C.disc l '' Metric.closedBall 0 ε ∪
    C.incl '' range (p l) ∪ C.disc l' '' Metric.closedBall 0 ε
  have hK : ∀ l, IsClosed (K l) := fun l ↦
    ((((isCompact_closedBall _ _).image (hdisc l)).union
      ((isCompact_range (p l).continuous).image hincl)).union
        ((isCompact_closedBall _ _).image (hdisc l'))).isClosed
  refine ⟨C.incl ⁻¹' (⋃ l, K l)ᶜ,
    (isClosed_iUnion_of_finite hK).isOpen_compl.preimage hincl, fun x hx hm ↦ ?_, fun l ↦ ?_⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    rcases hl with (⟨v, hv, he⟩ | ⟨y, ⟨s, rfl⟩, he⟩) | ⟨v, hv, he⟩
    · exact hsmall l v (mem_closedBall_zero_iff.1 hv) ⟨x, hx, he.symm⟩
    · exact hp l s (C.injective_incl he ▸ hx)
    · exact hsmall l' v (mem_closedBall_zero_iff.1 hv) ⟨x, hx, he.symm⟩
  set G : ℝ → C.surface.carrier := fun t ↦
    if t ≤ 0 then C.disc l (Real.exp t • v₀)
    else if t ≤ 1 then C.incl ((p l).extend t)
    else C.disc l' (Real.exp (1 - t) • v₀)
  have hG : Continuous G := by
    refine Continuous.if_le ((hdisc l).comp (Real.continuous_exp.smul continuous_const))
      (Continuous.if_le (hincl.comp (p l).continuous_extend)
        ((hdisc l').comp ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).smul
          continuous_const))
        continuous_id continuous_const fun t ht ↦ ?_) continuous_id continuous_const fun t ht ↦ ?_
    · have : t = 1 := ht
      subst this
      simp [hz]
    · have : t = 0 := ht
      subst this
      simp [hz]
  have hexp : ∀ {s : ℝ}, s ≤ 0 → Real.exp s • v₀ ∈ Metric.closedBall 0 ε := fun {s} hs ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, hv₀, Real.norm_of_nonneg (Real.exp_pos s).le]
    exact mul_le_of_le_one_left hε.le (Real.exp_le_one_iff.2 hs)
  have hGr : ∀ t, G t ∈ range C.incl ∧ G t ∈ K l := fun t ↦ by
    simp only [G]
    split_ifs with h₀ h₁
    · exact ⟨C.disc_mem_range l (smul_ne_zero (Real.exp_pos t).ne' hv₀0),
        .inl (.inl ⟨_, hexp h₀, rfl⟩)⟩
    · exact ⟨mem_range_self _, .inl (.inr ⟨_, by
        rw [Path.extend]; exact mem_range_self _, rfl⟩)⟩
    · exact ⟨C.disc_mem_range l' (smul_ne_zero (Real.exp_pos _).ne' hv₀0),
        .inr ⟨_, hexp (by linarith), rfl⟩⟩
  choose γ hγ using fun t ↦ (hGr t).1
  refine ⟨γ, C.isEmbedding_incl.continuous_iff.2 (by simpa [comp_def, hγ] using hG),
    fun t hm ↦ hm (mem_iUnion.2 ⟨l, hγ t ▸ (hGr t).2⟩), ?_, ?_⟩
  · simp only [hγ]
    refine Tendsto.congr' (eventually_atBot.2 ⟨0, fun t ht ↦ (if_pos ht).symm⟩) ?_
    exact ((hdisc l).tendsto 0).comp
      (by simpa using (Real.tendsto_exp_atBot.smul_const v₀))
  · simp only [hγ]
    refine Tendsto.congr' (eventually_atTop.2 ⟨2, fun t ht ↦ ?_⟩) (((hdisc l').tendsto 0).comp
      (show Tendsto (fun t : ℝ ↦ Real.exp (1 - t) • v₀) atTop (𝓝 0) by
        simpa [sub_eq_add_neg] using ((Real.tendsto_exp_atBot.comp
          (tendsto_atBot_add_const_left atTop (1 : ℝ) tendsto_neg_atTop_atBot)).smul_const v₀)))
    simp only [comp_apply, G]
    rw [if_neg (by linarith), if_neg (by linarith)]

end EndCapping

end CobordismLow

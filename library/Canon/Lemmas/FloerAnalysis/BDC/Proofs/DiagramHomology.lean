/-
The signed crossing matrix of a Heegaard diagram presents the first homology of the manifold.
-/
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Lemmas.FloerAnalysis.BDC.CodeHeight
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FloerAnalysis.BDC.SplittingHomology
import Canon.Lemmas.LinearAlgebra.MatrixRowQuotient

/-!
# The crossing matrix presents the first homology

For a Heegaard diagram with a cell code the heights in bands about the lower circles orient the
code, and with the resulting local signs the degree of the dual map of the band of a lower circle
along an upper circle is the signed number of their crossings.  So the abelianised fundamental
group of the manifold is the cokernel of the signed crossing matrix, and has as many elements as
the absolute value of its determinant, if that is not zero.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Corollary 1.2.

## Main results

* `FloerAnalysis.BDC.exists_endOrientation_equiv_coker`,
  `FloerAnalysis.BDC.exists_endOrientation_natCard_eq`.
-/

noncomputable section

open Set Filter Function Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

namespace FloerAnalysis.BDC

/-- A second parametrisation of an embedded circle multiplies all degrees by `1`, or all by
`-1`. -/
theorem exists_units_degree_comp {X : Type*} [TopologicalSpace X] (a f : C(Circle, X))
    (ha : IsEmbedding a) (hf : IsEmbedding f) (h : range a = range f) :
    ∃ ε : ℤˣ, ∀ u : C(X, Circle),
      Circle.degree (u.comp a) = (ε : ℤ) * Circle.degree (u.comp f) := by
  choose k hk using fun z => h.subset (mem_range_self z)
  choose l hl using fun z => h.symm.subset (mem_range_self z)
  let K : C(Circle, Circle) :=
    ⟨k, by rw [hf.continuous_iff, show f ∘ k = a from funext hk]; exact a.continuous⟩
  let L : C(Circle, Circle) :=
    ⟨l, by rw [ha.continuous_iff, show a ∘ l = f from funext hl]; exact f.continuous⟩
  have hKL : K.comp L = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => hf.injective ((hk (l z)).trans (hl z))
  have h1 : Circle.degree K * Circle.degree L = 1 := by
    rw [← Circle.degree_comp, hKL, Circle.degree_id]
  refine ⟨Units.mkOfMulEqOne _ _ h1, fun u => ?_⟩
  rw [show u.comp a = (u.comp f).comp K from ContinuousMap.ext fun z => congrArg u (hk z).symm,
    Circle.degree_comp, mul_comm]
  rfl

/-- A map to the circle with degree `1` or `-1` along a curve can be turned to degree `1`. -/
theorem exists_degree_eq_one {X : Type*} [TopologicalSpace X] {ι : Type*} [DecidableEq ι]
    (c : ι → C(Circle, X)) (u : C(X, Circle)) (i : ι) (ε : ℤˣ)
    (h : ∀ k, Circle.degree (u.comp (c k)) = if i = k then (ε : ℤ) else 0) :
    ∃ v : C(X, Circle), ∀ k, Circle.degree (v.comp (c k)) = if i = k then 1 else 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨u, by simpa using h⟩
  · refine ⟨u⁻¹, fun k => ?_⟩
    have h2 := Bruschlinsky.degree_cls (c k) u⁻¹
    rw [Bruschlinsky.cls_inv, map_neg, Bruschlinsky.degree_cls, h k] at h2
    rw [← h2]
    split_ifs <;> simp

/-- Disjoint smooth circles with connected complement have maps to the circle whose degrees along
any parametrisations of them form the identity matrix. -/
theorem exists_dual_circleMaps {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Canon.ManifoldOrientation (𝓡 2) X) {n : ℕ} {f : Fin n → Circle → X}
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hconn : IsPreconnected (⋃ i, range (f i))ᶜ) (a : Fin n → C(Circle, X))
    (ha : ∀ i, IsEmbedding (a i)) (har : ∀ i, range (a i) = range (f i)) :
    ∃ v : Fin n → C(X, Circle),
      ∀ i k, Circle.degree ((v i).comp (a k)) = if i = k then 1 else 0 := by
  suffices h : ∀ i, ∃ v : C(X, Circle),
      ∀ k, Circle.degree (v.comp (a k)) = if i = k then 1 else 0 from Classical.skolem.1 h
  intro i
  obtain ⟨u, hu, hone⟩ := Diag.exists_circleMap_degree_eq_one o hf hd hconn i
  choose ε hε using fun k => exists_units_degree_comp (a k)
    ⟨f k, (hf k).isEmbedding.continuous⟩ (ha k) (hf k).isEmbedding (har k)
  refine exists_degree_eq_one a u i (ε i) fun k => ?_
  rw [hε]
  rcases eq_or_ne i k with rfl | hne
  · rw [hone, mul_one, if_pos rfl]
  · rw [if_neg hne, Circle.degree_eq_zero_of_ne_neg_one fun z hz => ?_, mul_zero]
    have := congrArg (fun z : Circle => (z : ℂ)) ((hu k hne.symm z).symm.trans hz)
    norm_num at this

universe v

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] {g m : ℕ} {H₁ H₂ : Set Y}
  {a b : Fin g → Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)}

/-- **The signed crossing matrix presents the first homology.**  The ends of a cell code of a
Heegaard diagram can be oriented so that the abelianised fundamental group of the space at any
point is the cokernel of the signed crossing matrix. -/
theorem exists_endOrientation_equiv_coker (h : IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P) :
    ∃ s, IsEndOrientation edge s ∧ ∀ y₀ : Y,
      Nonempty (Additive (Abelianization (FundamentalGroup Y y₀)) ≃+ ((Fin g → ℤ) ⧸
        Submodule.span ℤ (range (crossingMatrix circ (crossingSign s)).transpose))) := by
  classical
  have hsp := h.isHeegaardSplitting
  obtain ⟨e⟩ := hsp.nonempty_homeomorph_inter
  have : CompactSpace (frontier (handlebody g)) := isCompact_iff_compactSpace.1
    ((isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (isClosed_handlebody g).frontier_subset)
  have hX : Canon.IsSurfaceOfType g 0 (frontier (handlebody g)) := by
    obtain ⟨ψ⟩ := nonempty_homeomorph_frontier_handlebody_standard g
    exact (Surface.isSurfaceOfType_standard g).of_homeomorph ψ.symm
  let e' : C(↥(H₁ ∩ H₂), frontier (handlebody g)) := e
  let α : Fin g → C(Circle, ↥(H₁ ∩ H₂)) := fun i =>
    ⟨fun z => ⟨a i z, h.lower_subset i (mem_range_self z)⟩,
      (h.lower_isEmbedding i).continuous.subtype_mk _⟩
  let β : Fin g → C(Circle, ↥(H₁ ∩ H₂)) := fun j =>
    ⟨fun z => ⟨b j z, h.upper_subset j (mem_range_self z)⟩,
      (h.upper_isEmbedding j).continuous.subtype_mk _⟩
  let A : Fin g → C(Circle, frontier (handlebody g)) := fun i => e'.comp (α i)
  let B : Fin g → C(Circle, frontier (handlebody g)) := fun j => e'.comp (β j)
  have hαd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')) := fun i i' hne =>
    disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1 (h.lower_disjoint hne)
      (mem_range_self z) ⟨z', congrArg Subtype.val (hz'.trans hz.symm)⟩
  have hβd : Pairwise fun j j' => Disjoint (range (β j)) (range (β j')) := fun j j' hne =>
    disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1 (h.upper_disjoint hne)
      (mem_range_self z) ⟨z', congrArg Subtype.val (hz'.trans hz.symm)⟩
  have hαe : ∀ i, IsEmbedding (α i) := fun i =>
    IsEmbedding.of_comp (α i).continuous continuous_subtype_val (h.lower_isEmbedding i)
  have hβe : ∀ j, IsEmbedding (β j) := fun j =>
    IsEmbedding.of_comp (β j).continuous continuous_subtype_val (h.upper_isEmbedding j)
  have hAe : ∀ i, IsEmbedding (A i) := fun i => e.isEmbedding.comp (hαe i)
  have hBe : ∀ j, IsEmbedding (B j) := fun j => e.isEmbedding.comp (hβe j)
  have himg : ∀ (c : Fin g → C(Circle, ↥(H₁ ∩ H₂))) i,
      range (e'.comp (c i)) = e '' range (c i) := fun c i => range_comp e (c i)
  have hAd : Pairwise fun i i' => Disjoint (range (A i)) (range (A i')) := fun i i' hne => by
    simp only [A, himg]
    exact (disjoint_image_iff e.injective).2 (hαd hne)
  have hBd : Pairwise fun j j' => Disjoint (range (B j)) (range (B j')) := fun j j' hne => by
    simp only [B, himg]
    exact (disjoint_image_iff e.injective).2 (hβd hne)
  -- a smooth structure
  obtain ⟨_, _, o, hsa, hsb, -⟩ := Bridge.exists_smooth_curveSystem (k := 0) hX
    (fun i => A i) (fun j => B j) Fin.elim0 hAe hBe hAd hBd fun p hp => by
      obtain ⟨pt, c, ⟨-, hpt⟩, -, hchart, -⟩ := id hcode
      obtain ⟨⟨i, z, rfl⟩, ⟨j, z', hz'⟩⟩ :=
        (⟨mem_iUnion.1 hp.1, mem_iUnion.1 hp.2⟩ :
          (∃ i, p ∈ range (A i)) ∧ ∃ j, p ∈ range (B j))
      have hzz : β j z' = α i z := e.injective hz'
      obtain ⟨q, hq⟩ := (hpt (α i z : Y)).2 ⟨⟨(i, z), rfl⟩, ⟨(j, z'), congrArg Subtype.val hzz⟩⟩
      obtain ⟨htar, h0, hax⟩ := hchart q
      have hsym : (c q).symm 0 = α i z := Subtype.ext (h0.trans hq)
      have hz0 : (0 : ℂ) ∈ (c q).target := htar ▸ Metric.mem_ball_self one_pos
      refine ⟨e.symm.toOpenPartialHomeomorph.trans (c q), ?_, ?_, fun x hx => ?_⟩
      · show _ ∈ _ ∩ e.symm ⁻¹' (c q).source
        refine ⟨mem_univ _, ?_⟩
        show e.symm (e (α i z)) ∈ (c q).source
        rw [e.symm_apply_apply, ← hsym]
        exact (c q).map_target hz0
      · show c q (e.symm (e (α i z))) = 0
        rw [e.symm_apply_apply, ← hsym, (c q).right_inv hz0]
      · have hxs : e.symm x ∈ (c q).source := hx.2
        have hball := (hax (c q (e.symm x)) (htar ▸ (c q).map_source hxs))
        rw [(c q).left_inv hxs] at hball
        show (x ∈ ⋃ i, range (A i) ↔ (c q (e.symm x)).im = 0) ∧
          (x ∈ ⋃ j, range (B j) ↔ (c q (e.symm x)).re = 0)
        rw [← hball.1, ← hball.2]
        constructor
        · rw [mem_iUnion]
          constructor
          · rintro ⟨k, t, rfl⟩
            exact ⟨(k, t), congrArg Subtype.val (e.symm_apply_apply (α k t)).symm⟩
          · rintro ⟨⟨k, t⟩, ht⟩
            exact ⟨k, t, (congrArg e (Subtype.ext ht)).trans (e.apply_symm_apply x)⟩
        · rw [mem_iUnion]
          constructor
          · rintro ⟨k, t, rfl⟩
            exact ⟨(k, t), congrArg Subtype.val (e.symm_apply_apply (β k t)).symm⟩
          · rintro ⟨⟨k, t⟩, ht⟩
            exact ⟨k, t, (congrArg e (Subtype.ext ht)).trans (e.apply_symm_apply x)⟩
  choose fa hfa hfar using hsa
  choose fb hfb hfbr using hsb
  have hfad : Pairwise fun i i' => Disjoint (range (fa i)) (range (fa i')) := fun i i' hne => by
    simp only [hfar]; exact hAd hne
  have hfbd : Pairwise fun i i' => Disjoint (range (fb i)) (range (fb i')) := fun i i' hne => by
    simp only [hfbr]; exact hBd hne
  have hcompl : ∀ (c : Fin g → C(Circle, ↥(H₁ ∩ H₂)))
      (f : Fin g → Circle → frontier (handlebody g)),
      (∀ i, range (f i) = range (e'.comp (c i))) →
      IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (fun z => (c i z : Y))) →
      IsPreconnected (⋃ i, range (f i))ᶜ := by
    intro c f hfc hcn
    have hpre : IsPreconnected (⋃ i, range (c i))ᶜ := by
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, image_iUnion]
      simp only [← range_comp]
      exact hcn.isPreconnected
    have : (⋃ i, range (f i))ᶜ = e '' (⋃ i, range (c i))ᶜ := by
      rw [e.image_compl, image_iUnion]
      exact congrArg compl (iUnion_congr fun i => (hfc i).trans (himg c i))
    rw [this]
    exact hpre.image _ e.continuous.continuousOn
  have hconA := hcompl α fa hfar h.lower_connected
  have hconB := hcompl β fb hfbr h.upper_connected
  obtain ⟨u, W, ht, γ, hband, hnull, hdual⟩ := exists_bandMaps o hfa hfad hconA
  obtain ⟨v, hv⟩ := exists_dual_circleMaps o hfa hfad hconA A hAe fun i => (hfar i).symm
  obtain ⟨v', hv'⟩ := exists_dual_circleMaps o hfb hfbd hconB B hBe fun i => (hfbr i).symm
  choose hW hWA hcont hzero hsign hroot him using hband
  -- the local signs
  have hmemA : ∀ i (x : ↥(H₁ ∩ H₂)), x ∈ range (α i) ↔ e x ∈ range (fa i) := fun i x => by
    rw [hfar]
    show _ ↔ e x ∈ range (e'.comp (α i))
    rw [himg, e.injective.mem_set_image]
  obtain ⟨s, q, hs, hqinj, hqr, hqmem, hqsign⟩ := exists_endOrientation_of_heights α β
    (fun j => (hβe j).injective) (a := uncurry a) (b := uncurry b) (fun _ => rfl) (fun _ => rfl)
    hαd hβd hcode (fun i => e ⁻¹' W i) (fun i x => ht i (e x))
    (fun i => (hW i).preimage e.continuous)
    (fun i => (hcont i).comp e.continuous.continuousOn fun _ hx => hx)
    (fun i x hx => hWA i ((hmemA i x).1 hx))
    (fun i x hx => (hzero i _ hx).trans (hmemA i x).symm)
    (fun i x hx N hN => by
      obtain ⟨⟨y, hy, hy'⟩, y', hy₂, hy₂'⟩ := hsign i (e x) ((hmemA i x).1 hx) (e '' N)
        (e.isOpenMap.image_mem_nhds hN)
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', rfl⟩ := hy₂
      exact ⟨⟨z, hz, hy'⟩, z', hz', hy₂'⟩)
  -- degrees as signed counts
  have hdeg : ∀ i j, Circle.degree (((u i).comp e').comp (β j)) =
      crossingMatrix circ (crossingSign s) i j := by
    intro i j
    have hz : ∀ p : {p // circ (p, false) = i ∧ circ (p, true) = j}, ∃ z, β j z = q p :=
      fun ⟨p, h1, h2⟩ => by
        obtain ⟨z, hz⟩ := (hqmem p).2
        rw [h2] at hz
        exact ⟨z, hz⟩
    choose z hz using hz
    rw [crossingMatrix_apply, degree_eq_sum_of_crossings z
      (fun p p' e => Subtype.ext (hqinj ((hz p).symm.trans ((congrArg (β j) e).trans (hz p')))))
      (fun t => ?_) (fun p => crossingSign s p) (fun p t htp => ?_) fun p t htp => ?_]
    · exact (Finset.sum_subtype _ (by simp) fun p => (crossingSign s p : ℤ)).symm
    · show u i (e (β j t)) = -1 ↔ _
      rw [hroot, ← hmemA]
      constructor
      · intro hA
        obtain ⟨p, hp⟩ := (hqr _).2 ⟨i, j, hA, mem_range_self t⟩
        have h1 : circ (p, false) = i := by
          by_contra hne
          exact disjoint_left.1 (hαd hne) (hp ▸ (hqmem p).1) hA
        have h2 : circ (p, true) = j := by
          by_contra hne
          exact disjoint_left.1 (hβd hne) (hp ▸ (hqmem p).2) (mem_range_self t)
        exact ⟨⟨p, h1, h2⟩, (hβe j).injective ((hz _).trans hp)⟩
      · rintro ⟨p, rfl⟩
        rw [hz]
        have h1 := (hqmem p.1).1
        rwa [p.2.1] at h1
    all_goals
      obtain ⟨p, rfl, rfl⟩ := p
      have hβt : β (circ (p, true)) (Circle.exp t) = q p := by rw [htp, hz]
      have hcz : Tendsto (fun v => ht (circ (p, false)) (e (β (circ (p, true)) (Circle.exp v))))
          (𝓝 t) (𝓝 0) := by
        have hqA : e (q p) ∈ range (fa (circ (p, false))) := (hmemA _ _).1 (hqmem p).1
        have hc0 : ContinuousAt (ht (circ (p, false))) (e (q p)) :=
          (hcont _).continuousAt ((hW _).mem_nhds (hWA _ hqA))
        have h1 := hc0.tendsto.comp (((e.continuous.comp (β _).continuous).comp
          Circle.exp.continuous).tendsto' t (e (q p)) (congrArg e hβt))
        rwa [(hzero _ _ (hWA _ hqA)).2 hqA] at h1
      filter_upwards [nhdsWithin_le_nhds (hqsign p t hβt), nhdsWithin_le_nhds
        (hcz.eventually (eventually_abs_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 2))),
        self_mem_nhdsWithin] with v hv habs hside
      simp only [mem_Ioi, mem_Iio] at hside
      obtain ⟨hvW, hpos⟩ := hv (by first | exact hside.ne | exact hside.ne')
      rw [sub_zero] at habs
      have hne : ht (circ (p, false)) (e (β (circ (p, true)) (Circle.exp v))) ≠ 0 := fun h0 => by
        simp [h0] at hpos
      have h2 := mul_neg_of_pos_of_neg hpos (him _ _ hvW habs hne)
      simp only [ContinuousMap.comp_apply]
      set x := e (β (circ (p, true)) (Circle.exp v))
      have h3 : ((crossingSign s p : ℤ) : ℝ) * (u (circ (p, false)) x : ℂ).im * (v - t) < 0 := by
        rw [show ((crossingSign s p : ℤ) : ℝ) * (v - t) * ht (circ (p, false)) x *
          (ht (circ (p, false)) x * (u (circ (p, false)) x : ℂ).im) =
          ht (circ (p, false)) x * ht (circ (p, false)) x *
            (((crossingSign s p : ℤ) : ℝ) * (u (circ (p, false)) x : ℂ).im * (v - t)) by ring] at h2
        exact (mul_neg_iff.1 h2).elim And.right fun h4 =>
          absurd h4.1 (not_lt.2 (mul_self_nonneg _))
      rcases mul_neg_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> first | exact h4 | linarith
  -- the presentation
  obtain ⟨⟨x₀, hx₀⟩⟩ : Nonempty ↥(H₁ ∩ H₂) := hsp.inter_nonempty.to_subtype
  obtain ⟨E⟩ := nonempty_abelianization_equiv_quotient h ⟨x₀, hx₀⟩ α β (fun _ _ => rfl)
    (fun _ _ => rfl) (fun i => (u i).comp e') (fun i => (v i).comp e') (fun j => (v' j).comp e')
    (fun k => (e.symm : C(frontier (handlebody g), ↥(H₁ ∩ H₂))).comp (γ k))
    (fun i k => by
      obtain ⟨ε, hε⟩ := exists_units_degree_comp (A k) ⟨fa k, (hfa k).isEmbedding.continuous⟩
        (hAe k) (hfa k).isEmbedding (hfar k).symm
      exact (hε (u i)).trans (by rw [hnull, mul_zero]))
    (fun i k => by
      rw [← hdual i k]
      exact congrArg _ (ContinuousMap.ext fun z => congrArg (u i) (e.apply_symm_apply _)))
    hv hv'
  have : PathConnectedSpace Y := by
    have hh : ∀ {K : Set Y}, K ≃ₜ handlebody g → IsPathConnected K := fun {K} φ => by
      have : PathConnectedSpace ↥(handlebody g) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
      exact isPathConnected_iff_pathConnectedSpace.2
        (φ.symm.surjective.pathConnectedSpace φ.symm.continuous)
    rw [pathConnectedSpace_iff_univ, ← hsp.union_eq_univ]
    exact (hh hsp.exists_homeomorph_fst.choose).union (hh hsp.exists_homeomorph_snd.choose)
      hsp.inter_nonempty
  refine ⟨s, hs, fun y₀ => ⟨(MulEquiv.toAdditive
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y₀ x₀).abelianizationCongr)
    |>.trans (E.trans (QuotientAddGroup.quotientAddEquivOfEq ?_))⟩⟩
  rw [Submodule.span_int_eq_addSubgroupClosure]
  exact congrArg _ (congrArg range (funext fun j => funext fun i => hdeg i j))

/-- **The determinant counts the first homology.**  The ends of a cell code of a Heegaard diagram
can be oriented so that the abelianised fundamental group of the space at any point has as many
elements as the absolute value of the determinant of the signed crossing matrix, read as zero
when the group is infinite. -/
theorem exists_endOrientation_natCard_eq (h : IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P) :
    ∃ s, IsEndOrientation edge s ∧ ∀ y₀ : Y,
      Nat.card (Additive (Abelianization (FundamentalGroup Y y₀))) =
        (crossingMatrix circ (crossingSign s)).det.natAbs := by
  obtain ⟨s, hs, hE⟩ := exists_endOrientation_equiv_coker h hcode
  refine ⟨s, hs, fun y₀ => ?_⟩
  rw [Nat.card_congr (hE y₀).some.toEquiv, Matrix.natCard_quotient_span_range,
    Matrix.det_transpose]

end FloerAnalysis.BDC

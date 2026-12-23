/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.PushedDisc
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.RaisedTube
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceTube
import Canon.Lemmas.Links2.SphereSystem.Collars

/-!
# The framed link of a Heegaard triple of two-handles

In a Heegaard triple `(a, b, c, z)` of two-handles on the diagram of a three-manifold some circles
of `c` are framings.  Pushed into the handlebody of `b`, and framed by the surface, they form a
framed link, to which the triple is subordinate.

## Main results

* `FloerAnalysis.TwoHandleLink.isTwoHandleTriple_iff_exists_framedLink`: the triples of two-handles
  are the triples which are subordinate to framed links.
-/

open Set Metric Filter Topology Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TwoHandleLink

variable {M : BordismB.ClosedOrientedManifold 3}

/-- A circle on the surface of a diagram has in every neighbourhood a positively oriented tube which
reads the bodies as half planes. -/
theorem exists_surfaceTube (D : AnalyticDiagram M.orientation) {γ : Circle → D.Surface}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {V : Set M.carrier} (hV : IsOpen V)
    (hγV : ∀ u, D.inclusion (γ u) ∈ V) :
    ∃ (K : Knot.Link (𝓡 3) M.carrier 1) (U : Knot.Tube K),
      (∀ t, K 0 t = D.inclusion (γ (Circle.exp t))) ∧
      FloerLinks.Greene.IsSurfaceTube D.lowerBody D.upperBody U ∧
      U.PreservesOrientation M.orientation ∧ ∀ p, U 0 p ∈ V := by
  have hC := D.isDiagram.complexStructure
  have hs := Grid.isSmoothHeegaardSplitting_of_isEmbedding hC.isHeegaardSplitting hC.contMDiff
    hC.isEmbedding hC.injective_mfderiv hC.range_eq
  have hb := hγ.comp_circleExp (by simp)
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D.inclusion ∘ γ ∘ Circle.exp) t ≠ 0 := fun t h => by
    rw [mfderiv_comp t (hC.contMDiff.mdifferentiableAt (by simp))
      (hb.1.mdifferentiableAt (by simp))] at h
    refine hb.2.2.1 t (ContinuousLinearMap.ext fun v => hC.injective_mfderiv _ ?_)
    have := DFunLike.congr_fun h v
    exact this.trans (map_zero _).symm
  let K : Knot.Link (𝓡 3) M.carrier 1 := ⟨fun _ => D.inclusion ∘ γ ∘ Circle.exp,
    fun _ => hC.contMDiff.comp hb.1, fun _ => hb.2.1.comp D.inclusion, fun _ => hd,
    fun i j s t h => ⟨Subsingleton.elim i j, hb.2.2.2 s t (hC.isEmbedding.injective h)⟩⟩
  have hmem : ∀ t, K 0 t ∈ D.lowerBody ∩ D.upperBody := fun t => hC.range_eq ▸ mem_range_self _
  obtain ⟨U, h1, h2, h3⟩ := FloerLinks.Greene.exists_isSurfaceTube hs K (fun t => (hmem t).1)
    (fun t => (hmem t).2) hV fun t => hγV _
  exact ⟨K, U, fun t => rfl, h1, h2, h3⟩

/-- **The framed link below a triple.**  The circles `c (σ (m k))` which meet the upper circles
`m k` once are pushed into the upper body.  They form a framed link `T`, the annuli `A` join its
longitudes to them, and each upper circle bounds a disc which meets the link once or not at all. -/
theorem exists_link {D : AnalyticDiagram M.orientation}
    {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {n : ℕ} {m : Fin n → Fin (D.genus + 1 - 1)}
    {σ : Equiv.Perm (Fin (D.genus + 1 - 1))} (hb : IsAttachingFamily D.upper D.basepoint)
    (hc : IsAttachingFamily c D.basepoint) (hm : Injective m)
    (hdis : ∀ i j, j ≠ σ i → Disjoint (range (D.upper i)) (range (c j)))
    (hone : ∀ k, (range (D.upper (m k)) ∩ range (c (σ (m k)))).ncard = 1) :
    ∃ (T : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2)
      (A : Fin n × unitInterval × Circle → M.carrier),
      (Pairwise fun k l => Disjoint (range (T k).toFun) (range (T l).toFun)) ∧
      (∀ k, range (T k).toFun ⊆ D.upperBody \ D.lowerBody) ∧ Continuous A ∧ Injective A ∧
      (∀ q, A q ∈ D.upperBody ∧ ∀ a p, (T a).toFun p = A q → ‖p.2.1‖ = 1) ∧
      (∀ k, range (fun u => A (k, 0, u)) =
        (T k).toFun '' {p | p.2.1 = EuclideanSpace.single 0 1} ∧
          ∀ u, A (k, 1, u) = D.inclusion (c (σ (m k)) u)) ∧
      ∀ i, ∃ E : C(closedBall (0 : ℂ) 1, M.carrier), (∀ p, E p ∈ D.upperBody) ∧
        (∀ (p : closedBall (0 : ℂ) 1) (u : Circle), (p : ℂ) = u →
          E p = D.inclusion (D.upper i u)) ∧
        ∀ k, (i = m k → ∃! p, E p ∈ (T k).core) ∧ (i ≠ m k → ∀ p, E p ∉ range (T k).toFun) := by
  have hP := D.isDiagram.isPointed
  have hC := D.isDiagram.complexStructure
  have := hP.isHeegaardSplitting.connectedSpace
  have hmem : ∀ x, D.inclusion x ∈ D.lowerBody ∩ D.upperBody := fun x =>
    hC.range_eq ▸ mem_range_self x
  -- disjoint neighbourhoods of the framings off the other upper circles
  have hcc : ∀ i, Continuous (c i) := fun i => (hc.1 i).contMDiff.continuous
  have hbc : ∀ i, Continuous (D.upper i) := fun i => (hb.1 i).contMDiff.continuous
  obtain ⟨W, hW, hcW, hWd⟩ := Published2.SphereSystem.exists_disjoint_nhds
    (K := fun k : Fin n => range (D.inclusion ∘ c (σ (m k))))
    (fun k => isCompact_range (hC.isEmbedding.continuous.comp (hcc _))) (fun k l hkl => by
      refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact disjoint_left.1 (hc.2.1 (σ.injective.ne (hm.ne hkl))) ⟨u, rfl⟩
        ⟨v, hC.isEmbedding.injective hv⟩)
  let V : Fin n → Set M.carrier := fun k =>
    W k ∩ (⋃ i ∈ {i | i ≠ m k}, range (D.inclusion ∘ D.upper i))ᶜ
  have hV : ∀ k, IsOpen (V k) := fun k => (hW k).inter
    ((toFinite {i | i ≠ m k}).isClosed_biUnion fun i _ =>
      (isCompact_range (hC.isEmbedding.continuous.comp (hbc i))).isClosed).isOpen_compl
  have hcV : ∀ k u, D.inclusion (c (σ (m k)) u) ∈ V k := fun k u => by
    refine ⟨hcW k ⟨u, rfl⟩, fun hu => ?_⟩
    obtain ⟨i, hi, v, hv⟩ := mem_iUnion₂.1 hu
    exact disjoint_left.1 (hdis i (σ (m k)) (σ.injective.ne (Ne.symm hi))) ⟨v, rfl⟩
      ⟨u, (hC.isEmbedding.injective hv).symm⟩
  choose K U hK hUs hUo hUV using fun k =>
    exists_surfaceTube D (hc.1 (σ (m k))) (hV k) (hcV k)
  have hUd : Pairwise fun k l => Disjoint (range (U k 0)) (range (U l 0)) := fun k l hkl =>
    (hWd hkl).mono (range_subset_iff.2 fun p => (hUV k p).1) (range_subset_iff.2 fun p =>
      (hUV l p).1)
  choose T hT hT' using fun k => exists_framedSphere (hUo k)
  have he := isOpenEmbedding_tubes hUd
  have hdisc : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(⟨v.1 0, -v.1 1⟩ : ℂ)‖ = ‖v.1‖ := fun v => by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]
  have hre : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, v.1 0 ≤ ‖v.1‖ := fun v => by
    rw [← hdisc]
    exact (Complex.re_le_norm (⟨v.1 0, -v.1 1⟩ : ℂ))
  have hv1 : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖v.1‖ ≤ 1 := fun v =>
    mem_closedBall_zero_iff.1 v.2
  have him : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Complex.I * (2 - ⟨v.1 0, -v.1 1⟩)).im = 2 - v.1 0 := fun v => by simp
  have hlt : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖Complex.I * (2 - ⟨v.1 0, -v.1 1⟩)‖ < 4 := fun v => by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [hdisc, Complex.norm_two]
    linarith [hv1 v]
  have hTU : ∀ k, range (T k).toFun ⊆ range (U k 0) := fun k => range_subset_iff.2 fun p => by
    obtain ⟨t, ht⟩ := hT k p
    exact ⟨_, ht.symm⟩
  let A : Fin n × unitInterval × Circle → M.carrier := fun q =>
    tubes U (q.1, q.2.2, Complex.I * (1 - (q.2.1 : ℝ)))
  refine ⟨T, A,
    fun k l hkl => (hUd hkl).mono (hTU k) (hTU l), fun k => range_subset_iff.2 fun p => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hT k p
    rw [ht, Set.mem_sdiff, (hUs k _ _).1, (hUs k _ _).2, him]
    have := (hre p.2).trans (hv1 p.2)
    exact ⟨by linarith, by linarith⟩
  · exact he.continuous.comp (by fun_prop)
  · rintro ⟨k, s, u⟩ ⟨l, s', u'⟩ h
    have h1 := he.injective h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, h2⟩ := h1
    have h3 := mul_left_cancel₀ Complex.I_ne_zero h2
    have h4 : (s : ℝ) = s' := by
      have := congrArg Complex.re h3
      simp at this
      exact this
    rw [Subtype.ext h4]
  · rintro ⟨k, s, u⟩
    have h1 : A (k, s, u) = U k 0 (Complex.arg (u : ℂ), Complex.I * (1 - (s : ℝ))) := rfl
    refine ⟨?_, fun a p h => ?_⟩
    · rw [h1, (hUs k _ _).2]
      simpa using s.2.2
    · obtain ⟨t, ht⟩ := hT a p
      rw [ht, ← tubes_exp] at h
      have h2 := congrArg (fun q => q.2.2.im) (he.injective h)
      rw [him] at h2
      have h3 : 2 - p.2.1 0 = 1 - (s : ℝ) := by simpa using h2
      exact (hv1 p.2).antisymm (by linarith [hre p.2, s.2.1])
  · have h0 : ∀ k u, A (k, 0, u) = U k 0 (Complex.arg (u : ℂ), Complex.I) := fun k u => by
      show U k 0 (_, Complex.I * (1 - ((0 : unitInterval) : ℝ))) = _
      simp
    have h1 : Complex.I * (2 - ⟨(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0,
        -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1⟩) = Complex.I := by
      apply Complex.ext <;> norm_num
    refine fun k => ⟨Subset.antisymm ?_ ?_, fun u => ?_⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := hT' k (Complex.arg (u : ℂ)) ⟨EuclideanSpace.single 0 1, by simp⟩
      exact ⟨_, rfl, by rw [hx, h1]; exact (h0 k u).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨t, ht⟩ := hT k p
      refine ⟨Circle.exp t, ?_⟩
      rw [ht, show p.2.1 = _ from hp, h1]
      exact (h0 k _).trans ((U k).apply_arg_exp 0 t _)
    · show U k 0 (_, Complex.I * (1 - ((1 : unitInterval) : ℝ))) = _
      rw [show Complex.I * (1 - (((1 : unitInterval) : ℝ) : ℂ)) = 0 by simp, (U k).core, hK,
        Circle.exp_arg]
  · intro i
    obtain ⟨B, hBe, hB₂, -, hβ⟩ := hP.upper_bounds i
    obtain ⟨E, hE₂, hEin, hEout⟩ := exists_pushedDisc hUd hUs hBe.continuous
      fun z => hB₂ ⟨z, rfl⟩
    -- where the disc meets the tubes
    have key : ∀ p k t z, ‖z‖ < 4 → E p = U k 0 (t, z) → ∃ (x : Circle) (t' : ℝ) (s : ℝ),
        (p : ℂ) = ‖(p : ℂ)‖ * x ∧ D.inclusion (D.upper i x) = U k 0 (t', s) ∧
          lift (2 - 2 * ‖(p : ℂ)‖) s = z := fun p k t z hz h => by
      have hp : 1 / 2 ≤ ‖(p : ℂ)‖ := by
        by_contra hp
        exact hEin p (not_le.1 hp).le k t z hz h
      let x := Circle.exp (Complex.arg (p : ℂ))
      have hpx : (p : ℂ) = ‖(p : ℂ)‖ * x := by
        rw [Circle.coe_exp]
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
      let x' : closedBall (0 : ℂ) 1 := ⟨x, mem_closedBall_zero_iff.2 (Circle.norm_coe x).le⟩
      have hx := hβ x' x rfl
      obtain ⟨h1, h2⟩ := hEout p x' (Circle.norm_coe x) hp hpx
      by_cases hr : B x' ∈ range (tubes U)
      · obtain ⟨⟨l, u, w⟩, hw⟩ := hr
        have h3 := h1 l (Complex.arg (u : ℂ)) w hw.symm
        rw [h, ← tubes_exp, ← tubes_exp, Circle.exp_arg] at h3
        have h4 := he.injective h3
        simp only [Prod.mk.injEq] at h4
        obtain ⟨rfl, -, h4⟩ := h4
        have h5 := hmem (D.upper i x)
        have hx' : D.inclusion (D.upper i x) = U k 0 (Complex.arg (u : ℂ), w) :=
          hx.symm.trans hw.symm
        rw [hx', mem_inter_iff, (hUs k _ _).1, (hUs k _ _).2] at h5
        have hw' : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (h5.2.antisymm h5.1)
        exact ⟨x, _, w.re, hpx, by rw [hw', hx'], by rw [hw', h4]⟩
      · rw [h2 hr] at h
        exact (hr ⟨(k, Circle.exp t, z), by rw [tubes_exp, h]⟩).elim
    refine ⟨E, hE₂, fun p u hpu => ?_, fun k => ⟨?_, fun hik p hp => ?_⟩⟩
    · have hp1 : ‖(p : ℂ)‖ = 1 := by rw [hpu, Circle.norm_coe]
      obtain ⟨h1, h2⟩ := hEout p p hp1 (by rw [hp1]; norm_num) (by rw [hp1]; simp)
      rw [← comp_apply (f := D.inclusion) (g := D.upper i), ← hβ p u hpu]
      by_cases hr : B p ∈ range (tubes U)
      · obtain ⟨⟨l, v, w⟩, hw⟩ := hr
        rw [h1 l _ w hw.symm, hp1, show (2 : ℝ) - 2 * 1 = 0 by norm_num, lift_zero]
        exact hw
      · exact h2 hr
    · rintro rfl
      obtain ⟨x₀, hx₀⟩ := ncard_eq_one.1 (hone k)
      obtain ⟨⟨u₀, hu₀⟩, v₀, hv₀⟩ :=
        (hx₀ ▸ mem_singleton x₀ : x₀ ∈ range (D.upper (m k)) ∩ range (c (σ (m k))))
      have hcore : ∀ y, y ∈ (T k).core ↔ ∃ t, y = U k 0 (t, 2 * Complex.I) := fun y => by
        have h1 : Complex.I * (2 - ⟨(0 : EuclideanSpace ℝ (Fin 2)) 0,
            -(0 : EuclideanSpace ℝ (Fin 2)) 1⟩) = 2 * Complex.I := by
          apply Complex.ext <;> norm_num
        constructor
        · rintro ⟨u, rfl⟩
          obtain ⟨t, ht⟩ := hT k (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact ⟨t, by rw [← h1]; exact ht⟩
        · rintro ⟨t, rfl⟩
          obtain ⟨u, hu⟩ := hT' k t ⟨0, mem_closedBall_self zero_le_one⟩
          exact ⟨u, by rw [← h1]; exact hu⟩
      have hn : ‖((3 / 4 : ℝ) : ℂ) * u₀‖ = 3 / 4 := by
        rw [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one,
          Real.norm_of_nonneg (by norm_num)]
      let p₀ : closedBall (0 : ℂ) 1 :=
        ⟨((3 / 4 : ℝ) : ℂ) * u₀, mem_closedBall_zero_iff.2 (by rw [hn]; norm_num)⟩
      have hp₀ : ‖(p₀ : ℂ)‖ = 3 / 4 := hn
      refine ⟨p₀, (hcore _).2 ⟨Complex.arg (v₀ : ℂ), ?_⟩, fun p hp => ?_⟩
      · have h1 : B ⟨u₀, mem_closedBall_zero_iff.2 (Circle.norm_coe u₀).le⟩ =
            U k 0 (Complex.arg (v₀ : ℂ), ((0 : ℝ) : ℂ)) := by
          rw [hβ _ u₀ rfl, Complex.ofReal_zero, (U k).core, hK, Circle.exp_arg, comp_apply, hu₀,
            hv₀]
        rw [(hEout p₀ _ (Circle.norm_coe u₀) (by rw [hp₀]; norm_num) (by rw [hp₀])).1 k _ _ h1, hp₀,
          lift_ofReal_eq.2 ⟨rfl, by norm_num⟩]
      · obtain ⟨t, ht⟩ := (hcore _).1 hp
        obtain ⟨x, t', s, hpx, hx, hs⟩ := key p k t _ (by norm_num) ht
        obtain ⟨rfl, h2⟩ := lift_ofReal_eq.1 hs
        rw [Complex.ofReal_zero, (U k).core, hK] at hx
        have h3 : D.upper (m k) x ∈ ({x₀} : Set D.Surface) := hx₀ ▸
          ⟨⟨x, rfl⟩, ⟨_, (hC.isEmbedding.injective hx).symm⟩⟩
        have h4 : x = u₀ := (hb.1 (m k)).isEmbedding.injective (h3.trans hu₀.symm)
        refine Subtype.ext ?_
        rw [hpx, h4, show ‖(p : ℂ)‖ = 3 / 4 by linarith]
    · obtain ⟨q, hq⟩ := hp
      obtain ⟨t, ht⟩ := hT k q
      obtain ⟨x, t', s, -, hx, -⟩ := key p k t _ (hlt q.2) (hq.symm.trans ht)
      have h1 := (hUV k (t', s)).2
      rw [← hx] at h1
      exact h1 (mem_iUnion₂.2 ⟨i, hik, x, rfl⟩)

/-- **The triples of two-handles are the Heegaard triples subordinate to framed links.**  A pointed
Heegaard triple `(a, b, c, z)` on the diagram `D`, with `a = D.lower` and `b = D.upper`, is one of
`n` two-handles exactly when some framed link `K` with `n` components inside the handlebody of `b`
has the circles `b (m k)` as its meridians and the circles `c (σ (m k))` as its framings, while the
other circles of `c` are small translates of those of `b`.  A meridian bounds a disc which meets the
link in one point, the other circles of `b` bound discs off the link, and annuli off the cores join
the longitudes of `K` to the framings. -/
theorem isTwoHandleTriple_iff_exists_framedLink {D : AnalyticDiagram M.orientation}
    {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {n : ℕ} :
    IsTwoHandleTriple D.lower D.upper c D.basepoint n ↔
      IsPointedTriple D.lower D.upper c D.basepoint ∧
      ∃ (K : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2)
        (m : Fin n → Fin (D.genus + 1 - 1)) (σ : Equiv.Perm (Fin (D.genus + 1 - 1))),
        -- `K` is a framed link inside the handlebody of the circles `b`
        (Pairwise fun k l => Disjoint (range (K k).toFun) (range (K l).toFun)) ∧
        (∀ k, range (K k).toFun ⊆ D.upperBody \ D.lowerBody) ∧ Injective m ∧
        -- `b (m k)` is a meridian of `K k`, and the other circles of `b` bound discs off the link
        (∀ i, ∃ E : C(closedBall (0 : ℂ) 1, D.upperBody),
          (∀ p (u : Circle), (p.1 : ℂ) = u → E p = D.inclusion (D.upper i u)) ∧
          ∀ k, (i = m k → ∃! p, ↑(E p) ∈ (K k).core) ∧
            (i ≠ m k → ∀ p, ↑(E p) ∉ range (K k).toFun)) ∧
        -- `c (σ (m k))` is the framing of `K k`, and it crosses `b (m k)` once
        (∀ k, (range (D.upper (m k)) ∩ range (c (σ (m k)))).ncard = 1 ∧
          ∃ A : C(unitInterval × Circle, D.upperBody), Injective A ∧
            (∀ q l, ↑(A q) ∉ (K l).core) ∧ (∀ u, A (1, u) = D.inclusion (c (σ (m k)) u)) ∧
            range (fun u => (A (0, u)).1) =
              (K k).toFun '' {p | p.2.1 = EuclideanSpace.single 0 1}) ∧
        -- the other circles of `c` are small translates of those of `b`
        (∀ i j, j ≠ σ i → Disjoint (range (D.upper i)) (range (c j))) ∧
        ∀ i ∉ range m, (range (D.upper i) ∩ range (c (σ i))).ncard = 2 ∧
          ∃ F : C(unitInterval × Circle, D.Surface), (∀ u, F (0, u) = D.upper i u) ∧
            Injective (fun u => F (1, u)) ∧ range (fun u => F (1, u)) = range (c (σ i)) ∧
            ∀ q, F q ∉ insert D.basepoint (otherCircles D.upper ∅ i ∪ otherCircles c ∅ (σ i)) := by
  constructor
  · rintro ⟨hP, σ, L, hL, hdis, hone, hrest⟩
    let e := L.equivFinOfCardEq hL
    have hm : Injective fun k => (e.symm k : Fin (D.genus + 1 - 1)) :=
      Subtype.val_injective.comp e.symm.injective
    obtain ⟨T, A, h1, h2, hA, hAi, hAm, hAr, h3⟩ := exists_link hP.2.2.1 hP.2.2.2.1 hm hdis
      fun k => hone _ (e.symm k).2
    refine ⟨hP, T, _, σ, h1, h2, hm, fun i => ?_, fun k => ⟨hone _ (e.symm k).2,
      ⟨fun q => ⟨A (k, q), (hAm _).1⟩, by fun_prop⟩,
      fun p q h => congrArg Prod.snd (hAi (congrArg Subtype.val h)), ?_, (hAr k).2, (hAr k).1⟩,
      hdis, fun i hi => ?_⟩
    · obtain ⟨E, hE, h4⟩ := h3 i
      exact ⟨⟨fun p => ⟨E p, hE p⟩, by fun_prop⟩, h4⟩
    · rintro q l ⟨u, hu⟩
      have := (hAm _).2 l _ hu
      simp at this
    · obtain ⟨h4, F, hF, h5⟩ := hrest i fun h => hi ⟨e ⟨i, h⟩, by simp⟩
      exact ⟨h4, ⟨F, hF⟩, h5⟩
  · rintro ⟨hP, K, m, σ, -, -, hm, -, h1, hdis, h2⟩
    refine ⟨hP, σ, Finset.univ.map ⟨m, hm⟩, by simp, hdis, ?_, fun i hi => ?_⟩
    · simpa using fun k => (h1 k).1
    · obtain ⟨h3, F, h4⟩ := h2 i (by simpa using hi)
      exact ⟨h3, F, F.continuous, h4⟩

end FloerAnalysis.TwoHandleLink

import Canon.CobordismLow.DimensionOne.Proofs.Open.Flow
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# Curves of a family as smooth maps of a parameter

The components of the members of a family of curves through a continuous section form an open part
of the family.  On an open part where a function smooth along fibres increases along a tangent
field and is injective on each member, the points are a map smooth along fibres of its values.

## Main results

* `CobordismLow.DimensionOne.IsTangentField.exists_isOpen_connectedComponent`: components through a
  section.
* `CobordismLow.DimensionOne.IsTangentField.exists_smooth_inverse`: the inverse of an increasing
  parameter.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)} {v : E × P → E}

/-- Near each point the members of a family of curves are connected. -/
theorem IsTangentField.exists_isPreconnected_nhds (hv : IsTangentField S v) {p : E × P}
    (hp : p ∈ S) :
    ∃ W : Set (E × P), IsOpen W ∧ p ∈ W ∧ ∀ s, IsPreconnected {e | (e, s) ∈ W ∩ S} := by
  obtain ⟨ℓ, r, U, σ, W, hr, hU, hpU, hW, hpW, hσ, hval, huniq⟩ := hv.exists_chart hp
  obtain ⟨-, hσp⟩ := huniq p hpW hp
  set box := Ioo (ℓ p.1 - r) (ℓ p.1 + r) ×ˢ U
  have hgraph : ContinuousOn (fun x : ℝ × P ↦ (σ x, x.2)) box :=
    hσ.continuousOn.prodMk continuousOn_snd
  have hopen : IsOpen (box ∩ (fun x : ℝ × P ↦ (σ x, x.2)) ⁻¹' W) :=
    hgraph.isOpen_inter_preimage (isOpen_Ioo.prod hU) hW
  have hmem : (ℓ p.1, p.2) ∈ box ∩ (fun x : ℝ × P ↦ (σ x, x.2)) ⁻¹' W :=
    ⟨⟨⟨by linarith, by linarith⟩, hpU⟩, by rw [mem_preimage, hσp]; exact hpW⟩
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds hmem)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨V', hV'V, hV', hpV'⟩ := mem_nhds_iff.1 hV
  refine ⟨W ∩ (fun q : E × P ↦ (ℓ q.1, q.2)) ⁻¹' (Metric.ball (ℓ p.1) δ ×ˢ V'),
    hW.inter ((Metric.isOpen_ball.prod hV').preimage (by fun_prop)),
    ⟨hpW, Metric.mem_ball_self hδ, hpV'⟩, fun s ↦ ?_⟩
  by_cases hs : s ∈ V'
  · have he : {e | (e, s) ∈ (W ∩ (fun q : E × P ↦ (ℓ q.1, q.2)) ⁻¹'
        (Metric.ball (ℓ p.1) δ ×ˢ V')) ∩ S} =
        (fun x ↦ σ (x, s)) '' Metric.ball (ℓ p.1) δ := by
      ext e
      refine ⟨fun ⟨⟨heW, heδ, _⟩, heS⟩ ↦ ⟨ℓ e, heδ, (huniq (e, s) heW heS).2⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      obtain ⟨hxb, hxW⟩ := hAV (mk_mem_prod (hδA hx) (hV'V hs))
      have hℓ : ℓ (σ (x, s)) ∈ Metric.ball (ℓ p.1) δ := by rw [(hval (x, s) hxb).2.1]; exact hx
      exact ⟨⟨hxW, hℓ, hs⟩, (hval (x, s) hxb).1⟩
    rw [he, Real.ball_eq_Ioo]
    refine isPreconnected_Ioo.image _ (hσ.continuousOn.comp
      (Continuous.prodMk_left s).continuousOn fun x hx ↦ ?_)
    exact (hAV (mk_mem_prod (hδA (by rwa [Real.ball_eq_Ioo])) (hV'V hs))).1
  · convert isPreconnected_empty (α := E) using 1
    exact eq_empty_of_forall_notMem fun e he ↦ hs he.1.2.2

/-- The components through a continuous section form an open part of the family. -/
theorem IsTangentField.exists_isOpen_connectedComponent (hv : IsTangentField S v) (a : C(P, E))
    (ha : ∀ s, (a s, s) ∈ S) :
    ∃ U, IsOpen U ∧
      U ∩ S = {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)} := by
  set C : Set (E × P) := {q | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)}
  -- near a point either all or no points are in the components, along with the points near it
  have hloc : ∀ p ∈ S, ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W ∩ S, ∀ q' ∈ W ∩ S, q.2 = q'.2 →
      (q ∈ C ↔ q' ∈ C) := fun p hp ↦ by
    obtain ⟨W, hW, hpW, hconn⟩ := hv.exists_isPreconnected_nhds hp
    refine ⟨W, hW, hpW, ?_⟩
    rintro ⟨e, s⟩ he ⟨e', s'⟩ he' (rfl : s = s')
    have key : ∀ {x y}, (x, s) ∈ W ∩ S → (y, s) ∈ W ∩ S →
        x ∈ connectedComponentIn {e | (e, s) ∈ S} (a s) →
        y ∈ connectedComponentIn {e | (e, s) ∈ S} (a s) := fun {x y} hx hy hxC ↦ by
      rw [connectedComponentIn_eq hxC]
      exact (hconn s).subset_connectedComponentIn hx (fun z hz ↦ hz.2) hy
    exact ⟨key he he', key he' he⟩
  suffices h : ∀ p ∈ S, p ∈ C → ∃ W, IsOpen W ∧ p ∈ W ∧ W ∩ S ⊆ C by
    choose! W hW hpW hWC using h
    refine ⟨⋃ p ∈ S ∩ C, W p, isOpen_biUnion fun p hp ↦ hW p hp.1 hp.2, Subset.antisymm ?_ ?_⟩
    · rintro q ⟨hq, hqS⟩
      obtain ⟨p, hp, hqW⟩ := mem_iUnion₂.1 hq
      exact ⟨hqS, hWC p hp.1 hp.2 ⟨hqW, hqS⟩⟩
    · exact fun q hq ↦ ⟨mem_biUnion (x := q) hq (hpW q hq.1 hq.2), hq.1⟩
  intro p hp hpC
  -- the points of the component near which all points are in the components
  obtain ⟨e₀, s₀⟩ := p
  let Y : Set E := {e | ∃ W, IsOpen W ∧ (e, s₀) ∈ W ∧ W ∩ S ⊆ C}
  have hY : IsOpen Y := by
    have : Y = ⋃ W ∈ {W : Set (E × P) | IsOpen W ∧ W ∩ S ⊆ C}, (fun e ↦ (e, s₀)) ⁻¹' W := by
      ext e
      simp [Y, and_comm, and_left_comm]
    rw [this]
    exact isOpen_biUnion fun W hW ↦ hW.1.preimage (Continuous.prodMk_left s₀)
  set M : Set E := {e | (e, s₀) ∈ S}
  have hclosed : ∀ e ∈ M, ∃ O : Set E, IsOpen O ∧ e ∈ O ∧
      ((∃ y ∈ O ∩ M, y ∈ Y) → e ∈ Y) := fun e he ↦ by
    obtain ⟨W₁, hW₁, heW₁, hiff⟩ := hloc (e, s₀) he
    refine ⟨(fun z ↦ (z, s₀)) ⁻¹' W₁, hW₁.preimage (Continuous.prodMk_left s₀), heW₁, ?_⟩
    rintro ⟨y, ⟨hyW₁, hyS⟩, W₂, hW₂, hyW₂, hsub⟩
    -- a section through `y`
    obtain ⟨ℓ', r, U, σ, W', hr, hU, hsU, hW', hyW', hσ, hval, huniq⟩ :=
      hv.exists_chart (p := (y, s₀)) hyS
    have hσy : σ (ℓ' y, s₀) = y := (huniq (y, s₀) hyW' hyS).2
    have hcont : ContinuousAt (fun s ↦ (σ (ℓ' y, s), s)) s₀ :=
      ((hσ.continuousOn.continuousAt ((isOpen_Ioo.prod hU).mem_nhds
        ⟨⟨by linarith, by linarith⟩, hsU⟩)).comp (x := s₀)
          (Continuous.prodMk_right (ℓ' y)).continuousAt).prodMk continuousAt_id
    have hev : ∀ᶠ s in 𝓝 s₀, (σ (ℓ' y, s), s) ∈ W₁ ∩ W₂ ∧ s ∈ U :=
      (hcont.eventually ((hW₁.inter hW₂).mem_nhds
        (show (σ (ℓ' y, s₀), s₀) ∈ W₁ ∩ W₂ by rw [hσy]; exact ⟨hyW₁, hyW₂⟩))).and
        (hU.mem_nhds hsU)
    obtain ⟨V, hVsub, hV, hsV⟩ := mem_nhds_iff.1 hev
    refine ⟨W₁ ∩ univ ×ˢ V, hW₁.inter (isOpen_univ.prod hV), ⟨heW₁, trivial, hsV⟩, ?_⟩
    rintro ⟨z, s⟩ ⟨⟨hzW, -, hzV⟩, hzS⟩
    obtain ⟨⟨hs₁, hs₂⟩, hsU'⟩ := hVsub hzV
    have hσS := (hval (ℓ' y, s) ⟨⟨by linarith, by linarith⟩, hsU'⟩).1
    exact (hiff _ ⟨hs₁, hσS⟩ (z, s) ⟨hzW, hzS⟩ rfl).1 (hsub ⟨hs₂, hσS⟩)
  -- it contains the section, and is closed in the member
  have hbase : a s₀ ∈ Y := by
    obtain ⟨W₁, hW₁, haW₁, hiff⟩ := hloc _ (ha s₀)
    obtain ⟨V, hVsub, hV, hsV⟩ := mem_nhds_iff.1
      ((a.continuous.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW₁.mem_nhds haW₁))
    refine ⟨W₁ ∩ univ ×ˢ V, hW₁.inter (isOpen_univ.prod hV), ⟨haW₁, trivial, hsV⟩, ?_⟩
    rintro ⟨z, s⟩ ⟨⟨hzW, -, hzV⟩, hzS⟩
    exact (hiff (a s, s) ⟨hVsub hzV, ha s⟩ (z, s) ⟨hzW, hzS⟩ rfl).1
      (mem_connectedComponentIn (ha s))
  suffices h : connectedComponentIn M (a s₀) ⊆ Y by exact h hpC
  choose! O hO hmemO hO' using hclosed
  intro x hx
  by_contra hxY
  obtain ⟨z, hz, hzY, hzN⟩ := isPreconnected_connectedComponentIn Y (⋃ e ∈ M \ Y, O e) hY
    (isOpen_biUnion fun e he ↦ hO e he.1)
    (fun e he ↦ (em (e ∈ Y)).imp id fun h ↦ mem_biUnion
      (show e ∈ M \ Y from ⟨connectedComponentIn_subset _ _ he, h⟩)
      (hmemO e (connectedComponentIn_subset _ _ he)))
    ⟨a s₀, mem_connectedComponentIn (ha s₀), hbase⟩
    ⟨x, hx, mem_biUnion (show x ∈ M \ Y from ⟨connectedComponentIn_subset _ _ hx, hxY⟩)
      (hmemO x (connectedComponentIn_subset _ _ hx))⟩
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hzN
  exact he.2 (hO' e he.1 ⟨z, ⟨hze, connectedComponentIn_subset _ _ hz⟩, hzY⟩)

/-- On an open part of a family of curves where a function smooth along fibres increases along the
field and is injective on each member, the points depend smoothly along fibres on its values. -/
theorem IsTangentField.exists_smooth_inverse (hv : IsTangentField S v) {h : E × P → ℝ}
    (hh : IsSmoothAlongFibres h univ) {G : Set (E × P)} {U : Set (E × P)} (hU : IsOpen U)
    (hG : U ∩ S = G) (hpos : ∀ q ∈ G, 0 < fibreDeriv h q (v q))
    (hinj : InjOn (fun q ↦ (h q, q.2)) G) :
    IsOpen ((fun q ↦ (h q, q.2)) '' G) ∧
      ∃ γ : ℝ × P → E, IsSmoothAlongFibres γ ((fun q ↦ (h q, q.2)) '' G) ∧
        (∀ q ∈ G, γ (h q, q.2) = q.1) ∧
        ∀ q ∈ G, HasDerivAt (fun u ↦ γ (u, q.2)) ((fibreDeriv h q (v q))⁻¹ • v q) (h q) := by
  classical
  let T : E × P → ℝ × P := fun q ↦ (h q, q.2)
  let γ : ℝ × P → E := fun x ↦ if hx : x ∈ T '' G then hx.choose.1 else 0
  have hγ : ∀ q ∈ G, γ (T q) = q.1 := fun q hq ↦ by
    have hx : T q ∈ T '' G := mem_image_of_mem T hq
    simp only [γ, dif_pos hx]
    exact congrArg Prod.fst (hinj hx.choose_spec.1 hq hx.choose_spec.2)
  suffices hloc : ∀ q ∈ G, ∃ V, IsOpen V ∧ T q ∈ V ∧ V ⊆ T '' G ∧ IsSmoothAlongFibres γ V ∧
      HasDerivAt (fun u ↦ γ (u, q.2)) ((fibreDeriv h q (v q))⁻¹ • v q) (h q) by
    choose V hVo hqV hVG hγV hd using hloc
    refine ⟨?_, γ, IsSmoothAlongFibres.of_local fun x hx ↦ ?_, fun q hq ↦ hγ q hq, hd⟩
    · refine isOpen_iff_mem_nhds.2 fun x ⟨q, hq, hx⟩ ↦ ?_
      subst hx
      exact mem_of_superset ((hVo q hq).mem_nhds (hqV q hq)) (hVG q hq)
    · obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨V q hq, hVo q hq, hqV q hq, hγV q hq⟩
  intro q hq
  have hqS : q ∈ S := (hG.symm ▸ hq : q ∈ U ∩ S).2
  obtain ⟨ℓ, r, B, σ, W, hr, hB, hqB, hW, hqW, hσ, hval, huniq⟩ := hv.exists_chart hqS
  obtain ⟨hxq, hσq⟩ := huniq q hqW hqS
  set box := Ioo (ℓ q.1 - r) (ℓ q.1 + r) ×ˢ B
  have hbox : IsOpen box := isOpen_Ioo.prod hB
  set O := box ∩ (fun x : ℝ × P ↦ (σ x, x.2)) ⁻¹' U
  have hO : IsOpen O :=
    (hσ.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage hbox hU
  have hσG : ∀ x ∈ O, (σ x, x.2) ∈ G := fun x hx ↦ hG ▸ ⟨hx.2, (hval x hx.1).1⟩
  let H : ℝ × P → ℝ := fun x ↦ h (σ x, x.2)
  have hH : IsSmoothAlongFibres H O :=
    hh.comp (hσ.mono fun x hx ↦ hx.1) hO isOpen_univ fun _ _ ↦ trivial
  have hHd : ∀ x ∈ O, fibreDeriv H x 1 =
      (ℓ (v (σ x, x.2)))⁻¹ * fibreDeriv h (σ x, x.2) (v (σ x, x.2)) := fun x hx ↦ by
    have hD : HasFDerivAt (fun e ↦ h (e, x.2)) (fibreDeriv h (σ x, x.2))
        ((fun t ↦ σ (t, x.2)) x.1) := hh.hasFDerivAt (q := (σ x, x.2)) trivial
    have h₁ : HasDerivAt (fun t ↦ H (t, x.2))
        (fibreDeriv h (σ x, x.2) ((ℓ (v (σ x, x.2)))⁻¹ • v (σ x, x.2))) x.1 :=
      hD.comp_hasDerivAt (f := fun t ↦ σ (t, x.2)) x.1 (hval x hx.1).2.2.2
    rw [map_smul, smul_eq_mul] at h₁
    exact ((hH.hasFDerivAt hx).hasDerivAt).unique h₁
  have hxO : (ℓ q.1, q.2) ∈ O :=
    ⟨hxq, by rw [mem_preimage, hσq]; exact (hG.symm ▸ hq : q ∈ U ∩ S).1⟩
  have hne : ∀ x ∈ O, fibreDeriv H x 1 ≠ 0 := fun x hx ↦ by
    rw [hHd x hx]
    exact mul_ne_zero (inv_ne_zero (one_half_pos.trans (hval x hx.1).2.2.1.1).ne')
      (hpos _ (hσG x hx)).ne'
  obtain ⟨Φ, hΦq, hΦO, hΦ, hΦs⟩ := hH.exists_openPartialHomeomorph hO hxO
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hne _ hxO)))
    (ContinuousLinearMap.ext_ring (by simp))
  have hΦq' : Φ (ℓ q.1, q.2) = T q := by
    rw [hΦ _ hΦq]
    change (h (σ (ℓ q.1, q.2), q.2), q.2) = (h q, q.2)
    rw [hσq]
  have hTq : T q ∈ Φ.target := hΦq' ▸ Φ.map_source hΦq
  have hinv : ∀ y ∈ Φ.target, (Φ.symm y).2 = y.2 ∧ (Φ.symm y) ∈ O ∧
      T (σ (Φ.symm y), (Φ.symm y).2) = y := fun y hy ↦ by
    have h' := (hΦ _ (Φ.map_target hy)).symm.trans (Φ.right_inv hy)
    exact ⟨(Prod.ext_iff.1 h').2, hΦO (Φ.map_target hy), h'⟩
  have hγσ : ∀ y ∈ Φ.target, γ y = σ ((Φ.symm y).1, y.2) := fun y hy ↦ by
    obtain ⟨h2, hyO, hyT⟩ := hinv y hy
    have := hγ _ (hσG _ hyO)
    rw [hyT] at this
    rw [this, ← h2]
  have hsmooth : IsSmoothAlongFibres γ Φ.target := by
    refine ((hσ.mono fun x hx ↦ hx.1).comp hΦs Φ.open_target hO fun y hy ↦ ?_).congr
      Φ.open_target hγσ
    obtain ⟨h2, hyO, -⟩ := hinv y hy
    change ((Φ.symm y).1, y.2) ∈ O
    rw [← h2]
    exact hyO
  refine ⟨Φ.target, Φ.open_target, hTq, fun y hy ↦ ?_, hsmooth, ?_⟩
  · obtain ⟨-, hyO, hyT⟩ := hinv y hy
    exact ⟨_, hσG _ hyO, hyT⟩
  -- the derivative is that of the chart divided by that of the parameter
  have hdiff : HasDerivAt (fun u ↦ γ (u, q.2)) (fibreDeriv γ (T q) 1) (h q) :=
    (hsmooth.hasFDerivAt (q := T q) hTq).hasDerivAt
  have hdH : HasDerivAt (fun t ↦ H (t, q.2)) (fibreDeriv H (ℓ q.1, q.2) 1) (ℓ q.1) :=
    (hH.hasFDerivAt (q := (ℓ q.1, q.2)) hxO).hasDerivAt
  have hval' : H (ℓ q.1, q.2) = h q := by
    change h (σ (ℓ q.1, q.2), q.2) = h q
    rw [hσq]
  have hchain : HasDerivAt (fun t ↦ γ (H (t, q.2), q.2))
      (fibreDeriv H (ℓ q.1, q.2) 1 • fibreDeriv γ (T q) 1) (ℓ q.1) := by
    rw [← hval'] at hdiff
    exact hdiff.scomp (ℓ q.1) hdH
  have hev : (fun t ↦ γ (H (t, q.2), q.2)) =ᶠ[𝓝 (ℓ q.1)] fun t ↦ σ (t, q.2) :=
    eventually_of_mem ((hO.preimage (Continuous.prodMk_left q.2)).mem_nhds hxO)
      fun t ht ↦ hγ _ (hσG (t, q.2) ht)
  have heq := (hchain.congr_of_eventuallyEq hev.symm).unique (hval (ℓ q.1, q.2) hxq).2.2.2
  rw [hHd _ hxO, hσq] at heq
  refine hdiff.congr_deriv ?_
  have hℓ : (ℓ (v q))⁻¹ ≠ 0 := by
    have := (hval _ hxq).2.2.1.1
    rw [hσq] at this
    exact inv_ne_zero (one_half_pos.trans this).ne'
  rw [mul_smul] at heq
  exact ((congrArg ((fibreDeriv h q (v q))⁻¹ • ·) (smul_right_injective E hℓ heq)).symm.trans
    (inv_smul_smul₀ (hpos q hq).ne' _)).symm

end CobordismLow.DimensionOne

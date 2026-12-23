/-
Extension of maps to the circle over the new solid tori of a surgery.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence

/-!
# Maps to the circle on the result of a surgery

A map to the circle off the cores of a framed link whose degree on every parallel is zero extends
over surgery on the link: it may be kept off the closed unit solid tori, and its degree on a new
core is its degree on the old meridian.

## Main results

* `Circle.exists_extend_solidTorus`: the extension over one solid torus.
* `Canon.IsFramedSurgeryGluing.exists_circleMap`: the extension over a surgery.
* `BordismB.ClosedOrientedManifold.exists_surgeryGluing`: surgery with a closed oriented result.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Circle

/-- A map to the circle on the torus which is one on a longitude and has degree zero on a meridian
is the exponential of a continuous function which vanishes on that longitude. -/
theorem exists_log_torus (q : C(Circle × Circle, Circle)) (h1 : ∀ z, q (z, 1) = 1)
    (hd : ∀ f : C(Circle, Circle), (∀ u, f u = q (1, u)) → degree f = 0) :
    ∃ L : C(Circle × Circle, ℝ), (∀ p, Circle.exp (L p) = q p) ∧ ∀ z, L (z, 1) = 0 := by
  let q' : C(ℝ × ℝ, Circle) := q.comp ⟨Prod.map Circle.exp Circle.exp, by fun_prop⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    q' ((0 : ℝ), (0 : ℝ)) 0 (by simp [q', h1])
  have hexp : ∀ s t, Circle.exp (L (s, t)) = q (Circle.exp s, Circle.exp t) := fun s t =>
    congrFun hL (s, t)
  have hline : ∀ s, L (s, 0) = 0 := fun s =>
    congrFun (eq_of_exp_eq (F := fun s => L (s, 0)) (G := fun _ => (0 : ℝ))
      (by fun_prop) continuous_const (fun s => by simp [hexp, h1]) 0 hL0) s
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (F := fun p : ℝ × ℝ => L (p.1 + 2 * Real.pi, p.2))
    (G := fun p => L p) (by fun_prop) L.continuous fun p => by
      rw [hexp, hexp, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by
    have := hm (0, 0)
    simpa [hline] using this.symm
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (F := fun p : ℝ × ℝ => L (p.1, p.2 + 2 * Real.pi))
    (G := fun p => L p) (by fun_prop) L.continuous fun p => by
      rw [hexp, hexp, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hn0 : (n : ℝ) * (2 * Real.pi) = 0 := by
    let f : C(Circle, Circle) := q.comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id _))
    have hf : ∀ t, Circle.exp (L (0, t)) = f (Circle.exp t) := fun t => by
      rw [hexp, Circle.exp_zero]; rfl
    have h := hn (0, 0)
    simp only at h
    rw [lift_add_two_pi (F := fun t => L (0, t)) (by fun_prop) hf 0, hd f fun u => rfl] at h
    simpa using h.symm
  have hfac : Function.FactorsThrough L (Prod.map Circle.exp Circle.exp) := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ e
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e)
    obtain ⟨l, rfl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd e)
    have hs : ∀ t, Periodic (fun s => L (s, t)) (2 * Real.pi) := fun t s => by
      show L (s + 2 * Real.pi, t) = L (s, t)
      rw [hm (s, t), hm0, add_zero]
    have ht : ∀ s, Periodic (fun t => L (s, t)) (2 * Real.pi) := fun s t => by
      show L (s, t + 2 * Real.pi) = L (s, t)
      rw [hn (s, t), hn0, add_zero]
    exact ((hs _).int_mul k s').trans ((ht _).int_mul l t')
  have hexpo : IsOpenMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  have hq : IsQuotientMap (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) :=
    (hexpo.prodMap hexpo).isQuotientMap (by fun_prop)
      (Circle.exp_surjective.prodMap Circle.exp_surjective)
  refine ⟨hq.lift (f := ⟨Prod.map Circle.exp Circle.exp, by fun_prop⟩) L hfac, ?_, fun z => ?_⟩
  · rintro ⟨z, u⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    have h := congrArg (fun k : C(ℝ × ℝ, ℝ) => k (s, t))
      (hq.lift_comp (f := ⟨Prod.map Circle.exp Circle.exp, by fun_prop⟩) L hfac)
    exact (congrArg Circle.exp h).trans (hexp s t)
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    have h := congrArg (fun k : C(ℝ × ℝ, ℝ) => k (s, 0))
      (hq.lift_comp (f := ⟨Prod.map Circle.exp Circle.exp, by fun_prop⟩) L hfac)
    rw [← Circle.exp_zero]
    exact h.trans (hline s)

/-- A map to the circle on a solid torus off its core which has degree zero on a meridian extends,
unchanged outside the unit solid torus, over the core; on the core it has the degree of the
longitude. -/
theorem exists_extend_solidTorus {h : Circle × ℂ → Circle}
    (hc : ContinuousOn h {p | p.2 ≠ 0})
    (hd : ∀ f : C(Circle, Circle), (∀ u : Circle, f u = h (1, u)) → degree f = 0) :
    ∃ F : C(Circle × ℂ, Circle), (∀ p, 1 ≤ ‖p.2‖ → F p = h p) ∧
      ∀ a b : C(Circle, Circle), (∀ z, a z = F (z, 0)) → (∀ z, b z = h (z, 1)) →
        degree a = degree b := by
  have hh : Continuous fun p : Circle × Circle => h (p.1, (p.2 : ℂ)) :=
    hc.comp_continuous (by fun_prop) fun p => Circle.coe_ne_zero p.2
  let c : C(Circle, Circle) := ⟨fun z => h (z, 1),
    hc.comp_continuous (by fun_prop) fun _ => one_ne_zero⟩
  let q : C(Circle × Circle, Circle) :=
    ⟨fun p => h (p.1, (p.2 : ℂ)) * (c p.1)⁻¹, hh.mul (c.continuous.comp continuous_fst).inv⟩
  obtain ⟨L, hL, hL1⟩ := exists_log_torus q (fun z => by simp [q, c]) fun f hf => by
    let f₀ : C(Circle, Circle) := ⟨fun u => h (1, (u : ℂ)),
      hh.comp (continuous_const.prodMk continuous_id)⟩
    have e := degree_zpow_mul_zpow f₀ (ContinuousMap.const Circle (c 1)) 1 (-1)
    rw [hd f₀ fun u => rfl, degree_const] at e
    rw [show f = _ from ContinuousMap.ext fun u => ?_]
    · exact e
    · rw [hf]
      simp [q, f₀]
  let χ : ℝ → ℝ := fun r => max 0 (min 1 (2 * r - 1))
  let φ : Circle × ℂ → ℝ := fun p => χ ‖p.2‖ * L (p.1, Circle.exp p.2.arg)
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p.2 = 0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
        (continuous_const (y := (1 / 2 : ℝ)))).mem_nhds
          (show ‖p.2‖ < 1 / 2 by simp [hp])] with r (hr : ‖r.2‖ < 1 / 2)
      rw [show φ r = max 0 (min 1 (2 * ‖r.2‖ - 1)) * L (r.1, Circle.exp r.2.arg) from rfl,
        max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]
    · have hu : ContinuousAt (fun r : Circle × ℂ => Circle.exp r.2.arg) p :=
        (Canon.continuousOn_exchangeCircles.continuousAt
          (Canon.offCore.isOpen.mem_nhds (show p ∈ Canon.offCore from hp))).fst
      exact ((by fun_prop : Continuous fun r : Circle × ℂ => χ ‖r.2‖).continuousAt).mul
        (L.continuous.continuousAt.comp
          (f := fun r : Circle × ℂ => (r.1, Circle.exp r.2.arg)) (continuousAt_fst.prodMk hu))
  let inner : C(Circle × ℂ, Circle) :=
    ⟨fun p => c p.1 * Circle.exp (φ p),
      (c.continuous.comp continuous_fst).mul (Circle.exp.continuous.comp hφ)⟩
  have hinner : ∀ p : Circle × ℂ, ‖p.2‖ = 1 → inner p = h p := fun p hp => by
    have hu : ((Circle.exp p.2.arg : Circle) : ℂ) = p.2 := by
      have e := Complex.norm_mul_exp_arg_mul_I p.2
      rw [hp, Complex.ofReal_one, one_mul] at e
      rwa [Circle.coe_exp]
    show c p.1 * Circle.exp (χ ‖p.2‖ * L (p.1, Circle.exp p.2.arg)) = h p
    rw [hp, show χ 1 = 1 by norm_num [χ], one_mul, hL]
    show c p.1 * (h (p.1, ((Circle.exp p.2.arg : Circle) : ℂ)) * (c p.1)⁻¹) = h p
    rw [hu, mul_left_comm, mul_inv_cancel, mul_one]
  classical
  have hF : Continuous fun p : Circle × ℂ => if 1 ≤ ‖p.2‖ then h p else inner p :=
    continuous_if_le continuous_const (continuous_norm.comp continuous_snd)
      (hc.mono fun p (hp : 1 ≤ ‖p.2‖) => fun e => by simp [e] at hp; linarith)
      inner.continuous.continuousOn fun p e => (hinner p e.symm).symm
  refine ⟨⟨_, hF⟩, fun p hp => if_pos hp, fun a b ha hb => ?_⟩
  have h0 : ∀ z, a z = inner (z, 0) := fun z => by
    rw [ha]
    exact if_neg (by simp)
  refine degree_eq_of_homotopic ⟨{
    toFun := fun r => inner (r.2, ((r.1 : ℝ) : ℂ))
    continuous_toFun := inner.continuous.comp (by fun_prop)
    map_zero_left := fun z => by simp [h0]
    map_one_left := fun z => by
      rw [hb]
      simpa using hinner (z, 1) (by simp) }⟩

end Circle

namespace Canon.IsFramedSurgeryGluing

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}
  {ι : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The new solid tori are disjoint and embedded. -/
theorem eq_of_newTube_eq (g : IsFramedSurgeryGluing o o₁ τ σ ψ) {i j : ι} {p q : Circle × ℂ}
    (e : σ i p = σ j q) : i = j ∧ p = q := by
  have hmem : ∀ k {r : Circle × ℂ}, r.2 ≠ 0 → σ k r ∈ ψ '' (⋃ c, coreCircle (τ c))ᶜ :=
    fun k r hr => ⟨_, fun hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact g.notMem_core k c (exchangeCircles_snd_ne_zero hr) hc, (g.newTube_eq k hr).symm⟩
  have hcore : ∀ k {r : Circle × ℂ}, r.2 = 0 → σ k r ∈ ⋃ c, coreCircle (σ c) := fun k r hr =>
    mem_iUnion.2 ⟨k, r.1, by rw [← hr]⟩
  suffices i = j by
    subst this
    exact ⟨rfl, (g.newTube_isOpenEmbedding i).injective e⟩
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
  · exact (g.newTube_eq_core (i := i) (j := j) (z := p.1) (w := q.1) (by
      rw [show (p.1, (0 : ℂ)) = p from Prod.ext rfl hp.symm,
        show (q.1, (0 : ℂ)) = q from Prod.ext rfl hq.symm]
      exact e)).1
  · exact absurd (e ▸ hcore i hp) (g.image_compl.subset (hmem j hq))
  · exact absurd (e.symm ▸ hcore j hq) (g.image_compl.subset (hmem i hp))
  · have hn : ∀ k {r : Circle × ℂ}, r.2 ≠ 0 →
        τ k (exchangeCircles r) ∈ (⋃ c, coreCircle (τ c))ᶜ := fun k r hr hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact g.notMem_core k c (exchangeCircles_snd_ne_zero hr) hc
    rw [g.newTube_eq i hp, g.newTube_eq j hq] at e
    have e' := g.injOn (hn i hp) (hn j hq) e
    by_contra hij
    exact disjoint_left.1 (g.link.disjoint hij) (mem_range_self _) ⟨_, e'.symm⟩

variable [T2Space M]

/-- **A map to the circle off the cores with degree zero on the parallels extends over the
surgery**, unchanged off the closed unit solid tori; on a new core it has its degree on the old
meridian. -/
theorem exists_circleMap [Nonempty M] (g : IsFramedSurgeryGluing o o₁ τ σ ψ) {Φ : M → Circle}
    (hΦ : ContinuousOn Φ (⋃ i, coreCircle (τ i))ᶜ)
    (hpar : ∀ i (f : C(Circle, Circle)), (∀ z, f z = Φ (τ i (z, 1))) → Circle.degree f = 0) :
    ∃ F : C(N, Circle),
      (∀ p ∈ (⋃ i, coreCircle (τ i))ᶜ, (∀ i q, ‖q.2‖ < 1 → τ i q ≠ p) → F (ψ p) = Φ p) ∧
      ∀ i (a b : C(Circle, Circle)), (∀ z, a z = F (σ i (z, 0))) →
        (∀ z : Circle, b z = Φ (τ i (1, z))) → Circle.degree a = Circle.degree b := by
  classical
  set V : Set M := (⋃ i, coreCircle (τ i))ᶜ
  have hVo : IsOpen V := g.isOpen_compl_core
  have hex : ∀ (i : ι) {p : Circle × ℂ}, p.2 ≠ 0 → τ i (exchangeCircles p) ∈ V :=
    fun i p hp hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact g.notMem_core i c (exchangeCircles_snd_ne_zero hp) hc
  have key : ∀ i, ∃ H : C(Circle × ℂ, Circle),
      (∀ p, 1 ≤ ‖p.2‖ → H p = Φ (τ i (exchangeCircles p))) ∧
      ∀ a b : C(Circle, Circle), (∀ z, a z = H (z, 0)) →
        (∀ z, b z = Φ (τ i (exchangeCircles (z, 1)))) → Circle.degree a = Circle.degree b := by
    intro i
    refine Circle.exists_extend_solidTorus (h := fun p => Φ (τ i (exchangeCircles p))) ?_
      fun f hf => hpar i f fun u => ?_
    · exact hΦ.comp ((g.link.tube i).isOpenEmbedding.continuous.comp_continuousOn
        continuousOn_exchangeCircles) fun p hp => hex i hp
    · rw [hf]
      simp [exchangeCircles, Circle.exp_arg, Circle.norm_coe]
  choose H hH hHdeg using key
  let F : N → Circle := fun y =>
    if hy : ∃ r : ι × (Circle × ℂ), ‖r.2.2‖ < 1 ∧ σ r.1 r.2 = y then H hy.choose.1 hy.choose.2
    else Φ (invFunOn ψ V y)
  have hFψ : ∀ p ∈ V, (∀ i q, ‖q.2‖ < 1 → τ i q ≠ p) → F (ψ p) = Φ p := fun p hp hout => by
    have hno : ¬∃ r : ι × (Circle × ℂ), ‖r.2.2‖ < 1 ∧ σ r.1 r.2 = ψ p := by
      rintro ⟨⟨i, q⟩, hq, e⟩
      by_cases h0 : q.2 = 0
      · exact g.map_notMem_core hp i ⟨q.1, by rw [← e, ← h0]⟩
      · rw [g.newTube_eq i h0] at e
        exact hout i _ (by rwa [norm_exchangeCircles_snd]) (g.injOn (hex i h0) hp e)
    show dite _ _ _ = _
    rw [dif_neg hno, g.injOn.leftInvOn_invFunOn hp]
  have hFσ : ∀ i q, F (σ i q) = H i q := fun i q => by
    by_cases hq : ‖q.2‖ < 1
    · have hy : ∃ r : ι × (Circle × ℂ), ‖r.2.2‖ < 1 ∧ σ r.1 r.2 = σ i q := ⟨(i, q), hq, rfl⟩
      show dite _ _ _ = _
      rw [dif_pos hy]
      obtain ⟨e₁, e₂⟩ := g.eq_of_newTube_eq hy.choose_spec.2
      rw [e₁, e₂]
    · have h0 : q.2 ≠ 0 := fun e => hq (by simp [e])
      rw [hH i q (not_lt.1 hq), g.newTube_eq i h0]
      refine hFψ _ (hex i h0) fun j r hr e => hq ?_
      by_cases hij : j = i
      · subst hij
        rw [(g.link.tube j).isOpenEmbedding.injective e, norm_exchangeCircles_snd] at hr
        exact hr
      · exact absurd ⟨_, rfl⟩ (disjoint_left.1 (g.link.disjoint hij) ⟨r, e⟩)
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : ∃ i q, σ i q = y
    · obtain ⟨i, q, rfl⟩ := hy
      refine (g.newTube_isOpenEmbedding i).continuousAt_iff.1 ?_
      rw [show F ∘ σ i = H i from funext (hFσ i)]
      exact (H i).continuous.continuousAt
    · obtain ⟨p, hp, rfl⟩ := g.image_compl.superset (show y ∈ (⋃ i, coreCircle (σ i))ᶜ from
        fun hm => by
          obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
          exact hy ⟨i, _, hz⟩)
      have hout : ∀ i q, τ i q ≠ p := fun i q e => by
        by_cases h0 : q.2 = 0
        · exact hp (mem_iUnion.2 ⟨i, q.1, by rw [← e, ← h0]⟩)
        · exact hy ⟨i, exchangeCircles q, by
            rw [← e, g.gluing i q.1 q.2 h0]⟩
      let C : Set M := ⋃ i, τ i '' (univ ×ˢ Metric.closedBall 0 1)
      have hC : IsClosed C :=
        have := g.link.finite
        (isCompact_iUnion fun i => (isCompact_univ.prod (isCompact_closedBall 0 1)).image
          (g.link.tube i).isOpenEmbedding.continuous).isClosed
      have hev : Φ =ᶠ[𝓝 p] F ∘ ψ := by
        filter_upwards [hVo.mem_nhds hp, hC.isOpen_compl.mem_nhds (show p ∉ C from fun hm => by
          obtain ⟨i, q, -, e⟩ := mem_iUnion.1 hm
          exact hout i q e)] with r hr hrC
        exact (hFψ r hr fun i q hq e => hrC (mem_iUnion.2
          ⟨i, q, ⟨mem_univ _, mem_closedBall_zero_iff.2 hq.le⟩, e⟩)).symm
      have hFp : ContinuousAt (F ∘ ψ) p := (hΦ.continuousAt (hVo.mem_nhds hp)).congr hev
      obtain ⟨D, hpD, heq⟩ := g.isLocalDiffeomorphAt hp
      have hmap : map ψ (𝓝 p) = 𝓝 (ψ p) := by
        rw [map_congr (heq.eventuallyEq_of_mem (D.open_source.mem_nhds hpD)), heq hpD]
        exact D.toOpenPartialHomeomorph.map_nhds_eq hpD
      rwa [ContinuousAt, ← hmap, tendsto_map'_iff]
  refine ⟨⟨F, hcont⟩, hFψ, fun i a b ha hb => hHdeg i a b (fun z => (ha z).trans (hFσ i _))
    fun z => ?_⟩
  rw [hb]
  simp [exchangeCircles]

end Canon.IsFramedSurgeryGluing

/-- **Surgery on a framed link in a closed oriented three-manifold** gives one. -/
theorem BordismB.ClosedOrientedManifold.exists_surgeryGluing
    (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] {ι : Type}
    {τ : ι → Circle × ℂ → M.carrier}
    (h : Canon.IsFramedLinkTubes M.orientation.toOther τ) :
    ∃ (X : BordismB.ClosedOrientedManifold 3) (σ : ι → Circle × ℂ → X.carrier)
      (ψ : M.carrier → X.carrier),
      Canon.IsFramedSurgeryGluing M.toOther.orientation X.toOther.orientation τ σ ψ := by
  obtain ⟨X', _, _, _, _, _, o', σ, ψ, g, -⟩ := h.exists_gluing
  exact ⟨BordismB.ClosedOrientedManifold.ofOther { carrier := X', orientation := o' }, σ, ψ, g⟩

end

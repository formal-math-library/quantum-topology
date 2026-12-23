/-
Lemmas only: charts of the solutions near one with enough parameters.
-/
import Canon.Lemmas.BareCurves.ChartIndex
import Canon.Lemmas.BareCurves.CurveManifold.ChartCurves
import Canon.Lemmas.BareCurves.Exact.CarriedLabels
import Canon.Lemmas.BareCurves.Exact.SheetFamilies

/-!
# Charts of solutions

Near a solution of a family of perturbations the labels of some templates have finitely many values.
If changes of their coefficients are enough parameters, then all solutions near it, for which only
these coefficients change, are curves of one chart.

## Main results

* `BareCurves.IsTamedFamily.eventually_exists_isCurve`: the solutions near a given one.
* `BareCurves.IsTamedFamily.exists_solutionChart`: **their chart**.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {J₀ : T → EndoField E X} {N : ℕ}
  {R : Fin N → EndoField E X} {L O : Set X} {W : Fin N → Set X}

section Sheets

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Type} [TopologicalSpace S]
  {t : T} {e : Fin N → ℝ} {f : P →L[ℝ] Fin N → ℝ} {α : S → Fin N → ℝ}

/-- The structures near a solution depend smoothly on the parameters. -/
theorem eventually_isSmoothFamily_movedSheets [CompactSpace S] (hR : IsTemplate L R)
    (hJ : IsSmoothFamily J₀ t) (hα : Continuous α)
    (he : ∀ p x, IsUnit (1 + ∑ j, (e * α p) j • structureAt (R j) x : E →L[ℝ] E)) :
    ∀ᶠ c in 𝓝 0, ∀ p, IsSmoothFamily (fun c => movedSheets R J₀ t e f α c p) c := by
  let Φ (c : T × P) (p : S) : T × (Fin N → ℝ) := (t + c.1, (e + f c.2) * α p)
  have hΦ : Continuous fun x : (T × P) × S => Φ x.1 x.2 := by fun_prop
  have h1 : ∀ᶠ c in 𝓝 0, ∀ p ∈ (univ : Set S),
      IsSmoothFamily (fun x : T × (Fin N → ℝ) => movedField R (J₀ x.1) x.2) (Φ c p) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    obtain ⟨U, hU, h1, h2⟩ := hR.isSmoothFamily_movedField hJ (he p)
    have h3 : Φ 0 p = (t, e * α p) := by simp [Φ]
    exact ((hΦ.tendsto (0, p)).eventually (h3 ▸ eventually_mem_nhds_iff.2 hU)).mono fun x hx =>
      ⟨U, hx, h1, h2⟩
  filter_upwards [h1] with c hc p
  exact (hc p trivial).comp (g := fun c => Φ c p) univ_mem (by fun_prop)

end Sheets

variable [T2Space X] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {w : X → F}
  {n : ℕ} {a : Labels σ J (range i) n (Fin N → ℝ)} {t : T} {u : BareMap (range i)} {l : Fin n}
  {e : Fin N → ℝ} {m : ℕ} {β : Fin m ↪ Fin N}

/-- **The solutions near a given one** are curves of its chart. -/
theorem IsTamedFamily.eventually_exists_isCurve (h : IsTamedFamily w σ J J₀ i)
    (hR : IsWindowed (range i) O R W) (ha : ∀ j ∈ range β, a.IsDiscreteAt W t u j)
    (he0 : ∀ j ∉ range β, e j = 0) {d : ℕ} {r : ℝ} {y : (Fin d → ℝ) → T × (Fin m → ℝ)}
    {v : (Fin d → ℝ) → BareMap (range i)}
    {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}
    (hv : IsChart i u (movedSheets R J₀ t e (extendBy β) (a.label t u l)) r y v θ) {ρ : ℝ}
    (hρ : 0 < ρ) (P : Finset u.carrier) :
    ∀ᶠ x in 𝓝 e ×ˢ a.near t u l P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier →
      x.2.1.2.1.IsHolomorphic (fun p =>
        movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) →
      (∀ j ∉ range β, x.1 j = 0) → ∃ z ∈ ball 0 ρ, e + extendBy β (y z).2 = x.1 ∧
        t + (y z).1 = x.2.1.1 ∧ ∃ g : (v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ x.2.1.2.1.carrier,
          IsBiholomorphism g ∧ x.2.1.2.1.toFun ∘ g = (v z).toFun ∧
            ∀ j ∈ range β, ∀ p, x.2.1.2.1.toFun (g (θ z p)) ∈ closure {x | R j x ≠ 0} →
              a.label x.2.1.1 x.2.1.2.1 x.2.2 (g (θ z p)) j = a.label t u l p j := by
  have := ChartedSpace.locallyCompactSpace E X
  choose C hC hCW hRC using hR.exists_support
  -- smaller windows
  choose C' hC' hCC' hCW' using fun j =>
    exists_compact_between (hC j) (hR.isOpen j) fun x hx => (hCW j hx).1
  have hRC' (j) : closure {x | R j x ≠ 0} ⊆ C j :=
    closure_minimal (fun x hx => by_contra fun h => hx (hRC j x h)) (hC j).isClosed
  have hconst (j) (hj : j ∈ range β) (p) (hp : u.toFun p ∈ W j) :
      ∀ᶠ p' in 𝓝 p, a.label t u l p' j = a.label t u l p j :=
    self_of_nearLevel ((ha j hj).eventually_forall_eq (hR.isOpen j)) l p hp
  let D : Set (u.carrier × u.carrier) := ⋂ j ∈ range β,
    {x | u.toFun x.2 ∈ C' j → a.label t u l x.2 j = a.label t u l x.1 j}
  have hD : D ∈ 𝓝ˢ (diagonal u.carrier) := by
    refine mem_nhdsSet_iff_forall.2 fun ⟨p, q⟩ hpq => (biInter_mem (toFinite _)).2 fun j hj => ?_
    obtain rfl : p = q := hpq
    by_cases hp : u.toFun p ∈ C' j
    · have h1 := hconst j hj p (hCW' j hp)
      filter_upwards [(continuous_fst.tendsto (p, p)).eventually h1,
        (continuous_snd.tendsto (p, p)).eventually h1] with x hx hx' _ using hx'.trans hx.symm
    · filter_upwards [((hC' j).isClosed.isOpen_compl.preimage
        (u.continuous_toFun.comp continuous_snd)).mem_nhds hp] with x hx hx' using absurd hx' hx
  obtain ⟨hy0, hθ0, hv0⟩ := hv.apply_zero
  obtain ⟨_, _, h1⟩ := hv.exists_unique
  obtain ⟨U, hU, 𝓑, h𝓑, hUB⟩ := mem_prod_iff.1 (h1 D hD 0 (mem_ball_self hv.pos) (ball 0 ρ)
    (ball_mem_nhds 0 hρ) (P.map (θ 0).toEquiv.toEmbedding))
  have h2 := h.eventually_exists_diffeomorph_eq (fun j => isOpen_interior (s := C' j))
    (fun j => ⟨hC j, hCC' j⟩) (fun j hj => let ⟨F, hF, h⟩ := ha j hj
      ⟨F, hF, h.mono fun q hq k p hp => hq k p (hCW' j (interior_subset hp))⟩) l P
    (BareMap.tendsto_exactApproach hθ0 hv0 P h𝓑)
  have h3 : Tendsto (fun x : (Fin N → ℝ) × (T × Σ v : BareMap (range i), u.carrier → v.carrier) ×
      Fin n => ((x.2.1.1 - t, fun k => x.1 (β k) - e (β k)) : T × (Fin m → ℝ)))
      (𝓝 e ×ˢ a.near t u l P) (𝓝 (y 0)) := by
    have h3 : Tendsto (fun x => x.1.1) (a.near t u l P) (𝓝 t) :=
      (tendsto_fst.comp tendsto_fst).mono_left inf_le_left
    have h4 : Continuous fun x : T × (Fin N → ℝ) =>
      ((x.1 - t, fun k => x.2 (β k) - e (β k)) : T × (Fin m → ℝ)) := by fun_prop
    refine (h4.tendsto' (t, e) (y 0) ?_).comp ((h3.comp tendsto_snd).prodMk_nhds tendsto_fst)
    rw [hy0]
    exact Prod.ext (sub_self t) (funext fun k => sub_self _)
  filter_upwards [h3 hU, tendsto_snd.eventually h2] with ⟨c, ⟨t', v', ψ⟩, l'⟩ hx hx' hχ hh hc
  dsimp only at hx hx' hχ hh hc ⊢
  obtain ⟨θ', hθ', hl⟩ := hx' hχ
  have h4 : e + extendBy β (fun k => c (β k) - e (β k)) = c := by
    ext j
    by_cases hj : j ∈ range β
    · obtain ⟨k, rfl⟩ := hj
      simp [extendBy_apply]
    · simp [extendBy_apply_eq_zero _ hj, he0 j hj, hc j hj]
  have h5 (p : v'.carrier) : movedField R (J₀ t') (c * a.label t' v' l' p) (v'.toFun p) =
      movedSheets R J₀ t e (extendBy β) (a.label t u l) (t' - t, fun k => c (β k) - e (β k))
        (θ'.symm p) (v'.toFun p) := by
    rw [movedSheets, h4, add_sub_cancel]
    refine movedField_congr fun j => ?_
    by_cases hj : j ∈ range β
    · refine or_iff_not_imp_right.2 fun hp => congrArg (c j * ·) ?_
      have h6 := (hl j hj (θ'.symm p) (by_contra fun h => hp (hRC j _ (by simpa using h)))).2
      rwa [θ'.apply_symm_apply] at h6
    · exact .inl (by simp [hc j hj])
  have h6 (x) : (θ 0).symm (((θ 0).symm.trans θ').symm x) = θ'.symm x := (θ 0).symm_apply_apply _
  obtain ⟨z, hz, ⟨hyz, g, hg, hgv, hgD⟩, -⟩ := hUB (mk_mem_prod hx hθ') ((θ 0).symm.trans θ') rfl
    ⟨hh.1, fun p => (hh.2 p).trans (congrArg (fun L : E →L[ℝ] E => L _)
      ((h5 p).trans (congrArg (fun q => movedSheets R J₀ t e (extendBy β) (a.label t u l)
        (t' - t, fun k => c (β k) - e (β k)) q (v'.toFun p)) (h6 p).symm)))⟩
  refine ⟨z, hz, ?_, ?_, g, hg, hgv, fun j hj p hp => ?_⟩
  · rw [hyz, h4]
  · rw [hyz, add_sub_cancel]
  · obtain ⟨h7, h8⟩ := hl j hj (θ'.symm (g (θ z p))) (by simpa using hRC' j hp)
    rw [θ'.apply_symm_apply] at h8
    have h9 := mem_iInter₂.1 (hgD p) j hj
    rw [h6] at h9
    exact h8.trans (h9 (interior_subset h7))

/-- **A chart of the solutions near one that has enough parameters.** -/
theorem IsTamedFamily.exists_solutionChart [FiniteDimensional ℝ T] (h : IsTamedFamily w σ J J₀ i)
    (hR : IsWindowed (range i) O R W)
    (he : ∀ p y, IsUnit (1 + ∑ j, (e * a.label t u l p) j • structureAt (R j) y : E →L[ℝ] E))
    (hβ : StrictMono β) (ha : ∀ j ∈ range β, a.IsDiscreteAt W t u j) (he0 : ∀ j ∉ range β, e j = 0)
    (hJ : ∀ p, IsJoined (σ t) (u.toFun p) (J t (u.toFun p))
      (movedField R (J₀ t) (e * a.label t u l p) (u.toFun p)))
    (hu : u.IsHolomorphic fun p => movedField R (J₀ t) (e * a.label t u l p)) {k : ℕ} (hk : k ≤ 6)
    (hdef : ∀ j < k, defects (E := E) i u.toFun j = ∅)
    (hf : IsFreeFor i u (movedSheets R J₀ t e (extendBy β) (a.label t u l)) k) :
    ∃ α : SolutionChart i R J₀ a k, α.t = t ∧ α.u = u ∧ α.e = e ∧ range α.β = range β ∧
      ∀ r > 0, ∀ P, ∀ᶠ x in 𝓝 e ×ˢ a.near t u l P,
        eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier →
        x.2.1.2.1.IsHolomorphic (fun p =>
          movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) →
        (∀ j ∉ range β, x.1 j = 0) →
          ∃ z ∈ ball 0 r, α.coeff z = x.1 ∧ α.IsCurve z x.2.1.1 x.2.1.2.1 x.2.2 := by
  have hi := h.isLagrangianEmbedding t
  have hi' := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
  have hE : finrank ℝ E = 6 := by rw [hi.2.1, finrank_euclideanSpace_fin]
  have hα := (a.contMDiff t u l).continuous
  set J' := movedSheets R J₀ t e (extendBy β) (a.label t u l) with hJ'
  have h0 (p) : J' 0 p = movedField R (J₀ t) (e * a.label t u l p) := by simp [hJ', movedSheets]
  have hL (c p m) : J' c p (i m) = J₀ (t + c.1) (i m) := movedField_eq fun j => .inr (by
    obtain ⟨C, -, hCL, hC⟩ := hR.isTemplate.exists_support
    exact hC j _ fun h => hCL.le_bot ⟨h, m, rfl⟩)
  have hr (t m v v') (h' : threefoldDeriv (E := E) i m v =
      structureAt (J₀ t) (i m) (threefoldDeriv i m v')) : v = 0 :=
    eq_zero_of_threefoldDeriv_eq (h.isLagrangianEmbedding t) (h.isTamed' t) h'
  have h1 := eventually_isSmoothFamily_movedSheets (f := extendBy β) hR.isTemplate
    (h.isSmoothFamily' t) hα he
  have h2 := hR.isSheetFamily (u := u.toFun) (e₀ := (0 : T × (Fin m → ℝ)))
    (J' := fun c => J₀ (t + c.1)) (c := fun c p => (e + extendBy β c.2) * a.label t u l p)
    (IsSmoothFamily.comp (J' := J₀) (g := fun c : T × (Fin m → ℝ) => t + c.1)
      (by simpa using h.isSmoothFamily' t) univ_mem (by fun_prop)) (fun p => by fun_prop)
    (by simpa using he) fun j p hp => by
      by_cases hj : j ∈ range β
      · filter_upwards [(continuous_snd.tendsto ((0 : T × (Fin m → ℝ)), p)).eventually
          (self_of_nearLevel ((ha j hj).eventually_forall_eq (hR.isOpen j)) l p hp)] with q hq
        simp [hq]
      · exact .of_forall fun q => by simp [he0 j hj, extendBy_apply_eq_zero _ hj]
  have hu' : u.IsHolomorphic (J' 0) := by rwa [funext h0]
  obtain ⟨d, r, y, v, θ, hv⟩ := exists_isChart_of_isTotallyReal hi h1 h2 (fun p m v v' h' =>
    hr _ m v v' (h'.trans (congrArg (fun L : E →L[ℝ] E => L _) (hL 0 p m)))) hu' hf.isOntoFor
  have hd : d = finrank ℝ T + m := by
    have h3 (p) : IsJoined (σ t) (u.toFun p) (J t (u.toFun p)) (J' 0 p (u.toFun p)) := by
      rw [h0]
      exact hJ p
    obtain ⟨Ω, hΩ⟩ := h.exists_isRealVolumeForm t
    simpa using hv.finrank_eq_of_isJoined hi h.isClosed_range
      (h.isSmoothFamily t).isAlmostComplexStructure (h.isTamed t) hΩ
      (fun p m => (hL 0 p m).trans (by simp [h.apply_eq])) h3
  have hw : IsMapFamily (fun z => J₀ (t + (y z).1)) i (ball 0 r) fun z p => (v z).toFun (θ z p) :=
    hv.isMapFamily hE hi' h.isClosed_range (J := fun c => J₀ (t + c.1)) (fun z _ =>
      (h.isSmoothFamily' _).comp univ_mem (by fun_prop)) (fun z _ p m => hL _ p m) fun z _ => hr _
  -- the curves near `u`
  have h00 := mem_ball_self (x := (0 : Fin d → ℝ)) hv.pos
  have h3 := hw.eventually_defects_eq_empty h00 (k := k) (by
    simpa only [show (fun p => (v 0).toFun (θ 0 p)) = u.toFun from hv.apply_zero.2.2] using hdef)
  have h4 := hv.eventually_hasVelocities_tests hw hk hdef hf.movesFreely
  obtain ⟨Q, hQ, h5⟩ : ∃ Q : Set u.carrier, (Nonempty u.carrier →
      ∃ p ∈ (𝓡∂ 2).interior u.carrier, p ∈ Q) ∧ ∀ᶠ z in 𝓝 (0 : Fin d → ℝ), ∀ p ∈ Q,
        HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z {p} := by
    rcases isEmpty_or_nonempty u.carrier with hu | hu
    · exact ⟨∅, fun h => (not_nonempty_iff.2 hu h).elim, by simp⟩
    · obtain ⟨p, hp, hpm⟩ := hf.exists_movesFreely hu
      refine ⟨{p}, fun _ => ⟨p, hp, rfl⟩, ?_⟩
      have hp' := (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hp
      simpa using hv.eventually_hasVelocities_of_movesFreely hi (K := {fun _ : Fin 1 => p})
        isCompact_singleton (B := ∅) (by simpa [injective_of_subsingleton]) (by simpa using hpm)
  obtain ⟨ρ, hρ, h6⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (h4.and h5))
  refine ⟨{
    t := t
    u := u
    l := l
    e := e
    m := m
    β := β
    strictMono := hβ
    d := d
    r := min ρ r
    y := y
    v := v
    θ := θ
    isChart := hv.of_le (lt_min hρ hv.pos) (min_le_right _ _)
    eq_finrank := hd
    isMapFamily := hw.mono isOpen_ball (ball_subset_ball (min_le_right _ _))
    defects_eq_empty := fun z hz => (h6 z (ball_subset_ball (min_le_left _ _) hz)).1
    hasVelocities := fun z hz => (h6 z (ball_subset_ball (min_le_left _ _) hz)).2.1
    exists_hasVelocities := fun hu => (hQ hu).imp fun p hp =>
      ⟨hp.1, fun z hz => (h6 z (ball_subset_ball (min_le_left _ _) hz)).2.2 p hp.2⟩ },
    rfl, rfl, rfl, rfl, fun _ => h.eventually_exists_isCurve hR ha he0 hv⟩

end BareCurves

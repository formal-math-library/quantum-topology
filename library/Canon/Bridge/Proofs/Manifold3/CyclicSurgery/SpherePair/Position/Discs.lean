import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.Transverse

/-!
# A sphere moved to meet a tube in meridian discs

Any smoothly collared sphere is moved by a homeomorphism of the ambient 3-manifold onto one that
meets a thin tube exactly in meridian discs.  The argument of
`Canon.exists_sphere_meeting_tube_in_discs` is recorded with the homeomorphism, so that every
topological property of the complement is kept.

## Main results

* `Canon.SpherePair.exists_collar_meeting_tube_in_discs`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace Canon.SpherePair

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {σ : Circle × ℂ → M}

/-- A sphere with a smooth collar is carried by a homeomorphism of the space to one with a smooth
collar that meets a thin tube about a circle exactly in the discs over finitely many points of the
circle. -/
theorem exists_collar_meeting_tube_in_discs (hσ : IsOpenEmbedding σ)
    (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) :
    ∃ (c' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) (Z : Finset Circle) (ε : ℝ),
      IsOpenEmbedding c' ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c' ∧
      (∃ Ψ : M ≃ₜ M, range (fun u => c' (u, 0)) = Ψ '' range fun u => c (u, 0)) ∧ 0 < ε ∧
      ∀ z w, ‖w‖ < ε → (σ (z, w) ∈ range (fun u => c' (u, 0)) ↔ z ∈ Z) := by
  classical
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hcore : Continuous fun z : Circle => σ (z, 0) := hσ.continuous.comp (by fun_prop)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  -- a regular level of the height along the core
  set G : ℝ → ℝ := fun s => (invFun c (σ (Circle.exp s, 0))).2
  set U₀ := (fun s => σ (Circle.exp s, 0)) ⁻¹' range c
  have hht : ∀ t₀ : ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (invFun c x).2 - t₀) (range c) := by
    rintro t₀ _ ⟨q, rfl⟩
    refine ((hcd q).contMDiffAt_comp_iff_o.1 ?_).contMDiffWithinAt
    exact ((contMDiffAt_snd (I := 𝓡 2) (J := 𝓘(ℝ))).sub
      (contMDiffAt_const (c := t₀))).congr_of_eventuallyEq
      (.of_forall fun p => by simp [leftInverse_invFun hc.injective p])
  have hG : ∀ s ∈ U₀, DifferentiableAt ℝ G s := fun s hs => by
    have h1 := ((hht 0).contMDiffAt (hc.isOpen_range.mem_nhds hs)).comp s
      ((hσd.contMDiff.comp (contMDiff_circleExp.prodMk contMDiff_const)) s)
    simpa [G, Function.comp_def] using
      (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ s ∈ U₀, G s = t₀ → deriv G s ≠ 0 := by
    by_contra! hne
    have hnull := volume_iUnion_critical_eq_zero (ι := Unit) (f := fun _ => G) (s := fun _ => U₀)
      fun _ => hG
    have hu : G '' {s | s ∈ U₀ ∧ deriv G s = 0} = univ := eq_univ_of_forall fun t =>
      let ⟨s, hs, hst, hs0⟩ := hne t; ⟨s, ⟨hs, hs0⟩, hst⟩
    rw [iUnion_const, hu, Real.volume_univ] at hnull
    exact ENNReal.top_ne_zero hnull
  set c₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun p => c (p.1, p.2 + t₀)
  let τ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    ⟨Equiv.addRight t₀, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  have hc₁ : IsOpenEmbedding c₁ :=
    hc.comp ((Homeomorph.refl _).prodCongr τ.toHomeomorph).isOpenEmbedding
  have hc₁d : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c₁ := fun p =>
    ((Diffeomorph.refl (𝓡 2) _ ∞).prodCongr τ).isLocalDiffeomorph p |>.comp _ _ (hcd _)
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_collar_level hc t₀
  set Q := range fun u => c₁ (u, 0)
  have hQ : IsClosed Q :=
    (isCompact_range (hc₁.continuous.comp (Continuous.prodMk_left (0 : ℝ)))).isClosed
  set h : M → ℝ := fun x => (invFun c x).2 - t₀
  have hQh : ∀ x, x ∈ Q ↔ x ∈ range c ∧ h x = 0 := fun x => by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨_, rfl⟩, by simp [h, c₁, leftInverse_invFun hc.injective (u, t₀)]⟩
    · rintro ⟨⟨⟨u, t⟩, rfl⟩, hx⟩
      refine ⟨u, ?_⟩
      simp only [h, leftInverse_invFun hc.injective (u, t), sub_eq_zero] at hx
      simp [c₁, hx]
  -- the crossings are isolated, so finitely many
  set Z₀ : Set Circle := {z | σ (z, 0) ∈ Q}
  have hreg : ∀ z ∈ Z₀, deriv (fun t => h (σ (z * Circle.exp t, 0))) 0 ≠ 0 := fun z hz => by
    obtain ⟨hz1, hz2⟩ := (hQh _).1 hz
    have hd : deriv G (Complex.arg (z : ℂ)) ≠ 0 :=
      ht₀ _ (by simpa [U₀, Circle.exp_arg] using hz1)
        (by simpa [G, Circle.exp_arg, h, sub_eq_zero] using hz2)
    rw [show (fun t => h (σ (z * Circle.exp t, 0))) =
        fun t => G (Complex.arg (z : ℂ) + t) - t₀ from funext fun t => by
      simp [G, h, Circle.exp_add, Circle.exp_arg]]
    rw [deriv_sub_const, deriv_comp_const_add]
    simpa using hd
  have hiso : ∀ z ∈ Z₀, ∀ᶠ z' in 𝓝 z, z' ∈ Z₀ → z' = z := fun z hz => by
    have hd := (differentiableAt_of_deriv_ne_zero (hreg z hz)).hasDerivAt.eventually_ne
      (c := 0) (hreg z hz)
    have hex := TQFT.isLocalDiffeomorph_circleExp.isLocalHomeomorph.map_nhds_eq
      (Complex.arg (z : ℂ))
    rw [Circle.exp_arg] at hex
    rw [← hex, eventually_map]
    have hsub : Tendsto (fun s => s - Complex.arg (z : ℂ)) (𝓝 (Complex.arg (z : ℂ))) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [hsub.eventually (eventually_nhdsWithin_iff.1 hd)] with s hs hsZ
    by_contra hne
    refine hs (show s - Complex.arg (z : ℂ) ≠ 0 from fun h0 => hne ?_) ?_
    · rw [sub_eq_zero.1 h0, Circle.exp_arg]
    · have : z * Circle.exp (s - Complex.arg (z : ℂ)) = Circle.exp s := by
        conv_rhs => rw [show s = Complex.arg (z : ℂ) + (s - Complex.arg (z : ℂ)) by ring,
          Circle.exp_add, Circle.exp_arg]
      simpa [this] using ((hQh _).1 hsZ).2
  have hZf : Z₀.Finite := by
    obtain ⟨t, -, hsub⟩ := (hQ.preimage hcore).isCompact.elim_nhds_subcover
      (fun z => {z' | z' ∈ Z₀ → z' = z}) hiso
    refine t.finite_toSet.subset fun z hz => ?_
    obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (hsub hz)
    exact (hxz hz) ▸ hx
  set Z := hZf.toFinset
  have hZ : ∀ z, z ∈ Z ↔ σ (z, 0) ∈ Q := fun z => hZf.mem_toFinset
  -- disjoint neighbourhoods of the crossings
  obtain ⟨V, hV, hVd⟩ := (hZf.image fun z => σ (z, (0 : ℂ))).t2_separation
  set U : Circle → Set M := fun z => V (σ (z, 0)) ∩ range c
  have hU : ∀ z, IsOpen (U z) := fun z => (hV _).2.inter hc.isOpen_range
  have hzU : ∀ z ∈ Z, σ (z, 0) ∈ U z := fun z hz =>
    ⟨(hV _).1, ((hQh _).1 ((hZ z).1 hz)).1⟩
  have hUd : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (U z) (U z') := fun z hz z' hz' hne =>
    (hVd (mem_image_of_mem _ (hZf.mem_toFinset.1 hz)) (mem_image_of_mem _ (hZf.mem_toFinset.1 hz'))
      fun he => hne
        (congrArg Prod.fst (hσ.injective he) :)).mono inter_subset_left inter_subset_left
  -- straighten one crossing after another
  have hall : ∀ S ⊆ Z, ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ x, (∀ z ∈ S, x ∉ U z) → Φ x = x) ∧
      (∀ z ∈ Z, Φ (σ (z, 0)) = σ (z, 0)) ∧ (∀ z, ∃ z', Φ.symm (σ (z, 0)) = σ (z', 0)) ∧
      ∀ z ∈ S, ∀ᶠ q in 𝓝 (z, (0 : ℂ)), (h (Φ.symm (σ q)) = 0 ↔ q.1 = z) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl (𝓡 3) M ∞, fun _ _ => rfl, fun _ _ => rfl, fun z => ⟨z, rfl⟩,
        by simp⟩
    | @insert a S haS ih =>
      obtain ⟨haZ, hSZ⟩ := Finset.insert_subset_iff.1 hS
      obtain ⟨Φ, hout, hfix, hsymm, hgood⟩ := ih hSZ
      obtain ⟨Φa, houta, hfixa, hsymma, hgooda⟩ := exists_diffeomorph_straighten_crossing hσd
        hσ.injective (hU a) (hzU a haZ) (h := h) ((hht t₀).mono inter_subset_right)
        ((hQh _).1 ((hZ a).1 haZ)).2 (hreg a (hZf.mem_toFinset.1 haZ))
      refine ⟨Φ.trans Φa, fun x hx => ?_, fun z hz => ?_, fun z => ?_, fun z hz => ?_⟩
      · show Φa (Φ x) = x
        rw [hout x fun z hz => hx z (Finset.mem_insert_of_mem hz),
          houta x (hx a (Finset.mem_insert_self a S))]
      · show Φa (Φ (σ (z, 0))) = σ (z, 0)
        rw [hfix z hz]
        rcases eq_or_ne z a with rfl | hne
        · exact hfixa
        · exact houta _ (disjoint_left.1 (hUd z hz a haZ hne) (hzU z hz))
      · obtain ⟨z₁, hz₁⟩ := hsymma z
        obtain ⟨z₂, hz₂⟩ := hsymm z₁
        exact ⟨z₂, by show Φ.symm (Φa.symm _) = _; rw [hz₁, hz₂]⟩
      · show ∀ᶠ q in 𝓝 (z, (0 : ℂ)), (h (Φ.symm (Φa.symm (σ q))) = 0 ↔ q.1 = z)
        rcases Finset.mem_insert.1 hz with rfl | hzS
        · have hT : Tendsto (fun q => Φa.symm (σ q)) (𝓝 (z, (0 : ℂ))) (𝓝 (σ (z, 0))) :=
            (Φa.symm.continuous.comp hσ.continuous).tendsto' _ _
              (by show Φa.symm (σ (z, 0)) = _; conv_lhs => rw [← hfixa, Φa.symm_apply_apply])
          filter_upwards [hgooda, hT.eventually ((hU z).mem_nhds (hzU z haZ))] with q hq hqU
          have hfix' : Φ (Φa.symm (σ q)) = Φa.symm (σ q) := hout _ fun z' hz' =>
            disjoint_left.1 (hUd z haZ z' (hSZ hz') fun he => haS (he ▸ hz')) hqU
          rwa [show Φ.symm (Φa.symm (σ q)) = Φa.symm (σ q) by
            conv_lhs => rw [← hfix', Φ.symm_apply_apply]]
        · filter_upwards [hgood z hzS, hσ.continuous.continuousAt.eventually_mem
            ((hU z).mem_nhds (hzU z (hSZ hzS)))] with q hq hqU
          have hfix' : Φa (σ q) = σ q := houta _
            (disjoint_left.1 (hUd z (hSZ hzS) a haZ fun he => haS (he ▸ hzS)) hqU)
          rwa [show Φa.symm (σ q) = σ q by conv_lhs => rw [← hfix', Φa.symm_apply_apply]]
  obtain ⟨Φ, -, hfix, hsymm, hgood⟩ := hall Z Finset.Subset.rfl
  set c' := Φ ∘ c₁
  have hQ' : range (fun u => c' (u, 0)) = Φ.toHomeomorph '' Q := by rw [← range_comp]; rfl
  have hmem : ∀ x, x ∈ range (fun u => c' (u, 0)) ↔ Φ.symm x ∈ Q := fun x => by
    rw [hQ', Homeomorph.image_eq_preimage_symm]; rfl
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ (univ : Set Circle),
      (σ (z, w) ∈ range (fun u => c' (u, 0)) ↔ z ∈ Z) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z₀ _ => ?_
    simp only [hmem]
    have hT : Tendsto (fun q : ℂ × Circle => (q.2, q.1)) (𝓝 (0, z₀)) (𝓝 (z₀, 0)) :=
      continuous_swap.tendsto' _ _ rfl
    have h2 : ∀ᶠ q : ℂ × Circle in 𝓝 (0, z₀), q.2 ∉ (Z.erase z₀ : Set Circle) :=
      ((Z.erase z₀).finite_toSet.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (Finset.notMem_erase z₀ Z)
    by_cases hz : z₀ ∈ Z
    · have hc0 : Φ.symm (σ (z₀, 0)) ∈ range c := by
        conv in Φ.symm _ => rw [← hfix z₀ hz, Φ.symm_apply_apply]
        exact (hzU z₀ hz).2
      filter_upwards [hT.eventually (hgood z₀ hz),
        hT.eventually ((Φ.symm.continuous.comp hσ.continuous).continuousAt.eventually_mem
          (hc.isOpen_range.mem_nhds hc0)), h2] with q hq hqc hq2
      rw [hQh]
      refine ⟨fun h1 => by rwa [hq.1 h1.2], fun h1 => ⟨hqc, hq.2 ?_⟩⟩
      exact by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h1⟩)
    · have hnQ : Φ.symm (σ (z₀, 0)) ∉ Q := fun hQ0 => by
        obtain ⟨z', hz'⟩ := hsymm z₀
        have hz'Z : z' ∈ Z := (hZ z').2 (hz' ▸ hQ0)
        have := congrArg Φ hz'
        rw [Φ.apply_symm_apply, hfix z' hz'Z] at this
        exact hz ((show z₀ = z' from congrArg Prod.fst (hσ.injective this)) ▸ hz'Z)
      filter_upwards
        [hT.eventually ((Φ.symm.continuous.comp hσ.continuous).continuousAt.eventually_mem
          (hQ.isOpen_compl.mem_nhds hnQ)), h2] with q hq hq2
      refine iff_of_false hq fun h1 => hz ?_
      rwa [show q.2 = z₀ from by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h1⟩)] at h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c', Z, ε, Φ.toHomeomorph.isOpenEmbedding.comp hc₁,
    fun p => (hc₁d p).comp _ _ (Φ.isLocalDiffeomorph _), ⟨Ψ.symm.trans Φ.toHomeomorph, ?_⟩, hε,
    fun z w hw => hball (by rwa [dist_zero_right]) z (mem_univ z)⟩
  rw [hQ', show Q = range fun u => c₁ (u, 0) from rfl, ← range_comp, ← range_comp]
  exact congrArg range (funext fun u => by simp [c₁, ← hΨ])

end Canon.SpherePair

end

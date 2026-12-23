/-
Near a rigid curve with a node all other solutions are clean.
-/
import Canon.Lemmas.BareCurves.Freezing.NodeFirst

/-!
# Rigid nodes are isolated

If a curve with a node is rigid for the linearised equation, then all other solutions near it are
clean, for structures that depend on the time and on the curve through the largest values of
finitely many functions.

## Main result

* `BareCurves.IsNodeRigidFor.eventually_isIsomorphic`
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {w : X → F}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {u : BareMap (range i)}
  {J' : P → EndoField E X} {m : ℕ} {f : Fin m → X → ℝ} {q : Fin m → u.carrier}
  {B : ℝ × (Fin m → ℝ) →L[ℝ] P} {e : P}

/-- **Rigid nodes are isolated**: all other solutions near them are clean, uniformly in the
structure. -/
theorem IsNodeRigidFor.eventually_isIsomorphic
    (h : IsNodeRigidFor i J' e u.toFun fun τ ξ => B (τ, peakDeriv u.toFun f q ξ))
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hr : ∀ e m v v', threefoldDeriv (E := E) i m v =
      structureAt (J' e) (i m) (threefoldDeriv i m v') → v = 0)
    (hu : ∀ p, Injective (curveDeriv (E := E) u.toFun p)) {η : u.carrier → E}
    (hη : IsMovingNode i u.toFun η) (hJ' : IsSmoothFamily J' e) (hσ' : σ.IsTamed (J' e))
    (hue : u.IsHolomorphic fun _ => J' e) (hq : IsPeak (E := E) u.toFun f q)
    (Q : Finset u.carrier) :
    ∀ᶠ x in 𝓝 (e, B) ×ˢ (𝓝 0 ×ˢ nearly σ J u Q), u.IsHolomorphic (fun _ => J' x.1.1) →
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.2.1.carrier →
        x.2.2.1.IsHolomorphic (fun _ =>
          J' (x.1.1 + x.1.2 (x.2.1, peakChange f u x.2.2.1))) →
            IsClean E x.2.2.1 ∨ x.2.1 = 0 ∧ u.IsIsomorphic x.2.2.1 := by
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  obtain ⟨N, R, d, r, y, v, θ, hR, -, hch⟩ := exists_isChart_movedField hi hc hJ' hσ' hue
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)) (fun p =>
      ((𝓡∂ 2).dense_interior (M := u.carrier)).inter_open_nonempty _ isOpen_connectedComponent
        ⟨p, mem_connectedComponent⟩) fun p hp q hq => hη.eq_of_mem_interior hp hq
  have hJe : IsAlmostComplexStructure (J' e) := hJ'.isAlmostComplexStructure
  let J₁ (x : P × (Fin N → ℝ)) : EndoField E X := movedField R (J' (e + x.1)) x.2
  have hJ₁ (x : P) : J₁ (x, 0) = J' (e + x) := movedField_zero _ _
  have hb : IsBorderedCurve (J₁ 0) i u.toFun := by
    rw [← Prod.mk_zero_zero, hJ₁, add_zero]
    exact isBorderedCurve_of_isHolomorphic hi hJe hσ' hue hu
  have h0 := mem_ball_self (x := (0 : Fin d → ℝ)) hch.pos
  obtain ⟨hy0, hθ, hvu⟩ := hch.apply_zero
  have hW0 : (fun p => (v 0).toFun (θ 0 p)) = u.toFun := hvu
  have hun : (nodes i u.toFun).Nonempty := by
    obtain ⟨p, -, q, -, -, -, hn, -⟩ | ⟨p, -, hn, -⟩ := hη <;> rw [hn]
    exacts [⟨p, .inl rfl⟩, ⟨p, rfl⟩]
  have p₀ := hun.some
  have hmap := hch.isMapFamily hb.finrank_eq hb.isSmoothEmbedding hc
    (fun z hz => (hch.isSheetFamily z hz).1 p₀) (fun _ _ _ _ => rfl) fun z _ m v v' hvv => by
      obtain ⟨C, -, hC, hRC⟩ := hR.exists_support
      refine hr (e + (y z).1) m v v' (hvv.trans ?_)
      have h1 : J₁ (y z) (i m) = J' (e + (y z).1) (i m) := movedField_eq fun j =>
        .inr (hRC j _ fun h => disjoint_left.1 hC h (mem_range_self m))
      exact congrArg (fun A : E →L[ℝ] E => A (threefoldDeriv i m v')) h1
  obtain ⟨A₁, _, _, _, G, G', hG1, hG0, hGn, hG'⟩ := hmap.exists_nodeGauge h0 (by rwa [hW0])
    (hW0.symm ▸ hη)
  obtain ⟨A, hA, hA'⟩ := hch.exists_hasStrictFDerivAt hq
  -- the derivative of the equations on the chart is injective
  have key (τ : ℝ) (a : Fin d → ℝ) (b : A₁) (ha : fderiv ℝ y 0 a = (B (τ, A a), 0))
      (hab : G' (a, b) = 0) : τ = 0 ∧ a = 0 ∧ b = 0 := by
    obtain ⟨h1, h2⟩ := hch.velocity_mem hb a
    obtain ⟨hn, hb0⟩ := hG' a b hab
    rw [hW0] at hn
    obtain ⟨rfl, h3⟩ := h _ h1 τ hn fun p b => by
      have hg : HasFDerivAt (fun e' => (e' - e, (0 : Fin N → ℝ)))
          ((ContinuousLinearMap.id ℝ P).prod 0) e :=
        ((hasFDerivAt_id e).sub_const e).prodMk (hasFDerivAt_const _ e)
      have h4 := sheetEquation_comp (u := u.toFun) (J' := fun x _ => J₁ x) hg.differentiableAt
        (fun p => by
          have h5 := (hch.isSheetFamily 0 h0).1 p
          rwa [hy0, ← Prod.mk_zero_zero, ← sub_self e] at h5) (B (τ, A a))
          (familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a) p b
      simp only [hJ₁, add_sub_cancel, hg.fderiv, sub_self] at h4
      beta_reduce
      rw [← hA', h4]
      have h5 := h2 p b
      rw [ha] at h5
      exact h5
    have h4 : A a = 0 := (hA' a).trans (hq.peakDeriv_eq_zero hue.1 h3)
    rw [h4, Prod.mk_zero_zero, map_zero] at ha
    have h5 (p) : familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 0 p = 0 :=
      map_zero (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) 0)
    have h6 : a = 0 := (hch.existsUnique_velocity hb _ h1 h2).unique ⟨rfl, fun p => ⟨0, by simp⟩⟩
      ⟨by rw [map_zero, ha]; rfl, fun p => by rw [h5, sub_zero]; exact h3 p⟩
    exact ⟨rfl, h6, hb0 h6⟩
  let W := (ℝ × (Fin m → ℝ) →L[ℝ] P) × ℝ × (Fin d → ℝ) × A₁
  let Φ (x : W) : (ℝ × (Fin m → ℝ) →L[ℝ] P) × (P × (Fin N → ℝ)) × E :=
    (x.1, y x.2.2.1 - (x.1 (x.2.1, peakChange f u (v x.2.2.1)), 0), G x.2.2)
  obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 ((B, 0) : W), InjOn Φ U := by
    have hy : HasStrictFDerivAt y (fderiv ℝ y 0) 0 :=
      (hch.contDiffOn.contDiffAt (ball_mem_nhds _ hch.pos)).hasStrictFDerivAt (by simp)
    let pτ : W →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)
    let pa : W →L[ℝ] (Fin d → ℝ) × A₁ := (ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)
    let pz : W →L[ℝ] Fin d → ℝ := (ContinuousLinearMap.fst ℝ _ _).comp pa
    have h1 : HasStrictFDerivAt (fun x : W => y x.2.2.1) ((fderiv ℝ y 0).comp pz) (B, 0) :=
      HasStrictFDerivAt.comp (g := y) (f := pz) _ hy pz.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun x : W => peakChange f u (v x.2.2.1)) (A.comp pz) (B, 0) :=
      HasStrictFDerivAt.comp (g := fun z => peakChange f u (v z)) (f := pz) _ hA
        pz.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt (fun x : W => G x.2.2) (G'.comp pa) (B, 0) :=
      HasStrictFDerivAt.comp (g := G) (f := pa) _ hG1 pa.hasStrictFDerivAt
    have h4 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((B, 0) : W))).prodMk ((h1.sub
      ((hasStrictFDerivAt_fst.clm_apply (pτ.hasStrictFDerivAt.prodMk h2)).prodMk
        (hasStrictFDerivAt_const (0 : Fin N → ℝ) _))).prodMk h3)
    refine h4.exists_nhds_injOn ((injective_iff_map_eq_zero _).2 fun ⟨b, τ, a, c⟩ hba => ?_)
    obtain rfl : b = 0 := congrArg Prod.fst hba
    have h5 : fderiv ℝ y 0 a - (B (τ, A a), 0) = 0 := by
      simpa [pτ, pz, pa] using congrArg (fun x => x.2.1) hba
    obtain ⟨rfl, rfl, rfl⟩ := key τ a c (sub_eq_zero.1 h5) (congrArg (fun x => x.2.2) hba)
    rfl
  obtain ⟨U₁, hU₁, U', hU', hUU'⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨U₂, hU₂, U'', hU'', hUU''⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨U₃, hU₃, U₄, hU₄, hUU₄⟩ := mem_nhds_prod_iff.1 hU''
  have hO := inter_mem hU₃ (hGn U₄ hU₄)
  have hpu : peakChange f u u = 0 := funext fun j => sub_self _
  have hn {v' : BareMap (range i)} (hv : (nodes i v'.toFun).Nonempty) {z}
      (h : (v z).IsIsomorphic v') : (nodes i fun p => (v z).toFun (θ z p)).Nonempty := by
    obtain ⟨e, -, he⟩ := h
    have h1 : (nodes i (v z).toFun).Nonempty := by
      rw [← he, nodes_comp]
      exact hv.preimage e.surjective
    rw [show (fun p => (v z).toFun (θ z p)) = (v z).toFun ∘ θ z from rfl, nodes_comp]
    exact h1.preimage (θ z).surjective
  let Y (x : (P × (ℝ × (Fin m → ℝ) →L[ℝ] P)) × ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) :
      P × (Fin N → ℝ) := (x.1.1 + x.1.2 (x.2.1, peakChange f u x.2.2.1) - e, 0)
  have hY : Tendsto (fun x => (Y x, x.2.2)) (𝓝 (e, B) ×ˢ (𝓝 0 ×ˢ nearly σ J u Q))
      (𝓝 0 ×ˢ nearly σ J u Q) := by
    refine Tendsto.prodMk ?_ (tendsto_snd.comp tendsto_snd)
    have h1 : Continuous fun x : (P × (ℝ × (Fin m → ℝ) →L[ℝ] P)) × ℝ × (Fin m → ℝ) =>
      (x.1.1 + x.1.2 x.2 - e, (0 : Fin N → ℝ)) := by fun_prop
    have h2 := (tendsto_peakChange (fun j => (hq.contMDiff j).continuous) u u Q).mono_left
      (inf_le_left : nearly σ J u Q ≤ _)
    rw [hpu] at h2
    exact (h1.tendsto' ((e, B), 0) 0 (by simp)).comp (tendsto_fst.prodMk_nhds
      ((tendsto_fst.prodMk_nhds (h2.comp tendsto_snd)).comp tendsto_snd))
  have h1 : Tendsto (fun x : P × (ℝ × (Fin m → ℝ) →L[ℝ] P) => (x.1 - e, (0 : Fin N → ℝ)))
      (𝓝 (e, B)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hY.eventually (hch.eventually_exists_eq hw hJ hσ hi hc
      (inter_mem (hch.eventually_isClean hmap hu) hO)), prod_mem_prod
    (inter_mem (h1.eventually (hch.eventually_exists_isIsomorphic hO))
      (continuousAt_snd.preimage_mem_nhds hU₁)) (prod_mem_prod hU₂ univ_mem)]
    with x hx ⟨⟨hx₁, hx₂⟩, hx₃, _⟩ hux hχ hxJ
  obtain ⟨z, ⟨hzc, hz, hz'⟩, hyz, hvz⟩ := hx hχ (by
    show x.2.2.1.IsHolomorphic fun _ => J₁ (Y x)
    rwa [hJ₁, add_sub_cancel])
  obtain hxn | hxn := (nodes i x.2.2.1.toFun).eq_empty_or_nonempty
  · exact .inl (hzc _ hvz hxn)
  obtain ⟨z', ⟨hz₀, hz₀'⟩, hyz₀, hvz₀⟩ := hx₁ (by
    show u.IsHolomorphic fun _ => J₁ (x.1.1 - e, 0)
    rwa [hJ₁, add_sub_cancel])
  obtain ⟨b, hb, hGb⟩ := hz' (hn hxn hvz)
  obtain ⟨b', hb', hGb'⟩ := hz₀' (hn hun hvz₀.symm)
  replace hx₂ : x.1.2 ∈ U₁ := hx₂
  have h2 : ((x.1.2, x.2.1, z, b) : W) = (x.1.2, 0, z', b') :=
    hUi (hUU' ⟨hx₂, hUU'' ⟨hx₃, hUU₄ ⟨hz, hb⟩⟩⟩)
      (hUU' ⟨hx₂, hUU'' ⟨mem_of_mem_nhds hU₂, hUU₄ ⟨hz₀, hb'⟩⟩⟩) (by
        simp only [Φ, hyz, hyz₀, hGb, hGb', Y, peakChange_eq_of_isIsomorphic hvz,
          ← peakChange_eq_of_isIsomorphic hvz₀, hpu, Prod.mk_zero_zero, map_zero, sub_zero,
          Prod.mk_sub_mk]
        rw [add_sub_right_comm, add_sub_cancel_right])
  obtain rfl : z = z' := congrArg (fun x : W => x.2.2.1) h2
  exact .inr ⟨congrArg (fun x : W => x.2.1) h2, hvz₀.trans hvz⟩

end BareCurves

/-
Equations whose parameter is a function of the curve, near a curve with a node.
-/
import Canon.Lemmas.BareCurves.Exact.CleanPosition
import Canon.Lemmas.BareCurves.Freezing.First
import Canon.Lemmas.BareCurves.Freezing.RigidCurves
import Canon.Lemmas.BareCurves.Freezing.RigidNodes
import Canon.Lemmas.BareCurves.Position.Compact
import Canon.Lemmas.BareCurves.Position.Diffeomorph
import Canon.Lemmas.BareCurves.Position.NodeFunctional
import Canon.Lemmas.BareCurves.Position.NodeGauge
import Canon.Lemmas.BareCurves.Value.Regular

/-!
# From continuous to differentiable parameters at a node

The almost complex structure of an equation may depend on the time and on a continuous function of
the curve.  Near a transverse curve with a node this function is joined with a linear function of
the time and of finitely many largest values.  On the way all other solutions near the curve are
clean.

## Main results

* `BareCurves.IsChart.eventually_isClean`: curves without a node near an immersed one are clean.
* `BareCurves.IsChart.exists_isNodeRigidFor`: **the path of functions**.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {u : BareMap (range i)} {d : ℕ} {r : ℝ}
  {v : (Fin d → ℝ) → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- **Curves without a node are clean** near an immersed curve. -/
theorem IsChart.eventually_isClean {J' : P → u.carrier → EndoField E X} {y : (Fin d → ℝ) → P}
    (h : IsChart i u J' r y v θ) {J₁ : (Fin d → ℝ) → EndoField E X}
    (hw : IsMapFamily J₁ i (ball 0 r) fun z p => (v z).toFun (θ z p))
    (hu : ∀ p, Injective (curveDeriv (E := E) u.toFun p)) :
    ∀ᶠ z in 𝓝 0, ∀ u', (v z).IsIsomorphic u' → nodes i u'.toFun = ∅ → IsClean E u' := by
  have hk : ∀ k < 2, defects (E := E) i (fun p => (v 0).toFun (θ 0 p)) k = ∅ := by
    rw [show (fun p => (v 0).toFun (θ 0 p)) = u.toFun from h.apply_zero.2.2]
    have h1 (p) : curveDeriv (E := E) u.toFun p ≠ 0 := fun h1 => by
      have h2 := hu p (a₁ := EuclideanSpace.single 0 1) (a₂ := 0) (by simp [h1])
      simp at h2
    intro k hk
    interval_cases k
    · exact eq_empty_of_forall_notMem fun Q ⟨p, _, _, hp⟩ => h1 p hp
    · exact eq_empty_of_forall_notMem fun Q ⟨p, _, hp⟩ => h1 p hp
  filter_upwards [hw.eventually_defects_eq_empty (mem_ball_self h.pos) hk,
    ball_mem_nhds 0 h.pos] with z hz hz0 u' huu hn
  refine IsClean.of_isIsomorphic (isClean_of_nodes_eq_empty (fun p x =>
    ((h.isSheetFamily z hz0).1 ((θ z).symm p)).isAlmostComplexStructure.comp_self x)
    (h.isHolomorphic z hz0) ((defects_comp_eq_empty_iff (θ z)).1 (hz 1 one_lt_two)) ?_) huu.symm
  obtain ⟨e, -, he⟩ := huu
  rw [← he, nodes_comp, hn, preimage_empty]

variable [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ P] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V} {J' : ℝ × P → EndoField E X} {y : (Fin d → ℝ) → ℝ × P}

/-- **From continuous to differentiable parameters**, for a curve `u` with a node.  The parameter of
the equation is the time and a continuous function `κ` of the curve, and the equation is transverse
along the curves with a node in the chart of `u`.  Then `κ` is joined with a linear function of the
time and of finitely many largest values.  All the way the solutions near `u` are clean, but for
`u` itself, and in the end `u` is rigid among the curves with a node. -/
theorem IsChart.exists_isNodeRigidFor (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hr : ∀ e m v v', threefoldDeriv (E := E) i m v =
      structureAt (J' e) (i m) (threefoldDeriv i m v') → v = 0)
    (hu : ∀ p, Injective (curveDeriv (E := E) u.toFun p)) (hσ' : σ.IsTamed (J' 0))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm (J' 0) i Ω)
    {κ : ℝ → BareMap (range i) → P} (hκ0 : κ 0 (v 0) = 0)
    (hκ : ∀ Q, Tendsto (fun q => κ q.1 q.2.1) (𝓝 0 ×ˢ nearly σ J u Q) (𝓝 0))
    (hκ' : ∀ Q, ∀ᶠ q in 𝓝 (0 : ℝ × P) ×ˢ nearly σ J u Q, q.2.1.IsHolomorphic (fun _ => J' q.1) →
      ∀ v : BareMap (range i), v.IsIsomorphic q.2.1 → κ q.1.1 v = κ q.1.1 q.2.1)
    {A : (Fin d → ℝ) →L[ℝ] P} (hA : HasFDerivWithinAt (fun z => (y z).2 - κ (y z).1 (v z)) A
      {z | (nodes i (v z).toFun).Nonempty} 0)
    (hG : ∀ a ≠ 0, A a = 0 →
      IsMovingNode i u.toFun (familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a))
    (hv : ∃ p, ∀ x : E, ∃ a, x - familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∈
      range (curveDeriv (E := E) u.toFun p)) :
    (∃ η ∈ bundleSections i u.toFun fun _ => .id ℝ E, IsMovingNode i u.toFun η) ∧
    ∃ (m : ℕ) (f : Fin m → X → ℝ) (q : Fin m → u.carrier)
      (B : ℝ → (P →L[ℝ] P) × (ℝ × (Fin m → ℝ) →L[ℝ] P)), IsPeak (E := E) u.toFun f q ∧
      Continuous B ∧ B 0 = (.id ℝ P, 0) ∧ (B 1).1 = 0 ∧
      IsNodeRigidFor i J' 0 u.toFun (fun τ ξ => (τ, (B 1).2 (τ, peakDeriv u.toFun f q ξ))) ∧
      ∀ x Q, ∀ᶠ q in 𝓝 x ×ˢ (𝓝 0 ×ˢ nearly σ J u Q),
        eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.2.1.carrier →
          q.2.2.1.IsHolomorphic (fun _ => J' (q.2.1,
            (B q.1).1 (κ q.2.1 q.2.2.1) + (B q.1).2 (q.2.1, peakChange f u q.2.2.1))) →
              IsClean E q.2.2.1 ∨ q.2.1 = 0 ∧ u.IsIsomorphic q.2.2.1 := by
  obtain ⟨p₀, hp₀⟩ := hv
  have h0 := mem_ball_self (x := (0 : Fin d → ℝ)) h.pos
  obtain ⟨hy0, hθ, hvu⟩ := h.apply_zero
  have huv : u.IsIsomorphic (v 0) := ⟨θ 0, hθ, hvu⟩
  -- `u` is a curve for `J' 0`
  have hJs (z) (hz : z ∈ ball 0 r) : IsSmoothFamily J' (y z) := (h.isSheetFamily z hz).1 p₀
  have hJ0 : IsAlmostComplexStructure (J' 0) := hy0 ▸ (hJs 0 h0).isAlmostComplexStructure
  have hub : IsBorderedCurve (J' 0) i u.toFun := isBorderedCurve_of_isHolomorphic hi hJ0 hσ'
    ((hy0 ▸ h.isHolomorphic 0 h0).comp hθ hvu fun _ => hJ0.comp_self) hu
  have hvb : IsBorderedCurve (J' 0) i (v 0).toFun := by
    have h1 := hub.comp hθ.symm
    rwa [← hvu, show ((v 0).toFun ∘ θ 0) ∘ (θ 0).symm = (v 0).toFun from funext fun q => by simp]
      at h1
  have hd : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ P + 1 := by
    rw [h.finrank_eq h0 (J := J' 0) (by simp [hy0]) hvb (hΩ.isRealVolume hvb.contMDiff),
      Module.finrank_prod, Module.finrank_self, add_comm]
  -- the maps of the chart
  have hmap := h.isMapFamily hub.finrank_eq hub.isSmoothEmbedding hc hJs (fun _ _ _ _ => rfl)
    fun z _ => hr (y z)
  have hmap0 := hmap.const h0
  have hW0 : (fun p => (v 0).toFun (θ 0 p)) = u.toFun := hvu
  let D (p : u.carrier) : (Fin d → ℝ) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) 0
  have hD (a) : (fun p => D p a) ∈ bundleSections i u.toFun fun _ => .id ℝ E :=
    (h.velocity_mem hub a).1
  -- the fields that keep the node
  obtain ⟨a₀, ha₀, ha₀'⟩ : ∃ a ≠ 0, A a = 0 := by
    obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := A.toLinearMap) (by omega))
    exact ⟨a, ha', ha⟩
  have hη := hG a₀ ha₀ ha₀'
  rw [hW0] at hmap0
  obtain ⟨p₁, p₂, b₁, b₂, hb₁, hb₂, hfun⟩ := hη.exists_functional hmap0 (hD a₀).2.2
  let l : (Fin d → ℝ) →L[ℝ] ℝ := b₁.comp (D p₁) + b₂.comp (D p₂)
  have hl (a) : IsMovingNode i u.toFun (fun p => D p a) ↔ l a ≠ 0 := hfun _ (hD a).2.2
  let H := LinearMap.ker l.toLinearMap
  have hH : Module.finrank ℝ H = Module.finrank ℝ P := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := l.toLinearMap) fun h1 =>
      (hl a₀).1 hη (LinearMap.congr_fun h1 a₀)
    exact Nat.succ_injective (h1.trans hd)
  obtain ⟨A₁, _, _, _, G, G', hG1, hG0, hGn, hG'⟩ := hmap.exists_nodeGauge h0 (by rwa [hW0])
    (hW0.symm ▸ hη)
  -- the peaks
  obtain ⟨m, q, a, hq, ha, hqa⟩ := exists_forall_mem_range hub D fun a => (hD a).1
  choose f hf hfq hfa using fun j => exists_forall_lt hw hub.contMDiff (hq j) (hu _)
    (fun p hp => hη.eq_of_mem_interior (hq j) hp) (ha j)
  have hpeak : IsPeak (E := E) u.toFun f q := ⟨hf, hq, hfq⟩
  have hfu : peakChange f u u = 0 := funext fun j => sub_self _
  have hpd (η : u.carrier → E) (j) : peakDeriv u.toFun f q η j = a j (η (q j)) := hfa j _
  obtain ⟨M', hM', hMξ⟩ := h.exists_hasStrictFDerivAt hpeak
  have hM0 {b} (hb : M' b = 0) (p) : D p b ∈ range (curveDeriv (E := E) u.toFun p) :=
    hqa b (fun j => (hfa j _).symm.trans (congrFun ((hMξ b).symm.trans hb) j)) p
  have hM1 {b} (hb : M' b = 0) (hb' : fderiv ℝ y 0 b = 0) : b = 0 := by
    have h1 : (0 : u.carrier → E) ∈ bundleSections i u.toFun fun _ => .id ℝ E :=
      (sectionSpace hub _).zero_mem
    refine (h.existsUnique_velocity hub 0 h1 fun p b => ?_).unique
      ⟨hb', fun p => ?_⟩ ⟨map_zero _, fun p => ⟨0, ?_⟩⟩
    · rw [sheetEquation, map_zero, add_zero]
      exact linearisedEquation_mem_range hJ0 hub.isHolomorphic hub.injective h1.1
        (fun p => ⟨0, map_zero _⟩) p b
    · obtain ⟨e, he⟩ := hM0 hb p
      exact ⟨-e, by rw [map_neg, he, Pi.zero_apply, zero_sub]; rfl⟩
    · exact (map_zero _).trans ((sub_self 0).symm.trans (congrArg _ (map_zero (D p)).symm))
  -- the path
  let y₁ : (Fin d → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ P).comp (fderiv ℝ y 0)
  let y₂ : (Fin d → ℝ) →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ P).comp (fderiv ℝ y 0)
  obtain ⟨B, hB, hB0, hB1, hBi⟩ := exists_linearPath hH (y := y₂.comp H.subtypeL)
    (k := (y₂ - A).comp H.subtypeL) (m := (y₁.prod M').comp H.subtypeL)
    ((injective_iff_map_eq_zero _).2 fun b hb => by
      by_contra hb0
      refine (hl b.1).1 (hG b.1 (fun h => hb0 (Subtype.ext h)) ?_) b.2
      simpa using hb)
    (fun h1 => by
      have hla : l a₀ ≠ 0 := (hl a₀).1 hη
      have h2 : (⊤ : Submodule ℝ E) ≤ (curveDeriv (E := E) u.toFun p₀).range ⊔ ℝ ∙ D p₀ a₀ := by
        rintro x -
        obtain ⟨b, e, he⟩ := hp₀ x
        replace he : curveDeriv (E := E) u.toFun p₀ e = x - D p₀ b := he
        have h2 : l (b - (l b / l a₀) • a₀) = 0 := by simp [hla]
        have h3 : M' (b - (l b / l a₀) • a₀) = 0 :=
          (Prod.ext_iff.1 (DFunLike.congr_fun h1 (⟨_, h2⟩ : H))).2
        obtain ⟨e', he'⟩ := hM0 h3 p₀
        refine Submodule.mem_sup.2 ⟨_, ⟨e + e', rfl⟩, _,
          Submodule.smul_mem _ (l b / l a₀) (Submodule.mem_span_singleton_self _), ?_⟩
        show curveDeriv (E := E) u.toFun p₀ (e + e') + _ = x
        rw [map_add, he, he', map_sub, map_smul]
        abel
      have h3 := (Submodule.finrank_mono h2).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
      have h4 := LinearMap.finrank_range_le (curveDeriv (E := E) u.toFun p₀).toLinearMap
      have h5 := finrank_span_le_card (R := ℝ) {D p₀ a₀}
      rw [toFinset_singleton, Finset.card_singleton] at h5
      rw [finrank_top, hub.finrank_eq] at h3
      rw [finrank_euclideanSpace_fin] at h4
      omega)
    fun b hb hb' => Subtype.ext (hM1 (congrArg Prod.snd hb)
      (Prod.ext_iff.2 ⟨(Prod.ext_iff.1 hb).1, hb'⟩))
  refine ⟨⟨_, hD a₀, hη⟩, m, f, q, B, hpeak, hB, hB0, hB1, fun ξ hξ τ hξn hξe => ?_, fun x Q => ?_⟩
  · obtain ⟨b, ⟨hb, hb'⟩, -⟩ := h.existsUnique_velocity hub _ hξ hξe
    have h1 {c : E →L[ℝ] ℝ} {p} (hc : ∀ e, c (curveDeriv u.toFun p e) = 0) :
        c (ξ p) = c (D p b) := by
      obtain ⟨e, he⟩ := hb' p
      rw [← sub_eq_zero, ← map_sub]
      exact (congrArg c he.symm).trans (hc e)
    have h2 : peakDeriv u.toFun f q ξ = M' b :=
      (funext fun j => by rw [hpd, hpd]; exact h1 (ha j)).trans (hMξ b).symm
    have h3 : l b = 0 := by
      have h3 := not_not.1 (mt (hfun ξ hξ.2.2).2 hξn)
      rwa [h1 hb₁, h1 hb₂] at h3
    obtain rfl : b = 0 := congrArg Subtype.val ((injective_iff_map_eq_zero _).1 (hBi 1) ⟨b, h3⟩
      (by simp [hB1, y₁, y₂, hb, h2]))
    refine ⟨?_, fun p => Eq.mp (congrArg (· ∈ _) ?_) (hb' p)⟩
    · simpa using (congrArg Prod.fst hb).symm
    · exact (congrArg _ (map_zero (D p))).trans (sub_zero _)
  · let Γ (x : (Fin d → ℝ) × A₁) : ((ℝ × P) × P × (Fin m → ℝ)) × E :=
      ((y x.1, κ (y x.1).1 (v x.1), peakChange f u (v x.1)), G x)
    let Γ' : (Fin d → ℝ) × A₁ →L[ℝ] ((ℝ × P) × P × (Fin m → ℝ)) × E :=
      (((fderiv ℝ y 0).prod ((y₂ - A).prod M')).comp (ContinuousLinearMap.fst ℝ _ A₁)).prod G'
    let S : Set ((Fin d → ℝ) × A₁) := {x | (nodes i (v x.1).toFun).Nonempty}
    have hy' : HasFDerivAt y (fderiv ℝ y 0) 0 :=
      ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    have hΓ : HasFDerivWithinAt Γ Γ' S 0 := by
      have h1 : HasFDerivWithinAt (fun z => κ (y z).1 (v z)) (y₂ - A)
          {z | (nodes i (v z).toFun).Nonempty} 0 :=
        (hy'.snd.hasFDerivWithinAt.sub hA).congr_of_eventuallyEq
          (.of_forall fun z => (sub_sub_self _ _).symm) (sub_sub_self _ _).symm
      have h2 := (hy'.hasFDerivWithinAt.prodMk (h1.prodMk hM'.hasFDerivAt.hasFDerivWithinAt))
      exact (HasFDerivWithinAt.comp (f := Prod.fst) (0 : (Fin d → ℝ) × A₁) h2 hasFDerivWithinAt_fst
        fun x hx => hx).prodMk hG1.hasFDerivAt.hasFDerivWithinAt
    let C₀ (t : ℝ) : (ℝ × P) × P × (Fin m → ℝ) →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ P).comp
      (.fst ℝ _ _) - (B t).1.comp ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)) -
        (B t).2.comp (((ContinuousLinearMap.fst ℝ ℝ P).comp (.fst ℝ _ _)).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)))
    let C (t : ℝ) : ((ℝ × P) × P × (Fin m → ℝ)) × E →L[ℝ] P × E :=
      (ContinuousLinearMap.inl ℝ P E).comp ((C₀ t).comp (.fst ℝ _ _)) +
        (ContinuousLinearMap.inr ℝ P E).comp (.snd ℝ _ _)
    have hC : Continuous C := by fun_prop
    have hΓ0 : Γ 0 = 0 := by
      have h1 : peakChange f u (v 0) = 0 := (peakChange_eq_of_isIsomorphic huv).symm.trans hfu
      simp only [Γ, Prod.fst_zero, hy0, hκ0, h1, hG0]
      rfl
    have hCΓ : Injective ((C x).comp Γ') := (injective_iff_map_eq_zero _).2 fun ⟨b, e⟩ hbe => by
      have h1 : G' (b, e) = 0 := by simpa [C, Γ'] using congrArg Prod.snd hbe
      have h2 : C₀ x (fderiv ℝ y 0 b, (y₂ - A) b, M' b) = 0 := by
        simpa [C, Γ'] using congrArg Prod.fst hbe
      obtain ⟨h3, h4⟩ := hG' b e h1
      rw [hW0] at h3
      obtain rfl : b = 0 := congrArg Subtype.val ((injective_iff_map_eq_zero _).1 (hBi x)
        ⟨b, not_not.1 (mt (hl b).2 h3)⟩ h2)
      rw [h4 rfl]
      rfl
    obtain ⟨N₁, hN₁, N₂, hN₂, hNΓ⟩ := mem_prod_iff.1 (eventually_eq_zero hΓ hΓ0 hCΓ)
    obtain ⟨O, hO, hON⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN₂
    obtain ⟨O₁, hO₁, O₂, hO₂, hOO⟩ := mem_nhds_prod_iff.1 hO
    let Y (q : ℝ × ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) : P :=
      (B q.1).1 (κ q.2.1 q.2.2.1) + (B q.1).2 (q.2.1, peakChange f u q.2.2.1)
    have hY : Tendsto (fun q => ((q.2.1, Y q), q.2.2)) (𝓝 x ×ˢ (𝓝 0 ×ˢ nearly σ J u Q))
        (𝓝 0 ×ˢ nearly σ J u Q) := by
      refine Tendsto.prodMk ?_ (tendsto_snd.comp tendsto_snd)
      have h1 : Continuous fun z : ((P →L[ℝ] P) × (ℝ × (Fin m → ℝ) →L[ℝ] P)) × ℝ × P ×
        (Fin m → ℝ) => (z.2.1, z.1.1 z.2.2.1 + z.1.2 (z.2.1, z.2.2.2)) := by fun_prop
      have h2 := (tendsto_peakChange (fun j => (hf j).continuous) u u Q).mono_left
        (inf_le_left : nearly σ J u Q ≤ _)
      rw [hfu] at h2
      exact (h1.tendsto' (B x, 0) 0 (by simp [Prod.mk_zero_zero])).comp
        (((hB.tendsto x).comp tendsto_fst).prodMk_nhds
          ((tendsto_fst.prodMk_nhds ((hκ Q).prodMk_nhds (h2.comp tendsto_snd))).comp tendsto_snd))
    filter_upwards [hY.eventually (hκ' Q), ((hC.tendsto x).comp tendsto_fst).eventually hN₁,
      hY.eventually (h.eventually_exists_eq hw hJ hσ hi hc (inter_mem (h.eventually_isClean hmap hu)
        (inter_mem hO₁ (hGn O₂ hO₂))))] with q hqκ hqN hq hχ hqJ
    obtain ⟨z, ⟨hzc, hz, hz'⟩, hyz, hvz⟩ := hq hχ hqJ
    obtain hqn | hqn := (nodes i q.2.2.1.toFun).eq_empty_or_nonempty
    · exact .inl (hzc _ hvz hqn)
    have hn : (nodes i (v z).toFun).Nonempty := by
      obtain ⟨e, -, he⟩ := hvz
      rw [← he, nodes_comp]
      exact hqn.preimage e.surjective
    obtain ⟨b, hb, hGb⟩ := hz' (by
      rw [show (fun p => (v z).toFun (θ z p)) = (v z).toFun ∘ θ z from rfl, nodes_comp]
      exact hn.preimage (θ z).surjective)
    have h1 := hNΓ (a := (C q.1, (z, b))) ⟨hqN, hON ⟨hOO ⟨hz, hb⟩, hn⟩⟩ (by
      have h2 := hqκ hqJ _ hvz
      have h3 := peakChange_eq_of_isIsomorphic (f := f) (u := u) hvz
      simp [C, C₀, Γ, hyz, h2, h3, hGb, Y])
    obtain rfl : z = 0 := congrArg Prod.fst h1
    exact .inr ⟨congrArg Prod.fst (hyz.symm.trans hy0), huv.trans hvz⟩

end BareCurves

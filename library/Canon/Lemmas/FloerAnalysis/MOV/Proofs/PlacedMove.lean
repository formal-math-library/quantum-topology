/-
Placed diagrams follow the flows which keep the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Placed diagrams follow flows

The time maps of flows preserve the orientation.  When they keep a knot, at all times, the knot
is carried to itself in its own direction.  So a diagram placed at a side is placed, by the
composed identification, at the side moved by such flows.

## Main results

* `FloerAnalysis.MOV.IsKnotPlaced.move`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3}

/-- The time maps of a flow preserve the orientation. -/
theorem preservesOrientation_time {ψ : ℝ → M.carrier → M.carrier}
    {Y : M.carrier → EuclideanSpace ℝ (Fin 3)} (hψ : IsFlowOf ψ Y) (x : M.carrier) :
    PreservesOrientation (differential (𝓡 3) (𝓡 3) (ψ 1) x).toLinearMap
      (M.orientation.orient x) (M.orientation.orient (ψ 1 x)) := by
  refine preservesOrientation_family (f := fun p : ℝ × M.carrier => ψ p.1 p.2)
    (fun t => (hψ.contMDiff.of_le (by simp)).contMDiffAt)
    (fun t => bijective_differential (hψ.isLocalDiffeomorph_time t x) (by simp)) _ _ ?_
  have h0 : (fun z => ψ 0 z) = id := funext hψ.map_zero
  change PreservesOrientation (differential (𝓡 3) (𝓡 3) (fun z => ψ 0 z) x).toLinearMap _
    (M.orientation.orient (ψ 0 x))
  rw [h0, hψ.map_zero]
  exact isOrientationPreserving_id M.orientation x

/-- A flow which keeps an embedded circle moves it along itself by an increasing change of
angle. -/
theorem exists_angle {ψ : ℝ → M.carrier → M.carrier} {Y : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsFlowOf ψ Y) {K : Circle → M.carrier} (hK : Topology.IsEmbedding K)
    (hkeep : ∀ t, ψ t '' range K = range K) :
    ∃ ℓ : ℝ → ℝ, StrictMono ℓ ∧ Continuous ℓ ∧
      ∀ u, K (Circle.exp (ℓ u)) = ψ 1 (K (Circle.exp u)) := by
  have hmem : ∀ p : ℝ × ℝ, ∃ s, K s = ψ p.1 (K (Circle.exp p.2)) := fun p =>
    (hkeep p.1).le (mem_image_of_mem _ (mem_range_self _))
  choose σ hσ using hmem
  have hσc : Continuous σ := hK.continuous_iff.2 ((funext hσ : K ∘ σ = _) ▸
    hψ.contMDiff.continuous.comp (continuous_fst.prodMk
      (hK.continuous.comp (Circle.exp.continuous.comp continuous_snd))))
  have h0 : ∀ u, σ (0, u) = Circle.exp u := fun u => hK.injective (by rw [hσ, hψ.map_zero])
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨σ, hσc⟩ (0, 0) 0 (by simp [h0])
  have hL' : ∀ p, Circle.exp (L p) = σ p := fun p => congrFun hL p
  -- the increase over whole turns is the same at all times
  have hshift : ∀ (t u : ℝ) (m : ℤ), L (t, u + m * (2 * Real.pi)) - L (t, u) =
      L (0, u + m * (2 * Real.pi)) - L (0, u) := by
    intro t u m
    have hval : ∀ s, ∃ k : ℤ, L (s, u + m * (2 * Real.pi)) - L (s, u) = k * (2 * Real.pi) := by
      intro s
      have hexp : σ (s, u + m * (2 * Real.pi)) = σ (s, u) := hK.injective (by
        rw [hσ, hσ, Circle.exp_eq_exp.2 ⟨m, rfl⟩])
      rw [← hL', ← hL', Circle.exp_eq_exp] at hexp
      obtain ⟨k, hk⟩ := hexp
      exact ⟨k, by linarith⟩
    choose k hk using hval
    have hkc : Continuous fun s => (k s : ℝ) := by
      have : (fun s => (k s : ℝ)) =
          fun s => (L (s, u + m * (2 * Real.pi)) - L (s, u)) / (2 * Real.pi) := by
        funext s
        rw [hk, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
      rw [this]
      fun_prop
    have : k t = k 0 := by
      have hc : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hkc
      exact PreconnectedSpace.constant inferInstance hc
    rw [hk, hk, this]
  have hzero : ∀ u, L (0, u) = u := by
    have := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun u => L (0, u)) (g₂ := id)
      (by fun_prop) continuous_id (funext fun u => by simp [hL', h0]) 0 hL0
    exact fun u => congrFun this u
  have hinj : Injective fun u => L (1, u) := by
    intro u v huv
    have he : K (Circle.exp u) = K (Circle.exp v) := by
      refine (hψ.timeDiffeo 1).injective ?_
      change ψ 1 _ = ψ 1 _
      rw [← hσ (1, u), ← hσ (1, v), ← hL', ← hL']
      exact congrArg (fun r => K (Circle.exp r)) huv
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (hK.injective he)
    have h := hshift 1 v m
    simp only at huv
    rw [huv, sub_self, hzero, hzero, add_sub_cancel_left] at h
    simp [← h]
  refine ⟨fun u => L (1, u), ?_, by fun_prop, fun u => by rw [hL', hσ]⟩
  refine ((Continuous.strictMono_of_inj (by fun_prop) hinj)).resolve_right fun hanti => ?_
  have hlt : L (1, (2 * Real.pi)) < L (1, (0 : ℝ)) := hanti Real.two_pi_pos
  have h := hshift 1 0 1
  rw [hzero, hzero] at h
  simp at h
  linarith [Real.two_pi_pos]

/-- An increasing continuous function carries the small positive and negative changes of the
argument onto those of the value. -/
theorem eventually_increment {ℓ : ℝ → ℝ} (hm : StrictMono ℓ) (hc : Continuous ℓ) (θ : ℝ)
    {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝[>] (0 : ℝ), P (θ + u) (θ - v)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝[>] (0 : ℝ),
      ∃ a b, P a b ∧ ℓ a = ℓ θ + u ∧ ℓ b = ℓ θ - v := by
  obtain ⟨ε, hε, hε'⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hm (lt_add_of_pos_right θ hε)))] with u hu
  obtain ⟨a, ha, hau⟩ : ℓ θ + u ∈ ℓ '' Ioo θ (θ + ε) :=
    intermediate_value_Ioo (by linarith) hc.continuousOn
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hP : ∀ᶠ v in 𝓝[>] (0 : ℝ), P a (θ - v) := by
    have := hε' (show a - θ ∈ Ioo 0 ε from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    simpa using this
  obtain ⟨δ, hδ, hδ'⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hP
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hm (sub_lt_self θ hδ)))] with v hv
  obtain ⟨b, hb, hbv⟩ : ℓ θ - v ∈ ℓ '' Ioo (θ - δ) θ :=
    intermediate_value_Ioo (by linarith) hc.continuousOn
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have := hδ' (show θ - b ∈ Ioo 0 δ from ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  exact ⟨a, b, by simpa using this, hau, hbv⟩

/-- A flow keeping the knot carries outward crossings of a side to those of the moved side. -/
theorem CrossesOut.image {ψ : ℝ → M.carrier → M.carrier}
    {Y : M.carrier → EuclideanSpace ℝ (Fin 3)} (hψ : IsFlowOf ψ Y) {K : Circle → M.carrier}
    (hK : Topology.IsEmbedding K) (hkeep : ∀ t, ψ t '' range K = range K) {U : Set M.carrier}
    {p : M.carrier} (h : CrossesOut K U p) : CrossesOut K (ψ 1 '' U) (ψ 1 p) := by
  obtain ⟨ℓ, hm, hc, hℓ⟩ := exists_angle hψ hK hkeep
  obtain ⟨θ, rfl, hθ⟩ := h
  refine ⟨ℓ θ, hℓ θ, ?_⟩
  have h2 := eventually_increment hm hc θ
    (P := fun a b => K (Circle.exp a) ∉ closure U ∧ K (Circle.exp b) ∈ U)
    (hθ.mono fun u hu => hθ.mono fun v hv => ⟨hu.1, hv.2⟩)
  have hcl : closure (ψ 1 '' U) = ψ 1 '' closure U :=
    ((hψ.timeDiffeo 1).toHomeomorph.image_closure U).symm
  have hinj : Injective (ψ 1) := (hψ.timeDiffeo 1).injective
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), K (Circle.exp (ℓ θ + u)) ∉ closure (ψ 1 '' U) := by
    filter_upwards [h2] with u hu
    obtain ⟨v, a, b, hP, hau, hbv⟩ := hu.exists
    rw [← hau, hℓ, hcl, hinj.mem_set_image]
    exact hP.1
  have hneg : ∀ᶠ v in 𝓝[>] (0 : ℝ), K (Circle.exp (ℓ θ - v)) ∈ ψ 1 '' U := by
    obtain ⟨u, hu⟩ := h2.exists
    filter_upwards [hu] with v hv
    obtain ⟨a, b, hP, -, hbv⟩ := hv
    rw [← hbv, hℓ]
    exact mem_image_of_mem _ hP.2
  exact hpos.and hneg

/-- A flow keeping the knot carries inward crossings of a side to those of the moved side. -/
theorem CrossesIn.image {ψ : ℝ → M.carrier → M.carrier}
    {Y : M.carrier → EuclideanSpace ℝ (Fin 3)} (hψ : IsFlowOf ψ Y) {K : Circle → M.carrier}
    (hK : Topology.IsEmbedding K) (hkeep : ∀ t, ψ t '' range K = range K) {U : Set M.carrier}
    {p : M.carrier} (h : CrossesIn K U p) : CrossesIn K (ψ 1 '' U) (ψ 1 p) := by
  obtain ⟨ℓ, hm, hc, hℓ⟩ := exists_angle hψ hK hkeep
  obtain ⟨θ, rfl, hθ⟩ := h
  refine ⟨ℓ θ, hℓ θ, ?_⟩
  have h2 := eventually_increment hm hc θ
    (P := fun a b => K (Circle.exp a) ∈ U ∧ K (Circle.exp b) ∉ closure U)
    (hθ.mono fun u hu => hθ.mono fun v hv => ⟨hu.1, hv.2⟩)
  have hcl : closure (ψ 1 '' U) = ψ 1 '' closure U :=
    ((hψ.timeDiffeo 1).toHomeomorph.image_closure U).symm
  have hinj : Injective (ψ 1) := (hψ.timeDiffeo 1).injective
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), K (Circle.exp (ℓ θ + u)) ∈ ψ 1 '' U := by
    filter_upwards [h2] with u hu
    obtain ⟨v, a, b, hP, hau, hbv⟩ := hu.exists
    rw [← hau, hℓ]
    exact mem_image_of_mem _ hP.1
  have hneg : ∀ᶠ v in 𝓝[>] (0 : ℝ), K (Circle.exp (ℓ θ - v)) ∉ closure (ψ 1 '' U) := by
    obtain ⟨u, hu⟩ := h2.exists
    filter_upwards [hu] with v hv
    obtain ⟨a, b, hP, -, hbv⟩ := hv
    rw [← hbv, hℓ, hcl, hinj.mem_set_image]
    exact hP.2
  exact hpos.and hneg

variable {D : PointedDiagram}

/-- A diffeomorphism which preserves the orientation carries a placed diagram to one placed at
the image side, off the image of the set. -/
theorem IsPlaced.map (F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hpres : IsOrientationPreserving M.orientation M.orientation F) {K U : Set M.carrier}
    {e : D.Surface → M.carrier} (h : IsPlaced D K U e) :
    IsPlaced D (F '' K) (F '' U) (F ∘ e) := by
  have hinj : Injective F := F.injective
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) F x := fun x => F.mdifferentiable (by simp) x
  have he : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) e x := fun x =>
    h.contMDiff.mdifferentiable (by simp) x
  have hbij : ∀ x, Bijective (differential (𝓡 3) (𝓡 3) F x) := fun x =>
    bijective_differential (F.isLocalDiffeomorph x) (by simp)
  have hde : ∀ x (v : ℂ), differential 𝓘(ℝ, ℂ) (𝓡 3) (F ∘ e) x v =
      differential (𝓡 3) (𝓡 3) F (e x) (differential 𝓘(ℝ, ℂ) (𝓡 3) e x v) := fun x v => by
    rw [differential_comp (hd _) (he x)]; rfl
  have hdisc : ∀ (A : Set M.carrier) (c : Circle → D.Surface),
      (∃ G : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range G ⊆ A \ K ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → G ζ = e (c u)) →
      ∃ G : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range G ⊆ (F '' A) \ (F '' K) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → G ζ = F (e (c u)) := by
    rintro A c ⟨G, hG, hGc⟩
    refine ⟨⟨F ∘ G, F.continuous.comp G.continuous⟩, ?_,
      fun ζ u hu => congrArg F (hGc ζ u hu)⟩
    rw [← image_sdiff hinj]
    rintro - ⟨ζ, rfl⟩
    exact mem_image_of_mem _ (hG (mem_range_self ζ))
  refine ⟨F.toHomeomorph.isEmbedding.comp h.isEmbedding, F.contMDiff.comp h.contMDiff,
    fun x => ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [mfderiv_comp x (hd _) (he x)]
    exact (hbij (e x)).1.comp (h.injective_mfderiv x)
  · rw [range_comp, h.range_eq]
    exact F.toHomeomorph.image_frontier U
  · rintro x v ⟨g, hg, hside, hpos⟩
    obtain ⟨v₀, rfl⟩ := (hbij (e x)).2 v
    have hcomp := differential_comp (f := F) (g := g) (x := e x) hg (hd (e x))
    have hframe := h.oriented x v₀ ⟨g ∘ F, hg.comp (e x) (hd (e x)), ?_, ?_⟩
    · obtain ⟨hfin, hpres'⟩ := hpres (e x)
      have := (hpres' _).1 hframe
      refine (Eq.mp (congrArg (IsPositiveFrame _) ?_) this)
      funext i
      simp only [frameMap, hde, Fin.cast_cast]
      generalize (Fin.cast finrank_euclideanSpace_fin i : Fin 3) = j
      fin_cases j <;> rfl
    · filter_upwards [F.continuous.continuousAt.eventually hside] with y hy
      rw [hinj.mem_set_image] at hy
      exact hy
    · rw [hcomp]
      exact hpos
  · rw [show closure (F '' U) = F '' closure U from (F.toHomeomorph.image_closure U).symm]
    exact hdisc _ _ (h.lower_null i)
  · rw [← image_compl_eq (f := F) F.bijective]
    exact hdisc _ _ (h.upper_null i)

/-- A flow keeping a set carries a placed diagram to one placed at the moved side. -/
theorem IsPlaced.image {ψ : ℝ → M.carrier → M.carrier} {Y : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsFlowOf ψ Y) {K U : Set M.carrier} (hkeep : ψ 1 '' K = K) {e : D.Surface → M.carrier}
    (h : IsPlaced D K U e) : IsPlaced D K (ψ 1 '' U) (ψ 1 ∘ e) := by
  have := h.map (hψ.timeDiffeo 1) (preservesOrientation_time hψ)
  rwa [show (hψ.timeDiffeo 1 : M.carrier → M.carrier) '' K = K from hkeep] at this

/-- A flow keeping the knot carries a doubly pointed placed diagram along, by composition. -/
theorem IsKnotPlaced.image {ψ : ℝ → M.carrier → M.carrier}
    {Y : M.carrier → EuclideanSpace ℝ (Fin 3)} (hψ : IsFlowOf ψ Y) {z : Set D.Surface}
    {K : Circle → M.carrier} (hK : Topology.IsEmbedding K)
    (hkeep : ∀ t, ψ t '' range K = range K) {U : Set M.carrier} {e : D.Surface → M.carrier}
    (h : IsKnotPlaced D z K U e) : IsKnotPlaced D z K (ψ 1 '' U) (ψ 1 ∘ e) := by
  refine ⟨h.toIsPlaced.image hψ (hkeep 1), h.k_eq_one, h.subsingleton,
    fun i => (h.crossesOut i).image hψ hK hkeep,
    fun x hx => (h.crossesIn x hx).image hψ hK hkeep, ?_⟩
  have hfr : frontier (ψ 1 '' U) = ψ 1 '' frontier U :=
    ((hψ.timeDiffeo 1).toHomeomorph.image_frontier U).symm
  rw [hfr, image_comp, ← h.inter_eq]
  conv_lhs => rw [← hkeep 1]
  exact (image_inter (hψ.timeDiffeo 1).injective).symm

/-- A doubly pointed placed diagram follows the flows which keep the knot. -/
theorem IsKnotPlaced.move {z : Set D.Surface} {K : Circle → M.carrier}
    (hK : Topology.IsEmbedding K) {U V : Set M.carrier} {e : D.Surface → M.carrier}
    (h : IsKnotPlaced D z K U e) (hm : IsFlowMovableKeeping (range K) U V) :
    ∃ e', IsKnotPlaced D z K V e' := by
  induction hm with
  | refl => exact ⟨e, h⟩
  | @tail A B _ hs ih =>
    obtain ⟨e', h'⟩ := ih
    obtain ⟨ψ, Y, -, hψ, hkeep, rfl⟩ := hs
    exact ⟨ψ 1 ∘ e', h'.image hψ hK hkeep⟩

end FloerAnalysis.MOV

end

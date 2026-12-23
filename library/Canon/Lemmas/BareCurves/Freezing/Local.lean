/-
Near a transverse solution the structures that depend on the map are joined with one structure.
-/
import Canon.Lemmas.BareCurves.Freezing.Blend
import Canon.Lemmas.BareCurves.Freezing.First
import Canon.Lemmas.BareCurves.Freezing.RigidCurves
import Canon.Lemmas.BareCurves.Freezing.Second
import Canon.Lemmas.BareCurves.Freezing.Trim
import Canon.Lemmas.BareCurves.Linear.SignExists
import Canon.Lemmas.BareCurves.NearbyFamily
import Canon.Lemmas.BareCurves.Value.EmptySign
import Canon.Lemmas.BareCurves.Value.Weight

/-!
# From structures that depend on the map to one structure

The almost complex structure of an equation may depend on the map, by way of finitely many numbers.
Near a transverse solution, such structures are joined with one structure for all maps.  On the way
the solution is isolated, and in the end it is rigid.

## Main results

* `BareCurves.isMapField_comp`: structures whose parameter is a continuous function of the map.
* `BareCurves.exists_forall_mapField`: **the path to one structure**.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X}

variable {T : Type} [TopologicalSpace T] {L : Set X}

/-- **Structures that depend on the map** by way of a continuous function. -/
theorem isMapField_comp {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {J' : Q → EndoField E X}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {e : T → BareMap L → Q}
    (he : IsMapContinuous (fun _ => σ) (fun _ => J) L e) (h : ∀ t v, IsSmoothFamily J' (e t v))
    {C O : Set X} (hC : IsClosed C) (hCL : Disjoint C L) (hCO : C ⊆ O)
    (hJC : ∀ t v, ∀ x ∉ C, J' (e t v) x = J x) {ε : ℝ}
    (hε : ∀ t v x, IsWithin σ J ε x (J' (e t v) x) (J x)) :
    IsMapField (fun _ => σ) (fun _ => J) (fun _ => J) L O ε fun t v => J' (e t v) where
  isAlmostComplexStructure t v := (h t v).isAlmostComplexStructure
  exists_support := ⟨C, hC, hCL, hJC⟩
  eq_of_notMem t v x hx := hJC t v x fun h => hx (hCO h)
  isWithin := hε
  continuity t v P _ hK _ hε :=
    (he t v P).eventually ((h t v).eventually_forall_isWithin hJ hσ hK hε)

/-- A retraction to a ball, which does not move its centre. -/
private theorem exists_ballRetraction (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ}
    (hr : 0 < r) : ∃ ρ : V → V, Continuous ρ ∧ (∀ x, ‖ρ x‖ ≤ r) ∧ ∀ x, ‖x‖ ≤ r → ρ x = x := by
  refine ⟨fun x => (r / max r ‖x‖) • x, ?_, fun x => ?_, fun x hx => ?_⟩
  · have h1 (x : V) : max r ‖x‖ ≠ 0 := (hr.trans_le (le_max_left _ _)).ne'
    fun_prop (disch := exact h1 _)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (hr.trans_le (le_max_left _ _))]
    gcongr
    exact le_max_right _ _
  · simp [max_eq_left hx, hr.ne']

/-- **Structures that depend on the map** near a path of structures. -/
private theorem exists_isMapField {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {J' : Q → EndoField E X} (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {C K O : Set X}
    (hC : IsClosed C) (hCL : Disjoint C L) (hCO : C ⊆ O) (hK : IsCompact K) (hCK : C ⊆ K)
    {c : T → Q} (hc : Continuous c) (hc' : IsCompact (range c)) {η : ℝ} (hη : 0 < η)
    (h : ∀ t, IsSmoothFamily J' (c t)) (hJ' : ∀ t x, IsWithin σ J (2 * η) x (J' (c t) x) (J x))
    (hJC : ∀ t, ∀ᶠ b in 𝓝 (c t), ∀ x ∉ C, J' b x = J x) {Y : T → BareMap L → Q}
    (hY : IsMapContinuous (fun _ => σ) (fun _ => J) L Y) :
    ∃ F : T → BareMap L → EndoField E X,
      IsMapField (fun _ => σ) (fun _ => J) (fun _ => J) L O (4 * η) F ∧ ∀ t v, Y t v = 0 →
        F t v = J' (c t) ∧
          ∀ P, ∀ᶠ q in 𝓝 t ×ˢ nearly σ J v P, F q.1 q.2.1 = J' (c q.1 + Y q.1 q.2.1) := by
  have h1 (t) : ∀ᶠ b in 𝓝 (c t), IsSmoothFamily J' b ∧ (∀ x ∉ C, J' b x = J x) ∧
      ∀ x, IsWithin σ J (4 * η) x (J' b x) (J x) := by
    obtain ⟨O, hO, hJO, hs⟩ := h t
    filter_upwards [eventually_eventually_nhds.2 hO, hJC t,
      (h t).eventually_forall_isWithin hJ hσ hK (mul_pos two_pos hη)] with b hb hbC hbK
    refine ⟨⟨O, hb, hJO, hs⟩, hbC, fun x => ?_⟩
    by_cases hx : x ∈ K
    · rw [show 4 * η = 2 * (2 * η) by ring]
      exact isWithin_two_mul hσ (isWithin_symm (hbK x hx)) (hJ' t x)
    · rw [hbC x fun h => hx (hCK h)]
      exact isWithin_self hσ _ _ _
  have h2 : ∀ᶠ b in 𝓝 0, ∀ a ∈ range c, IsSmoothFamily J' (a + b) ∧
      (∀ x ∉ C, J' (a + b) x = J x) ∧ ∀ x, IsWithin σ J (4 * η) x (J' (a + b) x) (J x) := by
    refine hc'.eventually_forall_of_forall_eventually ?_
    rintro _ ⟨t, rfl⟩
    have h3 : Continuous fun q : Q × Q => q.2 + q.1 := by fun_prop
    exact (h3.tendsto' (0, c t) (c t) (add_zero _)).eventually (h1 t)
  obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h2
  obtain ⟨ρ, hρ, hρr, hρx⟩ := exists_ballRetraction Q hr
  have h4 (t v) := h3 (mem_closedBall_zero_iff.2 (hρr (Y t v))) (c t) ⟨t, rfl⟩
  refine ⟨fun t v => J' (c t + ρ (Y t v)), isMapField_comp (J' := J')
    (e := fun t v => c t + ρ (Y t v)) hJ hσ (fun t v P => ?_) (fun t v => (h4 t v).1) hC hCL hCO
      (fun t v => (h4 t v).2.1) fun t v => (h4 t v).2.2, fun t v hv => ⟨?_, fun P => ?_⟩⟩
  · exact ((hc.tendsto t).comp tendsto_fst).add ((hρ.tendsto _).comp (hY t v P))
  · beta_reduce
    rw [hv, hρx 0 (by simpa using hr.le), add_zero]
  · have h5 := hY t v P
    rw [hv] at h5
    filter_upwards [h5.eventually (closedBall_mem_nhds _ hr)] with q hq
    rw [hρx _ (mem_closedBall_zero_iff.1 hq)]

variable [T2Space X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V} {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {J' : P → EndoField E X} {u : BareMap (range i)} {d : ℕ} {r : ℝ} {y : (Fin d → ℝ) → P}
  {v : (Fin d → ℝ) → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- **From a function of maps to one structure**, for structures that are tame also when they change
a little.  The structures have more parameters on the way. -/
private theorem IsChart.exists_mapPath (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hu : IsClean E u) [Nonempty u.carrier] (hu' : IsNearlyHolomorphic σ J u)
    (huJ : u.IsHolomorphic fun _ => J' 0) (hJ' : IsSmoothFamily J' 0)
    (hΩ : IsRealVolumeForm (J' 0) i Ω) {κ : BareMap (range i) → P}
    (hκ : ∀ (v : BareMap (range i)) A, Tendsto (fun q => κ q.1) (nearly σ J v A) (𝓝 (κ v)))
    (hκu : κ u = 0) {A : (Fin d → ℝ) →L[ℝ] P} (hA : Injective A)
    (hA' : HasFDerivAt (fun z => y z - κ (v z)) A 0)
    (hv : ∃ a p, familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∉
      range (curveDeriv (E := E) u.toFun p)) {O : Set X} (hO : IsOpen O)
    (huO : ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O) {C : Set X} (hC : IsClosed C)
    (hCi : Disjoint C (range i)) (hCO : C ⊆ O) (hJC : ∀ᶠ e in 𝓝 0, ∀ x ∉ C, J' e x = J x) {ε : ℝ}
    (hε : 0 < ε) (hσ' : ∀ A : EndoField E X, IsAlmostComplexStructure A →
      (∀ x, IsWithin σ J ε x (A x) (J' 0 x)) → (∀ x ∉ O, A x = J x) → σ.IsTamed A) :
    ∃ (N : ℕ) (J₁ : P × (Fin N → ℝ) → EndoField E X) (C₁ : Set X) (c : ℝ → P × (Fin N → ℝ))
      (Y : ℝ → BareMap (range i) → P × (Fin N → ℝ)), IsClosed C₁ ∧ Disjoint C₁ (range i) ∧ C₁ ⊆ O ∧
      Continuous c ∧ IsCompact (range c) ∧
      IsMapContinuous (fun _ : ℝ => σ) (fun _ => J) (range i) Y ∧
      (∀ v, J₁ (c 0 + Y 0 v) = J' (κ v)) ∧ (∀ v, Y 1 v = 0) ∧ IsRigid (J₁ (c 1)) i u.toFun ∧
      ∀ t, Y t u = 0 ∧ IsSmoothFamily J₁ (c t) ∧
        (∀ᶠ b in 𝓝 (c t), ∀ x ∉ C₁, J₁ b x = J x) ∧ σ.IsTamed (J₁ (c t)) ∧
        (∀ x, IsWithin σ J ε x (J₁ (c t) x) (J' 0 x)) ∧ u.IsHolomorphic (fun _ => J₁ (c t)) ∧
        ∀ Q, ∀ᶠ q in 𝓝 t ×ˢ nearly σ J u Q,
          eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
            q.2.1.IsHolomorphic (fun _ => J₁ (c q.1 + Y q.1 q.2.1)) → u.IsIsomorphic q.2.1 := by
  have hJ0 := hJ'.isAlmostComplexStructure
  have hσ0 : σ.IsTamed (J' 0) := hσ' _ hJ0 (fun x => isWithin_self hσ _ _ _) fun x hx =>
    hJC.self_of_nhds x fun h => hx (hCO h)
  obtain ⟨m, f, q, B, hq, hB, hB0, hB1, hrig, hiso⟩ := h.exists_isRigidFor hw hJ hσ hi hc hu hu' hσ0
    hΩ hκ hκu hA hA' hv
  obtain ⟨N, k, R, g, q', l, c, B', hR, ⟨C₁, hC₁O, hC₁, hC₁i, hRC₁⟩, hq', hgf, hc', hB', hc0, hB'0,
    hB'1, hpath⟩ := IsRigidFor.exists_path hw hJ hσ hi hc hu hJ' hσ0 hΩ huJ hO huO hC hCi hCO hJC hq
      hrig hε
  let J₁ (b : P × (Fin N → ℝ)) : EndoField E X := movedField R (J' b.1) b.2
  have hJ₁ {e : P} {a : Fin N → ℝ} {x : X} (hx : x ∉ C₁) : J₁ (e, a) x = J' e x :=
    movedField_eq fun j => .inr (hRC₁ j x hx)
  let s (t : ℝ) : ℝ := min 1 (2 * t)
  let s' (t : ℝ) : ℝ := max 0 (min 1 (2 * t - 1))
  have hs : Continuous s := by fun_prop
  have hs' : Continuous s' := by fun_prop
  have hs1 : s' 1 = 1 := by norm_num [s']
  let Y (t : ℝ) (v : BareMap (range i)) : P × (Fin N → ℝ) :=
    ((B (s t)).1 (κ v) + (B (s t)).2 (peakChange f u v) - (B 1).2 (peakChange f u v), 0) +
      B' (s' t) (peakChange g u v)
  have hY {t : ℝ} (ht : t ≤ 1 / 2) (v) : s' t = 0 ∧
      Y t v = ((B (s t)).1 (κ v) + (B (s t)).2 (peakChange f u v), 0) := by
    have h1 : s' t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    have h2 : peakChange g u v ∘ l = peakChange f u v := funext fun j => by
      simp only [peakChange, Function.comp_apply, hgf]
    simp only [Y, h1, hB'0, h2]
    simp
  have hY' {t : ℝ} (ht : 1 / 2 ≤ t) (v) : Y t v = B' (s' t) (peakChange g u v) := by
    have h1 : s t = 1 := min_eq_left (by linarith)
    simp [Y, h1, hB1]
  have hsr : range s' = Icc 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨le_max_left _ _, max_le zero_le_one
      (min_le_left _ _)⟩) fun t ht => ⟨(t + 1) / 2, ?_⟩
    have h1 : 2 * ((t + 1) / 2) - 1 = t := by ring
    simp only [s', h1, min_eq_right ht.2, max_eq_right ht.1]
  have hσ₁ (t) : σ.IsTamed (J₁ (0, c t)) := hσ' _ (hpath t).1.isAlmostComplexStructure
    (hpath t).2.2.1 fun x hx => (hJ₁ fun h => hx (hC₁O h)).trans (hJC.self_of_nhds x fun h => hx (hCO h))
  have huJ₁ (t) : u.IsHolomorphic fun _ => J₁ (0, c t) :=
    (isHolomorphic_congr fun p => (hpath t).2.1 p).2 huJ
  refine ⟨N, J₁, C ∪ C₁, fun t => (0, c (s' t)), Y, hC.union hC₁.isClosed, hCi.union_left hC₁i,
    union_subset hCO hC₁O, by fun_prop, ?_, fun t v Q => ?_, fun v => ?_, fun v => ?_, ?_,
      fun t => ⟨?_, (hpath _).1, ?_, hσ₁ _, (hpath _).2.2.1, huJ₁ _, fun Q => ?_⟩⟩
  · have h1 : IsCompact (range ((fun t => ((0 : P), c t)) ∘ s')) := by
      rw [range_comp, hsr]
      exact isCompact_Icc.image (by fun_prop)
    exact h1
  · have h1 : Continuous fun x : ℝ × P × (Fin m → ℝ) × (Fin k → ℝ) =>
        ((B (s x.1)).1 x.2.1 + (B (s x.1)).2 x.2.2.1 - (B 1).2 x.2.2.1, (0 : Fin N → ℝ)) +
          B' (s' x.1) x.2.2.2 := by fun_prop
    have h2 := (tendsto_peakChange (fun j => (hq.contMDiff j).continuous) u v Q).mono_left
      (inf_le_left : nearly σ J v Q ≤ _)
    have h3 := (tendsto_peakChange (fun j => (hq'.contMDiff j).continuous) u v Q).mono_left
      (inf_le_left : nearly σ J v Q ≤ _)
    have h4 := (tendsto_fst (f := 𝓝 t)).prodMk_nhds (((hκ v Q).prodMk_nhds
      (h2.prodMk_nhds h3)).comp tendsto_snd)
    have h5 := (h1.tendsto (t, κ v, peakChange f u v, peakChange g u v)).comp h4
    exact h5
  · obtain ⟨h1, h2⟩ := hY (t := 0) (by norm_num) v
    have h3 : ((0 : P), c (s' 0)) + Y 0 v = (κ v, 0) := by
      rw [h2, h1, hc0, show s 0 = 0 by simp [s], hB0]
      simp
    exact (congrArg J₁ h3).trans (movedField_zero R _)
  · rw [hY' (by norm_num), hs1, hB'1, zero_apply]
  · beta_reduce
    rw [hs1]
    refine fun ξ hξ hξ' h1 => (hpath 1).2.2.2 ξ ⟨hξ, fun _ => rfl, hξ'⟩ fun p b => ?_
    rw [hB'1, sheetEquation]
    beta_reduce
    rw [zero_apply, map_zero, add_zero]
    exact h1 p b
  · simp [Y, hκu, show peakChange f u u = 0 from funext fun j => sub_self _,
      show peakChange g u u = 0 from funext fun j => sub_self _]
  · filter_upwards [(continuous_fst.tendsto' ((0 : P), c (s' t)) 0 rfl).eventually hJC]
      with b hb x hx
    rw [mem_union, not_or] at hx
    exact (hJ₁ hx.2).trans (hb x hx.1)
  · have h1 : Continuous fun t => (((0 : P), c (s' t)), B' (s' t)) := by fun_prop
    filter_upwards [((hs.tendsto t).prodMap tendsto_id).eventually (hiso (s t) Q),
      ((h1.tendsto t).prodMap tendsto_id).eventually ((hpath (s' t)).2.2.2.eventually_isIsomorphic
        hw hJ hσ hi hc hu (hpath _).1 (hσ₁ _) (huJ₁ _) hq' Q)] with x hx hx' hχ hxJ
    obtain h2 | h2 := le_total x.1 (1 / 2)
    · refine hx hχ ?_
      obtain ⟨h3, h4⟩ := hY h2 x.2.1
      rw [h3, hc0, h4, Prod.mk_add_mk, zero_add, zero_add] at hxJ
      rwa [show J₁ (_, 0) = _ from movedField_zero R _] at hxJ
    · refine hx' (huJ₁ _) hχ ?_
      rwa [hY' h2] at hxJ

variable [SecondCountableTopology X] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {K O : Set X}

/-- **The path to one structure.** Let the clean curve `u` in `K` solve an equation whose structures
`J' (κ v)` depend on the map `v`, and are near `J` along `u`.  If `u` is transverse, then there are
structures `F t v` near `J` that begin with `J' (κ v)`, near `u`, and end with one structure, for
which `u` has a sign.  At all times `u` is the only solution near `u`. -/
theorem exists_forall_mapField (hcl : IsSpinTest closes)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hΩ : IsRealVolumeForm J i Ω) (hO : IsOpen O) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : BareMap (range i), IsClean E u → (∀ p, u.toFun p ∈ K) →
      (∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O) →
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        (J' : P → EndoField E X) (C : Set X), IsClosed C → Disjoint C (range i) → C ⊆ O →
      (∀ᶠ e in 𝓝 0, ∀ x ∉ C, J' e x = J x) →
      (∀ p, IsWithin σ J δ (u.toFun p) (J' 0 (u.toFun p)) (J (u.toFun p))) →
      ∀ κ : BareMap (range i) → P,
      (∀ (v : BareMap (range i)) A, Tendsto (fun q => κ q.1) (nearly σ J v A) (𝓝 (κ v))) → κ u = 0 →
      ∀ {d : ℕ} {r : ℝ} {y : (Fin d → ℝ) → P} {v : (Fin d → ℝ) → BareMap (range i)}
        {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}, IsChart i u (fun e _ => J' e) r y v θ →
      ∀ A : (Fin d → ℝ) →L[ℝ] P, Injective A → HasFDerivAt (fun z => y z - κ (v z)) A 0 →
      (Nonempty u.carrier → ∃ a p, familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∉
        range (curveDeriv (E := E) u.toFun p)) →
      ∃ (F : ℝ → BareMap (range i) → EndoField E X) (s : ℤˣ),
        IsMapField (fun _ => σ) (fun _ => J) (fun _ => J) (range i) O ε F ∧
        (∀ᶠ v in nearby σ J u, ∀ p, F 0 v (v.toFun p) = J' (κ v) (v.toFun p)) ∧
        (∀ v, F 1 v = F 1 u) ∧ σ.IsTamed (F 1 u) ∧ HasSignFor (F 1 u) i closes u.toFun s ∧
        ∀ t, u.IsHolomorphic (fun _ => F t u) ∧ ∀ P, ∀ᶠ q in 𝓝 t ×ˢ nearly σ J u P,
          eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
            q.2.1.IsHolomorphic (fun _ => F q.1 q.2.1) → u.IsIsomorphic q.2.1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  obtain ⟨K₂, hK₂, hK₁₂⟩ := exists_compact_superset hK₁
  obtain ⟨ε₀, hε₀, hpos⟩ := exists_forall_pos_of_isWithin hJ hσ hK₂
  obtain ⟨m₀, hm₀, hmK⟩ := exists_forall_abs_le σ hJ hσ (contMDiff_const (c := (0 : ℝ))) hK
  let η := min ε ε₀ / 4
  have hη : 0 < η := by positivity
  have hηε : 4 * η = min ε ε₀ := mul_div_cancel₀ _ (by simp)
  obtain ⟨δ, hδ, hδ8, hδη, hδm⟩ : ∃ δ > 0, δ ≤ 1 / 8 ∧ 4 * δ ≤ η ∧ δ * m₀ ≤ 1 / 4 := by
    refine ⟨min (1 / 8) (min (η / 4) (1 / 4 / (m₀ + 1))), by positivity, min_le_left _ _, ?_, ?_⟩
    · linarith [(min_le_right (1 / 8) (min (η / 4) (1 / 4 / (m₀ + 1)))).trans (min_le_left _ _)]
    · have h1 := (min_le_right (1 / 8) (min (η / 4) (1 / 4 / (m₀ + 1)))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      refine h1.trans' (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine ⟨δ, hδ, fun u hu huK huO P _ _ _ J' C hC hCi hCO hJC hJδ κ hκ hκu d r y v θ hch A hA hA'
    hvel => ?_⟩
  rcases isEmpty_or_nonempty u.carrier with h0 | h0
  · have huJ : u.IsHolomorphic fun _ => J := ⟨hu.1, fun p => h0.elim p⟩
    have h1 := isBorderedCurve_of_isHolomorphic hi hJ hσ huJ hu.2.2.1
    obtain ⟨s, hs⟩ := exists_hasSignFor h1 hcl (hΩ.isRealVolume h1.contMDiff) fun _ _ _ _ p =>
      h0.elim p
    have h2 (Q) : ∀ᶠ q in nearly σ J u Q, IsEmpty q.1.carrier :=
      ((eventually_forall_mem Q isOpen_empty fun p => h0.elim p).filter_mono inf_le_left).mono
        fun q hq => ⟨hq⟩
    refine ⟨fun _ _ => J, s, ⟨fun _ _ => hJ, ⟨∅, isClosed_empty, disjoint_bot_left,
      fun _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ => isWithin_self hσ _ _ _,
        fun _ _ _ _ _ _ _ => .of_forall fun _ _ _ => isWithin_self hσ _ _ _⟩, eventually_iSup.2
          fun Q => eventually_map.2 ((h2 Q).mono fun q hq p => hq.elim p), fun _ => rfl, hσ, hs,
            fun t => ⟨huJ, fun Q => ?_⟩⟩
    filter_upwards [tendsto_snd.eventually (h2 Q)] with q hq _ _
    exact ⟨emptyDiffeomorph, isBiholomorphism_emptyDiffeomorph, funext fun p => h0.elim p⟩
  -- the structures near the curve
  obtain ⟨hy0, hθ, hvu⟩ := hch.apply_zero
  have hJs : IsSmoothFamily J' 0 := by
    have h1 := (hch.isSheetFamily 0 (mem_ball_self hch.pos)).1 h0.some
    rwa [hy0] at h1
  have huJ : u.IsHolomorphic fun _ => J' 0 :=
    (hy0 ▸ hch.isHolomorphic 0 (mem_ball_self hch.pos)).comp hθ hvu fun _ =>
      hJs.isAlmostComplexStructure.comp_self
  obtain ⟨J₁, hJ₁, hJ₁u, hJ₁K, hJ₁δ⟩ := hJs.exists_trimmed hJ hσ u.continuous_toFun
    (U' := interior K₁) isOpen_interior (fun p => hKK₁ (huK p)) hδ hδ8 hJδ
  obtain ⟨r₁, -, hch₁⟩ := hch.exists_congr hJ₁ hJ₁u
  have hJ₁0 := hJ₁.isAlmostComplexStructure
  have hJ₁C : ∀ᶠ e in 𝓝 0, ∀ x ∉ C ∩ K₁, J₁ e x = J x := by
    filter_upwards [hJ₁δ, hJC] with e he he' x hx
    by_cases hx1 : x ∈ K₁
    · exact (he x).2 (he' x fun h => hx ⟨h, hx1⟩)
    · exact hJ₁K e x fun h => hx1 (interior_subset h)
  have hJ₁η (x) : IsWithin σ J η x (J₁ 0 x) (J x) :=
    isWithin_mono hσ (by positivity) hδη (hJ₁δ.self_of_nhds x).1
  have hσ₁ (A : EndoField E X) (hA : IsAlmostComplexStructure A)
      (h : ∀ x, IsWithin σ J η x (A x) (J₁ 0 x))
      (h' : ∀ x ∉ O ∩ interior K₂, A x = J x) : σ.IsTamed A := by
    refine ⟨hA, fun x => ?_⟩
    by_cases hx : x ∈ K₂
    · exact hpos x hx _ (isWithin_mono hσ (by positivity) (by linarith [min_le_right ε ε₀])
        (isWithin_two_mul hσ (isWithin_symm (h x)) (hJ₁η x)))
    · rw [h' x fun h => hx (interior_subset h.2)]
      exact hσ x
  have hun : IsNearlyHolomorphic σ J u := by
    refine isNearlyHolomorphic_of_isWithin hσ hδ.le (by linarith) (fun p v w => ?_) huJ
      (fun _ => hJs.isAlmostComplexStructure.comp_self _) hJδ
    refine (mul_le_mul_of_nonneg_left ((hmK _ (huK p)).1 v w) hδ.le).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  obtain ⟨Ω₁, hΩ₁⟩ := hΩ.exists_of_isTamed hJ hJ₁0 hσ (hσ₁ _ hJ₁0 (fun x => isWithin_self hσ _ _ _)
    fun x hx => hJ₁C.self_of_nhds x fun h => hx ⟨hCO h.1, hK₁₂ h.2⟩) fun m =>
      hJ₁C.self_of_nhds _ fun h => disjoint_left.1 hCi h.1 (mem_range_self m)
  obtain ⟨N, J₂, C₂, c, Y, hC₂, hC₂i, hC₂O, hc', hcc, hY, hY0, hY1, hrig, hpath⟩ :=
    hch₁.exists_mapPath hw hJ hσ hi hc hu hun ((isHolomorphic_congr fun p =>
      (hJ₁u p).self_of_nhds).2 huJ) hJ₁ hΩ₁ hκ hκu hA hA' (hvel h0) (O := O ∩ interior K₂)
        (hO.inter isOpen_interior)
        (fun p => (huO p).imp fun q h => ⟨h.1, h.2, hK₁₂ (interior_subset (hKK₁ (huK q)))⟩)
        (C := C ∩ K₁) (hC.inter hK₁.isClosed) (hCi.mono_left inter_subset_left)
        (inter_subset_inter hCO hK₁₂) hJ₁C hη hσ₁
  obtain ⟨F, hF, hFY⟩ := exists_isMapField hJ hσ hC₂ hC₂i (hC₂O.trans inter_subset_left) hK₂
    (hC₂O.trans (inter_subset_right.trans interior_subset)) hc' hcc hη (fun t => (hpath t).2.1)
      (fun t x => isWithin_two_mul hσ (isWithin_symm ((hpath t).2.2.2.2.1 x)) (hJ₁η x))
        (fun t => (hpath t).2.2.1) hY
  have hF1 (v) := (hFY 1 v (hY1 v)).1
  obtain ⟨s, hs⟩ : ∃ s, HasSignFor (J₂ (c 1)) i closes u.toFun s := by
    obtain ⟨-, h1, h2, h3, -, h4, -⟩ := hpath 1
    obtain ⟨Ω₂, hΩ₂⟩ := hΩ.exists_of_isTamed hJ h1.isAlmostComplexStructure hσ h3 fun m =>
      h2.self_of_nhds _ fun h => disjoint_left.1 hC₂i h (mem_range_self m)
    have h5 := isBorderedCurve_of_isHolomorphic hi h1.isAlmostComplexStructure h3 h4 hu.2.2.1
    exact exists_hasSignFor h5 hcl (hΩ₂.isRealVolume h5.contMDiff) hrig
  refine ⟨F, s, { hF with isWithin t v x := isWithin_mono hσ (by positivity) (by
    linarith [min_le_left ε ε₀]) (hF.isWithin t v x) }, ?_, fun v => (hF1 v).trans (hF1 u).symm,
      hF1 u ▸ (hpath 1).2.2.2.1, hF1 u ▸ hs, fun t => ⟨?_, fun Q => ?_⟩⟩
  · refine eventually_iSup.2 fun Q => eventually_map.2 ?_
    have h1 := ((hFY 0 u (hpath 0).1).2 Q).filter_mono (prod_mono (pure_le_nhds 0) le_rfl)
    rw [pure_prod, eventually_map] at h1
    have h2 : ∀ᶠ q in 𝓝ˢ ({(0 : P)} ×ˢ range u.toFun), J₁ q.1 q.2 = J' q.1 q.2 := by
      refine eventually_nhdsSet_iff_forall.2 ?_
      rintro ⟨_, _⟩ ⟨rfl, p, rfl⟩
      exact hJ₁u p
    rw [isCompact_singleton.nhdsSet_prod_eq (isCompact_range u.continuous_toFun), nhdsSet_singleton]
      at h2
    obtain ⟨O₁, hO₁, U₁, hU₁, hOU⟩ := mem_prod_iff.1 h2
    obtain ⟨U, hU, huU, hUU₁⟩ := mem_nhdsSet_iff_exists.1 hU₁
    have h3 := hκ u Q
    rw [hκu] at h3
    filter_upwards [h1, h3 hO₁, (eventually_forall_mem Q hU fun p => huU ⟨p, rfl⟩).filter_mono
      inf_le_left] with q hq hqO hqU p
    rw [hq, hY0]
    exact hOU (a := (κ q.1, q.1.toFun p)) ⟨hqO, hUU₁ (hqU p)⟩
  · rw [(hFY t u (hpath t).1).1]
    exact (hpath t).2.2.2.2.2.1
  · filter_upwards [(hFY t u (hpath t).1).2 Q, (hpath t).2.2.2.2.2.2 Q] with q hq hq' hχ hqF
    exact hq' hχ (hq ▸ hqF)

end BareCurves

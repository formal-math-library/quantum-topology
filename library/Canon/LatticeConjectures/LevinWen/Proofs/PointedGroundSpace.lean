/-
The ground space of the Levin–Wen model of a pointed theory.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette
import Canon.Lemmas.LatticeConjectures.LevinWen.GaugeAveraging
import Canon.Lemmas.LatticeConjectures.LevinWen.GaugePhase
import Canon.Lemmas.LatticeConjectures.LevinWen.MonomialProjection
import Canon.LatticeConjectures.LevinWen.Proofs.PointedLoop
import Canon.Lemmas.LatticeConjectures.Quantum.GroundSpace

/-!
# The ground space of the pointed Levin–Wen model

In a pointed theory the operators `B_p^s` are gauge transformations at the face `p` times their
phases. So each plaquette operator is an orthogonal projection, and the ground states are the
vectors supported on the admissible configurations that every gauge transformation multiplies by
its phase.

## Main results

* `LatticeConjectures.Pointed.isStarProjection_plaquetteOp`: each plaquette operator is an
  orthogonal projection.
* `LatticeConjectures.Pointed.mem_groundSpace_levinWenHamiltonian_iff`: the ground states are
  the admissible vectors that gauge transformations multiply by their phases.
-/

namespace LatticeConjectures.Pointed

open FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] [Group M] {V E F : Type*} [Fintype D]
  [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F] {T : FusionTheory M} (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir})

omit [Group M] [Fintype F] [DecidableEq F] in
/-- The vertex projection multiplies a component by one or zero, as the configuration is
admissible at the vertex or not. -/
theorem vertexProj_apply (v : V) (ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (T.vertexProj Γ b v ψ).ofLp c = if T.IsAdmissibleAt Γ b.1 c v then ψ.ofLp c else 0 := by
  unfold FusionTheory.vertexProj
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, ite_mul, one_mul, zero_mul]



omit [Group M] [Fintype F] [DecidableEq F] in
/-- A vector is fixed by all vertex projections exactly when it vanishes at every configuration
that is not admissible at some vertex. -/
theorem forall_vertexProj_eq_self_iff (ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    (∀ v, T.vertexProj Γ b v ψ = ψ) ↔
      ∀ c : (x : E ⊕ V) → T.SiteBasis Γ x,
        (¬∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ.ofLp c = 0 := by
  constructor
  · intro h c hc
    obtain ⟨v, hv⟩ := not_forall.1 hc
    conv_lhs => rw [← h v]
    rw [vertexProj_apply, if_neg hv]
  · intro h v
    refine PiLp.ext fun c => ?_
    rw [vertexProj_apply]
    by_cases hv : T.IsAdmissibleAt Γ b.1 c v
    · rw [if_pos hv]
    · rw [if_neg hv, h c fun ha => hv (ha v)]

variable (hΓ : Γ.IsTrivalent)
  (hV : ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0)

include hV
omit [Fintype F] in
/-- The plaquette operator of a pointed theory is the average of the operators `B_p^s`. -/
theorem plaquetteOp_eq_average (p : F) :
    T.plaquetteOp Γ b p = (Fintype.card M : ℂ)⁻¹ • ∑ s, T.loopOp Γ b.1 p s := by
  simp [FusionTheory.plaquetteOp, qdim_eq_one hV]

include hΓ

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] in
/-- The phases of the gauge transformations at one face compose on the configurations that are
admissible at the vertices of that face. -/
theorem gaugePhase_mulSingle_mul (p : F) (s t : M) (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (hc : ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ b.1 c (Γ.vert d)) :
    gaugePhase Γ b.1 (assocPhase T) (Pi.mulSingle p (s * t)) (T.dartLabel Γ c) =
      gaugePhase Γ b.1 (assocPhase T) (Pi.mulSingle p s)
          (T.dartLabel Γ (gaugeConfig Γ hV (Pi.mulSingle p t) c)) *
        gaugePhase Γ b.1 (assocPhase T) (Pi.mulSingle p t) (T.dartLabel Γ c) := by
  rw [Pi.mulSingle_mul]
  refine gaugePhase_mul hΓ b.2 (assocPhase_pentagon hV) (assocPhase_one_left hV)
    (assocPhase_one_middle hV) (assocPhase_one_right hV) _ _ _ fun r hr hd => ?_
  obtain ⟨d, hd, hne⟩ := hd
  have hp : Γ.face d = p := by
    by_contra hne'
    simp [hne'] at hne
  exact label_root_eq_mul b.2 (dartLabel_flip Γ hV c) hr
    ((isAdmissibleAt_iff Γ hV hΓ b.2 c r).1 (hd ▸ hc d hp))

omit [Fintype F] in
/-- The plaquette operator of a pointed theory is an orthogonal projection. -/
theorem isStarProjection_plaquetteOp (p : F) : IsStarProjection (T.plaquetteOp Γ b p) := by
  rw [plaquetteOp_eq_average Γ b hV]
  exact LevinWen.isStarProjection_average
    (P := fun c => ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ b.1 c (Γ.vert d))
    (act := fun s => gaugeConfig Γ hV (Pi.mulSingle p s))
    (phase := fun s c => gaugePhase Γ b.1 (assocPhase T) (Pi.mulSingle p s) (T.dartLabel Γ c))
    (fun c => by rw [Pi.mulSingle_one, gaugeConfig_one])
    (fun s t c => by rw [Pi.mulSingle_mul, gaugeConfig_gaugeConfig])
    (fun s c => forall₂_congr fun d _ => isAdmissibleAt_gaugeConfig Γ hV hΓ b.2 _ c _)
    (fun s t c hc => gaugePhase_mulSingle_mul Γ b hΓ hV p s t c hc)
    (loopOp_single hV Γ hΓ b.2 p)

omit [Fintype F] in
/-- A vector on the admissible configurations is fixed by the plaquette operator of `p` exactly
when every gauge transformation at `p` multiplies it by its phase. -/
theorem plaquetteOp_apply_eq_self_iff (p : F)
    {ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hψ : ∀ c : (x : E ⊕ V) → T.SiteBasis Γ x,
      (¬∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ.ofLp c = 0) :
    T.plaquetteOp Γ b p ψ = ψ ↔
      ∀ s c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
        ψ.ofLp (gaugeConfig Γ hV (Pi.mulSingle p s) c) =
          gaugePhase Γ b.1 (assocPhase T) (Pi.mulSingle p s) (T.dartLabel Γ c) * ψ.ofLp c := by
  rw [plaquetteOp_eq_average Γ b hV]
  exact LevinWen.average_apply_eq_self_iff
    (P := fun c => ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ b.1 c (Γ.vert d))
    (act := fun s => gaugeConfig Γ hV (Pi.mulSingle p s))
    (phase := fun s c => gaugePhase Γ b.1 (assocPhase T) (Pi.mulSingle p s) (T.dartLabel Γ c))
    (fun c => by rw [Pi.mulSingle_one, gaugeConfig_one])
    (fun s t c => by rw [Pi.mulSingle_mul, gaugeConfig_gaugeConfig])
    (fun s c => forall₂_congr fun d _ => isAdmissibleAt_gaugeConfig Γ hV hΓ b.2 _ c _)
    (fun s t c hc => gaugePhase_mulSingle_mul Γ b hΓ hV p s t c hc)
    (loopOp_single hV Γ hΓ b.2 p)
    (R := fun c => ∀ v, T.IsAdmissibleAt Γ b.1 c v) (fun c hc d _ => hc _)
    (fun s c => forall_congr' fun v => isAdmissibleAt_gaugeConfig Γ hV hΓ b.2 _ c v) hψ

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] in
/-- If gauge transformations at single faces multiply a vector on the admissible configurations
by their phases, so do all gauge transformations. -/
theorem apply_gaugeConfig_of_mulSingle {ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hψ : ∀ p s c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      ψ.ofLp (gaugeConfig Γ hV (Pi.mulSingle p s) c) =
        gaugePhase Γ b.1 (assocPhase T) (Pi.mulSingle p s) (T.dartLabel Γ c) * ψ.ofLp c)
    (S : Finset F) : ∀ g : F → M, (∀ p ∉ S, g p = 1) → ∀ c,
      (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ.ofLp (gaugeConfig Γ hV g c) =
        gaugePhase Γ b.1 (assocPhase T) g (T.dartLabel Γ c) * ψ.ofLp c := by
  induction S using Finset.induction_on with
  | empty =>
    intro g hg c _
    obtain rfl : g = 1 := funext fun p => hg p (Finset.notMem_empty p)
    rw [gaugeConfig_one, gaugePhase_one (assocPhase_one_left hV) (assocPhase_one_middle hV)
      (assocPhase_one_right hV), Circle.coe_one, one_mul]
  | insert p S hp ih =>
    intro g hg c hc
    have hgg : g = Pi.mulSingle p (g p) * Function.update g p 1 := by
      funext q
      rcases eq_or_ne q p with rfl | hq
      · simp
      · simp [hq]
    have hsupp : ∀ q ∉ S, Function.update g p 1 q = 1 := fun q hq => by
      rcases eq_or_ne q p with rfl | hne
      · simp
      · simp [hne, hg q (by simp [hne, hq])]
    rw [hgg, ← gaugeConfig_gaugeConfig, hψ p (g p) _ fun v =>
      (isAdmissibleAt_gaugeConfig Γ hV hΓ b.2 _ c v).2 (hc v), ih _ hsupp c hc,
      gaugePhase_mul_of_flat hΓ b.2 (assocPhase_pentagon hV) (assocPhase_one_left hV)
        (assocPhase_one_middle hV) (assocPhase_one_right hV) _ _
        ((forall_isAdmissibleAt_iff Γ hV hΓ b.2 c).1 hc),
      Circle.coe_mul, mul_assoc]
    rfl

/-- The ground states of the Levin–Wen model of a pointed theory are the vectors on the
admissible configurations that every gauge transformation multiplies by its phase. -/
theorem mem_groundSpace_levinWenHamiltonian_iff
    (ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ψ ∈ Quantum.groundSpace (T.levinWenHamiltonian Γ b) ↔
      (∀ c : (x : E ⊕ V) → T.SiteBasis Γ x,
        (¬∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ.ofLp c = 0) ∧
      ∀ g c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ.ofLp (gaugeConfig Γ hV g c) =
        gaugePhase Γ b.1 (assocPhase T) g (T.dartLabel Γ c) * ψ.ofLp c := by
  have hfix : ∀ ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x),
      ((∀ v, T.vertexProj Γ b v ψ = ψ) ∧ ∀ p, T.plaquetteOp Γ b p ψ = ψ) ↔
        (∀ c : (x : E ⊕ V) → T.SiteBasis Γ x,
          (¬∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ.ofLp c = 0) ∧
        ∀ g c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ.ofLp (gaugeConfig Γ hV g c) =
          gaugePhase Γ b.1 (assocPhase T) g (T.dartLabel Γ c) * ψ.ofLp c := fun ψ => by
    rw [forall_vertexProj_eq_self_iff]
    refine and_congr_right fun hψ => ⟨fun h g c hc => ?_, fun h p => ?_⟩
    · exact apply_gaugeConfig_of_mulSingle Γ b hΓ hV
        (fun p => (plaquetteOp_apply_eq_self_iff Γ b hΓ hV p hψ).1 (h p))
        Finset.univ g (fun p hp => absurd (Finset.mem_univ p) hp) c hc
    · exact (plaquetteOp_apply_eq_self_iff Γ b hΓ hV p hψ).2 fun s c => h _ c
  let c₀ : (x : E ⊕ V) → T.SiteBasis Γ x :=
    configOf Γ (fun _ => 1) fun _ => by rw [dual_eq hV, inv_one]
  obtain ⟨φ, hφ, hφ'⟩ := GaugeAveraging.exists_ne_zero_fixed
    (adm := fun c => ∀ v, T.IsAdmissibleAt Γ b.1 c v) (act := gaugeConfig Γ hV)
    (phase := fun g c => ((gaugePhase Γ b.1 (assocPhase T) g (T.dartLabel Γ c) : Circle) : ℂ))
    (fun c _ => gaugeConfig_one Γ hV c) (fun g h c _ => (gaugeConfig_gaugeConfig Γ hV g h c).symm)
    (fun g c hc v => (isAdmissibleAt_gaugeConfig Γ hV hΓ b.2 g c v).2 (hc v))
    (fun g c _ => Circle.norm_coe _)
    (fun g h c hc => by
      rw [gaugePhase_mul_of_flat hΓ b.2 (assocPhase_pentagon hV) (assocPhase_one_left hV)
        (assocPhase_one_middle hV) (assocPhase_one_right hV) g h
        ((forall_isAdmissibleAt_iff Γ hV hΓ b.2 c).1 hc), Circle.coe_mul]
      rfl)
    (c₀ := c₀) ((forall_isAdmissibleAt_iff Γ hV hΓ b.2 c₀).2 (isCrossingFlat_one Γ))
    fun g hg => by
      have h1 : gauge Γ g (1 : D → M) = 1 := congrArg (T.dartLabel Γ) hg
      exact congrArg (fun z : Circle => (z : ℂ)) (gaugePhase_eq_one_of_gauge_one hΓ b.2
        (assocPhase_one_left hV) (assocPhase_one_middle hV) (assocPhase_one_right hV) h1)
  exact (mem_groundSpace_neg_sum_sub_sum_iff
    (isStarProjection_vertexProj (T := T) (Γ := Γ) (b := b))
    (isStarProjection_plaquetteOp Γ b hΓ hV) ⟨φ, hφ, (hfix φ).2 hφ'⟩ ψ).trans (hfix ψ)

end LatticeConjectures.Pointed

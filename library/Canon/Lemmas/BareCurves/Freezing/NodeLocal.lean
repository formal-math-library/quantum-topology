/-
Near a transverse curve with a node the structures that depend on the map are joined with a path.
-/
import Canon.Lemmas.BareCurves.Exact.ChartCurves
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.Freezing.ComposedTemplates
import Canon.Lemmas.BareCurves.Freezing.NodeRigidCurves
import Canon.Lemmas.BareCurves.Freezing.NodeSecond
import Canon.Lemmas.BareCurves.Freezing.Trim
import Canon.Lemmas.BareCurves.PathLevel.MixedChange

/-!
# From structures that depend on the map to a path of structures

The almost complex structure of an equation may depend on the time and on the map, by way of
finitely many numbers.  Near a transverse solution with a node, such structures are joined with
structures that depend on the time only.  On the way all other solutions nearby are clean, and in
the end the solution is a crossing.

## Main result

* `BareCurves.IsTamedFamily.exists_nodePath`: **the path**.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The solutions near `u`** are nearly holomorphic at all nearby times. -/
private theorem eventually_isNearlyHolomorphic {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → EndoField E X} {t : ℝ} (hJ : IsAlmostComplexStructure (J t))
    (hσ : (σ t).IsTamed (J t)) {J' : ℝ × P → EndoField E X} (hJ' : IsSmoothFamily J' 0) {L : Set X}
    {u : BareMap L} {ε ε₁ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < ε₁)
    (huJ : ∀ p, IsWithin (σ t) (J t) ε (u.toFun p) (J' 0 (u.toFun p)) (J t (u.toFun p)))
    (hu : ∀ p, ∀ᶠ q : ℝ × X in 𝓝 (t, u.toFun p),
      ∀ B : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2,
        IsWithin (σ t) (J t) ε₁ q.2 B (J t q.2) →
          IsWithin (σ q.1) (J q.1) (1 / 2) q.2 B (J q.1 q.2) ∧
            ∀ v, (σ q.1).toFun q.2 ![v, J q.1 q.2 v] ≤ 4 * (σ q.1).toFun q.2 ![v, B v])
    (Q : Finset u.carrier) : ∀ᶠ q in 𝓝 (0 : ℝ × P) ×ˢ u.exactApproach Q,
      q.2.1.IsHolomorphic (fun _ => J' q.1) →
        IsNearlyHolomorphic (σ (t + q.1.1)) (J (t + q.1.1)) q.2.1 := by
  obtain ⟨O, hO, hJO, hs⟩ := hJ'
  have h1 : ∀ᶠ q in 𝓝ˢ ({(0 : ℝ × P)} ×ˢ range u.toFun), let s := t + q.1.1
      IsWithin (σ s) (J s) (1 / 2) q.2 (J' q.1 q.2) (J s q.2) ∧
        ∀ v, (σ s).toFun q.2 ![v, J s q.2 v] ≤ 4 * (σ s).toFun q.2 ![v, J' q.1 q.2 v] := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨_, _⟩ ⟨rfl, p, rfl⟩
    have h2 : Tendsto (fun q : (ℝ × P) × X => (t + q.1.1, q.2)) (𝓝 (0, u.toFun p))
        (𝓝 (t, u.toFun p)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h2.eventually (hu p), eventually_isWithin_of_lt hJ hσ
      (hs.contMDiffAt (prod_mem_nhds hO univ_mem)) hε hε₁ (huJ p)] with q hq hq' using hq _ hq'
  rw [isCompact_singleton.nhdsSet_prod_eq (isCompact_range u.continuous_toFun), nhdsSet_singleton]
    at h1
  obtain ⟨O₁, hO₁, U₁, hU₁, hOU⟩ := mem_prod_iff.1 h1
  obtain ⟨U, hU, huU, hUU₁⟩ := mem_nhdsSet_iff_exists.1 hU₁
  filter_upwards [prod_mem_prod (inter_mem hO hO₁)
    (eventually_forall_mem Q hU fun p => huU ⟨p, rfl⟩)] with q hq hqJ
  exact isNearlyHolomorphic_of_forall hqJ (fun p => (hJO _ hq.1.1).comp_self _)
    fun p => @hOU (q.1, q.2.1.toFun p) ⟨hq.1.2, hUU₁ (hq.2 p)⟩

variable [T2Space X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

section Chart

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} [FiniteDimensional ℝ P]
  {J' : ℝ × P → EndoField E X} {u : BareMap (range i)} {d : ℕ} {r : ℝ} {y : (Fin d → ℝ) → ℝ × P}
  {v : (Fin d → ℝ) → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- **From a function of maps to a path of structures**, near a curve with a node: the structures
have more parameters on the way. -/
private theorem IsChart.exists_nodeMapPath (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hcl : IsSpinTest closes) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hr : ∀ e m v v', threefoldDeriv (E := E) i m v =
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
      range (curveDeriv (E := E) u.toFun p)) {O : Set X} (hO : IsOpen O)
    (huO : ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O \ range i) {C : Set X} (hC : IsClosed C)
    (hCi : Disjoint C (range i)) (hCO : C ⊆ O)
    (hJC : ∀ᶠ e in 𝓝 (0 : P), ∀ x ∉ C, J' (0, e) x = J' 0 x) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ x ∈ O, ∀ A : E →L[ℝ] E, IsWithin σ J ε x A 0 → ∀ v : E, v ≠ 0 →
      0 < σ.toFun x ![v, conjugateStructure (structureAt (J' 0) x) A v]) :
    ∃ (N k : ℕ) (R : Fin N → EndoField E X) (g : Fin k → X → ℝ)
      (F : ℝ × ℝ × P × (Fin k → ℝ) → P × (Fin N → ℝ)) (c b : Fin N → ℝ),
      (∀ j x, IsSmoothEndoAt (R j) x) ∧
      (∃ C ⊆ O, IsCompact C ∧ Disjoint C (range i) ∧ ∀ j, ∀ x ∉ C, R j x = 0) ∧
      (∀ j, Continuous (g j)) ∧ Continuous F ∧ (∀ a, F (0, a) = (a.2.1, 0)) ∧
      (∀ a, F (1, a) = (0, c + a.1 • b)) ∧
      (∀ x, (F (x, 0)).1 = 0 ∧ ∀ p, IsWithin σ J ε p (∑ j, (F (x, 0)).2 j • R j p) 0) ∧
      (∀ t, IsCrossingFor closes
        (fun s => movedField R (J' (s - t, 0)) (c + (s - t) • b)) i t u) ∧
      ∀ x Q, ∀ᶠ q in 𝓝 x ×ˢ (𝓝 0 ×ˢ nearly σ J u Q),
        eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.2.1.carrier →
          let a := F (q.1, q.2.1, κ q.2.1 q.2.2.1, peakChange g u q.2.2.1)
          q.2.2.1.IsHolomorphic (fun _ => movedField R (J' (q.2.1, a.1)) a.2) →
            IsClean E q.2.2.1 ∨ q.2.1 = 0 ∧ u.IsIsomorphic q.2.2.1 := by
  have h0 := mem_ball_self (x := (0 : Fin d → ℝ)) h.pos
  obtain ⟨hy0, hθ, hvu⟩ := h.apply_zero
  have hJs : IsSmoothFamily J' 0 := hy0 ▸ (h.isSheetFamily 0 h0).1 hv.choose
  have huJ : u.IsHolomorphic fun _ => J' 0 := (hy0 ▸ h.isHolomorphic 0 h0).comp hθ hvu fun _ =>
    hJs.isAlmostComplexStructure.comp_self
  obtain ⟨⟨η, hη', hη⟩, m, f, q, B, hq, hB, hB0, hB1, hrig, hiso⟩ := h.exists_isNodeRigidFor hw hJ
    hσ hi hc hr hu hσ' hΩ hκ0 hκ hκ' hA hG hv
  obtain ⟨N, k, R, g, q', l, c, b, B', hR, ⟨C₁, hC₁O, hC₁, hC₁i, hRC₁⟩, hq', hgf, hc', hB', hc0,
    hB'0, hB'1, hcross, hpath⟩ := IsNodeRigidFor.exists_path hw hJ hσ hcl hi hc hu hη hη' hJs hσ' hΩ
      huJ hO huO hC hCi hCO hJC hq hrig hε
  let s (x : ℝ) : ℝ := max 0 (min 1 (2 * x))
  let s' (x : ℝ) : ℝ := max 0 (min 1 (2 * x - 1))
  have hs : Continuous s := by fun_prop
  have hs' : Continuous s' := by fun_prop
  let ρ : (Fin k → ℝ) →L[ℝ] Fin m → ℝ := .pi fun j => .proj (l j)
  let F (a : ℝ × ℝ × P × (Fin k → ℝ)) : P × (Fin N → ℝ) :=
    ((B (s a.1)).1 a.2.2.1 + (B (s a.1)).2 (a.2.1, ρ a.2.2.2) - (B 1).2 (a.2.1, ρ a.2.2.2) +
      (B' (s' a.1) (a.2.1, a.2.2.2)).1.2, c (s' a.1) + (B' (s' a.1) (a.2.1, a.2.2.2)).2)
  have hF {x : ℝ} (hx : x ≤ 1 / 2) (a) :
      F (x, a) = ((B (s x)).1 a.2.1 + (B (s x)).2 (a.1, ρ a.2.2), 0) := by
    have h1 : s' x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp only [F, h1, hB'0, hc0]
    exact Prod.ext (sub_add_cancel _ _) (add_zero 0)
  have hF' {x : ℝ} (hx : 1 / 2 ≤ x) (a) : F (x, a) =
      ((B' (s' x) (a.1, a.2.2)).1.2, c (s' x) + (B' (s' x) (a.1, a.2.2)).2) := by
    have h1 : s x = 1 := by
      simp only [s, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * x), max_eq_right zero_le_one]
    simp only [F, h1, hB1]
    simp
  refine ⟨N, k, R, g, F, c 1, b, hR, ⟨C₁, hC₁O, hC₁, hC₁i, hRC₁⟩, fun j =>
    (hq'.contMDiff j).continuous, by fun_prop, fun a => ?_, fun a => ?_, fun x => ?_, hcross,
    fun x Q => ?_⟩
  · rw [hF (by norm_num), show s 0 = 0 by simp [s], hB0]
    simp
  · rw [hF' (by norm_num), show s' 1 = 1 by norm_num [s'], hB'1]
    simp
  · have h1 : F (x, 0) = (0, c (s' x)) := by simp [F, Prod.mk_zero_zero]
    rw [h1]
    exact ⟨rfl, (hpath _).2.2.2.1⟩
  have hRi (e : ℝ × P) (a : Fin N → ℝ) (p : M) : movedField R (J' e) a (i p) = J' e (i p) :=
    movedField_eq fun j => .inr (hRC₁ j _ fun h => disjoint_left.1 hC₁i h (mem_range_self p))
  have hσ₁ (t) : σ.IsTamed (movedField R (J' 0) (c t)) :=
    ⟨(hpath t).2.1.isAlmostComplexStructure, fun p v hv => by
      by_cases hp : p ∈ C₁
      · exact hpos p (hC₁O hp) _ ((hpath t).2.2.2.1 p) v hv
      · rw [movedField_eq fun j => .inr (hRC₁ j p hp)]
        exact hσ' p v hv⟩
  have huJ₁ (t) : u.IsHolomorphic fun _ => movedField R (J' 0) (c t) :=
    (isHolomorphic_congr fun p => (hpath t).2.2.1 p).2 huJ
  have hr' (e : (ℝ × P) × (Fin N → ℝ)) (p v v') (h : threefoldDeriv (E := E) i p v =
      structureAt (movedField R (J' e.1) e.2) (i p) (threefoldDeriv i p v')) : v = 0 :=
    hr e.1 p v v' (h.trans
      (congrArg (fun A : E →L[ℝ] E => A (threefoldDeriv i p v')) (hRi e.1 e.2 p)))
  have h1 : Continuous fun x => (((0 : ℝ × P), c (s' x)), B' (s' x)) := by fun_prop
  filter_upwards [((hs.tendsto x).prodMap tendsto_id).eventually (hiso (s x) Q),
    ((h1.tendsto x).prodMap tendsto_id).eventually ((hpath (s' x)).2.2.2.2.eventually_isIsomorphic
      hw hJ hσ hi hc hr' hu hη (hpath _).2.1 (hσ₁ _) (huJ₁ _) hq' Q)] with x hx hx' hχ a hxJ
  obtain h2 | h2 := le_total x.1 (1 / 2)
  · refine hx hχ ?_
    have h3 : ρ (peakChange g u x.2.2.1) = peakChange f u x.2.2.1 := funext fun j => by
      simp only [ρ, peakChange, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply, hgf]
    rw [show a = _ from hF h2 _, movedField_zero, h3] at hxJ
    exact hxJ
  · refine hx' (huJ₁ _) hχ ?_
    have h3 (z) : (0 : ℝ × P) + (B' (s' x.1) z).1 = (z.1, (B' (s' x.1) z).1.2) :=
      (zero_add _).trans (Prod.ext ((hpath _).1 z) rfl)
    rw [show a = _ from hF' h2 _] at hxJ
    simp only [Prod.map_fst, Prod.map_snd, id_eq, Prod.fst_add, Prod.snd_add, h3]
    exact hxJ

end Chart

variable [SecondCountableTopology X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] in
/-- Two successive small moves. -/
private theorem isWithin_add_mul {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hσ : σ.IsTamed J) {x : X} {A B C : E →L[ℝ] E} {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ 1)
    (hB : IsWithin σ J δ x B 0) (hA : IsWithin σ J ((ε - δ) / 2) x A 0) (hC : C = B + A * (1 + B)) :
    IsWithin σ J ε x C 0 := by
  have hε' : 0 ≤ (ε - δ) / 2 := by linarith
  rw [isWithin_zero_iff_structureNorm hσ hδ] at hB
  rw [isWithin_zero_iff_structureNorm hσ hε'] at hA
  refine (isWithin_zero_iff_structureNorm hσ (hδ.trans hδε)).2 fun v => ?_
  have h1 : C v = B v + A (v + B v) := congrArg (fun L : E →L[ℝ] E => L v) hC
  have h2 := map_add_le_add (structureNorm hσ x) v (B v)
  have h3 := apply_nonneg (structureNorm hσ x) v
  have h4 := hB v
  rw [h1]
  refine (map_add_le_add (structureNorm hσ x) _ _).trans ((add_le_add h4 (hA _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h4 _)) hε',
    mul_le_mul_of_nonneg_right (hδε.trans hε) h3]

/-- **From structures that depend on the map to a path of structures**, near a transverse curve `u`
with a node.  The structures `J₀ s`, moved by the templates `R` with the coefficients `κ s v`, are
joined with structures that depend on the time `s` only.  All the way the solutions near `u` are
clean, but for `u` itself, and in the end `u` is a crossing. -/
theorem IsTamedFamily.exists_nodePath {closes : C(Circle, OrientedFrameBundle o) → Prop}
    (h : IsTamedFamily w σ J J₀ i) (hcl : IsSpinTest closes) {O : Set X} (hO : IsOpen O)
    (hOi : Disjoint O (range i)) {t δ ε ε₁ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε) (hε : ε ≤ 1 / 2000)
    (hε₁ : 20 * ε < ε₁) (hJ₀ : ∀ x, IsWithin (σ t) (J t) ε x (J₀ t x) (J t x))
    (hpos : ∀ x ∈ O, ∀ B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsWithin (σ t) (J t) ε₁ x B (J t x) → ∀ v ≠ 0, 0 < (σ t).toFun x ![v, B v])
    {u : BareMap (range i)} (hu : ∀ p, ∀ᶠ q : ℝ × X in 𝓝 (t, u.toFun p),
      ∀ B : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2,
        IsWithin (σ t) (J t) ε₁ q.2 B (J t q.2) →
          IsWithin (σ q.1) (J q.1) (1 / 2) q.2 B (J q.1 q.2) ∧
            ∀ v, (σ q.1).toFun q.2 ![v, J q.1 q.2 v] ≤ 4 * (σ q.1).toFun q.2 ![v, B v])
    (hdef : defects (E := E) i u.toFun 1 = ∅) (hnode : (nodes i u.toFun).Nonempty)
    (huO : ∀ p, (connectedComponent p ∩ u.toFun ⁻¹' O).Nonempty) {m : ℕ}
    {R : Fin m → EndoField E X} {W : Fin m → Set X} (hR : IsWindowed (range i) O R W)
    {κ : ℝ → BareMap (range i) → Fin m → ℝ} (hκ : IsMapContinuous σ J (range i) κ)
    (hκu : ∀ p, IsWithin (σ t) (J t) δ (u.toFun p) (∑ j, κ t u j • R j (u.toFun p)) 0) {d : ℕ}
    {r : ℝ} {y : (Fin d → ℝ) → ℝ × (Fin m → ℝ)} {v : (Fin d → ℝ) → BareMap (range i)}
    {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}
    (hch : IsChart i u (fun e _ => movedField R (J₀ (t + e.1)) (κ t u + e.2)) r y v θ)
    (hv : Nonempty u.carrier → ∃ p ∈ (𝓡∂ 2).interior u.carrier, ∀ x : E, ∃ a,
      x - familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∈
        range (curveDeriv (E := E) u.toFun p))
    {B : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hB : HasFDerivWithinAt (fun z => κ t u + (y z).2 - κ (t + (y z).1) (v z)) B
      {z | (nodes i (v z).toFun).Nonempty} 0)
    (hG : ∀ a ≠ 0, B a = 0 →
      IsMovingNode i u.toFun (familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a)) :
    ∃ (N : ℕ) (T : Fin N → EndoField E X) (K : ℝ → ℝ → BareMap (range i) → Fin N → ℝ)
      (c : ℝ → Fin N → ℝ), IsWindowed (range i) O T (fun _ => univ) ∧
      IsMapContinuous (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) (fun x => K x.1 x.2) ∧
      ContDiff ℝ ∞ c ∧ (∀ s v, K 1 s v = c s) ∧
      (∀ x y, IsWithin (σ t) (J t) ε y (∑ j, K x t u j • T j y) 0) ∧
      (∀ P, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
        eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
          (∀ p, ∑ j, K 0 q.1 q.2.1 j • T j (q.2.1.toFun p) =
            ∑ j, κ q.1 q.2.1 j • R j (q.2.1.toFun p)) ∧
          ∀ x ∈ Icc (0 : ℝ) 1,
            q.2.1.IsHolomorphic (fun _ => movedField T (J₀ q.1) (K x q.1 q.2.1)) →
              IsClean E q.2.1 ∨ q.1 = t ∧ u.IsIsomorphic q.2.1) ∧
      IsCrossingFor closes (fun s => movedField T (J₀ s) (c s)) i t u := by
  have hJ := (h.isSmoothFamily t).isAlmostComplexStructure
  have hσ := h.isTamed t
  have hc := h.isClosed_range
  have p₀ := hnode.some
  -- the templates
  obtain ⟨δ', hδ', hδ'ε⟩ := exists_between hδε
  have hδ'0 : 0 < δ' := hδ.trans_lt hδ'
  obtain ⟨R', hR', hRR', hR'δ⟩ := hR.exists_trimmed hJ hσ u.continuous_toFun hδ hδ' hκu
  let J' (e : ℝ × (Fin m → ℝ)) : EndoField E X := movedField R' (J₀ (t + e.1)) (κ t u + e.2)
  have hJ' : IsSmoothFamily J' 0 := by
    have h1 := hR'.isTemplate.isSmoothFamily_movedField (h.isSmoothFamily' t) fun x =>
      isUnit_one_add_of_isWithin hσ hδ'0.le (by linarith) (hR'δ x)
    let g (e : ℝ × (Fin m → ℝ)) : ℝ × (Fin m → ℝ) := (t + e.1, κ t u + e.2)
    have h2 : g 0 = (t, κ t u) := by simp [g]
    exact IsSmoothFamily.comp (g := g) (h2 ▸ h1) univ_mem (by fun_prop)
  have hJ'0 := hJ'.isAlmostComplexStructure
  have hJ'i (e) (p : M) : J' e (i p) = J₀ (t + e.1) (i p) := by
    obtain ⟨C, -, hC, hRC⟩ := hR'.isTemplate.exists_support
    exact movedField_eq fun j => .inr (hRC j _ fun h => disjoint_left.1 hC h (mem_range_self p))
  -- the structures are near `J t`
  have hsmall {x} {A : E →L[ℝ] E} (hA : IsWithin (σ t) (J t) ((ε - δ') / 2) x A 0) :
      IsWithin (σ t) (J t) (20 * ε) x (conjugateStructure (E := E) (structureAt (J' 0) x) A)
        (J t x) := by
    have h1 : structureAt (J' 0) x = conjugateStructure (structureAt (J₀ t) x)
        (∑ j, κ t u j • structureAt (R' j) x) := by
      simp [J', movedField, structureAt]
    have h2 := isWithin_add_mul hσ hδ'0.le hδ'ε.le (by linarith) (hR'δ x) hA rfl
    rw [h1, conjugateStructure_conjugateStructure_eq]
    exact (isWithin_conjugateStructure_conjugateStructure hJ hσ
      ((h.isSmoothFamily' t).isAlmostComplexStructure.comp_self x) (hδ'0.trans hδ'ε).le hε (hJ₀ x)
        h2 h2 (isWithin_self hσ 0 _ _)).1
  have hJ'ε (x) : IsWithin (σ t) (J t) (20 * ε) x (J' 0 x) (J t x) := by
    have h1 := hsmall (A := 0) (isWithin_self hσ _ x 0)
    rwa [conjugateStructure_zero] at h1
  have hσ' : (σ t).IsTamed (J' 0) := ⟨hJ'0, fun x v hv => by
    by_cases hx : x ∈ O
    · exact hpos x hx _ (isWithin_mono hσ (by linarith) hε₁.le (hJ'ε x)) v hv
    · have h1 : J' 0 x = J₀ t x := (movedField_eq fun j => .inr <| by
        obtain ⟨C, -, hC, hRC⟩ := hR'.exists_support j
        exact hRC x fun h => hx (hC h).2).trans (by simp)
      rw [h1]
      exact h.isTamed' t x v hv⟩
  obtain ⟨Ω, hΩ⟩ := h.exists_isRealVolumeForm t
  obtain ⟨Ω', hΩ'⟩ := hΩ.exists_of_isTamed hJ hJ'0 hσ hσ' fun p => by
    rw [hJ'i, ← h.apply_eq]
    simp
  -- the chart
  obtain ⟨r', -, hch'⟩ := hch.exists_congr hJ' fun p => by
    filter_upwards [continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 hRR' _ ⟨p, rfl⟩)]
      with q hq
    exact congrArg (conjugateStructure _) (Finset.sum_congr rfl fun j _ => congrArg _ (hq j))
  obtain ⟨hy0, hθ, hvu⟩ := hch'.apply_zero
  have huJ : u.IsHolomorphic fun _ => J' 0 := (hy0 ▸ hch'.isHolomorphic 0
    (mem_ball_self hch'.pos)).comp hθ hvu fun _ => hJ'0.comp_self
  have hui (p) : Injective (curveDeriv (E := E) u.toFun p) :=
    (injective_curveDeriv_or_eq_zero fun b =>
      huJ.curveDeriv_turn (hJ'0.comp_self _) b).resolve_right fun hp =>
        hdef.le (⟨p, rfl, hp⟩ : {p} ∈ defects (E := E) i u.toFun 1)
  -- the function of maps has the same values at isomorphic solutions
  let κ' (τ : ℝ) (v : BareMap (range i)) : Fin m → ℝ := κ (t + τ) v - κ t u
  have hnear := eventually_isNearlyHolomorphic hJ hσ hJ' (by linarith) hε₁ (fun p => hJ'ε _) hu
  have hκ0 : κ' 0 (v 0) = 0 := by
    have h1 : pure ((0 : ℝ × (Fin m → ℝ)), (⟨v 0, θ 0⟩ : Σ v : BareMap (range i),
        u.carrier → v.carrier)) ≤ 𝓝 0 ×ˢ u.exactApproach ∅ := by
      rw [← prod_pure_pure]
      exact prod_mono (pure_le_nhds _) (BareMap.pure_le_exactApproach hθ hvu ∅)
    have h2 := eventually_pure.1 ((hnear ∅).filter_mono h1)
      (hy0 ▸ hch'.isHolomorphic 0 (mem_ball_self hch'.pos))
    have h3 : IsNearlyHolomorphic (σ t) (J t) (v 0) := by simpa using h2
    have h4 : κ t u = κ t (v 0) := hκ.eq_of_isIsomorphic ⟨θ 0, hθ, hvu⟩ h3
    simp [κ', h4]
  have hκt (Q) : Tendsto (fun q => κ' q.1 q.2.1) (𝓝 0 ×ˢ nearly (σ t) (J t) u Q) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => t + τ) (𝓝 0) (𝓝 t) :=
      Continuous.tendsto' (by fun_prop) _ _ (add_zero t)
    have h2 := ((hκ t u Q).comp (h1.prodMap tendsto_id)).sub_const (κ t u)
    rwa [sub_self] at h2
  have hκ' (Q) : ∀ᶠ q in 𝓝 (0 : ℝ × (Fin m → ℝ)) ×ˢ nearly (σ t) (J t) u Q,
      q.2.1.IsHolomorphic (fun _ => J' q.1) → ∀ v : BareMap (range i), v.IsIsomorphic q.2.1 →
        κ' q.1.1 v = κ' q.1.1 q.2.1 := by
    filter_upwards [(hnear Q).filter_mono (prod_mono le_rfl inf_le_left)] with q hq hqJ v' hv'
    exact congrArg (· - κ t u) (hκ.eq_of_isIsomorphic hv' (hq hqJ))
  have hB' : HasFDerivWithinAt (fun z => (y z).2 - κ' (y z).1 (v z)) B
      {z | (nodes i (v z).toFun).Nonempty} 0 := by
    refine hB.congr_of_eventuallyEq (.of_forall fun z => ?_) ?_ <;> simp only [κ'] <;> abel
  -- the supports
  choose C hC hCO hRC using hR'.exists_support
  have hCO' : ⋃ j, C j ⊆ O := iUnion_subset fun j x hx => (hCO j hx).2
  obtain ⟨p₁, -, hp₁⟩ := hv ⟨p₀⟩
  obtain ⟨N, k, R₂, g, F, c, b, hR₂, ⟨C₂, hC₂O, hC₂, hC₂i, hRC₂⟩, hg, hF, hF0, hF1, hFu, hcross,
    hiso⟩ := hch'.exists_nodeMapPath h.isSmoothEmbedding hJ hσ hcl (h.isLagrangianEmbedding t) hc
      (fun e p v v' hv => eq_zero_of_threefoldDeriv_eq (h.isLagrangianEmbedding _) (h.isTamed' _)
        (hv.trans (congrArg (fun A : E →L[ℝ] E => A (threefoldDeriv i p v')) (hJ'i e p)))) hui hσ'
      hΩ' hκ0 hκt hκ' hB' hG ⟨p₁, hp₁⟩ hO (fun p => (huO p).imp fun q hq => ⟨hq.1, hq.2, fun h =>
        disjoint_left.1 hOi hq.2 h⟩) (isCompact_iUnion hC).isClosed (hOi.mono_left hCO') hCO'
      (.of_forall fun e x hx => by
        have h1 (e : ℝ × (Fin m → ℝ)) : J' e x = J₀ (t + e.1) x :=
          movedField_eq fun j => .inr (hRC j x fun h => hx (mem_iUnion_of_mem j h))
        exact (h1 (0, e)).trans (h1 0).symm) (half_pos (sub_pos.2 hδ'ε)) fun x hx A hA v hv =>
          hpos x hx _ (isWithin_mono hσ (by linarith) hε₁.le (hsmall hA)) v hv
  have hR₂' : IsWindowed (range i) O R₂ fun _ => univ :=
    ⟨⟨hR₂, C₂, hC₂, hC₂i, hRC₂⟩, fun _ => isOpen_univ, fun j => ⟨C₂, hC₂, fun x hx =>
      ⟨trivial, hC₂O hx⟩, hRC₂ j⟩⟩
  obtain ⟨n, T, f, hT, hf, hfsum, hfmove⟩ := hR'.exists_composed hR₂'
  have hfc := hf.continuous
  let G (a : ℝ × ℝ × (Fin m → ℝ) × (Fin k → ℝ)) : Fin n → ℝ := f (κ t u + (F a).1, (F a).2)
  have hGc : Continuous G := by fun_prop
  have hmove (s a) : movedField T (J₀ s) (G a) = movedField R₂ (J' (s - t, (F a).1)) (F a).2 := by
    simp [G, J', hfmove]
  refine ⟨n, T, fun x s v => G (x, s - t, κ s v - κ t u, peakChange g u v),
    fun s => f (κ t u, c + (s - t) • b), hT, fun x v Q => ?_, by fun_prop, fun s v => ?_,
    fun x y => ?_, fun Q => ?_, ?_⟩
  · have h1 := (hκ x.2 v Q).comp ((continuous_snd.tendsto x).prodMap tendsto_id)
    have h2 := ((tendsto_peakChange hg u v Q).mono_left
      (inf_le_left : nearly (σ x.2) (J x.2) v Q ≤ _)).comp (tendsto_snd (f := 𝓝 x))
    have h3 : Tendsto Prod.fst (𝓝 x ×ˢ nearly (σ x.2) (J x.2) v Q) (𝓝 x) := tendsto_fst
    exact (hGc.tendsto _).comp (h3.fst_nhds.prodMk_nhds ((h3.snd_nhds.sub_const t).prodMk_nhds
      ((h1.sub_const _).prodMk_nhds h2)))
  · simp [G, hF1]
  · have h1 : peakChange g u u = 0 := funext fun j => sub_self _
    obtain ⟨h2, h3⟩ := hFu x
    have h4 : G (x, t - t, κ t u - κ t u, peakChange g u u) = f (κ t u, (F (x, 0)).2) := by
      rw [h1, sub_self, sub_self, Prod.mk_zero_zero, Prod.mk_zero_zero]
      simp [G, h2]
    exact isWithin_add_mul hσ hδ'0.le hδ'ε.le (by linarith) (hR'δ y) (h3 y) ((Finset.sum_congr rfl
      fun j _ => congrArg (fun a : Fin n → ℝ => a j • structureAt (T j) y) h4).trans (hfsum _ y))
  · have h1 := fun x (_ : x ∈ Icc (0 : ℝ) 1) => hiso x Q
    have h2 : ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1) ×ˢ (𝓝 0 ×ˢ nearly (σ t) (J t) u Q),
        eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.2.1.carrier →
          let a := F (q.1, q.2.1, κ' q.2.1 q.2.2.1, peakChange g u q.2.2.1)
          q.2.2.1.IsHolomorphic (fun _ => movedField R₂ (J' (q.2.1, a.1)) a.2) →
            IsClean E q.2.2.1 ∨ q.2.1 = 0 ∧ u.IsIsomorphic q.2.2.1 := by
      rw [isCompact_Icc.nhdsSet_prod_eq_biSup]
      simpa only [eventually_iSup] using h1
    obtain ⟨I', hI', A, hA, hI'A⟩ := mem_prod_iff.1 h2
    obtain ⟨U, hU, huU, hUR⟩ := mem_nhdsSet_iff_exists.1 hRR'
    have h3 : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self t)
    filter_upwards [(h3.prodMap tendsto_id).eventually hA, Eventually.prod_inr
      ((eventually_forall_mem Q hU fun p => huU ⟨p, rfl⟩).filter_mono inf_le_left) (𝓝 t)]
      with q hq hqU hχ
    refine ⟨fun p => ?_, fun x hx hxJ => ?_⟩
    · have h4 (a) : G (0, a) = f (κ t u + a.2.1, 0) := by simp [G, hF0]
      refine (Finset.sum_congr rfl fun j _ => congrArg (fun a : Fin n → ℝ =>
        a j • structureAt (T j) (q.2.1.toFun p)) (h4 _)).trans ((hfsum _ _).trans ?_)
      simp only [add_sub_cancel, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_mul,
        add_zero]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (hUR (hqU p) j)
    · have h4 := @hI'A (x, q.1 - t, q.2) ⟨subset_of_mem_nhdsSet hI' hx, hq⟩ hχ
      have h5 : κ' (q.1 - t) q.2.1 = κ q.1 q.2.1 - κ t u := by simp [κ']
      rw [h5] at h4
      rw [hmove] at hxJ
      exact (h4 hxJ).imp_right fun h => ⟨sub_eq_zero.1 h.1, h.2⟩
  · convert! hcross t using 2 with s
    simp [hfmove, J']

end BareCurves

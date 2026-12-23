/-
Tests for crossings in families of curves.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Elliptic
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Hyperbolic
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Reverse
import Canon.Geometry.SkeinCount.Witnesses.FramingChange
import Canon.Lemmas.Supplements.SkeinCount.Annulus
import Canon.Lemmas.Supplements.SkeinCount.FramingJump
import Canon.Lemmas.SkeinCount.ConstantDisc
import Canon.Lemmas.SkeinCount.Hyperbolic.Sign
import Canon.Lemmas.SkeinCount.Hyperbolic.Topology
import Canon.Lemmas.SkeinCount.Invariance.Nodal
import Canon.Lemmas.SkeinCount.Walls.EllipticModel
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Data

/-!
# Tests for crossings
-/

namespace SkeinsOnBranes.CrossingSanity

open Set Filter Topology
open scoped Manifold ContDiff

/-- A change of time takes positive values near its time. -/
theorem frequently_pos {g : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hg : IsTimeChange g T t₀) :
    ∃ᶠ t in 𝓝 t₀, 0 < g t := by
  obtain ⟨hT, ht, -, hm | hm, h0, -⟩ := hg
  · refine Frequently.filter_mono (Eventually.frequently (f := 𝓝[>] t₀) ?_) nhdsWithin_le_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.mem_nhds ht), self_mem_nhdsWithin] with t h h'
    exact h0 ▸ hm ht h h'
  · refine Frequently.filter_mono (Eventually.frequently (f := 𝓝[<] t₀) ?_) nhdsWithin_le_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.mem_nhds ht), self_mem_nhdsWithin] with t h h'
    exact h0 ▸ hm h ht h'

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {P Ω : Type*}
  [TopologicalSpace Ω]
  {time : P → ℝ} {curve : Ω → NodalMap E X} {moduli : P → Set Ω} {w : P → Ω → ℤ} {γ : ℝ → P} {t : ℝ}
  {c : Ω}

/-- The curve of a hyperbolic crossing is an immersion with exactly one double point, and it is
transverse to the brane. -/
theorem isHyperbolicCrossing_imp (h : IsHyperbolicCrossing B.toBraneFamily time curve moduli w γ t
    c) :
    (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (curve c).toFun p)) ∧
      (∃! z : Sym2 (curve c).carrier, ¬ z.IsDiag ∧ (z.map (curve c).toFun).IsDiag) ∧
        (curve c).IsTransverse B.toBraneFamily (time (γ t)) := by
  obtain ⟨-, hi, ht, p, q, hpq, -, -, hinj, -⟩ := h
  refine ⟨hi, ⟨s(p, q), ⟨hpq, (hinj p q).2 (.inr rfl)⟩, fun z hz => ?_⟩, ht⟩
  induction z with
  | _ x y => exact ((hinj x y).1 hz.2).resolve_left hz.1

/-- The curve of an elliptic crossing is embedded but its interior meets the Lagrangian, so it is
not transverse to the brane. -/
theorem isEllipticCrossing_imp (h : IsEllipticCrossing B.toBraneFamily time curve moduli w γ t c) :
    (curve c).IsEmbedded ∧ ¬ (curve c).IsTransverse B.toBraneFamily (time (γ t)) ∧
      ∃! p, p ∈ (𝓡∂ 2).interior (curve c).carrier ∧
        (curve c).toFun p ∈ range (B.map (time (γ t))) := by
  obtain ⟨he, p, hp, hpL, ht, -⟩ := h
  refine ⟨he, fun h => (h.2.2 p ⟨hp, notMem_empty _⟩).1 hpL.1, p, ⟨hp, hpL.1⟩, fun q hq => ?_⟩
  by_contra hqp
  exact (ht.2.2 q ⟨hq.1, hqp⟩).1 hq.2

/-- The curve of a framing change is embedded and symplectic along the boundary, and its interior
misses the Lagrangian, but it is not transverse to the brane. -/
theorem isFramingChange_imp (h : IsFramingChange B.toBraneFamily time curve moduli γ t c) :
    (curve c).IsEmbedded ∧ ¬ (curve c).IsTransverse B.toBraneFamily (time (γ t)) ∧
      ∀ p ∈ (𝓡∂ 2).interior (curve c).carrier,
        (curve c).toFun p ∉ range (B.map (time (γ t))) := by
  obtain ⟨he, p, hp, ht, ⟨m, hm, hdep⟩, -⟩ := h
  refine ⟨he, fun h => hdep ((h.2.1 p ⟨hp, notMem_empty _⟩).2 m hm), fun q hq => ?_⟩
  have hqp : q ≠ p := by
    rintro rfl
    exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hq hp
  first
    | exact (ht.2.2 q ⟨hq, hqp⟩).1
    | exact (ht.1.2.2 q ⟨hq, hqp⟩).1

/-- At a standard degeneration there is also the curve with the node, to which curves at other times
tend. -/
theorem exists_isomorphicWithNodes {node : Sym2 (curve c).carrier} {ι κ : Type} {D : Set ℂ}
    {f : ℝ → ι → ℂ → Fin 3 → ℂ} {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hd : IsStandardDegeneration B.toBraneFamily time curve moduli w γ t c node D f D' h) :
    ∃ c' ∈ moduli (γ t), (curve c').IsomorphicWithNodes (curve c) {node} ∧
      ∀ O ∈ 𝓝 c', ∃ᶠ t' in 𝓝[≠] t, (O ∩ moduli (γ t')).Nonempty := by
  obtain ⟨_, b, _, _, T, _, ε, g, _, _, -, hb, -, hc, -, -, hg', -, -, hall⟩ := hd
  have hg := AdditionalLemmas.Wall.isTimeChange_smul hg' ε
  have hmem {t'} (ht : t' ∈ T) (h : 0 ≤ ε • g t') : b t' ∈ moduli (γ t') :=
    ((hall t' ht).2.1.symm.subset ⟨rfl, h⟩).2
  refine ⟨b t, hmem hg.2.1 hg.2.2.2.2.1.ge, hb, fun O hO => frequently_nhdsWithin_iff.2 ?_⟩
  refine ((frequently_pos hg).and_eventually ((hg.1.eventually_mem hg.2.1).and
    (eventually_nhdsWithin_iff.1 (Tendsto.eventually_mem hc hO)))).mono fun t' ⟨h, ht, hO'⟩ => ?_
  exact ⟨⟨b t', hO' h.le, hmem ht h.le⟩, fun he => (he ▸ h).ne' hg.2.2.2.2.1⟩

/-- At the time of a hyperbolic or an elliptic crossing there is also the curve with a node, whose
smoothing has one less Euler characteristic. -/
theorem exists_smoothedEuler_eq_sub_one (h : IsHyperbolicCrossing B.toBraneFamily time curve moduli
    w γ t c ∨
    IsEllipticCrossing B.toBraneFamily time curve moduli w γ t c) :
    ∃ c' ∈ moduli (γ t), (curve c').smoothedEuler = (curve c).smoothedEuler - 1 := by
  rcases h with ⟨hn, -, -, p, q, -, hp, -, -, -, hd⟩ | ⟨⟨hn, -⟩, p, -, -, -, -, hd⟩ <;>
    obtain ⟨c', hc', hiso, -⟩ := exists_isomorphicWithNodes hd
  · exact ⟨c', hc', hiso.smoothedEuler_eq_sub_one hn (.inr ⟨p, Sym2.mem_mk_left _ _, hp⟩)⟩
  · exact ⟨c', hc', hiso.smoothedEuler_eq_sub_one hn (.inl (Sym2.mk_isDiag_iff.2 rfl))⟩

/-- The boundary of a versal tangency is tangent to the field at the parameter zero alone. -/
theorem parameter_eq_zero_of_tangent {u : NodalMap E X} {s e g : ℝ} {U : Set X}
    {Φ : X → Fin 3 → ℂ} (hch : B.IsAdaptedChart s U Φ)
    (hu : u.IsBoundaryArc U Φ fun x : ℝ => tangencyCurve e g (x : ℂ)) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (hpU : u.toFun p ∈ U) {m : M} (hm : B.map s m = u.toFun p)
    (hdep : ¬ LinearIndependent ℝ ![u.partialDeriv p 1,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))]) : g = 0 := by
  have hc (z : ℂ) :
      HasDerivAt (tangencyCurve e g) ![2 * z, 3 * z ^ 2 + (g : ℂ), (e : ℂ)] z := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simp [tangencyCurve]
      simpa using (hasDerivAt_pow 2 z)
    · simp [tangencyCurve]
      refine ((hasDerivAt_id' z).mul
        (((hasDerivAt_id' z).pow 2).add_const (g : ℂ))).congr_deriv ?_
      simp [pow_two]
      ring
    · simp [tangencyCurve]
      exact ((hasDerivAt_id' z).const_mul (e : ℂ)).congr_deriv (mul_one _)
  have hf (x : ℝ) : HasDerivAt (fun x : ℝ => tangencyCurve e g (x : ℂ))
      ![((2 * x : ℝ) : ℂ), ((3 * x ^ 2 + g : ℝ) : ℂ), (e : ℂ)] x := by
    have hx : ![((2 * x : ℝ) : ℂ), ((3 * x ^ 2 + g : ℝ) : ℂ), (e : ℂ)] =
        ![2 * (x : ℂ), 3 * (x : ℂ) ^ 2 + (g : ℂ), (e : ℂ)] := by simp
    rw [hx]
    exact hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 (hc (x : ℂ)) i).comp_ofReal
  obtain ⟨a, l, hl, -, hdir⟩ := hu.exists_pos_smul_partialDeriv hf hch.1 hch.2.2.1 hp hpU
  obtain ⟨r, hr, hξ⟩ := hch.2.2.2.2.2.1 m (hm ▸ hpU)
  let ξ : E := mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m)
  have h (x) (hx : x = B.map s m) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x : E →L[ℝ] Fin 3 → ℂ) ξ = Pi.single 2 (r : ℂ) := by
    subst hx
    exact (DFunLike.congr_fun (mfderiv_comp m ((hch.2.2.1.contMDiffAt (hch.1.mem_nhds (hm ▸ hpU))
      ).mdifferentiableAt (by simp)) ((B.isLagrangian s).1.contMDiff.mdifferentiableAt (by simp)))
        _).symm.trans hξ
  obtain ⟨L, hL, hL'⟩ : ∃ L : E →L[ℝ] Fin 3 → ℂ, L (u.partialDeriv p 1) =
      l • ![((2 * a : ℝ) : ℂ), ((3 * a ^ 2 + g : ℝ) : ℂ), (e : ℂ)] ∧ L ξ = Pi.single 2 (r : ℂ) :=
    ⟨_, hdir, h _ hm.symm⟩
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨q, q', hq, hne⟩ := hdep
  have hq' : q • L (u.partialDeriv p 1) + q' • L ξ = 0 := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact (congrArg L hq).trans (map_zero L)
  rw [hL, hL'] at hq'
  have h0 := congrArg Complex.re (congrFun hq' 0)
  have h1 := congrArg Complex.re (congrFun hq' 1)
  have h2 := congrArg Complex.re (congrFun hq' 2)
  simp [hl.ne'] at h0 h1 h2
  have hq0 : q ≠ 0 := fun h => hne h (by simpa [h, hr] using h2)
  simpa [h0.resolve_left hq0, hq0, hl.ne'] using h1

/-- A curve which stays is in the chart of a crossing at some other time. -/
theorem exists_time_ne {T : Set ℝ} {g : ℝ → ℝ} {U : ℝ → Set X} {Φ : ℝ → X → Fin 3 → ℂ} {a : ℝ → Ω}
    (hg : IsTimeChange g T t) (hΦ : IsMovingChart B.toBraneFamily time γ T U Φ)
    (ha : ContinuousAt a t)
    (hc : ∀ᶠ c' in 𝓝 (a t), curve c' = curve (a t)) {x : X} (hx : x ∈ U t) :
    ∃ t' ∈ T, g t' ≠ 0 ∧ x ∈ U t' ∧ curve (a t') = curve (a t) := by
  obtain ⟨hT, ht, -, hm, hg0, -⟩ := hg
  have h1 : ∀ᶠ t' in 𝓝 t, t' ∈ T ∧ x ∈ U t' :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hΦ.2.1.mem_nhds ⟨ht, hx⟩)
  obtain ⟨t', ⟨⟨htT, htU⟩, hc'⟩, hne⟩ := (((h1.and (ha.eventually hc)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {t}ᶜ))).exists
  exact ⟨t', htT,
    fun h => hne (hm.elim (fun h => h.injOn) (fun h => h.injOn) htT ht (h.trans hg0.symm)),
    htU, hc'⟩

/-- **A curve which stays is no crossing**, on a brane which stays. -/
theorem not_crossing_of_eventuallyEq (hc : ∀ᶠ c' in 𝓝 c, curve c' = curve c)
    (hs : ∀ t', time (γ t') = time (γ t)) :
    ¬ IsHyperbolicCrossing B.toBraneFamily time curve moduli w γ t c ∧
      ¬ IsEllipticCrossing B.toBraneFamily time curve moduli w γ t c ∧
        ¬ IsFramingChange B.toBraneFamily time curve moduli γ t c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨-, -, -, p, q, hpq, -, -, hinj, -, a, b, Ωa, Ωb, T, W, ε, g, U, Φ, rfl, -, ha, -, -, -,
      hg, hΦ, hn, hall⟩
    obtain ⟨t', ht', hg', hx, he⟩ := exists_time_ne hg hΦ ha hc (hn p (Sym2.mem_mk_left _ _))
    have h := (hall t' ht').2.2.1
    rw [he] at h
    obtain ⟨ψ, -, himg, hψ⟩ := h
    have hu := (hinj p q).2 (.inr rfl)
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (himg.symm.subset hx)
    obtain ⟨j, z', hz', rfl⟩ := mem_iUnion.1 (himg.symm.subset (hu ▸ hx))
    have h1 := (hψ i).2.1 z hz
    rw [hu, (hψ j).2.1 z' hz'] at h1
    have h10 := congrFun h1 0
    have h11 := congrFun h1 1
    have h12 := congrFun h1 2
    rcases i with _ | _ <;> rcases j with _ | _ <;> simp [hyperbolicBranches, hg'] at h10 h11 h12
    · exact hpq (by rw [h10])
    · exact hpq (by rw [h11])
  · rintro ⟨-, p, -, hpL, -, -, a, b, Ωa, Ωb, T, W, ε, g, U, Φ, rfl, -, ha, -, -, -, hg, hΦ, hn,
      hall⟩
    obtain ⟨t', ht', hg', hx, he⟩ := exists_time_ne hg hΦ ha hc (hn p (Sym2.mem_mk_left _ _))
    have h := (hall t' ht').2.2.1
    rw [he] at h
    obtain ⟨ψ, -, himg, hψ⟩ := h
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (himg.symm.subset hx)
    have h1 := ((hΦ.1 t' ht').2.2.2.2.1 _ hx).1 (hs t' ▸ hpL.1)
    rw [(hψ i).2.1 z hz] at h1
    exact hg' (ellipticBranch_forall_im_eq_zero h1).2
  · rintro ⟨-, p, hp, -, ⟨m, hm, hdep⟩, a, e, O, T, g, U, Φ, rfl, ha, -, -, hg, hΦ, hn, hall⟩
    obtain ⟨t', ht', hg', hx, he⟩ := exists_time_ne hg hΦ ha hc hn
    have h := (hall t' ht').2
    rw [he] at h
    have hch := hΦ.1 t' ht'
    rw [hs] at hch
    exact hg' (parameter_eq_zero_of_tangent hch h hp hx hm hdep)

open AdditionalLemmas in
/-- **Elliptic crossings do not depend on the orientation of the brane.**  The weights of the curves
change by the signs of their Euler characteristics. -/
theorem isEllipticCrossing_reverse (hcurve : HasCurveTopology curve) :
    IsEllipticCrossing (reverse B).toBraneFamily time curve moduli (signed curve w) γ t c ↔
      IsEllipticCrossing B.toBraneFamily time curve moduli w γ t c := by
  have key {B : RadialBraneFamily σ IM M} {w : P → Ω → ℤ}
      (h : IsEllipticCrossing B.toBraneFamily time curve moduli w γ t c) :
      IsEllipticCrossing (reverse B).toBraneFamily time curve moduli (signed curve w) γ t c := by
    obtain ⟨he, p, hp, hpL, ht, hs, hd⟩ := h
    refine ⟨he, p, hp, hpL, ht, hs, isStandardDegeneration_reverse hcurve he.1
      (.inl (Sym2.mk_isDiag_iff.2 rfl)) (fun t _ z => ?_) (fun r _ z => ?_) hd⟩
    · simp [reflection_apply, ellipticBranch]
    · simp [reflection_apply, ellipticSmoothing]
  exact ⟨fun h => by have h' := key h; rwa [reverse_reverse, signed_signed] at h', key⟩

open AdditionalLemmas in
/-- **Hyperbolic crossings do not depend on the orientation of the brane** either. -/
theorem isHyperbolicCrossing_reverse (hcurve : HasCurveTopology curve) :
    IsHyperbolicCrossing (reverse B).toBraneFamily time curve moduli (signed curve w) γ t c ↔
      IsHyperbolicCrossing B.toBraneFamily time curve moduli w γ t c := by
  have key {B : RadialBraneFamily σ IM M} {w : P → Ω → ℤ}
      (h : IsHyperbolicCrossing B.toBraneFamily time curve moduli w γ t c) :
      IsHyperbolicCrossing (reverse B).toBraneFamily time curve moduli (signed curve w) γ t c := by
    obtain ⟨hn, hi, ht, p, q, hpq, hp, hq, heq, hli, hd⟩ := h
    refine ⟨hn, hi, ht, p, q, hpq, hp, hq, heq, hli, isStandardDegeneration_reverse hcurve hn
      (.inr ⟨p, Sym2.mem_mk_left _ _, hp⟩) (fun t i z => ?_) (fun r _ z => ?_) hd⟩
    · cases i <;> simp [reflection_apply, hyperbolicBranches]
    · simp [reflection_apply, hyperbolicSmoothing]
  exact ⟨fun h => by have h' := key h; rwa [reverse_reverse, signed_signed] at h', key⟩

open AdditionalLemmas in
/-- **Framing changes do not depend on the orientation of the brane** either. -/
theorem isFramingChange_reverse :
    IsFramingChange (reverse B).toBraneFamily time curve moduli γ t c ↔
      IsFramingChange B.toBraneFamily time curve moduli γ t c := by
  have key {B : RadialBraneFamily σ IM M}
      (h : IsFramingChange B.toBraneFamily time curve moduli γ t c) :
      IsFramingChange (reverse B).toBraneFamily time curve moduli γ t c := by
    obtain ⟨he, p, hp, ht, hm, a, e, O, T, g, U, Φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨he, p, hp, ht, hm, a, -e, O, T, g, U, fun t => reflection ∘ Φ t, h1, h2, h3,
      h4.symm.imp (by rintro rfl; simp) (by rintro rfl; simp), h5, isMovingChart_reverse h6, h7,
      fun t ht => ⟨(h8 t ht).1, ?_⟩⟩
    obtain ⟨δ, hδ, hbij, hall⟩ := (h8 t ht).2
    refine ⟨δ, hδ, hbij, fun x => ⟨(hall x).1,
      (congrArg (fun v : Fin 3 → ℂ => reflection v) (hall x).2).trans ?_⟩⟩
    simp [reflection_apply, tangencyCurve]
  exact ⟨fun h => by have h' := key h; rwa [reverse_reverse] at h', key⟩

end General

/-- The path which runs through the real line is a change of time about zero, and so is the one
which runs backwards. -/
theorem isTimeChange_id : IsTimeChange id univ 0 ∧ IsTimeChange (fun t => -t) univ 0 :=
  ⟨⟨isOpen_univ, mem_univ _, continuousOn_id, .inl fun _ _ _ _ h => h, rfl, by simp⟩,
    isOpen_univ, mem_univ _, continuous_neg.continuousOn, .inr fun _ _ _ _ h => neg_lt_neg h,
    neg_zero, by simp⟩

section Wall

open Wall (moduli)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {e s t₀ : ℝ}
  {curve : ℝ ⊕ Ici (0 : ℝ) → NodalMap E X} {w : ℝ → ℝ ⊕ Ici (0 : ℝ) → ℤ} {γ : ℝ → ℝ}
  {node : Sym2 (curve (Sum.inl 0)).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
  {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}

/-- What a standard degeneration says of two families, one of which begins at a wall. -/
theorem exists_data (hcurve : ∀ t, (curve (Sum.inl t)).nodes = ∅)
    (hd : IsStandardDegeneration B.toBraneFamily (fun _ : ℝ => s) curve (moduli e) w γ t₀
    (Sum.inl 0) node D f
      D' h) :
    ∃ (g : ℝ → ℝ) (T : Set ℝ) (U : ℝ → Set X) (Φ : ℝ → X → Fin 3 → ℂ) (W : ℤ) (ε : ℤˣ),
      γ t₀ = 0 ∧ ContinuousAt γ t₀ ∧ IsTimeChange g T t₀ ∧
      IsMovingChart B.toBraneFamily (fun _ : ℝ => s) γ T U Φ ∧
      (∀ p ∈ node, (curve (Sum.inl 0)).toFun p ∈ U t₀) ∧
      ∀ᶠ t in 𝓝 t₀, t ∈ T ∧ (curve (Sum.inl (γ t))).IsModelPiece (U t) (Φ t) D (f (g t)) ∧
        (t ≠ t₀ → w (γ t) (Sum.inl (γ t)) = W) ∧
        (0 < ε • g t → ∃ r : Ici (0 : ℝ), e * r = γ t ∧ w (γ t) (Sum.inr r) = ε • W) := by
  obtain ⟨a, b, Ωa, Ωb, T, W, ε, g, U, Φ, ha0, hb0, ha, hb, -, -, hg, hΦ, hn, hall⟩ := hd
  have hmem {t} (ht : t ∈ T) : a t ∈ moduli e (γ t) := ((hall t ht).1.ge rfl).2
  have hinl : ∀ᶠ t in 𝓝 t₀, a t = Sum.inl (γ t) := by
    filter_upwards [ha.preimage_mem_nhds (isOpen_range_inl.mem_nhds (ha0 ▸ mem_range_self _)),
      hg.1.mem_nhds hg.2.1] with t ⟨x, hx⟩ ht
    have h := hmem ht
    rw [← hx] at h ⊢
    exact congrArg Sum.inl h
  have hb0r : b t₀ ∈ range Sum.inr := by
    rcases hb1 : b t₀ with x | x
    · rw [hb1] at hb0
      obtain ⟨q, -, -, hq⟩ := hb0
      rw [hcurve, Finset.coe_empty, image_empty] at hq
      exact absurd (hq.ge (Finset.mem_coe.2 (Finset.mem_singleton_self _))) (notMem_empty _)
    · exact mem_range_self _
  refine ⟨g, T, U, Φ, W, ε, Sum.inl_injective (hinl.self_of_nhds.symm.trans ha0),
    (IsOpenEmbedding.inl (X := ℝ) (Y := Ici (0 : ℝ))).isInducing.continuousAt_iff.2 (ha.congr hinl),
    hg, hΦ, hn, ?_⟩
  filter_upwards [hinl, hg.1.mem_nhds hg.2.1,
    eventually_nhdsWithin_iff.1 (hb.preimage_mem_nhdsWithin (isOpen_range_inr.mem_nhds hb0r))]
    with t ht htT hbt
  obtain ⟨-, h2, h3, h4, h5⟩ := hall t htT
  rw [ht] at h3 h4
  refine ⟨htT, h3, h4, fun hgt => ?_⟩
  obtain ⟨r, hr⟩ := hbt hgt.le
  have h6 := (h2.ge ⟨rfl, hgt.le⟩).2
  have h7 := (h5 hgt).1
  rw [← hr] at h6 h7
  exact ⟨r, h6, h7⟩

/-- **If the smoothed curves have another weight, then there is no standard degeneration.** -/
theorem not_isStandardDegeneration_weight (hcurve : ∀ t, (curve (Sum.inl t)).nodes = ∅) :
    ¬ IsStandardDegeneration B.toBraneFamily (fun _ : ℝ => s) curve (moduli e)
      (fun _ c => c.elim (fun _ => (1 : ℤ)) fun _ => 2) γ t₀ (Sum.inl 0) node D f D' h := by
  intro hd
  obtain ⟨g, T, U, Φ, W, ε, -, -, hg', -, -, hall⟩ := exists_data hcurve hd
  have hg := AdditionalLemmas.Wall.isTimeChange_smul hg' ε
  obtain ⟨t, hgt, -, -, h1, h2⟩ := ((frequently_pos hg).and_eventually hall).exists
  obtain ⟨r, -, h3⟩ := h2 hgt
  obtain rfl : 1 = W := h1 fun h => (h ▸ hgt).ne' hg.2.2.2.2.1
  have h3' : (2 : ℤ) = ε • 1 := h3
  rcases Int.units_eq_one_or ε with rfl | rfl <;> exact absurd h3' (by decide)

/-- The sign of a number that a sign makes positive. -/
theorem sign_eq_of_smul_pos {ε : ℤˣ} {x : ℝ} (h : 0 < ε • x) : (SignType.sign x : ℤ) = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [sign_pos (by simpa using h)]
    rfl
  · rw [sign_neg (by simpa [Units.smul_def] using h)]
    rfl

/-- If the parameter of a standard degeneration has the sign of the time, then the weight of the
second family goes with the side on which it is. -/
theorem eq_of_sign {e e' ε : ℤˣ} {t x : ℝ} {W : ℤ} (ht : t ≠ 0) (hx : 0 < ε • x)
    (hs : (SignType.sign t : ℤ) = SignType.sign x) (hW : 1 = W)
    (h : ∃ r : Ici (0 : ℝ), ((e : ℤ) : ℝ) * r = t ∧ (e' : ℤ) = ε • W) : e' = e := by
  obtain ⟨r, rfl, hw⟩ := h
  have hr : (0 : ℝ) < r := lt_of_le_of_ne r.2 fun h => ht (by rw [← h, mul_zero])
  have he : 0 < e • (((e : ℤ) : ℝ) * r) := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simpa [Units.smul_def] using hr
  refine Units.ext (hw.trans ?_)
  rw [← hW, ← sign_eq_of_smul_pos he, hs, sign_eq_of_smul_pos hx]
  exact mul_one _

end Wall

section Elliptic

open Canon.Models.CayleyDisc
open Elliptic (disc annulus curve)
open Wall (moduli)

variable {e s t₀ : ℝ} {w : ℝ → ℝ ⊕ Ici (0 : ℝ) → ℤ} {γ : ℝ → ℝ}

/-- **The disc whose centre passes through `ℝ³` is an elliptic crossing**, in both directions of the
time, with the annuli which begin there. -/
theorem isEllipticCrossing_disc (s : ℝ) :
    IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli 1)
    (fun _ _ => (1 : ℤ)) id 0
        (Sum.inl 0) ∧
      IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli 1)
      (fun _ _ => (1 : ℤ))
        (fun t => -t) 0 (Sum.inl 0) := by
  have h {γ : ℝ → ℝ} (hγ : IsTimeChange γ univ 0) :=
    AdditionalLemmas.Elliptic.isEllipticCrossing 1 s hγ
  simp only [Units.val_one, Int.cast_one, AdditionalLemmas.Wall.weight_one] at h
  exact ⟨h isTimeChange_id.1, h isTimeChange_id.2⟩

/-- **It is one too with annuli which end there**, if they have the opposite weight. -/
theorem isEllipticCrossing_ending (s : ℝ) :
    IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli (-1))
      (fun _ c => c.elim (fun _ => (1 : ℤ)) fun _ => -1) id 0 (Sum.inl 0) := by
  have h := AdditionalLemmas.Elliptic.isEllipticCrossing (-1) s isTimeChange_id.1
  rwa [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h

/-- What an elliptic crossing says of the discs and the annuli. -/
theorem exists_ellipticData
    (h : IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli e) w γ t₀
    (Sum.inl 0)) :
    ∃ (g : ℝ → ℝ) (T : Set ℝ) (U : ℝ → Set (Fin 3 → ℂ)) (Φ : ℝ → (Fin 3 → ℂ) → Fin 3 → ℂ) (W : ℤ)
      (ε : ℤˣ), γ t₀ = 0 ∧ ContinuousAt γ t₀ ∧ IsTimeChange g T t₀ ∧
      IsMovingChart Flat.brane.toBraneFamily (fun _ : ℝ => s) γ T U Φ ∧ 0 ∈ U t₀ ∧ ∀ᶠ t in 𝓝 t₀,
        (t ∈ T ∧ Elliptic.discMap (γ t) (val Disc.middle) ∈ U t) ∧
        (disc (γ t) ∅ (isNodeSet_empty _)).IsModelPiece (U t) (Φ t) univ
          (fun _ : Unit => ellipticBranch (g t)) ∧ (t ≠ t₀ → w (γ t) (Sum.inl (γ t)) = W) ∧
        (0 < ε • g t → ∃ r : Ici (0 : ℝ), e * r = γ t ∧ w (γ t) (Sum.inr r) = ε • W) := by
  obtain ⟨-, p, hp, hpL, -, -, hd⟩ := h
  obtain ⟨g, T, U, Φ, W, ε, hγ0, hγ, hg, hΦ, hn, hall⟩ := exists_data (fun _ => rfl) hd
  have hp0 : p = Disc.middle := by
    by_contra h
    exact (Elliptic.interior_disc 0 hp h).1 hpL.1
  have h0 : 0 ∈ U t₀ := by
    rw [← Elliptic.discMap_zero_middle, ← hp0]
    exact hn p (Sym2.mem_mk_left _ _)
  have hd : Continuous fun x : ℝ => Elliptic.discMap x (val Disc.middle) :=
    Continuous.comp (g := fun q : ℝ × ℂ => Elliptic.discMap q.1 q.2)
      (f := fun x => (x, val Disc.middle))
      Elliptic.contDiff_discMap.continuous (continuous_id.prodMk continuous_const)
  have hU : ∀ᶠ t in 𝓝 t₀, t ∈ T ∧ Elliptic.discMap (γ t) (val Disc.middle) ∈ U t := by
    refine (continuousAt_id.prodMk (ContinuousAt.comp' hd.continuousAt hγ)).preimage_mem_nhds
      (hΦ.2.1.mem_nhds ⟨hg.2.1, ?_⟩)
    rwa [id, hγ0, Elliptic.discMap_zero_middle]
  refine ⟨g, T, U, Φ, W, ε, hγ0, hγ, hg, hΦ, h0, ?_⟩
  filter_upwards [hall, hU] with t ht htU
  exact ⟨htU, ht.2⟩

/-- **The centre of the disc passes through `ℝ³` with a speed.** -/
theorem not_hasDerivAt_zero
    (h : IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli e) w γ t₀
    (Sum.inl 0)) :
    ¬ HasDerivAt γ 0 t₀ := by
  intro hd
  obtain ⟨g, T, U, Φ, W, ε, hγ0, hγ, hg, hΦ, h0, hall⟩ := exists_ellipticData h
  let v : Fin 3 → ℂ := ![0, 0, Complex.I]
  let V : Set (ℝ × (Fin 3 → ℂ)) := {q | q.1 ∈ T ∧ q.2 ∈ U q.1}
  let D : ℝ × (Fin 3 → ℂ) → Fin 3 → ℂ := fun q => fderiv ℝ (Φ q.1) q.2 v
  have hV : V ∈ 𝓝 (t₀, 0) := hΦ.2.1.mem_nhds ⟨hg.2.1, h0⟩
  have hD : ContinuousOn D V := by
    have h1 : Continuous fun q : ℝ × (Fin 3 → ℂ) => (q.1, (⟨q.2, v⟩ :
        TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))) :=
      continuous_fst.prodMk
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).symm.continuous.comp
        (continuous_snd.prodMk continuous_const))
    refine (hΦ.2.2.comp (s := V) h1.continuousOn fun q hq => hq).snd.congr fun q _ => ?_
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv (f := Φ q.1) (x := q.2)) v).symm
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ q in 𝓝 (t₀, (0 : Fin 3 → ℂ)), ‖D q‖ ≤ C :=
    ⟨_, ((hD.continuousAt hV).norm.eventually_le_const (lt_add_one _))⟩
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, 0), (q.1, q.2 • v) ∈ V ∧ ‖D (q.1, q.2 • v)‖ ≤ C := by
    have h2 : Tendsto (fun q : ℝ × ℝ => (q.1, q.2 • v)) (𝓝 (t₀, 0)) (𝓝 (t₀, 0)) := by
      have h3 : Continuous fun q : ℝ × ℝ => (q.1, q.2 • v) := by fun_prop
      simpa using h3.tendsto (t₀, 0)
    exact h2.eventually (Eventually.and hV hC)
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hball' : ∀ᶠ t in 𝓝 t₀, γ t ∈ Metric.ball 0 δ :=
    hγ0 ▸ hγ.preimage_mem_nhds (Metric.ball_mem_nhds (γ t₀) hδ)
  have h2 : ∀ᶠ t in 𝓝 t₀, ‖g t‖ ≤ C * ‖γ t‖ := by
    filter_upwards [hP, hall, hball'] with t ht hdisc hγt
    have h3 (r) (hr : r ∈ Metric.ball (0 : ℝ) δ) :
        HasDerivWithinAt (fun r : ℝ => Φ t (r • v)) (D (t, r • v)) (Metric.ball 0 δ) r := by
      have h4 := (hPQ ht (hball r hr)).1
      have h5 := ((hΦ.1 t h4.1).2.2.1.contMDiffAt ((hΦ.1 t h4.1).1.mem_nhds h4.2)).contDiffAt
      have h6 := (h5.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).smul_const v)
      exact h6.hasDerivWithinAt.congr_deriv (by rw [one_smul])
    have h4 := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le h3
      (fun r hr => (hPQ ht (hball r hr)).2) (Metric.mem_ball_self hδ) hγt
    have h5 : (0 : ℝ) • v ∈ U t := (hPQ ht (hball 0 (Metric.mem_ball_self hδ))).1.2
    have h6 : γ t • v ∈ U t := (hPQ ht (hball _ hγt)).1.2
    have h7 : Elliptic.discMap (γ t) (val Disc.middle) = γ t • v := by
      rw [Elliptic.discMap_middle]
      funext k
      fin_cases k <;> simp [v, mul_comm]
    have h8 : (Φ t (γ t • v) 2).im = g t := by
      obtain ⟨ψ, -, himg, hψ⟩ := hdisc.2.1
      obtain ⟨i, z, hz, hm⟩ := mem_iUnion.1 (himg.symm.subset
        (show Elliptic.discMap (γ t) (val Disc.middle) ∈ U t from h7.symm ▸ h6))
      have h9 := congrFun ((hψ i).2.1 z hz) 2
      rw [hm] at h9
      rw [← h7]
      exact (congrArg Complex.im h9).trans (by simp [ellipticBranch])
    have h9 : (Φ t ((0 : ℝ) • v) 2).im = 0 :=
      ((hΦ.1 t (hPQ ht (hball 0 (Metric.mem_ball_self hδ))).1.1).2.2.2.2.1 _ h5).1
        ⟨0, (map_zero Flat.real).trans (zero_smul ℝ v).symm⟩ 2
    calc ‖g t‖ = |((Φ t (γ t • v) - Φ t ((0 : ℝ) • v)) 2).im| := by
          rw [Pi.sub_apply, Complex.sub_im, h8, h9, sub_zero, Real.norm_eq_abs]
      _ ≤ ‖Φ t (γ t • v) - Φ t ((0 : ℝ) • v)‖ :=
        (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ _)
      _ ≤ C * ‖γ t - 0‖ := h4
      _ = C * ‖γ t‖ := by rw [sub_zero]
  have h3 : HasDerivAt g 0 t₀ := by
    rw [hasDerivAt_iff_isLittleO] at hd ⊢
    simp only [smul_zero, sub_zero, hγ0, hg.2.2.2.2.1] at hd ⊢
    exact (Asymptotics.IsBigO.of_bound C h2).trans_isLittleO hd
  exact hg.2.2.2.2.2 h3.deriv

/-- **A disc whose centre passes through `ℝ³` without speed is no elliptic crossing.** -/
theorem not_isEllipticCrossing_cube (s : ℝ) :
    ¬ IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli 1)
    (fun _ _ => (1 : ℤ))
      (fun t => t ^ 3) 0
      (Sum.inl 0) :=
  fun h => not_hasDerivAt_zero h (by simpa using hasDerivAt_pow 3 (0 : ℝ))

/-- **If the annuli have another weight than the discs, then there is no elliptic crossing.** -/
theorem not_isEllipticCrossing_weight (s : ℝ) :
    ¬ IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli 1)
      (fun _ c => c.elim (fun _ => (1 : ℤ)) fun _ => 2) id 0 (Sum.inl 0) :=
  fun ⟨_, _, _, _, _, _, hd⟩ => not_isStandardDegeneration_weight (fun _ => rfl) hd

/-- **The annuli tend to the disc with a node**: if this is isolated among the curves, then there is
no elliptic crossing. -/
theorem not_isEllipticCrossing_isolated (s : ℝ) :
    let f : ℝ ⊕ Unit ⊕ Ioi (0 : ℝ) → ℝ ⊕ Ici (0 : ℝ) :=
      Sum.map id (Sum.elim (fun _ => ⟨0, self_mem_Ici⟩) (inclusion Ioi_subset_Ici_self))
    ¬ IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) (curve ∘ f)
    (fun t => f ⁻¹' moduli 1 t)
      (fun _ _ => (1 : ℤ)) id 0 (Sum.inl 0) := by
  rintro f ⟨-, p, -, -, -, -, hd⟩
  obtain ⟨x | x | x, hx, ⟨e, -, -, he⟩, h⟩ := exists_isomorphicWithNodes hd
  · rw [show ((curve ∘ f) (Sum.inl x)).nodes = ∅ from rfl, Finset.coe_empty, image_empty] at he
    exact absurd (he.ge (Finset.mem_coe.2 (Finset.mem_singleton_self _))) (notMem_empty _)
  · obtain ⟨t, ⟨_, ⟨y, rfl⟩, hy⟩, ht⟩ := ((h _ ((IsOpenEmbedding.inr.comp
      IsOpenEmbedding.inl).isOpen_range.mem_nhds (mem_range_self x))).and_eventually
        self_mem_nhdsWithin).exists
    exact ht (hy.symm.trans (mul_zero 1))
  · exact x.2.ne' ((one_mul _).symm.trans hx)

/-- A point of a disc or an annulus about the crossing is at least as large as its coordinate. -/
theorem norm_recover_le (x : Fin 3 → ℂ) : ‖Elliptic.recover x‖ ≤ ‖x‖ := by
  rw [Elliptic.recover_apply, norm_mul, norm_inv, Complex.norm_ofNat]
  have h := norm_add_le (x 0) (Complex.I * x 1)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  linarith [norm_le_pi_norm x 0, norm_le_pi_norm x 1]

/-- The boundary of the disc stays away from the crossing point. -/
theorem one_le_norm_disc (t : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    1 ≤ ‖Elliptic.discMap t (val p)‖ := by
  have h0 : Elliptic.recover (Elliptic.discMap t (val p)) = val p := by
    first
      | exact Elliptic.recover_graph ..
      | exact Elliptic.recover_discMap ..
      | (rw [Elliptic.recover_apply]
         simp only [Elliptic.discMap, Elliptic.graph, Matrix.cons_val_zero, Matrix.cons_val_one]
         ring_nf
         simp only [Complex.I_sq]
         ring1)
      | (have h2 : Elliptic.discMap t (val p) 0 + Complex.I * Elliptic.discMap t (val p) 1 =
             2 * val p := by
           apply Complex.ext <;> simp [Elliptic.discMap, Elliptic.graph] <;> ring1
         rw [Elliptic.recover_apply, h2]
         ring1)
      | (rw [Elliptic.recover_apply]
         apply Complex.ext <;> simp [Elliptic.discMap, Elliptic.graph] <;> ring1)
      | simp [Elliptic.recover_apply, Elliptic.discMap, Elliptic.graph]
  have h := norm_recover_le (Elliptic.discMap t (val p))
  rwa [h0, (mem_boundary_iff p).1 hp] at h

/-- **The weight of the annuli goes with the side on which they are.** -/
theorem eq_of_isEllipticCrossing {e e' : ℤˣ} (h : IsEllipticCrossing Flat.brane.toBraneFamily
    (fun _ : ℝ => s)
    curve (moduli ((e : ℤ) : ℝ)) (AdditionalLemmas.Wall.weight e') id 0 (Sum.inl 0)) : e' = e := by
  obtain ⟨g, T, U, Φ, W, ε, -, -, hg', hΦ, -, hall⟩ := exists_ellipticData h
  have hg := AdditionalLemmas.Wall.isTimeChange_smul hg' ε
  obtain ⟨t, hgt, ⟨ht, hU⟩, hD, h1, h2⟩ := ((frequently_pos hg).and_eventually hall).exists
  have ht0 : t ≠ 0 := fun h => (h ▸ hgt).ne' hg.2.2.2.2.1
  have h3 := (Elliptic.chainNumber_disc ht0 s).symm.trans
    (Elliptic.chainNumber_eq ht0 (hΦ.1 t ht) hU hD)
  exact eq_of_sign ht0 hgt (neg_injective h3) (h1 ht0) (h2 hgt)

/-- **If the annuli are there before the crossing, where the linking number of the disc is `1`, and
not after it, where it is `-1`, then there is no elliptic crossing**, unless they have the opposite
weight. -/
theorem not_isEllipticCrossing_before (s : ℝ) :
    ¬ IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli (-1))
    (fun _ _ => (1 : ℤ)) id 0
      (Sum.inl 0) := by
  intro h
  rw [← AdditionalLemmas.Wall.weight_one] at h
  exact absurd (eq_of_isEllipticCrossing (e := -1) (by simpa using h)) (by decide)

end Elliptic

section Hyperbolic

open Hyperbolic (curve)
open Wall (moduli)

/-- **The pair of discs which meets in a boundary point is a hyperbolic crossing**, in both
directions of the time, with the single discs which begin there. -/
theorem isHyperbolicCrossing_discs (s : ℝ) :
    IsHyperbolicCrossing Torus.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli 1)
    (fun _ _ => (1 : ℤ)) id 0
        (Sum.inl 0) ∧
      IsHyperbolicCrossing Torus.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli 1)
      (fun _ _ => (1 : ℤ))
        (fun t => -t) 0 (Sum.inl 0) := by
  have h {γ : ℝ → ℝ} (hγ : IsTimeChange γ univ 0) :=
    AdditionalLemmas.Hyperbolic.isHyperbolicCrossing 1 s hγ
  simp only [Units.val_one, Int.cast_one, AdditionalLemmas.Wall.weight_one] at h
  exact ⟨h isTimeChange_id.1, h isTimeChange_id.2⟩

/-- **It is one too with single discs which end there**, if they have the opposite weight. -/
theorem isHyperbolicCrossing_ending (s : ℝ) :
    IsHyperbolicCrossing Torus.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli (-1))
      (fun _ c => c.elim (fun _ => (1 : ℤ)) fun _ => -1) id 0 (Sum.inl 0) := by
  have h := AdditionalLemmas.Hyperbolic.isHyperbolicCrossing (-1) s isTimeChange_id.1
  rwa [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h

/-- **If the single discs have another weight than the pairs, then there is no hyperbolic
crossing.** -/
theorem not_isHyperbolicCrossing_weight (s : ℝ) :
    ¬ IsHyperbolicCrossing Torus.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli 1)
      (fun _ c => c.elim (fun _ => (1 : ℤ)) fun _ => 2) id 0 (Sum.inl 0) :=
  fun ⟨_, _, _, _, _, _, _, _, _, _, hd⟩ => not_isStandardDegeneration_weight (fun _ => rfl) hd

/-- **The weight of the single discs goes with the side on which they are.** -/
theorem eq_of_isHyperbolicCrossing {s : ℝ} {e e' : ℤˣ}
    (h : IsHyperbolicCrossing Torus.brane.toBraneFamily (fun _ : ℝ => s) curve
    (moduli ((e : ℤ) : ℝ))
      (AdditionalLemmas.Wall.weight e') id 0 (Sum.inl 0)) : e' = e := by
  obtain ⟨-, -, -, p, q, -, -, -, -, -, hd⟩ := h
  obtain ⟨g, T, U, Φ, W, ε, -, -, hg', hΦ, -, hall⟩ := exists_data (fun _ => rfl) hd
  have hg := AdditionalLemmas.Wall.isTimeChange_smul hg' ε
  obtain ⟨t, hgt, ht, hD, h1, h2⟩ := ((frequently_pos hg).and_eventually hall).exists
  have ht0 : t ≠ 0 := fun h => (h ▸ hgt).ne' hg.2.2.2.2.1
  exact eq_of_sign ht0 hgt (congrArg _ (Hyperbolic.sign_eq (hΦ.1 t ht) hD).symm) (h1 ht0) (h2 hgt)

/-- **If the single discs are there where the second boundary passes above the first one, and not
where it passes below, then there is no hyperbolic crossing**, unless they have the opposite
weight. -/
theorem not_isHyperbolicCrossing_before (s : ℝ) :
    ¬ IsHyperbolicCrossing Torus.brane.toBraneFamily (fun _ : ℝ => s) curve (moduli (-1))
    (fun _ _ => (1 : ℤ)) id
      0 (Sum.inl 0) := by
  intro h
  rw [← AdditionalLemmas.Wall.weight_one] at h
  exact absurd (eq_of_isHyperbolicCrossing (e := -1) (by simpa using h)) (by decide)

end Hyperbolic

/-- **The disc whose boundary becomes tangent to the field is a framing change**, in both directions
of the time. -/
theorem isFramingChange_disc (s : ℝ) :
    IsFramingChange Flat.brane.toBraneFamily (fun _ : ℝ => s) Tangency.disc (fun t => {t}) id 0 0 ∧
      IsFramingChange Flat.brane.toBraneFamily (fun _ : ℝ => s) Tangency.disc (fun t => {t})
      (fun t => -t) 0 0 :=
  ⟨Tangency.isFramingChange s isTimeChange_id.1, Tangency.isFramingChange s isTimeChange_id.2⟩

/-- **A disc which stays tangent to the field is no framing change.** -/
theorem not_isFramingChange_standing (s : ℝ) :
    ¬ IsFramingChange Flat.brane.toBraneFamily (fun _ : ℝ => s) (fun _ : Unit => Tangency.disc 0)
    (fun _ => univ)
      id 0
      () :=
  (not_crossing_of_eventuallyEq (w := fun _ _ => 1) (.of_forall fun _ => rfl) fun _ => rfl).2.2

end SkeinsOnBranes.CrossingSanity

namespace Supplements.SkeinCountCrossing

open Set Filter Topology SkeinsOnBranes
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff NNReal

/-- **An elliptic crossing** of `ℝ³` in `ℂ³`.  At the time zero the intersection number of a disc
with the chain goes from `1` to `-1`, and an annulus with the intersection number `0` is there after
this time, with the weight of the disc, or before it, with the opposite weight.  These are the
linking numbers of the curves which leave the chain; that the curves do so is not shown here. -/
theorem exists_isEllipticCrossing :
    ∃ (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))
      (B : RadialBraneFamily (fun _ => σ) (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (disc : ℝ → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ))
      (annulus : ℝ≥0 → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)),
      (∀ s x k, B.map s x k = x k) ∧
      (∀ t ≠ 0, (disc t).chainNumber B.toBraneFamily 0 = -SignType.sign t ∧
        ((disc t).LeavesChain B.toBraneFamily 0 →
          ∀ j, (disc t).linkingNumber B 0 j = -SignType.sign t)) ∧
      (∀ r, (annulus r).smoothedEuler = 0 ∧ (r ≠ 0 → (annulus r).chainNumber B.toBraneFamily 0 = 0 ∧
        ((annulus r).LeavesChain B.toBraneFamily 0 → (annulus r).linkingNumber B 0 = 0))) ∧
      ∀ e w : ℤˣ, IsEllipticCrossing B.toBraneFamily (fun _ : ℝ => 0) (Sum.elim disc annulus)
        (fun t => {c | c.elim id (fun r => ((e : ℤ) : ℝ) * r) = t})
        (fun _ c => c.elim (fun _ => (1 : ℤ)) fun _ => w) id 0 (Sum.inl 0) ↔ w = e := by
  classical
  refine ⟨_, Flat.brane, fun t => Elliptic.disc t ∅ (isNodeSet_empty _), fun r =>
    Elliptic.smoothed r, fun _ _ _ => rfl, fun t ht => ?_, fun r => ?_, fun e w =>
    ⟨CrossingSanity.eq_of_isEllipticCrossing, ?_⟩⟩
  · refine ⟨Elliptic.chainNumber_disc ht 0, fun h j => ?_⟩
    rw [NodalMap.LeavesChain.linkingNumber_eq_single (h := h) (j := j), Finsupp.single_eq_same]
    exact Elliptic.chainNumber_disc ht 0
  · beta_reduce
    obtain rfl | hr := eq_or_ne r 0
    · rw [NNReal.coe_zero, Elliptic.smoothed_zero]
      refine ⟨?_, fun h => absurd rfl h⟩
      show AlgebraicTopology.eulerCharacteristic Surface - _ = (0 : ℤ)
      rw [Disc.eulerCharacteristic_surface]
      simp
    · rw [Elliptic.smoothed_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr))]
      refine ⟨?_, fun _ => ⟨?_, fun h => ?_⟩⟩
      · show AlgebraicTopology.eulerCharacteristic Canon.Models.Annulus.Ann - _ = (0 : ℤ)
        rw [SkeinCount.eulerCharacteristic_annulus]
        simp
      · rw [Elliptic.chainNumber_annulus (Real.exp_pos _)]
      · rw [NodalMap.LeavesChain.linkingNumber_eq_single (h := h)
          (j := ((0 : EuclideanSpace ℝ (Fin 3)) : ConnectedComponents (EuclideanSpace ℝ (Fin 3)))),
          Elliptic.chainNumber_annulus (Real.exp_pos _), Finsupp.single_zero]
  · rintro rfl
    exact AdditionalLemmas.Elliptic.isEllipticCrossing w 0 CrossingSanity.isTimeChange_id.1

/-- **A hyperbolic crossing** of the product of a torus with a line in `ℂ³`.  At the time zero the
boundaries of two discs pass through each other, and a single disc is there after this time, with
the weight of the two, or before it, with the opposite weight. -/
theorem exists_isHyperbolicCrossing :
    ∃ (M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
      (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))
      (B : RadialBraneFamily (fun _ => σ) (𝓡 3) M)
      (pair : ℝ → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ))
      (disc : ℝ≥0 → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)),
      range (B.map 0) = {x | ‖x 0‖ = 1 ∧ ‖x 1‖ = 1 ∧ (x 2).im = 0} ∧
      (∀ t, range (pair t).toFun = {x | ‖x 0‖ ≤ 1 ∧ x 1 = Complex.I ∧ x 2 = 0 ∨
        x 0 = -Complex.I ∧ ‖x 1‖ ≤ 1 ∧ x 2 = -(t : ℂ)}) ∧
      (∀ r, (disc r).smoothedEuler = 1) ∧
      ∀ e w : ℤˣ, IsHyperbolicCrossing B.toBraneFamily (fun _ : ℝ => 0) (Sum.elim pair disc)
        (fun t => {c | c.elim id (fun r => ((e : ℤ) : ℝ) * r) = t})
        (fun _ c => c.elim (fun _ => (1 : ℤ)) fun _ => w) id 0 (Sum.inl 0) ↔ w = e := by
  refine ⟨_, _, Torus.brane, Hyperbolic.branches, fun r => Hyperbolic.smoothed ⟨r, r.2⟩, ?_,
    fun t => ?_, fun r => Hyperbolic.smoothedEuler_smoothed _, fun e w =>
    ⟨CrossingSanity.eq_of_isHyperbolicCrossing, ?_⟩⟩
  · refine Torus.isAxial.range_eq.trans ?_
    ext x
    simp [Torus.chain, and_assoc]
  · ext x
    constructor
    · rintro ⟨p | p, rfl⟩
      · exact .inl ⟨Torus.norm_quarter_le p, rfl, Complex.ofReal_zero⟩
      · exact .inr ⟨rfl, (norm_neg _).trans_le (Torus.norm_quarter_le p), Complex.ofReal_neg t⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · refine ⟨Sum.inl (Torus.point (x 0)), ?_⟩
        show ![Torus.quarter _, Complex.I, ((0 : ℝ) : ℂ)] = x
        rw [Torus.quarter_point h0]
        funext k
        fin_cases k <;> simp [h1, h2]
      · refine ⟨Sum.inr (Torus.point (-x 1)), ?_⟩
        show ![-Complex.I, -Torus.quarter _, ((-t : ℝ) : ℂ)] = x
        rw [Torus.quarter_point ((norm_neg _).trans_le h1)]
        funext k
        fin_cases k <;> simp [h0, h2]
  · rintro rfl
    exact AdditionalLemmas.Hyperbolic.isHyperbolicCrossing w 0 CrossingSanity.isTimeChange_id.1

/-- **A framing change** of `ℝ³` in `ℂ³`: an embedded disc whose intersection number with the chain
jumps by one at the time zero.  This is the linking number where the disc leaves the chain; that it
does so is not shown here.  If this disc stands still, then there is no framing change. -/
theorem exists_isFramingChange :
    ∃ (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))
      (B : RadialBraneFamily (fun _ => σ) (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (disc : ℝ → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) (K : ℤ),
      (∀ s x k, B.map s x k = x k) ∧
      (∀ t, (disc t).IsEmbedded ∧ (disc t).smoothedEuler = 1) ∧
      (∀ᶠ t in 𝓝[≠] 0, (disc t).IsTransverse B.toBraneFamily 0 ∧
        (disc t).chainNumber B.toBraneFamily 0 = (if 0 < t then K else K - 1) ∧
        ((disc t).LeavesChain B.toBraneFamily 0 →
          ∀ j, (disc t).linkingNumber B 0 j = if 0 < t then K else K - 1)) ∧
      IsFramingChange B.toBraneFamily (fun _ : ℝ => 0) disc (fun t => {t}) id 0 0 ∧
      ¬ IsFramingChange B.toBraneFamily (fun _ : ℝ => 0) (fun _ : Unit => disc 0) (fun _ => univ)
      id 0 () := by
  obtain ⟨K, hK⟩ := SkeinCount.exists_eventually_chainNumber_disc
  refine ⟨_, Flat.brane, Tangency.disc, K, fun _ _ _ => rfl, fun t =>
    ⟨Tangency.isEmbedded_disc t, ?_⟩, hK.mono fun t ht => ⟨ht.1, by rw [ht.2], fun h j => ?_⟩,
    (CrossingSanity.isFramingChange_disc 0).1, CrossingSanity.not_isFramingChange_standing 0⟩
  · show AlgebraicTopology.eulerCharacteristic Surface - _ = (1 : ℤ)
    rw [Disc.eulerCharacteristic_surface]
    simp
  · rw [NodalMap.LeavesChain.linkingNumber_eq_single (h := h) (j := j), Finsupp.single_eq_same,
      ht.2]

end Supplements.SkeinCountCrossing

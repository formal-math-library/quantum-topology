/-
The curves near a curve with a node.
-/
import Canon.Lemmas.BareCurves.Node.Coordinates
import Canon.Lemmas.BareCurves.Node.Euler
import Canon.Lemmas.BareCurves.Node.Opening
import Canon.Lemmas.BareCurves.Node.Smoothings
import Canon.Lemmas.BareCurves.Node.Speed

/-!
# The curves near a node

While a regular curve moves through a node, one family of other curves branches off: the curves with
a band at the node, or with a hole.

## Main results

* `BareCurves.exists_band`: the curves near a hyperbolic node.
* `BareCurves.exists_hole`: the curves near an elliptic node.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

/-- The coordinates `(z₀ + z₁) / 2`, `(z₀ - z₁) / 2`, `z₂`. -/
private def bandCoordinates : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ![(z 0 + z 1) / 2, (z 0 - z 1) / 2, z 2]
      invFun := fun z => ![z 0 + z 1, z 0 - z 1, z 2]
      map_add' := fun z w => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c z => by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun z => by ext j; fin_cases j <;> simp <;> ring
      right_inv := fun z => by ext j; fin_cases j <;> simp }

private theorem bandCoordinates_apply (z : Fin 3 → ℂ) :
    bandCoordinates z = ![(z 0 + z 1) / 2, (z 0 - z 1) / 2, z 2] := rfl

/-- The coordinates `z₀`, `-z₁`, `z₂`. -/
private def holeCoordinates : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ![z 0, -z 1, z 2]
      invFun := fun z => ![z 0, -z 1, z 2]
      map_add' := fun z w => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c z => by ext j; fin_cases j <;> simp
      left_inv := fun z => by ext j; fin_cases j <;> simp
      right_inv := fun z => by ext j; fin_cases j <;> simp }

private theorem holeCoordinates_apply (z : Fin 3 → ℂ) :
    holeCoordinates z = ![z 0, -z 1, z 2] := rfl

private theorem im_bandCoordinates (z : Fin 3 → ℂ) :
    (∀ j, (bandCoordinates z j).im = 0) ↔ ∀ j, (z j).im = 0 := by
  suffices h : (z 0).im + (z 1).im = 0 ∧ (z 0).im - (z 1).im = 0 ∧ (z 2).im = 0 ↔
      (z 0).im = 0 ∧ (z 1).im = 0 ∧ (z 2).im = 0 by
    simpa [bandCoordinates_apply, Fin.forall_fin_succ] using h
  exact ⟨fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, h2⟩,
    fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, h2⟩⟩

private theorem im_holeCoordinates (z : Fin 3 → ℂ) :
    (∀ j, (holeCoordinates z j).im = 0) ↔ ∀ j, (z j).im = 0 := by
  simp [holeCoordinates_apply, Fin.forall_fin_succ]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J₀ : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {r : ℝ}

/-- The points of a curve with a band come from the points of the half discs that are not too close
to the node. -/
private theorem Band.surjOn_map_of_subset (B : Band J₀ i t₀ u) (hr : r ∈ Ioo 0 (B.radius ^ 2))
    {D : Set u.carrier} (hD : ∀ x ∈ offDiscs B.radius r B.left B.right,
      (∀ a ∈ halfDisc B.radius, x = B.left a ∨ x = B.right a → r ≤ ‖a‖ ^ 2) → x ∈ D) :
    SurjOn (B.map r) D univ := by
  intro z _
  obtain ⟨x, hx, rfl⟩ := B.surjOn_map r hr (mem_univ z)
  by_cases h1 : ∀ a ∈ halfDisc B.radius, x = B.left a ∨ x = B.right a → r ≤ ‖a‖ ^ 2
  · exact ⟨x, hD x hx h1, rfl⟩
  push Not at h1
  have key {a b : ℂ} (hab : ‖a‖ * ‖b‖ = r) (ha : ‖a‖ ^ 2 < r) : r ≤ ‖b‖ ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg b]
  obtain ⟨a, ha, rfl | rfl, har⟩ := h1
  · obtain ⟨b, hb, hab, hrb, h2⟩ := B.exists_map_left_eq hr ha
      ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).1 hx)
    refine ⟨B.right b, hD _ ?_ fun b' hb' h3 => ?_, h2.symm⟩
    · exact offDiscs_swap ▸ (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).2 hrb
    · rcases h3 with h3 | h3
      · exact (disjoint_left.1 B.disjoint ⟨b', hb', rfl⟩ ⟨b, hb, h3⟩).elim
      · exact B.isEdgeDisc_right.injOn hb hb' h3 ▸ key hab har
  · obtain ⟨b, hb, hab, hrb, h2⟩ := B.exists_map_right_eq hr ha
      ((left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm ha).1 (offDiscs_swap ▸ hx))
    refine ⟨B.left b, hD _ ?_ fun b' hb' h3 => ?_, h2.symm⟩
    · exact (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint hb).2 hrb
    · rcases h3 with h3 | h3
      · exact B.isEdgeDisc_left.injOn hb hb' h3 ▸ key ((mul_comm _ _).trans hab) har
      · exact (disjoint_left.1 B.disjoint ⟨b, hb, h3⟩ ⟨b', hb', rfl⟩).elim

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

/-- The end of the classification of the curves near a node: a clean curve is given by its image. -/
private theorem eventually_exists_isIsomorphic {J' : ℝ → EndoField E X} (hJ : IsSmoothFamily J' t₀)
    {time : ℝ → ℝ} {path w : ℝ → u.carrier → X} {D : ℝ → Set u.carrier}
    (h : ∀ η > 0, ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
      IsClean E q.2 ∧ ∃ r ∈ Ioo 0 η, time r = q.1 ∧ range q.2.toFun = path r '' D r)
    {R : ℝ} (hR : 0 < R) {v : ℝ → BareMap (range i)} {f : ∀ r, u.carrier → (v r).carrier}
    (hv : ∀ r ∈ Ioo 0 R, (v r).IsHolomorphic (fun _ => J' (time r)) ∧ IsClean E (v r) ∧
      SurjOn (f r) (D r) univ ∧ ∀ p ∈ D r, (v r).toFun (f r p) = path r p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
      ∃ r ∈ Ioo 0 δ, r < R ∧ time r = q.1 ∧ q.2.IsIsomorphic (v r) := by
  have htime : Tendsto Prod.fst (around t₀ u) (𝓝 t₀) :=
    tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst
  obtain ⟨O, hO, hO', -⟩ := hJ
  filter_upwards [h (min δ R) (lt_min hδ hR), htime.eventually_mem hO] with q hq hqO hqJ
  refine (hq hqJ).imp_right fun ⟨h1, r, hr, hrt, h2⟩ => ?_
  have hrR : r < R := hr.2.trans_le (min_le_right _ _)
  obtain ⟨h3, h4, h5, h6⟩ := hv r ⟨hr.1, hrR⟩
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, hrR, hrt,
    isIsomorphic_of_range_eq (hO' _ hqO) hqJ (hrt ▸ h3) h1 h4 (h2.trans ?_)⟩
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨f r p, h6 p hp⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨p, hp, rfl⟩ := h5 (mem_univ y)
    exact ⟨p, hp, (h6 p hp).symm⟩

variable [SecondCountableTopology X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J' : ℝ → EndoField E X} {s : ℤˣ} {w : ℝ → u.carrier → X}

/-- **The curves near a hyperbolic node** of a regular curve are its motions and the curves with a
band at the node. -/
theorem exists_band (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀)) (hflat : IsFlat J' i (range u.toFun) t₀)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hs : HasSignFor (J' t₀) i closes u.toFun s) (hw : IsMotion J' t₀ u w)
    (hw' : IsHyperbolic E t₀ u w) :
    (∀ F ∈ around t₀ u, ∀ᶠ t in 𝓝 t₀, ∀ (v : BareMap (range i))
      (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), v.IsHolomorphic (fun _ => J' t) →
        v.toFun ∘ e = w t → (t, v) ∈ F) ∧
    ∃ B : Band J' i t₀ u, Tendsto (fun r => (B.time r, B.curve r)) (𝓝[>] 0) (around t₀ u) ∧
      (∀ r ∈ Ioo 0 (B.radius ^ 2), (B.curve r).IsHolomorphic (fun _ => J' (B.time r)) ∧
        eulerCharacteristic (B.curve r).carrier = eulerCharacteristic u.carrier - 1) ∧
      ∀ δ > 0, ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
        (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        ∃ r ∈ Ioo 0 δ, r < B.radius ^ 2 ∧ B.time r = q.1 ∧ q.2.IsIsomorphic (B.curve r) := by
  refine ⟨fun F hF => hw.eventually_mem hi hu hJ hσ hs hF, ?_⟩
  have huJ := hw.isHolomorphic hs
  obtain ⟨φ, U, κ, h, x, y, β, hxy, hy1, hy0, hyβ⟩ := hw'.exists_hasSheets hflat huJ hw
  have h0 : (0 : ℂ) ∈ halfDisc 2 := ⟨le_rfl, by simp⟩
  obtain ⟨hui, p, hp, q, hq, -, huu, -⟩ := id hw'
  have hnode : s(κ 0 0, κ 1 0) = s(p, q) := by
    refine ((huu _ _).1 (h.isFlatChart.injOn t₀ (h.mem 0 0 h0).1 (h.mem 1 0 h0).1 ?_)).resolve_left
      fun h1 => zero_ne_one (h.eq_and_eq h0 h0 h1).1
    have hy0' : y.2 0 = 0 := by rw [hyβ, mulInner_apply_zero, hy0, mul_zero]
    rw [hxy 0 0 h0 (by simp), hxy 1 0 h0 (by simp)]
    simp [inner_zero, hy0, hy0']
  have hball : halfDisc 2 ≠ ball 0 2 := fun h1 => by
    have h2 : -Complex.I ∈ halfDisc 2 := h1 ▸ by simp
    exact absurd h2.1 (by simp)
  obtain ⟨ρ, hρ, time, chart, region, path, hρ2, ht, hts, hch, hp0, hps, hpn, happ, hnear⟩ :=
    h.exists_smoothings hi hc hJ hσ hu hs (.inl ⟨rfl, by simp⟩)
      (fun p hp hpL => (hui p hp hpL).elim) (fun x y hxy => ((huu x y).1 hxy).imp_right fun h1 => by
        rw [← hnode, Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨0, 1, rfl, rfl⟩, ⟨1, 0, rfl, rfl⟩]) hxy hy1 hy0 hyβ hw
      (fun _ _ _ hw₁ hws hww hx hy hxyt hyt => IsHyperbolic.deriv_ne h huJ hw hw' hw₁ hws hww hx hy
        hxyt (hyt ▸ hy0) (hyt ▸ hyβ)) (c := 1) (fun _ => rfl) fun h => (hball h).elim
  have hρ2' : halfDisc ρ ⊆ halfDisc 2 := fun a ha => ⟨ha.1, ha.2.trans (by linarith)⟩
  have hκ (k) : IsEdgeDisc ρ (κ k) := by
    refine ⟨(h.isOpenEmbedding k).comp (.inclusion hρ2' ?_), (h.contMDiffOn k).mono hρ2',
      fun a ha => ?_⟩
    · convert (isOpen_ball (x := (0 : ℂ)) (ε := ρ)).preimage continuous_subtype_val using 1
      ext a
      exact ⟨fun h1 => mem_ball_zero_iff.2 h1.2, fun h1 => ⟨a.2.1, mem_ball_zero_iff.1 h1⟩⟩
    · rw [h.mem_boundary_iff k a (hρ2' ha), interior_halfDisc]
      exact ⟨fun h1 => not_ne_iff.1 fun h2 => h1 ⟨lt_of_le_of_ne ha.1 h2.symm,
        mem_ball_zero_iff.2 (hρ2' ha).2⟩,
        fun h1 h2 => h2.1.ne' h1⟩
  have hleft : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ halfDisc ρ, |r| ≤ ρ * ‖a‖ →
      (r, path r (κ 0 a)) ∈ region ∧
        bandCoordinates (chart r (path r (κ 0 a)) - 0) = ![a, -r / a, 0] := fun r hr a ha hra => by
    obtain ⟨h1, h2⟩ := (hpn r hr).1 0 a (hρ2' ha) ha.2 hra
    refine ⟨h1, ?_⟩
    rw [h2, bandCoordinates_apply]
    ext j
    fin_cases j
    · simp
    · simp
      ring
    · simp
  have hright : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ halfDisc ρ, |r| ≤ ρ * ‖a‖ →
      (r, path r (κ 1 a)) ∈ region ∧
        bandCoordinates (chart r (path r (κ 1 a)) - 0) = ![-r / a, a, 0] := fun r hr a ha hra => by
    obtain ⟨h1, h2⟩ := (hpn r hr).1 1 a (hρ2' ha) ha.2 hra
    refine ⟨h1, ?_⟩
    rw [h2, bandCoordinates_apply]
    ext j
    fin_cases j <;> simp <;> ring
  have hcase {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (k) : P k := by fin_cases k; exacts [h0, h1]
  have hcurve : ∀ r ∈ Ioo 0 (ρ ^ 2),
      IsCurveOn (J' (time r)) (range i) (path r) (offDiscs ρ r (κ 0) (κ 1)) := fun r hr => by
    have h1 := (hpn r (mem_ball_zero_iff.2 ((abs_of_pos hr.1).trans_lt hr.2))).2
    convert h1 using 1
    ext x
    rw [abs_of_pos hr.1]
    refine ⟨fun h2 => ?_, fun h2 a ha har => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · have h3 {a : ℂ} (ha : a ∈ halfDisc 2) (har : ρ * ‖a‖ ≤ r) : a ∈ halfDisc ρ :=
        ⟨ha.1, by nlinarith [hr.2]⟩
      exact hcase (fun a ha hxa => not_le.1 fun har => (h2 a (h3 ha har) har).1 hxa)
        fun a ha hxa => not_le.1 fun har => (h2 a (h3 ha har) har).2 hxa
    · exact (h2 0 a (hρ2' ha) h3).not_ge har
    · exact (h2 1 a (hρ2' ha) h3).not_ge har
  obtain ⟨B, hBt, hBc, hBr, hBl, hBR, hBp, hBρ, hBJ⟩ := exists_band_of_path hi hc
    (let ⟨O, hO, hO', _⟩ := hJ; eventually_of_mem hO hO') hσ hρ ht hts
    (hch.affine im_bandCoordinates (c := 0) (by simp)) (hκ 0) (hκ 1)
    ((h.disjoint 0 1 zero_ne_one).mono (image_mono hρ2') (image_mono hρ2')) hp0
    (fun x hx0 hx1 => hps x (hcase hx0 hx1)) hleft hright hcurve hu huJ hui
    fun x y => by rw [hnode]; exact huu x y
  subst hBt hBp
  have hR := B.radius_pos
  have hBκ : ∀ k, ∀ a ∈ halfDisc 2, ∀ x, x = κ k a → x = B.left a ∨ x = B.right a :=
    hcase (fun a _ x h => .inl (hBl ▸ h)) fun a _ x h => .inr (hBR ▸ h)
  -- the part of the surface that belongs to a curve
  have hoff {r s : ℝ} (hrs : r < B.radius * s) {x}
      (hx : ∀ k, ∀ a ∈ halfDisc 2, x = κ k a → s ≤ ‖a‖) :
      x ∈ offDiscs B.radius r B.left B.right := by
    intro a ha har
    have ha' := hρ2' ⟨ha.1, ha.2.trans_le hBρ⟩
    have h1 : ¬ s ≤ ‖a‖ := fun h1 => (hrs.trans_le (by gcongr)).not_ge har
    exact ⟨fun h2 => h1 (hx 0 a ha' (hBl ▸ h2)), fun h2 => h1 (hx 1 a ha' (hBR ▸ h2))⟩
  have hv : ∀ r ∈ Ioo 0 (B.radius ^ 2), (B.curve r).IsHolomorphic (fun _ => J' (B.time r)) ∧
      IsClean E (B.curve r) ∧
      SurjOn (B.map r) {p | ∀ k, ∀ a ∈ halfDisc 2, p = κ k a → r ≤ ‖a‖ ^ 2} univ ∧
      ∀ p ∈ {p | ∀ k, ∀ a ∈ halfDisc 2, p = κ k a → r ≤ ‖a‖ ^ 2},
        (B.curve r).toFun (B.map r p) = B.path r p := fun r hr => by
    have h1 : r < B.radius * √r := by
      nth_rw 1 [← Real.mul_self_sqrt hr.1.le]
      exact mul_lt_mul_of_pos_right ((Real.sqrt_lt' hR).2 hr.2) (Real.sqrt_pos.2 hr.1)
    refine ⟨hBJ r hr, B.isClean r hr, B.surjOn_map_of_subset hr fun x _ hxr k a ha hxa => ?_,
      fun p hp => B.curve_map r hr p (hoff h1 fun k a ha hpa =>
        (Real.sqrt_le_left (norm_nonneg a)).2 (hp k a ha hpa))⟩
    by_cases h2 : ‖a‖ < B.radius
    · exact hxr a ⟨ha.1, h2⟩ (hBκ k a ha x hxa)
    · nlinarith [hr.2]
  refine ⟨B, happ B.curve B.map (eventually_of_mem (Ioo_mem_nhdsGT (pow_pos hR 2)) hv)
    fun δ hδ => ?_, fun r hr => ⟨hBJ r hr, B.eulerCharacteristic_curve hr⟩,
    fun δ hδ => eventually_exists_isIsomorphic hJ hnear (pow_pos hR 2) hv hδ⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min (pow_pos hR 2) (mul_pos hR hδ)) (pow_pos hδ 2))]
    with r hr p hp q hq hpq
  obtain ⟨⟨h1, h2⟩, h3⟩ : (r < B.radius ^ 2 ∧ r < B.radius * δ) ∧ r < δ ^ 2 := by
    simpa [lt_min_iff] using hr.2
  obtain h4 | ⟨a, ha, b, hb, hab, h4⟩ := (B.map_eq_map_iff r ⟨hr.1, h1⟩ p
    (hoff h2 fun k a ha hpa => (hp k a ha hpa).le) q
    (hoff h2 fun k a ha hpa => (hq k a ha hpa).le)).1 hpq
  · exact h4
  · have h5 : ‖a‖ * ‖b‖ = r := by
      rw [← norm_mul, hab, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have h6 {a : ℂ} (ha : a ∈ halfDisc B.radius) : a ∈ halfDisc 2 :=
      hρ2' ⟨ha.1, ha.2.trans_le hBρ⟩
    obtain ⟨h7, h8⟩ : δ < ‖a‖ ∧ δ < ‖b‖ := by
      rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hp 0 a (h6 ha) (congrFun hBl a), hq 1 b (h6 hb) (congrFun hBR b)⟩
      · exact ⟨hq 0 a (h6 ha) (congrFun hBl a), hp 1 b (h6 hb) (congrFun hBR b)⟩
    nlinarith

/-- **The curves near an elliptic node** of a regular curve are its motions and the curves with a
hole at the node. -/
theorem exists_hole (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀)) (hflat : IsFlat J' i (range u.toFun) t₀)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hs : HasSignFor (J' t₀) i closes u.toFun s) (hw : IsMotion J' t₀ u w)
    (hw' : IsElliptic E t₀ u w) :
    (∀ F ∈ around t₀ u, ∀ᶠ t in 𝓝 t₀, ∀ (v : BareMap (range i))
      (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), v.IsHolomorphic (fun _ => J' t) →
        v.toFun ∘ e = w t → (t, v) ∈ F) ∧
    ∃ B : Hole J' i t₀ u, Tendsto (fun r => (B.time r, B.curve r)) (𝓝[>] 0) (around t₀ u) ∧
      (∀ r ∈ Ioo 0 (B.radius ^ 2), (B.curve r).IsHolomorphic (fun _ => J' (B.time r)) ∧
        eulerCharacteristic (B.curve r).carrier = eulerCharacteristic u.carrier - 1) ∧
      ∀ δ > 0, ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
        (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        ∃ r ∈ Ioo 0 δ, r < B.radius ^ 2 ∧ B.time r = q.1 ∧ q.2.IsIsomorphic (B.curve r) := by
  refine ⟨fun F hF => hw.eventually_mem hi hu hJ hσ hs hF, ?_⟩
  have huJ := hw.isHolomorphic hs
  obtain ⟨φ, U, κ, h, x, y, β, hxy, hy1, hy0, hyβ⟩ := hw'.exists_hasSheets hflat huJ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := by simp
  have hint (a : ℂ) (ha : a ∈ ball (0 : ℂ) 2) : κ 0 a ∈ (𝓡∂ 2).interior u.carrier := by
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, h.mem_boundary_iff 0 a ha, isOpen_ball.interior_eq]
    exact not_not.2 ha
  obtain ⟨hinj, p, hp, hpL, -⟩ := id hw'
  have hnode : κ 0 0 = p := by
    refine (hpL _ (hint 0 h0)).1 ((h.isFlatChart.mem_range_iff _ (h.mem 0 0 h0).1).2 fun j => ?_)
    have hy0' : y.2 0 = 0 := by rw [hyβ, mulInner_apply_zero, hy0, mul_zero]
    rw [hxy 0 0 h0 (by simp)]
    fin_cases j <;> simp [inner_zero, hy0, hy0']
  have hball : ball (0 : ℂ) 2 ≠ halfDisc 2 := fun h1 => by
    have h2 : -Complex.I ∈ halfDisc 2 := h1 ▸ by simp
    exact absurd h2.1 (by simp)
  obtain ⟨ρ, hρ, time, chart, region, path, hρ2, ht, hts, hch, hp0, hps, hpn, happ, hnear⟩ :=
    h.exists_smoothings hi hc hJ hσ hu hs (.inr ⟨rfl, by simp⟩)
      (fun q hq hqL => ⟨0, ((hpL q hq).1 hqL).trans hnode.symm⟩) (fun x y hxy => .inl (hinj hxy))
      hxy hy1 hy0 hyβ hw
      (fun _ _ _ hw₁ hws hww hx hy hxyt hyt => IsElliptic.deriv_ne h huJ hw hw' hw₁ hws hww hx hy
        hxyt (hyt ▸ hy0) (hyt ▸ hyβ)) (c := -1) (fun h => (hball h).elim) fun _ => rfl
  have hρ2' : ball (0 : ℂ) ρ ⊆ ball 0 2 := ball_subset_ball (by linarith)
  have hdisc : ∀ r ∈ ball 0 (ρ ^ 2), ∀ a ∈ ball 0 ρ, |r| ≤ ρ * ‖a‖ →
      (r, path r (κ 0 a)) ∈ region ∧ holeCoordinates (chart r (path r (κ 0 a)) - 0) =
        ![a + r / a, -Complex.I * (a - r / a), 0] := fun r hr a ha hra => by
    obtain ⟨h1, h2⟩ := (hpn r hr).1 0 a (hρ2' ha) (mem_ball_zero_iff.1 ha) hra
    refine ⟨h1, ?_⟩
    rw [h2, holeCoordinates_apply]
    ext j
    fin_cases j
    · simp
      ring
    · simp
      ring
    · simp
  have hcurve : ∀ r ∈ Ioo 0 (ρ ^ 2),
      IsCurveOn (J' (time r)) (range i) (path r) (κ 0 '' {a | ρ * ‖a‖ ≤ r})ᶜ := fun r hr => by
    have h1 := (hpn r (mem_ball_zero_iff.2 ((abs_of_pos hr.1).trans_lt hr.2))).2
    convert h1 using 1
    ext x
    rw [abs_of_pos hr.1]
    refine ⟨fun h2 k a _ hxa => not_le.1 fun har => h2 ⟨a, har, ?_⟩, ?_⟩
    · rw [hxa, Subsingleton.elim k 0]
    · rintro h2 ⟨a, har : ρ * ‖a‖ ≤ r, rfl⟩
      exact (h2 0 a (hρ2' (mem_ball_zero_iff.2 (by nlinarith [hr.2]))) rfl).not_ge har
  obtain ⟨B, hBt, hBc, hBr, hBd, hBp, hBρ, hBJ⟩ := exists_hole_of_path hi hc
    (let ⟨O, hO, hO', _⟩ := hJ; eventually_of_mem hO hO') hσ hρ ht hts
    (hch.affine im_holeCoordinates (c := 0) (by simp))
    ((h.isOpenEmbedding 0).comp (.inclusion hρ2' (isOpen_ball.preimage continuous_subtype_val)))
    ((h.contMDiffOn 0).mono hρ2') (fun a ha => hint a (hρ2' ha)) hp0
    (fun x hx => hps x fun k => Subsingleton.elim 0 k ▸ hx) hdisc hcurve hu huJ hinj
    fun q hq => by rw [hnode]; exact hpL q hq
  subst hBt hBp
  have hR := B.radius_pos
  have hD {r : ℝ} (hr : r < B.radius ^ 2) : {p | ∀ k, ∀ a ∈ ball 0 2, p = κ k a → r ≤ ‖a‖ ^ 2} =
      (B.disc '' {a | ‖a‖ ^ 2 < r})ᶜ := by
    ext x
    refine ⟨?_, fun h1 k a ha hxa => not_lt.1 fun har => h1 ⟨a, har, ?_⟩⟩
    · rintro h1 ⟨a, har : ‖a‖ ^ 2 < r, rfl⟩
      have h2 : a ∈ ball 0 ρ := mem_ball_zero_iff.2
        ((lt_of_pow_lt_pow_left₀ 2 hR.le (har.trans hr)).trans_le hBρ)
      exact (h1 0 a (hρ2' h2) (congrFun hBd a)).not_gt har
    · rw [hBd, hxa, Subsingleton.elim k 0]
  have hv : ∀ r ∈ Ioo 0 (B.radius ^ 2), (B.curve r).IsHolomorphic (fun _ => J' (B.time r)) ∧
      IsClean E (B.curve r) ∧
      SurjOn (B.map r) {p | ∀ k, ∀ a ∈ ball 0 2, p = κ k a → r ≤ ‖a‖ ^ 2} univ ∧
      ∀ p ∈ {p | ∀ k, ∀ a ∈ ball 0 2, p = κ k a → r ≤ ‖a‖ ^ 2},
        (B.curve r).toFun (B.map r p) = B.path r p := fun r hr => by
    rw [hD hr.2]
    exact ⟨hBJ r hr, B.isClean r hr, (B.bijOn_map r hr).surjOn, B.curve_map r hr⟩
  refine ⟨B, happ B.curve B.map (eventually_of_mem (Ioo_mem_nhdsGT (pow_pos hR 2)) hv)
    fun δ hδ => ?_, fun r hr => ⟨hBJ r hr, B.eulerCharacteristic_curve hr⟩,
    fun δ hδ => eventually_exists_isIsomorphic hJ hnear (pow_pos hR 2) hv hδ⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (pow_pos hR 2) (pow_pos hδ 2))] with r hr
  have hrR : r < B.radius ^ 2 := hr.2.trans_le (min_le_left _ _)
  refine (B.bijOn_map r ⟨hr.1, hrR⟩).injOn.mono ?_
  rw [← hD hrR]
  exact fun p hp k a ha hpa => (hr.2.trans_le (min_le_right _ _)).le.trans
    (pow_le_pow_left₀ hδ.le (hp k a ha hpa).le 2)

end BareCurves

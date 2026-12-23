import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.TopManifold.CollarRestriction

/-!
# Local systems across the special points of a surface

The marked points of a compact surface that lie on its boundary can be filled in without changing
the paths up to homotopy: the surface is pushed into its interior along a collar.  So a local system
off all marked points extends to the complement of those inside, the punctures, and near a special
point a framing is flat along the paths through that point as well.

## Main statements

* `Checks.BoundaryPush.exists_push`: a push that leaves the boundary at once.
* `Checks.BoundaryPush.exists_extension`: the extension of a local system.
* `Checks.BoundaryPush.exists_flat`: the flags near a special point.
-/

open CategoryTheory FockGoncharov Set TopManifold Topology
open scoped MatrixGroups unitInterval

noncomputable section

namespace Checks.BoundaryPush

universe u v

/-- **A push that leaves the boundary at once**, off a given compact set of interior points. -/
theorem exists_push {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold n X) {Q : Set X} (hQ : IsCompact Q)
    (hQb : Disjoint Q (boundary n X)) :
    ∃ G : C(X × I, X), (∀ x, G (x, 0) = x) ∧ (∀ x s, s ≠ 0 → G (x, s) ∉ boundary n X) ∧
      ∀ x s, G (x, s) ∈ Q → x ∈ Q := by
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hX
  -- the heights of the points of `Q` in the collar stay away from zero
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ p, k p ∈ Q → a ≤ p.2 := by
    have hS : IsCompact ((fun p : boundary n X × I => (p.2 : ℝ)) '' (k ⁻¹' Q)) :=
      (hk.isCompact_preimage hQ).image (by fun_prop)
    have h0 : (0 : ℝ) ∉ (fun p : boundary n X × I => (p.2 : ℝ)) '' (k ⁻¹' Q) := by
      rintro ⟨⟨q, r⟩, hqr, hr⟩
      obtain rfl : r = 0 := Subtype.ext hr
      rw [mem_preimage, hk0] at hqr
      exact disjoint_left.1 hQb hqr q.2
    obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl 0 h0
    refine ⟨min a 1, lt_min ha one_pos, min_le_right _ _, fun p hp => ?_⟩
    refine (min_le_left _ _).trans (not_lt.1 fun hlt => hball ?_ (mem_image_of_mem _ hp))
    rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg p.2.2.1]
  let φ : C(I × I, I) := ⟨fun p => ⟨max (p.1 : ℝ) (a * p.2 / 2), le_max_of_le_left p.1.2.1,
    max_le p.1.2.2 (by nlinarith [p.2.2.1, p.2.2.2])⟩, by fun_prop⟩
  have hφ : ∀ r s : I, (φ (r, s) : ℝ) = max (r : ℝ) (a * s / 2) := fun _ _ => rfl
  have hsmall : ∀ s : I, a * s / 2 < a := fun s => by nlinarith [s.2.1, s.2.2]
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop φ fun s => Subtype.ext <|
    (hφ 1 s).trans (max_eq_left ((hsmall s).le.trans ha1))
  have hbd : ∀ w, w ∈ boundary n X → w ∈ range k := fun w hw => ⟨(⟨w, hw⟩, 0), hk0 _⟩
  refine ⟨G, fun x => ?_, fun x s hs hx => ?_, fun x s hx => ?_⟩ <;> by_cases hxr : x ∈ range k
  · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
    rw [hGk]
    exact congrArg (fun r => k (q, r)) (Subtype.ext ((hφ r 0).trans (by simp [r.2.1])))
  · exact hGout x hxr 0
  · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
    rw [hGk] at hx
    have h : max (r : ℝ) (a * s / 2) = 0 := congrArg Subtype.val (hkY _ _ hx)
    have hs0 : (0 : ℝ) < s := s.2.1.lt_of_ne fun e => hs (Subtype.ext e.symm)
    linarith [le_max_right (r : ℝ) (a * s / 2), mul_pos ha0 hs0]
  · rw [hGout x hxr s] at hx
    exact hxr (hbd x hx)
  · obtain ⟨⟨q, r⟩, rfl⟩ := hxr
    rw [hGk] at hx
    have h : a ≤ max (r : ℝ) (a * s / 2) := ha _ hx
    rcases le_max_iff.1 h with h | h
    · rwa [show φ (r, s) = r from Subtype.ext ((hφ r s).trans
        (max_eq_left ((hsmall s).le.trans h)))] at hx
    · exact absurd h (hsmall s).not_ge
  · rwa [hGout x hxr s] at hx

variable {M : Type u} [TopologicalSpace M]

/-- The **punctures**: the marked points inside the surface. -/
def punctures (P : Finset M) : Set M :=
  {p | p ∈ P ∧ p ∉ boundary 2 M}

/-- The complement of the marked points lies in that of the punctures. -/
def inclusion (P : Finset M) : C(↥((P : Set M)ᶜ), ↥(punctures P)ᶜ) :=
  ⟨fun x => ⟨x, fun h => x.2 h.1⟩, by fun_prop⟩

variable {P : Finset M}

/-- A point that is neither a puncture nor on the boundary is not marked. -/
theorem notMem_of_notMem {x : M} (h : x ∉ boundary 2 M) (h' : x ∉ punctures P) : x ∉ P :=
  fun hx => h' ⟨hx, h⟩

/-- The push for the marked points of a surface: it keeps off the punctures, and at once off all
marked points. -/
theorem exists_push_punctures [CompactSpace M] (hM : IsTopologicalManifold 2 M) (P : Finset M) :
    ∃ G : C(M × I, M), (∀ x, G (x, 0) = x) ∧ (∀ x ∉ punctures P, ∀ s, G (x, s) ∉ punctures P) ∧
      ∀ x ∉ punctures P, ∀ s, s ≠ 0 → G (x, s) ∉ P := by
  obtain ⟨G, hG0, hGb, hGQ⟩ := exists_push hM
    ((P.finite_toSet.subset fun _ h => h.1).isCompact : IsCompact (punctures P))
    (disjoint_left.2 fun _ h => h.2)
  have h : ∀ x ∉ punctures P, ∀ s, G (x, s) ∉ punctures P := fun x hx s h => hx (hGQ x s h)
  exact ⟨G, hG0, h, fun x hx s hs => notMem_of_notMem (hGb x s hs) (h x hx s)⟩

/-- **A local system extends to the complement of the punctures.** -/
theorem exists_extension [CompactSpace M] (hM : IsTopologicalManifold 2 M) {G : Type*} [Group G]
    (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj G) :
    ∃ ρ' : FundamentalGroupoid ↥(punctures P)ᶜ ⥤ SingleObj G, ∀ ⦃x y⦄ (γ : Path x y),
      transport ρ' (γ.map (inclusion P).continuous) = transport ρ γ := by
  classical
  obtain ⟨g, hg0, hgQ, hgP⟩ := exists_push_punctures hM P
  let r : C(↥(punctures P)ᶜ, ↥((P : Set M)ᶜ)) :=
    ⟨fun x => ⟨g (x, 1), hgP x x.2 1 one_ne_zero⟩, by fun_prop⟩
  let h : (ContinuousMap.id ↥((P : Set M)ᶜ)).Homotopy (r.comp (inclusion P)) :=
    { toFun := fun z => ⟨g (z.2, z.1), fun hz => by
        rcases eq_or_ne z.1 0 with h0 | h0
        · rw [h0, hg0] at hz
          exact z.2.2 hz
        · exact hgP z.2 (fun h => z.2.2 h.1) z.1 h0 hz⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (hg0 x)
      map_one_left := fun x => rfl }
  let θ : ↥(punctures P)ᶜ → G := fun x =>
    if hx : (x : M) ∈ P then 1 else transport ρ (h.evalAt ⟨x, hx⟩)
  let τ := FundamentalGroupoid.map r ⋙ ρ
  let ρ' : FundamentalGroupoid ↥(punctures P)ᶜ ⥤ SingleObj G :=
    { obj := fun _ => SingleObj.star _
      map := fun {x y} φ => ((θ y.as)⁻¹ * τ.map φ * θ x.as : G)
      map_id := fun x => by
        show (θ x.as)⁻¹ * τ.map (𝟙 x) * θ x.as = (1 : G)
        rw [τ.map_id]
        show (θ x.as)⁻¹ * 1 * θ x.as = (1 : G)
        group
      map_comp := fun {x y z} φ ψ => by
        show (θ z.as)⁻¹ * τ.map (φ ≫ ψ) * θ x.as =
          ((θ z.as)⁻¹ * τ.map ψ * θ y.as) * ((θ y.as)⁻¹ * τ.map φ * θ x.as)
        rw [τ.map_comp]
        let b : G := τ.map ψ
        let a : G := τ.map φ
        show (θ z.as)⁻¹ * (b * a) * θ x.as =
          ((θ z.as)⁻¹ * b * θ y.as) * ((θ y.as)⁻¹ * a * θ x.as)
        group }
  refine ⟨ρ', fun x y γ => ?_⟩
  have hθ : ∀ x, θ (inclusion P x) = transport ρ (h.evalAt x) := fun x => dif_neg x.2
  have key := congrArg (classTransport ρ) (Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.map_trans_evalAt h γ))
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, classTransport_trans,
    classTransport_trans] at key
  show (θ (inclusion P y))⁻¹ * transport ρ (γ.map (r.comp (inclusion P)).continuous) *
    θ (inclusion P x) = transport ρ γ
  rw [hθ, hθ, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact key.symm

/-- **Near a marked point a framing is flat along the paths off the punctures**, so also along those
through a special point. -/
theorem exists_flat [CompactSpace M] (hM : IsTopologicalManifold 2 M) {K : Type v} [Field K] {m : ℕ}
    (L : FramedLocalSystem K m P)
    {ρ : FundamentalGroupoid ↥(punctures P)ᶜ ⥤ SingleObj PGL(m, K)}
    (hρ : ∀ ⦃x y⦄ (γ : Path x y),
      transport ρ (γ.map (inclusion P).continuous) = transport L.localSystem γ) (p : P) :
    ∃ V ∈ 𝓝 (p : M), ∀ x y (γ : Path (inclusion P x) (inclusion P y)), (∀ t, (γ t : M) ∈ V) →
      L.flag p y = transport ρ γ • L.flag p x := by
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  obtain ⟨g, hg0, hgQ, hgP⟩ := exists_push_punctures hM P
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (g.continuous.continuousAt.preimage_mem_nhds
    (show U ∈ 𝓝 (g ((p : M), (0 : I))) by rwa [hg0]))
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  let c : ℝ := min (ε / 2) 1
  have hc0 : 0 < c := lt_min (half_pos hε) one_pos
  -- the height to which the point of the path at the time `z.2` is pushed
  have hh : ∀ z : I × I, 0 ≤ (1 - (z.1 : ℝ)) * (z.2 * (1 - z.2)) ∧
      (1 - (z.1 : ℝ)) * (z.2 * (1 - z.2)) ≤ 1 := fun z =>
    have h1 := sub_nonneg.2 z.1.2.2
    have h2 := sub_nonneg.2 z.2.2.2
    ⟨mul_nonneg h1 (mul_nonneg z.2.2.1 h2), mul_le_one₀ (sub_le_self _ z.1.2.1)
      (mul_nonneg z.2.2.1 h2) (mul_le_one₀ z.2.2.2 h2 (sub_le_self _ z.2.2.1))⟩
  let s : C(I × I, I) := ⟨fun z => ⟨c * ((1 - z.1) * (z.2 * (1 - z.2))),
    mul_nonneg hc0.le (hh z).1, mul_le_one₀ (min_le_right _ _) (hh z).1 (hh z).2⟩, by fun_prop⟩
  have hs : ∀ z, (s z : ℝ) = c * ((1 - z.1) * (z.2 * (1 - z.2))) := fun _ => rfl
  have hsW : ∀ z, s z ∈ W := fun z => hεW <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hs, Icc.coe_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hc0.le (hh z).1)]
    exact (mul_le_of_le_one_right hc0.le (hh z).2).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hs0 : ∀ z, z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 → s z = 0 := fun z hz => Subtype.ext <| by
    rw [hs]
    rcases hz with h | h | h <;> simp [h]
  refine ⟨V, hV, fun x y γ hγ => ?_⟩
  have hx : (γ 0 : M) = x := congrArg Subtype.val γ.source
  have hy : (γ 1 : M) = y := congrArg Subtype.val γ.target
  let δ : Path x y :=
    { toFun := fun t => ⟨g (γ t, s (0, t)), fun h => by
        rcases eq_or_ne (s (0, t)) 0 with h0 | h0
        · rw [h0, hg0] at h
          have h1 := (hs (0, t)).symm.trans (congrArg Subtype.val h0)
          rw [Icc.coe_zero, sub_zero, one_mul, mul_eq_zero, mul_eq_zero, sub_eq_zero] at h1
          rcases h1.resolve_left hc0.ne' with h1 | h1
          · exact x.2 (hx ▸ (Subtype.ext h1 : t = 0) ▸ h)
          · exact y.2 (hy ▸ (Subtype.ext h1.symm : t = 1) ▸ h)
        · exact hgP _ (γ t).2 _ h0 h⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext <| by simp only [hs0, hg0, hx, true_or, or_true]
      target' := Subtype.ext <| by simp only [hs0, hg0, hy, or_true] }
  rw [hflat x y δ fun t => hVW ⟨hγ t, hsW _⟩, ← hρ]
  congr 1
  refine congrArg (classTransport ρ) (Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun z =>
    ⟨g (γ z.2, s z), hgQ _ (γ z.2).2 _⟩, ?_⟩, fun t => ?_, fun t => ?_⟩, fun t z hz => ?_⟩⟩)
  · fun_prop
  · rfl
  · exact Subtype.ext (by simp [hs0, hg0])
  · refine Subtype.ext ?_
    rcases hz with rfl | rfl
    · simp [hs0, hg0]
    · simp [hs0, hg0]

end Checks.BoundaryPush

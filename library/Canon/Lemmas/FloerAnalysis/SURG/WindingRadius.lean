/-
Non-negative triangle domains of a winding frame: the longitude and the radius across the band.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Mathlib.Topology.ExtendFrom

/-!
# Non-negative domains along the radius of the longitude

A triangle domain of the lower circles, the winding family and the cores that does not jump
across the longitude outside the band extends over it.  Along the radius of the longitude the
winding curve is crossed once for each turn, so below the band the value is the one at `w` less
the turns missed, `a - k`, and above it the one at `z` less those in excess, `k - a`.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.halfBands`: the closed half bands.
* `FloerAnalysis.Surgery.WindingFrame.IsPositiveDomain`: the domains considered.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_extension_of_noJump`: over a middle family.
* `FloerAnalysis.Surgery.WindingFrame.IsPositiveDomain.exists_extension`: over the longitude.
* `FloerAnalysis.Surgery.WindingFrame.IsPositiveDomain.far_values`: the values beyond the band.
* `FloerAnalysis.Surgery.WindingFrame.IsPositiveDomain.le_wPoint`, `le_zPoint`: their bounds.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- A real number that is no integer has the floor of its neighbours. -/
theorem eventually_floor_eq {r : ℝ} (h : ∀ n : ℤ, r ≠ n) : ∀ᶠ y in 𝓝 r, ⌊y⌋ = ⌊r⌋ := by
  filter_upwards [Ioo_mem_nhds ((Int.floor_le r).lt_of_ne (h _).symm) (Int.lt_floor_add_one r)]
    with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- Two angles differ by no whole number of turns when their points differ. -/
theorem sub_div_ne_intCast {x θ : ℝ} (h : Circle.exp x ≠ Circle.exp θ) (n : ℤ) :
    (x - θ) / (2 * π) ≠ n := fun e =>
  h (Circle.exp_eq_exp.2 ⟨n, by rw [div_eq_iff (by positivity)] at e; linarith⟩)

/-- The passages through an angle that is no end of the path are those through its neighbours. -/
theorem eventually_crossCount_eq {θ s t : ℝ} (hs : Circle.exp s ≠ Circle.exp θ)
    (ht : Circle.exp t ≠ Circle.exp θ) :
    ∀ᶠ φ in 𝓝 θ, crossCount φ s t = crossCount θ s t := by
  have h : ∀ x, Circle.exp x ≠ Circle.exp θ →
      ∀ᶠ φ in 𝓝 θ, ⌊(x - φ) / (2 * π)⌋ = ⌊(x - θ) / (2 * π)⌋ := fun x hx =>
    (show ContinuousAt (fun φ => (x - φ) / (2 * π)) θ by fun_prop).eventually
      (eventually_floor_eq (sub_div_ne_intCast hx))
  filter_upwards [h s hs, h t ht] with φ e₁ e₂
  rw [crossCount, crossCount, e₁, e₂]

/-- Angles of one connected set of the circle that misses the ends of a window count alike in
it. -/
theorem windowCount_eq_of_isPreconnected {θ₁ θ₂ : ℝ} {P : Set Circle} (hP : IsPreconnected P)
    (h₁ : Circle.exp θ₁ ∉ P) (h₂ : Circle.exp θ₂ ∉ P) {x y : ℝ} (hx : Circle.exp x ∈ P)
    (hy : Circle.exp y ∈ P) : HS.windowCount θ₁ θ₂ x = HS.windowCount θ₁ θ₂ y := by
  set W : Circle → ℤ := fun u => HS.windowCount θ₁ θ₂ (Complex.arg u) with hW
  have hval : ∀ z, W (Circle.exp z) = HS.windowCount θ₁ θ₂ z := fun z =>
    HS.windowCount_eq_of_exp_eq (Circle.exp_arg _)
  have hc : ContinuousOn W P := by
    intro u hu
    obtain ⟨z, rfl⟩ := Circle.exp_surjective u
    have hne : ∀ θ, Circle.exp θ ∉ P → ∀ᶠ v in 𝓝 z,
        ⌊(v - θ) / (2 * π)⌋ = ⌊(z - θ) / (2 * π)⌋ := fun θ hθ =>
      (show ContinuousAt (fun v => (v - θ) / (2 * π)) z by fun_prop).eventually
        (eventually_floor_eq (sub_div_ne_intCast fun e : Circle.exp z = _ => hθ (e ▸ hu)))
    refine (continuousWithinAt_const (b := HS.windowCount θ₁ θ₂ z)).congr_of_eventuallyEq ?_
      (hval z)
    refine mem_of_superset (mem_nhdsWithin_of_mem_nhds
      (isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds ((hne θ₁ h₁).and (hne θ₂ h₂)))) ?_
    rintro _ ⟨v, ⟨e₁, e₂⟩, rfl⟩
    change W (Circle.exp v) = _
    rw [hval, HS.windowCount, HS.windowCount, e₁, e₂]
  rw [← hval, ← hval]
  exact hP.constant hc hx hy

/-- The passages of the short path from `0` to `t`. -/
theorem crossCount_zero_left {θ t : ℝ} (hθ : |θ| < 2 * π) (ht : |t - θ| < 2 * π) :
    crossCount θ 0 t = (if θ ≤ t then 1 else 0) - if θ ≤ 0 then 1 else 0 := by
  have h : ∀ x : ℝ, |x| < 2 * π → ⌊x / (2 * π)⌋ = (if 0 ≤ x then 1 else 0) - 1 := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    have hp := Real.two_pi_pos
    split_ifs with h0 <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_lt_iff₀ hp]; linarith
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_lt_iff₀ hp]; linarith
  rw [crossCount, h _ ht, h _ (by simpa using hθ)]
  simp only [sub_nonneg]
  exact sub_sub_sub_cancel_right _ _ _

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
  {a b : ℕ}

/-- The closed half bands about the cores. -/
def halfBands : Set S :=
  ⋃ j, F.band j '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))

/-- They are closed. -/
theorem isClosed_halfBands [T2Space S] : IsClosed F.halfBands :=
  isClosed_iUnion_of_finite fun j => (F.isBand j).isClosed_image_middle

/-- A point of a band is in the half bands exactly when its height is at most a half. -/
theorem band_mem_halfBands_iff {j : Fin d} {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.band j p ∈ F.halfBands ↔ |p.2| ≤ 1 / 2 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩⟩
  obtain ⟨i, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 h
  have hq' : |q.2| ≤ 1 / 2 := abs_le.2 hq
  obtain rfl := F.band_disjoint i j q p (hq'.trans_lt (by norm_num)) hp he
  rwa [← ((F.isBand i).injective q p (hq'.trans_lt (by norm_num)) hp he).1]

/-- A point of a band off its middle circle is on no core. -/
theorem band_notMem_core {j : Fin d} {p : ℝ × ℝ} (hp : |p.2| < 1) (h0 : p.2 ≠ 0) :
    F.band j p ∉ circleSet F.core := by
  intro h
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
  obtain ⟨r, -, hr⟩ := F.exists_core_eq i u
  rw [hr] at hu
  obtain rfl := F.band_disjoint i j (r, 0) p (by simp) hp hu
  exact h0 ((F.isBand i).injective (r, 0) p (by simp) hp hu).1.symm

/-- A point of the meridian's band on the winding family has a whole number of turns. -/
theorem exists_turns_eq_of_mem_winding {s t : ℝ} (ht : |t| < 1)
    (h : F.band F.μ (s, t) ∈ circleSet (F.winding a b)) :
    ∃ m : ℤ, (s - F.s₀) / (2 * π) + windingTurns (1 / 2) (1 / 4) a b t = m := by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  rcases F.winding_cases a b j u with ⟨hj, r, -, hr⟩ | ⟨-, θ, hθ, -, hr⟩ | ⟨-, hne, hr⟩ <;>
    rw [hr] at hu
  · exact absurd (F.band_disjoint j F.μ _ _
      ((translateHeight_spec.2.2 r).trans_lt (by norm_num)) ht hu) hj
  · obtain ⟨h2, k, hk⟩ :=
      (F.isBand F.μ).injective (_, θ) (s, t) (hθ.trans (by norm_num)) ht hu
    obtain rfl : θ = t := h2
    refine ⟨-k, ?_⟩
    simp only [windingShift] at hk
    field_simp
    push_cast
    linarith
  · obtain ⟨hue, k, hk⟩ := F.eq_of_long_eq (p := (s, t)) ht hu
    have ht' : 1 / 2 ≤ |t| := not_lt.1 fun hlt => hne t hlt hue
    simp only at hk
    rw [hk, mul_div_assoc, div_self hp, mul_one]
    rcases le_abs'.1 ht' with h' | h'
    · exact ⟨k, by rw [isMiddle.windingTurns_of_le a b h', add_zero]⟩
    · exact ⟨k + a + b + 1, by rw [isMiddle.windingTurns_of_ge a b h']; push_cast; ring⟩

/-- A point of the winding family outside the half bands is on the longitude outside the band. -/
theorem exists_angle_of_notMem_halfBands {x : S} (hx : x ∈ circleSet (F.winding a b))
    (hH : x ∉ F.halfBands) :
    ∃ φ ∈ Ioo (1 / 2 : ℝ) (2 * π - 1 / 2), x = F.winding a b F.μ (Circle.exp φ) := by
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
  rcases F.winding_cases a b j u with ⟨-, r, -, hr⟩ | ⟨-, θ, hθ, -, hr⟩ | ⟨rfl, hne, hr⟩
  · rw [hr, F.band_mem_halfBands_iff] at hH
    · linarith [translateHeight_spec.2.2 r]
    · exact (translateHeight_spec.2.2 r).trans_lt (by norm_num)
  · rw [hr, F.band_mem_halfBands_iff (hθ.trans (by norm_num))] at hH
    exact absurd hθ.le hH
  · set φ := toIcoMod Real.two_pi_pos (-(1 / 2)) (Complex.arg u) with hφdef
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (-(1 / 2)) (Complex.arg (u : ℂ))
    rw [← hφdef] at hmem
    have hu : Circle.exp φ = u := by
      conv_rhs => rw [← Circle.exp_arg u]
      refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (-(1 / 2)) (Complex.arg u), ?_⟩
      rw [hφdef, toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    refine ⟨φ, ⟨?_, by linarith [hmem.2]⟩, by rw [hu]⟩
    by_contra! hle
    have hφ : |φ| ≤ 1 / 2 := abs_le.2 ⟨hmem.1, hle⟩
    rw [hr, ← hu, F.isRadius.apply_exp φ (hφ.trans_lt (by norm_num)),
      F.band_mem_halfBands_iff (hφ.trans_lt (by norm_num))] at hH
    exact hH hφ

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- A crossing tuple is read by angles on the lower circles. -/
theorem exists_lowerAngles {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) :
    ∃ par : Fin d → ℝ, SymmetricProductSpace.mk (fun i => F.lower i (Circle.exp (par i))) =
      SymmetricProductSpace.mk fun j => F.core j (σ j) := by
  obtain ⟨e, he⟩ := hσ
  choose u hu using he
  refine ⟨fun i => Complex.arg (u (e.symm i)), (mk_fibres _ _).2 ⟨e, funext fun j => ?_⟩⟩
  simp only [comp_apply, Circle.exp_arg, Equiv.symm_apply_apply]
  exact (hu j).symm

/-- The angle and the turns of the winding curve over a generator. -/
theorem bandAngle_turns {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    {k : ℕ} (hk : k ≤ a + b) :
    let θ := bandAngle (1 / 2) (1 / 4) a b F.s₀ (coreLevel F.s₀ (σ F.μ) - 2 * π * k)
    θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ windingTurns (1 / 2) (1 / 4) a b θ ∈ Ioo (k : ℝ) (k + 1) ∧
      F.winding a b F.μ (Circle.exp θ) = F.band F.μ (coreLevel F.s₀ (σ F.μ), θ) := by
  intro θ
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨p, hp⟩ := hσ
  have hq := hW.coreLevel_mem_Ioo (hp F.μ)
  obtain ⟨hθ, hs⟩ : θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      F.s₀ + windingShift (1 / 2) (1 / 4) a b θ = coreLevel F.s₀ (σ F.μ) - 2 * π * k :=
    isMiddle.bandAngle_spec (level_mem_Ioo hq hk)
  refine ⟨hθ, ⟨?_, ?_⟩, ?_⟩
  · rw [windingShift] at hs
    nlinarith [hq.2, Real.two_pi_pos]
  · rw [windingShift] at hs
    nlinarith [hq.1, Real.two_pi_pos]
  · rw [winding_self, F.isRadius.windingCurve_exp (F.isBand _) a b (abs_lt.2
      ⟨lt_of_le_of_lt (by norm_num) hθ.1, hθ.2.trans_le (by norm_num)⟩), hs,
      show coreLevel F.s₀ (σ F.μ) - 2 * π * k =
        coreLevel F.s₀ (σ F.μ) + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (F.isBand _).periodic_int]

/-- **The radius of a point.**  A point of the tuple over `σ` is on the radius of the point of
`σ`, at a height at most a half. -/
theorem exists_radius {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    {k : ℕ} (hk : k ≤ a + b) (j : Fin d) :
    ∃ r h : ℝ, |h| ≤ 1 / 2 ∧ F.core j (σ j) = F.band j (r, 0) ∧
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j) =
        F.band j (r, h) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨hθ, -, he⟩ := F.bandAngle_turns (a := a) (b := b) hσ hk
    refine ⟨coreLevel F.s₀ (σ F.μ), _, (abs_lt.2 hθ).le, ?_, by rw [windingTuple, update_self, he]⟩
    conv_lhs => rw [← exp_coreLevel F.s₀ (σ F.μ), F.core_exp]
  · obtain ⟨s, hs⟩ := Circle.exp_surjective (σ j)
    refine ⟨s, translateHeight s, (translateHeight_spec.2.2 s).trans (by norm_num), ?_, ?_⟩
    · rw [← hs, F.core_exp]
    · rw [windingTuple, update_of_ne hj, id_eq, ← hs, F.winding_exp a b hj]

/-- A non-negative domain of a triangle of the lower circles, the winding family and the cores
from the generator over `σ` with `k` turns by `Θ` to `v`, with no passage of the longitude
outside the band. -/
structure IsPositiveDomain (F : WindingFrame S d) (a b : ℕ) (σ : Fin d → Circle) (k : ℕ)
    (v : SymmetricProductSpace S d) (f : S → ℤ) : Prop where
  /-- It is the domain of a triangle. -/
  isTriangleDomain : HS.IsTriangleDomain F.lower (F.winding a b) F.core
    (SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (F.theta a b) v f
  /-- It is non-negative on the regions. -/
  nonneg : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core,
    0 ≤ f u
  /-- It does not jump across the longitude outside the band. -/
  hasJump_long : ∃ φ ∈ Ioo (1 / 2 : ℝ) (2 * π - 1 / 2),
    F.winding a b F.μ (Circle.exp φ) ∉ circleSet F.lower ∪ circleSet F.core ∧
      HasJump f (F.winding a b F.μ) φ 0

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The regions are the complement of the curves. -/
theorem regions_eq_compl (A B C : Set S) : (univ \ (A ∪ B)) \ C = (A ∪ B ∪ C)ᶜ := by
  ext x
  simp [not_or]

/-- The curves of the triple are closed. -/
theorem isClosed_curves (a b : ℕ) :
    IsClosed (circleSet F.lower) ∧ IsClosed (circleSet (F.winding a b)) ∧
      IsClosed (circleSet F.core) :=
  ⟨isClosed_iUnion_of_finite fun i => F.isCurveFamily_lower.isClosed_range i,
    isClosed_iUnion_of_finite fun i => (F.isCurveFamily_winding a b).isClosed_range i,
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_core.isClosed_range i⟩

/-- **Extension over a middle family.**  A domain of the lower circles, the family `ξ` and the
cores that is non-negative and does not jump across `ξ` outside the half bands has there one
value near every point off the lower circles and the cores. -/
theorem exists_extension_of_noJump {f : S → ℤ} {ξ : Fin d → Circle → S}
    (hξ : CurveFamily.IsCurveFamily ξ)
    {x y v : SymmetricProductSpace S d} (hdom : HS.IsTriangleDomain F.lower ξ F.core x y v f)
    (hnn : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core, 0 ≤ f u)
    (hj : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands, u ∈ circleSet ξ →
      ∃ j φ, u = ξ j (Circle.exp φ) ∧ HasJump f (ξ j) φ 0) :
    ∃ g : S → ℤ,
      ContinuousOn g ((univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands) ∧
        ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
          0 ≤ g u ∧ ∀ᶠ y in 𝓝 u,
            y ∈ (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core → f y = g u := by
  set T := (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core with hT
  have hA : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_lower.isClosed_range i
  have hC : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_core.isClosed_range i
  have hB : IsClosed (circleSet ξ) := isClosed_iUnion_of_finite fun i => hξ.isClosed_range i
  have hTc := regions_eq_compl (circleSet F.lower) (circleSet ξ) (circleSet F.core)
  have hconst := hdom.const
  rw [hTc] at hconst
  have hclosed := (hA.union hB).union hC
  have hloc : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
      u ∈ closure T ∧ ∃ l, ∀ᶠ y in 𝓝 u, y ∈ T → f y = l := by
    intro u hu'
    obtain ⟨⟨-, hu⟩, huH⟩ := hu'
    by_cases huB : u ∈ circleSet ξ
    · obtain ⟨j, φ, rfl, hj⟩ := hj u ⟨⟨mem_univ _, hu⟩, huH⟩ huB
      obtain ⟨hcl, l, hl⟩ := HS.exists_eventually_eq_of_hasJump_zero hclosed hconst
        hξ (hA.union hC) (subset_union_right.trans subset_union_left)
        (fun x hx => by rcases hx with (hx | hx) | hx <;> tauto) hu hj
      rw [hT, hTc]
      exact ⟨hcl, l, hl⟩
    · have huT : u ∈ T := ⟨⟨mem_univ _, not_or.2 ⟨fun h => hu (Or.inl h), huB⟩⟩,
        fun h => hu (Or.inr h)⟩
      exact ⟨subset_closure huT, f u,
        (HS.eventually_eq_of_components hclosed hconst (by rwa [hT, hTc] at huT)).mono
          fun _ hy _ => hy⟩
  choose! hcl l hl using hloc
  have hlim : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
      Tendsto f (𝓝[T] u) (𝓝 (l u)) := fun u hu =>
    tendsto_const_nhds.congr' ((eventually_nhdsWithin_iff.2 (hl u hu)).mono fun _ h => h.symm)
  refine ⟨extendFrom T f, continuousOn_extendFrom hcl fun u hu => ⟨_, hlim u hu⟩, fun u hu => ?_⟩
  rw [extendFrom_eq (hcl u hu) (hlim u hu)]
  obtain ⟨y, hy, hyT⟩ := mem_closure_iff_nhds.1 (hcl u hu) _ (hl u hu)
  exact ⟨hy hyT ▸ hnn y hyT, hl u hu⟩

namespace IsPositiveDomain

variable {F} {σ : Fin d → Circle} {k : ℕ} {v : SymmetricProductSpace S d} {f : S → ℤ}
  (h : IsPositiveDomain F a b σ k v f) (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
  (hk : k ≤ a + b)

include h hσ hk

/-- The jumps across the winding curve: those of the short path from the angle of `Θ`. -/
theorem hasJump_winding {θ : ℝ}
    (hθ : F.winding a b F.μ (Circle.exp θ) ∉ circleSet F.lower ∪ circleSet F.core) :
    HasJump f (F.winding a b F.μ) θ (crossCount θ 0
      (bandAngle (1 / 2) (1 / 4) a b F.s₀ (coreLevel F.s₀ (σ F.μ) - 2 * π * k))) := by
  set θk := bandAngle (1 / 2) (1 / 4) a b F.s₀ (coreLevel F.s₀ (σ F.μ) - 2 * π * k)
  obtain ⟨hθk, -⟩ := F.bandAngle_turns (a := a) (b := b) hσ hk
  obtain ⟨s, t, hs, ht, hjump⟩ := h.isTriangleDomain.upper
  have hw := F.isCurveFamily_winding a b
  have es : Circle.exp (s F.μ) = Circle.exp 0 := by
    rw [HS.exp_eq_of_mk_eq hw (t := F.thetaAngle) hs F.μ, thetaAngle, if_pos rfl]
  have et : Circle.exp (t F.μ) = Circle.exp θk := by
    have := congrFun ((isClosedEmbedding_mk_curves hw).injective
      (a₁ := fun j => Circle.exp (t j))
      (a₂ := windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k) ht) F.μ
    simpa only [windingTuple, update_self] using this
  obtain ⟨φ, hφ, hφC, hφ0⟩ := h.hasJump_long
  have hshort : crossCount φ 0 θk = 0 := by
    have hπ := Real.pi_gt_three
    rw [crossCount_zero_left (abs_lt.2 ⟨by linarith [hφ.1], hφ.2.trans_le
        (sub_le_self _ (by norm_num))⟩)
      (abs_lt.2 ⟨by linarith [hθk.1, hφ.2], by linarith [hθk.2, hφ.1]⟩),
      if_neg ((hθk.2.trans_le hφ.1.le).not_ge), if_neg (by linarith [hφ.1]), sub_self]
  rw [← HS.crossCount_eq_of_eq_zero es et hshort ((hjump _ φ hφC).unique hφ0) θ]
  exact hjump _ θ hθ

/-- **Extension over the longitude.**  Outside the half bands the domain has one value near every
point off the lower circles and the cores. -/
theorem exists_extension : ∃ g : S → ℤ,
    ContinuousOn g ((univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands) ∧
      ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
        0 ≤ g u ∧ ∀ᶠ y in 𝓝 u,
          y ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core →
            f y = g u := by
  obtain ⟨hθk, -⟩ := F.bandAngle_turns (a := a) (b := b) hσ hk
  refine F.exists_extension_of_noJump (F.isCurveFamily_winding a b) h.isTriangleDomain h.nonneg
    fun u hu huB => ?_
  obtain ⟨⟨-, hu⟩, huH⟩ := hu
  obtain ⟨φ, hφ, rfl⟩ := F.exists_angle_of_notMem_halfBands huB huH
  have hj := h.hasJump_winding hσ hk hu
  rw [crossCount_zero_left
    (abs_lt.2 ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩)
    (abs_lt.2 ⟨by linarith [hθk.1, hφ.2], by linarith [hθk.2, hφ.1, Real.pi_pos]⟩),
    if_neg (by linarith [hθk.2, hφ.1]), if_neg (by linarith [hφ.1]), sub_self] at hj
  exact ⟨F.μ, φ, rfl, hj⟩

omit [RiemannSurface S] h hσ hk in
/-- A point of the radius of the longitude away from the whole turns is off all curves. -/
theorem radius_mem_regions {t : ℝ} (ht : |t| < 1) (h0 : t ≠ 0)
    (hturn : ∀ n : ℤ, windingTurns (1 / 2) (1 / 4) a b t ≠ n) :
    F.band F.μ (F.s₀, t) ∈
      (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core := by
  refine ⟨⟨mem_univ _, not_or.2 ⟨F.notMem_lower ht, fun hw => ?_⟩⟩, F.notMem_core ht h0⟩
  obtain ⟨m, hm⟩ := F.exists_turns_eq_of_mem_winding ht hw
  exact hturn m (by simpa using hm)

/-- The change across one whole turn of the radius. -/
theorem radius_sub_eq {t τ : ℝ} (ht : |t| < 1 / 2) (hτ : 0 < τ) {n : ℤ}
    (hn : windingTurns (1 / 2) (1 / 4) a b t = n)
    (hoff : ∀ u ∈ Icc (-τ) τ, u ≠ 0 → F.band F.μ (F.s₀, t + u) ∈
      (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core) :
    f (F.band F.μ (F.s₀, t + τ)) - f (F.band F.μ (F.s₀, t - τ)) =
      (if n ≤ a then 1 else 0) - if n ≤ k then 1 else 0 := by
  have ht1 : |t| < 1 := ht.trans (by norm_num)
  obtain ⟨hθk, hturn, -⟩ := F.bandAngle_turns (a := a) (b := b) hσ hk
  set θk := bandAngle (1 / 2) (1 / 4) a b F.s₀ (coreLevel F.s₀ (σ F.μ) - 2 * π * k) with hθkd
  obtain ⟨hA, hB, hC⟩ := F.isClosed_curves a b
  have hTc := regions_eq_compl (circleSet F.lower) (circleSet (F.winding a b)) (circleSet F.core)
  have hconst := h.isTriangleDomain.const
  rw [hTc] at hconst hoff
  have hw := F.isCurveFamily_winding a b
  have hwθ : ∀ φ : ℝ, |φ| < 1 → F.winding a b F.μ (Circle.exp φ) =
      F.band F.μ (F.s₀ + windingShift (1 / 2) (1 / 4) a b φ, φ) := fun φ hφ => by
    rw [winding_self, F.isRadius.windingCurve_exp (F.isBand _) a b hφ]
  have hper : F.band F.μ (F.s₀ + windingShift (1 / 2) (1 / 4) a b t, t) =
      F.band F.μ (F.s₀, t) := by
    rw [windingShift, hn, show F.s₀ + -(2 * π * (n : ℝ)) = F.s₀ + ((-n : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, (F.isBand _).periodic_int]
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [windingTurns_zero] at hn
    have h1 : (2 * (a : ℤ) + 1 : ℤ) = 2 * n := by
      exact_mod_cast (by linarith : (2 * (a : ℝ) + 1) = 2 * n)
    omega
  have hnot : F.winding a b F.μ (Circle.exp t) ∉ circleSet F.lower ∪ circleSet F.core := by
    rw [hwθ t ht1, hper]
    exact not_or.2 ⟨F.notMem_lower ht1, F.notMem_core ht1 ht0⟩
  have hloc : ∀ᶠ y in 𝓝 (F.winding a b F.μ (Circle.exp t)),
      y ∈ circleSet F.lower ∪ circleSet (F.winding a b) ∪ circleSet F.core →
        y ∈ range (F.winding a b F.μ) := by
    obtain ⟨V, hV, hxV, hVc⟩ := exists_isOpen_arc hw F.μ t (A := univ) univ_mem
    filter_upwards [hV.mem_nhds hxV, (hA.union hC).isOpen_compl.mem_nhds hnot] with y hyV hy hyC
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1
      (show y ∈ circleSet (F.winding a b) by simp only [mem_compl_iff, mem_union] at hy hyC; tauto)
    exact ⟨u, by rw [(hVc j u hyV).1]⟩
  -- the two velocities
  set D := Isotopy.bandDeriv (F.band F.μ) (F.s₀, t) with hD
  have hvel : coordVelocity (F.winding a b F.μ) (F.band F.μ (F.s₀, t)) (Circle.exp t) =
      D (-(2 * π * deriv (windingTurns (1 / 2) (1 / 4) a b) t), 1) := by
    have hb := (F.isBand F.μ).velocity_eq (hw.contMDiff F.μ)
      (q := fun φ => (F.s₀ + windingShift (1 / 2) (1 / 4) a b φ, φ))
      (v := (-(2 * π * deriv (windingTurns (1 / 2) (1 / 4) a b) t), 1)) (θ := t)
      (((((contDiff_windingTurns _ _ a b).differentiable (by simp)) t).hasDerivAt.const_mul
        (2 * π)).neg.const_add F.s₀ |>.prodMk (hasDerivAt_id t))
      (by
        filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht1)]
          with φ hφ
        exact hwθ φ hφ)
    have hx : F.band F.μ (F.s₀, t) = F.winding a b F.μ (Circle.exp t) := by rw [hwθ t ht1, hper]
    rw [hx, (hasDerivAt_coordVelocity (hw.contMDiff F.μ) (mem_chart_source ℂ _)).unique
      (hasDerivAt_velocity (hw.contMDiff F.μ) t), hb, hD,
      show F.s₀ + windingShift (1 / 2) (1 / 4) a b t = F.s₀ + ((-n : ℤ) : ℝ) * (2 * π) by
        rw [windingShift, hn]; push_cast; ring, (F.isBand _).bandDeriv_periodic_int]
  have hσd : HasDerivAt (fun u : ℝ => chartAt ℂ (F.band F.μ (F.s₀, t))
      (F.band F.μ (F.s₀, t + u))) (D (0, 1)) 0 :=
    ((F.isBand F.μ).hasFDerivAt_bandDeriv (F.s₀, t)).comp_hasDerivAt_of_eq
      (f := fun u : ℝ => (F.s₀, t + u)) 0
      ((hasDerivAt_const (0 : ℝ) F.s₀).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)) (by simp)
  have hsign : (conj (coordVelocity (F.winding a b F.μ) (F.band F.μ (F.s₀, t))
      (Circle.exp t)) * D (0, 1)).im < 0 := by
    have e : ∀ u w : ℂ, (conj u * w).im = signedArea u w := fun u w => by
      simp [signedArea, Complex.mul_im]; exact rfl
    rw [hvel, e, Isotopy.signedArea_map]
    simp only [mul_zero, mul_one, sub_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos Real.two_pi_pos
      (isMiddle.deriv_windingTurns_pos a b (abs_lt.1 ht)))) (F.band_pos F.μ (F.s₀, t) ht1)
  have key := (HS.sub_eq_of_crossing_path ((hA.union hB).union hC) hconst (hw.injective F.μ)
    (hw.contMDiff F.μ) (hw.velocity_ne_zero F.μ) (h.hasJump_winding hσ hk hnot) hloc
    (x₀ := F.band F.μ (F.s₀, t)) (by rw [hwθ t ht1, hper]; exact mem_chart_source ℂ _) hτ
    (σ := fun u => F.band F.μ (F.s₀, t + u))
    (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)
    (by simp only [add_zero]; rw [hwθ t ht1, hper]) hoff hσd).2 hsign
  simp only [← sub_eq_add_neg] at key
  rw [key, ← hθkd, crossCount_zero_left (by linarith [Real.pi_gt_three])
    (abs_lt.2 ⟨by linarith [hθk.1, (abs_lt.1 ht).2, Real.pi_gt_three],
      by linarith [hθk.2, (abs_lt.1 ht).1, Real.pi_gt_three]⟩)]
  -- the two sides in whole turns
  have hI := abs_lt.1 ht
  have hm := isMiddle.strictMonoOn_windingTurns (δ := 1 / 2) (ε := 1 / 4) a b
  have e₁ : t ≤ θk ↔ n ≤ k := by
    rw [← hm.le_iff_le (Ioo_subset_Icc_self hI) (Ioo_subset_Icc_self hθk), hn]
    constructor <;> intro h'
    · have : (n : ℝ) < ((k : ℤ) + 1 : ℤ) := by push_cast; linarith [hturn.2]
      have := Int.cast_lt.1 this
      omega
    · have : (n : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_le.2 h'
      push_cast at this
      exact this.trans hturn.1.le
  have e₂ : t ≤ 0 ↔ n ≤ a := by
    rw [← hm.le_iff_le (Ioo_subset_Icc_self hI) (by norm_num), hn, windingTurns_zero]
    constructor <;> intro h'
    · have : (n : ℝ) < ((a : ℤ) + 1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
    · have : (n : ℝ) ≤ ((a : ℤ) : ℝ) := Int.cast_le.2 h'
      push_cast at this
      exact le_add_of_le_of_nonneg this (by norm_num)
  simp only [e₁, e₂, neg_sub]

/-- **The values along the radius.**  On a part of the band without the middle circle the value
less the turns passed is constant. -/
theorem radius_eq {u w : ℝ} (hu : -(1 / 2) ≤ u) (hw : w ≤ 1 / 2) (h0 : (0 : ℝ) ∉ Ioo u w)
    {t t' : ℝ} (ht : t ∈ Ioo u w) (ht' : t' ∈ Ioo u w)
    (hn : ∀ n : ℤ, windingTurns (1 / 2) (1 / 4) a b t ≠ n)
    (hn' : ∀ n : ℤ, windingTurns (1 / 2) (1 / 4) a b t' ≠ n) :
    f (F.band F.μ (F.s₀, t)) - (min ⌊windingTurns (1 / 2) (1 / 4) a b t⌋ a -
        min ⌊windingTurns (1 / 2) (1 / 4) a b t⌋ k) =
      f (F.band F.μ (F.s₀, t')) - (min ⌊windingTurns (1 / 2) (1 / 4) a b t'⌋ a -
        min ⌊windingTurns (1 / 2) (1 / 4) a b t'⌋ k) := by
  set g := windingTurns (1 / 2) (1 / 4) a b with hg
  have hgc : Continuous g := (contDiff_windingTurns _ _ a b).continuous
  have hIoo : ∀ x ∈ Ioo u w, x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ |x| < 1 ∧ x ≠ 0 := fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun e => h0 (e ▸ hx)⟩
  obtain ⟨hA, hB, hC⟩ := F.isClosed_curves a b
  have hclosed := (hA.union hB).union hC
  have hTc := regions_eq_compl (circleSet F.lower) (circleSet (F.winding a b)) (circleSet F.core)
  have hconst := h.isTriangleDomain.const
  rw [hTc] at hconst
  set G : ℝ → S := fun x => F.band F.μ (F.s₀, x) with hG
  have hGc : Continuous G := (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  have hmem : ∀ x ∈ Ioo u w, (∀ n : ℤ, g x ≠ n) →
      G x ∈ (circleSet F.lower ∪ circleSet (F.winding a b) ∪ circleSet F.core)ᶜ := fun x hx hxn =>
    hTc ▸ radius_mem_regions (hIoo x hx).2.1 (hIoo x hx).2.2 hxn
  set D : Set ℝ := {x | ∀ n : ℤ, g x ≠ n}
  -- near a whole turn
  have hnear : ∀ x ∈ Ioo u w, ∀ n : ℤ, g x = n → ∃ τ > 0,
      (∀ y, |y - x| ≤ τ → y ∈ Ioo u w) ∧
      (∀ y, x < y → y ≤ x + τ → y ∈ D ∧ ⌊g y⌋ = n) ∧
      ∀ y, x - τ ≤ y → y < x → y ∈ D ∧ ⌊g y⌋ = n - 1 := by
    intro x hx n hxn
    have hev : ∀ᶠ y in 𝓝 x, y ∈ Ioo u w := isOpen_Ioo.mem_nhds hx
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (hgc.continuousAt.eventually
      (Ioo_mem_nhds (by linarith : (n : ℝ) - 1 < g x) (by linarith : g x < (n : ℝ) + 1))))
    have hb : ∀ y, |y - x| ≤ ε / 2 → y ∈ Ioo u w ∧ g y ∈ Ioo ((n : ℝ) - 1) (n + 1) := fun y hy =>
      hball (by rw [Real.dist_eq]; linarith)
    have hmono := isMiddle.strictMonoOn_windingTurns (δ := 1 / 2) (ε := 1 / 4) a b
    refine ⟨ε / 2, half_pos hε, fun y hy => (hb y hy).1, fun y hxy hy => ?_, fun y hy hyx => ?_⟩
    · obtain ⟨hyJ, -, hy2⟩ := hb y (abs_le.2 ⟨by linarith, by linarith⟩)
      have hlt : (n : ℝ) < g y := hxn ▸ hmono (Ioo_subset_Icc_self (hIoo x hx).1)
        (Ioo_subset_Icc_self (hIoo y hyJ).1) hxy
      refine ⟨fun m hm => ?_, Int.floor_eq_iff.2 ⟨hlt.le, hy2⟩⟩
      rw [hm] at hlt hy2
      have h1 := Int.cast_lt.1 hlt
      have h2 : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 h2
      omega
    · obtain ⟨hyJ, hy1, -⟩ := hb y (abs_le.2 ⟨by linarith, by linarith⟩)
      have hlt : g y < (n : ℝ) := hxn ▸ hmono (Ioo_subset_Icc_self (hIoo y hyJ).1)
        (Ioo_subset_Icc_self (hIoo x hx).1) hyx
      refine ⟨fun m hm => ?_, Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      rw [hm] at hlt hy1
      have h1 := Int.cast_lt.1 hlt
      have h2 : ((n - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 h2
      omega
  refine eq_of_forall_exists_nhds_eq (φ := fun x => f (G x) - (min ⌊g x⌋ a - min ⌊g x⌋ k))
    (D := D) (isPreconnected_Ioo (a := u) (b := w)) (fun x hx => ?_) (fun x hx => ?_)
    ⟨ht, hn⟩ ⟨ht', hn'⟩
  · by_cases hxD : x ∈ D
    · exact subset_closure hxD
    · obtain ⟨n, hxn⟩ : ∃ n : ℤ, g x = n := by simpa [D] using hxD
      obtain ⟨τ, hτ, -, hright, -⟩ := hnear x hx n hxn
      refine mem_closure_of_tendsto (f := id) (b := 𝓝[>] x) nhdsWithin_le_nhds ?_
      filter_upwards [Ioc_mem_nhdsGT (by linarith : x < x + τ)] with y hy
      exact (hright y hy.1 hy.2).1
  · by_cases hxD : x ∈ D
    · refine ⟨_, (hGc.continuousAt.eventually
        (HS.eventually_eq_of_components hclosed hconst (hmem x hx hxD))).and
        (hgc.continuousAt.eventually (eventually_floor_eq hxD)),
        f (G x) - (min ⌊g x⌋ a - min ⌊g x⌋ k), fun y hy => ?_⟩
      obtain ⟨⟨e₁, e₂⟩, -⟩ := hy
      simp only [e₁, e₂]
    · obtain ⟨n, hxn⟩ : ∃ n : ℤ, g x = n := by simpa [D] using hxD
      obtain ⟨τ, hτ, hJ, hright, hleft⟩ := hnear x hx n hxn
      have hoff : ∀ y, x - τ ≤ y → y ≤ x + τ → y ≠ x →
          G y ∈ (circleSet F.lower ∪ circleSet (F.winding a b) ∪ circleSet F.core)ᶜ := by
        intro y h1 h2 hne
        refine hmem y (hJ y (abs_le.2 ⟨by linarith, by linarith⟩)) ?_
        rcases lt_or_gt_of_ne hne with h' | h'
        exacts [(hleft y h1 h').1, (hright y h' h2).1]
      have hside : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Icc (x - τ) (x + τ) → x ∉ I →
          ∀ y ∈ I, ∀ z ∈ I, f (G y) = f (G z) := by
        intro I hI hIs hxI y hy z hz
        have hsub : G '' I ⊆
            (circleSet F.lower ∪ circleSet (F.winding a b) ∪ circleSet F.core)ᶜ := by
          rintro _ ⟨r, hr, rfl⟩
          exact hoff r (hIs hr).1 (hIs hr).2 fun e => hxI (e ▸ hr)
        exact (hconst _ (hsub ⟨y, hy, rfl⟩) _
          ((hI.image _ hGc.continuousOn).subset_connectedComponentIn ⟨y, hy, rfl⟩ hsub
            ⟨z, hz, rfl⟩)).symm
      have hjmp := h.radius_sub_eq hσ hk (t := x) (abs_lt.2 (hIoo x hx).1) hτ hxn
        fun r hr hr0 => hTc ▸ hoff (x + r) (by linarith [hr.1]) (by linarith [hr.2]) (by simpa)
      refine ⟨Ioo (x - τ) (x + τ), Ioo_mem_nhds (by linarith) (by linarith),
        f (G (x + τ)) - (min n a - min n k), fun y hy => ?_⟩
      obtain ⟨⟨hy1, hy2⟩, hyD⟩ := hy
      rcases lt_trichotomy y x with hyx | hyx | hyx
      · rw [(hleft y hy1.le hyx).2, hside (Ico (x - τ) x) isPreconnected_Ico
          (fun r hr => ⟨hr.1, by linarith [hr.2]⟩) right_notMem_Ico y ⟨hy1.le, hyx⟩ (x - τ)
          ⟨le_rfl, by linarith⟩]
        simp only [hG] at hjmp ⊢
        split_ifs at hjmp with h1 h2 h2 <;> omega
      · exact absurd (hyx ▸ hxn) (hyD n)
      · rw [(hright y hyx hy2.le).2, hside (Ioc x (x + τ)) isPreconnected_Ioc
          (fun r hr => ⟨by linarith [hr.1], hr.2⟩) left_notMem_Ioc y ⟨hyx, hy2.le⟩ (x + τ)
          ⟨by linarith, le_rfl⟩]

omit hσ hk in
/-- From the band to a far point: a slanted segment beside the longitude meets no curve. -/
theorem eq_of_segment {g : S → ℤ} {e t t₀ : ℝ} (he : e = 1 ∨ e = -1) (ht : |t| < 1)
    (ht₀ : |t₀| < 1)
    (hg : ∀ᶠ y in 𝓝 (F.band F.μ (F.s₀, t₀)),
      y ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core →
        f y = g (F.band F.μ (F.s₀, t₀)))
    (h0 : (0 : ℝ) ∉ uIcc t₀ t)
    (hturn : ∀ η ∈ Ioo 0 π, ∀ u ∈ Icc (0 : ℝ) 1, ∀ m : ℤ,
      e * u * η / (2 * π) + windingTurns (1 / 2) (1 / 4) a b (t + u * (t₀ - t)) ≠ m) :
    f (F.band F.μ (F.s₀, t)) = g (F.band F.μ (F.s₀, t₀)) := by
  obtain ⟨hA, -, -⟩ := F.isClosed_curves a b
  have hc : Continuous fun η : ℝ => F.band F.μ (F.s₀ + η, 0) :=
    (F.isBand _).contMDiff.continuous.comp (by fun_prop)
  have hc₀ : Continuous fun η : ℝ => F.band F.μ (F.s₀ + η, t₀) :=
    (F.isBand _).contMDiff.continuous.comp (by fun_prop)
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), F.band F.μ (F.s₀ + η, 0) ∉ circleSet F.lower :=
    hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (hA.isOpen_compl.mem_nhds
      (show F.band F.μ (F.s₀ + 0, 0) ∉ circleSet F.lower by
        simpa using F.notMem_lower (t := 0) (by simp)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hev.and ((hc₀.tendsto' 0 (F.band F.μ (F.s₀, t₀)) (by simp)).eventually hg))
  set η := min (ε / 2) 1 with hη
  have hη0 : 0 < η := lt_min (half_pos hε) one_pos
  set P : ℝ → S := fun u => F.band F.μ (F.s₀ + e * u * η, t + u * (t₀ - t)) with hP
  have habs : ∀ u ∈ Icc (0 : ℝ) 1, |e * u * η| < ε := fun u hu => by
    rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_pos hη0,
      show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul]
    nlinarith [hu.2, min_le_left (ε / 2) 1]
  have hsub : P '' Icc (0 : ℝ) 1 ⊆
      (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core := by
    rintro _ ⟨u, hu, rfl⟩
    have hbetween : t + u * (t₀ - t) ∈ uIcc t₀ t := by
      rcases le_total t₀ t with h' | h'
      · rw [uIcc_of_le h']; constructor <;> nlinarith [hu.1, hu.2]
      · rw [uIcc_of_ge h']; constructor <;> nlinarith [hu.1, hu.2]
    have ht' : |t + u * (t₀ - t)| < 1 := by
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      obtain ⟨h3, h4⟩ := abs_lt.1 ht₀
      rcases mem_uIcc.1 hbetween with h' | h' <;>
        exact abs_lt.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
    refine ⟨⟨mem_univ _, not_or.2 ⟨fun hA' => ?_, fun hB' => ?_⟩⟩,
      F.band_notMem_core ht' fun e0 => h0 (e0 ▸ hbetween)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hA'
      refine (hball (y := e * u * η) (by rw [Real.dist_eq, sub_zero]; exact habs u hu)).1
        (mem_iUnion.2 ⟨i, ?_⟩)
      exact ((F.isRadial F.μ).mem_iff i (_, 0) (by simp)).2
        (((F.isRadial F.μ).mem_iff i (F.s₀ + e * u * η, t + u * (t₀ - t)) ht').1 hi)
    · obtain ⟨m, hm⟩ := F.exists_turns_eq_of_mem_winding ht' hB'
      refine hturn η ⟨hη0, by linarith [min_le_right (ε / 2) 1, Real.pi_gt_three]⟩ u hu m ?_
      rwa [add_sub_cancel_left] at hm
  have h1 := h.isTriangleDomain.const _ (hsub ⟨0, by norm_num, rfl⟩) _
    ((isPreconnected_Icc.image P ((F.isBand F.μ).contMDiff.continuous.comp
      (by fun_prop)).continuousOn).subset_connectedComponentIn ⟨0, by norm_num, rfl⟩ hsub
      ⟨1, by norm_num, rfl⟩)
  have h2 := (hball (y := e * 1 * η) (by rw [Real.dist_eq, sub_zero]; exact habs 1 (by norm_num))).2
  simp only [hP, mul_one, one_mul, add_sub_cancel, mul_zero, zero_mul, add_zero] at h1 h2
  rw [← h1]
  refine h2 ?_
  have := hsub ⟨1, by norm_num, rfl⟩
  simpa [hP] using this

/-- **The values beyond the band.** -/
theorem far_values {g : S → ℤ}
    (hg : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
      ∀ᶠ y in 𝓝 u,
        y ∈ (univ \ (circleSet F.lower ∪ circleSet (F.winding a b))) \ circleSet F.core →
          f y = g u) :
    g (F.band F.μ (F.s₀, -(3 / 4))) = f F.wPoint - ((a - k : ℕ) : ℤ) ∧
      g (F.band F.μ (F.s₀, 3 / 4)) = f F.zPoint - ((k - a : ℕ) : ℤ) := by
  set w := windingTurns (1 / 2) (1 / 4) a b with hwdef
  have hwc : Continuous w := (contDiff_windingTurns _ _ a b).continuous
  have hmono := isMiddle.strictMonoOn_windingTurns (δ := 1 / 2) (ε := 1 / 4) a b
  have hlo : w (-(1 / 2)) = 0 := isMiddle.windingTurns_of_le a b le_rfl
  have hhi : w (1 / 2) = a + b + 1 := isMiddle.windingTurns_of_ge a b le_rfl
  have hmid : ∀ t : ℝ, |t| ≤ 1 / 4 → w t ∈ Ioo (a : ℝ) (a + 1) := fun t ht =>
    isMiddle.windingTurns_mem_middle a b (abs_le.1 ht)
  have hfloor : ∀ t : ℝ, ∀ n : ℕ, w t ∈ Ioo (n : ℝ) (n + 1) →
      ⌊w t⌋ = n ∧ ∀ m : ℤ, w t ≠ m := fun t n ht => by
    refine ⟨Int.floor_eq_iff.2 ⟨by exact_mod_cast ht.1.le, by exact_mod_cast ht.2⟩, fun m hm => ?_⟩
    rw [hm] at ht
    have h1 : (n : ℤ) < m := by exact_mod_cast ht.1
    have h2 : m < (n : ℤ) + 1 := by exact_mod_cast ht.2
    omega
  have hfar : ∀ t : ℝ, |t| = 3 / 4 → F.band F.μ (F.s₀, t) ∈
      (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands := fun t ht =>
    ⟨⟨mem_univ _, not_or.2 ⟨F.notMem_lower (by rw [ht]; norm_num),
      F.notMem_core (by rw [ht]; norm_num) fun e => by rw [e] at ht; norm_num at ht⟩⟩,
      fun hH => by
        rw [F.band_mem_halfBands_iff (by rw [ht]; norm_num)] at hH
        norm_num [ht] at hH⟩
  have hm4 := hmid (-(1 / 4)) (by norm_num)
  have hp4 := hmid (1 / 4) (by norm_num)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  constructor
  · obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 4))
      hwc.continuousOn (show min (1 / 2) (w (-(1 / 4)) / 2) ∈ Ioo (w (-(1 / 2))) (w (-(1 / 4))) by
        rw [hlo]
        exact ⟨lt_min one_half_pos (by linarith [hm4.1]), (min_le_right _ _).trans_lt
          (by linarith [hm4.1])⟩)
    have htn : w t ∈ Ioo ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) := by
      rw [htv, Nat.cast_zero, zero_add]
      exact ⟨lt_min one_half_pos (by linarith [hm4.1]), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hseg := h.eq_of_segment (e := 1) (t := t) (Or.inl rfl)
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num)
      (hg _ (hfar (-(3 / 4)) (by norm_num)))
      (by rw [uIcc_of_le (by linarith [ht.1])]; exact fun hz => by linarith [hz.2, ht.2])
      (fun η hη u hu m hm => ?_)
    · have hr := h.radius_eq hσ hk (u := -(1 / 2)) (w := 0) le_rfl (by norm_num) right_notMem_Ioo
        (t := t) (t' := -(1 / 4)) ⟨ht.1, by linarith [ht.2]⟩ (by norm_num)
        (hfloor t 0 htn).2 (hfloor _ a hm4).2
      rw [← hwdef, (hfloor t 0 htn).1, (hfloor _ a hm4).1] at hr
      rw [← hseg, wPoint]
      omega
    · set r := t + u * (-(3 / 4) - t) with hr'
      rw [← hwdef] at hm
      have hrt : r ≤ t := by nlinarith [hu.1, ht.1]
      have h0r : 0 ≤ w r ∧ w r ≤ w t := by
        rcases le_total r (-(1 / 2)) with h' | h'
        · rw [show w r = 0 from isMiddle.windingTurns_of_le a b h']
          exact ⟨le_rfl, by simpa using htn.1.le⟩
        · exact ⟨hlo ▸ hmono.monotoneOn (by norm_num) ⟨h', by linarith [ht.2]⟩ h',
            hmono.monotoneOn ⟨h', by linarith [ht.2]⟩ ⟨ht.1.le, by linarith [ht.2]⟩ hrt⟩
      have hwt : w t ≤ 1 / 2 := htv ▸ min_le_left _ _
      have hu0 : 0 ≤ 1 * u * η / (2 * π) ∧ 1 * u * η / (2 * π) < 1 / 2 :=
        ⟨div_nonneg (by nlinarith [hu.1, hη.1]) (by positivity),
          (div_lt_iff₀ (by positivity)).2 (by nlinarith [hu.1, hu.2, hη.1, hη.2])⟩
      have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu0.2, h0r.2]
      have h2 : ((0 : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith [hu0.1, h0r.1]
      have hm0 : m = 0 := by
        have := Int.cast_lt.1 h1
        have := Int.cast_le.1 h2
        omega
      rw [hm0, Int.cast_zero] at hm
      have hz : 1 * u * η / (2 * π) = 0 := by linarith [hu0.1, h0r.1]
      have hu' : u = 0 := by simpa [hη.1.ne', Real.pi_ne_zero] using hz
      rw [hr', hu', zero_mul, add_zero] at h0r hm
      norm_num at hm
      linarith [htn.1]
  · set N : ℝ := a + b + 1 with hN
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      hwc.continuousOn (show max (N - 1 / 2) ((w (1 / 4) + N) / 2) ∈
          Ioo (w (1 / 4)) (w (1 / 2)) by
        rw [hhi]
        exact ⟨lt_of_lt_of_le (by linarith [hp4.2]) (le_max_right _ _),
          max_lt (by linarith) (by linarith [hp4.2])⟩)
    have htn : w t ∈ Ioo ((a + b : ℕ) : ℝ) ((a + b : ℕ) + 1) := by
      rw [htv]
      push_cast
      exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith)
        (by linarith [hp4.2])⟩
    have hseg := h.eq_of_segment (e := -1) (t := t) (Or.inr rfl)
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num)
      (hg _ (hfar (3 / 4) (by norm_num)))
      (by rw [uIcc_of_ge (by linarith [ht.2])]; exact fun hz => by linarith [hz.1, ht.1])
      (fun η hη u hu m hm => ?_)
    · have hr := h.radius_eq hσ hk (u := 0) (w := 1 / 2) (by norm_num) le_rfl left_notMem_Ioo
        (t := t) (t' := 1 / 4) ⟨by linarith [ht.1], ht.2⟩ (by norm_num)
        (hfloor t _ htn).2 (hfloor _ a hp4).2
      rw [← hwdef, (hfloor t _ htn).1, (hfloor _ a hp4).1] at hr
      rw [← hseg, zPoint]
      push_cast at hr
      omega
    · set r := t + u * (3 / 4 - t) with hr'
      rw [← hwdef] at hm
      have hrt : t ≤ r := by nlinarith [hu.1, ht.2]
      have h0r : w t ≤ w r ∧ w r ≤ N := by
        rcases le_total (1 / 2) r with h' | h'
        · rw [show w r = N from isMiddle.windingTurns_of_ge a b h']
          exact ⟨htn.2.le.trans (by push_cast; linarith), le_rfl⟩
        · exact ⟨hmono.monotoneOn ⟨by linarith [ht.1], ht.2.le⟩ ⟨by linarith [ht.1], h'⟩ hrt,
            (hmono.monotoneOn ⟨by linarith [ht.1], h'⟩ (by norm_num) h').trans_eq hhi⟩
      have hwt : N - 1 / 2 ≤ w t := htv ▸ le_max_left _ _
      have hu0 : 0 ≤ u * η / (2 * π) ∧ u * η / (2 * π) < 1 / 2 :=
        ⟨div_nonneg (by nlinarith [hu.1, hη.1]) (by positivity),
          (div_lt_iff₀ (by positivity)).2 (by nlinarith [hu.1, hu.2, hη.1, hη.2])⟩
      rw [show (-1 : ℝ) * u * η / (2 * π) = -(u * η / (2 * π)) by ring] at hm
      have h1 : (((a + b : ℕ) : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith [hu0.2, h0r.1]
      have h2 : (m : ℝ) ≤ (((a + b + 1 : ℕ) : ℤ) : ℝ) := by push_cast; linarith [hu0.1, h0r.2]
      have hm0 : m = ((a + b + 1 : ℕ) : ℤ) := by
        have := Int.cast_lt.1 h1
        have := Int.cast_le.1 h2
        omega
      rw [hm0] at hm
      push_cast at hm htn
      have hz : u * η / (2 * π) = 0 := by linarith [hu0.1, h0r.2]
      have hu' : u = 0 := by simpa [hη.1.ne', Real.pi_ne_zero] using hz
      rw [hr', hu', zero_mul, add_zero] at h0r
      rw [hr', hu'] at hm
      norm_num at hm
      linarith [htn.2]

/-- The value at `w` is at least the turns missed. -/
theorem le_wPoint : ((a - k : ℕ) : ℤ) ≤ f F.wPoint := by
  obtain ⟨g, -, hg⟩ := h.exists_extension hσ hk
  have h3 := (h.far_values hσ hk fun u hu => (hg u hu).2).1
  have := (hg (F.band F.μ (F.s₀, -(3 / 4))) ⟨⟨mem_univ _, not_or.2
    ⟨F.notMem_lower (by norm_num [abs_lt]), F.notMem_core (by norm_num [abs_lt]) (by norm_num)⟩⟩,
    fun hH => by rw [F.band_mem_halfBands_iff (by norm_num [abs_lt])] at hH; norm_num at hH⟩).1
  omega

/-- The value at `z` is at least the turns in excess. -/
theorem le_zPoint : ((k - a : ℕ) : ℤ) ≤ f F.zPoint := by
  obtain ⟨g, -, hg⟩ := h.exists_extension hσ hk
  have h3 := (h.far_values hσ hk fun u hu => (hg u hu).2).2
  have := (hg (F.band F.μ (F.s₀, 3 / 4)) ⟨⟨mem_univ _, not_or.2
    ⟨F.notMem_lower (by norm_num [abs_lt]), F.notMem_core (by norm_num [abs_lt]) (by norm_num)⟩⟩,
    fun hH => by rw [F.band_mem_halfBands_iff (by norm_num [abs_lt])] at hH; norm_num at hH⟩).1
  omega

end IsPositiveDomain

end WindingFrame

end FloerAnalysis.Surgery

/-
The copies miss what the caps and children miss.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyLift
import Canon.Lemmas.DiscEmbedding.Good.NullCaps.RootZone
import Canon.Lemmas.DiscEmbedding.Good.PunctureData

/-!
# What the copies miss

A set which the coordinates of the caps miss in every translate, those of the children meet only
in the root surface, and those of the root surface meet only at their zero fibre or over real fibre coordinates away from
the curves of its tori, misses the union of the copies, the strips of the root lines and the charts at the small
punctures.  This is how the null caps of one capped body keep off the levels below and off the
other bodies.

## Main results

* `DiscEmbedding.CopyInput.Misses`: the three properties.
* `DiscEmbedding.CopyInput.IsLift.misses`: lifts.
* `DiscEmbedding.CopyLayout.disjoint_support_of_misses`.
* `DiscEmbedding.disjoint_smul_of_injOn`.
* `DiscEmbedding.CopyRoutes.punctureChart_notMem_of_misses`.
-/

open Set Complex
open scoped Pointwise

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}

/-- The coordinates of caps miss `Z` in every translate and those of children meet it only in
translates of the root surface; those of the root surface meet it only in the surface, or with
real fibre coordinate away from the curves of the tori. -/
structure CopyInput.Misses (A : CopyInput G E) (Z : Set E) : Prop where
  /-- Caps miss it. -/
  cap : ∀ (g : G) k u, ‖u.1‖ ≤ 1 → squareNorm u.2 < A.δ → g • A.φ₂ k u ∉ Z
  /-- Children meet it only in translates of the root surface. -/
  child : ∀ (g : G) c u, squareNorm u.2 < A.δ → g • A.φ₁ c u ∈ Z →
    ∃ (g' : G) (ν : A.Ω₀), g • A.φ₁ c u = g' • A.φ₀ (ν, 0)
  /-- The root surface meets it only in itself, or with real fibre coordinate away from the
  curves. -/
  root : ∀ (g : G) u, squareNorm u.2 < A.δ → g • A.φ₀ u ∈ Z → u.2 = 0 ∨
    u.2.im = 0 ∧ ∀ i, ∀ z ∈ torusSquare, z ∈ nearCurves A.δ → u.1 ≠ A.σ i z

/-- **The union of the copies misses such a set.** -/
theorem CopyLayout.disjoint_support_of_misses {L : CopyLayout A} (hL : L.IsValid)
    (hst : ∀ i, L.a₀ ≤ L.stageVal i) (hp : ∀ m, L.a₀ ≤ L.p m) {Z : Set E}
    (hZ : A.Misses Z) : Disjoint L.support Z := by
  refine disjoint_left.2 fun e he heZ => ?_
  have hroot : ∀ (g' : G) (ν : A.Ω₀), e ≠ g' • A.φ₀ (ν, 0) := fun g' ν h =>
    L.smul_root_notMem_support hL hst hp g' (u' := (ν, 0))
      (by simpa [squareNorm] using hL.a₀_mem.1) (h ▸ he)
  simp only [support, mem_union, mem_iUnion, mem_image] at he
  rcases he with (⟨g, k, u, hu, rfl⟩ | ⟨g, c, u, hu, rfl⟩) | ⟨g, u, hu, rfl⟩
  · obtain ⟨h₁, h₂⟩ := squareNorm_lt_of_mem_capChartPart hL hu
    exact hZ.cap g k u h₁ h₂ heZ
  · obtain ⟨g', ν, hν⟩ := hZ.child g c u (squareNorm_lt_of_mem_childChartPart hL hu) heZ
    exact hroot g' ν hν
  · obtain h0 | ⟨him, hσ⟩ := hZ.root g u (squareNorm_lt_of_mem_rootChartPart hL hu) heZ
    · rcases hu with ⟨-, hv | ⟨i, z, -, -, -, hv, -⟩⟩ | ⟨m, -, z, -, -, -, hv, -⟩
      · rw [h0] at hv
        exact hL.a₀_mem.1.ne (congrArg Complex.re hv)
      · rw [h0] at hv
        exact hL.a₀_mem.1.ne hv
      · obtain ⟨hr, hrp, hpq, -⟩ := hL.move_mem m
        change squareNorm u.2 = L.q m at hv
        simp only [h0, squareNorm, Complex.zero_re, Complex.zero_im, abs_zero, max_self] at hv
        linarith
    rcases hu with ⟨-, hv | ⟨i, z, -, -, -, hv, -⟩⟩ | ⟨m, -, z, hz, hu1, hal, -, -⟩
    · rw [hv] at him
      exact hL.a₀_mem.1.ne' him
    · exact hL.a₀_mem.1.ne' (hv.symm.trans him)
    · obtain ⟨hr, hrp, hpq, hq, -⟩ := hL.move_mem m
      refine hσ _ z hz ?_ hu1
      change alongCoord (L.target m).1.2 z = L.q m at hal
      have hlt : |alongCoord (L.target m).1.2 z| < A.δ := by
        rw [hal, abs_of_pos ((hr.trans hrp).trans hpq)]
        linarith
      cases hh : (L.target m).1.2 with
      | false => exact Or.inl (by simpa [alongCoord, hh] using hlt)
      | true => exact Or.inr (by simpa [alongCoord, hh] using hlt)

/-- What a body downstairs misses, its lift misses upstairs, in every translate. -/
theorem CopyInput.IsLift.misses {N : Type*} [TopologicalSpace N] {B : CopyInput Unit N} {p : E → N}
    {Φ₀ : B.Ω₀ × ℂ → E} {Φ₁ : ∀ c, B.Ω₁ c × ℂ → E} {Φ₂ : (Σ c, B.J c × Bool) → ℂ × ℂ → E}
    (h : B.IsLift p Φ₀ Φ₁ Φ₂) (hp : IsQuotientCoveringMap p G) {Z : Set N} (hZ : B.Misses Z) :
    (h.input hp).Misses (p ⁻¹' Z) where
  cap g k u h₁ h₂ he := by
    refine hZ.cap () k u h₁ h₂ ?_
    rw [unit_smul_eq, ← h.map_cap k u h₁ h₂, ← hp.map_smul g]
    exact he
  child g c u hu he := by
    obtain ⟨_, ν, hν⟩ := hZ.child () c u hu (by
      rw [unit_smul_eq, ← h.map_child c u hu, ← hp.map_smul g]
      exact he)
    rw [unit_smul_eq, unit_smul_eq, ← h.map_child c u hu, ← h.map_root (ν, 0)
      (by simpa [squareNorm] using B.δ_pos.1)] at hν
    obtain ⟨x, hx⟩ := hp.apply_eq_iff_mem_orbit.1 hν
    exact ⟨g * x, ν, by rw [mul_smul]; exact congrArg (g • ·) hx.symm⟩
  root g u hu he := by
    refine hZ.root () u hu ?_
    rw [unit_smul_eq, ← h.map_root u hu, ← hp.map_smul g]
    exact he

/-- A set on which the covering is injective is disjoint from its translates. -/
theorem disjoint_smul_of_injOn {N : Type*} [TopologicalSpace N] {p : E → N}
    (hp : IsQuotientCoveringMap p G) {K : Set E} (hK : InjOn p K) {x : G} (hx : x ≠ 1) :
    Disjoint K (x • K) := by
  refine disjoint_left.2 fun a ha ⟨b, hb, hab⟩ => hx ?_
  change x • b = a at hab
  have h : a = b := hK ha hb (by rw [← hab, hp.map_smul])
  subst h
  have := hp.isCancelSMul
  exact IsCancelSMul.right_cancel x 1 a (hab.trans (one_smul G a).symm)

namespace CopyRoutes

variable {P : PlumbingList A} {R : CopyRoutes P} {k : ℕ} [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The union of the copies of depth `k` misses such a set. -/
theorem disjoint_support_of_misses {Z : Set E} (hZ : A.Misses Z) :
    Disjoint (R.layout k).support Z :=
  CopyLayout.disjoint_support_of_misses (R.isValid_layout k) (R.a₀_le_stageVal k) (R.a₀_le_p k) hZ

/-- The charts at the small punctures miss such a set. -/
theorem punctureChart_notMem_of_misses {Z : Set E} (hZ : A.Misses Z) (t : Puncture R k)
    (q : ℂ × ℂ) : punctureChart t q ∉ Z := by
  obtain ⟨u, v, he, hu, hv, -⟩ := exists_punctureCoord_eq t q
  obtain ⟨-, hv', hn⟩ := R.squareNorm_lt_of_near k (hu.trans two_eps_lt_unit)
    (hv.trans two_eps_lt_unit)
  rw [punctureChart, he]
  exact hZ.cap _ _ _ (hn.le.trans (by linarith [A.δ_pos.1])) hv'

end CopyRoutes

end DiscEmbedding

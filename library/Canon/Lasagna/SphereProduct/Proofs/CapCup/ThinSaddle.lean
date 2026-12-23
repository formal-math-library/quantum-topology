/-
The diagram of the saddle from a thin circle to two parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ThinCircle
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.Trace

/-!
# The saddle at a thin circle

The boundary of a thin disc in the band of a solid torus is joined by a saddle to the two parallels
that bound the band.  The surface of the saddle has over each radius a curve of the band.

## Main results

* `StatementNotions.LikePair.IsThinCircle.exists_saddle`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Lasagna
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace StatementNotions.LikePair

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {j : Fin m} {s b c r : ℝ}
  {R Z K : SphereLink}

/-- The points of a trace over a radius. -/
theorem smul_mem_traceCarrier {q : Slice → S3} {V : Set Slice} {H : Slice → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {p : S3} {t : ℝ} (ht : t ∈ Icc ρ 1) : t • (p : E4) ∈ Saddle.traceCarrier K q V ρ H ↔
      p ∈ K.carrier ∧ p ∉ q '' V ∨ ∃ w : ℂ, ((w, 0) : Slice) ∈ V ∧ H (w, t) = 0 ∧ p = q (w, 0) := by
  constructor
  · rintro (⟨p', hp', hpV, t', ht', e⟩ | ⟨⟨w, t'⟩, ⟨hw, ht', h0⟩, e⟩)
    · obtain ⟨-, rfl⟩ := Saddle.smul_coe_inj (hρ.trans_le ht.1) (hρ.trans_le ht'.1) e
      exact Or.inl ⟨hp', hpV⟩
    · simp only [LevelSheet.lift_apply, Saddle.coneChart_lift] at e
      obtain ⟨rfl, rfl⟩ := Saddle.smul_coe_inj (hρ.trans_le ht'.1) (hρ.trans_le ht.1) e
      exact Or.inr ⟨w, hw, h0, rfl⟩
  · rintro (⟨h₁, h₂⟩ | ⟨w, hw, h0, rfl⟩)
    · exact Or.inl ⟨p, h₁, h₂, t, ht, rfl⟩
    · exact Or.inr ⟨(w, t), ⟨hw, ht, h0⟩, by
        simp only [LevelSheet.lift_apply, Saddle.coneChart_lift]⟩

/-- The band is not pinched opposite to `b`. -/
theorem bump_opposite (hs : 0 < s) (hs1 : s < 1 / 2) : bump s b (b + Real.pi) = 0 := by
  have h := gap_opposite (b := b) hs.ne' 0
  rw [mul_zero, Real.arctan_zero, mul_zero, add_zero] at h
  rw [bump_eq_zero_iff hs (by linarith), h]
  norm_num
  linarith

/-- Opposite to the open point a thin circle has two points. -/
theorem IsThinCircle.mem_carrier_opposite (h : IsThinCircle T j s b c r R Z) (hs : 0 < s)
    (hs1 : s < 1 / 2) (hr : 0 < r) (z : ℂ) :
    T j (b + Real.pi, z) ∈ Z.carrier ↔ z.im = 0 ∧ (z.re - c) ^ 2 = r ^ 2 := by
  have h₁ := (h.isPlanarLevel_middle hs (by linarith) hr).mem_carrier (⟨0, z.re - c⟩, z.im) (by
    rw [mem_ofPred_eq, gap_opposite hs.ne']
    norm_num
    linarith)
  rw [bandChart, bandPoint] at h₁
  simpa [sub_eq_zero] using h₁

/-- **The saddle** from a thin circle to the two parallels, as a diagram.  Over each radius its
surface has the points of `R` and a curve of the band.  It is radial near both spheres. -/
theorem IsThinCircle.exists_saddle (h : IsThinCircle T j s b c r R Z) (hs : 0 < s) (hs1 : s < 1 / 2)
    (hr : 0 < r) (hK : IsBandPair T j c r R K) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ E : Diagram (fun _ : Unit => Z) K, (∀ p, (E.ball ()).toFun p = ρ • p) ∧
      (∀ p : S3, ∀ t ∈ Icc ρ 1, t • (p : E4) ∈ E.surface.carrier ↔ p ∈ R.carrier ∨
        ∃ θ y : ℝ, p = T j (θ, (c + y : ℝ)) ∧
          y ^ 2 = r ^ 2 * (1 - (1 - Saddle.profile ρ t) * bump s b θ)) ∧
      (∃ δ > (0 : ℝ), ∀ p : S3, ∀ t ∈ Icc ρ (ρ + δ),
        t • (p : E4) ∈ E.surface.carrier ↔ p ∈ Z.carrier) ∧
      ∃ δ > (0 : ℝ), ∀ p : S3, ∀ t ∈ Icc (1 - δ) 1,
        t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier := by
  have hmove := h.isLevelMove hs hs1 hr hK
  obtain ⟨E, hb, hE, -⟩ := Saddle.exists_traceDiagram hmove hρ.1 hρ.2
  have hcar : ∀ p : S3, ∀ t ∈ Icc ρ 1, t • (p : E4) ∈ E.surface.carrier ↔ p ∈ R.carrier ∨
      ∃ θ y : ℝ, p = T j (θ, (c + y : ℝ)) ∧
        y ^ 2 = r ^ 2 * (1 - (1 - Saddle.profile ρ t) * bump s b θ) := fun p t ht => by
    rw [hE, smul_mem_traceCarrier hρ.1 ht]
    constructor
    · rintro (⟨hp, hpq⟩ | ⟨w, -, h0, rfl⟩)
      · by_cases hpT : p ∈ range (T j)
        · obtain ⟨⟨u, z⟩, rfl⟩ := hpT
          have h₁ := (mem_range_bandChart_or T j (θ := b) (c := c) hs.ne' u z).resolve_left
            (by simpa using hpq)
          rw [h₁, h.mem_carrier_opposite hs hs1 hr] at hp
          refine Or.inr ⟨b + Real.pi, z.re - c, ?_, by rw [hp.2, bump_opposite hs hs1]; ring⟩
          rw [h₁]
          congr 2
          exact Complex.ext (by simp) (by simp [hp.1])
        · obtain ⟨v, hv, rfl⟩ := hp
          exact Or.inl ⟨v, (h.mem_iff v fun ⟨p, hp⟩ => hpT ⟨_, hp⟩).1.1 hv, rfl⟩
      · have h₁ : w.im ^ 2 - r ^ 2 * (1 - (1 - Saddle.profile ρ t) *
            bump s b (b + 2 * Real.arctan (s * w.re))) = 0 := h0
        exact Or.inr ⟨_, w.im, rfl, sub_eq_zero.1 h₁⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨θ, y, rfl, hy⟩)
      · have hvT : v.proj ∉ range (T j) := fun ⟨p, hp⟩ => hK.notMem p ⟨v, hv, hp.symm⟩
        exact Or.inl ⟨⟨v, (h.mem_iff v fun ⟨p, hp⟩ => hvT ⟨_, hp⟩).1.2 hv, rfl⟩,
          fun ⟨p, _, hp⟩ => hvT ⟨_, hp⟩⟩
      · have hbump : ∀ {u : ℝ} {z : ℂ}, T j (θ, (c + y : ℝ)) = T j (u, z) →
            bump s b θ = bump s b u ∧ z = (c + y : ℝ) := fun {u z} hu => by
          obtain ⟨-, h₂, k, hk⟩ := T.injective hu
          refine ⟨?_, h₂.symm⟩
          rw [← (periodic_bump s b).int_mul k u, ← hk, add_sub_cancel]
        by_cases hq : T j (θ, (c + y : ℝ)) ∈ range (bandChart T j b s c)
        · obtain ⟨p, hp⟩ := hq
          obtain ⟨h₂, h₃⟩ := hbump hp.symm
          have h₄ : p.1.im = y := by simpa using congrArg Complex.re h₃
          have h₅ : p.2 = 0 := congrArg Complex.im h₃
          have h₆ : p.1.im ^ 2 - r ^ 2 * (1 - (1 - Saddle.profile ρ t) *
              bump s b (b + 2 * Real.arctan (s * p.1.re))) = 0 := by
            rw [h₄, hy, h₂, sub_self]
          exact Or.inr ⟨p.1, mem_univ _, h₆, by rw [← hp, ← h₅]⟩
        · have h₁ := (mem_range_bandChart_or T j (θ := b) (c := c) hs.ne' θ _).resolve_left hq
          rw [(hbump h₁).1, bump_opposite hs hs1, mul_zero, sub_zero, mul_one] at hy
          refine Or.inl ⟨?_, by simpa using hq⟩
          rw [h₁, h.mem_carrier_opposite hs hs1 hr]
          simpa using hy
  have hρ4 : 0 < (1 - ρ) / 4 := by linarith [hρ.2]
  refine ⟨E, hb, hcar, ⟨(1 - ρ) / 4, hρ4, fun p t ht => ?_⟩, (1 - ρ) / 4, hρ4, fun p t ht => ?_⟩
  · rw [hE, Saddle.smul_mem_trace_lower hmove hρ.1 hρ.2 ⟨ht.1, by linarith [ht.2]⟩
      (by linarith [ht.2])]
  · rw [hE, Saddle.smul_mem_trace_upper hmove hρ.1 hρ.2 ⟨by linarith [ht.1], ht.2⟩
      (by linarith [ht.1])]

end StatementNotions.LikePair

end

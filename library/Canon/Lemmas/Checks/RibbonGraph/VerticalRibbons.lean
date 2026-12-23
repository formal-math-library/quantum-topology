import Canon.RibbonGraph.Stack
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Diagrams of vertical ribbons

The identity of a boundary in the category of ribbon diagrams is the diagram of ribbons that are
fixed in the square and in their framing.  The definition `RibbonGraphB.Diagram.IsVertical`
describes the figure of this diagram.  Here its ribbons are described one by one.

## Main results

* `Checks.VerticalRibbons.isVertical_iff`: a diagram consists of vertical ribbons exactly when it
  has no coupons, and its ribbons correspond to the points of the boundary in such a way that each
  ribbon keeps the position and the framing of its point at all heights and has its colour.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

namespace Checks.VerticalRibbons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A : Boundary C} {E : Diagram A A} {r : Fin E.graph.ribbons} {p : ℝ × ℝ}

/-- The height of a point of a ribbon. -/
def height (E : Diagram A A) (r : Fin E.graph.ribbons) (s : ℝ) : ℝ := (E.strand r s).2.2

/-- The height of a point of a ribbon depends smoothly on the parameter. -/
theorem contDiff_height : ContDiff ℝ ∞ (height E r) :=
  (contDiff_snd.comp contDiff_snd).comp (E.strand_contDiff r)

/-- A ribbon that stays over one point of the square has a vertical velocity, which is not
zero. -/
theorem deriv_strand (hp : ∀ s ∈ Icc (0 : ℝ) 1, ((E.strand r s).1, (E.strand r s).2.1) = p)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (E.strand r) s = (0, 0, deriv (height E r) s) ∧ deriv (height E r) s ≠ 0 := by
  have h1 : HasDerivAt (E.strand r) (deriv (E.strand r) s) s :=
    ((E.strand_contDiff r).differentiable (by simp)).differentiableAt.hasDerivAt
  have h2 (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) : HasDerivAt (fun s => L (E.strand r s))
    (L (deriv (E.strand r) s)) s := HasFDerivAt.comp_hasDerivAt s L.hasFDerivAt h1
  have h3 (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (c : ℝ) (hc : ∀ s ∈ Icc (0 : ℝ) 1, L (E.strand r s) = c) :
      L (deriv (E.strand r) s) = 0 :=
    (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ (h2 L).hasDerivWithinAt
      ((hasDerivWithinAt_const s _ c).congr hc (hc s hs))
  have hx := h3 (.fst ℝ ℝ (ℝ × ℝ)) p.1 fun t ht => congrArg Prod.fst (hp t ht)
  have hy := h3 (.comp (.fst ℝ ℝ ℝ) (.snd ℝ ℝ (ℝ × ℝ))) p.2 fun t ht => congrArg Prod.snd (hp t ht)
  have hz := (h2 (.comp (.snd ℝ ℝ ℝ) (.snd ℝ ℝ (ℝ × ℝ)))).deriv
  have heq : deriv (E.strand r) s = (0, 0, deriv (height E r) s) :=
    Prod.ext hx (Prod.ext hy hz.symm)
  refine ⟨heq, fun h0 => (E.framing_independent r s hs).ne_zero 0 ?_⟩
  rw [h0] at heq
  exact heq

/-- In a diagram without coupons, a ribbon that stays over one point of the square runs
monotonically from one face of the cube to the other, and its direction is that of the point of the
boundary. -/
theorem exists_level (h0 : E.graph.coupons = 0)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ((E.strand r s).1, (E.strand r s).2.1) = p) :
    ∃ top, height E r 0 = level !top ∧ height E r 1 = level top ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < outward top * deriv (height E r) s) ∧
      ∀ a ∈ A.pts, a.1 = p → a.2.2.2 = (E.graph.dir r == top) := by
  have hne : height E r 0 ≠ height E r 1 := fun h => by
    obtain ⟨s, hs, h1⟩ := exists_deriv_eq_zero zero_lt_one contDiff_height.continuous.continuousOn h
    exact (deriv_strand hp (Ioo_subset_Icc_self hs)).2 h1
  have hann : E.graph.annular r = false := by
    by_contra h1
    have h2 := (E.annular_periodic r (by simpa using h1)).1 0
    rw [zero_add] at h2
    exact hne (congrArg (fun q => q.2.2) h2.symm)
  have hfree : ∀ e, E.graph.IsFree (r, e) := fun e => ⟨hann, fun c => (h0 ▸ c).elim0⟩
  obtain ⟨bot, a₀, -, -, -, h₀, -⟩ := E.free_end (r, false) (hfree false)
  obtain ⟨top, a₁, ha₁, -, hdir, h₁, -⟩ := E.free_end (r, true) (hfree true)
  rw [ite_self] at ha₁
  have e0 : height E r 0 = level bot := congrArg (fun q => q.2.2) h₀
  have e1 : height E r 1 = level top := congrArg (fun q => q.2.2) h₁
  have hbot : bot = !top := by
    by_contra h
    have h2 : bot = top := by simpa using h
    exact hne (by rw [e0, e1, h2])
  subst hbot
  refine ⟨top, e0, e1, fun s hs => ?_, fun a ha hap => ?_⟩
  · obtain ⟨c, hc, hc1⟩ := exists_deriv_eq_slope (height E r) zero_lt_one
      contDiff_height.continuous.continuousOn
      (contDiff_height.differentiable (by simp)).differentiableOn
    have hc2 : outward top * deriv (height E r) c = 1 := by
      rw [hc1, e0, e1]
      cases top <;> simp [outward, level]
    by_contra h2
    have h3 : Continuous fun s => outward top * deriv (height E r) s :=
      (contDiff_height.continuous_deriv (by simp)).const_mul _
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc (h3.continuousOn (s := uIcc s c))
      (mem_uIcc_of_le (not_lt.1 h2) (hc2 ▸ zero_le_one))
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hs (Ioo_subset_Icc_self hc) ht
    refine (deriv_strand hp ht1).2 ((mul_eq_zero.1 ht0).resolve_left ?_)
    cases top <;> simp [outward]
  · have h2 : a = a₁ := A.position_injective a ha a₁ ha₁ (hap.trans
      ((hp 1 (right_mem_Icc.2 zero_le_one)).symm.trans (congrArg (fun q => (q.1, q.2.1)) h₁)))
    rw [h2, hdir, upward, Bool.true_beq]

/-- The ribbon `r` stands over the point `a`: at all heights it keeps the position of `a` and its
framing, up to positive multiples and vertical vectors, and it has the colour of `a`. -/
def StandsOver (E : Diagram A A) (r : Fin E.graph.ribbons)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : Prop :=
  E.colouring.ribbon r = a.2.2.1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    ((E.strand r s).1, (E.strand r s).2.1) = a.1 ∧
      ∃ y > (0 : ℝ), ((E.framing r s).1, (E.framing r s).2.1) = y • a.2.1

/-- Every ribbon of a vertical diagram stands over a point of the boundary. -/
theorem exists_standsOver (h : E.IsVertical) (r : Fin E.graph.ribbons) :
    ∃ a ∈ A.pts, StandsOver E r a := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a ∈ A.pts, E.colouring.ribbon r = a.2.2.1 ∧
      ((E.strand r s).1, (E.strand r s).2.1) = a.1 ∧
        ∃ y > (0 : ℝ), ((E.framing r s).1, (E.framing r s).2.1) = y • a.2.1 := fun s hs => by
    have h2 : (E.strand r s, ((1 : ℝ) * outward (E.graph.dir r)) • deriv (E.strand r) s,
        (1 : ℝ) • E.framing r s + (0 : ℝ) • deriv (E.strand r) s, E.colouring.ribbon r) ∈
          E.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [h] at h2
    obtain ⟨a, ha, t, ht, x, hx, y, hy, w, h3⟩ := h2
    rw [one_smul, zero_smul, add_zero] at h3
    exact ⟨a, ha, congrArg (fun z => z.2.2.2) h3, congrArg (fun z => (z.1.1, z.1.2.1)) h3, y, hy,
      congrArg (fun z => (z.2.2.1.1, z.2.2.1.2.1)) h3⟩
  obtain ⟨a, ha, hcol, hpos, -⟩ := h1 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨a, ha, hcol, fun s hs => ?_⟩
  obtain ⟨b, hb, -, hbpos, hbf⟩ := h1 s hs
  have h2 : ((E.strand r s).1, (E.strand r s).2.1) = ((E.strand r 0).1, (E.strand r 0).2.1) :=
    isPreconnected_Icc.constant_of_mapsTo (A.finite.image Prod.fst).isDiscrete
      (f := fun s => ((E.strand r s).1, (E.strand r s).2.1))
      (by have := (E.strand_contDiff r).continuous; fun_prop) (fun s hs => by
        obtain ⟨b, hb, -, hbpos, -⟩ := h1 s hs
        exact ⟨b, hb, hbpos.symm⟩) hs (left_mem_Icc.2 zero_le_one)
  obtain rfl := A.position_injective b hb a ha (hbpos.symm.trans (h2.trans hpos))
  exact ⟨hbpos, hbf⟩

/-- A vertical diagram has no coupons. -/
theorem coupons_eq_zero (h : E.IsVertical) : E.graph.coupons = 0 := by
  by_contra h0
  have h1 : E.figure.2.Nonempty := ⟨_, ⟨0, Nat.pos_of_ne_zero h0⟩, rfl⟩
  rw [h] at h1
  exact h1.ne_empty rfl

/-- In a diagram without coupons, a ribbon that stands over a point meets every height. -/
theorem exists_height_eq (h0 : E.graph.coupons = 0)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ((E.strand r s).1, (E.strand r s).2.1) = p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ s ∈ Icc (0 : ℝ) 1, height E r s = t := by
  obtain ⟨top, e0, e1, -, -⟩ := exists_level h0 hp
  have h1 : t ∈ uIcc (height E r 0) (height E r 1) := by
    rw [e0, e1]
    cases top <;> simpa [level] using ht
  obtain ⟨s, hs, hst⟩ := intermediate_value_uIcc contDiff_height.continuous.continuousOn h1
  exact ⟨s, uIcc_of_le (zero_le_one' ℝ) ▸ hs, hst⟩

/-- **Diagrams of vertical ribbons.** A diagram consists of vertical ribbons exactly when it has no
coupons and its ribbons correspond to the points of the boundary, each ribbon standing over its
point. -/
theorem isVertical_iff : E.IsVertical ↔ E.graph.coupons = 0 ∧
    ∃ σ : Fin E.graph.ribbons ≃ A.pts, ∀ r, StandsOver E r (σ r) := by
  constructor
  · intro h
    have h0 := coupons_eq_zero h
    choose f hf hfs using exists_standsOver h
    refine ⟨h0, Equiv.ofBijective (fun r => ⟨f r, hf r⟩) ⟨fun r r' hrr => ?_, fun a => ?_⟩, hfs⟩
    · have h1 : f r = f r' := congrArg Subtype.val hrr
      obtain ⟨s, hs, hs0⟩ := exists_height_eq h0 (fun s hs => ((hfs r).2 s hs).1)
        (left_mem_Icc.2 zero_le_one)
      obtain ⟨s', hs', hs0'⟩ := exists_height_eq h0 (fun s hs => ((hfs r').2 s hs).1)
        (left_mem_Icc.2 zero_le_one)
      obtain ⟨h2, h3⟩ := Prod.mk.inj
        (((hfs r).2 s hs).1.trans ((congrArg Prod.fst h1).trans ((hfs r').2 s' hs').1.symm))
      exact (E.strand_injective r r' s s' hs hs' (Prod.ext h2
        (Prod.ext h3 (hs0.trans hs0'.symm)))).1
    · have h1 : ((a.1.1.1, a.1.1.2, (0 : ℝ)), ((0 : ℝ), (0 : ℝ), 1 * outward a.1.2.2.2),
          (1 * a.1.2.1.1, 1 * a.1.2.1.2, (0 : ℝ)), a.1.2.2.1) ∈ E.figure.1 := by
        rw [h]
        exact ⟨a, a.2, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨r, s, hs, _, _, _, _, _, h2⟩ := h1
      exact ⟨r, Subtype.ext (A.position_injective _ (hf r) _ a.2 (((hfs r).2 s hs).1.symm.trans
        (congrArg (fun z => (z.1.1, z.1.2.1)) h2).symm))⟩
  · rintro ⟨h0, σ, hσ⟩
    refine Prod.ext (ext fun z => ⟨?_, ?_⟩) ?_
    · rintro ⟨r, s, hs, α, hα, β, hβ, c, rfl⟩
      obtain ⟨top, e0, e1, hpos, hdir⟩ := exists_level h0 fun s hs => ((hσ r).2 s hs).1
      obtain ⟨hp, y, hy, hf⟩ := (hσ r).2 s hs
      have hl : ∀ b, level b ∈ Icc (0 : ℝ) 1 := by simp [level]
      have ht : height E r s ∈ Icc (0 : ℝ) 1 := by
        by_cases h : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
        · exact Ioo_subset_Icc_self (E.strand_mem_openCube r s hs h).2
        · push Not at h
          obtain ⟨e, -, rfl⟩ := h
          cases e
          exacts [e0 ▸ hl _, e1 ▸ hl _]
      refine ⟨σ r, (σ r).2, height E r s, ht, α * (outward top * deriv (height E r) s),
        mul_pos hα (hpos s hs), β * y, mul_pos hβ hy,
        β * (E.framing r s).2.2 + c * deriv (height E r) s, ?_⟩
      rw [(deriv_strand (fun s hs => ((hσ r).2 s hs).1) hs).1, hdir _ (σ r).2 rfl]
      obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hp
      have hf1 : (E.framing r s).1 = y * (σ r).1.2.1.1 := congrArg Prod.fst hf
      have hf2 : (E.framing r s).2.1 = y * (σ r).1.2.1.2 := congrArg Prod.snd hf
      refine Prod.ext (Prod.ext hp1 (Prod.ext hp2 rfl)) (Prod.ext (Prod.ext (mul_zero _)
        (Prod.ext (mul_zero _) ?_)) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (hσ r).1))
      · show α * outward (E.graph.dir r) * deriv (height E r) s =
          α * (outward top * deriv (height E r) s) * outward (E.graph.dir r == top)
        cases E.graph.dir r <;> cases top <;> simp [outward]
      · show β * (E.framing r s).1 + c * 0 = β * y * (σ r).1.2.1.1
        rw [hf1]
        ring
      · show β * (E.framing r s).2.1 + c * 0 = β * y * (σ r).1.2.1.2
        rw [hf2]
        ring
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      obtain ⟨r, hr⟩ := σ.surjective ⟨a, ha⟩
      have hra : StandsOver E r a := by simpa [hr] using hσ r
      obtain ⟨top, e0, e1, hpos, hdir⟩ := exists_level h0 fun s hs => (hra.2 s hs).1
      obtain ⟨s, hs, rfl⟩ := exists_height_eq h0 (fun s hs => (hra.2 s hs).1) ht
      obtain ⟨hp, y₀, hy₀, hf⟩ := hra.2 s hs
      refine ⟨r, s, hs, x / (outward top * deriv (height E r) s), div_pos hx (hpos s hs), y / y₀,
        div_pos hy hy₀, (w - y / y₀ * (E.framing r s).2.2) / deriv (height E r) s, ?_⟩
      obtain ⟨h1, h2⟩ := deriv_strand (fun s hs => (hra.2 s hs).1) hs
      rw [h1, hdir a ha rfl]
      obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hp
      have hf1 : (E.framing r s).1 = y₀ * a.2.1.1 := congrArg Prod.fst hf
      have hf2 : (E.framing r s).2.1 = y₀ * a.2.1.2 := congrArg Prod.snd hf
      refine Prod.ext (Prod.ext hp1.symm (Prod.ext hp2.symm rfl)) (Prod.ext (Prod.ext
        (mul_zero _).symm (Prod.ext (mul_zero _).symm ?_)) (Prod.ext (Prod.ext ?_
          (Prod.ext ?_ ?_)) hra.1.symm))
      · show x * outward (E.graph.dir r == top) = x / (outward top * deriv (height E r) s) *
          outward (E.graph.dir r) * deriv (height E r) s
        cases E.graph.dir r <;> cases top <;> simp [outward] <;> field_simp
      · show y * a.2.1.1 = y / y₀ * (E.framing r s).1 + _ * 0
        rw [hf1, mul_zero, add_zero, ← mul_assoc, div_mul_cancel₀ _ hy₀.ne']
      · show y * a.2.1.2 = y / y₀ * (E.framing r s).2.1 + _ * 0
        rw [hf2, mul_zero, add_zero, ← mul_assoc, div_mul_cancel₀ _ hy₀.ne']
      · show w = y / y₀ * (E.framing r s).2.2 +
          (w - y / y₀ * (E.framing r s).2.2) / deriv (height E r) s * deriv (height E r) s
        rw [div_mul_cancel₀ _ h2]
        ring
    · exact eq_empty_of_forall_notMem fun w ⟨c, _⟩ => (h0 ▸ c : Fin 0).elim0

end Checks.VerticalRibbons

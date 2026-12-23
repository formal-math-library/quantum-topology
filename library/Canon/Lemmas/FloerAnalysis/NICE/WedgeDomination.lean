/-
A punctured closed surface is dominated by a wedge of circles.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.BandModelGeometry
import Canon.Lemmas.Surface.PunctureGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A punctured closed surface is dominated by a wedge of circles

The closed surface of genus `g` minus a point deformation retracts onto the unit disc with `2 g`
bands.  Collapsing the disc and each band along its width is a map to the wedge of `2 g` circles,
the set of the points of the torus with at most one coordinate different from `1`, and sending
each circle once through its band gives a map back with the composite homotopic to the identity.

## Main statements

* `FloerAnalysis.exists_wedge_domination`.
-/

open Set Metric Topology unitInterval Surface Surface.BandModel

noncomputable section

namespace FloerAnalysis

namespace Wedge

variable {g : ℕ}

/-- The points of a torus with at most one coordinate different from `1`. -/
abbrev Space (n : ℕ) : Type := {a : Fin n → Circle // ∀ i j, a i ≠ 1 → a j ≠ 1 → i = j}

theorem range_band_inter_range_disc (x : Fin g ⊕ Fin g) :
    range (band g x) ∩ range disc = band g x '' {p | p.2 = 0 ∨ p.2 = 1} := by
  rcases x with j | j
  exacts [range_bandV_inter_range_disc g j.rev, range_bandH_inter_range_disc g j.rev]

/-- Two bands meet only if they are the same band, at the same point of the square. -/
theorem eq_of_band_eq {x y : Fin g ⊕ Fin g} {p q : I × I} (h : band g x p = band g y q) :
    x = y ∧ p = q := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [band, Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨e, e'⟩ := eq_of_bandV_eq h
    exact ⟨by rw [Fin.rev_injective e], e'⟩
  · exact absurd ⟨p, h⟩ (disjoint_left.1 (disjoint_range_bandH_bandV g j.rev i.rev) ⟨q, rfl⟩)
  · exact absurd ⟨q, h.symm⟩
      (disjoint_left.1 (disjoint_range_bandH_bandV g i.rev j.rev) ⟨p, rfl⟩)
  · obtain ⟨e, e'⟩ := eq_of_bandH_eq h
    exact ⟨by rw [Fin.rev_injective e], e'⟩

/-- A band point in the disc lies on one of the two sides of the band on the circle. -/
theorem side_of_band_eq_disc {x : Fin g ⊕ Fin g} {p : I × I} {w : closedBall (0 : ℂ) 1}
    (h : band g x p = disc w) : p.2 = 0 ∨ p.2 = 1 := by
  have hmem : band g x p ∈ band g x '' {p | p.2 = 0 ∨ p.2 = 1} := by
    rw [← range_band_inter_range_disc]
    exact ⟨mem_range_self p, w, h.symm⟩
  obtain ⟨q, hq, e⟩ := hmem
  rw [← (eq_of_band_eq e).2]
  exact hq

theorem band_side_mem_disc (x : Fin g ⊕ Fin g) (s e : I) (he : e = 0 ∨ e = 1) :
    band g x (s, e) ∈ range disc := by
  have h : band g x (s, e) ∈ band g x '' {p | p.2 = 0 ∨ p.2 = 1} := ⟨(s, e), he, rfl⟩
  rw [← range_band_inter_range_disc] at h
  exact h.2

theorem norm_band_side_le (x : Fin g ⊕ Fin g) (s e : I) (he : e = 0 ∨ e = 1) :
    ‖(band g x (s, e)).1‖ ≤ 1 := by
  obtain ⟨w, hw⟩ := band_side_mem_disc x s e he
  rw [← hw]
  exact mem_closedBall_zero_iff.1 w.2

theorem band_side_eq (x : Fin g ⊕ Fin g) (s e : I) (he : e = 0 ∨ e = 1) :
    band g x (s, e) = ((band g x (s, e)).1, 0) := by
  obtain ⟨w, hw⟩ := band_side_mem_disc x s e he
  rw [← hw]
  rfl

/-- A point of the disc, in the model. -/
def discPt (w : closedBall (0 : ℂ) 1) : ↥(carrier g) :=
  ⟨disc w, Or.inl (mem_range_self w)⟩

/-- A point of a band, in the model. -/
def bandPt (x : Fin g ⊕ Fin g) (p : I × I) : ↥(carrier g) :=
  ⟨band g x p, Or.inr (mem_iUnion.2 ⟨x, mem_range_self p⟩)⟩

theorem continuous_discPt : Continuous (discPt (g := g)) :=
  (map_continuous disc).subtype_mk _

theorem continuous_bandPt (x : Fin g ⊕ Fin g) : Continuous (bandPt x) :=
  (map_continuous (band g x)).subtype_mk _

/-- A map on the model is given by maps on the disc and on the bands that agree on the sides. -/
theorem exists_glue {K Z : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace Z] (F₀ : C(K × closedBall (0 : ℂ) 1, Z))
    (F : Fin g ⊕ Fin g → C(K × (I × I), Z))
    (hs : ∀ x k p w, band g x p = disc w → F x (k, p) = F₀ (k, w)) :
    ∃ G : C(K × ↥(carrier g), Z), (∀ k w, G (k, discPt w) = F₀ (k, w)) ∧
      ∀ x k p, G (k, bandPt x p) = F x (k, p) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let Q : C((K × closedBall (0 : ℂ) 1) ⊕ (Σ _ : Fin g ⊕ Fin g, K × (I × I)),
      K × ↥(carrier g)) :=
    ⟨Sum.elim (fun a => (a.1, discPt a.2)) (fun a => (a.2.1, bandPt a.1 a.2.2)),
      Continuous.sumElim (continuous_fst.prodMk (continuous_discPt.comp continuous_snd))
        (continuous_sigma fun x =>
          continuous_fst.prodMk ((continuous_bandPt x).comp continuous_snd))⟩
  have hQ : IsQuotientMap Q := by
    refine IsClosedMap.isQuotientMap Q.continuous.isClosedMap Q.continuous ?_
    rintro ⟨k, a, ha⟩
    rcases ha with ⟨w, hw⟩ | ha
    · exact ⟨Sum.inl (k, w), Prod.ext rfl (Subtype.ext hw)⟩
    · obtain ⟨x, p, hp⟩ := mem_iUnion.1 ha
      exact ⟨Sum.inr ⟨x, (k, p)⟩, Prod.ext rfl (Subtype.ext hp)⟩
  let Φ : C((K × closedBall (0 : ℂ) 1) ⊕ (Σ _ : Fin g ⊕ Fin g, K × (I × I)), Z) :=
    ⟨Sum.elim F₀ (fun a => F a.1 a.2), Continuous.sumElim (map_continuous F₀)
      (continuous_sigma fun x => map_continuous (F x))⟩
  have hfac : Function.FactorsThrough Φ Q := by
    rintro (⟨k, w⟩ | ⟨x, k, p⟩) (⟨k', w'⟩ | ⟨y, k', p'⟩) e <;>
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e <;> have e'' := congrArg Subtype.val e'
    · obtain rfl : w = w' := injective_disc e''
      rfl
    · exact (hs y k p' w e''.symm).symm
    · exact hs x k p w' e''
    · obtain ⟨rfl, rfl⟩ := eq_of_band_eq e''
      rfl
  refine ⟨hQ.lift Φ hfac, fun k w => ?_, fun x k p => ?_⟩
  · exact DFunLike.congr_fun (hQ.lift_comp Φ hfac) (Sum.inl (k, w))
  · exact DFunLike.congr_fun (hQ.lift_comp Φ hfac) (Sum.inr ⟨x, (k, p)⟩)

/-- A band squeezed to its middle third and its sides drawn to the middle of their arcs and
joined to the centre of the disc, at the time `τ`. -/
def squeeze (x : Fin g ⊕ Fin g) (τ : I) (p : I × I) : ℂ × ℝ :=
  let mid : I := projIcc 0 1 zero_le_one ((1 - (τ : ℝ)) * p.1 + τ / 2)
  if (p.2 : ℝ) ≤ 1 / 3 then
    (((1 - 3 * (p.2 : ℝ)) * (1 - τ) : ℝ) • (band g x (p.1, 0)).1 +
      (3 * (p.2 : ℝ)) • (band g x (mid, 0)).1, 0)
  else if (p.2 : ℝ) ≤ 2 / 3 then
    band g x (mid, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1))
  else
    (((3 * (p.2 : ℝ) - 2) * (1 - τ) : ℝ) • (band g x (p.1, 1)).1 +
      (3 - 3 * (p.2 : ℝ)) • (band g x (mid, 1)).1, 0)

theorem squeeze_mem (x : Fin g ⊕ Fin g) (τ : I) (p : I × I) : squeeze x τ p ∈ carrier g := by
  have key : ∀ (a b : ℝ) (u v : ℂ), 0 ≤ a → 0 ≤ b → a + b ≤ 1 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ((a • u + b • v, (0 : ℝ)) : ℂ × ℝ) ∈ carrier g := by
    intro a b u v ha hb hab hu hv
    refine Or.inl ⟨⟨a • u + b • v, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hτ := τ.2
  have ht := p.2.2
  unfold squeeze
  dsimp only
  split_ifs with h1 h2
  · exact key _ _ _ _ (mul_nonneg (by linarith) (by linarith [hτ.2])) (by linarith [ht.1])
      (by nlinarith [hτ.1]) (norm_band_side_le x _ 0 (Or.inl rfl))
      (norm_band_side_le x _ 0 (Or.inl rfl))
  · exact Or.inr (mem_iUnion.2 ⟨x, mem_range_self _⟩)
  · exact key _ _ _ _ (mul_nonneg (by linarith) (by linarith [hτ.2])) (by linarith [ht.2])
      (by nlinarith [hτ.1]) (norm_band_side_le x _ 1 (Or.inr rfl))
      (norm_band_side_le x _ 1 (Or.inr rfl))

theorem continuous_squeeze (x : Fin g ⊕ Fin g) :
    Continuous fun a : I × (I × I) => squeeze x a.1 a.2 := by
  unfold squeeze
  dsimp only
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    rintro ⟨τ, s, t⟩ (ht : (t : ℝ) = 2 / 3)
    simp only [ht]
    norm_num [projIcc_right]
    exact band_side_eq x _ 1 (Or.inr rfl)
  · rintro ⟨τ, s, t⟩ (ht : (t : ℝ) = 1 / 3)
    simp only [ht]
    norm_num [projIcc_left]
    exact (band_side_eq x _ 0 (Or.inl rfl)).symm

theorem squeeze_bottom (x : Fin g ⊕ Fin g) (τ : I) (s : I) :
    squeeze x τ (s, 0) = (((1 - τ : ℝ)) • (band g x (s, 0)).1, 0) := by
  simp [squeeze]

theorem squeeze_top (x : Fin g ⊕ Fin g) (τ : I) (s : I) :
    squeeze x τ (s, 1) = (((1 - τ : ℝ)) • (band g x (s, 1)).1, 0) := by
  norm_num [squeeze]

/-- Collapsing the disc and the width of every band is half of a domination of the model by a
wedge of circles. -/
theorem exists_domination_model (hg : 0 < g) :
    ∃ (f : C(↥(carrier g), Space (2 * g))) (h : C(Space (2 * g), ↥(carrier g))),
      (h.comp f).Homotopic (ContinuousMap.id _) := by
  classical
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  -- the circles of the wedge
  let c : Fin g ⊕ Fin g → I → Space (2 * g) := fun x t =>
    ⟨Function.update (1 : Fin (2 * g) → Circle) (e x) (Circle.exp (2 * Real.pi * t)),
      fun i j hi hj => by
      by_contra hij
      rcases eq_or_ne i (e x) with rfl | h
      · exact hj (Function.update_of_ne (Ne.symm hij) _ _)
      · exact hi (Function.update_of_ne h _ _)⟩
  have hc : ∀ x, Continuous (c x) := fun x =>
    (continuous_const.update _ (by fun_prop)).subtype_mk _
  have hone : ∀ t : I, Circle.exp (2 * Real.pi * t) = 1 ↔ t = 0 ∨ t = 1 := by
    intro t
    constructor
    · intro h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      have ht : (t : ℝ) = m :=
        mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (mul_comm _ _))
      have hm0 : (0 : ℝ) ≤ m := ht ▸ t.2.1
      have hm1 : (m : ℝ) ≤ 1 := ht ▸ t.2.2
      norm_cast at hm0 hm1
      interval_cases m
      · exact Or.inl (Subtype.ext (by simpa using ht))
      · exact Or.inr (Subtype.ext (by simpa using ht))
    · rintro (rfl | rfl) <;> simp
  let base : Space (2 * g) := ⟨1, fun i j hi => absurd rfl hi⟩
  have hcb : ∀ x (t : I), (t = 0 ∨ t = 1) → c x t = base := fun x t ht => Subtype.ext (by
    show Function.update (1 : Fin (2 * g) → Circle) (e x) _ = 1
    rw [(hone t).2 ht]
    exact Function.update_eq_self (e x) 1)
  -- the loops through the bands
  let o : ↥(carrier g) := discPt ⟨0, mem_closedBall_self zero_le_one⟩
  let half : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let loop : Fin g ⊕ Fin g → I → ↥(carrier g) :=
    fun x t => ⟨squeeze x 1 (half, t), squeeze_mem x 1 (half, t)⟩
  have hloop : ∀ x, Continuous (loop x) := fun x =>
    ((continuous_squeeze x).comp (f := fun t : I => ((1 : I), (half, t)))
      (by fun_prop)).subtype_mk _
  have hend : ∀ x (t : I), (t = 0 ∨ t = 1) → loop x t = o := by
    rintro x t (rfl | rfl) <;> apply Subtype.ext
    · show squeeze x 1 (half, 0) = disc ⟨0, _⟩
      rw [squeeze_bottom]; simp [disc]
    · show squeeze x 1 (half, 1) = disc ⟨0, _⟩
      rw [squeeze_top]; simp [disc]
  -- the wedge as a quotient of intervals
  let Q : C(Σ _ : Fin g ⊕ Fin g, I, Space (2 * g)) :=
    ⟨fun a => c a.1 a.2, continuous_sigma fun x => hc x⟩
  have hQ : IsQuotientMap Q := by
    refine IsClosedMap.isQuotientMap Q.continuous.isClosedMap Q.continuous ?_
    rintro ⟨a, ha⟩
    by_cases h1 : ∃ i, a i ≠ 1
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective (a i)
      refine ⟨⟨e.symm i, ⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩⟩, Subtype.ext ?_⟩
      show Function.update (1 : Fin (2 * g) → Circle) (e (e.symm i)) _ = a
      rw [e.apply_symm_apply]
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self, ← hθ]
        refine (Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩)
        have := Real.pi_ne_zero
        simp only [Int.fract, Int.cast_neg]
        field_simp
        ring
      · rw [Function.update_of_ne hji]
        exact (not_not.1 fun hj => hji (ha j i hj hi)).symm
    · push Not at h1
      refine ⟨⟨e.symm ⟨0, by omega⟩, 0⟩, ?_⟩
      show c _ _ = _
      rw [hcb _ _ (Or.inl rfl)]
      exact Subtype.ext (funext fun j => (h1 j).symm)
  let Λ : C(Σ _ : Fin g ⊕ Fin g, I, ↥(carrier g)) :=
    ⟨fun a => loop a.1 a.2, continuous_sigma fun x => hloop x⟩
  have hfac : Function.FactorsThrough Λ Q := by
    rintro ⟨x, t⟩ ⟨y, u⟩ (h : c x t = c y u)
    show loop x t = loop y u
    have h' : Function.update (1 : Fin (2 * g) → Circle) (e x) (Circle.exp (2 * Real.pi * t)) =
        Function.update (1 : Fin (2 * g) → Circle) (e y) (Circle.exp (2 * Real.pi * u)) :=
          congrArg Subtype.val h
    rcases eq_or_ne x y with rfl | hxy
    · have h2 := congrFun h' (e x)
      rw [Function.update_self, Function.update_self] at h2
      by_cases h1 : Circle.exp (2 * Real.pi * t) = 1
      · rw [hend x t ((hone t).1 h1), hend x u ((hone u).1 (h2 ▸ h1))]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
      have ht : (t : ℝ) = u + m :=
        mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
      have hm0 : m = 0 := by
        have htl : (t : ℝ) ≠ 0 ∧ (t : ℝ) ≠ 1 := by
          constructor <;> intro ht0 <;> apply h1 <;> rw [ht0] <;> simp
        have a1 : (m : ℝ) < 1 := by linarith [lt_of_le_of_ne t.2.2 htl.2, u.2.1]
        have a2 : (-1 : ℝ) < m := by linarith [lt_of_le_of_ne t.2.1 (Ne.symm htl.1), u.2.2]
        have b1 : m < 1 := by exact_mod_cast a1
        have b2 : -1 < m := by exact_mod_cast a2
        omega
      rw [show t = u from Subtype.ext (by simp [ht, hm0])]
    · have hne : e x ≠ e y := fun hh => hxy (e.injective hh)
      have h2 := congrFun h' (e x)
      rw [Function.update_self, Function.update_of_ne hne] at h2
      have h3 := congrFun h' (e y)
      rw [Function.update_self, Function.update_of_ne hne.symm] at h3
      rw [hend x t ((hone t).1 h2), hend y u ((hone u).1 h3.symm)]
  let hmap : C(Space (2 * g), ↥(carrier g)) := hQ.lift Λ hfac
  have hmapc : ∀ x t, hmap (c x t) = loop x t := fun x t =>
    DFunLike.congr_fun (hQ.lift_comp Λ hfac) ⟨x, t⟩
  have hmapb : hmap base = o := by
    rw [← hcb (e.symm ⟨0, by omega⟩) 0 (Or.inl rfl), hmapc, hend _ _ (Or.inl rfl)]
  -- the collapse
  obtain ⟨F, hF0, hF⟩ := exists_glue (K := Unit) (g := g) (ContinuousMap.const _ base)
    (fun x => ⟨fun a => c x a.2.2, (hc x).comp (by fun_prop)⟩)
    (fun x _ p w h => hcb x p.2 (side_of_band_eq_disc h))
  let fmap : C(↥(carrier g), Space (2 * g)) := F.comp ⟨fun a => ((), a), by fun_prop⟩
  -- squeezing the bands
  let stretch : I → I → I := fun τ t =>
    projIcc 0 1 zero_le_one (((t : ℝ) - τ / 3) / (1 - 2 * τ / 3))
  have hden : ∀ τ : I, (0 : ℝ) < 1 - 2 * (τ : ℝ) / 3 := fun τ => by linarith [τ.2.2]
  have hstretch : Continuous fun a : I × I => stretch a.1 a.2 :=
    continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop)
      fun a => (hden a.1).ne')
  obtain ⟨A, hA0, hA⟩ := exists_glue (K := I) (g := g)
    ⟨fun a => discPt a.2, continuous_discPt.comp continuous_snd⟩
    (fun x => ⟨fun a => bandPt x (a.2.1, stretch a.1 a.2.2),
      (continuous_bandPt x).comp ((by fun_prop : Continuous fun a : I × (I × I) => a.2.1).prodMk
        (hstretch.comp (f := fun a : I × (I × I) => (a.1, a.2.2)) (by fun_prop)))⟩)
    (fun x τ p w h => Subtype.ext (by
      show band g x (p.1, stretch τ p.2) = disc w
      rw [← h]
      congr 1
      refine Prod.ext rfl ?_
      rcases side_of_band_eq_disc h with h0 | h1
      · show stretch τ p.2 = p.2
        rw [h0]
        refine projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg ?_ (hden τ).le)
        simp only [Icc.coe_zero]
        linarith [τ.2.1]
      · show stretch τ p.2 = p.2
        rw [h1]
        refine projIcc_of_right_le _ ?_
        rw [le_div_iff₀ (hden τ)]
        simp only [Icc.coe_one]
        linarith [τ.2.1]))
  -- drawing everything to the centre
  obtain ⟨B, hB0, hB⟩ := exists_glue (K := I) (g := g)
    ⟨fun a => discPt ⟨((1 : ℝ) - a.1) • (a.2 : ℂ), mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [a.1.2.2])]
        exact mul_le_one₀ (by linarith [a.1.2.1]) (norm_nonneg _)
          (mem_closedBall_zero_iff.1 a.2.2))⟩,
      continuous_discPt.comp (Continuous.subtype_mk (by fun_prop) _)⟩
    (fun x => ⟨fun a => ⟨squeeze x a.1 a.2, squeeze_mem x a.1 a.2⟩,
      (continuous_squeeze x).subtype_mk _⟩)
    (fun x τ p w h => Subtype.ext (by
      show squeeze x τ p = disc ⟨_, _⟩
      have hw : (band g x p).1 = w := by rw [h]; rfl
      obtain ⟨s, t⟩ := p
      rcases side_of_band_eq_disc h with (rfl : t = 0) | (rfl : t = 1)
      · rw [squeeze_bottom, hw]; rfl
      · rw [squeeze_top, hw]; rfl))
  refine ⟨fmap, hmap, ?_⟩
  have hcases : ∀ a : ↥(carrier g), (∃ w, a = discPt w) ∨ ∃ x p, a = bandPt x p := by
    rintro ⟨a, ⟨w, rfl⟩ | ha⟩
    · exact Or.inl ⟨w, rfl⟩
    · obtain ⟨x, p, rfl⟩ := mem_iUnion.1 ha
      exact Or.inr ⟨x, p, rfl⟩
  let HA : ContinuousMap.Homotopy (ContinuousMap.id ↥(carrier g))
      (A.comp ⟨fun a => ((1 : I), a), by fun_prop⟩) :=
    { toContinuousMap := A
      map_zero_left := fun a => by
        rcases hcases a with ⟨w, rfl⟩ | ⟨x, p, rfl⟩
        · exact hA0 0 w
        · refine (hA x 0 p).trans (congrArg (bandPt x) (Prod.ext rfl ?_))
          show stretch 0 p.2 = p.2
          simp [stretch]
      map_one_left := fun a => rfl }
  let HB : ContinuousMap.Homotopy (A.comp ⟨fun a => ((1 : I), a), by fun_prop⟩)
      (hmap.comp fmap) :=
    { toContinuousMap := B
      map_zero_left := fun a => by
        rcases hcases a with ⟨w, rfl⟩ | ⟨x, ⟨s, t⟩, rfl⟩
        · refine (hB0 0 w).trans ((Subtype.ext ?_).trans (hA0 1 w).symm)
          show disc ⟨_, _⟩ = disc w
          simp [disc]
        · refine (hB x 0 (s, t)).trans ((Subtype.ext ?_).trans (hA x 1 (s, t)).symm)
          show squeeze x 0 (s, t) = band g x (s, stretch 1 t)
          have hmid : (projIcc 0 1 zero_le_one
              ((1 - ((0 : I) : ℝ)) * s + (0 : I) / 2) : I) = s := by
            simp
          have hst : stretch 1 t = projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1) := by
            show projIcc 0 1 zero_le_one _ = _
            congr 1
            norm_num
            ring
          rw [hst]
          unfold squeeze
          dsimp only
          rw [hmid]
          split_ifs with h1 h2
          · rw [show (projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1) : I) = 0 from
                projIcc_of_le_left _ (by linarith), band_side_eq x s 0 (Or.inl rfl), ← add_smul]
            simp
          · rfl
          · rw [show (projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1) : I) = 1 from
                projIcc_of_right_le _ (by linarith), band_side_eq x s 1 (Or.inr rfl), ← add_smul]
            norm_num
      map_one_left := fun a => by
        rcases hcases a with ⟨w, rfl⟩ | ⟨x, ⟨s, t⟩, rfl⟩
        · refine (hB0 1 w).trans ?_
          show _ = hmap (F ((), discPt w))
          rw [hF0, ContinuousMap.const_apply, hmapb]
          refine Subtype.ext ?_
          show disc ⟨_, _⟩ = disc ⟨0, _⟩
          simp [disc]
        · refine (hB x 1 (s, t)).trans ?_
          show _ = hmap (F ((), bandPt x (s, t)))
          rw [hF]
          refine (Subtype.ext ?_).trans (hmapc x t).symm
          show squeeze x 1 (s, t) = squeeze x 1 (half, t)
          simp [squeeze] }
  exact ⟨(HA.trans HB).symm⟩

/-- The model sits in the standard surface of genus `g` minus any point as a deformation
retract. -/
theorem exists_retraction (hg : 0 < g) (q : standard g) :
    ∃ (ι : C(↥(carrier g), {x : standard g // x ≠ q}))
      (r : C({x : standard g // x ≠ q}, ↥(carrier g))),
      (ι.comp r).Homotopic (ContinuousMap.id _) := by
  obtain ⟨D, Hh, hD, -, -⟩ := (BandModel.isMarked_carrier hg).exists_homeomorph_compl_discs
  have hset : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = D 0 '' ball 0 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rwa [show j = 0 from Fin.ext (by omega)] at hj
    · exact fun h => ⟨0, h⟩
  have : PathConnectedSpace (standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
  have hpl : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  obtain ⟨T, hT, -⟩ := exists_homeomorph_map_eq_of_finite hpl
    (Q := ∅) finite_empty (x := D 0 0) (y := q)
    (notMem_empty _) (notMem_empty _)
  let D' : EuclideanSpace ℝ (Fin 2) → standard g := T ∘ D 0
  have hD' : IsOpenEmbedding D' := T.isOpenEmbedding.comp (hD 0)
  have h0 : D' 0 = q := hT
  let E := PunctureGroup.halfDisc D'
  have hE : IsOpenEmbedding E := PunctureGroup.isOpenEmbedding_halfDisc hD'
  have hE0 : E 0 = q := by simp [E, PunctureGroup.halfDisc, h0]
  have hinj := hE.injective
  have hmemC : ∀ a, T (Hh a) ∉ D' '' ball 0 1 := fun a => by
    rintro ⟨v, hv, e⟩
    have := (Hh a).2
    exact this ((Set.ext_iff.1 hset _).2 ⟨v, hv, T.injective e⟩)
  let ι : C(↥(carrier g), {x : standard g // x ≠ q}) :=
    ⟨fun a => ⟨T (Hh a), fun e => hmemC a ⟨0, mem_ball_self one_pos, h0.trans e.symm⟩⟩,
      (T.continuous.comp (continuous_subtype_val.comp Hh.continuous)).subtype_mk _⟩
  have hne : ∀ x : {x : standard g // x ≠ q}, (x : standard g) ≠ E 0 := fun x => by
    rw [hE0]; exact x.2
  have hpush : Continuous fun a : ℝ × {x : standard g // x ≠ q} =>
      discPush E a.1 (a.2 : standard g) :=
    (PunctureGroup.continuousOn_discPush_compl_centre hE).comp_continuous
      (f := fun a : ℝ × {x : standard g // x ≠ q} => (a.1, (a.2 : standard g))) (by fun_prop)
      fun a => hne a.2
  have hout : ∀ x : {x : standard g // x ≠ q},
      T.symm (discPush E 1 (x : standard g)) ∈ (⋃ j, D j '' ball 0 1)ᶜ := fun x => by
    rw [hset]
    rintro ⟨v, hv, e⟩
    refine PunctureGroup.discPush_one_mem hinj (hne x) ?_
    rw [PunctureGroup.halfDisc_image_ball]
    exact ⟨v, hv, by show T (D 0 v) = _; rw [e, T.apply_symm_apply]⟩
  let r : C({x : standard g // x ≠ q}, ↥(carrier g)) :=
    ⟨fun x => Hh.symm ⟨T.symm (discPush E 1 (x : standard g)), hout x⟩,
      Hh.symm.continuous.comp (Continuous.subtype_mk (T.symm.continuous.comp
        (hpush.comp (f := fun x : {x : standard g // x ≠ q} => ((1 : ℝ), x)) (by fun_prop))) hout)⟩
  refine ⟨ι, r, (ContinuousMap.Homotopic.symm ⟨?_⟩)⟩
  exact
    { toFun := fun a => ⟨discPush E (a.1 : ℝ) (a.2 : standard g),
        fun e => PunctureGroup.discPush_ne_centre hinj a.1.2.1 (hne a.2) (e.trans hE0.symm)⟩
      continuous_toFun := (hpush.comp (f := fun a : I × {x : standard g // x ≠ q} =>
        ((a.1 : ℝ), a.2)) (by fun_prop)).subtype_mk _
      map_zero_left := fun y => Subtype.ext (discPush_zero hinj _)
      map_one_left := fun y => Subtype.ext (by
        show discPush E ((1 : I) : ℝ) (y : standard g) = T (Hh (Hh.symm _))
        rw [Hh.apply_symm_apply, T.apply_symm_apply, Icc.coe_one]) }

/-- The sphere minus a point is contractible to any of its points. -/
theorem exists_domination_sphere (q : standard 0) :
    ∃ (f : C({x : standard 0 // x ≠ q}, Space (2 * 0)))
      (h : C(Space (2 * 0), {x : standard 0 // x ≠ q})),
      (h.comp f).Homotopic (ContinuousMap.id _) := by
  have hmem : ∀ v, v ∈ standard 0 ↔ ‖v‖ = 1 := fun v => by
    rw [standard_zero_eq_sphere, mem_sphere_zero_iff_norm]
  obtain ⟨v, hv⟩ : ∃ v, v = (q : EuclideanSpace ℝ (Fin 3)) := ⟨_, rfl⟩
  have hv1 : ‖v‖ = 1 := hv ▸ (hmem _).1 q.2
  have hpos : ∀ (τ : I) (x : {x : standard 0 // x ≠ q}),
      (1 - (τ : ℝ)) • ((x : standard 0) : EuclideanSpace ℝ (Fin 3)) - (τ : ℝ) • v ≠ 0 ∧
      ∀ c : ℝ, 0 < c →
        (1 - (τ : ℝ)) • ((x : standard 0) : EuclideanSpace ℝ (Fin 3)) - (τ : ℝ) • v ≠ c • v := by
    intro τ x
    have key : ∀ c : ℝ, 0 ≤ c →
        (1 - (τ : ℝ)) • ((x : standard 0) : EuclideanSpace ℝ (Fin 3)) - (τ : ℝ) • v ≠ c • v := by
      intro c hc e
      rw [sub_eq_iff_eq_add, ← add_smul] at e
      have hx1 : ‖((x : standard 0) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
        (hmem _).1 (x : standard 0).2
      have hn := congrArg norm e
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [τ.2.2]),
        Real.norm_of_nonneg (by linarith [τ.2.1]), hx1, hv1, mul_one, mul_one] at hn
      have hne : (1 - (τ : ℝ)) ≠ 0 := by
        intro h
        linarith [τ.2.1]
      rw [← hn] at e
      exact x.2 (Subtype.ext ((smul_right_injective _ hne e).trans hv))
    exact ⟨fun e => key 0 le_rfl (by rw [e, zero_smul]), fun c hc => key c hc.le⟩
  have hnv : -v ∈ standard 0 := (hmem _).2 (by rw [norm_neg, hv1])
  let anti : {x : standard 0 // x ≠ q} := ⟨⟨-v, hnv⟩, fun e => by
    have h2 : -v = v := (congrArg Subtype.val e).trans hv.symm
    have h3 : v = 0 := by
      have : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel v
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [h3, norm_zero] at hv1
    exact zero_ne_one hv1⟩
  let base : Space (2 * 0) := ⟨1, fun i j hi => absurd rfl hi⟩
  refine ⟨ContinuousMap.const _ base, ContinuousMap.const _ anti,
    ContinuousMap.Homotopic.symm ⟨?_⟩⟩
  have hN : ∀ a : I × {x : standard 0 // x ≠ q},
      ‖(1 - (a.1 : ℝ)) • ((a.2 : standard 0) : EuclideanSpace ℝ (Fin 3)) - (a.1 : ℝ) • v‖ ≠ 0 :=
    fun a => norm_ne_zero_iff.2 (hpos a.1 a.2).1
  exact
    { toFun := fun a => ⟨⟨‖(1 - (a.1 : ℝ)) • ((a.2 : standard 0) : EuclideanSpace ℝ (Fin 3)) -
          (a.1 : ℝ) • v‖⁻¹ • ((1 - (a.1 : ℝ)) • ((a.2 : standard 0) : EuclideanSpace ℝ (Fin 3)) -
          (a.1 : ℝ) • v), (hmem _).2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN a)])⟩, fun e => by
        have e' := congrArg Subtype.val e
        simp only [← hv] at e'
        refine (hpos a.1 a.2).2 _ (lt_of_le_of_ne (norm_nonneg _) (hN a).symm) ?_
        refine Eq.trans ?_ (congrArg (HSMul.hSMul _) e')
        rw [smul_smul, mul_inv_cancel₀ (hN a), one_smul]⟩
      continuous_toFun := (Continuous.subtype_mk ((Continuous.inv₀ (by fun_prop) hN).smul
        (by fun_prop)) _).subtype_mk _
      map_zero_left := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        show ‖(1 - ((0 : I) : ℝ)) • _ - _‖⁻¹ • _ = ((y : standard 0) : EuclideanSpace ℝ (Fin 3))
        simp [(hmem _).1 (y : standard 0).2]
      map_one_left := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        show ‖(1 - ((1 : I) : ℝ)) • _ - _‖⁻¹ • _ = -v
        simp [hv1] }

end Wedge

open Wedge in
/-- **A punctured closed surface is dominated by a wedge of circles**: for a closed surface of
genus `g` and a point `p` there are maps to and from the wedge of `2 g` circles, the points of
the torus with at most one coordinate different from `1`, with composite homotopic to the
identity. -/
theorem exists_wedge_domination {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (p : S) :
    ∃ (f : C({x : S // x ≠ p}, {a : Fin (2 * g) → Circle // ∀ i j, a i ≠ 1 → a j ≠ 1 → i = j}))
      (h : C({a : Fin (2 * g) → Circle // ∀ i j, a i ≠ 1 → a j ≠ 1 → i = j}, {x : S // x ≠ p})),
      (h.comp f).Homotopic (ContinuousMap.id _) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e₀⟩⟩ := hS
  have huniv : ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ = univ := by
    rw [Finset.card_eq_zero.1 hP]
    simp
  let e : S ≃ₜ standard g := (e₀.trans (Homeomorph.setCongr huniv)).trans (Homeomorph.Set.univ _)
  have dom : ∃ (f : C({x : standard g // x ≠ e p}, Space (2 * g)))
      (h : C(Space (2 * g), {x : standard g // x ≠ e p})),
      (h.comp f).Homotopic (ContinuousMap.id _) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact exists_domination_sphere (e p)
    · obtain ⟨ι, r, hr⟩ := exists_retraction hg (e p)
      obtain ⟨f, h, hfh⟩ := exists_domination_model hg
      refine ⟨f.comp r, ι.comp h, ContinuousMap.Homotopic.trans ?_ hr⟩
      have := ((ContinuousMap.Homotopic.refl ι).comp hfh).comp (ContinuousMap.Homotopic.refl r)
      simpa [ContinuousMap.comp_assoc] using this
  obtain ⟨f, h, hfh⟩ := dom
  let e' : C({x : S // x ≠ p}, {x : standard g // x ≠ e p}) :=
    ⟨fun x => ⟨e x, fun q => x.2 (e.injective q)⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let d' : C({x : standard g // x ≠ e p}, {x : S // x ≠ p}) :=
    ⟨fun x => ⟨e.symm x, fun q => x.2 ((e.apply_symm_apply _).symm.trans (congrArg e q))⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨f.comp e', d'.comp h, ?_⟩
  have hid : d'.comp e' = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (e.symm_apply_apply x.1)
  have := ((ContinuousMap.Homotopic.refl d').comp hfh).comp (ContinuousMap.Homotopic.refl e')
  rw [ContinuousMap.comp_id, hid] at this
  simpa [ContinuousMap.comp_assoc] using this

end FloerAnalysis

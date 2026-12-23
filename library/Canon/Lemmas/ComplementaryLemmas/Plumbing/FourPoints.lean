import Canon.Lemmas.ComplementaryLemmas.FourPointDiagram
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Sphere

/-!
# The four-pointed spheres that are plumbed from a diagram

A φ³-diagram of type `(0, 4)` has one propagator. The sphere plumbed from it with the modulus `q` is
the Riemann sphere with the marked points `0`, `1`, `∞` and `q / 9` or `-q / 9`, in an order given
by the legs.
-/

open CFT CFT.Phi3Diagram Set Filter OnePoint
open scoped Manifold Topology
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.Plumbing

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The coordinate of a trinion that is `0` at a slot, `1` at the next leg and `∞` at the other. -/
def trinionCoord : Fin 3 → ℂ → ℂ := ![fun z => z⁻¹, fun z => 1 - z, fun z => z]

/-- The ratio of the coordinate at a slot to this coordinate. -/
def slotFactor : Fin 3 → ℂ := ![3, -3, 3]

/-- The coordinate at a slot is a multiple of this coordinate. -/
theorem slotCoord_eq (s : Fin 3) (z : ℂ) : slotCoord s z = slotFactor s * trinionCoord s z := by
  fin_cases s
  · exact div_eq_mul_inv 3 z
  · show 3 * (z - 1) = -3 * (1 - z)
    ring
  · rfl

/-- The ratio has absolute value three. -/
theorem norm_slotFactor (s : Fin 3) : ‖slotFactor s‖ = 3 := by
  fin_cases s <;> simp [slotFactor]

/-- The ratio is not zero. -/
theorem slotFactor_ne_zero (s : Fin 3) : slotFactor s ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_slotFactor]; norm_num)

/-- The change of the coordinate is an involution. -/
theorem trinionCoord_trinionCoord (s : Fin 3) (z : ℂ) :
    trinionCoord s (trinionCoord s z) = z := by
  fin_cases s
  · exact inv_inv z
  · exact sub_sub_cancel 1 z
  · rfl

/-- The coordinate is neither `0` nor `1` on the trinion. -/
theorem trinionCoord_ne (s : Fin 3) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    trinionCoord s z ≠ 0 ∧ trinionCoord s z ≠ 1 := by
  fin_cases s
  · exact ⟨inv_ne_zero h0, inv_eq_one.not.2 h1⟩
  · exact ⟨sub_ne_zero.2 h1.symm, fun h => h0 (sub_eq_self.1 h)⟩
  · exact ⟨h0, h1⟩

/-- Off `0` the coordinate is holomorphic. -/
theorem differentiableAt_trinionCoord (s : Fin 3) {z : ℂ} (h0 : z ≠ 0) :
    DifferentiableAt ℂ (trinionCoord s) z := by
  fin_cases s
  · exact differentiableAt_inv h0
  · exact (differentiableAt_const _).sub differentiableAt_id
  · exact differentiableAt_id

/-- The leg at which the coordinate is `1`. -/
def nextSlot : Fin 3 → Fin 3 := ![1, 2, 1]

/-- The point of a trinion is determined by its coordinate at a slot. -/
theorem slotPoint_slotCoord (s : Fin 3) (z : ℂ) : slotPoint s (slotCoord s z) = z :=
  injective_slotCoord s (slotCoord_slotPoint s _)

/-- The values of the coordinate at the two legs. -/
theorem tendsto_trinionCoord {s t : Fin 3} (h : t ≠ s) :
    Tendsto (fun z => (trinionCoord s z : OnePoint ℂ)) (comap (slotCoord t) (𝓝[≠] 0))
      (𝓝 (if t = nextSlot s then ((1 : ℂ) : OnePoint ℂ) else ∞)) := by
  have key {L : Filter (OnePoint ℂ)} (hL : Tendsto
      (fun w => (trinionCoord s (slotPoint t w) : OnePoint ℂ)) (𝓝[≠] 0) L) :
      Tendsto (fun z => (trinionCoord s z : OnePoint ℂ)) (comap (slotCoord t) (𝓝[≠] 0)) L := by
    have := hL.comp (tendsto_comap (f := slotCoord t))
    simpa only [Function.comp_def, slotPoint_slotCoord] using this
  have hc {f : ℂ → ℂ} (hf : ContinuousAt f 0) (h0 : f 0 = 1) :
      Tendsto (fun w => (f w : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ((1 : ℂ) : OnePoint ℂ)) := by
    rw [← h0]
    exact (continuous_coe.continuousAt.comp hf).tendsto.mono_left nhdsWithin_le_nhds
  have hi (a : ℂ) (ha : a ≠ 0) (b : ℂ) :
      Tendsto (fun w : ℂ => ((a * w⁻¹ + b : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) := by
    refine ((affine a ha b).continuous.tendsto ∞).comp (tendsto_coe_infty.comp ?_)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  refine key ?_
  fin_cases s <;> fin_cases t
  · exact absurd rfl h
  · exact hc (f := fun w => (1 + w / 3)⁻¹) (ContinuousAt.inv₀ (by fun_prop) (by simp)) (by simp)
  · refine (hi 3 three_ne_zero 0).congr fun w => congrArg OnePoint.some ?_
    show 3 * w⁻¹ + 0 = (w / 3)⁻¹
    rw [add_zero, inv_div, div_eq_mul_inv]
  · refine (hi (-3) (neg_ne_zero.2 three_ne_zero) 1).congr fun w => congrArg OnePoint.some ?_
    show -3 * w⁻¹ + 1 = 1 - 3 / w
    ring
  · exact absurd rfl h
  · exact hc (f := fun w => 1 - w / 3) (by fun_prop) (by simp)
  · refine (hi 3 three_ne_zero 0).congr fun w => congrArg OnePoint.some ?_
    show 3 * w⁻¹ + 0 = 3 / w
    ring
  · exact hc (f := fun w => 1 + w / 3) (by fun_prop) (by simp)
  · exact absurd rfl h

variable {Γ : Phi3Diagram 0 4}

/-- The half-edge `a` is an end of the only propagator, which joins two trinions. -/
def IsPropagator (Γ : Phi3Diagram 0 4) (a : Fin Γ.vertices × Fin 3) : Prop :=
  (Γ.pair a).1 ≠ a.1 ∧ ∀ h, Γ.pair h ≠ h → h = a ∨ h = Γ.pair a

variable {a : Fin Γ.vertices × Fin 3} (ha : IsPropagator Γ a)

include ha

/-- The ends of the propagator are not legs. -/
theorem IsPropagator.pair_ne : Γ.pair a ≠ a :=
  fun h => ha.1 (congrArg Prod.fst h)

/-- The other end of the propagator. -/
theorem IsPropagator.pair_pair_ne : Γ.pair (Γ.pair a) ≠ Γ.pair a := by
  rw [Γ.pair_pair]
  exact ha.pair_ne.symm

/-- Every trinion has one end of the propagator. -/
theorem IsPropagator.slot_eq {h : Fin Γ.vertices × Fin 3} (hh : Γ.pair h ≠ h) {s : Fin 3}
    (hs : Γ.pair (h.1, s) ≠ (h.1, s)) : s = h.2 := by
  rcases ha.2 h hh with e | e <;> rcases ha.2 _ hs with e' | e'
  · exact (Prod.ext_iff.1 (e'.trans e.symm)).2
  · exact absurd ((Prod.ext_iff.1 e').1.symm.trans (Prod.ext_iff.1 e).1) ha.1
  · exact absurd ((Prod.ext_iff.1 e).1.symm.trans (Prod.ext_iff.1 e').1) ha.1
  · exact (Prod.ext_iff.1 (e'.trans e.symm)).2

/-- The two trinions. -/
theorem IsPropagator.eq_or_eq (v : Fin Γ.vertices) : v = a.1 ∨ v = (Γ.pair a).1 := by
  obtain ⟨s, hs⟩ := FourPointDiagram.exists_slot Γ v
  exact (ha.2 _ ((hs s).2 rfl)).imp (congrArg Prod.fst) (congrArg Prod.fst)

/-- The points kept on a trinion. -/
theorem IsPropagator.mem_pieces {q : Fin Γ.vertices × Fin 3 → ℂ} {h : Fin Γ.vertices × Fin 3}
    (hh : Γ.pair h ≠ h) {z : ℂ} : (h.1, z) ∈ Γ.plumbingPieces q ↔
      z ≠ 0 ∧ z ≠ 1 ∧ ‖q h‖ < 3 * ‖trinionCoord h.2 z‖ := by
  have h1 (s : Fin 3) (z : ℂ) : ‖slotCoord s z‖ = 3 * ‖trinionCoord s z‖ := by
    rw [slotCoord_eq, norm_mul, norm_slotFactor]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun H => ?_, fun H s hs => ?_⟩
  · rw [← h1]
    exact H h.2 hh
  · obtain rfl := ha.slot_eq hh hs
    rwa [h1]

omit ha in
/-- The place of a leg among the points `0`, `x`, `1`, `∞` of the plumbed sphere. -/
def place (a h : Fin Γ.vertices × Fin 3) : Fin 4 :=
  if h.1 = a.1 then if h.2 = nextSlot a.2 then 2 else 3
  else if h.2 = nextSlot (Γ.pair a).2 then 1 else 0

/-- The places of the legs are different. -/
theorem IsPropagator.injective_place : Function.Injective fun k => place a (Γ.leg k).1 := by
  have hs : ∀ s t t' : Fin 3, t ≠ s → t' ≠ s → (t = nextSlot s ↔ t' = nextSlot s) → t = t' := by
    decide
  intro k k' h
  have hv (k : Fin 4) {x : Fin Γ.vertices × Fin 3} (hx : Γ.pair x ≠ x) (h : (Γ.leg k).1.1 = x.1) :
      (Γ.leg k).1.2 ≠ x.2 := fun e => hx (Prod.ext h e ▸ (Γ.leg k).2)
  refine Γ.leg.injective (Subtype.ext (Prod.ext_iff.2 ?_))
  simp only [place] at h
  by_cases h1 : (Γ.leg k).1.1 = a.1 <;> by_cases h2 : (Γ.leg k').1.1 = a.1
  · refine ⟨h1.trans h2.symm, hs a.2 _ _ (hv k ha.pair_ne h1) (hv k' ha.pair_ne h2) ?_⟩
    rw [if_pos h1, if_pos h2] at h
    split_ifs at h with h3 h4 h4 <;> simp_all
  · rw [if_pos h1, if_neg h2] at h
    split_ifs at h <;> simp at h
  · rw [if_neg h1, if_pos h2] at h
    split_ifs at h <;> simp at h
  · have h1' := (ha.eq_or_eq _).resolve_left h1
    have h2' := (ha.eq_or_eq _).resolve_left h2
    refine ⟨h1'.trans h2'.symm, hs (Γ.pair a).2 _ _ (hv k ha.pair_pair_ne h1')
      (hv k' ha.pair_pair_ne h2') ?_⟩
    rw [if_neg h1, if_neg h2] at h
    split_ifs at h with h3 h4 h4 <;> simp_all

omit ha in
/-- The cross ratio of the sphere that is plumbed with the moduli `q`. -/
def plumbedRatio (a : Fin Γ.vertices × Fin 3) (q : Fin Γ.vertices × Fin 3 → ℂ) : ℂ :=
  q a / (slotFactor a.2 * slotFactor (Γ.pair a).2)

omit ha in
/-- The map from the trinions to the plumbed sphere. -/
def plumbMap (a : Fin Γ.vertices × Fin 3) (q : Fin Γ.vertices × Fin 3 → ℂ)
    (p : Fin Γ.vertices × ℂ) : OnePoint ℂ :=
  if p.1 = a.1 then (trinionCoord a.2 p.2 : OnePoint ℂ)
  else ((plumbedRatio a q / trinionCoord (Γ.pair a).2 p.2 : ℂ) : OnePoint ℂ)

variable {q : Fin Γ.vertices × Fin 3 → ℂ} (hq : q ∈ Γ.PlumbingModulus)

omit ha in
/-- The absolute value of the cross ratio. -/
theorem norm_plumbedRatio : ‖plumbedRatio a q‖ = ‖q a‖ / 9 := by
  rw [plumbedRatio, norm_div, norm_mul, norm_slotFactor, norm_slotFactor]
  norm_num

omit ha in
/-- The marked points in the plane. -/
theorem coe_mem_range_standard {x w : ℂ} :
    (w : OnePoint ℂ) ∈ range (standard x) ↔ w = 0 ∨ w = x ∨ w = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl (OnePoint.coe_injective hk).symm
    · exact Or.inr (Or.inl (OnePoint.coe_injective hk).symm)
    · exact Or.inr (Or.inr (OnePoint.coe_injective hk).symm)
    · exact absurd hk (OnePoint.infty_ne_coe w)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

include hq

/-- The image of the map to the plumbed sphere. -/
theorem IsPropagator.image_plumbMap :
    plumbMap a q '' Γ.plumbingPieces q = (range (standard (plumbedRatio a q)))ᶜ := by
  have h9 := norm_plumbedRatio (a := a) (q := q)
  obtain ⟨hqb, hq0, hq1⟩ := hq.1 a ha.pair_ne
  have hqp := norm_pos_iff.2 hq0
  have hx0 : plumbedRatio a q ≠ 0 := norm_pos_iff.1 (by rw [h9]; positivity)
  ext y
  constructor
  · rintro ⟨⟨v, z⟩, hp, rfl⟩
    rw [mem_compl_iff]
    rcases ha.eq_or_eq v with rfl | rfl
    · rw [plumbMap, if_pos rfl, coe_mem_range_standard]
      obtain ⟨hz0, hz1, hz⟩ := (ha.mem_pieces ha.pair_ne).1 hp
      have hc := trinionCoord_ne a.2 hz0 hz1
      rintro (h | h | h)
      · exact hc.1 h
      · rw [h, h9] at hz
        linarith
      · exact hc.2 h
    · rw [plumbMap, if_neg ha.1, coe_mem_range_standard]
      obtain ⟨hz0, hz1, hz⟩ := (ha.mem_pieces ha.pair_pair_ne).1 hp
      have hc := trinionCoord_ne (Γ.pair a).2 hz0 hz1
      rintro (h | h | h)
      · exact div_ne_zero hx0 hc.1 h
      · exact hc.2 (by rwa [div_eq_iff hc.1, eq_comm, mul_eq_left₀ hx0] at h)
      · rw [div_eq_one_iff_eq hc.1] at h
        rw [← h, h9, hqb] at hz
        linarith
  · intro hy
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hy ⟨3, h.symm⟩
    rw [mem_compl_iff, coe_mem_range_standard, not_or, not_or] at hy
    obtain ⟨hw0, hwx, hw1⟩ := hy
    by_cases hw : ‖q a‖ < 3 * ‖w‖
    · refine ⟨(a.1, trinionCoord a.2 w), (ha.mem_pieces ha.pair_ne).2 ?_, ?_⟩
      · have hc := trinionCoord_ne a.2 hw0 hw1
        exact ⟨hc.1, hc.2, by rwa [trinionCoord_trinionCoord]⟩
      · rw [plumbMap, if_pos rfl, trinionCoord_trinionCoord]
    · have h1 : plumbedRatio a q / w ≠ 1 := fun h => hwx ((div_eq_one_iff_eq hw0).1 h).symm
      refine ⟨((Γ.pair a).1, trinionCoord (Γ.pair a).2 (plumbedRatio a q / w)),
        (ha.mem_pieces ha.pair_pair_ne).2 ?_, ?_⟩
      · have hc := trinionCoord_ne (Γ.pair a).2 (div_ne_zero hx0 hw0) h1
        refine ⟨hc.1, hc.2, ?_⟩
        have hwp := norm_pos_iff.2 hw0
        rw [trinionCoord_trinionCoord, norm_div, h9, hqb, ← mul_div_assoc, lt_div_iff₀ hwp]
        rw [not_lt] at hw
        nlinarith
      · rw [plumbMap, if_neg ha.1, trinionCoord_trinionCoord, div_div_cancel₀ hx0]

/-- A plumbing fixture in the coordinates of the trinions. -/
theorem IsPropagator.plumbingRel_iff {z z' : ℂ} (hz : (a.1, z) ∈ Γ.plumbingPieces q)
    (hz' : ((Γ.pair a).1, z') ∈ Γ.plumbingPieces q) :
    Γ.PlumbingRel q ⟨_, hz⟩ ⟨_, hz'⟩ ↔
      (trinionCoord a.2 z : OnePoint ℂ) =
        (plumbedRatio a q / trinionCoord (Γ.pair a).2 z' : ℂ) := by
  have hc' := trinionCoord_ne (Γ.pair a).2 hz'.1 hz'.2.1
  have hF := mul_ne_zero (slotFactor_ne_zero a.2) (slotFactor_ne_zero (Γ.pair a).2)
  have key : slotCoord a.2 z * slotCoord (Γ.pair a).2 z' = q a ↔
      trinionCoord a.2 z = plumbedRatio a q / trinionCoord (Γ.pair a).2 z' := by
    rw [slotCoord_eq, slotCoord_eq, mul_mul_mul_comm, eq_div_iff hc'.1, plumbedRatio,
      eq_div_iff hF, mul_comm]
  rw [OnePoint.coe_eq_coe, ← key]
  constructor
  · rintro ⟨s, s', hp, hne, -, hmul⟩
    obtain rfl : s = a.2 := ha.slot_eq ha.pair_ne hne
    obtain rfl : s' = (Γ.pair a).2 := (Prod.ext_iff.1 hp).2.symm
    exact hmul
  · intro h
    refine ⟨a.2, (Γ.pair a).2, rfl, ha.pair_ne, ?_, h⟩
    rw [mul_comm] at h
    refine norm_lt_one_of_mul_eq hq ha.pair_ne ?_ h
    have h1 := hz'.2.2 (Γ.pair a).2 ha.pair_pair_ne
    rwa [(hq.1 a ha.pair_ne).1] at h1

omit hq in
/-- No two points of one trinion are identified. -/
theorem IsPropagator.not_plumbingRel {p p' : Γ.plumbingPieces q} (h : p.1.1 = p'.1.1) :
    ¬ Γ.PlumbingRel q p p' := by
  rintro ⟨s, s', hp, hne, -⟩
  rcases ha.2 _ hne with e | e
  · refine ha.1 ?_
    rw [← e, hp]
    exact h.symm
  · refine ha.1 ?_
    have h1 := congrArg Prod.fst e
    rw [e, Γ.pair_pair] at hp
    exact h1.symm.trans (h.trans (congrArg Prod.fst hp).symm)

/-- **The sphere plumbed from a diagram of type `(0, 4)`.** -/
theorem IsPropagator.isPlumbing_plumbMap :
    IsPlumbing q (plumbMap a q) fun k => standard (plumbedRatio a q) (place a (Γ.leg k).1) := by
  have hx0 : plumbedRatio a q ≠ 0 := div_ne_zero (hq.1 a ha.pair_ne).2.1
    (mul_ne_zero (slotFactor_ne_zero _) (slotFactor_ne_zero _))
  refine ⟨fun v z hz => ?_, ?_, fun p p' => ?_, fun k => ?_⟩
  · have hd (s : Fin 3) : DifferentiableAt ℂ (trinionCoord s) z :=
      differentiableAt_trinionCoord s hz.1
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    by_cases hv : v = a.1
    · simp only [plumbMap, if_pos hv]
      exact (CFT.mdifferentiable_coe_onePoint _).comp z (hd _).mdifferentiableAt
    · simp only [plumbMap, if_neg hv]
      exact (CFT.mdifferentiable_coe_onePoint _).comp z ((differentiableAt_const _).div (hd _)
        (trinionCoord_ne _ hz.1 hz.2.1).1).mdifferentiableAt
  · rw [ha.image_plumbMap hq]
    exact congrArg compl ((Finite.surjective_of_injective
      ha.injective_place).range_comp (standard (plumbedRatio a q))).symm
  · rw [mk_eq_mk_iff hq]
    obtain ⟨⟨v, z⟩, hz⟩ := p
    obtain ⟨⟨v', z'⟩, hz'⟩ := p'
    have hinj (s : Fin 3) : Function.Injective (trinionCoord s) :=
      Function.LeftInverse.injective (trinionCoord_trinionCoord s)
    have hne {v v' : Fin Γ.vertices} {z z' : ℂ} {hz : (v, z) ∈ Γ.plumbingPieces q}
        {hz' : (v', z') ∈ Γ.plumbingPieces q} (h : v ≠ v') :
        (⟨(v, z), hz⟩ : Γ.plumbingPieces q) ≠ ⟨(v', z'), hz'⟩ :=
      fun e => h (Prod.ext_iff.1 (congrArg Subtype.val e)).1
    rcases ha.eq_or_eq v with rfl | rfl <;> rcases ha.eq_or_eq v' with rfl | rfl
    · rw [or_iff_left (ha.not_plumbingRel (p := ⟨_, hz⟩) (p' := ⟨_, hz'⟩) rfl)]
      simp only [plumbMap, if_true, OnePoint.coe_eq_coe, (hinj _).eq_iff, Subtype.mk.injEq,
        Prod.mk.injEq, true_and]
    · rw [or_iff_right (hne ha.1.symm), ha.plumbingRel_iff hq hz hz']
      simp only [plumbMap, if_true, if_neg ha.1]
    · rw [or_iff_right (hne ha.1),
        show Γ.PlumbingRel q _ _ ↔ _ from ⟨plumbingRel_symm hq, plumbingRel_symm hq⟩,
        ha.plumbingRel_iff hq hz' hz]
      simp only [plumbMap, if_true, if_neg ha.1]
      exact eq_comm
    · rw [or_iff_left (ha.not_plumbingRel (p := ⟨_, hz⟩) (p' := ⟨_, hz'⟩) rfl)]
      simp only [plumbMap, if_neg ha.1, OnePoint.coe_eq_coe, div_eq_mul_inv, mul_right_inj' hx0,
        inv_inj, (hinj _).eq_iff, Subtype.mk.injEq, Prod.mk.injEq, true_and]
  · beta_reduce
    generalize Γ.leg k = x
    obtain ⟨⟨v, t⟩, ht⟩ := x
    rcases ha.eq_or_eq v with rfl | rfl
    · have h1 : t ≠ a.2 := fun h => ha.pair_ne (by rw [h] at ht; exact ht)
      have h2 := tendsto_trinionCoord h1
      simp only [plumbMap, place, if_true]
      split_ifs at h2 ⊢ <;> exact h2
    · have h1 : t ≠ (Γ.pair a).2 := fun h => ha.pair_pair_ne (by rw [h] at ht; exact ht)
      have h2 := tendsto_trinionCoord h1
      have h3 : ∀ᶠ z in comap (slotCoord t) (𝓝[≠] 0),
          (trinionCoord (Γ.pair a).2 z : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by
        refine h2.eventually (isOpen_ne.mem_nhds ?_)
        split_ifs
        · simp
        · simp
      have h4 := ((affine _ hx0 0).continuous.tendsto _).comp
        ((continuous_sphereInv.tendsto _).comp h2)
      simp only [plumbMap, place, if_neg ha.1]
      refine Tendsto.congr' (f₁ := fun z => affine _ hx0 0
        (sphereInv (trinionCoord (Γ.pair a).2 z : OnePoint ℂ))) ?_ ?_
      · filter_upwards [h3] with z hz
        rw [sphereInv_coe_of_ne fun h => hz (congrArg OnePoint.some h)]
        exact congrArg OnePoint.some ((add_zero _).trans (div_eq_mul_inv _ _).symm)
      · refine h4.trans_eq ?_
        split_ifs
        · rw [sphereInv_coe_of_ne one_ne_zero]
          exact congrArg (fun z : ℂ => 𝓝 (z : OnePoint ℂ)) (by simp)
        · rw [sphereInv_infty]
          exact congrArg (fun z : ℂ => 𝓝 (z : OnePoint ℂ)) (by simp)

end ComplementaryLemmas.Plumbing

/-
A twist of the legs of descending arcs in general position.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Turn
import Canon.FoamCategories.Ball.Proofs.Insertions.TwistProfile
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Motion

/-!
# Twists of the legs of descending arcs exist

The turned region lies so close to the outer rim that each leg keeps near the angle of its end
there.  In its middle the legs are turned to have constant angles, and then, each in a shell that
lies in the plateau of those before it, to their slots, which all come before these angles, in the
order of the slots.  So where two legs meet one is at rest and the other crosses it with a speed,
and two legs meet only if the order of their slots is opposite to that of their ends.

## Main results

* `Canon.Link.DescendingArcs.exists_isTwist`: twists to slots in a given order.
* `Canon.Link.DescendingArcs.exists_isTwist_swapped`: and legs meet only if their order changes.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r r₂ : ℝ} {m : ℕ} {A : L.DescendingArcs c r₂ m} {a b : Fin m → ℝ}

/-- Counting the ends arc after arc, the first end before the last, numbers them injectively. -/
theorem layerOrder_injective :
    Function.Injective fun x : Fin m × Bool => 2 * (x.1 : ℕ) + x.2.toNat := by
  rintro ⟨j, e⟩ ⟨j', e'⟩ h
  cases e <;> cases e' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
  exacts [by rw [Fin.ext (show (j : ℕ) = j' by omega)], absurd h (by omega), absurd h (by omega),
    by rw [Fin.ext (show (j : ℕ) = j' by omega)]]

/-- Double points of a picture in general position are transversal, at all parameters. -/
theorem planeCross_ne_zero_of_isGeneric (hL : L.IsGeneric) {p q : Fin L.numComponents × ℝ}
    (hne : ¬ SameParam p q) (he : L.shadow p.1 p.2 = L.shadow q.1 q.2) :
    planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) ≠ 0 := by
  have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hfr : ∀ (i : Fin L.numComponents) (t : ℝ), L.shadow i (Int.fract t) = L.shadow i t ∧
      deriv (L.shadow i) (Int.fract t) = deriv (L.shadow i) t := fun i t => by
    constructor
    · rw [← L.shadow_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
    · rw [← L.deriv_shadow_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have h := hL.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2) (hI _) (hI _) (fun e => hne ?_)
    (by rw [(hfr _ _).1, (hfr _ _).1, he])
  · rwa [(hfr _ _).2, (hfr _ _).2] at h
  · obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ e
    refine ⟨h₁, ⌊q.2⌋ - ⌊p.2⌋, ?_⟩
    push_cast
    linarith [Int.fract_add_floor p.2, Int.fract_add_floor q.2]

theorem legParams_subset {a b : Fin m → ℝ} (hC : A.IsCore r a b) (x : Fin m × Bool) :
    A.legParams a b x ⊆ Icc (A.lo x.1) (A.hi x.1) \ Ioo (a x.1) (b x.1) := by
  obtain ⟨j, e⟩ := x
  have := hC.lo_lt j
  have := hC.lt_b j
  have := hC.b_lt j
  cases e <;> simp only [legParams, Bool.false_eq_true, if_false, if_true] <;> intro s hs <;>
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, fun h => by linarith [hs.1, hs.2, h.1, h.2]⟩

theorem exists_legParams {a b : Fin m → ℝ} {j : Fin m} {s : ℝ} (hs : s ∈ Icc (A.lo j) (A.hi j))
    (hout : s ∉ Ioo (a j) (b j)) : ∃ e : Bool, s ∈ A.legParams a b (j, e) := by
  rcases not_and_or.1 hout with h | h
  · exact ⟨false, by simpa [legParams] using And.intro hs.1 (not_lt.1 h)⟩
  · exact ⟨true, by simpa [legParams] using And.intro (not_lt.1 h) hs.2⟩

theorem endParam_mem_leg {a b : Fin m → ℝ} (hC : A.IsCore r a b) (x : Fin m × Bool) :
    A.endParam x ∈ A.legParams a b x ∧ L.sqDist c (A.comp x.1) (A.endParam x) = r₂ ^ 2 := by
  obtain ⟨j, e⟩ := x
  cases e
  · exact ⟨by simpa [legParams, endParam] using (hC.lo_lt j).le,
      by simpa [endParam] using A.sqDist_lo j⟩
  · exact ⟨by simpa [legParams, endParam] using (hC.b_lt j).le,
      by simpa [endParam] using A.sqDist_hi j⟩

theorem injOn_sqDist_leg {a b : Fin m → ℝ} (hC : A.IsCore r a b) (x : Fin m × Bool) :
    InjOn (L.sqDist c (A.comp x.1)) (A.legParams a b x) := by
  obtain ⟨j, e⟩ := x
  cases e <;> simp only [legParams, Bool.false_eq_true, if_false, if_true]
  · exact (strictAntiOn_of_deriv_neg (convex_Icc _ _) (L.continuous_sqDist c _).continuousOn
      fun s hs => by
        rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
        linarith [hC.speed_neg j s (interior_subset hs)]).injOn
  · exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.continuous_sqDist c _).continuousOn
      fun s hs => by
        rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
        linarith [hC.speed_pos j s (interior_subset hs)]).injOn

theorem radialSpeed_leg_ne {a b : Fin m → ℝ} (hC : A.IsCore r a b) (x : Fin m × Bool) {s : ℝ}
    (hs : s ∈ A.legParams a b x) : L.radialSpeed c (A.comp x.1) s ≠ 0 := by
  obtain ⟨j, e⟩ := x
  cases e <;> simp only [legParams, Bool.false_eq_true, if_false, if_true] at hs
  · exact (hC.speed_neg j s hs).ne
  · exact (hC.speed_pos j s hs).ne'

theorem sq_le_sqDist_leg {a b : Fin m → ℝ} (hC : A.IsCore r a b) (x : Fin m × Bool) {s : ℝ}
    (hs : s ∈ A.legParams a b x) : r ^ 2 ≤ L.sqDist c (A.comp x.1) s :=
  not_lt.1 fun h => (legParams_subset hC x hs).2
    ((hC.mem_iff x.1 s (legParams_subset hC x hs).1).1 h)

/-- Legs with a parameter in common are one. -/
theorem leg_eq_of_mem {a b : Fin m → ℝ} (hC : A.IsCore r a b) {j : Fin m} {e e' : Bool} {s : ℝ}
    (hs : s ∈ A.legParams a b (j, e)) (hs' : s ∈ A.legParams a b (j, e')) : e = e' := by
  have := hC.lt_b j
  cases e <;> cases e' <;>
    simp only [legParams, Bool.false_eq_true, if_false, if_true] at hs hs' <;>
    first
      | rfl
      | linarith [hs.1, hs.2, hs'.1, hs'.2]

/-- Near the rim each leg keeps near the angle of its end there. -/
theorem exists_near_rim {a b : Fin m → ℝ} (hC : A.IsCore r a b) {α ε : ℝ} {θ : Fin m × Bool → ℝ}
    (hε : 0 < ε) (hoff : ∀ x, IsOffRay c α (L.shadow (A.comp x.1) (A.endParam x)))
    (hθ : ∀ x, rayAngle c α (L.shadow (A.comp x.1) (A.endParam x)) = θ x) :
    ∃ r', r < r' ∧ r' < r₂ ∧ ∀ x : Fin m × Bool, ∀ s ∈ A.legParams a b x,
      r' ^ 2 < L.sqDist c (A.comp x.1) s →
        IsOffRay c α (L.shadow (A.comp x.1) s) ∧
          |rayAngle c α (L.shadow (A.comp x.1) s) - θ x| < ε := by
  have key : ∀ x : Fin m × Bool, ∀ᶠ R in 𝓝[<] r₂, ∀ s ∈ A.legParams a b x,
      R ^ 2 < L.sqDist c (A.comp x.1) s →
        IsOffRay c α (L.shadow (A.comp x.1) s) ∧
          |rayAngle c α (L.shadow (A.comp x.1) s) - θ x| < ε := by
    intro x
    set P := fun s : ℝ => L.shadow (A.comp x.1) s
    have hcP : Continuous P := (L.contDiff_shadow_infty _).continuous
    set U := {s | IsOffRay c α (P s) ∧ |rayAngle c α (P s) - θ x| < ε}
    have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun s hs =>
      (hcP.continuousAt.eventually ((isOpen_isOffRay c α).mem_nhds hs.1)).and
        (((hs.1.contDiffAt.continuousAt.comp
          hcP.continuousAt).sub continuousAt_const).abs.eventually
          (gt_mem_nhds hs.2))
    have hK : IsCompact (A.legParams a b x \ U) := by
      refine IsCompact.diff ?_ hU
      unfold legParams
      split_ifs <;> exact isCompact_Icc
    rcases (A.legParams a b x \ U).eq_empty_or_nonempty with hemp | hne
    · refine Eventually.of_forall fun R s hs _ => ?_
      by_contra h
      exact (Set.eq_empty_iff_forall_notMem.1 hemp s) ⟨hs, h⟩
    · obtain ⟨s₀, hs₀, hmax⟩ :=
        hK.exists_isMaxOn hne (L.continuous_sqDist c (A.comp x.1)).continuousOn
      have hlt : L.sqDist c (A.comp x.1) s₀ < r₂ ^ 2 := by
        refine (show L.sqDist c (A.comp x.1) s₀ ≤ r₂ ^ 2 from
          A.shadow_mem (legParams_subset hC x hs₀.1).1).lt_of_ne fun e => hs₀.2 ?_
        obtain rfl := injOn_sqDist_leg hC x hs₀.1 (endParam_mem_leg hC x).1
          (e.trans (endParam_mem_leg hC x).2.symm)
        exact ⟨hoff x, by simpa [P, hθ x] using hε⟩
      filter_upwards [nhdsWithin_le_nhds
        ((continuous_pow 2).continuousAt.eventually (lt_mem_nhds hlt))] with R hR s hs hsR
      by_contra h
      have : L.sqDist c (A.comp x.1) s ≤ L.sqDist c (A.comp x.1) s₀ := hmax ⟨hs, h⟩
      linarith
  obtain ⟨R, h₁, h₂, h₃⟩ := (eventually_mem_nhdsWithin (s := Iio r₂) (a := r₂)).and
    ((Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds hC.lt)).and
      (eventually_all.2 key)) |>.exists
  exact ⟨R, h₂, h₁, h₃⟩

/-- A point of a leg strictly between the rims is inside it. -/
theorem legParams_mem_nhds {a b : Fin m → ℝ} (hC : A.IsCore r a b) (x : Fin m × Bool) {s : ℝ}
    (hs : s ∈ A.legParams a b x) (h : r ^ 2 < L.sqDist c (A.comp x.1) s)
    (h' : L.sqDist c (A.comp x.1) s < r₂ ^ 2) : A.legParams a b x ∈ 𝓝 s := by
  obtain ⟨j, e⟩ := x
  cases e <;> simp only [legParams, Bool.false_eq_true, if_false, if_true] at hs ⊢ <;>
    refine Icc_mem_nhds (hs.1.lt_of_ne fun e => ?_) (hs.2.lt_of_ne fun e => ?_)
  · rw [← e, A.sqDist_lo] at h'; exact h'.false
  · rw [e, hC.sqDist_a] at h; exact h.false
  · rw [← e, hC.sqDist_b] at h; exact h.false
  · rw [e, A.sqDist_hi] at h'; exact h'.false

/-- Points of one leg at one distance are one parameter. -/
theorem sameParam_of_sqDist_eq {a b : Fin m → ℝ} (hC : A.IsCore r a b) {x : Fin m × Bool}
    {s u : ℝ} {k l : ℤ} (hs : s + k ∈ A.legParams a b x) (hu : u + l ∈ A.legParams a b x)
    (h : L.sqDist c (A.comp x.1) (s + k) = L.sqDist c (A.comp x.1) (u + l)) :
    SameParam (A.comp x.1, s) (A.comp x.1, u) := by
  have := injOn_sqDist_leg hC x hs hu h
  exact ⟨rfl, k - l, by push_cast; linarith⟩

/-- The radial coordinate that runs from `-1` to `1` between two radii. -/
def _root_.Canon.Link.radialPlace (L : Link) (c : ℝ × ℝ) (r' R : ℝ) (i : Fin L.numComponents)
    (s : ℝ) : ℝ :=
  (L.sqDist c i s - (r' ^ 2 + R ^ 2) / 2) / ((R ^ 2 - r' ^ 2) / 2)

variable {α ε r' R : ℝ} {θ φ : Fin m × Bool → ℝ} {p : Fin m × Bool → ℕ}
  {V : Fin L.numComponents → ℝ → ℝ}

theorem contDiff_radialPlace (L : Link) (c : ℝ × ℝ) (r' R : ℝ) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (L.radialPlace c r' R i) := by
  have h := L.contDiff_shadow_infty i
  have : ContDiff ℝ ∞ fun u => L.sqDist c i u :=
    ((h.fst.sub contDiff_const).pow 2).add ((h.snd.sub contDiff_const).pow 2)
  exact (this.sub contDiff_const).div_const _

theorem radialPlace_add_int (L : Link) (c : ℝ × ℝ) (r' R : ℝ) (i : Fin L.numComponents) (s : ℝ)
    (k : ℤ) : L.radialPlace c r' R i (s + k) = L.radialPlace c r' R i s := by
  simp only [radialPlace, sqDist, L.shadow_add_int]

/-- Where the radial coordinate is less than one in size the point is between the radii. -/
theorem sqDist_mem_of_radialPlace (h : r' ^ 2 < R ^ 2) {i : Fin L.numComponents} {s : ℝ}
    (hv : L.radialPlace c r' R i s ^ 2 < 1) : L.sqDist c i s ∈ Ioo (r' ^ 2) (R ^ 2) := by
  have hH : 0 < (R ^ 2 - r' ^ 2) / 2 := by linarith
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hv)
  simp only [radialPlace, lt_div_iff₀ hH, div_lt_iff₀ hH] at h₁ h₂
  constructor <;> linarith

/-- The angle of a turned leg: blended to that of its end, then turned to its slot. -/
def twistAngle (A : L.DescendingArcs c r₂ m) (α r' R : ℝ) (θ φ : Fin m × Bool → ℝ)
    (p : Fin m × Bool → ℕ) (x : Fin m × Bool) (s : ℝ) : ℝ :=
  rayAngle c α (L.shadow (A.comp x.1) s) +
    (nestedShellWeight (L.radialPlace c r' R (A.comp x.1) s) *
        (θ x - rayAngle c α (L.shadow (A.comp x.1) s)) +
      (φ x - θ x) * nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s))

/-- The angles `θ` of the ends keep `ε` off the ray and twice that from each other, and the slots
`φ`, in the order `p`, all come before them. -/
structure IsSlotted (α ε : ℝ) (θ φ : Fin m × Bool → ℝ) (p : Fin m × Bool → ℕ) : Prop where
  pos : 0 < ε
  mem : ∀ x, α < θ x - ε ∧ θ x + ε < α + 2 * π
  gap : ∀ x y, x ≠ y → 2 * ε ≤ |θ x - θ y|
  lt_angle : ∀ x y, φ x < θ y - ε
  lt_slot : ∀ x, α < φ x
  span : ∀ x y, φ y < φ x + 2 * π
  lt_iff : ∀ x y, φ x < φ y ↔ p x < p y
  injective : Function.Injective p

/-- The turn `V` gives the legs their angles between the radii `r'` and `R`, near the rim. -/
structure IsLegTurn (A : L.DescendingArcs c r₂ m) (a b : Fin m → ℝ) (r α ε : ℝ)
    (θ φ : Fin m × Bool → ℝ) (p : Fin m × Bool → ℕ) (r' R : ℝ)
    (V : Fin L.numComponents → ℝ → ℝ) : Prop where
  lt : r < r'
  lt' : r' < R
  lt₂ : R < r₂
  core : A.IsCore r a b
  near : ∀ x, ∀ s ∈ A.legParams a b x, r' ^ 2 < L.sqDist c (A.comp x.1) s →
    |rayAngle c α (L.shadow (A.comp x.1) s) - θ x| < ε
  contDiff : ∀ i, ContDiff ℝ ∞ (V i)
  periodic : ∀ i s, V i (s + 1) = V i s
  eq_zero : ∀ i s, 2 / 3 ≤ L.radialPlace c r' R i s ^ 2 → V i s = 0
  polar : ∀ x, ∀ s ∈ A.legParams a b x, L.turnedShadow c V (A.comp x.1) s =
    circlePlanePoint c √(L.sqDist c (A.comp x.1) s) (A.twistAngle α r' R θ φ p x s)

/-- Angles near those of the ends and slots before them exist. -/
theorem exists_isSlotted (hθmem : ∀ x, θ x ∈ Ioo α (α + 2 * π)) (hθinj : Function.Injective θ)
    (hp : Function.Injective p) : ∃ ε φ, IsSlotted α ε θ φ p := by
  obtain ⟨ε, hε, hεα, hgap⟩ : ∃ ε > (0 : ℝ), (∀ x, α < θ x - ε ∧ θ x + ε < α + 2 * π) ∧
      ∀ x y, x ≠ y → 2 * ε ≤ |θ x - θ y| := by
    have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, α < θ x - ε ∧ θ x + ε < α + 2 * π :=
      eventually_all.2 fun x => by
        filter_upwards [nhdsWithin_le_nhds
          (gt_mem_nhds (lt_min (sub_pos.2 (hθmem x).1) (sub_pos.2 (hθmem x).2)))] with ε hε
        obtain ⟨e₁, e₂⟩ := lt_min_iff.1 hε
        exact ⟨by linarith, by linarith⟩
    have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y, x ≠ y → 2 * ε ≤ |θ x - θ y| :=
      eventually_all.2 fun x => eventually_all.2 fun y => by
        by_cases hxy : x = y
        · exact .of_forall fun _ h => absurd hxy h
        · filter_upwards [nhdsWithin_le_nhds
            (gt_mem_nhds (half_pos (abs_pos.2 (sub_ne_zero.2 (hθinj.ne hxy)))))] with ε hε _
          linarith
    obtain ⟨ε, h0, h1, h2⟩ := (eventually_mem_nhdsWithin.and (h₁.and h₂)).exists
    exact ⟨ε, h0, h1, h2⟩
  obtain ⟨M, hM⟩ := (Set.finite_range p).bddAbove
  obtain ⟨δ, hδ, hδθ, hδπ⟩ : ∃ δ > (0 : ℝ),
      (∀ x, α + ((M : ℝ) + 1) * δ < θ x - ε) ∧ ((M : ℝ) + 1) * δ < 2 * π := by
    have ht : Tendsto (fun δ : ℝ => ((M : ℝ) + 1) * δ) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h0, h1, h2⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_all.2 fun x => ht.eventually
        (gt_mem_nhds (show (0 : ℝ) < θ x - ε - α by linarith [(hεα x).1]))).and
          (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * π by positivity))))).exists
    exact ⟨δ, h0, fun x => by linarith [h1 x], h2⟩
  have hb : ∀ x, α < α + ((p x : ℝ) + 1) * δ ∧
      α + ((p x : ℝ) + 1) * δ ≤ α + ((M : ℝ) + 1) * δ := fun x => by
    have h1 : (p x : ℝ) ≤ M := by exact_mod_cast hM ⟨x, rfl⟩
    have h2 : (0 : ℝ) ≤ p x := Nat.cast_nonneg _
    constructor <;> nlinarith
  exact ⟨ε, fun x => α + ((p x : ℝ) + 1) * δ, hε, hεα, hgap,
    fun x y => (hb x).2.trans_lt (hδθ y), fun x => (hb x).1,
    fun x y => by linarith [(hb x).1, (hb y).2], fun x y => by
      simp only [add_lt_add_iff_left, mul_lt_mul_iff_left₀ hδ, add_lt_add_iff_right, Nat.cast_lt],
    hp⟩

theorem IsSlotted.slot_injective (hS : IsSlotted α ε θ φ p) : Function.Injective φ :=
  fun x y h => hS.injective (le_antisymm (not_lt.1 fun hl => ((hS.lt_iff y x).2 hl).ne' h)
    (not_lt.1 fun hl => ((hS.lt_iff x y).2 hl).ne h))

/-- **Legs can be given their angles** near the rim. -/
theorem exists_isLegTurn (hC : A.IsCore r a b) (hε : 0 < ε)
    (hray : ∀ x, IsOffRay c α (L.shadow (A.comp x.1) (A.endParam x)) ∧
      rayAngle c α (L.shadow (A.comp x.1) (A.endParam x)) = θ x)
    (φ : Fin m × Bool → ℝ) (p : Fin m × Bool → ℕ) :
    ∃ r' R V, A.IsLegTurn a b r α ε θ φ p r' R V := by
  classical
  obtain ⟨r', hrr', hr'r, hnear⟩ :=
    exists_near_rim hC hε (fun x => (hray x).1) fun x => (hray x).2
  set R := (r' + r₂) / 2 with hR
  have hr'0 : 0 < r' := hC.pos.trans hrr'
  have hRr : R < r₂ := by rw [hR]; linarith
  have hr'R : r' < R := by rw [hR]; linarith
  have hsq₀ : r ^ 2 < r' ^ 2 := pow_lt_pow_left₀ hrr' hC.pos.le two_ne_zero
  have hsq : r' ^ 2 < R ^ 2 := pow_lt_pow_left₀ hr'R hr'0.le two_ne_zero
  have hsq₂ : R ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hRr (hr'0.trans hr'R).le two_ne_zero
  set v := L.radialPlace c r' R with hvdef
  have hfar : ∀ i s, R ^ 2 < L.sqDist c i s → 2 / 3 ≤ v i s ^ 2 := fun i s h => by
    by_contra hle
    exact h.not_gt (sqDist_mem_of_radialPlace hsq (by linarith [not_le.1 hle])).2
  set F : Fin m × Bool → ℝ → ℝ :=
    fun x s => A.twistAngle α r' R θ φ p x s - rayAngle c α (L.shadow (A.comp x.1) s) with hFdef
  have hF : ∀ x s, F x s = nestedShellWeight (v (A.comp x.1) s) *
      (θ x - rayAngle c α (L.shadow (A.comp x.1) s)) +
        (φ x - θ x) * nestedShellTurn (p x) (v (A.comp x.1) s) := fun x s => by
    simp only [hFdef, twistAngle, add_sub_cancel_left, hvdef]
  set g : Fin m × Bool → ℝ → ℝ := fun x s => if s ∈ A.legParams a b x then F x s else 0 with hgdef
  have hgzero : ∀ x s, 2 / 3 ≤ v (A.comp x.1) s ^ 2 → g x s = 0 := fun x s h => by
    simp only [hgdef]
    split_ifs
    · rw [hF, nestedShellWeight_eq_zero h, nestedShellTurn_eq_zero (by linarith)]
      ring
    · rfl
  have hgs : ∀ x, ContDiff ℝ ∞ (g x) := by
    intro x
    have hvs : ContDiff ℝ ∞ (v (A.comp x.1)) := contDiff_radialPlace L c r' R _
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hv : 2 / 3 < v (A.comp x.1) s ^ 2
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (((hvs.continuous.continuousAt (x := s)).pow 2).eventually (lt_mem_nhds hv) |>.mono
          fun u hu => hgzero x u hu.le)
    have hin := sqDist_mem_of_radialPlace hsq
      (show v (A.comp x.1) s ^ 2 < 1 by linarith [not_lt.1 hv])
    by_cases hs : s ∈ A.legParams a b x
    · obtain ⟨hoffs, -⟩ := hnear x s hs hin.1
      refine ContDiffAt.congr_of_eventuallyEq ?_ (show g x =ᶠ[𝓝 s] _ from eventually_of_mem
        (legParams_mem_nhds hC x hs (hsq₀.trans hin.1) (hin.2.trans hsq₂))
        fun u hu => (if_pos hu).trans (hF x u))
      exact ((contDiff_nestedShellWeight.comp hvs).contDiffAt.mul (contDiffAt_const.sub
        (hoffs.contDiffAt.comp s (L.contDiff_shadow_infty _).contDiffAt))).add
          (contDiffAt_const.mul ((contDiff_nestedShellTurn _).comp hvs).contDiffAt)
    · have hcl : IsClosed (A.legParams a b x) := by
        unfold legParams
        split_ifs <;> exact isClosed_Icc
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hcl.isOpen_compl.mem_nhds hs) fun u hu => if_neg hu)
  obtain ⟨η, hη, hη'⟩ : ∃ η > (0 : ℝ), ∀ j, ∀ s, (|s - A.lo j| ≤ η ∨ |s - A.hi j| ≤ η) →
      R ^ 2 < L.sqDist c (A.comp j) s := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, ∀ s, (|s - A.lo j| ≤ η ∨ |s - A.hi j| ≤ η) →
        R ^ 2 < L.sqDist c (A.comp j) s := eventually_all.2 fun j => by
      obtain ⟨η₀, hη₀, h⟩ := Metric.eventually_nhds_iff.1
        ((L.continuous_sqDist c (A.comp j)).continuousAt.eventually
          (lt_mem_nhds (show R ^ 2 < L.sqDist c (A.comp j) (A.lo j) by rwa [A.sqDist_lo])))
      obtain ⟨η₁, hη₁, h'⟩ := Metric.eventually_nhds_iff.1
        ((L.continuous_sqDist c (A.comp j)).continuousAt.eventually
          (lt_mem_nhds (show R ^ 2 < L.sqDist c (A.comp j) (A.hi j) by rwa [A.sqDist_hi])))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hη₀), nhdsWithin_le_nhds (gt_mem_nhds hη₁)]
        with η a₁ a₂ s hs
      rcases hs with hs | hs
      · exact h (by rw [Real.dist_eq]; exact hs.trans_lt a₁)
      · exact h' (by rw [Real.dist_eq]; exact hs.trans_lt a₂)
    obtain ⟨η, h0, h⟩ := (eventually_mem_nhdsWithin.and this).exists
    exact ⟨η, h0, h⟩
  obtain ⟨W, hWs, hWper, hWeq, hW0⟩ := A.exists_displacement (lo' := fun j => A.lo j + η)
    (hi' := fun j => A.hi j - η) (fun j => by linarith) (fun j => by linarith)
    (f := fun j z => g (j, false) z.2 + g (j, true) z.2)
    (fun j => ((hgs _).comp contDiff_snd).add ((hgs _).comp contDiff_snd))
    fun j _ s hs => by
      have hz : ∀ e, g (j, e) s = 0 := fun e => by
        by_cases hm : s ∈ A.legParams a b (j, e)
        · refine hgzero _ s (hfar _ _ ?_)
          obtain ⟨h₁, h₂⟩ := (legParams_subset hC (j, e) hm).1
          rcases not_and_or.1 hs with hq | hq
          · exact hη' j s (.inl (abs_le.2 ⟨by linarith, by linarith [not_lt.1 hq]⟩))
          · exact hη' j s (.inr (abs_le.2 ⟨by linarith [not_lt.1 hq], by linarith⟩))
        · simp [hgdef, hm]
      simp [hz]
  refine ⟨r', R, fun i s => W i (0, s), hrr', hr'R, hRr, hC,
    fun x s hs h => (hnear x s hs h).2,
    fun i => (hWs i).comp (contDiff_const.prodMk contDiff_id), fun i s => hWper i 0 s,
    fun i s h => ?_, fun x s hs => ?_⟩
  · by_cases hall : ∀ j, A.comp j = i → ∀ k : ℤ, s + k ∉ Ioo (A.lo j + η) (A.hi j - η)
    · exact hW0 i 0 s hall
    push Not at hall
    obtain ⟨j, rfl, k, hk⟩ := hall
    have hper : W (A.comp j) (0, s + k) = W (A.comp j) (0, s) := by
      simpa using Function.Periodic.int_mul (f := fun u => W (A.comp j) (0, u))
        (fun u => hWper _ 0 u) k s
    rw [← hper, hWeq j 0 _ ⟨by linarith [hk.1], by linarith [hk.2]⟩]
    have hv : 2 / 3 ≤ v (A.comp j) (s + k) ^ 2 := by rwa [hvdef, radialPlace_add_int]
    simp [hgzero (j, false) _ hv, hgzero (j, true) _ hv]
  · obtain ⟨j, e⟩ := x
    have hV : W (A.comp j) (0, s) = F (j, e) s := by
      rw [hWeq j 0 s (legParams_subset hC _ hs).1]
      have hne : ∀ e', e' ≠ e → g (j, e') s = 0 := fun e' he =>
        if_neg fun hs' => he (leg_eq_of_mem hC hs' hs)
      have hge : g (j, e) s = F (j, e) s := if_pos hs
      cases e
      · rw [hne true (by simp), add_zero, hge]
      · rw [hne false (by simp), zero_add, hge]
    show turnAbout c (W (A.comp j) (0, s)) (L.shadow (A.comp j) s) = _
    rw [hV]
    conv_lhs => rw [← circlePlanePoint_rayAngle c α (L.shadow (A.comp j) s)]
    rw [turnAbout_circlePlanePoint]
    simp only [hFdef, add_sub_cancel]
    rfl

/-- Points over one place are equally far from the centre. -/
theorem radialPlace_eq (r' R : ℝ) {i j : Fin L.numComponents} {s u : ℝ}
    (he : L.turnedShadow c V i s = L.turnedShadow c V j u) :
    L.radialPlace c r' R i s = L.radialPlace c r' R j u ∧ L.sqDist c i s = L.sqDist c j u := by
  have h' := congrArg (fun z : ℝ × ℝ => (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) he
  simp only [turnedShadow, sqDist_turnAbout] at h'
  exact ⟨by simp only [radialPlace, sqDist, h'], h'⟩

namespace IsLegTurn

variable (h : A.IsLegTurn a b r α ε θ φ p r' R V)
include h

theorem sq_lt : r ^ 2 < r' ^ 2 ∧ r' ^ 2 < R ^ 2 ∧ R ^ 2 < r₂ ^ 2 :=
  ⟨pow_lt_pow_left₀ h.lt h.core.pos.le two_ne_zero,
    pow_lt_pow_left₀ h.lt' (h.core.pos.trans h.lt).le two_ne_zero,
    pow_lt_pow_left₀ h.lt₂ (h.core.pos.trans (h.lt.trans h.lt')).le two_ne_zero⟩

/-- Off the turned region the picture rests. -/
theorem still {i : Fin L.numComponents} {s : ℝ} (hv : 2 / 3 < L.radialPlace c r' R i s ^ 2) :
    L.turnedShadow c V i s = L.shadow i s ∧
      deriv (L.turnedShadow c V i) s = deriv (L.shadow i) s := by
  have he : L.turnedShadow c V i =ᶠ[𝓝 s] L.shadow i := by
    filter_upwards [((contDiff_radialPlace L c r' R i).continuous.continuousAt.pow 2).eventually
      (lt_mem_nhds hv)] with u hu
    rw [turnedShadow, h.eq_zero i u hu.le, turnAbout_zero]
  exact ⟨he.eq_of_nhds, he.deriv_eq⟩

/-- The turned picture has the period. -/
theorem shadow_add_int (i : Fin L.numComponents) (s : ℝ) (k : ℤ) :
    L.turnedShadow c V i (s + k) = L.turnedShadow c V i s := by
  have := Function.Periodic.int_mul (f := V i) (h.periodic i) k s
  rw [mul_one] at this
  rw [turnedShadow, turnedShadow, this, L.shadow_add_int]

/-- A point in the turned region lies on a leg. -/
theorem exists_leg {i : Fin L.numComponents} {s : ℝ}
    (hv : L.radialPlace c r' R i s ^ 2 < 1) : ∃ (x : Fin m × Bool) (k : ℤ), A.comp x.1 = i ∧
      s + k ∈ A.legParams a b x ∧ r' ^ 2 < L.sqDist c (A.comp x.1) (s + k) := by
  obtain ⟨h₀, h₁, h₂⟩ := h.sq_lt
  have hD := sqDist_mem_of_radialPlace h₁ hv
  obtain ⟨j, rfl, k, hk⟩ := A.cover i s (le_of_lt (hD.2.trans h₂))
  have hout : s + k ∉ Ioo (a j) (b j) := fun h' => by
    have := (h.core.mem_iff j _ hk).2 h'
    rw [L.shadow_add_int] at this
    linarith [show L.sqDist c (A.comp j) s < r ^ 2 from this, hD.1]
  obtain ⟨e, he⟩ := exists_legParams hk hout
  exact ⟨(j, e), k, rfl, he, by simpa [sqDist, L.shadow_add_int] using hD.1⟩

variable (hS : IsSlotted α ε θ φ p)
include hS

/-- The angle is in the turn, near its end's while nothing turns, the slot when all has. -/
theorem phase {x : Fin m × Bool} {s : ℝ} (hs : s ∈ A.legParams a b x)
    (hlt : r' ^ 2 < L.sqDist c (A.comp x.1) s) :
    A.twistAngle α r' R θ φ p x s ∈ Ioo α (α + 2 * π) ∧
      (nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s) = 0 →
        |A.twistAngle α r' R θ φ p x s - θ x| < ε) ∧
      (nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s) = 1 →
        A.twistAngle α r' R θ φ p x s = φ x) := by
  have hθε := h.near x s hs hlt
  set T := nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s) with hT
  set ψ := rayAngle c α (L.shadow (A.comp x.1) s)
  set w := nestedShellWeight (L.radialPlace c r' R (A.comp x.1) s) with hwdef
  have hT01 : T ∈ Icc (0 : ℝ) 1 := nestedShellTurn_mem _ _
  have hw : w ∈ Icc (0 : ℝ) 1 := nestedShellWeight_mem _
  have hΘ : A.twistAngle α r' R θ φ p x s = ψ + (w * (θ x - ψ) + (φ x - θ x) * T) := rfl
  have hε := hS.mem x
  by_cases h0 : T = 0
  · have hb : |A.twistAngle α r' R θ φ p x s - θ x| < ε := by
      rw [hΘ, h0, show ψ + (w * (θ x - ψ) + (φ x - θ x) * 0) - θ x = (1 - w) * (ψ - θ x) by ring,
        abs_mul, abs_of_nonneg (by linarith [hw.2])]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hw.1])).trans_lt hθε
    obtain ⟨b₁, b₂⟩ := abs_lt.1 hb
    exact ⟨⟨by linarith, by linarith⟩, fun _ => hb,
      fun e => absurd (h0.symm.trans e) zero_ne_one⟩
  · rw [show w = 1 from nestedShellWeight_eq_one (nestedShellTurn_support h0).2.le, one_mul] at hΘ
    refine ⟨⟨?_, ?_⟩, fun e => absurd e h0, fun e => by rw [hΘ, e]; ring⟩ <;>
      nlinarith [hS.lt_slot x, hT01.1, hT01.2, hS.lt_angle x x, hS.pos]

/-- Two legs that meet have one angle, and one of them is between rest and its slot. -/
theorem meet {x y : Fin m × Bool} (hxy : x ≠ y) {s u : ℝ} (hs : s ∈ A.legParams a b x)
    (hu : u ∈ A.legParams a b y) (hsR : r' ^ 2 < L.sqDist c (A.comp x.1) s)
    (he : L.turnedShadow c V (A.comp x.1) s = L.turnedShadow c V (A.comp y.1) u) :
    A.twistAngle α r' R θ φ p x s = A.twistAngle α r' R θ φ p y u ∧
      (nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s) ∈ Ioo (0 : ℝ) 1 ∨
        nestedShellTurn (p y) (L.radialPlace c r' R (A.comp y.1) u) ∈ Ioo (0 : ℝ) 1) := by
  have hD := (radialPlace_eq r' R he).2
  have huR : r' ^ 2 < L.sqDist c (A.comp y.1) u := hD ▸ hsR
  obtain ⟨hxm, hx0, hx1⟩ := h.phase hS hs hsR
  obtain ⟨hym, hy0, hy1⟩ := h.phase hS hu huR
  have hpos : ∀ {z : ℝ}, r' ^ 2 < z → 0 < √z := fun hz =>
    Real.sqrt_pos.2 ((sq_nonneg r').trans_lt hz)
  rw [h.polar x s hs, h.polar y u hu] at he
  obtain ⟨-, hΘ⟩ := circlePlanePoint_inj (hpos hsR) (hpos huR) he
    (abs_sub_lt_iff.2 ⟨by linarith [hxm.2, hym.1], by linarith [hxm.1, hym.2]⟩)
  refine ⟨hΘ, ?_⟩
  by_contra! hno
  have rest : ∀ {k : ℕ} {w : ℝ}, nestedShellTurn k w ∉ Ioo (0 : ℝ) 1 →
      nestedShellTurn k w = 0 ∨ nestedShellTurn k w = 1 := fun {k w} h => by
    rcases (nestedShellTurn_mem k w).1.eq_or_lt with h0 | h0
    · exact .inl h0.symm
    · exact .inr ((nestedShellTurn_mem k w).2.antisymm (not_lt.1 fun h1 => h ⟨h0, h1⟩))
  rcases rest hno.1 with e₁ | e₁ <;> rcases rest hno.2 with e₂ | e₂
  · obtain ⟨a₁, a₂⟩ := abs_lt.1 (hx0 e₁)
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hy0 e₂)
    have : |θ x - θ y| < 2 * ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    linarith [hS.gap x y hxy]
  · linarith [(abs_lt.1 (hx0 e₁)).1, hy1 e₂, hS.lt_angle y x]
  · linarith [(abs_lt.1 (hy0 e₂)).1, hx1 e₁, hS.lt_angle x y]
  · exact hxy (hS.slot_injective ((hx1 e₁).symm.trans (hΘ.trans (hy1 e₂))))

omit hS in
/-- On the shells a leg moves in polar coordinates with the speed of its turn. -/
theorem velocity {x : Fin m × Bool} {s : ℝ} (hs : s ∈ A.legParams a b x)
    (hlt : |L.radialPlace c r' R (A.comp x.1) s| < 1 / 2) :
    ∃ ρ' : ℝ, ρ' ≠ 0 ∧ ∃ w : ℝ, w ≠ 0 ∧
      deriv (L.turnedShadow c V (A.comp x.1)) s =
        (ρ' * cos (A.twistAngle α r' R θ φ p x s) - √(L.sqDist c (A.comp x.1) s) *
            ((φ x - θ x) * (deriv (nestedShellTurn (p x)) (L.radialPlace c r' R (A.comp x.1) s) * w)) *
            sin (A.twistAngle α r' R θ φ p x s),
          ρ' * sin (A.twistAngle α r' R θ φ p x s) + √(L.sqDist c (A.comp x.1) s) *
            ((φ x - θ x) * (deriv (nestedShellTurn (p x)) (L.radialPlace c r' R (A.comp x.1) s) * w)) *
            cos (A.twistAngle α r' R θ φ p x s)) := by
  obtain ⟨h₀, h₁, h₂⟩ := h.sq_lt
  have hin := sqDist_mem_of_radialPlace h₁ (i := A.comp x.1) (s := s)
    (by rw [sq_lt_one_iff_abs_lt_one]; linarith)
  have hpos : 0 < L.sqDist c (A.comp x.1) s := (sq_nonneg r').trans_lt hin.1
  have hsp := mul_ne_zero two_ne_zero (radialSpeed_leg_ne h.core x hs)
  refine ⟨2 * L.radialSpeed c (A.comp x.1) s / (2 * √(L.sqDist c (A.comp x.1) s)),
    div_ne_zero hsp (by positivity),
    2 * L.radialSpeed c (A.comp x.1) s / ((R ^ 2 - r' ^ 2) / 2),
    div_ne_zero hsp (by linarith), ?_⟩
  have hv' : HasDerivAt (L.radialPlace c r' R (A.comp x.1))
      (2 * L.radialSpeed c (A.comp x.1) s / ((R ^ 2 - r' ^ 2) / 2)) s :=
    ((L.hasDerivAt_sqDist_self c _ s).sub_const _).div_const _
  have hΘd : HasDerivAt (A.twistAngle α r' R θ φ p x) ((φ x - θ x) *
      (deriv (nestedShellTurn (p x)) (L.radialPlace c r' R (A.comp x.1) s) *
        (2 * L.radialSpeed c (A.comp x.1) s / ((R ^ 2 - r' ^ 2) / 2)))) s := by
    refine ((((contDiff_nestedShellTurn _).differentiable (by simp) _).hasDerivAt.comp s
      hv').const_mul (φ x - θ x) |>.const_add (θ x)).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_radialPlace L c r' R _).continuous.continuousAt.abs.eventually
      (gt_mem_nhds hlt)] with u hu
    simp only [twistAngle, nestedShellWeight_eq_one hu.le, Function.comp_apply]
    ring
  exact ((hasDerivAt_circlePlanePoint ((L.hasDerivAt_sqDist_self c _ s).sqrt hpos.ne')
    hΘd).congr_of_eventuallyEq (eventually_of_mem
      (legParams_mem_nhds h.core x hs (h₀.trans hin.1) (hin.2.trans h₂))
      fun u hu => h.polar x u hu)).deriv

/-- Where two legs meet they cross. -/
theorem cross_ne_zero {x y : Fin m × Bool} (hxy : x ≠ y) {s u : ℝ} (hs : s ∈ A.legParams a b x)
    (hu : u ∈ A.legParams a b y) (hsR : r' ^ 2 < L.sqDist c (A.comp x.1) s)
    (he : L.turnedShadow c V (A.comp x.1) s = L.turnedShadow c V (A.comp y.1) u) :
    planeCross (deriv (L.turnedShadow c V (A.comp x.1)) s)
      (deriv (L.turnedShadow c V (A.comp y.1)) u) ≠ 0 := by
  obtain ⟨hvv, hD⟩ := radialPlace_eq r' R he
  obtain ⟨hΘ, hmid⟩ := h.meet hS hxy hs hu hsR he
  obtain ⟨hlt, hrest⟩ : |L.radialPlace c r' R (A.comp x.1) s| < 1 / 2 ∧
      ((nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s) ∈ Ioo (0 : ℝ) 1 ∧
          deriv (nestedShellTurn (p y)) (L.radialPlace c r' R (A.comp y.1) u) = 0) ∨
        (nestedShellTurn (p y) (L.radialPlace c r' R (A.comp y.1) u) ∈ Ioo (0 : ℝ) 1 ∧
          deriv (nestedShellTurn (p x)) (L.radialPlace c r' R (A.comp x.1) s) = 0)) := by
    rw [← hvv] at hmid ⊢
    rcases hmid with hm | hm
    · exact ⟨(nestedShellTurn_support hm.1.ne').2, .inl ⟨hm, deriv_nestedShellTurn_eq_zero
        (nestedShellTurn_cases (hS.injective.ne hxy) hm)⟩⟩
    · exact ⟨(nestedShellTurn_support hm.1.ne').2, .inr ⟨hm, deriv_nestedShellTurn_eq_zero
        (nestedShellTurn_cases (hS.injective.ne (Ne.symm hxy)) hm)⟩⟩
  obtain ⟨ρ₁, hρ₁, w₁, hw₁, d₁⟩ := h.velocity hs hlt
  obtain ⟨ρ₂, hρ₂, w₂, hw₂, d₂⟩ := h.velocity hu (hvv ▸ hlt)
  rw [d₁, d₂, ← hD, ← hΘ, planeCross_radial]
  have hR0 : √(L.sqDist c (A.comp x.1) s) ≠ 0 :=
    (Real.sqrt_pos.2 ((sq_nonneg r').trans_lt hsR)).ne'
  have hφne : ∀ z, φ z - θ z ≠ 0 := fun z => by linarith [hS.lt_angle z z, hS.pos]
  rcases hrest with ⟨hm, h0⟩ | ⟨hm, h0⟩ <;> rw [h0] <;>
    simp only [zero_mul, mul_zero, sub_zero, zero_sub, mul_neg, neg_ne_zero] <;>
    refine mul_ne_zero hR0 (mul_ne_zero ?_ (mul_ne_zero (hφne _)
      (mul_ne_zero (deriv_nestedShellTurn_ne_zero hm) ?_)))
  exacts [hρ₂, hw₁, hρ₁, hw₂]

/-- Two legs meet only if their order changes, the one at work having the earlier slot. -/
theorem order {x y : Fin m × Bool} (hxy : x ≠ y) {s u : ℝ} (hs : s ∈ A.legParams a b x)
    (hu : u ∈ A.legParams a b y) (hsR : r' ^ 2 < L.sqDist c (A.comp x.1) s)
    (he : L.turnedShadow c V (A.comp x.1) s = L.turnedShadow c V (A.comp y.1) u)
    (hT : nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s) ∈ Ioo (0 : ℝ) 1) :
    θ y < θ x ∧ φ x < φ y := by
  obtain ⟨hvv, hD⟩ := radialPlace_eq r' R he
  obtain ⟨hΘ, -⟩ := h.meet hS hxy hs hu hsR he
  obtain ⟨-, -, hy1⟩ := h.phase hS hu (hD ▸ hsR)
  have hb : nestedShellWeight (L.radialPlace c r' R (A.comp x.1) s) = 1 :=
    nestedShellWeight_eq_one (nestedShellTurn_support hT.1.ne').2.le
  have hx : A.twistAngle α r' R θ φ p x s =
      θ x + (φ x - θ x) * nestedShellTurn (p x) (L.radialPlace c r' R (A.comp x.1) s) := by
    simp only [twistAngle, hb]
    ring
  have hxlt : φ x < A.twistAngle α r' R θ φ p x s ∧ A.twistAngle α r' R θ φ p x s < θ x := by
    have := hS.lt_angle x x
    have := hS.pos
    constructor <;> rw [hx] <;> nlinarith [hT.1, hT.2]
  rcases lt_or_gt_of_ne (hS.injective.ne hxy) with hlt | hlt
  · have hy : nestedShellTurn (p y) (L.radialPlace c r' R (A.comp y.1) u) = 0 := by
      by_contra hne
      exact hT.2.ne (nestedShellTurn_eq_one_of_later hlt (hvv ▸ hne))
    have hy' : A.twistAngle α r' R θ φ p y u = θ y := by
      rw [twistAngle, hy, ← hvv, hb]
      ring
    exact ⟨by linarith [hxlt.2], (hS.lt_iff x y).2 hlt⟩
  · have hy : nestedShellTurn (p y) (L.radialPlace c r' R (A.comp y.1) u) = 1 :=
      hvv ▸ nestedShellTurn_eq_one_of_later hlt hT.1.ne'
    linarith [hy1 hy, (hS.lt_iff y x).2 hlt, hxlt.1]

/-- **The turned legs are in general position**: double points are transversal. -/
theorem transverse (hL : L.IsGeneric) (z w : Fin L.numComponents × ℝ) (hne : ¬ SameParam z w)
    (he : L.turnedShadow c V z.1 z.2 = L.turnedShadow c V w.1 w.2) :
    planeCross (deriv (L.turnedShadow c V z.1) z.2) (deriv (L.turnedShadow c V w.1) w.2) ≠ 0 := by
  obtain ⟨i, s⟩ := z
  obtain ⟨j, u⟩ := w
  dsimp only at he ⊢
  obtain ⟨hvv, hD⟩ := radialPlace_eq r' R he
  by_cases hv : 2 / 3 < L.radialPlace c r' R i s ^ 2
  · obtain ⟨e₁, d₁⟩ := h.still hv
    obtain ⟨e₂, d₂⟩ := h.still (hvv ▸ hv)
    rw [d₁, d₂]
    exact planeCross_ne_zero_of_isGeneric hL hne (by rw [← e₁, ← e₂, he])
  obtain ⟨x, k, rfl, hx, hxR⟩ := h.exists_leg (i := i) (s := s) (by linarith [not_lt.1 hv])
  obtain ⟨y, l, rfl, hy, -⟩ := h.exists_leg (i := j) (s := u) (by linarith [hvv ▸ not_lt.1 hv])
  rw [← h.shadow_add_int _ s k, ← h.shadow_add_int _ u l] at he
  have hder : ∀ i s (k : ℤ),
      deriv (L.turnedShadow c V i) s = deriv (L.turnedShadow c V i) (s + k) := fun i s k => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · s) (funext fun w => (h.shadow_add_int i w k).symm)
  rw [hder _ s k, hder _ u l]
  refine h.cross_ne_zero hS (fun hxy => hne ?_) hx hy hxR he
  subst hxy
  exact sameParam_of_sqDist_eq h.core hx hy (radialPlace_eq r' R he).2

/-- **The turned legs are in general position**: no point is triple. -/
theorem sameParam_or (hL : L.IsGeneric) (z w o : Fin L.numComponents × ℝ)
    (hw : L.turnedShadow c V z.1 z.2 = L.turnedShadow c V w.1 w.2)
    (ho : L.turnedShadow c V z.1 z.2 = L.turnedShadow c V o.1 o.2) :
    SameParam z w ∨ SameParam z o ∨ SameParam w o := by
  obtain ⟨i, s⟩ := z
  obtain ⟨j, u⟩ := w
  obtain ⟨l, t⟩ := o
  dsimp only at hw ho ⊢
  by_cases hv : 2 / 3 < L.radialPlace c r' R i s ^ 2
  · have e₁ := (h.still hv).1
    have e₂ := (h.still ((radialPlace_eq r' R hw).1 ▸ hv)).1
    have e₃ := (h.still ((radialPlace_eq r' R ho).1 ▸ hv)).1
    exact hL.sameParam_or (p := (i, s)) (q := (j, u)) (r := (l, t))
      (by rw [← e₁, ← e₂, hw]) (by rw [← e₁, ← e₃, ho])
  have hv' : L.radialPlace c r' R i s ^ 2 < 1 := by linarith [not_lt.1 hv]
  obtain ⟨x, k₁, rfl, hx, hxR⟩ := h.exists_leg hv'
  obtain ⟨y, k₂, rfl, hy, hyR⟩ := h.exists_leg ((radialPlace_eq r' R hw).1 ▸ hv')
  obtain ⟨z, k₃, rfl, hz, -⟩ := h.exists_leg ((radialPlace_eq r' R ho).1 ▸ hv')
  rw [← h.shadow_add_int _ s k₁, ← h.shadow_add_int _ u k₂] at hw
  rw [← h.shadow_add_int _ s k₁, ← h.shadow_add_int _ t k₃] at ho
  by_cases hxy : x = y
  · subst hxy
    exact .inl (sameParam_of_sqDist_eq h.core hx hy (radialPlace_eq r' R hw).2)
  by_cases hxz : x = z
  · subst hxz
    exact .inr (.inl (sameParam_of_sqDist_eq h.core hx hz (radialPlace_eq r' R ho).2))
  by_cases hyz : y = z
  · subst hyz
    exact .inr (.inr (sameParam_of_sqDist_eq h.core hy hz
      (radialPlace_eq r' R (hw.symm.trans ho)).2))
  -- of three different legs two would be at work
  obtain ⟨-, m₁⟩ := h.meet hS hxy hx hy hxR hw
  obtain ⟨-, m₂⟩ := h.meet hS hxz hx hz hxR ho
  obtain ⟨-, m₃⟩ := h.meet hS hyz hy hz hyR (hw.symm.trans ho)
  rw [← (radialPlace_eq r' R hw).1] at m₁ m₃
  rw [← (radialPlace_eq r' R ho).1] at m₂ m₃
  have clash : ∀ {e f : Fin m × Bool} {w : ℝ}, e ≠ f → nestedShellTurn (p e) w ∈ Ioo 0 1 →
      nestedShellTurn (p f) w ∈ Ioo 0 1 → False := fun {e f w} hef he hf => by
    rcases nestedShellTurn_cases (hS.injective.ne hef) he with e | e <;> rw [e] at hf
    exacts [hf.1.false, hf.2.false]
  rcases m₁ with h₁ | h₁
  · rcases m₃ with h₃ | h₃
    exacts [(clash hxy h₁ h₃).elim, (clash hxz h₁ h₃).elim]
  · rcases m₂ with h₂ | h₂
    exacts [(clash hxy h₂ h₁).elim, (clash hyz h₁ h₂).elim]

/-- **A turn of the legs is a twist**, in which legs meet only if their order changes. -/
theorem isTwist (hL : L.IsGeneric) :
    ∃ r₁, A.IsTwist a b r r₁ R p V φ ∧
      ∀ x y, x ≠ y → ∀ s ∈ A.legParams a b x, ∀ u ∈ A.legParams a b y,
        L.turnedShadow c V (A.comp x.1) s = L.turnedShadow c V (A.comp y.1) u →
          (θ x < θ y ↔ φ y < φ x) := by
  obtain ⟨h₀, h₁, h₂⟩ := h.sq_lt
  have hr := h.core.pos
  have hR : 0 < R := hr.trans (h.lt.trans h.lt')
  refine ⟨√((r' ^ 2 + R ^ 2) / 2), ⟨?_, ?_, h.lt₂, h.contDiff, h.periodic,
    fun i s hs => h.eq_zero i s ?_, h.transverse hS hL, h.sameParam_or hS hL, fun x s hs hD => ?_,
    hS.span, hS.lt_iff⟩, fun x y hxy s hs u hu he => ?_⟩
  · rw [Real.lt_sqrt hr.le]; linarith
  · rw [Real.sqrt_lt' hR]; linarith
  · by_contra hle
    have := sqDist_mem_of_radialPlace h₁ (c := c) (i := i) (s := s) (by linarith [not_le.1 hle])
    exact hs ⟨h₀.trans this.1, this.2⟩
  · rw [Real.sq_sqrt (by positivity)] at hD
    have hv : L.radialPlace c r' R (A.comp x.1) s = 0 := by simp [radialPlace, hD]
    rw [h.polar x s hs, hD,
      (h.phase hS hs (by rw [hD]; linarith)).2.2 (by rw [hv, nestedShellTurn_zero])]
  · by_cases hv : 2 / 3 < L.radialPlace c r' R (A.comp x.1) s ^ 2
    · have e₁ := (h.still hv).1
      have e₂ := (h.still ((radialPlace_eq r' R he).1 ▸ hv)).1
      obtain ⟨hj, hsu⟩ := h.core.simple x.1 y.1 s (legParams_subset h.core x hs).1 u
        (legParams_subset h.core y hu).1 (by rw [← e₁, ← e₂, he]) (legParams_subset h.core x hs).2
      obtain ⟨j, e⟩ := x
      obtain ⟨j', e'⟩ := y
      obtain rfl : j = j' := hj
      obtain rfl : s = u := hsu
      obtain rfl : e = e' := leg_eq_of_mem h.core hs hu
      exact absurd rfl hxy
    have hxR := (sqDist_mem_of_radialPlace h₁ (c := c) (i := A.comp x.1) (s := s)
      (by linarith [not_lt.1 hv])).1
    rcases (h.meet hS hxy hs hu hxR he).2 with hm | hm
    · obtain ⟨e₁, e₂⟩ := h.order hS hxy hs hu hxR he hm
      exact iff_of_false e₁.not_gt e₂.not_gt
    · obtain ⟨e₁, e₂⟩ := h.order hS (Ne.symm hxy) hu hs
        ((radialPlace_eq r' R he).2 ▸ hxR) he.symm hm
      exact iff_of_true e₁ e₂

end IsLegTurn

/-- **Descending arcs with a core have a twist of their legs** to slots in any order, in general
position, in which two legs meet only if their order changes. -/
theorem exists_isTwist_swapped (hL : L.IsGeneric) (A : L.DescendingArcs c r₂ m)
    (hC : A.IsCore r a b) {p : Fin m × Bool → ℕ} (hp : Function.Injective p)
    {θ : Fin m × Bool → ℝ}
    (hθ : ∀ x, circlePlanePoint c r₂ (θ x) = L.shadow (A.comp x.1) (A.endParam x))
    (hspan : ∀ x y, θ y < θ x + 2 * π) :
    ∃ (r₁ R : ℝ) (V : Fin L.numComponents → ℝ → ℝ) (φ : Fin m × Bool → ℝ),
      A.IsTwist a b r r₁ R p V φ ∧
      ∀ x y, x ≠ y → ∀ s ∈ A.legParams a b x, ∀ u ∈ A.legParams a b y,
        L.turnedShadow c V (A.comp x.1) s = L.turnedShadow c V (A.comp y.1) u →
          (θ x < θ y ↔ φ y < φ x) := by
  obtain ⟨α, hθmem⟩ : ∃ α, ∀ x, θ x ∈ Ioo α (α + 2 * π) := by
    rcases isEmpty_or_nonempty (Fin m × Bool) with h | h
    · exact ⟨0, fun x => isEmptyElim x⟩
    obtain ⟨x₀, h₀⟩ := Finite.exists_min θ
    obtain ⟨x₁, h₁⟩ := Finite.exists_max θ
    refine ⟨(θ x₁ - 2 * π + θ x₀) / 2, fun x => ⟨?_, ?_⟩⟩ <;>
      linarith [h₀ x, h₁ x, hspan x₀ x₁]
  have hθinj : Function.Injective θ := by
    intro x y hxy
    obtain ⟨hj, hs⟩ := A.rim_injective _ _ _ (A.endParam_mem x) _ (A.endParam_mem y)
      (by rw [← hθ x, ← hθ y, hxy])
    obtain ⟨j, e⟩ := x
    obtain ⟨j', e'⟩ := y
    obtain rfl : j = j' := hj
    exact Prod.ext rfl (leg_eq_of_mem hC (endParam_mem_leg hC (j, e)).1
      (hs ▸ (endParam_mem_leg hC (j, e')).1))
  obtain ⟨ε, φ, hS⟩ := exists_isSlotted hθmem hθinj hp
  obtain ⟨r', R, V, h⟩ := exists_isLegTurn hC hS.pos
    (fun x => hθ x ▸ rayAngle_circlePlanePoint A.radius_pos (hθmem x)) φ p
  obtain ⟨r₁, h₁, h₂⟩ := h.isTwist hS hL
  exact ⟨r₁, R, V, φ, h₁, h₂⟩

/-- **Descending arcs with a core have a twist of their legs** to slots in any order, in general
position. -/
theorem exists_isTwist (hL : L.IsGeneric) (A : L.DescendingArcs c r₂ m) (hC : A.IsCore r a b)
    {p : Fin m × Bool → ℕ} (hp : Function.Injective p) :
    ∃ (r₁ R : ℝ) (V : Fin L.numComponents → ℝ → ℝ) (φ : Fin m × Bool → ℝ),
      A.IsTwist a b r r₁ R p V φ := by
  set θ : Fin m × Bool → ℝ :=
    fun x => rayAngle c 0 (L.shadow (A.comp x.1) (A.endParam x)) with hθdef
  have hθ : ∀ x, circlePlanePoint c r₂ (θ x) = L.shadow (A.comp x.1) (A.endParam x) := fun x => by
    have h := circlePlanePoint_rayAngle c 0 (L.shadow (A.comp x.1) (A.endParam x))
    rwa [show _ + _ = r₂ ^ 2 from (endParam_mem_leg hC x).2, Real.sqrt_sq A.radius_pos.le] at h
  obtain ⟨r₁, R, V, φ, h, -⟩ := exists_isTwist_swapped hL A hC hp hθ fun x y => by
    have hmem : ∀ z, θ z ∈ Ioc (0 : ℝ) (2 * π) := fun z => by
      simp only [hθdef, rayAngle, mem_Ioc, zero_add]
      have h₁ := Complex.neg_pi_lt_arg (rayTurn c 0 (L.shadow (A.comp z.1) (A.endParam z)))
      have h₂ := Complex.arg_le_pi (rayTurn c 0 (L.shadow (A.comp z.1) (A.endParam z)))
      constructor <;> linarith
    linarith [(hmem x).1, (hmem y).2]
  exact ⟨r₁, R, V, φ, h⟩

end Canon.Link.DescendingArcs

end

/-
Two least placed patterns are equal or apart.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Chart
import Canon.Bridge.Proofs.SmithConjecture.Engine.Coorientation
import Canon.Bridge.Proofs.SmithConjecture.Engine.Separation

/-!
# The touching lemma

Suppose that two placed patterns without a common place that cross can be exchanged for one that
is lighter or, by at least the saving at one crossing, shorter. Then two least placed patterns do
not cross and are equal or have no common place: pushing one of them off the other along a
coorientation costs only a square of the distance, while a crossing would save a linear amount,
so at each common point the angles are ordered and therefore, their sums being equal, the same.

## Main definitions

* `SmithConjecture.Engine.NoCommonPlace`, `SmithConjecture.Engine.Crosses`: two placed patterns.
* `SmithConjecture.Engine.HasExchange`: the exchange property of a class.
* `SmithConjecture.Engine.IsSamePlaced`: equal placed patterns, up to numbering.

## Main results

* `SmithConjecture.Engine.same_or_disjoint_of_not_crosses`: critical patterns of which the pushed
  one does not cross the other are equal or apart.
* `SmithConjecture.Engine.IsLeastPlaced.same_or_disjoint`: least placed patterns are equal or
  apart.
-/

open Finset Filter Topology

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- No point of one placed pattern lies where a point of the other does. -/
def NoCommonPlace (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) : Prop :=
  ∀ x ∈ P.pts, ∀ z ∈ Q.pts, x.1 = z.1 → t x ≠ s z

/-- The arc of the first pattern at `x` crosses that of the second at `z` at the point `q`. -/
def Crosses (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (F : Finset V) (x z : Finset V × ℤ) (q : V → ℝ) : Prop :=
  P.IsIncidence F x ∧ Q.IsIncidence F z ∧
    IsCrossing F (location x.1 (t x)) (location (P.partner F x).1 (t (P.partner F x)))
      (location z.1 (s z)) (location (Q.partner F z).1 (s (Q.partner F z))) q

/-- The saving at a crossing of two placed patterns. -/
def arcSaving (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (F : Finset V) (x z : Finset V × ℤ) (q : V → ℝ) : ℝ :=
  saving F (location x.1 (t x)) (location (P.partner F x).1 (t (P.partner F x)))
    (location z.1 (s z)) (location (Q.partner F z).1 (s (Q.partner F z))) q

/-- Exchange: of two members of least weight that cross without a common place, both with arcs at
distance at least `d`, one can make a member of smaller weight, or of no greater weight and of an
energy that lies below the greater of the two by at least `d` times the saving at one crossing. -/
def HasExchange (C : K.Pattern → Prop) : Prop :=
  ∀ P t Q s, C P → C Q → (∀ R, C R → P.weight ≤ R.weight) → (∀ R, C R → Q.weight ≤ R.weight) →
    IsPlacing P t → IsPlacing Q s → NoCommonPlace P t Q s →
    ∀ d, 0 < d → d ≤ 1 → IsSeparated P t d → IsSeparated Q s d →
    (∃ F x z q, Crosses P t Q s F x z q) →
      ∃ R, C R ∧ (R.weight < P.weight ∨ ∃ r F x z q, IsPlacing R r ∧ R.weight ≤ P.weight ∧
        Crosses P t Q s F x z q ∧
          energy R r + d * arcSaving P t Q s F x z q ≤ max (energy P t) (energy Q s))

/-- Two placed patterns that are equal up to numbering. -/
def IsSamePlaced (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) : Prop :=
  ∃ φ : Finset V × ℤ → Finset V × ℤ, Set.BijOn φ P.pts Q.pts ∧
    (∀ x ∈ P.pts, (φ x).1 = x.1 ∧ s (φ x) = t x) ∧
    ∀ F x, P.IsIncidence F x → φ (P.partner F x) = Q.partner F (φ x)

/-- The direction of a side. -/
def sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- A sign is one or minus one. -/
theorem sign_eq_or (a : ZMod 2) : sign a = 1 ∨ sign a = -1 := by
  unfold sign
  split_ifs <;> simp

variable {P Q : K.Pattern} {t s : Finset V × ℤ → ℝ} {F : Finset V} {x z : Finset V × ℤ}

open Classical in
/-- The push of the second pattern off the first along a coorientation. -/
def push (P : K.Pattern) (t s : Finset V × ℤ → ℝ) (ψ : Finset V × ℤ → ZMod 2)
    (z : Finset V × ℤ) : ℝ :=
  if h : ∃ x ∈ P.pts, x.1 = z.1 ∧ t x = s z then sign (ψ h.choose) else 0

/-- The push at a common place. -/
theorem push_eq (ht : IsPlacing P t) (ψ : Finset V × ℤ → ZMod 2) (hx : x ∈ P.pts)
    (he : x.1 = z.1) (hts : t x = s z) : push P t s ψ z = sign (ψ x) := by
  have h : ∃ x ∈ P.pts, x.1 = z.1 ∧ t x = s z := ⟨x, hx, he, hts⟩
  rw [push, dif_pos h]
  obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
  rw [ht.eq_of_eq h₁ hx (h₂.trans he.symm) (h₃.trans hts.symm)]

/-- The pushed pattern meets the other nowhere. -/
theorem eventually_noCommonPlace (ht : IsPlacing P t) (ψ : Finset V × ℤ → ZMod 2) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), NoCommonPlace P t Q fun z => s z + η * push P t s ψ z := by
  unfold NoCommonPlace
  simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
  intro x hx z _ he
  by_cases hts : t x = s z
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [push_eq ht ψ hx he hts]
    rcases sign_eq_or (ψ x) with h | h <;> rw [h] <;> intro e <;> linarith
  · have hlim : Tendsto (fun η : ℝ => s z + η * push P t s ψ z) (𝓝[>] 0) (𝓝 (s z)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    exact (hlim.eventually_ne (Ne.symm hts)).mono fun η => Ne.symm

/-- The arcs from a common place to a common place are pushed apart. -/
theorem eventually_not_crosses_of_same (hR : HasNoReturn P) (ht : IsPlacing P t)
    {ψ : Finset V × ℤ → ZMod 2} (hψ : ∀ F x, P.IsIncidence F x →
      ψ x + ψ (P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1)
    (hs : IsPlacing Q s) (hx : P.IsIncidence F x) (hz : Q.IsIncidence F z) (he : x.1 = z.1)
    (hts : t x = s z) (he' : (P.partner F x).1 = (Q.partner F z).1)
    (hts' : t (P.partner F x) = s (Q.partner F z)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q,
      ¬ Crosses P t Q (fun w => s w + η * push P t s ψ w) F x z q := by
  have hF := card_of_mem_triangles hx.1
  have hrel := hψ F x hx
  have c₁ := push_eq (s := s) ht ψ hx.2.1 he hts
  have c₂ := push_eq (s := s) ht ψ hx.partner.2.1 he' hts'
  set e := x.1
  set f := (P.partner F x).1
  have hfe : f ≠ e := hR.partner_fst_ne hx
  -- the other end moves the same way exactly if the sides ascend
  have hup : Ascends F e f → ψ (P.partner F x) = ψ x := fun h => by
    rw [Ascends] at h
    rw [h] at hrel
    exact ((by decide : ∀ a b : ZMod 2, a + b = 1 + 1 → b = a)) _ _ hrel
  have hdown : ¬ Ascends F e f → ψ (P.partner F x) ≠ ψ x := fun h => by
    rw [Ascends] at h
    exact (by decide : ∀ a b k : ZMod 2, a + b = k + 1 → k ≠ 1 → b ≠ a) _ _ _ hrel h
  filter_upwards [hs.eventually_add (push P t s ψ), self_mem_nhdsWithin] with η hη (hpos : 0 < η)
  rintro q ⟨-, -, hq⟩
  have hzp := hη.pos z hz.2.1
  have hzl := hη.lt_one z hz.2.1
  have hzp' := hη.pos _ hz.partner.2.1
  have hzl' := hη.lt_one _ hz.partner.2.1
  rw [← he, ← he'] at hq
  simp only [c₁, c₂, ← hts, ← hts'] at hq hzp hzl hzp' hzl'
  have hsub := hx.partner.2.2
  have hf2 := P.card_fst hx.partner.2.1
  have he2 := P.card_fst hx.2.1
  have a₀ := ht.pos x hx.2.1
  have a₁ := ht.lt_one x hx.2.1
  have b₀ := ht.pos _ hx.partner.2.1
  have b₁ := ht.lt_one _ hx.partner.2.1
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (ψ x) with h | h
  · have e₁ : sign (ψ x) = 1 := by simp [sign, h]
    rw [e₁] at hq hzl
    refine not_isCrossing_of_parallel hF hx.2.2 he2 hsub hf2 hfe a₀ hzl b₀ b₁ hzp' hzl'
      (by linarith) (fun hA => ?_) (fun hA => ?_) hq
    · simp [sign, hup hA, h]
      linarith
    · simp [sign, ((h01 _).resolve_left (h ▸ hdown hA) : ψ (P.partner F x) = 1)]
      linarith
  · have e₁ : sign (ψ x) = -1 := by simp [sign, h]
    rw [e₁] at hq hzp
    have hsym : ∀ {X X' Z Z' : V → ℝ}, IsCrossing F X X' Z Z' q → IsCrossing F Z Z' X X' q :=
      fun h => ⟨h.mem_snd, h.mem_fst⟩
    refine not_isCrossing_of_parallel hF hx.2.2 he2 hsub hf2 hfe hzp a₁ hzp' hzl' b₀ b₁
      (by linarith) (fun hA => ?_) (fun hA => ?_) (hsym hq)
    · simp [sign, hup hA, h]
      linarith
    · simp [sign, ((h01 _).resolve_right (h ▸ hdown hA) : ψ (P.partner F x) = 0)]
      linarith

/-- Every crossing with the pushed pattern saves more than any square of the push. -/
theorem eventually_lt_saving (hR : HasNoReturn P) (hR' : HasNoReturn Q) (ht : IsPlacing P t)
    (hs : IsPlacing Q s) {ψ : Finset V × ℤ → ZMod 2} (hψ : ∀ F x, P.IsIncidence F x →
      ψ x + ψ (P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1) (C : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ F x z q, Crosses P t Q (fun w => s w + η * push P t s ψ w) F x z q →
      η ^ 2 * C < arcSaving P t Q (fun w => s w + η * push P t s ψ w) F x z q := by
  have key : ∀ p ∈ P.incidences, ∀ w ∈ Q.incidences, ∀ᶠ η in 𝓝[>] (0 : ℝ), w.1 = p.1 → ∀ q,
      Crosses P t Q (fun v => s v + η * push P t s ψ v) p.1 p.2 w.2 q →
        η ^ 2 * C < arcSaving P t Q (fun v => s v + η * push P t s ψ v) p.1 p.2 w.2 q := by
    intro p hp w hw
    by_cases hwp : w.1 = p.1
    swap
    · exact .of_forall fun η h => absurd h hwp
    obtain ⟨F, x⟩ := p
    obtain ⟨G, z⟩ := w
    obtain rfl : G = F := hwp
    have hx := Pattern.mem_incidences.1 hp
    have hz := Pattern.mem_incidences.1 hw
    by_cases h₁ : SamePlace x.1 (t x) z.1 (s z) ∧
        SamePlace (P.partner G x).1 (t (P.partner G x)) (Q.partner G z).1 (s (Q.partner G z))
    · exact (eventually_not_crosses_of_same hR ht hψ hs hx hz h₁.1.1 h₁.1.2 h₁.2.1 h₁.2.2).mono
        fun η h _ q hq => absurd hq (h q)
    by_cases h₂ : SamePlace x.1 (t x) (Q.partner G z).1 (s (Q.partner G z)) ∧
        SamePlace (P.partner G x).1 (t (P.partner G x)) z.1 (s z)
    · refine (eventually_not_crosses_of_same hR ht hψ hs hx hz.partner h₂.1.1 h₂.1.2
        (by rw [hz.partner_partner]; exact h₂.2.1) (by rw [hz.partner_partner]; exact h₂.2.2)).mono
        fun η h _ q hq => absurd ⟨hx, hz.partner, ?_⟩ (h q)
      rw [hz.partner_partner]
      exact hq.2.2.swap_snd
    have lim : ∀ v, Tendsto (fun η : ℝ => s v + η * push P t s ψ v) (𝓝[>] 0) (𝓝 (s v)) := fun v =>
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have shift : ∀ {a b : Finset V × ℤ}, a ∈ P.pts → SamePlace a.1 (t a) b.1 (s b) →
        ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |s b + η * push P t s ψ b - t a| := by
      intro a b ha h
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      rw [push_eq ht ψ ha h.1 h.2, h.2, add_sub_cancel_left, abs_mul, abs_of_pos hη]
      rcases sign_eq_or (ψ a) with e | e <;> simp [e]
    obtain ⟨c, hc, hev⟩ := eventually_saving_bound (card_of_mem_triangles hx.1)
      ⟨hx.2.2, P.card_fst hx.2.1, ht.pos x hx.2.1, ht.lt_one x hx.2.1⟩
      ⟨hx.partner.2.2, P.card_fst hx.partner.2.1, ht.pos _ hx.partner.2.1,
        ht.lt_one _ hx.partner.2.1⟩ (hR.partner_fst_ne hx)
      ⟨hz.2.2, Q.card_fst hz.2.1, hs.pos z hz.2.1, hs.lt_one z hz.2.1⟩
      ⟨hz.partner.2.2, Q.card_fst hz.partner.2.1, hs.pos _ hz.partner.2.1,
        hs.lt_one _ hz.partner.2.1⟩ (hR'.partner_fst_ne hz) (lim z) (lim _) ⟨h₁, h₂⟩
      (shift hx.2.1) (shift hx.partner.2.1) (shift hx.2.1) (shift hx.partner.2.1)
    have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * C < c :=
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun η : ℝ => η * C) (𝓝[>] 0) (𝓝 0)).eventually_lt_const hc
    filter_upwards [hev, hsmall, self_mem_nhdsWithin] with η h hC (hη : 0 < η) _ q hq
    exact lt_of_lt_of_le (by nlinarith) (h q hq.2.2)
  simp only [← Filter.eventually_all_finset] at key
  filter_upwards [key] with η h F x z q hq
  exact h (F, x) (Pattern.mem_incidences.2 hq.1) (F, z) (Pattern.mem_incidences.2 hq.2.1) rfl q hq

variable {C : K.Pattern → Prop}

/-- **The pushed pattern does not cross.** -/
theorem IsLeastPlaced.eventually_not_crosses (hX : HasExchange C) (hP : IsLeastPlaced C P t)
    (hQ : IsLeastPlaced C Q s) (hR : HasNoReturn P) (hR' : HasNoReturn Q)
    {ψ : Finset V × ℤ → ZMod 2} (hψ : ∀ F x, P.IsIncidence F x →
      ψ x + ψ (P.partner F x) = descent F x.1 + descent F (P.partner F x).1 + 1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ F x z q,
      ¬ Crosses P t Q (fun w => s w + η * push P t s ψ w) F x z q := by
  have hw : P.weight = Q.weight := le_antisymm (hP.weight_le Q hQ.mem) (hQ.weight_le P hP.mem)
  have hm : energy Q s = energy P t :=
    le_antisymm (hQ.energy_le P t hP.mem hP.placing hw) (hP.energy_le Q s hQ.mem hQ.placing hw.symm)
  obtain ⟨B, hB⟩ := energy_add_le hR' hQ.placing.weak (push P t s ψ)
  obtain ⟨d₁, hd₁, hd₁', hsep₁⟩ := exists_isSeparated hR hP.placing fun _ => 0
  obtain ⟨d₂, hd₂, -, hsep₂⟩ := exists_isSeparated hR' hQ.placing (push P t s ψ)
  have hd : 0 < min d₁ d₂ := lt_min hd₁ hd₂
  filter_upwards [hQ.placing.eventually_add (push P t s ψ),
    eventually_noCommonPlace (Q := Q) (s := s) hP.placing ψ,
    nhdsWithin_le_nhds hB,
    eventually_lt_saving hR hR' hP.placing hQ.placing hψ (max B 0 / min d₁ d₂),
    nhdsWithin_le_nhds hsep₁, nhdsWithin_le_nhds hsep₂,
    self_mem_nhdsWithin] with η hpl hno hen hsave hs₁ hs₂ (hη : 0 < η) F x z q hq
  obtain ⟨R, hRC, h⟩ := hX P t Q _ hP.mem hQ.mem hP.weight_le hQ.weight_le hP.placing hpl hno
    (min d₁ d₂) hd ((min_le_left _ _).trans hd₁')
    (fun F x z hx hz h h' a ha b hb => (min_le_left _ _).trans
      (by simpa using hs₁ F x z hx hz h h' a ha b hb))
    (fun F x z hx hz h h' a ha b hb => (min_le_right _ _).trans (hs₂ F x z hx hz h h' a ha b hb))
    ⟨F, x, z, q, hq⟩
  rcases h with h | ⟨r, F', x', z', q', hr, hwle, hq', hle⟩
  · exact h.not_ge (hP.weight_le R hRC)
  have hzero : ∑ p ∈ Q.pts, push P t s ψ p * gradient Q s p = 0 := Finset.sum_eq_zero fun p hp =>
    mul_eq_zero_of_right _ (hQ.gradient_eq_zero hR' hp)
  rw [hzero, mul_zero, add_zero, hm] at hen
  have hmax : max (energy P t) (energy Q fun w => s w + η * push P t s ψ w) ≤
      energy P t + η ^ 2 * max B 0 := max_le (le_add_of_nonneg_right (by positivity))
    (hen.trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg η)) _))
  have hlow := hP.energy_le R r hRC hr (le_antisymm hwle (hP.weight_le R hRC))
  have := mul_lt_mul_of_pos_left (hsave F' x' z' q' hq') hd
  rw [mul_div_assoc', mul_div_cancel₀ _ hd.ne'] at this
  linarith

/-- At a common place every triangle has a common far place. -/
theorem partner_eq_of_common (ht : IsPlacing P t) (hs : IsPlacing Q s) (hR : HasNoReturn P)
    (hR' : HasNoReturn Q) (hgP : ∀ w ∈ P.pts, gradient P t w = 0)
    (hgQ : ∀ w ∈ Q.pts, gradient Q s w = 0) {ψ : Finset V × ℤ → ZMod 2}
    (hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ F x z q,
      ¬ Crosses P t Q (fun w => s w + η * push P t s ψ w) F x z q)
    (hx : P.IsIncidence F x) (hz : z ∈ Q.pts) (he : x.1 = z.1) (hts : t x = s z) :
    (P.partner F x).1 = (Q.partner F z).1 ∧ t (P.partner F x) = s (Q.partner F z) := by
  classical
  have hpush := push_eq (s := s) ht ψ hx.2.1 he hts
  have a₀ := ht.pos x hx.2.1
  have a₁ := ht.lt_one x hx.2.1
  -- in every triangle there the angles are ordered by the push
  have order : ∀ G ∈ K.trianglesAt x.1,
      sign (ψ x) * tangent t G x (P.partner G x) ≤ sign (ψ x) * tangent s G z (Q.partner G z) ∧
      (tangent t G x (P.partner G x) = tangent s G z (Q.partner G z) →
        (P.partner G x).1 = (Q.partner G z).1 ∧ t (P.partner G x) = s (Q.partner G z)) := by
    intro G hG
    have hiP := Pattern.isIncidence_of_mem_trianglesAt hx.2.1 hG
    have hiQ := Pattern.isIncidence_of_mem_trianglesAt hz (he ▸ hG)
    obtain ⟨lo, hi, r, h₁, h₂, h₃, hxe, rfl⟩ :=
      exists_edge_triangle (card_of_mem_triangles hiP.1) hiP.2.2 (P.card_fst hx.2.1)
    have hze : z.1 = {lo, hi} := he.symm.trans hxe
    have hP' := hiP.partner
    have hQ' := hiQ.partner
    have hne : (P.partner {lo, hi, r} x).1 ≠ {lo, hi} := hxe ▸ hR.partner_fst_ne hiP
    have hne' : (Q.partner {lo, hi, r} z).1 ≠ {lo, hi} := hze ▸ hR'.partner_fst_ne hiQ
    set f := (P.partner {lo, hi, r} x).1
    set g := (Q.partner {lo, hi, r} z).1
    have hA : IsArc lo hi r f (t x) (t (P.partner {lo, hi, r} x)) :=
      ⟨hP'.2.2, P.card_fst hP'.2.1, hne, a₀, a₁, ht.pos _ hP'.2.1,
        ht.lt_one _ hP'.2.1⟩
    have hB : IsArc lo hi r g (t x) (s (Q.partner {lo, hi, r} z)) :=
      ⟨hQ'.2.2, Q.card_fst hQ'.2.1, hne', a₀, a₁, hs.pos _ hQ'.2.1,
        hs.lt_one _ hQ'.2.1⟩
    have sa := hA.isSidePoint h₁ h₂ h₃
    have sb := hB.isSidePoint h₁ h₂ h₃
    rw [tangent_eq_cosine h₁ h₂ h₃ hxe hA.subset hA.card_eq hA.ne hA.pos' hA.lt_one',
      tangent_eq_cosine h₁ h₂ h₃ hze hB.subset hB.card_eq hB.ne hB.pos' hB.lt_one', ← hts]
    refine ⟨?_, fun h => ?_⟩
    swap
    · obtain ⟨e₁, e₂⟩ := eq_of_slope_eq a₀ a₁ sa sb (cosine_strictMono.injective h)
      exact eq_of_farHeight_eq h₁ h₂ h₃ hA.subset hA.card_eq hA.ne hB.subset hB.card_eq hB.ne
        hA.pos' hA.lt_one' hB.pos' hB.lt_one' (by rw [farHeight, farHeight, e₁, e₂])
    set S := fun η : ℝ => s (Q.partner {lo, hi, r} z) +
      η * push P t s ψ (Q.partner {lo, hi, r} z)
    have hS : Tendsto S (𝓝[>] 0) (𝓝 (s (Q.partner {lo, hi, r} z))) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp [S])).mono_left nhdsWithin_le_nhds
    have hlim : ∀ v, Tendsto (fun η => location g (S η) v) (𝓝[>] 0)
        (𝓝 (location g (s (Q.partner {lo, hi, r} z)) v)) := fun v =>
      ((continuous_location g v).tendsto _).comp hS
    have hσ : Tendsto (fun η => slope (t x) (abscissa hi r (location g (S η))) (location g (S η) r))
        (𝓝[>] 0) (𝓝 (slope (t x) (abscissa hi r (location g (s (Q.partner {lo, hi, r} z))))
          (location g (s (Q.partner {lo, hi, r} z)) r))) :=
      ((((hlim hi).add ((hlim r).div_const 2))).sub_const (t x)).div (hlim r) sb.pos.ne'
    have hcmp : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        sign (ψ x) * slope (t x) (abscissa hi r (location f (t (P.partner {lo, hi, r} x))))
            (location f (t (P.partner {lo, hi, r} x)) r) ≤
          sign (ψ x) * slope (t x) (abscissa hi r (location g (S η))) (location g (S η) r) := by
      filter_upwards [hev, hs.eventually_add (push P t s ψ), self_mem_nhdsWithin]
        with η hno hpl (hη : 0 < η)
      have hBη : IsArc lo hi r g (s z + η * push P t s ψ z) (S η) :=
        ⟨hQ'.2.2, Q.card_fst hQ'.2.1, hne', hpl.pos z hz, hpl.lt_one z hz,
          hpl.pos _ hQ'.2.1, hpl.lt_one _ hQ'.2.1⟩
      have sη := hBη.isSidePoint h₁ h₂ h₃
      have hcross : ∀ q, ¬ IsCrossing {lo, hi, r} (location {lo, hi} (t x))
          (location f (t (P.partner {lo, hi, r} x))) (location {lo, hi} (s z + η * push P t s ψ z))
          (location g (S η)) q := fun q h => hno _ x z q ⟨hiP, hiQ, by rwa [hxe, hze]⟩
      rw [hpush, ← hts] at hcross hBη
      rcases sign_eq_or (ψ x) with h | h
      · rw [h] at hcross hBη ⊢
        rw [one_mul, one_mul]
        refine (slope_le_slope_iff a₀ a₁ sa sη).2 (not_lt.1 fun hlt => ?_)
        obtain ⟨q, hq⟩ := exists_isCrossing h₁ h₂ h₃ hA hBη (by linarith) hlt
        exact hcross q hq
      · rw [h] at hcross hBη ⊢
        rw [neg_one_mul, neg_one_mul, neg_le_neg_iff]
        refine (slope_le_slope_iff a₀ a₁ sη sa).2 (not_lt.1 fun hlt => ?_)
        obtain ⟨q, hq⟩ := exists_isCrossing h₁ h₂ h₃ hBη hA (by linarith) hlt
        exact hcross q ⟨hq.mem_snd, hq.mem_fst⟩
    have := ge_of_tendsto (hσ.const_mul (sign (ψ x))) hcmp
    rcases sign_eq_or (ψ x) with h | h <;> rw [h] at this ⊢
    · simpa using cosine_strictMono.monotone (by simpa using this)
    · simpa using cosine_strictMono.monotone (by simpa using this)
  -- the sums of the angles agree
  have hsum : ∑ G ∈ K.trianglesAt x.1, sign (ψ x) * tangent t G x (P.partner G x) =
      ∑ G ∈ K.trianglesAt x.1, sign (ψ x) * tangent s G z (Q.partner G z) := by
    have g₁ := hgP x hx.2.1
    have g₂ := hgQ z hz
    rw [gradient] at g₁
    rw [gradient, ← he, ← hts] at g₂
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    linarith
  have hF : F ∈ K.trianglesAt x.1 := Finset.mem_filter.2 ⟨hx.1, hx.2.2⟩
  refine (order F hF).2 (mul_left_cancel₀ ?_
    ((Finset.sum_eq_sum_iff_of_le fun G hG => (order G hG).1).1 hsum F hF))
  rcases sign_eq_or (ψ x) with h | h <;> rw [h] <;> norm_num

/-- Two connected placed patterns without first variation, of which the pushed second does not
cross the first, are equal, or they have no common place and do not cross. -/
theorem same_or_disjoint_of_not_crosses (ht : IsPlacing P t) (hs : IsPlacing Q s)
    (hR : HasNoReturn P) (hc : P.IsConnected) (hR' : HasNoReturn Q) (hc' : Q.IsConnected)
    (hgP : ∀ w ∈ P.pts, gradient P t w = 0) (hgQ : ∀ w ∈ Q.pts, gradient Q s w = 0)
    {ψ : Finset V × ℤ → ZMod 2}
    (hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ F x z q,
      ¬ Crosses P t Q (fun w => s w + η * push P t s ψ w) F x z q) :
    IsSamePlaced P t Q s ∨
      (NoCommonPlace P t Q s ∧ ∀ F x z q, ¬ Crosses P t Q s F x z q) := by
  classical
  by_cases hno : NoCommonPlace P t Q s
  · right
    refine ⟨hno, ?_⟩
    have h0 : ∀ z ∈ Q.pts, push P t s ψ z = 0 := fun z hz =>
      dif_neg fun ⟨x, hx, he, hts⟩ => hno x hx z hz he hts
    obtain ⟨η, hη⟩ := hev.exists
    intro F x z q hq
    refine hη F x z q ⟨hq.1, hq.2.1, ?_⟩
    simpa [h0 z hq.2.1.2.1, h0 _ hq.2.1.partner.2.1] using hq.2.2
  left
  simp only [NoCommonPlace, not_forall, not_not] at hno
  obtain ⟨x₀, hx₀, z₀, hz₀, he₀, hts₀⟩ := hno
  have all : ∀ x ∈ P.pts, ∃ z ∈ Q.pts, x.1 = z.1 ∧ t x = s z := by
    intro x hx
    have := hc.2 (fun p => if ∃ z ∈ Q.pts, p.1 = z.1 ∧ t p = s z then 1 else 0)
      (fun F p hi => if_congr ⟨fun ⟨z, hz, he, hts⟩ => ?_, fun ⟨z, hz, he, hts⟩ => ?_⟩ rfl rfl)
      x₀ hx₀ x hx
    · by_contra hn
      simp [show ∃ z ∈ Q.pts, x₀.1 = z.1 ∧ t x₀ = s z from ⟨z₀, hz₀, he₀, hts₀⟩, hn] at this
    · have h := partner_eq_of_common ht hs hR hR' hgP hgQ hev hi.partner hz he hts
      rw [hi.partner_partner] at h
      exact ⟨_, Pattern.IsIncidence.partner ⟨hi.1, hz, he ▸ hi.partner.2.2⟩ |>.2.1, h⟩
    · exact ⟨_, Pattern.IsIncidence.partner ⟨hi.1, hz, he ▸ hi.2.2⟩ |>.2.1,
        partner_eq_of_common ht hs hR hR' hgP hgQ hev hi hz he hts⟩
  choose! φ hφ hφe hφt using all
  have hcomm : ∀ F x, P.IsIncidence F x → φ (P.partner F x) = Q.partner F (φ x) := by
    intro F x hi
    have hiz : Q.IsIncidence F (φ x) := ⟨hi.1, hφ x hi.2.1, hφe x hi.2.1 ▸ hi.2.2⟩
    obtain ⟨h₁, h₂⟩ := partner_eq_of_common ht hs hR hR' hgP hgQ hev hi (hφ x hi.2.1) (hφe x hi.2.1)
      (hφt x hi.2.1)
    exact hs.eq_of_eq (hφ _ hi.partner.2.1) hiz.partner.2.1
      ((hφe _ hi.partner.2.1).symm.trans h₁) ((hφt _ hi.partner.2.1).symm.trans h₂)
  refine ⟨φ, ⟨fun x hx => hφ x hx, fun x hx y hy e => ?_, fun z hz => ?_⟩,
    fun x hx => ⟨(hφe x hx).symm, (hφt x hx).symm⟩, hcomm⟩
  · exact ht.eq_of_eq hx hy (by rw [hφe x hx, hφe y hy, e]) (by rw [hφt x hx, hφt y hy, e])
  · have h := hc'.2 (fun p => if ∃ x ∈ P.pts, φ x = p then 1 else 0)
      (fun F p hi => if_congr ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, hx, e⟩ => ?_⟩ rfl rfl)
      (φ x₀) (hφ x₀ hx₀) z hz
    · by_contra hn
      simp [show ∃ x ∈ P.pts, φ x = φ x₀ from ⟨x₀, hx₀, rfl⟩,
        show ¬ ∃ x ∈ P.pts, φ x = z from fun ⟨x, hx, e⟩ => hn ⟨x, hx, e⟩] at h
    · have hix : P.IsIncidence F x := ⟨hi.1, hx, by rw [hφe x hx, e]; exact hi.partner.2.2⟩
      exact ⟨_, hix.partner.2.1, by rw [hcomm F x hix, e, hi.partner_partner]⟩
    · have hix : P.IsIncidence F x := ⟨hi.1, hx, by rw [hφe x hx, e]; exact hi.2.2⟩
      exact ⟨_, hix.partner.2.1, by rw [hcomm F x hix, e]⟩

/-- **The touching lemma**: two least placed patterns are equal, or they have no common place
and do not cross. -/
theorem IsLeastPlaced.same_or_disjoint (hX : HasExchange C) (hP : IsLeastPlaced C P t)
    (hQ : IsLeastPlaced C Q s) (hR : HasNoReturn P) (hc : P.IsConnected) (ha : P.IsAcyclic)
    (hR' : HasNoReturn Q) (hc' : Q.IsConnected) :
    IsSamePlaced P t Q s ∨
      (NoCommonPlace P t Q s ∧ ∀ F x z q, ¬ Crosses P t Q s F x z q) :=
  let ⟨_, hψ⟩ := exists_coorientation ha
  same_or_disjoint_of_not_crosses hP.placing hQ.placing hR hc hR' hc'
    (fun _ hw => hP.gradient_eq_zero hR hw) (fun _ hw => hQ.gradient_eq_zero hR' hw)
    (hP.eventually_not_crosses hX hQ hR hR' hψ)

end SmithConjecture.Engine

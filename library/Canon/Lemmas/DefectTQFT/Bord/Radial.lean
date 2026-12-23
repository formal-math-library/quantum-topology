/-
Homeomorphisms along the rays of a star.
-/
import Canon.Lemmas.DefectTQFT.Bord.Conical
import Mathlib.Topology.UrysohnsLemma

/-!
# Radial homeomorphisms of a star

The heights on the rays of the star of a vertex may be changed, on each ray in its own way.  So a
ball about the vertex is squeezed into a small neighbourhood of finitely many rays.

## Main results

* `DefectTQFT.StratifiedComplex.exists_radial_homeomorph`: the homeomorphism given by changes of the
  heights.
* `DefectTQFT.StratifiedComplex.exists_squeeze`: the squeezed ball.
-/

open Set Function Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v v' : ℕ}

/-- A continuous family of increasing bijections of the heights changes the star of a vertex. -/
theorem exists_radial_homeomorph {ν : (P.link v).Space × I → I} (hν : Continuous ν)
    (h0 : ∀ z, ν (z, 0) = 0) (h1 : ∀ z, ν (z, 1) = 1) (hm : ∀ z, StrictMono fun t => ν (z, t)) :
    ∃ S : P.Space ≃ₜ P.Space, (∀ z t, S (rayPoint z t) = rayPoint z (ν (z, t))) ∧
      (∀ x, P.labelAt (S x) = P.labelAt x) ∧ ∀ x : P.Space, x.1 v = 0 ∨ x.1 v = 1 → S x = x := by
  let C := {x : P.Space // x.1 v = 0 ∨ x.1 v = 1}
  have hv : Continuous fun x : P.Space => x.1 v := (continuous_apply v).comp continuous_subtype_val
  have : CompactSpace C := isCompact_iff_compactSpace.1
    ((isClosed_eq hv continuous_const).union (isClosed_eq hv continuous_const)).isCompact
  let p : ((P.link v).Space × I) ⊕ C → P.Space := Sum.elim (fun q => rayPoint q.1 q.2) Subtype.val
  let q : ((P.link v).Space × I) ⊕ C → P.Space :=
    Sum.elim (fun q => rayPoint q.1 (ν q)) Subtype.val
  have hp : Continuous p := continuous_rayPoint.sumElim continuous_subtype_val
  have hq : Continuous q := by
    have h : Continuous fun q : (P.link v).Space × I => rayPoint q.1 (ν q) :=
      continuous_rayPoint.comp (continuous_fst.prodMk hν)
    exact h.sumElim continuous_subtype_val
  have hν0 : ∀ z t, ν (z, t) = 0 ↔ t = 0 := fun z t => by
    conv_lhs => rw [← h0 z]
    exact (hm z).injective.eq_iff
  have hν1 : ∀ z t, ν (z, t) = 1 ↔ t = 1 := fun z t => by
    conv_lhs => rw [← h1 z]
    exact (hm z).injective.eq_iff
  have hC : ∀ z t (y : C), rayPoint z t = y.1 → t = 0 ∨ t = 1 := fun z t y h => by
    have h2 := y.2
    rw [← h, rayPoint_apply_self] at h2
    rcases h2 with h2 | h2
    · exact .inr (Subtype.ext (sub_eq_zero.1 h2).symm)
    · exact .inl (Subtype.ext (sub_eq_self.1 h2))
  have hmix : ∀ z t (y : C), rayPoint z t = y.1 ↔ rayPoint z (ν (z, t)) = y.1 := fun z t y => by
    have key : t = 0 ∨ t = 1 → rayPoint z (ν (z, t)) = rayPoint z t := by
      rintro (rfl | rfl)
      · rw [h0]
      · rw [h1]
    constructor <;> intro h
    · rw [key (hC _ _ _ h), h]
    · rw [← h, key ((hC _ _ _ h).imp (hν0 z t).1 (hν1 z t).1)]
  have hfib : ∀ a b, p a = p b ↔ q a = q b := by
    rintro (⟨z, t⟩ | y) (⟨z', t'⟩ | y')
    · show rayPoint z t = rayPoint z' t' ↔ rayPoint z (ν (z, t)) = rayPoint z' (ν (z', t'))
      rw [rayPoint_eq_iff, rayPoint_eq_iff, hν0]
      constructor
      · rintro ⟨rfl, rfl | rfl⟩
        · exact ⟨by rw [h0, h0], .inl rfl⟩
        · exact ⟨rfl, .inr rfl⟩
      · rintro ⟨h, rfl | rfl⟩
        · rw [h0, eq_comm, hν0] at h
          exact ⟨h.symm, .inl rfl⟩
        · exact ⟨(hm z).injective h, .inr rfl⟩
    · exact hmix _ _ _
    · rw [eq_comm, eq_comm (a := q _)]
      exact hmix _ _ _
    · exact Iff.rfl
  have hsurj : ∀ x : P.Space, ¬ (x.1 v = 0 ∨ x.1 v = 1) → ∃ z t, rayPoint z t = x := fun x hx => by
    obtain ⟨h0, h1⟩ := not_or.1 hx
    obtain ⟨z, t, -, -, -, e⟩ := exists_rayPoint_eq x (lt_of_le_of_ne (x.2.1 v) (Ne.symm h0)) h1
    exact ⟨z, t, e⟩
  have hps : Surjective p := fun x => by
    by_cases hx : x.1 v = 0 ∨ x.1 v = 1
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
    · obtain ⟨z, t, e⟩ := hsurj x hx
      exact ⟨.inl (z, t), e⟩
  have hqs : Surjective q := fun x => by
    by_cases hx : x.1 v = 0 ∨ x.1 v = 1
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
    · obtain ⟨z, t, e⟩ := hsurj x hx
      have h := intermediate_value_univ (0 : I) 1 (hν.comp (Continuous.prodMk_right z))
      simp only [comp_apply, h0, h1] at h
      obtain ⟨s, hs⟩ := h ⟨unitInterval.nonneg', unitInterval.le_one'⟩
      exact ⟨.inl (z, s), (congrArg (rayPoint z) hs).trans e⟩
  obtain ⟨S, hS⟩ := exists_homeomorph_of_fibers hp hq hps hqs hfib
  refine ⟨S, fun z t => hS (.inl (z, t)), fun x => ?_, fun x hx => hS (.inr ⟨x, hx⟩)⟩
  by_cases hx : x.1 v = 0 ∨ x.1 v = 1
  · exact congrArg _ (hS (.inr ⟨x, hx⟩))
  · obtain ⟨z, t, rfl⟩ := hsurj x hx
    have ht : ∀ s : I, (rayPoint z s).1 v = 1 - s := fun s => rayPoint_apply_self z s
    rw [ht] at hx
    have h0 : t ≠ 0 := by
      rintro rfl
      exact hx (.inr (sub_zero 1))
    have h1 : t ≠ 1 := by
      rintro rfl
      exact hx (.inl (sub_self 1))
    rw [show S (rayPoint z t) = rayPoint z (ν (z, t)) from hS (.inl (z, t)),
      labelAt_rayPoint z h0 h1, labelAt_rayPoint z (mt (hν0 z t).1 h0) (mt (hν1 z t).1 h1)]

/-- A change of the heights that is the identity near the vertex and takes the heights up to `b`
below a small height `e`. -/
theorem exists_heights {e b : ℝ} (he : 0 < e) (heb : e < b) (hb : b < 1) :
    ∃ f : I → I, Continuous f ∧ StrictMono f ∧ f 0 = 0 ∧ f 1 = 1 ∧ (∀ t, f t ≤ t) ∧
      (∀ t : I, (t : ℝ) ≤ e / 2 → f t = t) ∧ ∀ t : I, (t : ℝ) ≤ b → (f t : ℝ) ≤ e := by
  set c : ℝ := e / 2 / (b - e / 2)
  set d : ℝ := (1 - e) / (1 - b)
  have hbe : 0 < b - e / 2 := by linarith
  have hb' : 0 < 1 - b := by linarith
  have hc : 0 < c := by positivity
  have hd : 0 < d := div_pos (by linarith) hb'
  have hc1 : c ≤ 1 := (div_le_one hbe).2 (by linarith)
  have hcb : c * (b - e / 2) = e / 2 := div_mul_cancel₀ _ hbe.ne'
  have hdb : d * (1 - b) = 1 - e := div_mul_cancel₀ _ hb'.ne'
  let F : ℝ → ℝ := fun t => min t (max (e / 2 + c * (t - e / 2)) (1 - d * (1 - t)))
  have hF : StrictMono F := fun s t h =>
    min_lt_min h (max_lt_max (by nlinarith) (by nlinarith))
  have hF1 : ∀ t ≤ e / 2, F t = t := fun t ht =>
    min_eq_left (le_max_of_le_left (by nlinarith))
  have hF2 : F 1 = 1 := min_eq_left (le_max_of_le_right (by simp))
  have hF3 : F 0 = 0 := hF1 0 (by positivity)
  have hI : ∀ t : I, F t ∈ I := fun t =>
    ⟨hF3.symm.trans_le (hF.monotone t.2.1), (min_le_left _ _).trans t.2.2⟩
  refine ⟨fun t => ⟨F t, hI t⟩, Continuous.subtype_mk (by fun_prop) _, fun s t h => hF h,
    Subtype.ext hF3, Subtype.ext hF2, fun t => (min_le_left _ _ : F t ≤ t),
    fun t ht => Subtype.ext (hF1 t ht),
    fun t ht => (min_le_right _ _).trans (max_le ?_ ?_)⟩
  · nlinarith
  · nlinarith

/-- A ball about a vertex is squeezed, by a homeomorphism that keeps the labels, into a
neighbourhood of the vertex and of given rays; near the vertex and these rays nothing moves. -/
theorem exists_squeeze (g : P.Space ≃ₜ Q.Space) {x₀ : P.Space} (hx₀ : x₀.1 = Pi.single v 1)
    (hgx₀ : (g x₀).1 = Pi.single v' 1) {B : Set (P.link v).Space} (hB : IsClosed B) {b R : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hR0 : 0 < R)
    (hR : ∀ z ∈ B, ∀ t : I, (t : ℝ) ≤ b → 1 - R < (g (rayPoint z t)).1 v') :
    ∃ (S : P.Space ≃ₜ P.Space) (e : ℝ), 0 < e ∧ (∀ x, P.labelAt (S x) = P.labelAt x) ∧ S x₀ = x₀ ∧
      (∀ (z : (P.link v).Space) (t : I), (t : ℝ) ≤ e → S (rayPoint z t) = rayPoint z t) ∧
      (∀ z ∈ B, ∀ᶠ z' in 𝓝 z, ∀ t, S (rayPoint z' t) = rayPoint z' t) ∧
      ∀ x : P.Space, 1 - b < x.1 v → 1 - R < (g (S x)).1 v' := by
  have hc : Continuous fun x : P.Space => (g x).1 v' :=
    (continuous_apply v').comp (continuous_subtype_val.comp g.continuous)
  obtain ⟨e', he'0, -, he'⟩ := exists_star_subset hx₀ (U := {x | 1 - R < (g x).1 v'})
    ((isOpen_lt continuous_const hc).mem_nhds (by
      show 1 - R < (g x₀).1 v'
      rw [hgx₀, Pi.single_eq_same]
      linarith))
  obtain ⟨e, he0, hee', heb⟩ : ∃ e, 0 < e ∧ e < e' ∧ e < b :=
    ⟨min e' b / 2, by positivity, by linarith [min_le_left e' b, lt_min he'0 hb0],
      by linarith [min_le_right e' b, lt_min he'0 hb0]⟩
  obtain ⟨f, hf, hfm, hf0, hf1, hfle, hfe, hfb⟩ := exists_heights he0 heb hb1
  -- the rays that go into the star already
  let W : Set (P.link v).Space := {z | ∀ t ∈ {t : I | (t : ℝ) ≤ b}, 1 - R < (g (rayPoint z t)).1 v'}
  have hW : IsOpen W := isOpen_iff_eventually.2 fun z hz =>
    ((isClosed_le continuous_subtype_val continuous_const).isCompact
      (s := {t : I | (t : ℝ) ≤ b})).eventually_forall_of_forall_eventually
      (P := fun z t => 1 - R < (g (rayPoint z t)).1 v') fun t ht =>
        (hc.comp continuous_rayPoint).continuousAt.eventually_const_lt (hz t ht)
  obtain ⟨U, hU, hBU, hUW⟩ := normal_exists_closure_subset hB hW hR
  obtain ⟨l, hl0, hl1, hl⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hW.isClosed_compl (disjoint_compl_right_iff_subset.2 hUW)
  have hν : ∀ (z : (P.link v).Space) (t : I), (1 - l z) * t + l z * f t ∈ Icc (f t : ℝ) t :=
    fun z t => by
      have h1 := (hl z).1
      have h2 := (hl z).2
      have h3 : (f t : ℝ) ≤ t := hfle t
      constructor <;> nlinarith
  let ν : (P.link v).Space × I → I := fun q => ⟨(1 - l q.1) * q.2 + l q.1 * f q.2,
    (f q.2).2.1.trans (hν _ _).1, (hν _ _).2.trans q.2.2.2⟩
  have hνt : ∀ z t, f t = t → ν (z, t) = t := fun z t h => Subtype.ext (by
    show (1 - l z) * (t : ℝ) + l z * f t = t
    rw [h]
    ring)
  have hνl : ∀ z t, l z = 0 → ν (z, t) = t := fun z t h => Subtype.ext (by
    show (1 - l z) * (t : ℝ) + l z * f t = t
    rw [h]
    ring)
  obtain ⟨S, hS, hSl, hS0⟩ := exists_radial_homeomorph (ν := ν)
    (Continuous.subtype_mk (by fun_prop) _) (fun z => hνt z 0 hf0) (fun z => hνt z 1 hf1)
    fun z s t h => by
      show (1 - l z) * (s : ℝ) + l z * f s < (1 - l z) * t + l z * f t
      have h1 : (s : ℝ) < t := h
      have h2 : (f s : ℝ) < f t := hfm h
      have h3 := (hl z).1
      have h4 := (hl z).2
      rcases h3.eq_or_lt with h5 | h5
      · rw [← h5]
        linarith
      · nlinarith
  have hSx₀ : S x₀ = x₀ := hS0 x₀ (.inr (by rw [hx₀, Pi.single_eq_same]))
  refine ⟨S, e / 2, by positivity, hSl, hSx₀, fun z t ht => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · rw [hS, hνt z t (hfe t ht)]
  · filter_upwards [hU.mem_nhds (hBU hz)] with z' hz' t
    rw [hS, hνl z' t (hl0 (subset_closure hz'))]
  · by_cases h1 : x.1 v = 1
    · have hx' : x = x₀ := Subtype.ext ((val_eq_single_of_apply_eq_one h1).trans hx₀.symm)
      rw [hx', hSx₀, hgx₀, Pi.single_eq_same]
      linarith
    · obtain ⟨z, t, -, -, ht, rfl⟩ := exists_rayPoint_eq x (by linarith) h1
      have htb : (t : ℝ) ≤ b := by linarith
      rw [hS]
      by_cases hz : z ∈ W
      · exact hz _ (show (ν (z, t) : ℝ) ≤ b from (hν z t).2.trans htb)
      · refine he' _ ?_
        rw [rayPoint_apply_self]
        have h2 : (ν (z, t) : ℝ) = f t := by
          show (1 - l z) * (t : ℝ) + l z * f t = f t
          rw [hl1 hz]
          simp
        linarith [hfb t htb]

end DefectTQFT.StratifiedComplex

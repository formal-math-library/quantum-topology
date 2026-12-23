/-
A stage in the normal form of a saddle is a stage with one critical point.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Parts
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CrossinglessDisc
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc

/-!
# Saddle stages of a stack

A stage in the normal form of a saddle, with its one critical point over the centre, is a stage
with one critical point: during a column that it is a part of, a Morse window with the tangles of a
saddle.  Its levels over the disc are two arcs, on each side of the critical time the graphs over
another axis; the four ends on the rim keep their places.

## Main results

* `FloerLinks.EventValues.isOneCritical_of_isSaddleSlab`: **saddle stages.**
-/

noncomputable section

open Set Filter Topology
open Canon Canon.LinkCobordism
open FloerLinks.MorseFlat (translated mem_carrier_translated centring IsSaddleSlab)
open scoped Manifold

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### The levels in the plane -/

/-- Half a weighted square is strictly increasing when the weight changes slowly. -/
private theorem strictMono_levelRoot {w : ℝ → ℝ} {ε L a σ : ℝ} (hL : 0 ≤ L) (hεL : 2 * ε * L < 1)
    (hw : ∀ p q, |w p - w q| ≤ L * |p - q|) (ha : a ∈ Icc (0 : ℝ) (2 * ε))
    (hσ : σ = 1 ∨ σ = -1) : StrictMono fun q => (q + σ * (a * w q - ε)) / 2 := fun p q h => by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ((hw q p).trans_eq (by rw [abs_of_pos (sub_pos.2 h)]))
  have h₃ : L * a ≤ L * (2 * ε) := mul_le_mul_of_nonneg_left ha.2 hL
  have h₄ := mul_le_mul_of_nonneg_left h₁ ha.1
  have h₅ := mul_le_mul_of_nonneg_left h₂ ha.1
  have h₆ := mul_le_mul_of_nonneg_right h₃ (sub_pos.2 h).le
  rcases hσ with rfl | rfl <;> simp only <;> nlinarith

/-- Two arcs on which one square is an increasing function of the squared distance that vanishes
where the other is positive. -/
private theorem exists_twoArcs {X Y : ℝ → ℝ} (hX : StrictMono X) (hY : StrictMono Y)
    (hXc : Continuous X) (hYc : Continuous Y) (hsum : ∀ q, X q + Y q = q) {q₀ R : ℝ}
    (hlt : q₀ < R) (hX₀ : X q₀ = 0) (hY₀ : 0 < Y q₀) :
    ∃ γ : Fin 2 → ℝ → ℝ × ℝ, (∀ i, Continuous (γ i)) ∧
      (∀ i j s u, γ i s = γ j u → i = j ∧ s = u) ∧
      (∀ p : ℝ × ℝ, (∃ i, p ∈ γ i '' Icc (0 : ℝ) 1) ↔
        p.1 ^ 2 + p.2 ^ 2 ≤ R ∧ p.1 ^ 2 = X (p.1 ^ 2 + p.2 ^ 2)) ∧
      ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), (γ i s).1 ^ 2 + (γ i s).2 ^ 2 = R := by
  set d := R - q₀ with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  set root : ℝ → ℝ := fun m => √(X (q₀ + m * d))
  set f : ℝ → ℝ := fun m => root (max m 0) - root (max (-m) 0)
  have hroot0 : root 0 = 0 := by simp [root, hX₀]
  have hXnn : ∀ {m : ℝ}, 0 ≤ m → 0 ≤ X (q₀ + m * d) := fun hm =>
    hX₀ ▸ hX.monotone (le_add_of_nonneg_right (mul_nonneg hm hd0.le))
  have hroot : ∀ {m m' : ℝ}, 0 ≤ m → m < m' → root m < root m' := fun hm h =>
    Real.sqrt_lt_sqrt (hXnn hm) (hX (by gcongr))
  have hrootm : ∀ {m m' : ℝ}, 0 ≤ m → m ≤ m' → root m ≤ root m' := fun hm h => by
    rcases h.eq_or_lt with rfl | h
    exacts [le_rfl, (hroot hm h).le]
  have hf : StrictMono f := fun m m' h => by
    have h₁ := hrootm (le_max_right m 0) (max_le_max h.le le_rfl)
    have h₂ := hrootm (le_max_right (-m') 0) (max_le_max (neg_le_neg h.le) le_rfl)
    simp only [f]
    rcases lt_or_ge 0 m' with hm' | hm'
    · linarith [hroot (le_max_right m 0)
        (show max m 0 < max m' 0 from max_lt (lt_max_of_lt_left h) (lt_max_of_lt_left hm'))]
    · linarith [hroot (le_max_right (-m') 0) (show max (-m') 0 < max (-m) 0 from
        max_lt (lt_max_of_lt_left (neg_lt_neg h)) (lt_max_of_lt_left (by linarith)))]
  have hf2 : ∀ m, f m ^ 2 = X (q₀ + |m| * d) := fun m => by
    rcases le_total 0 m with hm | hm
    · simp only [f, max_eq_left hm, max_eq_right (neg_nonpos.2 hm), hroot0, sub_zero,
        abs_of_nonneg hm]
      exact Real.sq_sqrt (hXnn hm)
    · simp only [f, max_eq_right hm, max_eq_left (neg_nonneg.2 hm), hroot0, zero_sub, neg_sq,
        abs_of_nonpos hm]
      exact Real.sq_sqrt (hXnn (neg_nonneg.2 hm))
  have hYpos : ∀ {q}, q₀ ≤ q → 0 < Y q := fun h => hY₀.trans_le (hY.monotone h)
  have hq : ∀ m : ℝ, q₀ ≤ q₀ + |m| * d := fun m =>
    le_add_of_nonneg_right (mul_nonneg (abs_nonneg m) hd0.le)
  let sgn : Fin 2 → ℝ := ![1, -1]
  have hsgn : ∀ i, sgn i ^ 2 = 1 := fun i => by fin_cases i <;> norm_num [sgn]
  let γ : Fin 2 → ℝ → ℝ × ℝ := fun i s => (f (2 * s - 1), sgn i * √(Y (q₀ + |2 * s - 1| * d)))
  have hsnd : ∀ i s, (γ i s).2 ^ 2 = Y (q₀ + |2 * s - 1| * d) := fun i s => by
    simp only [γ, mul_pow, hsgn, one_mul, Real.sq_sqrt (hYpos (hq _)).le]
  have hq' : ∀ i s, (γ i s).1 ^ 2 + (γ i s).2 ^ 2 = q₀ + |2 * s - 1| * d := fun i s => by
    rw [hsnd, show (γ i s).1 = f (2 * s - 1) from rfl, hf2, hsum]
  refine ⟨γ, fun i => ?_, fun i j s u e => ?_, fun p => ⟨?_, fun ⟨hp, he⟩ => ?_⟩,
    fun i s hs => ?_⟩
  · simp only [γ, f, root]
    fun_prop
  · obtain rfl : s = u := by
      have := hf.injective (congrArg Prod.fst e)
      linarith
    refine ⟨?_, rfl⟩
    have h := mul_right_cancel₀ (Real.sqrt_pos.2 (hYpos (hq _))).ne' (congrArg Prod.snd e)
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [sgn] at h)
  · rintro ⟨i, s, hs, rfl⟩
    refine ⟨?_, by rw [hq', ← hf2]⟩
    rw [hq']
    have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith
  · set q := p.1 ^ 2 + p.2 ^ 2 with hq₁
    have hq₀ : q₀ ≤ q := hX.le_iff_le.1 (hX₀.trans_le (he ▸ sq_nonneg p.1))
    have hm₁ : (q - q₀) / d ≤ 1 := (div_le_one hd0).2 (by linarith)
    have hm₀ : 0 ≤ (q - q₀) / d := div_nonneg (sub_nonneg.2 hq₀) hd0.le
    obtain ⟨m, hm, hfm⟩ : ∃ m, |m| = (q - q₀) / d ∧ f m = p.1 := by
      have hroot' : root ((q - q₀) / d) = |p.1| := by
        simp only [root, div_mul_cancel₀ _ hd0.ne', add_sub_cancel, ← he, Real.sqrt_sq_eq_abs]
      rcases le_total 0 p.1 with h | h
      · refine ⟨_, abs_of_nonneg hm₀, ?_⟩
        simp only [f, max_eq_left hm₀, max_eq_right (neg_nonpos.2 hm₀), hroot0, sub_zero, hroot',
          abs_of_nonneg h]
      · refine ⟨-((q - q₀) / d), by rw [abs_neg, abs_of_nonneg hm₀], ?_⟩
        simp only [f, max_eq_right (neg_nonpos.2 hm₀), neg_neg, max_eq_left hm₀, hroot0, zero_sub,
          hroot', abs_of_nonpos h, neg_neg]
    have hy : √(Y q) = |p.2| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact congrArg Real.sqrt (by linarith [hsum q])
    have hml := abs_le.1 (hm.le.trans hm₁)
    have hdone : ∀ i, sgn i * |p.2| = p.2 → p ∈ γ i '' Icc (0 : ℝ) 1 := fun i hi => by
      refine ⟨(m + 1) / 2, ⟨by linarith [hml.1], by linarith [hml.2]⟩, ?_⟩
      simp only [γ, show 2 * ((m + 1) / 2) - 1 = m by ring, hfm, hm, div_mul_cancel₀ _ hd0.ne',
        add_sub_cancel, hy, hi]
    rcases le_total 0 p.2 with h | h
    exacts [⟨0, hdone 0 (by simp [sgn, abs_of_nonneg h])⟩,
      ⟨1, hdone 1 (by simp [sgn, abs_of_nonpos h])⟩]
  · rw [hq']
    rcases hs with rfl | rfl <;> norm_num [hd]

/-! ### Tangles of arcs without double points -/

/-- Over a disc in which a coordinate has a sign that with the other coordinate determines the
points there is no circle, and joined ends have the sign in common. -/
private theorem tangle_side {L : Canon.Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
    {U : VirtualTangleDiagram m} {point : Fin U.numCrossings → ℝ × ℝ}
    {ends : Fin U.numCrossings → Fin 4 → PictureEnd} {circle : Fin U.numFreeCircles → Set R3}
    (hU : L.IsFilling (.disc c r) e U point ends circle) [IsEmpty (Fin U.numCrossings)]
    {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hne : ∀ x ∈ L.overDisc c r, f x ≠ 0)
    (hdet : ∀ x ∈ L.overDisc c r, ∀ y ∈ L.overDisc c r,
      g x = g y → (0 < f x ↔ 0 < f y) → x = y) :
    U.numFreeCircles = 0 ∧ ∀ j, 0 < f (e j).1 ↔ 0 < f (e (U.stateOtherEnd ∅ j)).1 := by
  have hsign : ∀ S ⊆ L.overDisc c r, IsPreconnected S → ∀ x ∈ S, ∀ y ∈ S,
      (0 < f x ↔ 0 < f y) := fun S hsub hS x hx y hy => by
    have key : ∀ x ∈ S, ∀ y ∈ S, 0 < f x → 0 < f y := fun x hx y hy h => by
      by_contra hn
      obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hy hx hf.continuousOn ⟨not_lt.1 hn, h.le⟩
      exact hne z (hsub hz) hz0
    exact ⟨key x hx y hy, key y hy x hx⟩
  refine ⟨hU.numFreeCircles_eq_zero hg.continuousOn fun S hsub hS x hx y hy e =>
    hdet x (hsub hx) y (hsub hy) e (hsign S hsub hS x hx y hy), fun j => ?_⟩
  obtain ⟨S, hS, hsub, h₁, h₂⟩ := hU.exists_preconnected_join j
  exact hsign S hsub hS _ h₁ _ h₂

/-- Four ends with two signs, where one matching keeps the first and the other the second. -/
private theorem exists_saddle_ends {n : ℕ} [Nonempty (Fin n)] {A A' : Fin n → Fin n}
    {u v : Fin n → Bool} (hinj : ∀ j k, u j = u k → v j = v k → j = k) (hA : ∀ j, u (A j) = u j)
    (hA' : ∀ j, v (A' j) = v j) (hne : ∀ j, A j ≠ j) (hne' : ∀ j, A' j ≠ j) :
    ∃ i, A' i ≠ A i ∧ ∀ x, x = i ∨ x = A i ∨ x = A' i ∨ x = A (A' i) := by
  have hv : ∀ j, v (A j) = !v j := fun j =>
    Bool.eq_not.2 fun h => hne j (hinj _ _ (hA j) h)
  have hu : ∀ j, u (A' j) = !u j := fun j =>
    Bool.eq_not.2 fun h => hne' j (hinj _ _ h (hA' j))
  set i := Classical.arbitrary (Fin n)
  refine ⟨i, fun h => ?_, fun x => ?_⟩
  · have := hu i
    rw [h, hA] at this
    cases u i <;> simp at this
  by_cases hx : u x = u i <;> by_cases hy : v x = v i
  · exact .inl (hinj _ _ hx hy)
  · exact .inr (.inl (hinj _ _ (by rw [hx, hA]) (by rw [hv]; exact Bool.eq_not.2 hy)))
  · exact .inr (.inr (.inl (hinj _ _ (by rw [hu]; exact Bool.eq_not.2 hx) (by rw [hy, hA']))))
  · exact .inr (.inr (.inr (hinj _ _ (by rw [hA, hu]; exact Bool.eq_not.2 hx)
      (by rw [hv, hA']; exact Bool.eq_not.2 hy))))

/-! ### The stage and a column it is a part of -/

variable {n m : ℕ} {K : Knot.Link 𝓘(ℝ, R3) R3 n} {L : Knot.Link 𝓘(ℝ, R3) R3 m}
  {S : Knot.LinkCobordism K L} {c : ℝ × ℝ} {z₀ t ε r : ℝ} {w θ : ℝ → ℝ}

section

variable (h : IsSaddleSlab (translated S (centring c z₀)).toSlab t ε r w θ)
include h

/-- The stage in the given coordinates. -/
private theorem mem_stage_iff {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : R3) :
    (r ^ 2 / 2 ≤ (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 →
      ((x, τ) ∈ S.toSlab.carrier ↔ x ∈ K.carrier)) ∧
    ((x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ≤ r ^ 2 → ((x, τ) ∈ S.toSlab.carrier ↔ x 2 = z₀ ∧
      w ((x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2) * θ τ =
        (x 0 - c.1) ^ 2 - (x 1 - c.2) ^ 2 + ε)) := by
  have he : (x + centring c z₀) 0 = x 0 - c.1 ∧ (x + centring c z₀) 1 = x 1 - c.2 ∧
      (x + centring c z₀) 2 = x 2 - z₀ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [centring] <;> ring
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (x + centring c z₀, s) ∈
      (translated S (centring c z₀)).toSlab.carrier ↔ (x, s) ∈ S.toSlab.carrier := fun s hs => by
    simp only [Knot.LinkCobordism.carrier_toSlab, Knot.LinkCobordism.surface, mem_inter_iff,
      mem_carrier_translated, add_sub_cancel_right, mem_ofPred_eq]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [← hmem τ hτ, h.rest τ hτ _ (by rw [he.1, he.2.1]; exact hx),
      hmem 0 (left_mem_Icc.2 zero_le_one)]
    exact (Set.ext_iff.1 S.toSlab.slice_zero.1 x).trans (by rw [K.image_toPeriodOne])
  · rw [← hmem τ hτ, h.shape τ hτ _ (by rw [he.1, he.2.1]; exact hx), he.1, he.2.1, he.2.2,
      sub_eq_zero]

/-- The first link crosses the rim of the disc cleanly. -/
private theorem hasCleanRim_stage : K.toPeriodOne.HasCleanRim c r := by
  intro i s hs
  set C := K.toPeriodOne.curve i with hC
  change (C s 0 - c.1) ^ 2 + (C s 1 - c.2) ^ 2 = r ^ 2 at hs
  have hz : ∀ x : R3, x ∈ K.carrier → (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 = r ^ 2 → x 2 = z₀ :=
    fun x hx hrim => (((mem_stage_iff h (left_mem_Icc.2 zero_le_one) x).2 hrim.le).1
      (((mem_stage_iff h (left_mem_Icc.2 zero_le_one) x).1 (by nlinarith [sq_nonneg r])).2 hx)).1
  refine ⟨fun h0 => ?_, fun j u he => ?_⟩
  · refine h.transversal i (2 * Real.pi * s) ?_ ?_
    · change (K i (2 * Real.pi * s) + centring c z₀) 0 ^ 2 +
        (K i (2 * Real.pi * s) + centring c z₀) 1 ^ 2 = r ^ 2
      change (K i (2 * Real.pi * s) 0 - c.1) ^ 2 + (K i (2 * Real.pi * s) 1 - c.2) ^ 2 = r ^ 2 at hs
      simpa [centring, ← sub_eq_add_neg] using hs
    · have hd := (K.toPeriodOne.hasDerivAt_sqDist_self c i s)
      rw [h0, mul_zero] at hd
      have hscale : HasDerivAt (fun u => (2 * Real.pi)⁻¹ * u) (2 * Real.pi)⁻¹
          (2 * Real.pi * s) := by
        simpa using (hasDerivAt_id (2 * Real.pi * s)).const_mul (2 * Real.pi)⁻¹
      have hd' := HasDerivAt.comp (h₂ := K.toPeriodOne.sqDist c i) (2 * Real.pi * s)
        (by rw [inv_mul_cancel_left₀ (by positivity)]; exact hd) hscale
      rw [zero_mul] at hd'
      refine (hd'.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).deriv
      show (K i u + centring c z₀) 0 ^ 2 + (K i u + centring c z₀) 1 ^ 2 =
        (K i (2 * Real.pi * ((2 * Real.pi)⁻¹ * u)) 0 - c.1) ^ 2 +
        (K i (2 * Real.pi * ((2 * Real.pi)⁻¹ * u)) 1 - c.2) ^ 2
      rw [mul_inv_cancel_left₀ (by positivity)]
      simp [centring, ← sub_eq_add_neg]
  · obtain ⟨e₀, e₁⟩ := Prod.mk.inj he
    have hmem : ∀ i u, K.toPeriodOne.curve i u ∈ K.carrier := fun i u =>
      mem_iUnion.2 ⟨i, _, rfl⟩
    have h₁ := hz _ (hmem i s) hs
    have h₂ := hz _ (hmem j u) (by rw [← e₀, ← e₁]; exact hs)
    ext k
    fin_cases k
    exacts [e₀, e₁, h₁.trans h₂.symm]

variable {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {a b : ℝ}
  (hP : S.toSlab.IsPart G a b) (hcol : G.IsColumn c r a b)
include hP hcol

/-- The column over the disc. -/
private theorem mem_column_iff {τ : ℝ} (hτ : τ ∈ Icc a b) (x : R3)
    (hx : (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ≤ r ^ 2) :
    (x, τ) ∈ G.carrier ↔ x 2 = z₀ ∧
      w ((x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2) * θ ((τ - a) / (b - a)) =
        (x 0 - c.1) ^ 2 - (x 1 - c.2) ^ 2 + ε := by
  have hk : 0 < b - a := sub_pos.2 hcol.lt
  have hs : (τ - a) / (b - a) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hτ.1) hk.le,
    (div_le_one hk).2 (sub_le_sub_right hτ.2 _)⟩
  rw [← (mem_stage_iff h hs x).2 hx, hP.mem_iff hcol.lt.ne hs, div_mul_cancel₀ _ hk.ne',
    add_sub_cancel]

/-- At an end the level is two arcs, in the graphs over an axis. -/
private theorem isSteadilyDescendingOver_end {τ : ℝ} (hτ : τ ∈ Icc a b)
    (hgen : G.IsGenericOver τ univ) (hlev : θ ((τ - a) / (b - a)) ≠ ε) :
    G.IsSteadilyDescendingOver τ c r 0 := by
  set α := θ ((τ - a) / (b - a))
  obtain ⟨ℓ, hℓ, hεℓ, hw⟩ := h.weight_lipschitz
  have hα : α ∈ Icc (0 : ℝ) (2 * ε) := (h.level_mem _ ⟨div_nonneg (sub_nonneg.2 hτ.1)
    (sub_pos.2 hcol.lt).le, (div_le_one (sub_pos.2 hcol.lt)).2 (sub_le_sub_right hτ.2 _)⟩).1
  have hwc : Continuous w :=
    (LipschitzWith.of_dist_le' (K := ℓ) fun a b => by simpa [Real.dist_eq] using hw a b).continuous
  -- the side of the saddle
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (ε - α) := by
    rcases lt_or_gt_of_ne hlev with h' | h'
    exacts [⟨1, .inl rfl, by linarith⟩, ⟨-1, .inr rfl, by linarith⟩]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hq₀ : σ * (ε - α) ≤ ε := by rcases hσ with rfl | rfl <;> linarith [hα.1, hα.2]
  have hw₀ : w (σ * (ε - α)) = 1 :=
    h.weight_one _ hside.le (hq₀.trans (by linarith [h.eps_le, h.eps_pos]))
  obtain ⟨γ, hγc, hγi, hγimg, hγrim⟩ := exists_twoArcs
    (X := fun q => (q + σ * (α * w q - ε)) / 2) (Y := fun q => (q + -σ * (α * w q - ε)) / 2)
    (strictMono_levelRoot hℓ hεℓ hw hα hσ)
    (strictMono_levelRoot hℓ hεℓ hw hα (by rcases hσ with rfl | rfl <;> simp))
    (by fun_prop) (by fun_prop) (fun q => by ring) (q₀ := σ * (ε - α)) (R := r ^ 2)
    (by linarith [h.eps_le, h.eps_pos]) (by rw [hw₀]; ring)
    (by rw [hw₀]; nlinarith [hσσ])
  -- in the given coordinates
  set T : ℝ × ℝ → R3 := fun p => if σ = 1 then !₂[c.1 + p.1, c.2 + p.2, z₀]
    else !₂[c.1 + p.2, c.2 + p.1, z₀] with hT
  have hTc : Continuous T := by
    by_cases hσ₁ : σ = 1 <;> simp only [hT, hσ₁, if_true, if_false] <;> fun_prop
  have hT2 : ∀ p, T p 2 = z₀ ∧
      (T p 0 - c.1) ^ 2 + (T p 1 - c.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 ∧
      (T p 0 - c.1) ^ 2 - (T p 1 - c.2) ^ 2 = σ * (p.1 ^ 2 - p.2 ^ 2) := fun p => by
    rcases hσ with rfl | rfl <;> norm_num [hT]
    exacts [rfl, ⟨rfl, add_comm _ _⟩]
  have hTinj : Function.Injective T := fun p q e => by
    have e₀ := congrArg (fun x : R3 => x 0) e
    have e₁ := congrArg (fun x : R3 => x 1) e
    rcases hσ with rfl | rfl <;> norm_num [hT] at e₀ e₁ <;>
      exact Prod.ext (by assumption) (by assumption)
  have hiff : ∀ p : ℝ × ℝ, ((T p, τ) ∈ G.carrier ∧ (T p 0, T p 1) ∈ roundDisc c r) ↔
      ∃ i, p ∈ γ i '' Icc (0 : ℝ) 1 := fun p => by
    obtain ⟨e₂, eq, ed⟩ := hT2 p
    rw [hγimg]
    show _ ∧ (T p 0 - c.1) ^ 2 + (T p 1 - c.2) ^ 2 ≤ r ^ 2 ↔ _
    rw [and_comm]
    rw [eq]
    refine and_congr_right fun hle => ?_
    rw [mem_column_iff h hP hcol hτ _ (eq.le.trans hle), eq, ed, and_iff_right e₂,
      show θ ((τ - a) / (b - a)) = α from rfl]
    constructor <;> intro he
    · linear_combination (-σ / 2) * he + (-(p.1 ^ 2 - p.2 ^ 2) / 2) * hσσ
    · linear_combination (-2 * σ) * he - (α * w (p.1 ^ 2 + p.2 ^ 2) - ε) * hσσ
  refine ⟨2, ∅, fun i s => T (γ i s), rfl, ⟨fun i => (hTc.comp (hγc i)).continuousOn, ?_,
    fun i j s _ u _ e => ?_, fun i hi => absurd hi (Finset.notMem_empty i),
    fun i _ s hs => (hT2 _).2.1.trans (hγrim i s hs), fun i j s _ u _ _ he hne => ?_⟩,
    fun i s hs => .inl ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨p, rfl⟩ : ∃ p, T p = x := by
        have hz := ((mem_column_iff h hP hcol hτ x hx.2).1 hx.1).1
        refine ⟨if σ = 1 then (x 0 - c.1, x 1 - c.2) else (x 1 - c.2, x 0 - c.1), ?_⟩
        ext k
        rcases hσ with rfl | rfl <;> fin_cases k <;> norm_num [hT]
        all_goals exact hz.symm
      obtain ⟨i, s, hs, rfl⟩ := (hiff p).1 hx
      exact ⟨i, s, hs, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact (hiff _).2 ⟨i, s, hs, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hγi i j s u (hTinj e)
    exact ⟨rfl, .inl rfl⟩
  · refine absurd ?_ hne
    ext k
    fin_cases k
    exacts [congrArg Prod.fst he, congrArg Prod.snd he, (hT2 _).1.trans (hT2 _).1.symm]
  · obtain ⟨hm, -⟩ := (hiff _).2 ⟨i, s, hs, rfl⟩
    exact (hgen.1 _ ⟨hm, rfl, trivial⟩).2

omit hP hcol

/-- Near the critical time the levels reach the place of the saddle from both sides of it. -/
private theorem exists_through (hP : S.toSlab.IsPart G a b) (hcol : G.IsColumn c r a b) :
    ∃ γ : ℝ → SpaceTime, ContinuousAt γ t ∧ γ t = (!₂[c.1, c.2, z₀], a + t * (b - a)) ∧
      (∀ s, (γ s).2 = a + s * (b - a)) ∧ ∀ᶠ s in 𝓝 t, γ s ∈ G.carrier := by
  obtain ⟨hθc, hθt⟩ := h.continuousOn_level
  have hct : ContinuousAt θ t := hθc.continuousAt (Icc_mem_nhds h.time_mem.1 h.time_mem.2)
  refine ⟨fun s => (!₂[c.1 + √(max (θ s - ε) 0), c.2 + √(max (ε - θ s) 0), z₀], a + s * (b - a)),
    ?_, by simp [hθt], fun s => rfl, ?_⟩
  · have hF : Continuous fun p : ℝ × ℝ =>
        (((!₂[c.1 + √(max (p.1 - ε) 0), c.2 + √(max (ε - p.1) 0), z₀] : R3),
          a + p.2 * (b - a)) : SpaceTime) := by fun_prop
    exact hF.continuousAt.comp (hct.prodMk continuousAt_id)
  filter_upwards [Icc_mem_nhds h.time_mem.1 h.time_mem.2] with s hs
  have hα := (h.level_mem s hs).1
  have hε := h.eps_pos
  have hεr := h.eps_le
  have e : ∀ z : ℝ, √(max z 0) ^ 2 = max z 0 := fun z => Real.sq_sqrt (le_max_right _ _)
  have hmax : max (θ s - ε) 0 + max (ε - θ s) 0 ≤ ε ∧
      max (θ s - ε) 0 - max (ε - θ s) 0 = θ s - ε := by
    rcases le_total (θ s) ε with hle | hle <;> constructor <;>
      simp only [max_eq_left, max_eq_right, sub_nonneg, sub_nonpos, hle] <;>
      linarith [hα.1, hα.2]
  rw [← hP.mem_iff hcol.lt.ne hs, (mem_stage_iff h hs _).2]
  · refine ⟨by simp, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, e]
    rw [h.weight_one _ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by linarith [hmax.1]),
      hmax.2]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, e]
    linarith [hmax.1]

include hP hcol

/-- The tangles over the disc are those of a saddle. -/
private theorem hasMorseTangles_saddle : G.HasMorseTangles c r a b (-1) := by
  intro X Y hX hY K
  have hr0 := h.radius_pos
  have hε := h.eps_pos
  have hεr := h.eps_le
  obtain ⟨ℓ, hℓ, hεℓ, hw⟩ := h.weight_lipschitz
  have hk : 0 < b - a := sub_pos.2 hcol.lt
  have haI : a ∈ Icc a b := left_mem_Icc.2 hcol.lt.le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hcol.lt.le
  have hU := K.isFilling K.discHole
  have hU' := K.isFilling' K.discHole
  have hH := K.isPiece.isHoleList K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, ColumnCut.discHole, Fin.append_left,
    PictureHole.map] at hU hU' hH
  have hlist : X.link.IsRimList c r (K.hole K.discHole) := hH
  -- no crossings
  have hflat : ∀ {τ : ℝ}, τ ∈ Icc a b → ∀ {M : Canon.Link}, G.IsSliceAt τ M →
      ∀ i u j v, M.shadow i u ∈ roundDisc c r → M.shadow i u = M.shadow j v →
        M.curve i u = M.curve j v := fun {τ} hτ {M} hM i u j v hd he => by
    have hz : ∀ i u, M.shadow i u ∈ roundDisc c r → M.curve i u 2 = z₀ := fun i u hd =>
      ((mem_column_iff h hP hcol hτ _ hd).1 (hM.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))).1
    ext k
    fin_cases k
    exacts [congrArg Prod.fst he, congrArg Prod.snd he, (hz i u hd).trans (hz j v (he ▸ hd)).symm]
  have hA : IsEmpty (Fin (K.tangle K.discHole).numCrossings) :=
    hU.isEmpty_crossings fun i s j u hd he => hflat haI hX i s j u hd he
  have hA' : IsEmpty (Fin (K.tangle' K.discHole).numCrossings) :=
    hU'.isEmpty_crossings fun i s j u hd he => hflat hbI hY i s j u hd he
  -- the coordinates and the levels at the two ends
  set g₀ : R3 → ℝ := fun x => x 0 - c.1
  set g₁ : R3 → ℝ := fun x => x 1 - c.2
  have hlev₀ : θ ((a - a) / (b - a)) < ε := by
    rw [sub_self, zero_div]
    exact (h.level_mem 0 (left_mem_Icc.2 zero_le_one)).2.1 h.time_mem.1
  have hlev₁ : ε < θ ((b - a) / (b - a)) := by
    rw [div_self hk.ne']
    exact (h.level_mem 1 (right_mem_Icc.2 zero_le_one)).2.2 h.time_mem.2
  have hside : ∀ {f g : R3 → ℝ} {σ τ : ℝ}, τ ∈ Icc a b → (σ = 1 ∨ σ = -1) →
      0 < σ * (ε - θ ((τ - a) / (b - a))) →
      (∀ x : R3, g x ^ 2 + f x ^ 2 = (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ∧
        σ * (g x ^ 2 - f x ^ 2) = (x 0 - c.1) ^ 2 - (x 1 - c.2) ^ 2) →
      (∀ x y : R3, f x = f y → g x = g y → (x 0, x 1) = (y 0, y 1)) →
      ∀ {M : Canon.Link}, G.IsSliceAt τ M →
        (∀ x ∈ M.overDisc c r, f x ≠ 0) ∧ ∀ x ∈ M.overDisc c r, ∀ y ∈ M.overDisc c r,
          g x = g y → (0 < f x ↔ 0 < f y) → x = y := by
    intro f g σ τ hτ hσ hpos hfg hsh M hM
    set α := θ ((τ - a) / (b - a))
    have hα : α ∈ Icc (0 : ℝ) (2 * ε) := (h.level_mem _ ⟨div_nonneg (sub_nonneg.2 hτ.1) hk.le,
      (div_le_one hk).2 (sub_le_sub_right hτ.2 _)⟩).1
    set Xr : ℝ → ℝ := fun q => (q + σ * (α * w q - ε)) / 2 with hXr
    have hmono : StrictMono Xr := strictMono_levelRoot hℓ hεℓ hw hα hσ
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have key : ∀ x ∈ M.overDisc c r, x 2 = z₀ ∧ g x ^ 2 = Xr (g x ^ 2 + f x ^ 2) := fun x hx => by
      obtain ⟨hz, he⟩ := (mem_column_iff h hP hcol hτ x hx.2).1 (hM.1.symm.subset hx.1)
      refine ⟨hz, ?_⟩
      rw [← (hfg x).1, ← (hfg x).2] at he
      simp only [hXr]
      linear_combination (-σ / 2) * he + (-(g x ^ 2 - f x ^ 2) / 2) * hσσ
    constructor
    · intro x hx h0
      obtain ⟨-, he⟩ := key x hx
      rw [h0, zero_pow two_ne_zero, add_zero] at he
      -- this would be a root below the first
      have hq : g x ^ 2 = σ * (α * w (g x ^ 2) - ε) := by
        simp only [hXr] at he
        linarith
      have hwm := h.weight_mem (g x ^ 2)
      have h1 : g x ^ 2 ≤ r ^ 2 / 4 → False := fun hle => by
        rw [h.weight_one _ (sq_nonneg _) hle, mul_one] at hq
        nlinarith [sq_nonneg (g x)]
      refine h1 ?_
      rcases hσ with rfl | rfl <;>
        nlinarith [mul_le_of_le_one_right hα.1 hwm.2, mul_nonneg hα.1 hwm.1, hα.2]
    · intro x hx y hy hg hiff
      obtain ⟨hzx, hex⟩ := key x hx
      obtain ⟨hzy, hey⟩ := key y hy
      rw [hg] at hex
      have hq := hmono.injective (hex.symm.trans hey)
      have hf : f x = f y := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_left_cancel hq) with e | e
        · exact e
        · rcases lt_trichotomy (f y) 0 with hn | hn | hn
          · linarith [hiff.1 (by linarith)]
          · linarith
          · linarith [hiff.2 hn]
      obtain ⟨e₀, e₁⟩ := Prod.mk.inj (hsh x y hf hg)
      ext k
      fin_cases k
      exacts [e₀, e₁, hzx.trans hzy.symm]
  obtain ⟨hne₀, hdet₀⟩ := hside (f := g₁) (g := g₀) haI (.inl rfl)
    (by linarith) (fun x => ⟨rfl, one_mul _⟩)
    (fun x y e₁ e₀ => Prod.ext (sub_left_injective e₀) (sub_left_injective e₁)) hX
  obtain ⟨hne₁, hdet₁⟩ := hside (f := g₀) (g := g₁) (σ := -1) hbI (.inr rfl)
    (by linarith) (fun x => ⟨add_comm _ _, by ring⟩)
    (fun x y e₀ e₁ => Prod.ext (sub_left_injective e₀) (sub_left_injective e₁)) hY
  obtain ⟨hc, hs⟩ := tangle_side hU (by fun_prop) (by fun_prop) hne₀ hdet₀
  obtain ⟨hc', hs'⟩ := tangle_side hU' (by fun_prop) (by fun_prop) hne₁ hdet₁
  refine ⟨hA, hA', funext fun o => (hU.isInward_eq o).trans (hU'.isInward_eq o).symm,
    .inr ⟨rfl, hc, hc', ?_⟩⟩
  -- on the rim both coordinates are not nought
  have hrim : ∀ {τ : ℝ}, τ ∈ Icc a b → ∀ x : R3, (x, τ) ∈ G.carrier →
      g₀ x ^ 2 + g₁ x ^ 2 = r ^ 2 →
      x 2 = z₀ ∧ g₀ x ^ 2 = (r ^ 2 - ε) / 2 ∧ g₁ x ^ 2 = (r ^ 2 + ε) / 2 :=
    fun {τ} hτ x hx hd => by
      obtain ⟨hz, he⟩ := (mem_column_iff h hP hcol hτ x hd.le).1 hx
      change w (g₀ x ^ 2 + g₁ x ^ 2) * _ = g₀ x ^ 2 - g₁ x ^ 2 + ε at he
      rw [hd, h.weight_zero _ (by nlinarith), zero_mul] at he
      exact ⟨hz, by linarith, by linarith⟩
  set x₀ : Fin (K.numEnds K.discHole) → R3 := fun j => (K.hole K.discHole j).1
  have hx₀ : ∀ j, x₀ j ∈ X.link.image ∧ g₀ (x₀ j) ^ 2 + g₁ (x₀ j) ^ 2 = r ^ 2 := fun j => by
    obtain ⟨i, s, hs, -⟩ := hlist.1 j
    obtain ⟨φ, -, -, hφ⟩ := hlist.2.2
    refine ⟨mem_iUnion.2 ⟨i, s, hs⟩, ?_⟩
    obtain ⟨e₀, e₁⟩ := Prod.mk.inj (hφ j)
    simp only [g₀, g₁, x₀, e₀, e₁]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ j)
  have hpath : ∀ j, (0 < g₀ (K.motion.spaceMap (x₀ j)) ↔ 0 < g₀ (x₀ j)) := fun j => by
    obtain ⟨hm, hd⟩ := hx₀ j
    have hon : ∀ u ∈ Icc a b, g₀ (K.motion.spaceAt u (x₀ j)) ≠ 0 := fun u hu h0 => by
      obtain ⟨hin, hout⟩ := K.motion.spaceAt_mem hX hcol.lt.le hm
        (fun hlt => (show _ < r ^ 2 from hlt).ne hd) hu
      have hle : (K.motion.spaceAt u (x₀ j) 0, K.motion.spaceAt u (x₀ j) 1) ∈ roundDisc c r := by
        rw [K.motion.spaceAt_shadow, K.motion.planeAt_mem_roundDisc_iff]
        exact hd.le
      obtain ⟨-, e, -⟩ := hrim hu _ hin (le_antisymm hle (not_lt.1 hout))
      rw [h0] at e
      nlinarith
    have hcont : ContinuousOn (fun u => g₀ (K.motion.spaceAt u (x₀ j))) (Icc a b) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        (K.motion.continuous_spaceAt (x₀ j))).sub continuous_const).continuousOn
    rw [← K.motion.spaceAt_end]
    conv_rhs => rw [show x₀ j = K.motion.spaceAt a (x₀ j) from
      (congrFun K.motion.spaceAt_start _).symm]
    constructor <;> intro hpos <;> by_contra hn
    · obtain ⟨u, hu, hu0⟩ := isPreconnected_Icc.intermediate_value haI hbI hcont
        ⟨not_lt.1 hn, hpos.le⟩
      exact hon u hu hu0
    · obtain ⟨u, hu, hu0⟩ := isPreconnected_Icc.intermediate_value hbI haI hcont
        ⟨not_lt.1 hn, hpos.le⟩
      exact hon u hu hu0
  -- one end
  obtain ⟨A, hA₀, hA₁⟩ : ∃ A : R3, A 2 = z₀ ∧
      g₀ A ^ 2 = (r ^ 2 - ε) / 2 ∧ g₁ A ^ 2 = (r ^ 2 + ε) / 2 :=
    ⟨!₂[c.1 + √((r ^ 2 - ε) / 2), c.2 + √((r ^ 2 + ε) / 2), z₀], by simp, by
      show (c.1 + √((r ^ 2 - ε) / 2) - c.1) ^ 2 = _
      rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)], by
      show (c.2 + √((r ^ 2 + ε) / 2) - c.2) ^ 2 = _
      rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]⟩
  have hAq : g₀ A ^ 2 + g₁ A ^ 2 = r ^ 2 := by linarith [hA₁.1, hA₁.2]
  have hAmem : A ∈ X.link.image := hX.1.subset <| show (A, a) ∈ G.carrier from by
    refine (mem_column_iff h hP hcol haI A hAq.le).2 ⟨hA₀, ?_⟩
    show w (g₀ A ^ 2 + g₁ A ^ 2) * _ = g₀ A ^ 2 - g₁ A ^ 2 + ε
    rw [hAq, h.weight_zero _ (by nlinarith), zero_mul]
    linarith [hA₁.1, hA₁.2]
  obtain ⟨i, s, rfl⟩ : ∃ i s, X.link.curve i s = A := by simpa [Canon.Link.image] using hAmem
  have : Nonempty (Fin (K.numEnds K.discHole)) := ⟨(hlist.2.1 i s hAq).choose⟩
  refine exists_saddle_ends (u := fun j => decide (0 < g₁ (x₀ j)))
    (v := fun j => decide (0 < g₀ (x₀ j))) (fun j k e₁ e₀ => ?_) (fun j => ?_) (fun j => ?_)
    (fun j => VirtualTangleDiagram.toUnorientedVirtualTangleDiagram _ |>.stateOtherEnd_ne ∅ j)
    (fun j => VirtualTangleDiagram.toUnorientedVirtualTangleDiagram _ |>.stateOtherEnd_ne ∅ j)
  · refine hlist.injective_shadow hr0 ?_
    have key : ∀ (g : R3 → ℝ), g (x₀ j) ^ 2 = g (x₀ k) ^ 2 →
        (0 < g (x₀ j) ↔ 0 < g (x₀ k)) → g (x₀ j) = g (x₀ k) := fun g he hiff => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 he with e | e
      · exact e
      · rcases lt_trichotomy (g (x₀ k)) 0 with hn | hn | hn
        · linarith [hiff.1 (by linarith)]
        · linarith
        · linarith [hiff.2 hn]
    obtain ⟨-, a₀, a₁⟩ := hrim haI _ (hX.1.symm.subset (hx₀ j).1) (hx₀ j).2
    obtain ⟨-, b₀, b₁⟩ := hrim haI _ (hX.1.symm.subset (hx₀ k).1) (hx₀ k).2
    exact Prod.ext (sub_left_injective (key g₀ (a₀.trans b₀.symm) (by simpa using e₀)))
      (sub_left_injective (key g₁ (a₁.trans b₁.symm) (by simpa using e₁)))
  · exact decide_eq_decide.2 (hs j).symm
  · exact decide_eq_decide.2 (((hpath _).symm.trans (hs' j).symm).trans (hpath j))

end

/-- **A stage in the normal form of a saddle, with one critical point, is a stage with one
critical point.** -/
theorem isOneCritical_of_isSaddleSlab {V : Set (ℝ × ℝ)}
    (hsub : Canon.roundDisc c r ⊆ interior V)
    (h : IsSaddleSlab (translated S (centring c z₀)).toSlab t ε r w θ)
    (hcrit : ∀ p, S.toSlab.IsCriticalPoint p → p = (!₂[c.1, c.2, z₀], t))
    (hnd : S.toSlab.IsNondegenerateCriticalPoint (!₂[c.1, c.2, z₀], t)) :
    IsOneCritical V (-1) c r S := by
  have hr := h.radius_pos
  refine ⟨hr, hsub, ⟨√(r ^ 2 / 2), Real.sqrt_nonneg _,
    (Real.sqrt_lt' hr).2 (half_lt_self (pow_pos hr 2)), fun τ hτ x hx => ?_⟩,
    hasCleanRim_stage h, fun {L₀ L₁} G a b hP hcol => ?_⟩
  · refine Iff.trans ?_ ((mem_stage_iff h hτ x).1 ?_)
    · exact ⟨fun h => ⟨h, hτ.1, hτ.2⟩, fun h => h.1⟩
    · have := not_le.1
        (show ¬ (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ≤ √(r ^ 2 / 2) ^ 2 from hx)
      rw [Real.sq_sqrt (by positivity)] at this
      exact this.le
  have hk : 0 < b - a := sub_pos.2 hcol.lt
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.time_mem
  set p : SpaceTime := (!₂[c.1, c.2, z₀], a + t * (b - a)) with hp
  have hpG : G.IsNondegenerateCriticalPoint p :=
    (isNondegenerateCriticalPoint_part_iff hP hcol.lt h.time_mem hcol.subset).1 hnd
  have huniq : ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint q → q = p := fun q hq hqc => by
    obtain ⟨s, -, he, hs⟩ := exists_isCriticalPoint_part hP hcol hqc hq.2.2
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj (hcrit _ hs)
    exact Prod.ext e₁ he
  obtain ⟨γ, hγc, hγt, hγ2, hγm⟩ := exists_through h hP hcol
  have hγG : Tendsto γ (𝓝 t) (𝓝[G.carrier] p) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp, hγt] using hγc.tendsto, hγm⟩
  have hnmin : ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p := fun hmin => by
    obtain ⟨s, hle, hlt : s < t⟩ := (((hγG.eventually hmin).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio t ∈ 𝓝[<] t)).exists
    simp only [hγ2, hp] at hle
    nlinarith
  have hnmax : ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p := fun hmax => by
    obtain ⟨s, hle, hlt : t < s⟩ := (((hγG.eventually hmax).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi t ∈ 𝓝[>] t)).exists
    simp only [hγ2, hp] at hle
    nlinarith
  have hpI : p ∈ G.columnPiece c r a b :=
    ⟨hpG.1.1, by simp [p, shadowPoint, Canon.roundDisc, sq_nonneg],
      by constructor <;> simp only [p] <;> nlinarith [htI.1, htI.2]⟩
  refine ⟨{ toIsWindow := isWindow_of_isColumn hcol
            exists_critical := ⟨p, hpI, hpG, huniq, .inr (.inr ⟨hnmin, hnmax, ?_, ?_⟩)⟩ },
    hasMorseTangles_saddle h hP hcol, fun q hq hqc => .inr ⟨rfl, ?_, ?_⟩⟩
  · refine isSteadilyDescendingOver_end h hP hcol (left_mem_Icc.2 hcol.lt.le) hcol.generic_start ?_
    rw [sub_self, zero_div]
    exact ((h.level_mem 0 (left_mem_Icc.2 zero_le_one)).2.1 h.time_mem.1).ne
  · refine isSteadilyDescendingOver_end h hP hcol (right_mem_Icc.2 hcol.lt.le) hcol.generic_end ?_
    rw [div_self hk.ne']
    exact ((h.level_mem 1 (right_mem_Icc.2 zero_le_one)).2.2 h.time_mem.2).ne'
  · exact huniq q hq hqc ▸ hnmin
  · exact huniq q hq hqc ▸ hnmax

end FloerLinks.EventValues

end

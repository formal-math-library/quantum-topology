import Canon.CobordismSingularities.Proofs.Excision.Product.NormalUnique
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveImage
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SimplexCollar
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SpareCoords

/-!
# A move blended into the simplex

A move over the hyperplanes and, near them in the simplex, feet of the doubles in those over the
points pushed out to the hyperplanes give a move over the simplex: the move after the feet,
blended to the radial coordinates, and, away from the hyperplanes, the spare coordinates.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsFootData`: such feet.

## Main results

* `CobordismSingularities.StrataSmoothing.IsFootData.exists_move`: the move over the simplex.
-/

open Set Filter HigherBord HigherBord.ExtSimplex Canon.Bordism CobordismSingularities.Product
open scoped ContDiff Topology Classical

namespace CobordismSingularities.StrataSmoothing

variable {n k l N M : ℕ}

/-- The points of the simplex and the hyperplanes with coordinates at least `-1`. -/
def nearSimplex (l : ℕ) : Set (ExtSimplex l) :=
  simplexAndHyperplanes l ∩ {s | ∀ j, -1 ≤ s.1 j}

/-- A point off the hyperplanes of the simplex and hyperplanes is near the simplex. -/
theorem mem_nearSimplex_of_notMem {s : ExtSimplex l} (hs : s ∈ simplexAndHyperplanes l)
    (hH : s ∉ hyperplanes l) : s ∈ nearSimplex l :=
  ⟨hs, fun j ↦ le_trans (by norm_num) ((hs.resolve_right hH) j)⟩

variable (X : StructuredSingularityDatum n (k + 1))

/-- Feet of the doubles of the fibres, near the hyperplanes and within the depth `δ`, in those
over the points pushed out to the hyperplanes, which keep the bands of width `c`. -/
structure IsFootData (u : ExtSimplex l → X.topBundle.Base) (M : ℕ) (c δ : ℝ)
    (f : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) : Prop where
  le : k ≤ M
  c_pos : 0 < c
  δ_pos : 0 < δ
  δ_lt : (l + 1) * δ < 1
  double : ∀ s ∈ nearSimplex l, ∀ j, ∀ x ∈ doublePoints X j (u s),
    (∃ e, x = extendZero M e) ∧ ∀ p, p ∉ stratumCoords k (j : ℕ) → x p = 0
  bound : ∃ R, ∀ s ∈ nearSimplex l, ∀ j, ∀ x ∈ doublePoints X j (u s), ∀ p, |x p| ≤ R
  band : ∀ s ∈ nearSimplex l, ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc →
    ∀ x ∈ doublePoints X j (u s), |x (radialCoord k i)| < c →
      (stratumCoords k ((i : ℕ) + 1)).indicator x ∈ doublePoints X i.succ (u s) ∧
      ∀ a, |a| < c → Function.update x (radialCoord k i) a ∈ doublePoints X j (u s)
  smooth : ∀ j, ∃ Φ : ExtSimplex l → (Fin M → ℝ) → (Fin M → ℝ), IsSmoothFamily univ Φ ∧
    ∀ s ∈ nearSimplex l, depth s < δ → ∀ e, extendZero M e ∈ doublePoints X j (u s) →
      f j (pushOut s) (extendZero M e) = extendZero M (Φ (pushOut s) e)
  mem : ∀ s ∈ nearSimplex l, depth s < δ → ∀ j, ∀ x ∈ doublePoints X j (u s),
    f j (pushOut s) x ∈ doublePoints X j (u (pushOut s))
  self : ∀ s ∈ nearSimplex l, s ∈ hyperplanes l → ∀ j, ∀ x ∈ doublePoints X j (u s),
    f j s x = x
  flip : ∀ s ∈ nearSimplex l, depth s < δ → ∀ j, ∀ x ∈ doublePoints X j (u s),
    ∀ p < k - (j : ℕ), f j (pushOut s) (Function.update x p (-(x p))) =
      Function.update (f j (pushOut s) x) p (-(f j (pushOut s) x p))
  bands : ∀ s ∈ nearSimplex l, depth s < δ → ∀ (i : Fin k) (j : Fin (k + 1)),
    j ≤ i.castSucc → ∀ x ∈ doublePoints X j (u s),
      (|x (radialCoord k i)| < c →
        f i.succ (pushOut s) ((stratumCoords k ((i : ℕ) + 1)).indicator x) =
          (stratumCoords k ((i : ℕ) + 1)).indicator (f j (pushOut s) x) ∧
        (∀ a, |a| < c → f j (pushOut s) (Function.update x (radialCoord k i) a) =
          Function.update (f j (pushOut s) x) (radialCoord k i) a) ∧
        f j (pushOut s) x (radialCoord k i) = x (radialCoord k i)) ∧
      (c ≤ |x (radialCoord k i)| → c / 2 ≤ |f j (pushOut s) x (radialCoord k i)| ∧
        0 < x (radialCoord k i) * f j (pushOut s) x (radialCoord k i))

variable {X} {u : ExtSimplex l → X.topBundle.Base} {c δ : ℝ}
  {σ f : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ} {ε : ExtSimplex l → ℝ}

/-- Linear combinations of extended vectors. -/
theorem extendZero_combination (a b d : ℝ) (v w z : Fin N → ℝ) :
    extendZero N (a • v + b • w + d • z) =
      a • extendZero N v + b • extendZero N w + d • extendZero N z := by
  funext p
  simp only [extendZero, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- The weight of the move after the feet. -/
noncomputable def blendWeight (δ : ℝ) (s : ExtSimplex l) : ℝ :=
  max 0 (1 - depth s / δ)

/-- The move after the feet, blended to the radial coordinates, with the spare coordinates
weighted by the depth. -/
noncomputable def blend (N : ℕ) (c δ : ℝ) (σ f : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ)
    (j : Fin (k + 1)) (s : ExtSimplex l) (x : ℕ → ℝ) : ℕ → ℝ :=
  blendWeight δ s • σ j (pushOut s) (f j (pushOut s) x) +
    (1 - blendWeight δ s) • {p | p < k}.indicator x + depth s • spareSeq k N (c / 2) x

namespace IsFootData

variable (hf : IsFootData X u M c δ f)
include hf

/-- The weight is between zero and one. -/
theorem blendWeight_mem (s : ExtSimplex l) : blendWeight δ s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have := div_nonneg (depth_nonneg s) hf.δ_pos.le
  linarith

/-- Where the weight does not vanish the feet are defined and the pushed out point is on the
hyperplanes near the simplex. -/
theorem of_blendWeight_ne_zero {s : ExtSimplex l} (hs : s ∈ nearSimplex l)
    (h : blendWeight δ s ≠ 0) :
    depth s < δ ∧ pushOut s ∈ hyperplanes l ∧ pushOut s ∈ nearSimplex l := by
  have hd : depth s < δ := by
    by_contra hge
    refine h (max_eq_left ?_)
    rw [sub_nonpos, le_div_iff₀ hf.δ_pos, one_mul]
    exact not_lt.1 hge
  have hl : ((l : ℝ) + 1) * depth s < 1 :=
    (mul_lt_mul_of_pos_left hd (by positivity)).trans hf.δ_lt
  have hH := pushOut_mem hs.1 hl
  exact ⟨hd, hH, Or.inr hH, pushOut_ge_neg_one hs.1 hl hs.2⟩

/-- On the hyperplanes the blend is the move. -/
theorem blend_eq {s : ExtSimplex l} (hs : s ∈ nearSimplex l) (hH : s ∈ hyperplanes l)
    {j : Fin (k + 1)} {x : ℕ → ℝ} (hx : x ∈ doublePoints X j (u s)) :
    blend N c δ σ f j s x = σ j s x := by
  have h0 := depth_eq_zero hH
  simp [blend, blendWeight, h0, pushOut_eq_self h0, hf.self s hs hH j x hx]

omit hf in
/-- A radial coordinate of the blend. -/
theorem blend_apply_of_lt {s : ExtSimplex l} (j : Fin (k + 1)) (x : ℕ → ℝ) {p : ℕ} (hp : p < k) :
    blend N c δ σ f j s x p = blendWeight δ s * σ j (pushOut s) (f j (pushOut s) x) p +
      (1 - blendWeight δ s) * x p := by
  simp [blend, spareSeq_eq_zero_of_lt (show p < N + k by omega), hp]

variable (hσ : IsMove X u (hyperplanes l) N σ)
  (hband : IsBandWidth X u (nearSimplex l ∩ hyperplanes l) σ fun _ ↦ c)
include hσ hband

omit hband in
/-- Beyond the coordinates of the move the blend has only the spare ones. -/
theorem blend_apply_of_le {s : ExtSimplex l} (hs : s ∈ nearSimplex l) {j : Fin (k + 1)}
    {x : ℕ → ℝ} (hx : x ∈ doublePoints X j (u s)) {p : ℕ} (hp : N ≤ p) :
    blend N c δ σ f j s x p = depth s * spareSeq k N (c / 2) x p := by
  have h1 : {p | p < k}.indicator x p = 0 :=
    indicator_of_notMem (s := {q : ℕ | q < k}) (fun h : p < k ↦ (hσ.le.trans hp).not_gt h) x
  have h2 : blendWeight δ s * σ j (pushOut s) (f j (pushOut s) x) p = 0 := by
    by_cases h0 : blendWeight δ s = 0
    · rw [h0, zero_mul]
    · obtain ⟨hd, hH, -⟩ := hf.of_blendWeight_ne_zero hs h0
      rw [hσ.support j _ hH _ (hf.mem s hs hd j x hx) p (Or.inr hp), mul_zero]
  simp [blend, h1, h2]

/-- Within the width the blend keeps a radial coordinate, and outside it keeps the sign and
stays outside half the width. -/
theorem blend_radialCoord {s : ExtSimplex l} (hs : s ∈ nearSimplex l) {i : Fin k}
    {j : Fin (k + 1)} (hji : j ≤ i.castSucc) {x : ℕ → ℝ} (hx : x ∈ doublePoints X j (u s)) :
    (|x (radialCoord k i)| < c →
      blend N c δ σ f j s x (radialCoord k i) = x (radialCoord k i)) ∧
    (c ≤ |x (radialCoord k i)| → c / 2 ≤ |blend N c δ σ f j s x (radialCoord k i)| ∧
      0 < x (radialCoord k i) * blend N c δ σ f j s x (radialCoord k i)) := by
  set r := radialCoord k (i : ℕ)
  have hrk : r < k - (j : ℕ) := radialCoord_lt hji
  rw [blend_apply_of_lt (σ := σ) (f := f) (c := c) (δ := δ) (N := N) (s := s) j x
    (show r < k by omega)]
  obtain ⟨hχ0, hχ1⟩ := hf.blendWeight_mem s
  have hc := hf.c_pos
  by_cases h0 : blendWeight δ s = 0
  · simp only [h0, zero_mul, sub_zero, one_mul, zero_add]
    refine ⟨fun _ ↦ trivial, fun hr ↦ ⟨by linarith, mul_self_pos.2 fun hz ↦ ?_⟩⟩
    rw [hz, abs_zero] at hr
    linarith
  obtain ⟨hd, hH, hN⟩ := hf.of_blendWeight_ne_zero hs h0
  have hw := hf.mem s hs hd j x hx
  have hb := hband _ ⟨hN, hH⟩
  obtain ⟨hin, hout⟩ := hf.bands s hs hd i j hji x hx
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨-, -, he⟩ := hin hr
    have hσr := hband.apply_radial ⟨hN, hH⟩ hji hw (by rwa [he])
    show blendWeight δ s * σ j (pushOut s) (f j (pushOut s) x) r + _ = _
    rw [hσr, he]
    ring
  obtain ⟨hhalf, hsign⟩ := hout hr
  set w := f j (pushOut s) x
  have hb2 : c / 2 ≤ |σ j (pushOut s) w r| ∧ 0 ≤ w r * σ j (pushOut s) w r := by
    refine ⟨?_, ?_⟩
    · rcases lt_or_ge |w r| c with hlt | hge
      · rwa [hband.apply_radial ⟨hN, hH⟩ hji hw hlt]
      · exact (by linarith : c / 2 ≤ c).trans ((hb i j hji w hw).2 hge)
    · rcases le_total 0 (w r) with hp | hp
      · exact mul_nonneg hp (hσ.sign j _ hH w hw r hrk hp)
      · refine mul_nonneg_of_nonpos_of_nonpos hp ?_
        have := hσ.sign j _ hH _ (update_neg_mem_doublePoints X hrk hw) r hrk
          (by rw [Function.update_self]; linarith)
        rw [hσ.flip j _ hH w hw r hrk, Function.update_self] at this
        linarith
  set b := σ j (pushOut s) w r
  set a := x r
  obtain ⟨hb2a, hb2s⟩ := hb2
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at hr
    have hwpos : 0 < w r := (pos_iff_pos_of_mul_pos hsign).1 (by linarith)
    have hbpos : 0 ≤ b := nonneg_of_mul_nonneg_right hb2s hwpos
    rw [abs_of_nonneg hbpos] at hb2a
    have : c / 2 ≤ blendWeight δ s * b + (1 - blendWeight δ s) * a := by nlinarith
    exact ⟨this.trans (le_abs_self _), mul_pos (by linarith) (by linarith)⟩
  · rw [abs_of_nonpos ha] at hr
    have hwneg : w r < 0 := (neg_iff_neg_of_mul_pos hsign).1 (by linarith)
    have hbneg : b ≤ 0 := by nlinarith
    rw [abs_of_nonpos hbneg] at hb2a
    have : blendWeight δ s * b + (1 - blendWeight δ s) * a ≤ -(c / 2) := by nlinarith
    exact ⟨le_abs.2 (Or.inr (by linarith)), mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩

/-- Off the hyperplanes the blend is injective. -/
theorem blend_injOn {s : ExtSimplex l} (hs : s ∈ simplexAndHyperplanes l)
    (hH : s ∉ hyperplanes l) (j : Fin (k + 1)) :
    InjOn (blend N c δ σ f j s) (doublePoints X j (u s)) := by
  intro x hx y hy hxy
  have hs' := mem_nearSimplex_of_notMem hs hH
  have hd := depth_pos hs hH
  have hslot : ∀ t : ℕ ⊕ Fin k, spareValue k (c / 2) x t = spareValue k (c / 2) y t := fun t ↦ by
    have h := congrFun hxy (spareSlot k N t)
    have hle : N ≤ spareSlot k N t := le_trans (Nat.le_add_right _ _) (le_spareSlot t)
    rw [hf.blend_apply_of_le hσ hs' hx hle, hf.blend_apply_of_le hσ hs' hy hle, spareSeq_slot,
      spareSeq_slot] at h
    exact mul_left_cancel₀ hd.ne' h
  funext p
  rcases lt_or_ge p k with hp | hp
  swap
  · simpa [spareValue, Nat.add_sub_cancel' hp] using hslot (.inl (p - k))
  rcases lt_or_ge p (k - (j : ℕ)) with hpj | hpj
  swap
  · have hn : p ∉ stratumCoords k (j : ℕ) := by rintro (h | ⟨h, -⟩) <;> omega
    rw [(hf.double s hs' j x hx).2 p hn, (hf.double s hs' j y hy).2 p hn]
  obtain ⟨i, hji, rfl⟩ := exists_radialCoord_eq hpj
  have hbx := hf.blend_radialCoord hσ hband hs' hji hx
  have hby := hf.blend_radialCoord hσ hband hs' hji hy
  have he := congrFun hxy (radialCoord k i)
  have hθ : beyond (c / 2) (x (radialCoord k i)) = beyond (c / 2) (y (radialCoord k i)) :=
    hslot (.inr i)
  set a := x (radialCoord k i)
  set b := y (radialCoord k i)
  have hc := hf.c_pos
  by_cases ha : |a| ≤ c / 2
  · have hb' : |b| ≤ c / 2 := not_lt.1 fun hb' ↦ by
      linarith [abs_eq_of_beyond_eq (by linarith) hb' hθ.symm]
    rwa [hbx.1 (by linarith), hby.1 (by linarith)] at he
  push Not at ha
  have habs := abs_eq_of_beyond_eq (by linarith) ha hθ
  rcases lt_or_ge |a| c with hlt | hge
  · rwa [hbx.1 hlt, hby.1 (habs ▸ hlt)] at he
  · have h1 := (hbx.2 hge).2
    have h2 := (hby.2 (habs ▸ hge)).2
    rw [← he] at h2
    rcases abs_eq_abs.1 habs with h | h
    · exact h
    · rw [h] at h1
      linarith

/-- Off the hyperplanes the blend has bands of half the width. -/
theorem isBandWidth_blend :
    IsBandWidth X u (nearSimplex l) (blend N c δ σ f) fun _ ↦ c / 2 := by
  intro s hs i j hji x hx
  have hc := hf.c_pos
  set r := radialCoord k (i : ℕ)
  set A := stratumCoords k ((i : ℕ) + 1)
  have hrk : r < k := lt_of_lt_of_le (radialCoord_lt hji) (Nat.sub_le _ _)
  obtain ⟨hin, hout⟩ := hf.blend_radialCoord hσ hband hs hji hx
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  swap
  · show c / 2 ≤ |blend N c δ σ f j s x r|
    rcases lt_or_ge |x r| c with hlt | hge
    · rwa [hin hlt]
    · exact (hout hge).1
  have hr' : |x r| < c := by linarith
  obtain ⟨hind, hupd⟩ := hf.band s hs i j hji x hx hr'
  refine ⟨⟨hind, ?_⟩, fun a ha ↦ ⟨hupd a (by linarith), ?_⟩⟩
  · show blend N c δ σ f i.succ s (A.indicator x) = A.indicator (blend N c δ σ f j s x)
    have hcore : blendWeight δ s • σ i.succ (pushOut s) (f i.succ (pushOut s) (A.indicator x)) =
        A.indicator (blendWeight δ s • σ j (pushOut s) (f j (pushOut s) x)) := by
      rw [show A.indicator (blendWeight δ s • σ j (pushOut s) (f j (pushOut s) x)) =
        blendWeight δ s • A.indicator (σ j (pushOut s) (f j (pushOut s) x)) from
          funext fun p ↦ by by_cases hp : p ∈ A <;> simp [hp]]
      by_cases h0 : blendWeight δ s = 0
      · rw [h0, zero_smul, zero_smul]
      obtain ⟨hd, hH, hN⟩ := hf.of_blendWeight_ne_zero hs h0
      obtain ⟨hp, -, he⟩ := (hf.bands s hs hd i j hji x hx).1 hr'
      rw [hp]
      exact congrArg _ (((hband _ ⟨hN, hH⟩) i j hji _ (hf.mem s hs hd j x hx)).1
        (by rw [he]; exact hr')).1.2
    rw [blend, blend, hcore, spareSeq_indicator (by linarith) (by omega), indicator_indicator,
      inter_comm, ← indicator_indicator]
    funext p
    by_cases hp : p ∈ A <;> simp [A, hp]
  · show blend N c δ σ f j s (Function.update x r a) =
      Function.update (blend N c δ σ f j s x) r a
    funext p
    rcases eq_or_ne p r with rfl | hp
    · rw [Function.update_self,
        (hf.blend_radialCoord hσ hband hs hji (hupd a (by linarith))).1
          (by rw [Function.update_self]; linarith), Function.update_self]
    rw [Function.update_of_ne hp]
    have hcore : blendWeight δ s *
        σ j (pushOut s) (f j (pushOut s) (Function.update x r a)) p =
        blendWeight δ s * σ j (pushOut s) (f j (pushOut s) x) p := by
      by_cases h0 : blendWeight δ s = 0
      · rw [h0, zero_mul, zero_mul]
      obtain ⟨hd, hH, hN⟩ := hf.of_blendWeight_ne_zero hs h0
      obtain ⟨-, hsl, he⟩ := (hf.bands s hs hd i j hji x hx).1 hr'
      have h1 := (((hband _ ⟨hN, hH⟩) i j hji _ (hf.mem s hs hd j x hx)).1
        (by rw [he]; exact hr')).2 a (by linarith)
      have h1' : σ j (pushOut s) (Function.update (f j (pushOut s) x) r a) =
          Function.update (σ j (pushOut s) (f j (pushOut s) x)) r a := h1.2
      rw [hsl a (by linarith), h1', Function.update_of_ne hp]
    simp only [blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcore,
      spareSeq_update (k := k) (N := N) ha.le hr.le, r]
    congr 2
    have hp' : p ≠ radialCoord k (i : ℕ) := hp
    simp [indicator_apply, hp']

omit hband in
/-- The reflections. -/
theorem blend_flip {s : ExtSimplex l} (hs : s ∈ nearSimplex l) {j : Fin (k + 1)} {x : ℕ → ℝ}
    (hx : x ∈ doublePoints X j (u s)) {p : ℕ} (hp : p < k - (j : ℕ)) :
    blend N c δ σ f j s (Function.update x p (-(x p))) =
      Function.update (blend N c δ σ f j s x) p (-(blend N c δ σ f j s x p)) := by
  have hpk : p < k := by omega
  have hcore : blendWeight δ s • σ j (pushOut s) (f j (pushOut s)
      (Function.update x p (-(x p)))) = Function.update
        (blendWeight δ s • σ j (pushOut s) (f j (pushOut s) x)) p
        (-(blendWeight δ s * σ j (pushOut s) (f j (pushOut s) x) p)) := by
    by_cases h0 : blendWeight δ s = 0
    · simp [h0]
    obtain ⟨hd, hH, -⟩ := hf.of_blendWeight_ne_zero hs h0
    rw [hf.flip s hs hd j x hx p hp, hσ.flip j _ hH _ (hf.mem s hs hd j x hx) p hp]
    funext q
    rcases eq_or_ne q p with rfl | hq <;> simp [*]
  funext q
  rcases eq_or_ne q p with rfl | hq
  · rw [Function.update_self,
      blend_apply_of_lt (σ := σ) (f := f) (c := c) (δ := δ) (N := N) (s := s) j x hpk,
      blend_apply_of_lt (σ := σ) (f := f) (c := c) (δ := δ) (N := N) (s := s) j _ hpk]
    have := congrFun hcore q
    simp only [Pi.smul_apply, smul_eq_mul, Function.update_self] at this
    rw [this, Function.update_self]
    ring
  · rw [Function.update_of_ne hq]
    have := congrFun hcore q
    rw [Function.update_of_ne hq] at this
    simp only [blend, Pi.add_apply, this, Pi.smul_apply, spareSeq_update_neg (c / 2) x hpk]
    congr 2
    simp [indicator_apply, hq]

omit hband in
/-- Near a point near the simplex the blend is a smooth family. -/
theorem exists_smooth_blend {s₀ : ExtSimplex l} (hs₀ : ∀ j, -1 < s₀.1 j)
    (hs₀C : s₀ ∈ simplexAndHyperplanes l) (j : Fin (k + 1)) :
    ∃ U : Set (ExtSimplex l), IsOpen U ∧ s₀ ∈ U ∧ U ∩ simplexAndHyperplanes l ⊆ nearSimplex l ∧
      ∃ Ψ : ExtSimplex l → (Fin M → ℝ) → (Fin (spareBound k N M) → ℝ),
        IsSmoothFamily (U ∩ simplexAndHyperplanes l) Ψ ∧
        ∀ s ∈ U ∩ simplexAndHyperplanes l, ∀ e, extendZero M e ∈ doublePoints X j (u s) →
          blend N c δ σ f j s (extendZero M e) = extendZero (spareBound k N M) (Ψ s e) := by
  set N' := spareBound k N M
  set O : Set (ExtSimplex l) := {s | ∀ i, -1 < s.1 i}
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hkN' : k ≤ N' := by simp only [N', spareBound]; omega
  have hNN' : N ≤ N' := by simp only [N', spareBound]; omega
  have hrest : ∀ {U : Set (ExtSimplex l)}, IsSmoothFamily U fun s (e : Fin M → ℝ) ↦
      (1 - blendWeight δ s) • padTo k N' (padTo M k e) +
        depth s • fun p : Fin N' ↦ spareSeq k N (c / 2) (extendZero M e) p := fun {U} ↦ by
    refine ((IsSmoothFamily.of_contDiff (f := fun e : Fin M → ℝ ↦ padTo k N' (padTo M k e))
      ((padTo k N').contDiff.comp (padTo M k).contDiff)).smul ?_).add
        ((IsSmoothFamily.of_contDiff (f := fun (e : Fin M → ℝ) (p : Fin N') ↦
          spareSeq k N (c / 2) (extendZero M e) p)
            (contDiff_pi.2 fun p ↦ contDiff_spareSeq _ M p)).smul continuous_depth.continuousOn)
    exact (continuous_const.sub (continuous_const.max
      (continuous_const.sub (continuous_depth.div_const δ)))).continuousOn
  have hrad : ∀ e : Fin M → ℝ, extendZero N' (padTo k N' (padTo M k e)) =
      {p | p < k}.indicator (extendZero M e) := fun e ↦ by
    rw [extendZero_padTo_of_le hkN']
    funext p
    by_cases hp : p < k
    · simp only [extendZero, dif_pos hp, padTo_apply, indicator_of_mem (show p ∈ {p | p < k}
        from hp)]
    · simp [extendZero, hp]
  have hspare : ∀ e : Fin M → ℝ, extendZero N'
      (fun p : Fin N' ↦ spareSeq k N (c / 2) (extendZero M e) p) =
        spareSeq k N (c / 2) (extendZero M e) := fun e ↦ funext fun p ↦ by
    by_cases hp : p < N'
    · simp [extendZero, hp]
    · rw [spareSeq_eq_zero_of_le e (not_lt.1 hp)]
      simp [extendZero, hp]
  by_cases hdeep : ((l : ℝ) + 1) * depth s₀ < 1
  · have hq₀ : pushOut s₀ ∈ hyperplanes l := pushOut_mem hs₀C hdeep
    obtain ⟨U₁, hU₁, hq₀U, M₀, Ψσ, -, hΨσ, hrep⟩ := hσ.smooth j _ hq₀
    obtain ⟨Φ, hΦ, hΦf⟩ := hf.smooth j
    set L : Set (ExtSimplex l) := {s | ((l : ℝ) + 1) * depth s < 1}
    have hL : IsOpen L := isOpen_lt (continuous_const.mul continuous_depth) continuous_const
    set U : Set (ExtSimplex l) := O ∩ (L ∩ pushOut ⁻¹' U₁)
    have hU : IsOpen U := hO.inter (continuousOn_pushOut.isOpen_inter_preimage hL hU₁)
    have hsub : U ∩ simplexAndHyperplanes l ⊆ nearSimplex l := fun s hs ↦
      ⟨hs.2, fun i ↦ (hs.1.1 i).le⟩
    have hmap : MapsTo pushOut (U ∩ simplexAndHyperplanes l) (U₁ ∩ hyperplanes l) :=
      fun s hs ↦ ⟨hs.1.2.2, pushOut_mem hs.2 hs.1.2.1⟩
    have hpc : ContinuousOn pushOut (U ∩ simplexAndHyperplanes l) :=
      continuousOn_pushOut.mono fun s hs ↦ hs.1.2.1
    refine ⟨U, hU, ⟨hs₀, hdeep, hq₀U⟩, hsub, fun s e ↦
      blendWeight δ s • padTo N N' (Ψσ (pushOut s) (padTo M M₀ (Φ (pushOut s) e))) +
        ((1 - blendWeight δ s) • padTo k N' (padTo M k e) +
          depth s • fun p : Fin N' ↦ spareSeq k N (c / 2) (extendZero M e) p), ?_, ?_⟩
    · exact (((hΨσ.comp_param hpc hmap).comp ((hΦ.comp_param hpc (mapsTo_univ _ _)).comp_left
        (padTo M M₀))).comp_left (padTo N N')).smul (continuous_const.max
          (continuous_const.sub (continuous_depth.div_const δ))).continuousOn |>.add hrest
    intro s hs e he
    simp only [← add_assoc]
    rw [extendZero_combination, hrad, hspare, extendZero_padTo_of_le hNN']
    refine congrArg (· + _) (congrArg (· + _) ?_)
    by_cases h0 : blendWeight δ s = 0
    · rw [h0, zero_smul, zero_smul]
    obtain ⟨hd, -, -⟩ := hf.of_blendWeight_ne_zero (hsub hs) h0
    have hw := hf.mem s (hsub hs) hd j _ he
    rw [hΦf s (hsub hs) hd e he] at hw ⊢
    obtain ⟨hM₀, hrep'⟩ := hrep _ (hmap hs)
    obtain ⟨e', he'⟩ := hM₀ _ hw
    have heq : padTo M M₀ (Φ (pushOut s) e) = e' := by
      refine extendZero_injective M₀ ?_
      rw [extendZero_padTo fun p hp ↦ ?_, he']
      rw [he']
      exact dif_neg hp.not_gt
    rw [he'] at hw ⊢
    rw [(hrep' e' hw).1, heq]
  · have hge : δ < depth s₀ := not_le.1 fun h ↦ hdeep
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans_lt hf.δ_lt)
    refine ⟨O ∩ {s | δ < depth s}, hO.inter (isOpen_lt continuous_const continuous_depth),
      ⟨hs₀, hge⟩, fun s hs ↦ ⟨hs.2, fun i ↦ (hs.1.1 i).le⟩, _, hrest, fun s hs e _ ↦ ?_⟩
    have h0 : blendWeight δ s = 0 := by
      refine max_eq_left (sub_nonpos.2 ?_)
      rw [le_div_iff₀ hf.δ_pos, one_mul]
      exact hs.1.2.le
    rw [← zero_add ((1 - blendWeight δ s) • padTo k N' (padTo M k e)),
      ← zero_smul ℝ (0 : Fin N' → ℝ), extendZero_combination, hrad, hspare]
    simp [blend, h0]

/-- Off the hyperplanes a smooth family which gives the blend has injective derivatives on the
tangent spaces. -/
theorem eq_zero_of_fderiv_blend {s : ExtSimplex l} (hs : s ∈ simplexAndHyperplanes l)
    (hH : s ∉ hyperplanes l) {j : Fin (k + 1)} {G : (Fin M → ℝ) → Fin (spareBound k N M) → ℝ}
    (hG : ContDiff ℝ ∞ G) (hrep : ∀ e, extendZero M e ∈ doublePoints X j (u s) →
      blend N c δ σ f j s (extendZero M e) = extendZero (spareBound k N M) (G e))
    {e v : Fin M → ℝ}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ
      {e' | extendZero M e' ∈ doublePoints X j (u s)} e))
    (h0 : fderiv ℝ G e v = 0) : v = 0 := by
  set A : Set (Fin M → ℝ) := {e' | extendZero M e' ∈ doublePoints X j (u s)}
  have hs' := mem_nearSimplex_of_notMem hs hH
  have hd := depth_pos hs hH
  have hG' : DifferentiableAt ℝ G e := hG.differentiable (by simp) e
  -- a coordinate that agrees near the point with a function of one coordinate
  have key : ∀ (q : Fin (spareBound k N M)) (g : ℝ → ℝ) (p : Fin M), DifferentiableAt ℝ g (e p) →
      (∀ᶠ e' in 𝓝[A] e, G e' q = g (e' p)) → fderiv ℝ g (e p) (v p) = 0 := by
    intro q g p hg heq
    have hg' : DifferentiableAt ℝ (fun e' : Fin M → ℝ ↦ g (e' p)) e :=
      hg.comp e (differentiableAt_apply p e)
    have h1 := apply_eq_of_eventuallyEq_on (f := fun e' ↦ G e' q)
      (differentiableAt_pi.1 hG' q).hasFDerivAt hg'.hasFDerivAt
      (eventually_nhdsWithin_iff.1 heq) hv
    rwa [fderiv_apply hG' q,
      fderiv_fun_comp (f := fun e' : Fin M → ℝ ↦ e' p) (g := g) e hg (differentiableAt_apply p e),
      ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.comp_apply,
      fderiv_apply (differentiableAt_id) p, fderiv_fun_id, ContinuousLinearMap.comp_apply,
      eq_comm] at h1
  have hval : ∀ e' ∈ A, ∀ q : Fin (spareBound k N M),
      G e' q = blend N c δ σ f j s (extendZero M e') q := fun e' he' q ↦ by
    rw [hrep e' he']
    simp [extendZero, q.isLt]
  funext p
  have hp' : extendZero M e (p : ℕ) = e p := dif_pos p.isLt
  rcases lt_or_ge (p : ℕ) k with hp | hp
  swap
  · -- a body coordinate, through its copy
    have hb : spareSlot k N (.inl ((p : ℕ) - k)) < spareBound k N M :=
      spareSlot_lt_spareBound fun q hq ↦ by cases hq; omega
    have h1 := key ⟨_, hb⟩ (fun t ↦ depth s * t) p (differentiableAt_id.const_mul _)
      (eventually_of_mem self_mem_nhdsWithin fun e' he' ↦ by
        rw [hval e' he', hf.blend_apply_of_le hσ hs' he'
          (le_trans (Nat.le_add_right _ _) (le_spareSlot _)), spareSeq_slot, spareValue,
          Nat.add_sub_cancel' hp, extendZero, dif_pos p.isLt])
    rw [fderiv_const_mul differentiableAt_id, fderiv_fun_id] at h1
    simpa [hd.ne'] using h1
  rcases lt_or_ge (p : ℕ) (k - (j : ℕ)) with hpj | hpj
  swap
  · -- a coordinate which is not one of the stratum
    refine sub_eq_zero.1 ?_
    have h1 := apply_eq_of_eventuallyEq_on (differentiableAt_apply p e).hasFDerivAt
      (differentiableAt_const (0 : ℝ)).hasFDerivAt (Eventually.of_forall fun e' he' ↦ by
        have hn : (p : ℕ) ∉ stratumCoords k (j : ℕ) := by rintro (h | ⟨h, -⟩) <;> omega
        exact (dif_pos p.isLt).symm.trans ((hf.double s hs' j _ he').2 p hn)) hv
    rw [fderiv_apply (differentiableAt_id) p, fderiv_fun_id, fderiv_fun_const] at h1
    simpa using h1
  obtain ⟨i, hji, hip⟩ := exists_radialCoord_eq hpj
  have hc := hf.c_pos
  by_cases hlow : |e p| ≤ c / 2
  · -- within the width the coordinate itself
    have hb : (p : ℕ) < spareBound k N M := by simp only [spareBound]; omega
    have h1 := key ⟨p, hb⟩ id p differentiableAt_id (by
      have hev : ∀ᶠ e' in 𝓝[A] e, |e' p| < c := nhdsWithin_le_nhds
        ((isOpen_lt (continuous_apply p).abs continuous_const).mem_nhds
          (show |e p| < c by linarith))
      filter_upwards [hev, self_mem_nhdsWithin] with e' hlt he'
      have hval' : extendZero M e' (p : ℕ) = e' p := dif_pos p.isLt
      have := (hf.blend_radialCoord hσ hband hs' hji he').1 (by rw [hip, hval']; exact hlt)
      rw [hip, hval'] at this
      rw [hval e' he']
      exact this)
    rwa [fderiv_id, ContinuousLinearMap.id_apply] at h1
  · -- outside it, through the spare coordinate
    have hb : spareSlot k N (.inr i) < spareBound k N M :=
      spareSlot_lt_spareBound fun q hq ↦ by simp at hq
    have h1 := key ⟨_, hb⟩ (fun t ↦ depth s * beyond (c / 2) t) p
      (((contDiff_beyond _).differentiable (by simp) _).const_mul _)
      (eventually_of_mem self_mem_nhdsWithin fun e' he' ↦ by
        rw [hval e' he', hf.blend_apply_of_le hσ hs' he'
          (le_trans (Nat.le_add_right _ _) (le_spareSlot _)), spareSeq_slot, spareValue, hip,
          extendZero, dif_pos p.isLt])
    rw [fderiv_const_mul ((contDiff_beyond _).differentiable (by simp) _),
      smul_apply, smul_eq_mul, mul_eq_zero] at h1
    exact fderiv_beyond_eq_zero (by linarith) (not_le.1 hlow) (h1.resolve_left hd.ne')

omit hband in
/-- On the hyperplanes near the simplex a smooth family which gives the blend has injective
derivatives on the tangent spaces. -/
theorem eq_zero_of_fderiv_move {s : ExtSimplex l} (hs : s ∈ nearSimplex l)
    (hH : s ∈ hyperplanes l) {j : Fin (k + 1)} {G : (Fin M → ℝ) → Fin (spareBound k N M) → ℝ}
    (hG : ContDiff ℝ ∞ G) (hrep : ∀ e, extendZero M e ∈ doublePoints X j (u s) →
      blend N c δ σ f j s (extendZero M e) = extendZero (spareBound k N M) (G e))
    {e v : Fin M → ℝ} (he : extendZero M e ∈ doublePoints X j (u s))
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ
      {e' | extendZero M e' ∈ doublePoints X j (u s)} e))
    (h0 : fderiv ℝ G e v = 0) : v = 0 := by
  set A : Set (Fin M → ℝ) := {e' | extendZero M e' ∈ doublePoints X j (u s)}
  obtain ⟨U, -, hsU, M₀, Ψσ, -, hΨσ, hrep₀⟩ := hσ.smooth j s hH
  obtain ⟨hdom, hrep₁⟩ := hrep₀ s ⟨hsU, hH⟩
  have hNN' : N ≤ spareBound k N M := by simp only [spareBound]; omega
  have hpad : ∀ e' ∈ A, extendZero M₀ (padTo M M₀ e') = extendZero M e' := fun e' he' ↦ by
    obtain ⟨e₀, he₀⟩ := hdom _ he'
    refine extendZero_padTo fun p hp ↦ ?_
    rw [he₀]
    exact dif_neg hp.not_gt
  have hback : ∀ e' ∈ A, padTo M₀ M (padTo M M₀ e') = e' := fun e' he' ↦
    extendZero_injective M (by
      rw [extendZero_padTo fun p hp ↦ ?_, hpad e' he']
      rw [hpad e' he']
      exact dif_neg hp.not_gt)
  have hΨd : Differentiable ℝ (Ψσ s) := (hΨσ.1 s ⟨hsU, hH⟩).differentiable (by simp)
  have hpd : DifferentiableAt ℝ (fun e' : Fin M → ℝ ↦ padTo M M₀ e') e :=
    (padTo M M₀).differentiableAt
  have hin : DifferentiableAt ℝ (fun e' ↦ Ψσ s (padTo M M₀ e')) e := (hΨd _).comp e hpd
  have hd₁ : DifferentiableAt ℝ
      (fun e' : Fin M → ℝ ↦ padTo N (spareBound k N M) (Ψσ s (padTo M M₀ e'))) e :=
    (padTo N (spareBound k N M)).differentiableAt.comp e hin
  have h1 := apply_eq_of_eventuallyEq_on (hG.differentiable (by simp) e).hasFDerivAt
    hd₁.hasFDerivAt (Eventually.of_forall fun e' he' ↦ extendZero_injective _ (by
      rw [← hrep e' he', hf.blend_eq hs hH he', extendZero_padTo_of_le hNN', ← hpad e' he']
      exact (hrep₁ _ (by rw [hpad e' he']; exact he')).1)) hv
  rw [h0, fderiv_fun_comp (f := fun e' ↦ Ψσ s (padTo M M₀ e'))
      (g := padTo N (spareBound k N M)) e (padTo N (spareBound k N M)).differentiableAt hin,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_fun_comp (f := fun e' ↦ padTo M M₀ e') (g := Ψσ s) e (hΨd _) hpd,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply] at h1
  have h2 : fderiv ℝ (Ψσ s) (padTo M M₀ e) (padTo M M₀ v) = 0 := by
    rw [← padTo_padTo hNN' (fderiv ℝ (Ψσ s) (padTo M M₀ e) (padTo M M₀ v)), ← h1, map_zero]
  have hw : padTo M M₀ v = 0 := by
    refine (hrep₁ _ (by rw [hpad e he]; exact he)).2 _ ?_ h2
    refine map_mem_span_tangentConeAt (padTo M M₀) (M := A)
      (M' := {e' | extendZero M₀ e' ∈ doublePoints X j (u s)}) (fun e' he' ↦ ?_) hv
    show extendZero M₀ (padTo M M₀ e') ∈ doublePoints X j (u s)
    rw [hpad e' he']
    exact he'
  have hd₂ : DifferentiableAt ℝ (fun e' : Fin M → ℝ ↦ padTo M₀ M (padTo M M₀ e')) e :=
    (padTo M₀ M).differentiableAt.comp e hpd
  have h3 := apply_eq_of_eventuallyEq_on hd₂.hasFDerivAt differentiableAt_id.hasFDerivAt
    (Eventually.of_forall fun e' he' ↦ hback e' he') hv
  rwa [fderiv_id, fderiv_fun_comp (f := fun e' ↦ padTo M M₀ e') (g := padTo M₀ M) e
    (padTo M₀ M).differentiableAt hpd, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, hw, map_zero, ContinuousLinearMap.id_apply, eq_comm] at h3

end IsFootData

/-- **The blend is a move.** Feet near the hyperplanes within the width of the bands of a move
over them give a move over the simplex and the hyperplanes which is the given one over them. -/
theorem IsFootData.exists_move (hf : IsFootData X u M c δ f)
    (hσ : IsMove X u (hyperplanes l) N σ) (hε : ContinuousOn ε (hyperplanes l))
    (hε0 : ∀ s ∈ hyperplanes l, 0 < ε s)
    (hbands : IsBandWidth X u (hyperplanes l) σ ε)
    (hle : ∀ s ∈ nearSimplex l, s ∈ hyperplanes l → c ≤ ε s) :
    ∃ N' σ', IsMove X u (simplexAndHyperplanes l) N' σ' ∧
      ∀ j, ∀ s ∈ hyperplanes l, ∀ x ∈ doublePoints X j (u s), σ' j s x = σ j s x := by
  have hband : IsBandWidth X u (nearSimplex l ∩ hyperplanes l) σ fun _ ↦ c :=
    IsBandWidth.mono (ε := ε) (fun t ht ↦ hbands t ht.2) fun t ht ↦ hle t ht.1 ht.2
  set N' := spareBound k N M
  have hNN' : N ≤ N' := by simp only [N', spareBound]; omega
  have hc := hf.c_pos
  set τ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ := fun j s x ↦
    if s ∈ hyperplanes l then σ j s x else blend N c δ σ f j s x
  have hτH : ∀ {s}, s ∈ hyperplanes l → ∀ j, τ j s = σ j s := fun hs j ↦ funext fun x ↦ if_pos hs
  have hτC : ∀ {s}, s ∉ hyperplanes l → ∀ j, τ j s = blend N c δ σ f j s :=
    fun hs j ↦ funext fun x ↦ if_neg hs
  have hτnear : ∀ {s}, s ∈ nearSimplex l → ∀ j, ∀ x ∈ doublePoints X j (u s),
      τ j s x = blend N c δ σ f j s x := fun {s} hs j x hx ↦ by
    by_cases hH : s ∈ hyperplanes l
    · rw [hτH hH, hf.blend_eq hs hH hx]
    · rw [hτC hH]
  refine ⟨N', τ, ⟨by simp only [N', spareBound]; omega, fun j s₀ hs₀ ↦ ?_, fun j s hs ↦ ?_,
    fun j s hs x hx p hp ↦ ?_, ?_, fun j s hs x hx p hp ↦ ?_, fun j s hs x hx p hp hpos ↦ ?_,
    ?_⟩, fun j s hs x _ ↦ by rw [hτH hs]⟩
  · by_cases hfar : ∀ i, -1 < s₀.1 i
    · obtain ⟨U, hU, hsU, hsub, Ψ, hΨ, hrep⟩ := hf.exists_smooth_blend hσ hfar hs₀ j
      refine ⟨U, hU, hsU, M, Ψ, hf.le, hΨ, fun s hs ↦ ⟨fun x hx ↦ ?_, fun e he ↦ ⟨?_, ?_⟩⟩⟩
      · exact (hf.double s (hsub hs) j x hx).1
      · rw [hτnear (hsub hs) j _ he, hrep s hs e he]
      · intro v hv h0
        by_cases hH : s ∈ hyperplanes l
        · exact hf.eq_zero_of_fderiv_move hσ (hsub hs) hH (hΨ.1 s hs) (hrep s hs) he hv h0
        · exact hf.eq_zero_of_fderiv_blend hσ hband hs.2 hH (hΨ.1 s hs) (hrep s hs) hv h0
    · push Not at hfar
      obtain ⟨i₀, hi₀⟩ := hfar
      have hH₀ : s₀ ∈ hyperplanes l := hs₀.resolve_left fun h ↦ by
        have : (0 : ℝ) ≤ s₀.1 i₀ := h i₀
        linarith
      obtain ⟨U, hU, hsU, M₀, Ψ, hkM, hΨ, hrep⟩ := hσ.smooth j s₀ hH₀
      set V : Set (ExtSimplex l) := {s | s.1 i₀ < 0}
      have hsub : U ∩ V ∩ simplexAndHyperplanes l ⊆ U ∩ hyperplanes l := fun s hs ↦
        ⟨hs.1.1, hs.2.resolve_left fun h ↦ (h i₀).not_gt hs.1.2⟩
      refine ⟨U ∩ V, hU.inter (isOpen_lt ((continuous_apply i₀).comp continuous_subtype_val)
        continuous_const), ⟨hsU, show s₀.1 i₀ < 0 by linarith⟩, M₀,
        fun s e ↦ padTo N N' (Ψ s e), hkM, (hΨ.mono hsub).comp_left _, fun s hs ↦ ?_⟩
      obtain ⟨hdom, hrep'⟩ := hrep s (hsub hs)
      refine ⟨hdom, fun e he ↦ ⟨?_, fun v hv h0 ↦ ?_⟩⟩
      · rw [hτH (hsub hs).2, extendZero_padTo_of_le hNN']
        exact (hrep' e he).1
      · refine (hrep' e he).2 v hv ?_
        rw [fderiv_fun_comp (f := Ψ s) (g := padTo N N') e (padTo N N').differentiableAt
          ((hΨ.1 s (hsub hs)).differentiable (by simp) e), ContinuousLinearMap.fderiv,
          ContinuousLinearMap.comp_apply] at h0
        rw [← padTo_padTo hNN' (fderiv ℝ (Ψ s) e v), h0, map_zero]
  · by_cases hH : s ∈ hyperplanes l
    · rw [hτH hH]
      exact hσ.injOn j s hH
    · rw [hτC hH]
      exact hf.blend_injOn hσ hband hs hH j
  · by_cases hH : s ∈ hyperplanes l
    · rw [hτH hH]
      exact hσ.support j s hH x hx p (hp.imp_right hNN'.trans)
    rw [hτC hH]
    have hs' := mem_nearSimplex_of_notMem hs hH
    obtain ⟨⟨e, rfl⟩, hsupp⟩ := hf.double s hs' j x hx
    have h1 : spareSeq k N (c / 2) (extendZero M e) p = 0 := by
      rcases hp with hp | hp
      · exact spareSeq_eq_zero (by linarith) (by omega) hsupp hp
      · exact spareSeq_eq_zero_of_le e hp
    have h2 : {p | p < k}.indicator (extendZero M e) p = 0 := by
      by_cases hpk : p < k
      · rw [indicator_of_mem (s := {q : ℕ | q < k}) hpk]
        refine hsupp p fun hmem ↦ ?_
        rcases hp with hp | hp
        · refine hp ⟨hmem, ?_⟩
          rintro ⟨q, rfl⟩
          exact absurd hpk (Nat.le_add_right _ _).not_gt
        · have : k ≤ N' := by simp only [N', spareBound]; omega
          omega
      · exact indicator_of_notMem (s := {q : ℕ | q < k}) hpk _
    have h3 : blendWeight δ s * σ j (pushOut s) (f j (pushOut s) (extendZero M e)) p = 0 := by
      by_cases h0 : blendWeight δ s = 0
      · rw [h0, zero_mul]
      obtain ⟨hd, hH', -⟩ := hf.of_blendWeight_ne_zero hs' h0
      rw [hσ.support j _ hH' _ (hf.mem s hs' hd j _ hx) p (hp.imp_right hNN'.trans), mul_zero]
    simp [blend, h1, h2, h3]
  · obtain ⟨R, hR⟩ := hσ.bounded
    obtain ⟨B, hB⟩ := hf.bound
    refine ⟨|R| + (2 * |B| + 1), fun j s hs x hx p ↦ ?_⟩
    by_cases hH : s ∈ hyperplanes l
    · rw [hτH hH]
      have := hR j s hH x hx p
      linarith [le_abs_self R, abs_nonneg B]
    rw [hτC hH]
    have hs' := mem_nearSimplex_of_notMem hs hH
    obtain ⟨hχ0, hχ1⟩ := hf.blendWeight_mem s
    have h1 : |blendWeight δ s * σ j (pushOut s) (f j (pushOut s) x) p| ≤ |R| := by
      by_cases h0 : blendWeight δ s = 0
      · simp [h0]
      obtain ⟨hd, hH', -⟩ := hf.of_blendWeight_ne_zero hs' h0
      rw [abs_mul, abs_of_nonneg hχ0]
      calc blendWeight δ s * |σ j (pushOut s) (f j (pushOut s) x) p|
          ≤ 1 * |R| := mul_le_mul hχ1
            ((hR j _ hH' _ (hf.mem s hs' hd j x hx) p).trans (le_abs_self R)) (abs_nonneg _)
            zero_le_one
        _ = |R| := one_mul _
    have hxB : ∀ p, |x p| ≤ |B| := fun p ↦ (hB s hs' j x hx p).trans (le_abs_self B)
    have h2 : |(1 - blendWeight δ s) * {p | p < k}.indicator x p| ≤ |B| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - blendWeight δ s)]
      refine le_trans (mul_le_mul (by linarith : 1 - blendWeight δ s ≤ 1) ?_ (abs_nonneg _)
        zero_le_one) (one_mul _).le
      by_cases hp : p < k <;> simp [hp, hxB p]
    have h3 : |depth s * spareSeq k N (c / 2) x p| ≤ |B| + 1 := by
      rw [abs_mul, abs_of_nonneg (depth_nonneg s)]
      refine le_trans (mul_le_mul (depth_le_one s) ?_ (abs_nonneg _) zero_le_one) (one_mul _).le
      exact abs_spareSeq_le (by linarith [abs_nonneg B]) (fun p ↦ (hxB p).trans (by linarith)) p
    show |blend N c δ σ f j s x p| ≤ _
    simp only [blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (abs_add_three _ _ _).trans (by linarith)
  · by_cases hH : s ∈ hyperplanes l
    · rw [hτH hH]
      exact hσ.flip j s hH x hx p hp
    · rw [hτC hH]
      exact hf.blend_flip hσ (mem_nearSimplex_of_notMem hs hH) hx hp
  · by_cases hH : s ∈ hyperplanes l
    · rw [hτH hH]
      exact hσ.sign j s hH x hx p hp hpos
    rw [hτC hH]
    obtain ⟨i, hji, rfl⟩ := exists_radialCoord_eq hp
    obtain ⟨hin, hout⟩ :=
      hf.blend_radialCoord hσ hband (mem_nearSimplex_of_notMem hs hH) hji hx
    rcases lt_or_ge |x (radialCoord k i)| c with hlt | hge
    · rwa [hin hlt]
    · exact (pos_of_mul_pos_right (hout hge).2 hpos).le
  refine ⟨fun s ↦ if s ∈ hyperplanes l then min (c / 2) (ε s) else c / 2, ?_, fun s hs ↦ ?_,
    fun s hs ↦ ?_⟩
  · have hcl : IsClosed (hyperplanes l) := by
      rw [hyperplanes, ofPred_exists]
      exact isClosed_iUnion_of_finite fun j ↦
        isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
    have hcl' : IsClosed {s : ExtSimplex l | ∀ j, 0 ≤ s.1 j} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j ↦
        isClosed_le continuous_const ((continuous_apply j).comp continuous_subtype_val)
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl' hcl
    · refine (continuousOn_const (c := c / 2)).congr fun s hs ↦ ?_
      split_ifs with hH
      · exact min_eq_left (by
          linarith [hle s ⟨Or.inl hs, fun j ↦ le_trans (by norm_num) (hs j)⟩ hH])
      · rfl
    · exact (continuousOn_const.inf hε).congr fun s hs ↦ if_pos hs
  · show 0 < if s ∈ hyperplanes l then min (c / 2) (ε s) else c / 2
    split_ifs with hH
    · exact lt_min (by linarith) (hε0 s hH)
    · linarith
  · by_cases hH : s ∈ hyperplanes l
    · simp only [if_pos hH, hτH hH]
      exact (hbands.mono (ε' := fun s ↦ min (c / 2) (ε s)) fun t _ ↦ min_le_right _ _) s hH
    · simp only [if_neg hH, hτC hH]
      exact hf.isBandWidth_blend hσ hband s (mem_nearSimplex_of_notMem hs hH)

end CobordismSingularities.StrataSmoothing

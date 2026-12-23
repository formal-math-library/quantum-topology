/-
Moving a polygon in regular position vertically to an arbitrarily far place by few slides.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Image
import Mathlib.Data.Finset.Sort

/-!
# Translating a polygon far away

An embedded polygon in regular position is translated vertically by moving one vertex at a time.
The polygon is first subdivided, so that short pieces isolate the crossings of the shadow.  All
vertices next to an over passage are raised before all the others; at every moment the upper point
of a crossing is then raised at least as much as the lower one, so the polygon stays embedded.

## Main results

* `LowDimensionalTopology.Tower.exists_slides_translate`: a subdivision of the polygon, with a prescribed
  number of pieces on every edge, is taken by one slide for each of its vertices to a translate
  all of whose points are as far from the origin as required.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

namespace Translation

/-- An edge is cut into `r` pieces isolating finitely many of its points: with `P a j` the cuts,
a piece containing one of the points `s` lies within `δ` of it, and no number is within `δ` of two
of the points or of a point and an end of the edge. -/
theorem exists_breakPoints {α : Type*} [Finite α] (T : α → Finset ℝ)
    (hT : ∀ a, ∀ s ∈ T a, s ∈ Ioo (0 : ℝ) 1) {r : ℕ} (hr : ∀ a, 2 * (T a).card + 1 ≤ r) :
    ∃ (δ : ℝ) (P : α → ℕ → ℝ),
      (∀ a, P a 0 = 0) ∧ (∀ a, P a r = 1) ∧ (∀ a, StrictMonoOn (P a) (Iic r)) ∧
      (∀ a, ∀ s ∈ T a, δ < s ∧ s + δ < 1) ∧
      (∀ a, ∀ s ∈ T a, ∀ s' ∈ T a, ∀ x, |x - s| ≤ δ → |x - s'| ≤ δ → s = s') ∧
      ∀ a, ∀ j < r, ∀ s ∈ T a, s ∈ Icc (P a j) (P a (j + 1)) →
        |P a j - s| ≤ δ ∧ |P a (j + 1) - s| ≤ δ := by
  classical
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ a, ∀ s ∈ T a, δ < s ∧ δ < 1 - s ∧ ∀ s' ∈ T a, s ≠ s' → δ < |s - s'| / 2 := by
    have hlt : ∀ c : ℝ, 0 < c → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < c := fun c hc =>
      (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
    refine Filter.eventually_all.2 fun a => (Filter.eventually_all_finset _).2 fun s hs => ?_
    refine (hlt _ (hT a s hs).1).and ((hlt _ (sub_pos.2 (hT a s hs).2)).and ?_)
    refine (Filter.eventually_all_finset _).2 fun s' _ => ?_
    by_cases h : s = s'
    · exact Filter.Eventually.of_forall fun δ hne => absurd h hne
    · have hpos : 0 < |s - s'| / 2 := by
        have := abs_pos.2 (sub_ne_zero.2 h)
        linarith
      exact (hlt _ hpos).mono fun δ hδ _ => hδ
  obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hδ0 : 0 < δ := hδ0
  -- the cuts contain both ends and the points at distance `δ` from the given ones
  have hQ : ∀ a, ∃ Q : Finset ℝ, Q.card = r + 1 ∧ (Q : Set ℝ) ⊆ Icc 0 1 ∧ 0 ∈ Q ∧ 1 ∈ Q ∧
      ∀ s ∈ T a, s - δ ∈ Q ∧ s + δ ∈ Q := by
    intro a
    set Q₀ : Finset ℝ := {0, 1} ∪ (T a).image (· - δ) ∪ (T a).image (· + δ) with hQ₀
    have hsub : (Q₀ : Set ℝ) ⊆ Icc 0 1 := by
      intro x hx
      simp only [hQ₀, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
        mem_union, mem_insert_iff, mem_singleton_iff, mem_image, Finset.mem_coe] at hx
      rcases hx with ((rfl | rfl) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨by linarith [(hδ a s hs).1], by linarith [(hT a s hs).2]⟩
      · exact ⟨by linarith [(hT a s hs).1], by linarith [(hδ a s hs).2.1]⟩
    have hcard : Q₀.card ≤ r + 1 := by
      have h1 := Finset.card_union_le ({0, 1} ∪ (T a).image (· - δ)) ((T a).image (· + δ))
      have h2 := Finset.card_union_le ({0, 1} : Finset ℝ) ((T a).image (· - δ))
      have h3 : ((T a).image (· - δ)).card ≤ (T a).card := Finset.card_image_le
      have h4 : ((T a).image (· + δ)).card ≤ (T a).card := Finset.card_image_le
      have h5 : ({0, 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
      have := hr a
      rw [hQ₀]
      omega
    obtain ⟨Q, hQ₁, hQ₂, hQ₃⟩ := (Icc_infinite (zero_lt_one (α := ℝ))).exists_superset_ncard_eq
      hsub Q₀.finite_toSet (k := r + 1) (by rwa [Set.ncard_coe_finset])
    have hfin : Q.Finite := Set.finite_of_ncard_pos (by omega)
    have hmem : ∀ x ∈ Q₀, x ∈ hfin.toFinset := fun x hx => hfin.mem_toFinset.2 (hQ₁ hx)
    refine ⟨hfin.toFinset, by rw [← hQ₃, Set.ncard_eq_toFinset_card Q hfin], by simpa using hQ₂,
      hmem 0 (by simp [hQ₀]), hmem 1 (by simp [hQ₀]), fun s hs =>
        ⟨hmem _ ?_, hmem _ ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => x + δ) hs)
  choose Q hcard hsub h0 h1 hmem using hQ
  obtain ⟨P, hP⟩ : ∃ P : α → ℕ → ℝ,
      ∀ a (i : Fin (r + 1)), P a i = (Q a).orderEmbOfFin (hcard a) i :=
    ⟨fun a j => if h : j < r + 1 then (Q a).orderEmbOfFin (hcard a) ⟨j, h⟩ else 0,
      fun a i => by simp [i.isLt]⟩
  have hmono : ∀ a, StrictMonoOn (P a) (Iic r) := by
    intro a i hi j hj hij
    rw [mem_Iic] at hi hj
    rw [show P a i = _ from hP a ⟨i, by omega⟩, show P a j = _ from hP a ⟨j, by omega⟩]
    exact ((Q a).orderEmbOfFin (hcard a)).strictMono hij
  have hidx : ∀ a, ∀ x ∈ Q a, ∃ i ≤ r, P a i = x := by
    intro a x hx
    have hr' : x ∈ range ((Q a).orderEmbOfFin (hcard a)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, hi⟩ := hr'
    exact ⟨i, by omega, (hP a i).trans hi⟩
  have hIcc : ∀ a, ∀ i ≤ r, P a i ∈ Icc (0 : ℝ) 1 := fun a i hi => by
    rw [show P a i = _ from hP a ⟨i, by omega⟩]
    exact hsub a (Finset.orderEmbOfFin_mem _ _ _)
  refine ⟨δ, P, fun a => ?_, fun a => ?_, hmono, fun a s hs => ⟨(hδ a s hs).1,
    by linarith [(hδ a s hs).2.1]⟩, ?_, ?_⟩
  · obtain ⟨i, hi, hi0⟩ := hidx a 0 (h0 a)
    refine le_antisymm (hi0 ▸ ?_) (hIcc a 0 (Nat.zero_le r)).1
    exact (hmono a).monotoneOn (Nat.zero_le r) hi (Nat.zero_le i)
  · obtain ⟨i, hi, hi1⟩ := hidx a 1 (h1 a)
    refine le_antisymm (hIcc a r le_rfl).2 (hi1 ▸ ?_)
    exact (hmono a).monotoneOn hi (le_refl r) hi
  · intro a s hs s' hs' x hx hx'
    by_contra hne
    have h := (hδ a s hs).2.2 s' hs' hne
    have htri := abs_sub_le s x s'
    rw [abs_sub_comm s x] at htri
    linarith
  · intro a j hj s hs hjs
    obtain ⟨i₁, hi₁, e₁⟩ := hidx a _ (hmem a s hs).1
    obtain ⟨i₂, hi₂, e₂⟩ := hidx a _ (hmem a s hs).2
    have hle₁ : i₁ ≤ j := by
      by_contra hlt
      have := (hmono a).monotoneOn (show j + 1 ∈ Iic r from hj) hi₁ (by omega)
      linarith [hjs.2]
    have hle₂ : j + 1 ≤ i₂ := by
      by_contra hlt
      have := (hmono a).monotoneOn hi₂ (show j ∈ Iic r from hj.le) (by omega)
      linarith [hjs.1]
    have g₁ := (hmono a).monotoneOn hi₁ (show j ∈ Iic r from hj.le) hle₁
    have g₂ := (hmono a).monotoneOn (show j + 1 ∈ Iic r from hj) hi₂ hle₂
    exact ⟨abs_sub_le_iff.2 ⟨by linarith [hjs.1], by linarith⟩,
      abs_sub_le_iff.2 ⟨by linarith, by linarith [hjs.2]⟩⟩

/-- A subdivision of a configuration in regular position is raised by heights `f` without
self-intersection, when the heights on a set `O` are at least those outside it and, at every
crossing, the two ends of the upper piece are in `O` and those of the lower piece are not. -/
theorem isEmbedded_raise {ι ι' : Type*} {next : ι → ι} {next' : ι' → ι'}
    {v : ι → EuclideanSpace ℝ (Fin 3)} (hr : Regular next v) (he : IsEmbedded next v)
    (A : ι' → ι) (p q : ι' → ℝ) (O : ι' → Prop) (hp : ∀ x, 0 ≤ p x) (hpq : ∀ x, p x < q x)
    (hq : ∀ x, q x ≤ 1)
    (hdisj : ∀ x y σ, A x = A y → σ ∈ Ico (p x) (q x) → σ ∈ Ico (p y) (q y) → x = y)
    (hO : ∀ x y, ∀ σ ∈ Ico (p x) (q x), ∀ τ ∈ Ico (p y) (q y),
      ShadowEq (edgePoint next v (A x) σ) (edgePoint next v (A y) τ) →
      edgePoint next v (A y) τ 2 < edgePoint next v (A x) σ 2 →
        (O x ∧ O (next' x)) ∧ ¬ O y ∧ ¬ O (next' y))
    (f : ι' → ℝ) (hf : ∀ x y, O x → ¬ O y → f y ≤ f x) {w : ι' → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ x, w x = edgePoint next v (A x) (p x) + f x • EuclideanSpace.single 2 1)
    (hw' : ∀ x, w (next' x) =
      edgePoint next v (A x) (q x) + f (next' x) • EuclideanSpace.single 2 1) :
    IsEmbedded next' w := by
  intro x y u hu u' hu' heq
  have hpt : ∀ z t, edgePoint next' w z t =
      edgePoint next v (A z) ((1 - t) * p z + t * q z) +
        ((1 - t) * f z + t * f (next' z)) • EuclideanSpace.single 2 1 := by
    intro z t
    rw [edgePoint, hw, hw']
    simp only [edgePoint]
    module
  have hmem : ∀ z, ∀ t ∈ Ico (0 : ℝ) 1, (1 - t) * p z + t * q z ∈ Ico (p z) (q z) :=
    fun z t ht => ⟨by nlinarith [hpq z, ht.1], by nlinarith [hpq z, ht.2]⟩
  rw [hpt, hpt] at heq
  have hσ := hmem x u hu
  have hτ := hmem y u' hu'
  set σ := (1 - u) * p x + u * q x with hσd
  set τ := (1 - u') * p y + u' * q y with hτd
  have hc : ∀ i, edgePoint next v (A x) σ i +
      ((1 - u) * f x + u * f (next' x)) * (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) i =
      edgePoint next v (A y) τ i +
      ((1 - u') * f y + u' * f (next' y)) *
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) i := fun i => by
    simpa using congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P i) heq
  have hsh : ShadowEq (edgePoint next v (A x) σ) (edgePoint next v (A y) τ) :=
    ⟨by simpa using hc 0, by simpa using hc 1⟩
  have hz : edgePoint next v (A x) σ 2 + ((1 - u) * f x + u * f (next' x)) =
      edgePoint next v (A y) τ 2 + ((1 - u') * f y + u' * f (next' y)) := by
    simpa using hc 2
  have hσI : σ ∈ Ico (0 : ℝ) 1 := ⟨(hp x).trans hσ.1, hσ.2.trans_le (hq x)⟩
  have hτI : τ ∈ Ico (0 : ℝ) 1 := ⟨(hp y).trans hτ.1, hτ.2.trans_le (hq y)⟩
  rcases hr.pair (A x) (A y) σ hσI τ hτI hsh with ⟨hA, hστ⟩ | ⟨-, -, hd⟩
  · obtain rfl := hdisj x y σ hA hσ (hστ ▸ hτ)
    refine ⟨rfl, mul_right_cancel₀ (sub_ne_zero.2 (hpq x).ne') ?_⟩
    rw [hσd, hτd] at hστ
    linarith
  · exfalso
    have key : ∀ a b, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, O a ∧ O (next' a) →
        ¬ O b ∧ ¬ O (next' b) →
        (1 - t) * f b + t * f (next' b) ≤ (1 - s) * f a + s * f (next' a) := by
      rintro a b s hs t ht ⟨ha, ha'⟩ ⟨hb, hb'⟩
      nlinarith [hf a b ha hb, hf a _ ha hb', hf _ b ha' hb, hf _ _ ha' hb', hs.1, hs.2, ht.1,
        ht.2, mul_nonneg hs.1 ht.1, mul_nonneg (sub_nonneg.2 hs.2.le) (sub_nonneg.2 ht.2.le),
        mul_nonneg hs.1 (sub_nonneg.2 ht.2.le), mul_nonneg (sub_nonneg.2 hs.2.le) ht.1]
    rcases lt_trichotomy (edgePoint next v (A y) τ 2) (edgePoint next v (A x) σ 2) with h | h | h
    · obtain ⟨h₁, h₂⟩ := hO x y σ hσ τ hτ hsh h
      linarith [key x y u hu u' hu' h₁ h₂]
    · have hP : edgePoint next v (A x) σ = edgePoint next v (A y) τ := by
        ext i
        fin_cases i
        · exact hsh.1
        · exact hsh.2
        · exact h.symm
      rw [(he _ _ σ hσI τ hτI hP).1, hdet_self] at hd
      exact hd rfl
    · obtain ⟨h₁, h₂⟩ := hO y x τ hτ σ hσ (shadowEq_comm.1 hsh) h
      linarith [key y x u' hu' u hu h₁ h₂]

/-- A configuration which stays embedded when raised along `e` by any heights that are at least as
large on `O` as outside it is translated along `e` by one slide for each vertex. -/
theorem exists_slides_raise {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {next : ι → ι} {w : ι → E} (e : E) (O : ι → Prop)
    (h : ∀ f : ι → ℝ, (∀ x y, O x → ¬ O y → f y ≤ f x) →
      IsEmbedded next fun x => w x + f x • e)
    {Z : ℝ} (hZ : 0 ≤ Z) :
    ∃ u : Fin (Fintype.card ι + 1) → ι → E, u 0 = w ∧
      u (Fin.last _) = (fun x => w x + Z • e) ∧
      ∀ i : Fin (Fintype.card ι), Slide next (u i.castSucc) (u i.succ) := by
  classical
  -- an order of the vertices with those of `O` first
  let g : ι ≃ Fin (Fintype.card ι) :=
    ((Equiv.sumCompl O).symm.trans ((Equiv.sumCongr (Fintype.equivFin {x // O x})
      (Fintype.equivFin {x // ¬ O x})).trans finSumFinEquiv)).trans
        (finCongr (by rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl O)))
  have hg : ∀ x y, O x → ¬ O y → (g x : ℕ) < g y := fun x y hx hy => by
    simp only [g, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
      Equiv.sumCompl_symm_apply_of_neg hy, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, Fin.val_natAdd]
    omega
  refine ⟨fun n x => w x + (if (g x : ℕ) < n then Z else 0) • e, by simp, ?_, fun i => ?_⟩
  · funext x
    simp
  refine ⟨g.symm i, w (g.symm i) + Z • e, ?_, fun τ hτ => ?_⟩
  · funext x
    by_cases hx : x = g.symm i
    · subst hx
      simp
    · rw [Function.update_of_ne hx]
      have hne : (g x : ℕ) ≠ i := fun hh => hx (g.eq_symm_apply.2 (Fin.ext hh))
      have hiff : (g x : ℕ) < (i.succ : ℕ) ↔ (g x : ℕ) < (i.castSucc : ℕ) := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [hiff]
  · let φ : ℕ → ℝ := fun n => if n < i then Z else if n = i then τ * Z else 0
    have hφ : ∀ a b : ℕ, a < b → φ b ≤ φ a := by
      intro a b hab
      simp only [φ]
      split_ifs <;> first | omega | nlinarith [hτ.1, hτ.2]
    convert h (fun x => φ (g x)) (fun x y hx hy => hφ _ _ (hg x y hx hy)) using 1
    funext x
    by_cases hx : x = g.symm i
    · subst hx
      simp only [φ, Function.update_self, Equiv.apply_symm_apply, Fin.val_castSucc, lt_irrefl,
        if_false, if_true]
      module
    · rw [Function.update_of_ne hx]
      have hne : (g x : ℕ) ≠ i := fun hh => hx (g.eq_symm_apply.2 (Fin.ext hh))
      simp only [φ, Fin.val_castSucc, if_neg hne]

/-- The quotient and the remainder by `r` of the successor of an integer. -/
theorem ediv_emod_add_one {r : ℕ} (hr : 0 < r) (K : ℤ) :
    (K % r + 1 < r ∧ (K + 1) / r = K / r ∧ (K + 1) % r = K % r + 1) ∨
      (K % r + 1 = r ∧ (K + 1) / r = K / r + 1 ∧ (K + 1) % r = 0) := by
  have hrz : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 := Int.emod_lt_of_pos K (show (0 : ℤ) < r by exact_mod_cast hr)
  have h0 := Int.emod_nonneg K hrz
  have hK : K + 1 = (K % r + 1) + r * (K / r) := by linarith [Int.emod_add_mul_ediv K r]
  rcases (show K % r + 1 < r ∨ K % r + 1 = r by omega) with h | h
  · refine Or.inl ⟨h, ?_, ?_⟩
    · rw [hK, Int.add_mul_ediv_left _ _ hrz, Int.ediv_eq_zero_of_lt (by omega) h, zero_add]
    · rw [hK, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) h]
  · refine Or.inr ⟨h, ?_, ?_⟩
    · rw [hK, h, Int.add_mul_ediv_left _ _ hrz, Int.ediv_self hrz, add_comm]
    · rw [hK, h, Int.add_mul_emod_self_left, Int.emod_self]

/-- The piecewise linear interpolation of a strictly increasing sequence is strictly increasing. -/
theorem strictMono_polyPath {q : ℤ → ℝ} (hq : ∀ K, q K < q (K + 1)) :
    StrictMono (polyPath q) := by
  have hm : Monotone q := (strictMono_int_of_lt_succ hq).monotone
  intro x y hxy
  have hx := Int.fract_lt_one x
  have hy := Int.fract_nonneg y
  simp only [polyPath, smul_eq_mul]
  rcases (Int.floor_le_floor hxy.le).eq_or_lt with h | h
  · have hfr : Int.fract x < Int.fract y := by
      rw [Int.fract, Int.fract, h]
      linarith
    rw [h]
    nlinarith [hq ⌊y⌋]
  · nlinarith [hq ⌊x⌋, hq ⌊y⌋, hm (show ⌊x⌋ + 1 ≤ ⌊y⌋ by omega)]

end Translation

open Translation

variable {k m : ℕ}

/-- **A polygon is translated far away by few slides.**  For an embedded polygon in regular
position and `r` at least `(k * m + 2) ^ 4`, some subdivision with `r` times as many vertices is
taken by polynomially many slides to its translate by a vector `c`, and the translate of the
polygon by `c` avoids the ball of radius `R`. -/
theorem exists_slides_translate [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbedded (cyclicNext (Fin k) m) v)
    (hv : Regular (cyclicNext (Fin k) m) v) (R : ℝ) (r : ℕ) [NeZero (r * m)]
    (hr : (k * m + 2) ^ 4 ≤ r) :
    ∃ (c : EuclideanSpace ℝ (Fin 3)) (v' : Fin k × ZMod (r * m) → EuclideanSpace ℝ (Fin 3)) (S : ℕ)
      (u : Fin (S + 1) → Fin k × ZMod (r * m) → EuclideanSpace ℝ (Fin 3)),
      S ≤ (r * (k * m) + 2) ^ 4 ∧ IsImage id v v' ∧ u 0 = v' ∧
      u (Fin.last S) = (fun a => v' a + c) ∧
      (∀ i : Fin S, Slide (cyclicNext (Fin k) (r * m)) (u i.castSucc) (u i.succ)) ∧
      ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, R ≤ ‖edgePoint (cyclicNext (Fin k) m) v a t + c‖ := by
  classical
  have hr2 : 2 * (k * m) + 1 ≤ r := by
    have : (k * m + 2) ^ 2 ≤ (k * m + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hr0 : 0 < r := by omega
  have hrz : (r : ℤ) ≠ 0 := by exact_mod_cast hr0.ne'
  set nx := cyclicNext (Fin k) m
  set nx' := cyclicNext (Fin k) (r * m)
  -- the crossing parameters and the cuts
  let T : Fin k × ZMod m → Finset ℝ := fun a =>
    (Finset.univ.image (crossParam nx v a)).filter (· ∈ Ioo 0 1)
  have hT : ∀ a, 2 * (T a).card + 1 ≤ r := by
    intro a
    have h1 : (T a).card ≤ (Finset.univ.image (crossParam nx v a)).card := Finset.card_filter_le _ _
    have h2 : (Finset.univ.image (crossParam nx v a)).card ≤ k * m :=
      Finset.card_image_le.trans (by simp)
    omega
  obtain ⟨δ, P, hP0, hP1, hPm, hδ, hsep, hnear⟩ :=
    exists_breakPoints T (fun a s hs => (Finset.mem_filter.1 hs).2) hT
  -- over passages
  let Over : Fin k × ZMod m → ℝ → Prop := fun a s => s ∈ Ico (0 : ℝ) 1 ∧
    ∃ b, ∃ t ∈ Ico (0 : ℝ) 1, ShadowEq (edgePoint nx v a s) (edgePoint nx v b t) ∧
      edgePoint nx v b t 2 < edgePoint nx v a s 2
  have hcross : ∀ a b, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      ShadowEq (edgePoint nx v a s) (edgePoint nx v b t) →
      edgePoint nx v b t 2 ≠ edgePoint nx v a s 2 → a ≠ b ∧ s ∈ T a := by
    intro a b s hs t ht hsh hne
    rcases hv.pair a b s hs t ht hsh with ⟨rfl, rfl⟩ | ⟨hs0, -, hd⟩
    · exact absurd rfl hne
    · refine ⟨fun h => hd (by rw [h, hdet_self]), Finset.mem_filter.2 ⟨?_, hs0, hs.2⟩⟩
      rw [eq_crossParam_of_shadowEq hsh hd]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hOverT : ∀ a s, Over a s → s ∈ T a := by
    rintro a s ⟨hs, b, t, ht, hsh, hlt⟩
    exact (hcross a b s hs t ht hsh hlt.ne).2
  -- the pieces
  let A : Fin k × ZMod (r * m) → Fin k × ZMod m := fun x => (x.1, ((x.2.val / r : ℕ) : ZMod m))
  let j : Fin k × ZMod (r * m) → ℕ := fun x => x.2.val % r
  let O : Fin k × ZMod (r * m) → Prop := fun x =>
    ∃ s, Over (A x) s ∧ |P (A x) (j x) - s| ≤ δ
  have hj : ∀ x, j x < r := fun x => Nat.mod_lt _ hr0
  have hint : ∀ (i : Fin k) (K : ℤ), A (i, (K : ZMod (r * m))) = (i, ((K / r : ℤ) : ZMod m)) ∧
      ((j (i, (K : ZMod (r * m))) : ℤ) = K % r) := by
    intro i K
    obtain ⟨z, hz⟩ : ∃ z : ℤ, ((K : ZMod (r * m)).val : ℤ) = K + r * (m * z) := by
      refine ⟨-(K / ((r * m : ℕ) : ℤ)), ?_⟩
      rw [ZMod.val_intCast, Int.emod_def]
      push_cast
      ring
    refine ⟨Prod.ext rfl ?_, ?_⟩
    · show (((K : ZMod (r * m)).val / r : ℕ) : ZMod m) = _
      rw [← Int.cast_natCast (R := ZMod m), Int.natCast_div, hz, Int.add_mul_ediv_left _ _ hrz]
      simp
    · show (((K : ZMod (r * m)).val % r : ℕ) : ℤ) = _
      rw [Int.natCast_mod, hz, Int.add_mul_emod_self_left]
  have hsucc := ediv_emod_add_one hr0
  have hnext : ∀ x, (j x + 1 < r ∧ A (nx' x) = A x ∧ j (nx' x) = j x + 1) ∨
      (j x + 1 = r ∧ A (nx' x) = nx (A x) ∧ j (nx' x) = 0) := by
    intro ⟨i, J⟩
    obtain ⟨h1, h2⟩ := hint i (J.val : ℤ)
    obtain ⟨h3, h4⟩ := hint i ((J.val : ℤ) + 1)
    have e1 : (((J.val : ℕ) : ℤ) : ZMod (r * m)) = J := by simp
    have e2 : nx' (i, J) = (i, ((((J.val : ℕ) : ℤ) + 1 : ℤ) : ZMod (r * m))) := by
      simp [nx', cyclicNext]
    rw [e1] at h1 h2
    rw [e2]
    rcases hsucc (J.val : ℤ) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · refine Or.inl ⟨by omega, ?_, by omega⟩
      rw [h1, h3, g2]
    · refine Or.inr ⟨by omega, ?_, by omega⟩
      rw [h1, h3, g2]
      simp [nx, cyclicNext]
  have hinj : ∀ x y, A x = A y → j x = j y → x = y := by
    rintro ⟨i, J⟩ ⟨i', J'⟩ hA hJ
    obtain ⟨rfl, hd⟩ := Prod.mk.inj hA
    have hlt : ∀ L : ZMod (r * m), L.val / r < m := fun L =>
      Nat.div_lt_of_lt_mul (ZMod.val_lt L)
    have hd' : J.val / r = J'.val / r := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt J), Nat.mod_eq_of_lt (hlt J')] using
        congrArg ZMod.val hd
    have hJ' : J.val % r = J'.val % r := hJ
    refine Prod.ext rfl (ZMod.val_injective _ ?_)
    rw [← Nat.mod_add_div J.val r, ← Nat.mod_add_div J'.val r, hd', hJ']
  have hPlt : ∀ a i i', i < i' → i' ≤ r → P a i < P a i' := fun a i i' h h' =>
    hPm a (show i ∈ Iic r from (h.trans_le h').le) h' h
  let p : Fin k × ZMod (r * m) → ℝ := fun x => P (A x) (j x)
  let q : Fin k × ZMod (r * m) → ℝ := fun x => P (A x) (j x + 1)
  have hpq : ∀ x, p x < q x := fun x => hPlt _ _ _ (lt_add_one _) (hj x)
  have hp : ∀ x, 0 ≤ p x := fun x =>
    (hP0 (A x)).symm.le.trans ((hPm _).monotoneOn (Nat.zero_le r) (hj x).le (Nat.zero_le _))
  have hq : ∀ x, q x ≤ 1 := fun x =>
    ((hPm _).monotoneOn (show j x + 1 ∈ Iic r from hj x) (le_refl r) (hj x)).trans (hP1 _).le
  let v' : Fin k × ZMod (r * m) → EuclideanSpace ℝ (Fin 3) := fun x =>
    edgePoint nx v (A x) (p x)
  have hv' : ∀ x, v' (nx' x) = edgePoint nx v (A x) (q x) := by
    intro x
    show edgePoint nx v (A (nx' x)) (P (A (nx' x)) (j (nx' x))) = _
    rcases hnext x with ⟨-, hA, hJ⟩ | ⟨hJ, hA, hJ'⟩
    · rw [hA, hJ]
    · rw [hA, hJ', hP0, edgePoint_zero]
      simp only [q, hJ, hP1, edgePoint_one]
  have hdisj : ∀ x y σ, A x = A y → σ ∈ Ico (p x) (q x) → σ ∈ Ico (p y) (q y) → x = y := by
    intro x y σ hA hx hy
    refine hinj x y hA ?_
    simp only [p, q, hA, mem_Ico] at hx hy
    rcases lt_trichotomy (j x) (j y) with h | h | h
    · have := (hPm (A y)).monotoneOn (show j x + 1 ∈ Iic r from hj x) (hj y).le h
      linarith
    · exact h
    · have := (hPm (A y)).monotoneOn (show j y + 1 ∈ Iic r from hj y) (hj x).le h
      linarith
  have hO : ∀ x y, ∀ σ ∈ Ico (p x) (q x), ∀ τ ∈ Ico (p y) (q y),
      ShadowEq (edgePoint nx v (A x) σ) (edgePoint nx v (A y) τ) →
      edgePoint nx v (A y) τ 2 < edgePoint nx v (A x) σ 2 →
        (O x ∧ O (nx' x)) ∧ ¬ O y ∧ ¬ O (nx' y) := by
    intro x y σ hσ τ hτ hsh hlt
    have hσI : σ ∈ Ico (0 : ℝ) 1 := ⟨(hp x).trans hσ.1, hσ.2.trans_le (hq x)⟩
    have hτI : τ ∈ Ico (0 : ℝ) 1 := ⟨(hp y).trans hτ.1, hτ.2.trans_le (hq y)⟩
    have hover : Over (A x) σ := ⟨hσI, A y, τ, hτI, hsh, hlt⟩
    obtain ⟨hba, hτT⟩ := hcross _ _ τ hτI σ hσI (shadowEq_comm.1 hsh) hlt.ne'
    -- the lower point is no over passage
    have hnot : ¬ Over (A y) τ := by
      rintro ⟨-, c, t, ht, hsh', hlt'⟩
      rcases hv.triple (A y) (A x) c τ hτI σ hσI t ht (shadowEq_comm.1 hsh) hsh' with
        h | h | h
      · exact hba h
      · subst h
        exact (hcross _ _ τ hτI t ht hsh' hlt'.ne).1 rfl
      · subst h
        rcases hv.pair _ _ σ hσI t ht (hsh.trans hsh') with ⟨-, rfl⟩ | ⟨-, -, hd⟩
        · exact lt_asymm hlt hlt'
        · exact hd (hdet_self _)
    have hend : ∀ z, ∀ s ∈ T (A z), s ∈ Icc (p z) (q z) →
        |p z - s| ≤ δ ∧ |q z - s| ≤ δ ∧ A (nx' z) = A z ∧ j (nx' z) = j z + 1 := by
      intro z s hs hI
      obtain ⟨h1, h2⟩ := hnear (A z) (j z) (hj z) s hs hI
      refine ⟨h1, h2, ?_⟩
      rcases hnext z with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exfalso
        rw [h, hP1] at h2
        have := (hδ _ s hs).2
        rw [abs_le] at h2
        linarith
    obtain ⟨hx1, hx2, hxA, hxj⟩ :=
      hend x σ (hOverT _ _ hover) ⟨hσ.1, hσ.2.le⟩
    obtain ⟨hy1, hy2, hyA, hyj⟩ := hend y τ hτT ⟨hτ.1, hτ.2.le⟩
    refine ⟨⟨⟨σ, hover, hx1⟩, ⟨σ, ?_, ?_⟩⟩, ?_, ?_⟩
    · rw [hxA]
      exact hover
    · rw [hxA, hxj]
      exact hx2
    · rintro ⟨s, hs, hsδ⟩
      exact hnot (hsep (A y) s (hOverT _ _ hs) τ hτT _ hsδ hy1 ▸ hs)
    · rintro ⟨s, hs, hsδ⟩
      rw [hyA] at hs
      rw [hyA, hyj] at hsδ
      exact hnot (hsep (A y) s (hOverT _ _ hs) τ hτT _ hsδ hy2 ▸ hs)
  -- the subdivision runs through the polygon
  have himage : IsImage id v v' := by
    intro i
    let g : ℤ → ℝ := fun K => ((K / r : ℤ) : ℝ) + p (i, (K : ZMod (r * m)))
    have hgs : ∀ K : ℤ, g (K + 1) = ((K / r : ℤ) : ℝ) + q (i, (K : ZMod (r * m))) := by
      intro K
      have e : nx' (i, (K : ZMod (r * m))) = (i, ((K + 1 : ℤ) : ZMod (r * m))) := by
        simp [nx', cyclicNext]
      have h3 := (hint i K).2
      have h4 := (hint i (K + 1)).2
      show ((((K + 1) / r : ℤ)) : ℝ) +
          P (A (i, ((K + 1 : ℤ) : ZMod (r * m)))) (j (i, ((K + 1 : ℤ) : ZMod (r * m)))) = _
      rcases hnext (i, (K : ZMod (r * m))) with ⟨h, hA, hJ⟩ | ⟨h, hA, hJ⟩ <;>
        rw [e] at hA hJ <;> rcases hsucc K with ⟨g1, g2, -⟩ | ⟨g1, g2, -⟩
      · rw [g2, hA, hJ]
      · omega
      · omega
      · rw [g2, hJ, hP0]
        simp only [q, h, hP1]
        push_cast
        ring
    refine ⟨polyPath g, continuous_polyPath g,
      strictMono_polyPath fun K => by rw [hgs]; simpa [g] using hpq _, fun t => ?_, fun t => ?_⟩
    · have hg : ∀ K : ℤ, g (K + ((r * m : ℕ) : ℤ)) = g K + m := by
        intro K
        have hd : (K + ((r * m : ℕ) : ℤ)) / r = K / r + m := by
          push_cast
          rw [Int.add_mul_ediv_left _ _ hrz]
        have hc : ((K + ((r * m : ℕ) : ℤ) : ℤ) : ZMod (r * m)) = (K : ZMod (r * m)) := by
          rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
        simp only [g, hd, hc]
        push_cast
        ring
      have ht : t + ((r * m : ℕ) : ℝ) = t + (((r * m : ℕ) : ℤ) : ℝ) := by norm_num
      simp only [polyPath]
      rw [ht, Int.floor_add_intCast, Int.fract_add_intCast, add_right_comm ⌊t⌋ _ (1 : ℤ), hg, hg,
        add_sub_add_right_eq_sub]
      ring
    · set K := ⌊t⌋ with hK
      set x : Fin k × ZMod (r * m) := (i, (K : ZMod (r * m))) with hx
      set u := Int.fract t with hu
      have hu0 : 0 ≤ u := Int.fract_nonneg t
      have hu1 : u < 1 := Int.fract_lt_one t
      have hφ : polyPath g t = ((K / r : ℤ) : ℝ) + ((1 - u) * p x + u * q x) := by
        simp only [polyPath, smul_eq_mul, ← hK, ← hu, hgs]
        simp only [g, ← hx]
        ring
      have hσ : (1 - u) * p x + u * q x ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hp x, hpq x], by nlinarith [hq x, hpq x]⟩
      rw [hφ, polyCurve_intCast_add v i _ hσ, polyCurve_eq_edgePoint, id, ← (hint i K).1]
      show edgePoint nx' v' x u = edgePoint nx v (A x) _
      rw [edgePoint, hv']
      simp only [v', edgePoint]
      module
  -- translate along the vertical
  set B : ℝ := ∑ a, ‖v a‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => norm_nonneg _
  obtain ⟨u, hu0, hu1, hu⟩ := exists_slides_raise (next := nx') (w := v')
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) O
    (fun f hf => isEmbedded_raise hv he A p q O hp hpq hq hdisj hO f hf (fun _ => rfl)
      fun x => congrArg (· + f (nx' x) • EuclideanSpace.single 2 1) (hv' x))
    (Z := |R| + B) (by positivity)
  refine ⟨(|R| + B) • EuclideanSpace.single 2 1, v', _, u, ?_, himage, hu0, hu1, hu, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    refine le_trans ?_ (Nat.le_self_pow (by omega) _)
    nlinarith
  · intro a t ht
    have hle : ∀ b, ‖v b‖ ≤ B := fun b =>
      Finset.single_le_sum (f := fun b => ‖v b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ b)
    have hpt : ‖edgePoint nx v a t‖ ≤ B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
        Real.norm_of_nonneg ht.1]
      nlinarith [hle a, hle (nx a), ht.1, ht.2]
    have hnorm :
        ‖(|R| + B) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = |R| + B := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      simp
    have hadd := norm_le_add_norm_add ((|R| + B) • (EuclideanSpace.single 2 1 :
      EuclideanSpace ℝ (Fin 3))) (edgePoint nx v a t)
    rw [hnorm, add_comm ((|R| + B) • _) _] at hadd
    linarith [le_abs_self R]

end LowDimensionalTopology.Tower

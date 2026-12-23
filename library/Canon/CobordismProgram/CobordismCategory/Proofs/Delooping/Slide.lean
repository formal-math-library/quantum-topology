import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Height
import Canon.CobordismProgram.Submanifolds.Proofs.Translate

/-!
# Sliding the parts of a member between its empty levels

A member empty at the levels `a₀, …, aₙ` and a point `s` of the simplex give a path: at the time
`l` a point of height `y` moves down by `τ (l * S y)`, where `S y` is the sum of the `sₖ` with
`y < aₖ` and `τ x = x / (1 - x)`, and is lost where `l * S y = 1`.  The parts between consecutive
levels are translated, the higher ones by less.

## Main definitions

* `CobordismProgram.Delooping.slideMember`: the slid member.

## Main results

* `CobordismProgram.Delooping.slideMember_comp`: sliding is natural in the simplex of levels.
* `CobordismProgram.Delooping.isMember_slideMember`: slid families are families.
* `CobordismProgram.Delooping.slideMember_one`: at time one what lies below the first level is
  lost.
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open Canon (TopologicalSimplex)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {n : ℕ}

/-- The weight at the height `y`: the sum of the `sₖ` with `y < aₖ`. -/
def levelWeight (a : Fin (n + 1) → ℝ) (s : TopologicalSimplex n) (y : ℝ) : ℝ :=
  ∑ k, if y < a k then s.1 k else 0

variable {a : Fin (n + 1) → ℝ} {s : TopologicalSimplex n} {y y' : ℝ}

/-- The weight of the levels is not negative. -/
theorem levelWeight_nonneg : 0 ≤ levelWeight a s y :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> first | exact s.2.1 k | rfl

/-- The weight of the levels decreases with the height. -/
theorem levelWeight_antitone (h : y ≤ y') : levelWeight a s y' ≤ levelWeight a s y :=
  Finset.sum_le_sum fun k _ => by
    by_cases h' : y' < a k
    · rw [if_pos h', if_pos (h.trans_lt h')]
    · rw [if_neg h']
      split_ifs <;> first | exact s.2.1 k | rfl

/-- Below all levels the weight is one. -/
theorem levelWeight_eq_one (h : ∀ k, y < a k) : levelWeight a s y = 1 :=
  (Finset.sum_congr rfl fun k _ => if_pos (h k)).trans s.2.2

/-- The weight depends only on which levels lie above. -/
theorem levelWeight_congr (h : ∀ k, (y < a k ↔ y' < a k)) :
    levelWeight a s y = levelWeight a s y' :=
  Finset.sum_congr rfl fun k _ => by simp only [h k]

/-- The weight is natural in the simplex of levels. -/
theorem levelWeight_map {m : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : TopologicalSimplex m) :
    levelWeight (fun k => a (f.toOrderHom k)) t y =
      levelWeight a (TopologicalSimplex.map f t) y := by
  unfold levelWeight
  rw [← Finset.sum_fiberwise Finset.univ f.toOrderHom]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = if y < a j then FunOnFinite.linearMap ℝ ℝ f.toOrderHom t.1 j else 0
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hj : y < a j
  · rw [if_pos hj]
    exact Finset.sum_congr rfl fun k hk =>
      if_pos (show y < a (f.toOrderHom k) by rwa [(Finset.mem_filter.1 hk).2])
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun k hk =>
      if_neg (show ¬y < a (f.toOrderHom k) by rwa [(Finset.mem_filter.1 hk).2])

/-- The shift `x / (1 - x)` of a weight. -/
def slideSpeed (x : ℝ) : ℝ := x / (1 - x)

/-- The speed of the slide increases. -/
theorem slideSpeed_le {x x' : ℝ} (h : x ≤ x') (h' : x' < 1) : slideSpeed x ≤ slideSpeed x' := by
  rw [slideSpeed, slideSpeed, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The speed of the slide is not negative. -/
theorem slideSpeed_nonneg {x : ℝ} (h : 0 ≤ x) (h' : x < 1) : 0 ≤ slideSpeed x :=
  div_nonneg h (by linarith)

/-- The speed of the slide is continuous below one. -/
theorem continuousOn_slideSpeed : ContinuousOn slideSpeed (Iio 1) :=
  continuousOn_id.div (continuous_const.sub continuous_id).continuousOn
    fun _ hx => (sub_pos.2 (show _ < (1 : ℝ) from hx)).ne'

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} (i : Fin N)

/-- The new position of a point. -/
def slidePoint (a : Fin (n + 1) → ℝ) (s : TopologicalSimplex n) (l : I)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x - slideSpeed ((l : ℝ) * levelWeight a s (x i)) • EuclideanSpace.single i 1

open Classical in
/-- The member with the parts between the levels slid down. -/
def slideMember (a : Fin (n + 1) → ℝ) (s : TopologicalSimplex n) (l : I) (μ : Member D) :
    Member D := fun e =>
  if h : ∃ x, (l : ℝ) * levelWeight a s (x i) < 1 ∧ slidePoint i a s l x = e then μ h.choose
  else none

variable {i} {l : I} {μ : Member D} {x x' e : EuclideanSpace ℝ (Fin N)}

/-- The height of a slid point. -/
theorem slidePoint_self :
    slidePoint i a s l x i = x i - slideSpeed ((l : ℝ) * levelWeight a s (x i)) := by
  simp [slidePoint]

/-- A slide keeps the other coordinates. -/
theorem slidePoint_of_ne {j : Fin N} (h : j ≠ i) : slidePoint i a s l x j = x j := by
  simp [slidePoint, h]

/-- Points which are not lost stay distinct. -/
theorem slidePoint_inj (hx : (l : ℝ) * levelWeight a s (x i) < 1)
    (hx' : (l : ℝ) * levelWeight a s (x' i) < 1)
    (h : slidePoint i a s l x = slidePoint i a s l x') : x = x' := by
  have hkey : ∀ z z' : EuclideanSpace ℝ (Fin N), (l : ℝ) * levelWeight a s (z i) < 1 →
      z i < z' i → slidePoint i a s l z i < slidePoint i a s l z' i := fun z z' hz hzz => by
    rw [slidePoint_self, slidePoint_self]
    have := slideSpeed_le (mul_le_mul_of_nonneg_left (levelWeight_antitone hzz.le) l.2.1) hz
    linarith
  have hi : x i = x' i := by
    rcases lt_trichotomy (x i) (x' i) with h' | h' | h'
    · exact absurd (congrArg (· i) h) (hkey x x' hx h').ne
    · exact h'
    · exact absurd (congrArg (· i) h).symm (hkey x' x hx' h').ne
  rw [slidePoint, slidePoint, hi] at h
  exact sub_left_inj.1 h

/-- The value at the new position of a point which is not lost. -/
theorem slideMember_slidePoint (hx : (l : ℝ) * levelWeight a s (x i) < 1) :
    slideMember i a s l μ (slidePoint i a s l x) = μ x := by
  have h : ∃ x', (l : ℝ) * levelWeight a s (x' i) < 1 ∧
      slidePoint i a s l x' = slidePoint i a s l x := ⟨x, hx, rfl⟩
  rw [slideMember, dif_pos h]
  exact congrArg μ (slidePoint_inj h.choose_spec.1 hx h.choose_spec.2)

/-- A slid member is empty away from the slid points. -/
theorem slideMember_eq_none
    (h : ∀ x, (l : ℝ) * levelWeight a s (x i) < 1 → x ∈ carrier μ → slidePoint i a s l x ≠ e) :
    slideMember i a s l μ e = none := by
  by_cases he : ∃ x, (l : ℝ) * levelWeight a s (x i) < 1 ∧ slidePoint i a s l x = e
  · rw [slideMember, dif_pos he]
    exact eq_none_of_notMem fun hm => h _ he.choose_spec.1 hm he.choose_spec.2
  · exact dif_neg he

/-- The points of a slid member. -/
theorem mem_carrier_slideMember : e ∈ carrier (slideMember i a s l μ) ↔
    ∃ x ∈ carrier μ, (l : ℝ) * levelWeight a s (x i) < 1 ∧ slidePoint i a s l x = e := by
  refine ⟨fun he => ?_, ?_⟩
  · by_contra hne
    have hn : slideMember i a s l μ e = none :=
      slideMember_eq_none fun x hx hm hxe => hne ⟨x, hm, hx, hxe⟩
    simp [carrier, hn] at he
  · rintro ⟨x, hm, hx, rfl⟩
    simpa [carrier, slideMember_slidePoint hx] using hm

/-- A slid member depends only on the points which remain. -/
theorem slideMember_congr {ν : Member D}
    (h : ∀ x, (l : ℝ) * levelWeight a s (x i) < 1 → μ x = ν x) :
    slideMember i a s l μ = slideMember i a s l ν := by
  funext e
  by_cases he : ∃ x, (l : ℝ) * levelWeight a s (x i) < 1 ∧ slidePoint i a s l x = e
  · rw [slideMember, slideMember, dif_pos he, dif_pos he, h _ he.choose_spec.1]
  · rw [slideMember, slideMember, dif_neg he, dif_neg he]

/-- Sliding is natural in the simplex of levels. -/
theorem slideMember_comp {m : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (t : TopologicalSimplex m) :
    slideMember i (fun k => a (f.toOrderHom k)) t l μ =
      slideMember i a (TopologicalSimplex.map f t) l μ := by
  have h : levelWeight (fun k => a (f.toOrderHom k)) t =
      levelWeight a (TopologicalSimplex.map f t) := funext fun y => levelWeight_map f t
  unfold slideMember slidePoint
  rw [h]

/-- At time zero nothing moves. -/
theorem slideMember_zero : slideMember i a s 0 μ = μ := by
  funext e
  have h : slidePoint i a s 0 e = e := by simp [slidePoint, slideSpeed]
  conv_lhs => rw [← h]
  exact slideMember_slidePoint (by simp)

/-- The empty member slides to itself. -/
@[simp]
theorem slideMember_emptyMember : slideMember i a s l (emptyMember D) = emptyMember D :=
  funext fun e => slideMember_eq_none fun x _ hx => by simp [carrier_emptyMember] at hx

/-- At time one what lies below the first level is lost. -/
theorem slideMember_one (ha : Monotone a) (h : EmptyAt (height i) (a 0) μ) :
    slideMember i a s 1 μ = slideMember i a s 1 (cutAbove (height i) (a 0) μ) := by
  refine slideMember_congr fun x hx => ?_
  by_cases hx' : a 0 < x i
  · exact (restrict_of_mem μ hx').symm
  rw [cutAbove, restrict_of_notMem μ hx']
  refine eq_none_of_notMem fun hm => ?_
  rw [levelWeight_eq_one fun k =>
    ((not_lt.1 hx').lt_of_ne (h x hm)).trans_le (ha (Fin.zero_le k))] at hx
  simp at hx

/-- With one level above the member, sliding is the translation by `-τ l` along the height. -/
theorem slideMember_of_lt {a : Fin 1 → ℝ} {s : TopologicalSimplex 0}
    (hμ : ∀ x ∈ carrier μ, x i < a 0) (hl : (l : ℝ) < 1) :
    slideMember i a s l μ =
      translate (-slideSpeed (l : ℝ) • EuclideanSpace.single i (1 : ℝ)) μ := by
  have hw : ∀ x ∈ carrier μ, levelWeight a s (x i) = 1 := fun x hx =>
    levelWeight_eq_one fun k => (Fin.fin_one_eq_zero k).symm ▸ hμ x hx
  funext e
  set x := e - (-slideSpeed (l : ℝ)) • EuclideanSpace.single i (1 : ℝ) with hxdef
  show slideMember i a s l μ e = μ x
  by_cases hx : x ∈ carrier μ
  · have he : slidePoint i a s l x = e := by
      rw [slidePoint, hw x hx, mul_one, hxdef]
      module
    rw [← he]
    exact slideMember_slidePoint (by rwa [hw x hx, mul_one])
  · rw [eq_none_of_notMem hx]
    refine slideMember_eq_none fun x' _ hm he => hx ?_
    have : x' = x := by
      rw [hxdef, ← he, slidePoint, hw x' hm, mul_one]
      module
    rwa [← this]

/-- With one level above the member, it is lost at time one. -/
theorem slideMember_one_of_lt {a : Fin 1 → ℝ} {s : TopologicalSimplex 0}
    (hμ : ∀ x ∈ carrier μ, x i < a 0) : slideMember i a s 1 μ = emptyMember D :=
  funext fun e => slideMember_eq_none fun x hx hm => by
    rw [levelWeight_eq_one fun k => (Fin.fin_one_eq_zero k).symm ▸ hμ x hm] at hx
    simp at hx

/-! ### Slid families -/

variable {P : Type} [TopologicalSpace P] {d : ℕ} {v : P → Member D} {ξ : P → TopologicalSimplex n}

/-- The weight of the levels in a set. -/
theorem levelWeight_eq_sum (K : Finset (Fin (n + 1))) (h : ∀ k, k ∈ K ↔ y < a k) :
    levelWeight a s y = ∑ k ∈ K, s.1 k := by
  rw [levelWeight, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr (Finset.ext fun k => by simp [h k]) fun _ _ => rfl

/-- The levels above a height form a finite set. -/
theorem exists_levelSet (y : ℝ) (a : Fin (n + 1) → ℝ) :
    ∃ K : Finset (Fin (n + 1)), ∀ k, k ∈ K ↔ y < a k :=
  ⟨Finset.univ.filter fun k => y < a k, fun k => by simp⟩

/-- Near a point which is not slid onto, the slid family has no points. -/
theorem eventually_slidePoint_ne (hv : IsFamily D d univ v)
    (he : ∀ k z, EmptyAt (height i) (a k) (v z)) (hξ : Continuous ξ)
    (e₀ : EuclideanSpace ℝ (Fin N)) (p₀ : P × I)
    (h : ∀ x ∈ carrier (v p₀.1), (p₀.2 : ℝ) * levelWeight a (ξ p₀.1) (x i) < 1 →
      slidePoint i a (ξ p₀.1) p₀.2 x ≠ e₀) :
    ∀ᶠ q : EuclideanSpace ℝ (Fin N) × (P × I) in 𝓝 (e₀, p₀),
      ∀ x ∈ carrier (v q.2.1), (q.2.2 : ℝ) * levelWeight a (ξ q.2.1) (x i) < 1 →
        slidePoint i a (ξ q.2.1) q.2.2 x ≠ q.1 := by
  classical
  suffices hK : ∀ K : Finset (Fin (n + 1)), ∀ᶠ q : EuclideanSpace ℝ (Fin N) × (P × I) in
      𝓝 (e₀, p₀), ∀ x ∈ carrier (v q.2.1), (∀ k, k ∈ K ↔ x i < a k) →
        (q.2.2 : ℝ) * levelWeight a (ξ q.2.1) (x i) < 1 →
          slidePoint i a (ξ q.2.1) q.2.2 x ≠ q.1 by
    filter_upwards [eventually_all.2 hK] with q hq x hx
    obtain ⟨K, hK'⟩ := exists_levelSet (x i) a
    exact hq K x hx hK'
  intro K
  let c : EuclideanSpace ℝ (Fin N) × (P × I) → ℝ := fun q => (q.2.2 : ℝ) * ∑ k ∈ K, (ξ q.2.1).1 k
  have hc : Continuous c := by
    refine (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
      (continuous_finsetSum _ fun k _ => (continuous_apply k).comp
        (continuous_subtype_val.comp (hξ.comp (continuous_fst.comp continuous_snd))))
  have hce : ∀ q (y : ℝ), (∀ k, k ∈ K ↔ y < a k) →
      (q.2.2 : ℝ) * levelWeight a (ξ q.2.1) y = c q := fun q y hK' => by
    rw [levelWeight_eq_sum K hK']
  by_cases h₁ : c (e₀, p₀) < 1
  · -- a limit point of the part would be slid onto `e₀`
    let f : EuclideanSpace ℝ (Fin N) × (P × I) → EuclideanSpace ℝ (Fin N) × P :=
      fun q => (q.1 + slideSpeed (c q) • EuclideanSpace.single i (1 : ℝ), q.2.1)
    have hf : ContinuousAt f (e₀, p₀) :=
      (continuous_fst.continuousAt.add (((continuousOn_slideSpeed.continuousAt
        (Iio_mem_nhds h₁)).comp hc.continuousAt).smul continuousAt_const)).prodMk
          (continuous_fst.comp continuous_snd).continuousAt
    have hpre : ∀ (q : EuclideanSpace ℝ (Fin N) × (P × I)) (x : EuclideanSpace ℝ (Fin N)),
        (∀ k, k ∈ K ↔ x i < a k) → slidePoint i a (ξ q.2.1) q.2.2 x = q.1 → (f q).1 = x :=
      fun q x hK' hx => by
        simp only [f, slidePoint, hce q _ hK'] at hx ⊢
        rw [← hx, sub_add_cancel]
    by_cases hcl : f (e₀, p₀) ∈ familyGraph v
    · set x₀ := (f (e₀, p₀)).1
      obtain ⟨K₀, hK₀⟩ := exists_levelSet (x₀ i) a
      have hev : ∀ᶠ q in 𝓝 (e₀, p₀), ∀ k, ((f q).1 i < a k ↔ x₀ i < a k) := by
        refine eventually_all.2 fun k => ?_
        have hfi : ContinuousAt (fun q => (f q).1 i) (e₀, p₀) :=
          (PiLp.continuous_apply 2 _ i).continuousAt.comp (continuous_fst.continuousAt.comp hf)
        rcases lt_or_gt_of_ne (he k p₀.1 x₀ hcl) with hlt | hgt
        · filter_upwards [hfi.eventually (Iio_mem_nhds hlt)] with q hq
          exact iff_of_true hq hlt
        · filter_upwards [hfi.eventually (Ioi_mem_nhds hgt)] with q hq
          exact iff_of_false hq.not_gt hgt.not_gt
      filter_upwards [hev] with q hq x hx hK' hlt hxe
      have hx₀ : ∀ k, k ∈ K ↔ x₀ i < a k := fun k => by
        rw [hK' k, ← hpre q x hK' hxe]
        exact hq k
      refine h x₀ hcl (lt_of_eq_of_lt (hce (e₀, p₀) _ hx₀) h₁) ?_
      show slidePoint i a (ξ p₀.1) p₀.2 x₀ = e₀
      simp only [slidePoint, hce (e₀, p₀) _ hx₀]
      show e₀ + slideSpeed (c (e₀, p₀)) • EuclideanSpace.single i (1 : ℝ) - _ = e₀
      rw [add_sub_cancel_right]
    · have hout : ∀ᶠ z in 𝓝 (f (e₀, p₀)), z ∉ familyGraph v :=
        eventually_of_mem ((isClosed_closure.isOpen_compl).mem_nhds
          fun hmem => hcl (hv.isClosed _ hmem trivial)) fun z hz hz' => hz (subset_closure hz')
      filter_upwards [hf.eventually hout] with q hq x hx hK' _ hxe
      exact hq (show (f q).1 ∈ carrier (v (f q).2) by rw [hpre q x hK' hxe]; exact hx)
  · -- the part runs off to `-∞`
    have hK1 : c (e₀, p₀) = 1 := le_antisymm (by
      refine (mul_le_of_le_one_left (Finset.sum_nonneg fun k _ => (ξ p₀.1).2.1 k) p₀.2.2.2).trans ?_
      exact (Finset.sum_le_univ_sum_of_nonneg fun k => (ξ p₀.1).2.1 k).trans_eq (ξ p₀.1).2.2)
        (not_lt.1 h₁)
    obtain ⟨k, hk⟩ : K.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hK' => by
      simp [c, hK'] at hK1
    have hev : ∀ᶠ q in 𝓝 (e₀, p₀), (a k - q.1 i) * (1 - c q) < c q :=
      (((continuous_const.sub ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).mul
        (continuous_const.sub hc)).continuousAt).eventually_lt hc.continuousAt (by simp [hK1])
    filter_upwards [hev] with q hq x hx hK' hlt hxe
    rw [hce q _ hK'] at hlt
    have h₂ : x i - slideSpeed (c q) = q.1 i := by
      rw [← hxe, slidePoint_self, hce q _ hK']
    have h₃ : a k - q.1 i < slideSpeed (c q) := by
      rw [slideSpeed, lt_div_iff₀ (by linarith)]
      exact hq
    linarith [(hK' k).1 hk]

/-- Families slide to families. -/
theorem isFamily_slideMember (hv : IsFamily D d univ v)
    (he : ∀ k z, EmptyAt (height i) (a k) (v z)) (hξ : Continuous ξ) :
    IsFamily D d univ fun p : P × I => slideMember i a (ξ p.1) p.2 (v p.1) := by
  classical
  refine IsFamily.of_isFamilyOn (fun _ => subset_univ _) fun e₀ _ p₀ => ?_
  by_cases hne : ∃ x ∈ carrier (v p₀.1), (p₀.2 : ℝ) * levelWeight a (ξ p₀.1) (x i) < 1 ∧
      slidePoint i a (ξ p₀.1) p₀.2 x = e₀
  · -- near an image the family is translated
    obtain ⟨x₀, hx₀, hlt₀, rfl⟩ := hne
    let c : P × I → ℝ := fun p => (p.2 : ℝ) * levelWeight a (ξ p.1) (x₀ i)
    have hc : Continuous c := by
      refine (continuous_subtype_val.comp continuous_snd).mul (continuous_finsetSum _ fun k _ => ?_)
      by_cases hk : x₀ i < a k
      · simp only [if_pos hk]
        exact (continuous_apply k).comp
          (continuous_subtype_val.comp (hξ.comp continuous_fst))
      · simp only [if_neg hk]
        exact continuous_const
    let t : P × I → EuclideanSpace ℝ (Fin N) :=
      fun p => -slideSpeed (c p) • EuclideanSpace.single i (1 : ℝ)
    let O : Set (P × I) := {p | c p < 1}
    have hO : IsOpen O := isOpen_lt hc continuous_const
    have ht : ContinuousOn t O :=
      ((continuousOn_slideSpeed.comp hc.continuousOn fun _ h => h).neg).smul continuousOn_const
    have hw := hv.translate_isFamilyOn continuous_fst hO ht
      (v' := fun p => translate (t p) (v p.1)) fun _ _ => rfl
    let W : Set (EuclideanSpace ℝ (Fin N) × (P × I)) :=
      (univ ×ˢ O) ∩ {q | ∀ k, ((q.1 - t q.2) i < a k ↔ x₀ i < a k)}
    have hsub : slidePoint i a (ξ p₀.1) p₀.2 x₀ - t p₀ = x₀ := by
      simp only [t, c, slidePoint]
      module
    have hWn : W ∈ 𝓝 (slidePoint i a (ξ p₀.1) p₀.2 x₀, p₀) := by
      refine inter_mem ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hlt₀⟩) ?_
      refine eventually_all.2 fun k => ?_
      have htq : ContinuousAt (fun q : EuclideanSpace ℝ (Fin N) × (P × I) => t q.2)
          (slidePoint i a (ξ p₀.1) p₀.2 x₀, p₀) :=
        ContinuousAt.comp' (ht.continuousAt (hO.mem_nhds hlt₀)) continuous_snd.continuousAt
      have hci : ContinuousAt
          (fun q : EuclideanSpace ℝ (Fin N) × (P × I) => (q.1 - t q.2) i)
          (slidePoint i a (ξ p₀.1) p₀.2 x₀, p₀) :=
        ContinuousAt.comp' (PiLp.continuous_apply 2 _ i).continuousAt
          (continuous_fst.continuousAt.sub htq)
      have hval : (slidePoint i a (ξ p₀.1) p₀.2 x₀ - t p₀) i = x₀ i := by rw [hsub]
      rcases lt_or_gt_of_ne (he k p₀.1 x₀ hx₀) with hlt | hgt
      · filter_upwards [hci.eventually (Iio_mem_nhds (hval.trans_lt hlt))] with q hq
        exact iff_of_true hq hlt
      · filter_upwards [hci.eventually (Ioi_mem_nhds (hgt.trans_eq hval.symm))] with q hq
        exact iff_of_false hq.not_gt hgt.not_gt
    obtain ⟨V, hVW, hV, hmV⟩ := mem_nhds_iff.1 hWn
    refine ⟨V, hV, hmV, hw.congr hV (fun q hq => (hVW hq).1) fun q hq => ?_⟩
    obtain ⟨⟨-, hqO⟩, hq'⟩ := hVW hq
    have hwq : (q.2.2 : ℝ) * levelWeight a (ξ q.2.1) ((q.1 - t q.2) i) = c q.2 :=
      congrArg ((q.2.2 : ℝ) * ·) (levelWeight_congr hq')
    have hsp : slidePoint i a (ξ q.2.1) q.2.2 (q.1 - t q.2) = q.1 := by
      rw [slidePoint, hwq]
      simp only [t]
      module
    show slideMember i a (ξ q.2.1) q.2.2 (v q.2.1) q.1 = v q.2.1 (q.1 - t q.2)
    conv_lhs => rw [← hsp]
    exact slideMember_slidePoint (lt_of_eq_of_lt hwq hqO)
  · push Not at hne
    obtain ⟨V, hV, hVo, hmV⟩ := eventually_nhds_iff.1 (eventually_slidePoint_ne hv he hξ e₀ p₀ hne)
    exact ⟨V, hVo, hmV, ((IsFamily.empty (D := D) (d := d) (U := univ) (P := P × I)).isFamilyOn hVo
      fun _ _ => ⟨trivial, trivial⟩).congr hVo subset_rfl fun q hq =>
        slideMember_eq_none fun x hx hm => hV q hq x hm hx⟩

/-- Families confined from `i + 1` on and empty at the levels slide to such families. -/
theorem isMember_slideMember (hv : (confinedClass D d ((i : ℕ) + 1)).IsMember v)
    (he : ∀ k z, EmptyAt (height i) (a k) (v z)) (hξ : Continuous ξ) :
    (confinedClass D d ((i : ℕ) + 1)).IsMember
      fun p : P × I => slideMember i a (ξ p.1) p.2 (v p.1) := by
  refine ⟨isFamily_slideMember hv.1 he hξ, fun p₀ R => ?_⟩
  obtain ⟨C, hC⟩ := hv.2 p₀.1 (|R| + ∑ k, |a k|)
  refine ⟨C, (continuous_fst.continuousAt.eventually hC).mono fun p hp e hmem hR j hj => ?_⟩
  obtain ⟨x, hx, hlt, rfl⟩ := mem_carrier_slideMember.1 hmem
  have hne : j ≠ i := fun h => by subst h; omega
  rw [slidePoint_of_ne hne]
  refine hp x hx (fun k hk => ?_) j hj
  have hsum : 0 ≤ ∑ k, |a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hki : k = i
  · subst hki
    have hyR := abs_le.1 (hR k hk)
    rw [slidePoint_self] at hyR
    have hτ := slideSpeed_nonneg (mul_nonneg p.2.2.1 levelWeight_nonneg) hlt
    refine abs_le.2 ⟨by linarith [le_abs_self R], ?_⟩
    by_cases hb : ∀ k', a k' ≤ x k
    · have hw : levelWeight a (ξ p.1) (x k) = 0 :=
        Finset.sum_eq_zero fun k' _ => if_neg (not_lt.2 (hb k'))
      rw [hw, mul_zero, slideSpeed, zero_div, sub_zero] at hyR
      linarith [le_abs_self R]
    · push Not at hb
      obtain ⟨k', hk'⟩ := hb
      linarith [abs_nonneg R, le_abs_self (a k'),
        Finset.single_le_sum (fun k _ => abs_nonneg (a k)) (Finset.mem_univ k')]
  · have h := hR k hk
    rw [slidePoint_of_ne hki] at h
    linarith [le_abs_self R]

end CobordismProgram.Delooping

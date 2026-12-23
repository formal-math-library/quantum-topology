/-
The boundary circles of a disc with bands.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Logic.Relation

/-!
# The boundary circles of a disc with bands

The circle off the open sides is a family of closed gaps, one after each end.  The gap after the
end `e (i, b)` meets, in the boundary of the model, the gap before the end `e (i, !b)`, and there
are no other meetings.  So the components of the boundary are the classes of this relation.

## Main definitions

* `FarFloer.Contact.BandedDisc.stdPairing`: crossed pairs for the handles, then nested pairs of
  neighbours for the further boundary circles.

## Main results

* `FarFloer.Contact.BandedDisc.card_boundary_stdPairing`: the number of boundary circles.
-/

open Set Function Complex Metric
open scoped Topology Manifold Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

variable {d : ℕ}

/-- The point at the parameter `t` of the gap after the end `j`. -/
def gapPoint (d : ℕ) (j : ℕ) (t : ℝ) : ℂ := exp (((π * (j + t) / d : ℝ) : ℂ) * I)

/-- The gap after the end `j`. -/
def gap (d : ℕ) (j : ℕ) : Set ℂ := gapPoint d j '' Icc (1 / 4) (3 / 4)

/-- The gap `k` is the one before the end paired with the end that starts the gap `j`. -/
def GapMeets (e : Fin d × Bool → Fin (2 * d)) (j k : Fin (2 * d)) : Prop :=
  ∃ p : Fin d × Bool, j = e p ∧ (k : ℕ) = ((e (p.1, !p.2) : ℕ) + (2 * d - 1)) % (2 * d)

/-- Points at congruent parameters are equal. -/
theorem gapPoint_eq_iff (hd : 0 < d) {j k : ℕ} {s t : ℝ} :
    gapPoint d j s = gapPoint d k t ↔ ∃ m : ℤ, (j : ℝ) + s = k + t + m * (2 * d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [gapPoint, gapPoint, exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ?_
  constructor
  · intro h
    have := congrArg im h
    simp at this
    field_simp at this
    nlinarith [Real.pi_pos]
  · intro h
    have h2 : (π * (j + s) / d : ℝ) = π * (k + t) / d + m * (2 * π) := by
      rw [h]
      field_simp
    rw [h2]
    push_cast
    ring

/-- A side in the parameters of the gaps. -/
theorem side_eq_gapPoint (e : Fin d × Bool → Fin (2 * d)) (p : Fin d × Bool) (s : ℝ) :
    side e p s = gapPoint d (e p) (sideSign p.2 * s / 4) := by
  unfold side gapPoint
  congr 3
  ring

/-- The predecessor of an end has, one step later, the same angle. -/
theorem gapPoint_pred (hd : 0 < d) {k j : ℕ} (hj : j < 2 * d)
    (hk : k = (j + (2 * d - 1)) % (2 * d)) (t : ℝ) :
    gapPoint d k t = gapPoint d j (t - 1) := by
  refine (gapPoint_eq_iff hd).2 ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · refine ⟨1, ?_⟩
    rw [hk, zero_add, Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · refine ⟨0, ?_⟩
    rw [hk, show j + (2 * d - 1) = (j - 1) + 2 * d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.cast_sub hj0]
    push_cast
    ring

/-- A point of a gap on a closed side is an end of both. -/
theorem eq_of_gapPoint_eq_side (hd : 0 < d) {e : Fin d × Bool → Fin (2 * d)} {p : Fin d × Bool}
    {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) {j : Fin (2 * d)}
    (h : gapPoint d j t = side e p s) :
    (j = e p ∧ sideSign p.2 * s = 1) ∨
      ((j : ℕ) = ((e p : ℕ) + (2 * d - 1)) % (2 * d) ∧ sideSign p.2 * s = -1) := by
  rw [side_eq_gapPoint] at h
  obtain ⟨m, hm⟩ := (gapPoint_eq_iff hd).1 h
  have hσ : |sideSign p.2 * s| ≤ 1 := by
    rw [abs_mul, abs_sideSign, one_mul]
    exact abs_le.2 hs
  obtain ⟨h1, h2⟩ := abs_le.1 hσ
  set M : ℤ := (j : ℤ) - (e p : ℕ) - m * (2 * d) with hM
  have hMr : (M : ℝ) = sideSign p.2 * s / 4 - t := by
    rw [hM]
    push_cast
    linarith
  have hlo : (-1 : ℤ) ≤ M := by
    have : ((-1 : ℤ) : ℝ) ≤ M := by rw [hMr]; push_cast; linarith [ht.2]
    exact_mod_cast this
  have hhi : M ≤ 0 := by
    have : (M : ℝ) ≤ ((0 : ℤ) : ℝ) := by rw [hMr]; push_cast; linarith [ht.1]
    exact_mod_cast this
  have hj := j.2
  have hep := (e p).2
  have hm01 : m = 0 ∨ m = 1 ∨ m = -1 := by
    have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have ha : m ≤ 1 := by
      by_contra! h'
      nlinarith
    have hb : -1 ≤ m := by
      by_contra! h'
      nlinarith
    omega
  rcases show M = -1 ∨ M = 0 by omega with hc | hc <;>
    rw [hc] at hMr hM <;> push_cast at hMr
  · refine Or.inr ⟨?_, by linarith [ht.2]⟩
    rcases Nat.eq_zero_or_pos (e p : ℕ) with h0 | h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rcases hm01 with rfl | rfl | rfl <;> omega
    · rw [show (e p : ℕ) + (2 * d - 1) = ((e p : ℕ) - 1) + 2 * d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      rcases hm01 with rfl | rfl | rfl <;> omega
  · refine Or.inl ⟨Fin.ext ?_, by linarith [ht.1]⟩
    rcases hm01 with rfl | rfl | rfl <;> omega

/-- The gaps make up the circle off the open sides. -/
theorem iUnion_gap (hd : 0 < d) {e : Fin d × Bool → Fin (2 * d)} (he : Bijective e) :
    ⋃ j : Fin (2 * d), gap d j = {x | ‖x‖ = 1 ∧ ∀ p, x ∉ side e p '' Ioo (-1) 1} := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  ext x
  constructor
  · intro hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    refine ⟨norm_exp_ofReal_mul_I _, ?_⟩
    rintro p ⟨s, hs, h⟩
    have hlt : |sideSign p.2 * s| < 1 := by
      rw [abs_mul, abs_sideSign, one_mul]
      exact abs_lt.2 hs
    rcases eq_of_gapPoint_eq_side hd (Ioo_subset_Icc_self hs) ht h.symm with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
      rw [h1] at hlt <;> norm_num at hlt
  · rintro ⟨hn, hoff⟩
    set θ := x.arg * d / π with hθ
    set M := ⌊θ⌋ with hM
    have h1 := Int.floor_le θ
    have h2 := Int.lt_floor_add_one θ
    have hx : ∀ (k : ℕ) (m : ℤ) (t : ℝ), θ = k + t + m * (2 * d) → x = gapPoint d k t := by
      intro k m t h
      rw [show x = exp ((x.arg : ℂ) * I) by
        conv_lhs => rw [← norm_mul_exp_arg_mul_I x, hn, ofReal_one, one_mul]]
      rw [gapPoint, exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      have : x.arg = π * (k + t) / d + m * (2 * π) := by
        rw [hθ] at h
        field_simp at h ⊢
        linarith
      rw [this]
      push_cast
      ring
    have h2d : (0 : ℤ) < ((2 * d : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2 * d by omega)
    have hres : ∀ N : ℤ, ∃ k : Fin (2 * d), ∃ m : ℤ,
        (N : ℝ) = ((k : ℕ) : ℝ) + m * (2 * d) := by
      intro N
      have hk0 := Int.emod_nonneg N h2d.ne'
      have hk1 := Int.emod_lt_of_pos N h2d
      refine ⟨⟨(N % ((2 * d : ℕ) : ℤ)).toNat, by omega⟩, N / ((2 * d : ℕ) : ℤ), ?_⟩
      have h := Int.emod_def N ((2 * d : ℕ) : ℤ)
      have h' : N = ((N % ((2 * d : ℕ) : ℤ)).toNat : ℤ) + N / ((2 * d : ℕ) : ℤ) * (2 * d) := by
        rw [Int.toNat_of_nonneg hk0]
        push_cast at h ⊢
        linarith
      exact_mod_cast h'
    by_cases hlo : θ - M < 1 / 4
    · obtain ⟨k, m, hm⟩ := hres M
      obtain ⟨p, hp⟩ := he.2 k
      refine absurd ?_ (hoff p)
      refine ⟨sideSign p.2 * (4 * (θ - M)), ?_, ?_⟩
      · rw [mem_Ioo, ← abs_lt, abs_mul, abs_sideSign, one_mul, abs_lt]
        constructor <;> linarith
      · rw [side_eq_gapPoint, ← mul_assoc, sideSign_mul_self, one_mul, hp]
        refine (hx _ m _ ?_).symm
        linarith
    by_cases hhi : 3 / 4 < θ - M
    · obtain ⟨k, m, hm⟩ := hres (M + 1)
      push_cast at hm
      obtain ⟨p, hp⟩ := he.2 k
      refine absurd ?_ (hoff p)
      refine ⟨sideSign p.2 * (4 * (θ - M - 1)), ?_, ?_⟩
      · rw [mem_Ioo, ← abs_lt, abs_mul, abs_sideSign, one_mul, abs_lt]
        constructor <;> linarith
      · rw [side_eq_gapPoint, ← mul_assoc, sideSign_mul_self, one_mul, hp]
        refine (hx _ m _ ?_).symm
        linarith
    obtain ⟨k, m, hm⟩ := hres M
    exact mem_iUnion.2 ⟨k, θ - M, ⟨not_lt.1 hlo, not_lt.1 hhi⟩,
      (hx _ m _ (by linarith)).symm⟩

section Model

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {e : Fin d × Bool → Fin (2 * d)} {Q : ℂ → X} {S : Fin d → ℝ × ℝ → X} {G : Fin d → X → ℝ × ℝ}

omit [T2Space X] in
/-- The boundary is the image of the circle off the open sides. -/
theorem IsBandedModel.boundary_eq_image (h : IsBandedModel e Q S G) :
    (𝓡∂ 2).boundary X = Q '' {x | ‖x‖ = 1 ∧ ∀ p, x ∉ side e p '' Ioo (-1) 1} := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (mem_univ y)
    exact mem_image_of_mem Q ((h.mem_boundary_iff hx).1 hy)
  · rintro ⟨x, hx, rfl⟩
    exact (h.mem_boundary_iff (mem_closedBall_zero_iff.2 hx.1.le)).2 hx

/-- **The components of the boundary are the classes of the meeting gaps.** -/
theorem IsBandedModel.card_boundary (h : IsBandedModel e Q S G) (hd : 0 < d) (he : Bijective e)
    {ι : Type} [Finite ι] (ℓ : Fin (2 * d) → ι) (hsurj : Surjective ℓ)
    (hcompat : ∀ j k, GapMeets e j k → ℓ j = ℓ k)
    (hclass : ∀ j k, ℓ j = ℓ k → Relation.EqvGen (GapMeets e) j k) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary X)) = Nat.card ι := by
  classical
  let g : Fin (2 * d) → Set X := fun j => Q '' gap d j
  have hball : ∀ j, gap d j ⊆ closedBall (0 : ℂ) 1 := by
    rintro j _ ⟨t, -, rfl⟩
    exact mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le
  have hgap : ∀ j, IsConnected (gap d j) ∧ IsCompact (gap d j) := fun j => by
    have hc : Continuous (gapPoint d j) := by unfold gapPoint; fun_prop
    exact ⟨(isConnected_Icc (by norm_num)).image _ hc.continuousOn, isCompact_Icc.image hc⟩
  have hgc : ∀ j, IsConnected (g j) := fun j =>
    (hgap j).1.image Q (h.continuousOn.mono (hball j))
  let C : ι → Set X := fun c => ⋃ j ∈ {j | ℓ j = c}, g j
  -- meeting gaps share a point
  have hmeet : ∀ j k, GapMeets e j k → (g j ∩ g k).Nonempty := by
    rintro j k ⟨⟨i, b⟩, rfl, hk⟩
    have hs : sideSign b ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_sideSign b).le
    refine ⟨Q (side e (i, b) (sideSign b)), ⟨side e (i, b) (sideSign b), ?_, rfl⟩,
      side e (i, !b) (sideSign b), ?_, by rw [h.apply_side i _ _ hs, h.apply_side i _ _ hs]⟩
    · refine ⟨1 / 4, by norm_num, ?_⟩
      rw [side_eq_gapPoint, sideSign_mul_self]
    · refine ⟨3 / 4, by norm_num, ?_⟩
      rw [gapPoint_pred hd (e _).2 hk, side_eq_gapPoint]
      congr 1
      cases b <;> simp [sideSign] <;> norm_num
  -- different classes are disjoint
  have hdisj : ∀ j k, (g j ∩ g k).Nonempty → ℓ j = ℓ k := by
    rintro j k ⟨_, ⟨x, ⟨t, ht, rfl⟩, rfl⟩, y, ⟨t', ht', rfl⟩, hy⟩
    rcases h.eq_or_of_apply_eq (hball k ⟨t', ht', rfl⟩) (hball j ⟨t, ht, rfl⟩) hy with
      he' | ⟨i, b, s, hs, hx, hy'⟩
    · obtain ⟨m, hm⟩ := (gapPoint_eq_iff hd).1 he'
      have hk := k.2
      have hj := j.2
      set M : ℤ := (k : ℤ) - (j : ℕ) - m * (2 * d) with hM
      have hMr : (M : ℝ) = t - t' := by
        rw [hM]
        push_cast
        linarith
      have hM0 : M = 0 := by
        have : |(M : ℝ)| < 1 := by
          rw [hMr, abs_lt]
          constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      have hm0 : m = 0 := by
        by_contra hm0
        rcases lt_or_gt_of_ne hm0 with h' | h' <;> nlinarith
      have : j = k := Fin.ext (by rw [hM0, hm0] at hM; omega)
      rw [this]
    · rcases eq_of_gapPoint_eq_side hd hs ht' hx with ⟨hk, h1⟩ | ⟨hk, h1⟩
      · rcases eq_of_gapPoint_eq_side hd hs ht hy' with ⟨-, h2⟩ | ⟨hj, -⟩
        · cases b <;> simp [sideSign] at h1 h2 <;> linarith
        · exact (hcompat k j ⟨(i, b), hk, hj⟩).symm
      · rcases eq_of_gapPoint_eq_side hd hs ht hy' with ⟨hj, -⟩ | ⟨-, h2⟩
        · exact hcompat j k ⟨(i, !b), hj, by simpa using hk⟩
        · cases b <;> simp [sideSign] at h1 h2 <;> linarith
  have hC : ∀ c, IsConnected (C c) := fun c => by
    obtain ⟨j₀, hj₀⟩ := hsurj c
    refine IsConnected.biUnion_of_reflTransGen ⟨j₀, hj₀⟩ (fun j _ => hgc j) fun j hj k hk => ?_
    have hgen := hclass j k (hj.trans hk.symm)
    have hsymm : Relation.ReflTransGen (fun a b => GapMeets e a b ∨ GapMeets e b a) j k := by
      clear hj hk
      induction hgen with
      | rel a b hab => exact .single (Or.inl hab)
      | refl a => exact .refl
      | symm a b _ ih =>
        clear * - ih
        induction ih with
        | refl => exact .refl
        | tail _ hst ih' => exact .head hst.symm ih'
      | trans a b c' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    clear hgen hk
    induction hsymm with
    | refl => exact .refl
    | @tail a b hab hstep ih =>
      have ha : ℓ a = c := by
        clear ih hstep
        induction hab with
        | refl => exact hj
        | tail _ hst ih' => exact (hst.elim (fun h => (hcompat _ _ h).symm) (hcompat _ _)).trans ih'
      refine ih.tail ⟨?_, ha⟩
      rcases hstep with h' | h'
      · exact hmeet a b h'
      · obtain ⟨z, h1, h2⟩ := hmeet b a h'
        exact ⟨z, h2, h1⟩
  have hCcl : ∀ c, IsClosed (C c) := fun c =>
    (toFinite {j | ℓ j = c}).isClosed_biUnion fun j _ =>
      ((hgap j).2.image_of_continuousOn (h.continuousOn.mono (hball j))).isClosed
  have hCd : Pairwise (Disjoint on C) := fun c c' hne => disjoint_left.2 fun z hz hz' => by
    simp only [C, mem_iUnion] at hz hz'
    obtain ⟨j, hj, hzj⟩ := hz
    obtain ⟨k, hk, hzk⟩ := hz'
    exact hne (hj.symm.trans ((hdisj j k ⟨z, hzj, hzk⟩).trans hk))
  have hun : (⋃ c, C c) = (𝓡∂ 2).boundary X := by
    rw [h.boundary_eq_image, ← iUnion_gap hd he, image_iUnion]
    ext z
    simp only [C, mem_iUnion]
    exact ⟨fun ⟨c, j, _, hz⟩ => ⟨j, hz⟩, fun ⟨j, hz⟩ => ⟨ℓ j, j, rfl, hz⟩⟩
  rw [← hun]
  exact FinitePieces.card_connectedComponents hC hCcl hCd

omit [T2Space X] in
/-- Without bands the boundary is one circle. -/
theorem IsBandedModel.card_boundary_zero (h : IsBandedModel e Q S G) (hd : d = 0) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary X)) = 1 := by
  subst hd
  have hset : {x : ℂ | ‖x‖ = 1 ∧ ∀ p, x ∉ side e p '' Ioo (-1) 1} = sphere (0 : ℂ) 1 := by
    ext x
    exact ⟨fun hx => mem_sphere_zero_iff_norm.2 hx.1,
      fun hx => ⟨mem_sphere_zero_iff_norm.1 hx, fun p => p.1.elim0⟩⟩
  rw [h.boundary_eq_image, hset]
  have hc : IsConnected (Q '' sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).image Q
      (h.continuousOn.mono sphere_subset_closedBall)
  have : ConnectedSpace (Q '' sphere (0 : ℂ) 1) := isConnected_iff_connectedSpace.1 hc
  have : Unique (ConnectedComponents (Q '' sphere (0 : ℂ) 1)) :=
    { default := ConnectedComponents.mk (Classical.arbitrary _)
      uniq := fun a => Subsingleton.elim _ _ }
  exact Nat.card_unique

end Model

/-! ### The standard pairing -/

/-- Crossed pairs for `g` handles, then `m` pairs of neighbours. -/
def stdPairing (g m : ℕ) (p : Fin (2 * g + m) × Bool) : Fin (2 * (2 * g + m)) :=
  ⟨if (p.1 : ℕ) < 2 * g then 4 * ((p.1 : ℕ) / 2) + (p.1 : ℕ) % 2 + (if p.2 then 0 else 2)
    else 2 * (p.1 : ℕ) + (if p.2 then 0 else 1), by
      have := p.1.2
      split_ifs <;> omega⟩

/-- The standard pairing is injective. -/
theorem injective_stdPairing (g m : ℕ) : Injective (stdPairing g m) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg Fin.val h
  simp only [stdPairing] at h'
  cases b <;> cases c <;> simp at h' <;> split_ifs at h' <;> first
    | (exfalso; omega)
    | exact Prod.ext (Fin.ext (show (i : ℕ) = j by omega)) rfl

/-- The ends of a band of a handle. -/
theorem stdPairing_of_lt {g m : ℕ} {i : Fin (2 * g + m)} (h : (i : ℕ) < 2 * g) (b : Bool) :
    (stdPairing g m (i, b) : ℕ) = 4 * ((i : ℕ) / 2) + (i : ℕ) % 2 + (if b then 0 else 2) :=
  if_pos h

/-- The class of a gap of the standard pairing. -/
def stdClass (g m : ℕ) (j : Fin (2 * (2 * g + m))) : Fin (m + 1) :=
  if h : 4 * g ≤ (j : ℕ) ∧ (j : ℕ) % 2 = 0 then ⟨((j : ℕ) - 4 * g) / 2 + 1, by omega⟩ else 0

/-- Meeting gaps of the standard pairing are in one class. -/
theorem stdClass_eq_of_gapMeets {g m : ℕ} {j k : Fin (2 * (2 * g + m))}
    (h : GapMeets (stdPairing g m) j k) : stdClass g m j = stdClass g m k := by
  obtain ⟨⟨i, b⟩, rfl, hk⟩ := h
  have hi := i.2
  have hk' : (k : ℕ) = if (stdPairing g m (i, !b) : ℕ) = 0 then 2 * (2 * g + m) - 1
      else (stdPairing g m (i, !b) : ℕ) - 1 := by
    have hl := (stdPairing g m (i, !b)).2
    split_ifs with h0
    · rw [hk, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [hk, show (stdPairing g m (i, !b) : ℕ) + (2 * (2 * g + m) - 1) =
        ((stdPairing g m (i, !b) : ℕ) - 1) + 2 * (2 * g + m) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have he := fun c => show ((stdPairing g m (i, c) : Fin _) : ℕ) =
    if (i : ℕ) < 2 * g then 4 * ((i : ℕ) / 2) + (i : ℕ) % 2 + (if c then 0 else 2)
      else 2 * (i : ℕ) + (if c then 0 else 1) from rfl
  rw [he] at hk'
  apply Fin.ext
  simp only [stdClass, he]
  cases b <;> simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false,
    add_zero] at hk' ⊢ <;> split_ifs at hk' ⊢ <;> simp only [Fin.val_zero] <;>
    (try split_ifs at hk' ⊢) <;> (try simp only [Fin.val_zero]) <;>
    first | omega | contradiction

/-- The gaps in one class of the standard pairing are linked. -/
theorem eqvGen_of_stdClass_eq {g m : ℕ} {j k : Fin (2 * (2 * g + m))}
    (h : stdClass g m j = stdClass g m k) :
    Relation.EqvGen (GapMeets (stdPairing g m)) j k := by
  have hlast : 2 * (2 * g + m) - 1 < 2 * (2 * g + m) := by have := j.2; omega
  let R := Relation.EqvGen (GapMeets (stdPairing g m))
  have heqv : Equivalence R := Relation.EqvGen.is_equivalence _
  -- a meeting, read off the ends
  have step : ∀ (i : Fin (2 * g + m)) (b : Bool) (a c : Fin (2 * (2 * g + m))),
      (a : ℕ) = stdPairing g m (i, b) →
      ((c : ℕ) + 1 = stdPairing g m (i, !b) ∨
        ((stdPairing g m (i, !b) : ℕ) = 0 ∧ (c : ℕ) = 2 * (2 * g + m) - 1)) → R a c := by
    intro i b a c ha hc
    refine .rel _ _ ⟨(i, b), Fin.ext ha, ?_⟩
    rcases hc with hc | ⟨h0, hc⟩
    · rw [show (stdPairing g m (i, !b) : ℕ) + (2 * (2 * g + m) - 1) =
        (c : ℕ) + 2 * (2 * g + m) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
    · rw [h0, zero_add, hc, Nat.mod_eq_of_lt hlast]
  let top : Fin (2 * (2 * g + m)) := ⟨_, hlast⟩
  have hblock : ∀ q, ∀ hq : q < g, ∀ r : Fin 4,
      R ⟨4 * q + r, by omega⟩ top := by
    intro q
    induction q with
    | zero =>
      intro hq r
      have h2 : R ⟨2, by omega⟩ top := step ⟨0, by omega⟩ false _ _
        (by simp [stdPairing, show 0 < 2 * g by omega])
        (Or.inr ⟨by simp [stdPairing, show 0 < 2 * g by omega], rfl⟩)
      have h1 : R ⟨1, by omega⟩ ⟨2, by omega⟩ := step ⟨1, by omega⟩ true _ _
        (by simp [stdPairing, show 1 < 2 * g by omega])
        (Or.inl (by simp [stdPairing, show 1 < 2 * g by omega]))
      have h0 : R ⟨0, by omega⟩ ⟨1, by omega⟩ := step ⟨0, by omega⟩ true _ _
        (by simp [stdPairing, show 0 < 2 * g by omega])
        (Or.inl (by simp [stdPairing, show 0 < 2 * g by omega]))
      have h3 : R ⟨3, by omega⟩ ⟨0, by omega⟩ := step ⟨1, by omega⟩ false _ _
        (by simp [stdPairing, show 1 < 2 * g by omega])
        (Or.inl (by simp [stdPairing, show 1 < 2 * g by omega]))
      fin_cases r
      exacts [heqv.trans h0 (heqv.trans h1 h2), heqv.trans h1 h2, h2,
        heqv.trans h3 (heqv.trans h0 (heqv.trans h1 h2))]
    | succ q ih =>
      intro hq r
      have e0 : (⟨2 * (q + 1), by omega⟩ : Fin (2 * g + m)).1 < 2 * g := by simp; omega
      have e1 : (⟨2 * (q + 1) + 1, by omega⟩ : Fin (2 * g + m)).1 < 2 * g := by simp; omega
      have h2 : R ⟨4 * (q + 1) + 2, by omega⟩ ⟨4 * q + 3, by omega⟩ :=
        step ⟨2 * (q + 1), by omega⟩ false _ _
          (by rw [stdPairing_of_lt (by exact e0)]; simp)
          (Or.inl (by rw [stdPairing_of_lt (by exact e0)]; simp; omega))
      have h1 : R ⟨4 * (q + 1) + 1, by omega⟩ ⟨4 * (q + 1) + 2, by omega⟩ :=
        step ⟨2 * (q + 1) + 1, by omega⟩ true _ _
          (by rw [stdPairing_of_lt (by exact e1)]; simp; omega)
          (Or.inl (by rw [stdPairing_of_lt (by exact e1)]; simp; omega))
      have h0 : R ⟨4 * (q + 1), by omega⟩ ⟨4 * (q + 1) + 1, by omega⟩ :=
        step ⟨2 * (q + 1), by omega⟩ true _ _
          (by rw [stdPairing_of_lt (by exact e0)]; simp)
          (Or.inl (by rw [stdPairing_of_lt (by exact e0)]; simp))
      have h3 : R ⟨4 * (q + 1) + 3, by omega⟩ ⟨4 * (q + 1), by omega⟩ :=
        step ⟨2 * (q + 1) + 1, by omega⟩ false _ _
          (by rw [stdPairing_of_lt (by exact e1)]; simp; omega)
          (Or.inl (by rw [stdPairing_of_lt (by exact e1)]; simp; omega))
      have hbase := heqv.trans h2 (ih (by omega) 3)
      fin_cases r
      exacts [heqv.trans h0 (heqv.trans h1 hbase), heqv.trans h1 hbase, hbase,
        heqv.trans h3 (heqv.trans h0 (heqv.trans h1 hbase))]
  have htail : ∀ l, ∀ hl : l < m, R ⟨4 * g + 2 * l + 1, by omega⟩ top := by
    intro l
    induction l with
    | zero =>
      intro hl
      rcases Nat.eq_zero_or_pos g with hg | hg
      · exact step ⟨2 * g, by omega⟩ false _ _ (by simp [stdPairing]; omega)
          (Or.inr ⟨by simp [stdPairing]; omega, rfl⟩)
      · refine heqv.trans (step ⟨2 * g, by omega⟩ false _ ⟨4 * g - 1, by omega⟩
          (by simp [stdPairing]; omega) (Or.inl (by simp [stdPairing]; omega))) ?_
        have := hblock (g - 1) (by omega) 3
        convert this using 2
        simp
        omega
    | succ l ih =>
      intro hl
      exact heqv.trans (step ⟨2 * g + (l + 1), by omega⟩ false _ _
        (by simp [stdPairing]; omega) (Or.inl (by simp [stdPairing]; omega))) (ih (by omega))
  have hzero : ∀ j : Fin (2 * (2 * g + m)), ¬ (4 * g ≤ (j : ℕ) ∧ (j : ℕ) % 2 = 0) → R j top := by
    intro j hj
    rcases lt_or_ge (j : ℕ) (4 * g) with hlt | hge
    · have := hblock ((j : ℕ) / 4) (by omega) ⟨(j : ℕ) % 4, by omega⟩
      convert this using 2
      simp
      omega
    · have := hj
      have h2 := htail (((j : ℕ) - 4 * g) / 2) (by omega)
      convert h2 using 2
      omega
  by_cases hj : 4 * g ≤ (j : ℕ) ∧ (j : ℕ) % 2 = 0 <;>
    by_cases hk : 4 * g ≤ (k : ℕ) ∧ (k : ℕ) % 2 = 0
  · have hjk : j = k := Fin.ext (by
      simp only [stdClass, dif_pos hj, dif_pos hk, Fin.mk.injEq] at h
      omega)
    exact hjk ▸ heqv.refl j
  · simp only [stdClass, dif_pos hj, dif_neg hk, Fin.ext_iff, Fin.val_zero] at h
    omega
  · simp only [stdClass, dif_pos hk, dif_neg hj, Fin.ext_iff, Fin.val_zero] at h
    omega
  · exact heqv.trans (hzero j hj) (heqv.symm (hzero k hk))

/-- **The number of boundary circles of the standard pairing.** -/
theorem card_boundary_stdPairing {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {g m : ℕ} {Q : ℂ → X}
    {S : Fin (2 * g + m) → ℝ × ℝ → X} {G : Fin (2 * g + m) → X → ℝ × ℝ}
    (h : IsBandedModel (stdPairing g m) Q S G) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary X)) = m + 1 := by
  rcases Nat.eq_zero_or_pos (2 * g + m) with hd | hd
  · rw [h.card_boundary_zero hd]
    omega
  · rw [h.card_boundary hd ((Fintype.bijective_iff_injective_and_card _).2
      ⟨injective_stdPairing g m, by simp [mul_comm]⟩) (stdClass g m) ?_
      (fun _ _ => stdClass_eq_of_gapMeets) fun _ _ => eqvGen_of_stdClass_eq, Nat.card_fin]
    intro c
    refine Fin.cases ?_ (fun l => ?_) c
    · exact ⟨⟨2 * (2 * g + m) - 1, by omega⟩, dif_neg (by simp; omega)⟩
    · refine ⟨⟨4 * g + 2 * l, by omega⟩, ?_⟩
      exact (dif_pos ⟨by simp, by simp; omega⟩).trans (Fin.ext (by simp))

end FarFloer.Contact.BandedDisc

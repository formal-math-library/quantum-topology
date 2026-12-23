/-
The third move where the swept line passes a positive double point of the rest.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.TriangleWindow
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Layers
import Canon.Lemmas.Diagram.EventDisc
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The triangle of a sweep

Let the line of a level pass a positive double point of the rest.  Lifted by `u β` for a small bump
`β` at its place, the swung arc changes only inside a small disc about the shadow of that point.
There three arcs meet pairwise once, in three layers and positively, and along each arc the order
of the crossings changes with the sign of `u`: a positive third move.

## The proof

1. A small disc about the double point meets the position at rest in one run of each of its three
   branches (`IsTriangleWindow.exists_disc`), and small lifts move points only inside it
   (`IsSweepRest.dist_lt_or_eq`), so that their pictures are changed in the disc
   (`changedInDisc_of_near`).
2. A lifted line meets each strand of the rest once, and so the branches of a lifted position meet
   pairwise once, the arc over both strands or under both (`IsSweepRest.exists_hasCrossings`).
3. The speeds of these crossings along the arc differ by a multiple of the determinant of the
   strands (`speed_sub_speed`); hence the orders at `u` and `-u` are opposite, which makes a third
   move (`exists_layers`, `IsLayered.isMoveArcs`).

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_triangle`: **the triangle.**
-/

noncomputable section

open FoamCat Knot Set Filter Metric
open FloerLinks.SphereLoops
open Diagram (PlaneDiagram vertProj planeDet SameParam)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L M K Q : Link (𝓡 3) Space n} {i j k : Fin n} {a b : ℝ} {ρ r : ℝ → ℝ}
  {c θ₁ θ₂ σ θ κ R : ℝ}

/-- Small changes of both coordinates move a plane point little. -/
theorem dist_vertProj_le (p q : Space) :
    dist (vertProj p) (vertProj q) ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [vertProj, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]

/-- Near the place of a strand the points of its line, slightly lifted, are near the strand. -/
private theorem dist_lt_of_lifted (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) {w s : ℝ}
    (hw : w * (1 + 1 / c) ≤ R / 4) (hs : |s| < R / 16) {p : Space} (h₀ : |p 0 - M j θ 0| < w)
    (h₁ : p 1 = 4 * (sideLine c σ (level M c σ j θ) (p 0) + s)) :
    dist (vertProj p) (vertProj (M j θ)) < R := by
  have hgap : M j θ 1 = 4 * sideLine c σ (level M c σ j θ) (M j θ 0) := by
    have := congrFun (restGap_sideLine (M := M) hσ hc.ne' (level M c σ j θ) j) θ
    simp only [restGap, sub_self, mul_zero] at this
    exact sub_eq_zero.1 this
  have e : p 1 - M j θ 1 = σ / c * (p 0 - M j θ 0) + 4 * s := by
    rw [h₁, hgap]
    simp only [sideLine]
    field_simp
    ring
  have e₁ : |σ / c * (p 0 - M j θ 0)| ≤ 1 / c * w := by
    rw [abs_mul, abs_div, abs_of_pos hc, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp]
    exact mul_le_mul_of_nonneg_left h₀.le (by positivity)
  have e₂ := abs_add_le (σ / c * (p 0 - M j θ 0)) (4 * s)
  rw [abs_mul 4 s, abs_of_pos (four_pos (α := ℝ)), ← e] at e₂
  linarith [dist_vertProj_le p (M j θ), abs_nonneg s]

/-- **Small lifts move points only inside the disc**: lifting its line by a small multiple of a
bump at the place of a strand changes the arc only where it is near the strand. -/
private theorem IsSweepRest.dist_lt_or_eq (h : IsSweepRest L M i a b ρ c θ₁ θ₂)
    (hσ : σ = 1 ∨ σ = -1) {β : ContDiffBump (M j θ 0)} (hβ : β.rOut ≤ 1 - |M j θ 0|)
    (hβR : β.rOut * (1 + 1 / c) ≤ R / 4) {u : ℝ} (hu : |u| < R / 16)
    (hK : ∀ l v, K l v = sweptCurve M i ρ σ (sideLine c σ (level M c σ j θ)) l v)
    (hQ : ∀ l v, Q l v = sweptCurve M i ρ σ
      (fun z => sideLine c σ (level M c σ j θ) z + u * β z) l v) (l : Fin n) (v : ℝ) :
    dist (vertProj (K l v)) (vertProj (M j θ)) < R ∧
      dist (vertProj (Q l v)) (vertProj (M j θ)) < R ∨ Q l v = K l v := by
  obtain ⟨z, hzv⟩ := exists_reduced i a b l v
  rw [← (K.periodic l).int_mul z v, ← (Q.periodic l).int_mul z v]
  generalize v + z * (2 * Real.pi) = v' at hzv ⊢
  rcases hzv with ⟨rfl, hI⟩ | hO
  · by_cases hb : β (M l v' 0) = 0
    · exact .inr (by simp [hQ, hK, sweptCurve, hb])
    have hnear : |M l v' 0 - M j θ 0| < β.rOut := by
      by_contra hge
      exact hb (β.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 hge))
    have hlt1 : |M l v' 0| < 1 := by linarith [abs_sub_abs_le_abs_sub (M l v' 0) (M j θ 0)]
    have hmid := h.mem_middle (Ioo_subset_Icc_self hI) hlt1
    have hs : |u * β (M l v' 0)| < R / 16 := by
      rw [abs_mul, abs_of_nonneg (β.nonneg' _)]
      exact (mul_le_of_le_one_right (abs_nonneg u) β.le_one).trans_lt hu
    obtain ⟨a₀, a₁, -⟩ := h.middle_apply hK hmid hlt1.le
    obtain ⟨b₀, b₁, -⟩ := h.middle_apply hQ hmid hlt1.le
    exact .inl ⟨dist_lt_of_lifted hσ h.pos hβR (s := 0)
      (by rw [abs_zero]; exact (abs_nonneg u).trans_lt hu) (by rwa [a₀])
      (by rw [a₁, a₀, add_zero]), dist_lt_of_lifted hσ h.pos hβR hs (by rwa [b₀])
      (by rw [b₁, b₀])⟩
  · exact .inr (by rw [h.swept_off hQ hO, h.swept_off hK hO])

/-- The speeds at which two strands meet a lifted line differ by a positive multiple of their
determinant. -/
private theorem speed_sub_speed (hσ : σ = 1 ∨ σ = -1) (hj : 0 < deriv (level M c σ j) θ)
    (hk : 0 < deriv (level M c σ k) κ) :
    deriv (M j) θ 0 * (-4 * σ * c / deriv (level M c σ j) θ) -
        deriv (M k) κ 0 * (-4 * σ * c / deriv (level M c σ k) κ) =
      4 * c ^ 2 * planeDet (deriv (fun u => vertProj (M j u)) θ)
        (deriv (fun u => vertProj (M k u)) κ) /
        (deriv (level M c σ j) θ * deriv (level M c σ k) κ) := by
  rw [deriv_shadow, deriv_shadow]
  simp only [planeDet, vertProj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  rw [deriv_level, deriv_level]
  rcases hσ with rfl | rfl <;> ring

/-- The line `r` meets the strand `l` of the rest once over `[lo, hi]`, at `s`, and there the strand
crosses it in the direction of the side. -/
private structure MeetsOnce (M : Link (𝓡 3) Space n) (σ : ℝ) (r : ℝ → ℝ) (l : Fin n)
    (lo hi s : ℝ) : Prop where
  /-- The parameter is inside. -/
  mem : s ∈ Ioo lo hi
  /-- It is the only one. -/
  gap_iff : ∀ v ∈ Icc lo hi, restGap M r l v = 0 ↔ v = s
  /-- The crossing has a direction. -/
  forwards : 0 < -σ * deriv (restGap M r l) s

/-- The crossings of the three branches in a picture: the rest at `θ` and `κ`, the arc with the
first strand at `φ` and `s` and with the second one at `ψ` and `t`, the arc over both or under
both. -/
private structure HasCrossings (D : PlaneDiagram n) (M : Link (𝓡 3) Space n) (σ : ℝ)
    (I : Fin 3 → Fin n) (A B : Fin 3 → ℝ) (θ κ s t φ ψ : ℝ) : Prop where
  /-- The parameters on the arc are inside. -/
  mem : φ ∈ Ioo (A 2) (B 2) ∧ ψ ∈ Ioo (A 2) (B 2)
  /-- The arc is there at the places of the strands. -/
  place : M (I 2) φ 0 = M (I 0) s 0 ∧ M (I 2) ψ 0 = M (I 1) t 0
  /-- No branch meets itself. -/
  injOn : ∀ q, InjOn (D (I q)) (Icc (A q) (B q))
  /-- The strands meet once. -/
  rest_iff : ∀ v ∈ Icc (A 0) (B 0), ∀ w ∈ Icc (A 1) (B 1),
    D (I 0) v = D (I 1) w ↔ v = θ ∧ w = κ
  /-- The arc meets the first strand once. -/
  first_iff : ∀ v ∈ Icc (A 2) (B 2), ∀ w ∈ Icc (A 0) (B 0),
    D (I 2) v = D (I 0) w ↔ v = φ ∧ w = s
  /-- The arc meets the second strand once. -/
  second_iff : ∀ v ∈ Icc (A 2) (B 2), ∀ w ∈ Icc (A 1) (B 1),
    D (I 2) v = D (I 1) w ↔ v = ψ ∧ w = t
  /-- The first strand is over the second one. -/
  over_rest : D.IsOver (I 0) θ
  /-- On the one side the arc is over both. -/
  over_arc : σ = 1 → D.IsOver (I 2) φ ∧ D.IsOver (I 2) ψ
  /-- On the other side it is under both. -/
  under_arc : σ = -1 → D.IsOver (I 0) s ∧ D.IsOver (I 1) t
  /-- The strands cross as at rest. -/
  det_rest : planeDet (deriv (D (I 0)) θ) (deriv (D (I 1)) κ) =
    planeDet (deriv (fun v => vertProj (M (I 0) v)) θ) (deriv (fun v => vertProj (M (I 1) v)) κ)
  /-- The arc crosses the first strand as the side says. -/
  det_first : 0 < σ * planeDet (deriv (D (I 2)) φ) (deriv (D (I 0)) s)
  /-- The arc crosses the second strand as the side says. -/
  det_second : 0 < σ * planeDet (deriv (D (I 2)) ψ) (deriv (D (I 1)) t)

/-- **The three crossings of a lifted position.** If its line meets each strand of the rest once in
the windows, at places that the arc passes there, the branches meet pairwise once, in layers. -/
private theorem IsSweepRest.exists_hasCrossings (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {ε w φ : ℝ}
    (W : IsTriangleWindow M K i a b θ₁ θ₂ c σ ε ![j, k, i] ![θ, κ, φ] w) (hj : OffArc i a b j θ)
    (hk : OffArc i a b k κ) (hp : planeProj (M j θ) = planeProj (M k κ)) (hlt : M k κ 2 < M j θ 2)
    {A B : Fin 3 → ℝ} (hwin : ∀ q, ∀ v ∈ Icc (A q) (B q), |v - ![θ, κ, φ] q| ≤ w)
    (hτ : ∀ q, ![θ, κ, φ] q ∈ Ioo (A q) (B q)) (hr : ContDiff ℝ ∞ r)
    (hQ : ∀ l v, Q l v = sweptCurve M i ρ σ r l v) {s t : ℝ}
    (hs : MeetsOnce M σ r j (A 0) (B 0) s) (ht : MeetsOnce M σ r k (A 1) (B 1) t)
    (hsX : M j s 0 ∈ Ioo (M i (B 2) 0) (M i (A 2) 0))
    (htX : M k t 0 ∈ Ioo (M i (B 2) 0) (M i (A 2) 0)) {D : PlaneDiagram n}
    (hD : D.IsProjectionOf Q) :
    ∃ φ' ψ, HasCrossings D M σ ![j, k, i] A B θ κ s t φ' ψ := by
  have hle : A 2 ≤ B 2 := ((hτ 2).1.trans (hτ 2).2).le
  have hanti := h.strictAntiOn_middle
  have hmI : ∀ v ∈ Icc (A 2) (B 2), v ∈ Ioo θ₁ θ₂ ∧ |M i v 0| < 1 := fun v hv =>
    W.middle v (hwin 2 v hv)
  obtain ⟨φj, hφj, eφj⟩ := intermediate_value_Ioo' hle
    (contDiff_linkCoord M i 0).continuous.continuousOn hsX
  obtain ⟨φk, hφk, eφk⟩ := intermediate_value_Ioo' hle
    (contDiff_linkCoord M i 0).continuous.continuousOn htX
  have hd : ∀ l, D l = fun v => vertProj (Q l v) := fun l => funext (hD.1 l)
  have hr0 : ∀ v ∈ Icc (A 0) (B 0), OffArc i a b j v := fun v hv =>
    (W.rest 0 (by decide) v (hwin 0 v hv)).1
  have hr1 : ∀ v ∈ Icc (A 1) (B 1), OffArc i a b k v := fun v hv =>
    (W.rest 1 (by decide) v (hwin 1 v hv)).1
  have hjk : ∀ v ∈ Icc (A 0) (B 0), ∀ v' ∈ Icc (A 1) (B 1),
      D j v = D k v' ↔ v = θ ∧ v' = κ := fun v hv v' hv' => by
    rw [hD.1, hD.1, h.swept_off hQ (hr0 v hv), h.swept_off hQ (hr1 v' hv')]
    exact ⟨W.meet v v' (hwin 0 v hv) (hwin 1 v' hv'),
      fun ⟨e, e'⟩ => by rw [e, e']; exact vertProj_eq_iff.2 hp⟩
  have hmj : ∀ v ∈ Icc (A 2) (B 2), ∀ v' ∈ Icc (A 0) (B 0),
      D i v = D j v' ↔ v = φj ∧ v' = s := fun v hv v' hv' => by
    rw [hD.1, hD.1, h.middle_meet_iff hQ (hmI v hv).1 (hmI v hv).2.le (hr0 v' hv'),
      hs.gap_iff v' hv']
    exact ⟨fun ⟨e, e'⟩ => ⟨hanti.injOn (Ioo_subset_Icc_self (hmI v hv).1)
      (Ioo_subset_Icc_self (hmI φj (Ioo_subset_Icc_self hφj)).1) (by rw [e, e']; exact eφj.symm),
      e'⟩, fun ⟨e, e'⟩ => ⟨by rw [e, e']; exact eφj, e'⟩⟩
  have hmk : ∀ v ∈ Icc (A 2) (B 2), ∀ v' ∈ Icc (A 1) (B 1),
      D i v = D k v' ↔ v = φk ∧ v' = t := fun v hv v' hv' => by
    rw [hD.1, hD.1, h.middle_meet_iff hQ (hmI v hv).1 (hmI v hv).2.le (hr1 v' hv'),
      ht.gap_iff v' hv']
    exact ⟨fun ⟨e, e'⟩ => ⟨hanti.injOn (Ioo_subset_Icc_self (hmI v hv).1)
      (Ioo_subset_Icc_self (hmI φk (Ioo_subset_Icc_self hφk)).1) (by rw [e, e']; exact eφk.symm),
      e'⟩, fun ⟨e, e'⟩ => ⟨by rw [e, e']; exact eφk, e'⟩⟩
  have hθm := Ioo_subset_Icc_self (hτ 0)
  have hκm := Ioo_subset_Icc_self (hτ 1)
  have hφjm := Ioo_subset_Icc_self hφj
  have hφkm := Ioo_subset_Icc_self hφk
  have hsm := Ioo_subset_Icc_self hs.mem
  have htm := Ioo_subset_Icc_self ht.mem
  have n01 := W.apart 0 1 (by decide) θ κ (hwin 0 θ hθm) (hwin 1 κ hκm)
  have n20 := W.apart 2 0 (by decide) φj s (hwin 2 φj hφjm) (hwin 0 _ hsm)
  have n21 := W.apart 2 1 (by decide) φk t (hwin 2 φk hφkm) (hwin 1 _ htm)
  have ej := (hmj φj hφjm s hsm).2 ⟨rfl, rfl⟩
  have ek := (hmk φk hφkm t htm).2 ⟨rfl, rfl⟩
  have hz : ∀ {l v}, OffArc i a b l v → -4 < Q l v 2 ∧ Q l v 2 < 4 := fun hv => by
    rw [h.swept_off hQ hv]
    constructor <;> linarith [abs_le.1 (h.abs_coord_le_one hv 2)]
  have hzi : ∀ v ∈ Icc (A 2) (B 2), Q i v 2 = 4 * σ := fun v hv =>
    (h.middle_apply hQ (hmI v hv).1 (hmI v hv).2.le).2.2
  refine ⟨φj, φk, ⟨hφj, hφk⟩, ⟨eφj, eφk⟩, fun q v hv v' hv' e => ?_, hjk, hmj, hmk, ?_,
    fun hσ => ⟨?_, ?_⟩, fun hσ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hD.1, hD.1] at e
    fin_cases q
    · change vertProj (Q j v) = vertProj (Q j v') at e
      rw [h.swept_off hQ (hr0 v hv), h.swept_off hQ (hr0 v' hv')] at e
      exact W.rest_injOn (q := 0) (by decide) (hwin 0 v hv) (hwin 0 v' hv') e
    · change vertProj (Q k v) = vertProj (Q k v') at e
      rw [h.swept_off hQ (hr1 v hv), h.swept_off hQ (hr1 v' hv')] at e
      exact W.rest_injOn (q := 1) (by decide) (hwin 1 v hv) (hwin 1 v' hv') e
    · refine hanti.injOn (Ioo_subset_Icc_self (hmI v hv).1) (Ioo_subset_Icc_self (hmI v' hv').1) ?_
      have e0 := (vertProj_eq_iff_coord.1 e).1
      rwa [swept_apply_zero hQ, swept_apply_zero hQ] at e0
  · refine (hD.2 j k θ κ ((hjk θ hθm κ hκm).2 ⟨rfl, rfl⟩) n01).2 ?_
    rwa [h.swept_off hQ hj, h.swept_off hQ hk]
  · refine (hD.2 i j φj s ej n20).2 ?_
    rw [hzi φj hφjm, hσ, mul_one]
    exact (hz (hr0 _ hsm)).2
  · refine (hD.2 i k φk t ek n21).2 ?_
    rw [hzi φk hφkm, hσ, mul_one]
    exact (hz (hr1 _ htm)).2
  · refine (hD.2 j i s φj ej.symm fun e => n20 e.symm).2 ?_
    rw [hzi φj hφjm, hσ, mul_neg_one]
    exact (hz (hr0 _ hsm)).1
  · refine (hD.2 k i t φk ek.symm fun e => n21 e.symm).2 ?_
    rw [hzi φk hφkm, hσ, mul_neg_one]
    exact (hz (hr1 _ htm)).1
  · show planeDet (deriv (D j) θ) (deriv (D k) κ) = _
    rw [hd j, hd k, deriv_shadow, deriv_shadow, h.deriv_swept_off hQ hr hj,
      h.deriv_swept_off hQ hr hk, ← deriv_shadow, ← deriv_shadow]
    rfl
  · show 0 < σ * planeDet (deriv (D i) φj) (deriv (D j) s)
    rw [hd i, hd j, h.planeDet_middle hQ hr (hmI φj hφjm).1 (hmI φj hφjm).2.le (hr0 _ hsm) eφj]
    nlinarith [h.deriv_place_neg (hmI φj hφjm).1, hs.forwards]
  · show 0 < σ * planeDet (deriv (D i) φk) (deriv (D k) t)
    rw [hd i, hd k, h.planeDet_middle hQ hr (hmI φk hφkm).1 (hmI φk hφkm).2.le (hr1 _ htm) eφk]
    nlinarith [h.deriv_place_neg (hmI φk hφkm).1, ht.forwards]

/-- Two pictures of three arcs in layers, the arc `T` over `Md` at `X` and over `Bt` at `Y` and the
arc `Md` over `Bt` at `Z`: the crossings are positive and have opposite orders along each arc. -/
private structure IsLayered (P : Fin 2 → PlaneDiagram n) (I : Fin 3 → Fin n) (A B : Fin 3 → ℝ)
    (T Md Bt : Fin 3) (X Y Z : Fin 2 → ℝ × ℝ) : Prop where
  /-- The layers are three. -/
  ne : T ≠ Md ∧ T ≠ Bt ∧ Md ≠ Bt
  /-- These are all crossings. -/
  crossings : ∀ e, MoveStep.arcCrossings (P e) I A B = {((T, (X e).1), Md, (X e).2),
    ((T, (Y e).1), Bt, (Y e).2), ((Md, (Z e).1), Bt, (Z e).2)}
  /-- They are positive. -/
  signs : CyclicThird.IsPositiveSigns
    (planeDet (deriv (P 0 (I T)) (X 0).1) (deriv (P 0 (I Md)) (X 0).2))
    (planeDet (deriv (P 0 (I T)) (Y 0).1) (deriv (P 0 (I Bt)) (Y 0).2))
    (planeDet (deriv (P 0 (I Md)) (Z 0).1) (deriv (P 0 (I Bt)) (Z 0).2))
  /-- The orders are opposite. -/
  orders : ((X 0).1 < (Y 0).1 ∧ (Y 1).1 < (X 1).1 ∨ (Y 0).1 < (X 0).1 ∧ (X 1).1 < (Y 1).1) ∧
    ((X 0).2 < (Z 0).1 ∧ (Z 1).1 < (X 1).2 ∨ (Z 0).1 < (X 0).2 ∧ (X 1).2 < (Z 1).1) ∧
    ((Y 0).2 < (Z 0).2 ∧ (Z 1).2 < (Y 1).2 ∨ (Z 0).2 < (Y 0).2 ∧ (Y 1).2 < (Z 1).2)
  /-- The crossings are inside the arcs. -/
  mem : ∀ e, (X e).1 ∈ Ioo (A T) (B T) ∧ (Y e).1 ∈ Ioo (A T) (B T) ∧ (Z e).1 ∈ Ioo (A Md) (B Md)

/-- **A positive third move.** Two pictures with these crossings, whose orders along each branch
are opposite, have them in three layers. -/
private theorem exists_layers (hσ : σ = 1 ∨ σ = -1) {P : Fin 2 → PlaneDiagram n}
    {I : Fin 3 → Fin n} {A B : Fin 3 → ℝ} {s t φ ψ : Fin 2 → ℝ}
    (h : ∀ e, HasCrossings (P e) M σ I A B θ κ (s e) (t e) (φ e) (ψ e))
    (hτ : θ ∈ Ioo (A 0) (B 0) ∧ κ ∈ Ioo (A 1) (B 1))
    (hst : ∀ e, s e ∈ Ioo (A 0) (B 0) ∧ t e ∈ Ioo (A 1) (B 1))
    (hne : ∀ q q', q ≠ q' → ∀ v ∈ Ioo (A q) (B q), ∀ w ∈ Ioo (A q') (B q'),
      ¬ SameParam (I q) (I q') v w)
    (hpos : 0 < planeDet (deriv (fun v => vertProj (M (I 0) v)) θ)
      (deriv (fun v => vertProj (M (I 1) v)) κ))
    (hs : s 0 < θ ∧ θ < s 1 ∨ θ < s 0 ∧ s 1 < θ) (ht : t 0 < κ ∧ κ < t 1 ∨ κ < t 0 ∧ t 1 < κ)
    (hφ : φ 0 < ψ 0 ∧ ψ 1 < φ 1 ∨ ψ 0 < φ 0 ∧ φ 1 < ψ 1) :
    ∃ (T Md Bt : Fin 3) (X Y Z : Fin 2 → ℝ × ℝ), (T = 2 ∨ Bt = 2) ∧
      IsLayered P I A B T Md Bt X Y Z := by
  have hcl : ∀ {q v}, v ∈ Ioo (A q) (B q) → v ∈ Icc (A q) (B q) := fun hv =>
    Ioo_subset_Icc_self hv
  have hdet := (h 0).det_rest.trans_gt hpos
  have h₁ := (h 0).det_first
  have h₂ := (h 0).det_second
  rcases hσ with rfl | rfl
  · rw [one_mul] at h₁ h₂
    exact ⟨2, 0, 1, fun e => (φ e, s e), fun e => (ψ e, t e), fun _ => (θ, κ), .inl rfl,
      by decide, fun e => arcCrossings_of_layers (by decide) (by decide)
        (by decide) (h e).injOn (h e).first_iff (h e).second_iff (h e).rest_iff
        ⟨hcl (h e).mem.1, hcl (hst e).1⟩ ⟨hcl (h e).mem.2, hcl (hst e).2⟩ ⟨hcl hτ.1, hcl hτ.2⟩
        (hne 2 0 (by decide) _ (h e).mem.1 _ (hst e).1)
        (hne 2 1 (by decide) _ (h e).mem.2 _ (hst e).2) (hne 0 1 (by decide) _ hτ.1 _ hτ.2)
        ((h e).over_arc rfl).1 ((h e).over_arc rfl).2 (h e).over_rest,
      ⟨h₁, h₂, hdet⟩, ⟨hφ, hs, ht⟩, fun e => ⟨(h e).mem.1, (h e).mem.2, hτ.1⟩⟩
  · refine ⟨0, 1, 2, fun _ => (θ, κ), fun e => (s e, φ e), fun e => (t e, ψ e), .inr rfl,
      by decide, fun e => arcCrossings_of_layers (by decide) (by decide)
        (by decide) (h e).injOn (h e).rest_iff
        (fun v hv w hw => eq_comm.trans (((h e).first_iff w hw v hv).trans and_comm))
        (fun v hv w hw => eq_comm.trans (((h e).second_iff w hw v hv).trans and_comm))
        ⟨hcl hτ.1, hcl hτ.2⟩ ⟨hcl (hst e).1, hcl (h e).mem.1⟩ ⟨hcl (hst e).2, hcl (h e).mem.2⟩
        (hne 0 1 (by decide) _ hτ.1 _ hτ.2) (hne 0 2 (by decide) _ (hst e).1 _ (h e).mem.1)
        (hne 1 2 (by decide) _ (hst e).2 _ (h e).mem.2) (h e).over_rest
        ((h e).under_arc rfl).1 ((h e).under_arc rfl).2,
      ⟨hdet, ?_, ?_⟩, ⟨hs.symm, ht.symm, hφ⟩, fun e => ⟨hτ.1, (hst e).1, (hst e).2⟩⟩
    · simp only [planeDet] at h₁ ⊢
      linarith
    · simp only [planeDet] at h₂ ⊢
      linarith

/-- **Layered arcs make a third move**, if the pictures are changed in a disc along them. -/
private theorem IsLayered.isMoveArcs {P : Fin 2 → PlaneDiagram n} {I : Fin 3 → Fin n}
    {A B : Fin 3 → ℝ} {T Md Bt : Fin 3} {X Y Z : Fin 2 → ℝ × ℝ}
    (H : IsLayered P I A B T Md Bt X Y Z) {x : EuclideanSpace ℝ (Fin 2)} (hR : 0 < R)
    (hch : (P 0).ChangedInDisc (P 1) x R (MoveStep.OnArcs I A B) (MoveStep.InArcs I A B))
    (hlt : ∀ q, A q < B q) (hshort : ∀ q, B q < A q + 2 * Real.pi)
    (hne : ∀ q q', q ≠ q' → ∀ v ∈ Icc (A q) (B q), ∀ w ∈ Icc (A q') (B q'),
      ¬ SameParam (I q) (I q') v w) :
    MoveStep.IsMoveArcs P x R I A B := by
  obtain ⟨hTM, hTB, hMB⟩ := H.ne
  have hcard : ∀ e, (MoveStep.arcCrossings (P e) I A B).ncard = 3 := fun e => by
    rw [H.crossings e]
    exact ncard_eq_three.2 ⟨_, _, _, by simp [hMB], by simp [hTM], by simp [hTM], rfl⟩
  have hmeets : ∀ e, (P e).MeetsDisc x R (MoveStep.OnArcs I A B) (MoveStep.InArcs I A B) :=
    Fin.forall_fin_two.2 hch.2
  have hmem : ∀ e q v, v ∈ Ioo (A q) (B q) → P e (I q) v ∈ ball x R := fun e q v hv =>
    ((hmeets e).2 _ _).2 ⟨q, PlaneDiagram.inArc_of_mem hv⟩
  refine ⟨MoveStep.isArcPair_of_changed hR hch hlt hshort (fun q q' l v hq hq' => ?_)
    (fun e y hy => ?_), fun l v hno => (hch.1 l v hno).2,
    fun e => finite_of_ncard_ne_zero ((hcard e).trans_ne (by decide)),
    .inr (.inr (.inr (.inr ⟨rfl, hcard 0, hcard 1⟩))), fun _ e y hy => ?_,
    fun h2 => absurd h2 (by norm_num), fun _ => ⟨T, Md, Bt, X, Y, Z, hTM, hTB, hMB, H.crossings,
      H.signs, H.orders⟩⟩
  · by_contra hqq
    obtain ⟨v₁, hv₁, e₁⟩ := hq.exists_sameParam
    obtain ⟨v₂, hv₂, e₂⟩ := hq'.exists_sameParam
    exact hne q q' hqq v₁ hv₁ v₂ hv₂ (e₁.symm.trans e₂)
  · rw [H.crossings e] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hmem e T _ (H.mem e).1, hmem e T _ (H.mem e).2.1, hmem e Md _ (H.mem e).2.2]
  · rw [H.crossings e] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hTM, hTB, hMB]

/-- Points that agree with a third one unless both have their shadows in a set agree where one of
them has not. -/
private theorem eq_of_notMem {S : Set (EuclideanSpace ℝ (Fin 2))} {p q r : Space}
    (hp : vertProj r ∈ S ∧ vertProj p ∈ S ∨ p = r) (hq : vertProj r ∈ S ∧ vertProj q ∈ S ∨ q = r)
    (h : vertProj p ∉ S ∨ vertProj q ∉ S) : q = p := by
  rcases hp with ⟨hr, hp⟩ | rfl <;> rcases hq with ⟨hr', hq⟩ | rfl
  · exact absurd h (not_or.2 ⟨not_not.2 hp, not_not.2 hq⟩)
  · exact absurd h (not_or.2 ⟨not_not.2 hp, not_not.2 hr⟩)
  · exact absurd h (not_or.2 ⟨not_not.2 hr', not_not.2 hq⟩)
  · rfl

/-- **The disc of two lifts**: pictures of links that agree with a third one except inside a disc
are changed in it, along the runs of the third one. -/
private theorem changedInDisc_of_near {x : EuclideanSpace ℝ (Fin 2)}
    {N : Fin 2 → Link (𝓡 3) Space n} {P : Fin 2 → PlaneDiagram n}
    (hP : ∀ e, (P e).IsProjectionOf (N e))
    (hN : ∀ e l v, vertProj (K l v) ∈ ball x R ∧ vertProj (N e l v) ∈ ball x R ∨ N e l v = K l v)
    {I : Fin 3 → Fin n} {A B τ : Fin 3 → ℝ} {w : ℝ}
    (hsub : ∀ q, Icc (A q) (B q) ⊆ Icc (τ q - w) (τ q + w))
    (hrun : ∀ q, ∀ t ∈ Icc (τ q - w) (τ q + w),
      (dist (vertProj (K (I q) t)) x ≤ R ↔ t ∈ Icc (A q) (B q)) ∧
        (dist (vertProj (K (I q) t)) x < R ↔ t ∈ Ioo (A q) (B q)))
    (hloc : ∀ l v, dist (vertProj (K l v)) x ≤ R →
      ∃ q, PlaneDiagram.OnArc (I q) (τ q - w) (τ q + w) l v) :
    (P 0).ChangedInDisc (P 1) x R (MoveStep.OnArcs I A B) (MoveStep.InArcs I A B) := by
  have hball : ∀ e l v, (dist (P e l v) x ≤ R ↔ dist (vertProj (K l v)) x ≤ R) ∧
      (dist (P e l v) x < R ↔ dist (vertProj (K l v)) x < R) := fun e l v => by
    rw [(hP e).1]
    rcases hN e l v with ⟨h₁, h₂⟩ | h₁
    · exact ⟨iff_of_true (mem_ball.1 h₂).le (mem_ball.1 h₁).le, iff_of_true h₂ h₁⟩
    · rw [h₁]
      exact ⟨.rfl, .rfl⟩
  have hmeets : ∀ e, (P e).MeetsDisc x R (MoveStep.OnArcs I A B) (MoveStep.InArcs I A B) :=
    fun e => (P e).meetsDisc_of_boxes x R I (fun q => τ q - w) (fun q => τ q + w) A B hsub
      (fun q t ht => ⟨(hball e _ t).1.trans (hrun q t ht).1, (hball e _ t).2.trans (hrun q t ht).2⟩)
      (fun l v hno => lt_of_not_ge fun hle => by
        obtain ⟨q, hq⟩ := hloc l v ((hball e l v).1.1 hle)
        exact hno q hq)
  refine ⟨fun l v hno => ?_, hmeets 0, hmeets 1⟩
  have hfixed : ∀ l v, vertProj (N 0 l v) ∉ ball x R ∨ vertProj (N 1 l v) ∉ ball x R →
      N 1 l v = N 0 l v := fun l v => eq_of_notMem (hN 0 l v) (hN 1 l v)
  have hl : vertProj (N 0 l v) ∉ ball x R := by
    rw [← (hP 0).1]
    exact fun hm => hno (((hmeets 0).2 l v).1 hm)
  exact ⟨by rw [(hP 1).1, (hP 0).1, hfixed l v (.inl hl)],
    isOver_congr_of_fixed (hP 0) (hP 1) hfixed hl⟩

/-- **The disc of a triangle window**: some small disc about the double point meets the position at
rest in one run of each branch. -/
private theorem IsTriangleWindow.exists_disc {I : Fin 3 → Fin n} {τ : Fin 3 → ℝ} {ε w : ℝ}
    (W : IsTriangleWindow M K i a b θ₁ θ₂ c σ ε I τ w) {x : EuclideanSpace ℝ (Fin 2)}
    (hbr : ∀ q, vertProj (K (I q) (τ q)) = x)
    (hover : ∀ l v, vertProj (K l v) = x → ∃ q, SameParam (I q) l (τ q) v) :
    ∃ R > 0, R < ε ∧ ∃ A B : Fin 3 → ℝ,
      (∀ q, A q ∈ Ioo (τ q - w) (τ q) ∧ B q ∈ Ioo (τ q) (τ q + w)) ∧
      (∀ l v, dist (vertProj (K l v)) x ≤ R →
        ∃ q, PlaneDiagram.OnArc (I q) (τ q - w) (τ q + w) l v) ∧
      ∀ q, ∀ t ∈ Icc (τ q - w) (τ q + w),
        (dist (vertProj (K (I q) t)) x ≤ R ↔ t ∈ Icc (A q) (B q)) ∧
          (dist (vertProj (K (I q) t)) x < R ↔ t ∈ Ioo (A q) (B q)) := by
  have hγ : ∀ l, ContDiff ℝ 1 fun v => vertProj (K l v) := fun l =>
    (Diagram.vertProjL.contDiff.comp (K.contDiff l) : ContDiff ℝ ∞ _).of_le (by simp)
  obtain ⟨R, hR, ε', hε', harcs⟩ := Diagram.exists_disc_arcs hγ
    (fun l v => by simp only [K.periodic l v]) hbr hover W.pos
    (fun q t ht htne => by rw [← hbr q]; exact W.radial q t ht htne)
  obtain ⟨hloc, A, B, hAB⟩ := harcs _ (fun l => (hγ l).differentiable one_ne_zero)
    fun l t => by simpa using hε'.le
  refine ⟨R, hR, ?_, A, B, fun q => ⟨(hAB q).1, (hAB q).2.1⟩, hloc, fun q => (hAB q).2.2⟩
  obtain ⟨-, h₂⟩ := (hAB 0).2.2 (B 0) ⟨by linarith [(hAB 0).2.1.1, W.pos], (hAB 0).2.1.2.le⟩
  have hle : R ≤ dist (vertProj (K (I 0) (B 0))) x := not_lt.1 fun e => (h₂.1 e).2.ne rfl
  have hn := W.near 0 (B 0) (abs_le.2 ⟨by linarith [(hAB 0).2.1.1, W.pos],
    by linarith [(hAB 0).2.1.2]⟩)
  rw [hbr] at hn
  exact hle.trans_lt hn

/-- **The triangle of a sweep.**  At a positive double point of the rest some bump at its place
makes the lifted positions of its level differ by a positive third move in a small disc about it,
the two branches of the rest being the first two arcs and the moving third one over or under
both. -/
theorem IsSweepRest.exists_triangle (h : IsSweepRest L M i a b ρ c θ₁ θ₂)
    (hσ : σ = 1 ∨ σ = -1) (hj : OffArc i a b j θ) (hk : OffArc i a b k κ)
    (hp : planeProj (M j θ) = planeProj (M k κ))
    (hlt : M k κ 2 < M j θ 2)
    (hpos : 0 < planeDet (deriv (fun u => vertProj (M j u)) θ)
      (deriv (fun u => vertProj (M k u)) κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r < ε ∧ ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ 0 < β (M j θ 0) ∧
      ∀ Q : ℝ → Link (𝓡 3) Space n,
        (∀ u l v, Q u l v = sweptCurve M i ρ σ
          (fun z => sideLine c σ (level M c σ j θ) z + u * β z) l v) →
        ∀ᶠ η in 𝓝 (0 : ℝ), η ≠ 0 → ∀ P : Fin 2 → PlaneDiagram n,
          (P 0).IsProjectionOf (Q (-η)) → (P 1).IsProjectionOf (Q η) →
          (∃ lo hi : Fin 3 → ℝ, (lo 0 < θ ∧ θ < hi 0) ∧ (lo 1 < κ ∧ κ < hi 1) ∧
            MoveStep.IsMoveArcs P (vertProj (M j θ)) r ![j, k, i] lo hi ∧
            ((∀ z ∈ MoveStep.arcCrossings (P 0) ![j, k, i] lo hi, z.1.1 ≠ 2) ∨
              ∀ z ∈ MoveStep.arcCrossings (P 0) ![j, k, i] lo hi, z.2.1 ≠ 2)) ∧
          ∀ u, |u| ≤ |η| → ∀ l v, (vertProj (Q (-η) l v) ∉ closedBall (vertProj (M j θ)) r ∨
            vertProj (Q u l v) ∉ closedBall (vertProj (M j θ)) r) → Q u l v = Q (-η) l v := by
  have hc := h.pos
  set t₀ := level M c σ j θ
  have hz := h.abs_place_lt hj hk hp hlt
  have hpk : M k κ 0 = M j θ 0 := (congrArg Prod.fst hp).symm
  have hlevk : level M c σ k κ = t₀ := by
    simp only [t₀, level, hpk, show M k κ 1 = M j θ 1 from (congrArg Prod.snd hp).symm]
  obtain ⟨φ, hφ, hX, -⟩ := h.exists_middle hz
  obtain ⟨Q₀, -, hQ₀⟩ := h.exists_sweptFamily (V := ℝ)
    (r := fun _ => sideLine c σ t₀) ((contDiff_sideLine c σ t₀).comp contDiff_snd)
    (s := fun _ => σ) contDiff_const (fun _ _ => one_le_norm_of_side hσ _)
  set K := Q₀ 0
  have hK : ∀ l v, K l v = sweptCurve M i ρ σ (sideLine c σ t₀) l v := hQ₀ 0
  set I : Fin 3 → Fin n := ![j, k, i]
  set τ : Fin 3 → ℝ := ![θ, κ, φ]
  set x := vertProj (M j θ) with hx
  have hxK : vertProj (K j θ) = x := by rw [h.swept_off hK hj]
  obtain ⟨hek, hei⟩ := h.branches_eq hj hk hp hlt hσ hK hφ hX
  have hbr : ∀ q, vertProj (K (I q) (τ q)) = x := fun q => by
    fin_cases q
    exacts [hxK, hek.trans hxK, hei.trans hxK]
  obtain ⟨w, W⟩ := h.exists_triangleWindow hj hk hp hlt hσ hK hpos hφ hX hε
  obtain ⟨R, hR, hRε, A, B, hAB, hloc, hrun⟩ := W.exists_disc hbr
    fun l v e => h.exists_branch_over hj hk hp hlt hK hφ hX (e.trans hxK.symm)
  have hwin : ∀ q v, v ∈ Icc (A q) (B q) → |v - τ q| ≤ w := fun q v hv =>
    abs_le.2 ⟨by linarith [(hAB q).1.1, hv.1], by linarith [(hAB q).2.2, hv.2]⟩
  have hτ : ∀ q, τ q ∈ Ioo (A q) (B q) := fun q => ⟨(hAB q).1.2, (hAB q).2.1⟩
  -- the bump
  set z₀ := M j θ 0
  set wβ := min (1 - |z₀|) (R / (4 * (1 + 1 / c)))
  have hwβ : 0 < wβ := lt_min (by linarith) (by positivity)
  let β : ContDiffBump z₀ := ⟨wβ / 2, wβ, by positivity, by linarith⟩
  have hβ₁ : β z₀ = 1 := β.one_of_mem_closedBall (by simp [β]; linarith)
  refine ⟨R, hR, hRε, β, β.contDiff, by rw [hβ₁]; exact one_pos, fun Q hQ => ?_⟩
  have hru : ∀ u : ℝ, ContDiff ℝ ∞ fun z => sideLine c σ t₀ z + u * β z := fun u =>
    (contDiff_sideLine c σ t₀).add (contDiff_const.mul β.contDiff)
  have hwR : wβ * (1 + 1 / c) ≤ R / 4 := by
    rw [← le_div_iff₀ (by positivity), div_div]
    exact min_le_right _ _
  have hfix : ∀ u, |u| < R / 16 → ∀ l v, dist (vertProj (K l v)) x < R ∧
      dist (vertProj (Q u l v)) x < R ∨ Q u l v = K l v := fun u hu =>
    h.dist_lt_or_eq hσ (β := β) (min_le_left _ _) hwR hu hK (hQ u)
  -- the roots of the branches
  obtain ⟨sj, hsj, hjspeed, hjlim, hjX⟩ := exists_branch_roots M hσ hc (β := β) β.contDiff
    (τ := θ) (hτ 0) (t := t₀) rfl (fun v hv => (W.rest 0 (by decide) v (hwin 0 v hv)).2.2) hβ₁
  obtain ⟨sk, hsk, hkspeed, hklim, hkX⟩ := exists_branch_roots M hσ hc (β := β) β.contDiff
    (τ := κ) (l := k) (hτ 1) hlevk (fun v hv => (W.rest 1 (by decide) v (hwin 1 v hv)).2.2)
    (by rw [hpk, hβ₁])
  have hLj : 0 < deriv (level M c σ j) θ := h.forward σ hσ j θ hj (isDouble_pair hp hlt).1
  have hLk : 0 < deriv (level M c σ k) κ := h.forward σ hσ k κ hk (isDouble_pair hp hlt).2
  have hflipj := eventually_flip (d := fun u => sj u - θ) (by
    rcases hσ with rfl | rfl <;> simp [hc.ne', hLj.ne']) hjspeed
  have hflipk := eventually_flip (d := fun u => sk u - κ) (by
    rcases hσ with rfl | rfl <;> simp [hc.ne', hLk.ne']) hkspeed
  have hflipX := eventually_flip (d := fun u => M j (sj u) 0 - M k (sk u) 0) (l :=
      deriv (M j) θ 0 * (-4 * σ * c / deriv (level M c σ j) θ) -
        deriv (M k) κ 0 * (-4 * σ * c / deriv (level M c σ k) κ)) (by
    rw [speed_sub_speed hσ hLj hLk]
    exact (by positivity : (0 : ℝ) < _).ne')
    ((hjX.sub hkX).congr' (Eventually.of_forall fun u => by rw [hpk]; ring))
  have hanti := h.strictAntiOn_middle
  have hmI : ∀ v ∈ Icc (A 2) (B 2), v ∈ Ioo θ₁ θ₂ ∧ |M i v 0| < 1 := fun v hv =>
    W.middle v (hwin 2 v hv)
  have hXA : M j θ 0 < M i (A 2) 0 ∧ M i (B 2) 0 < M j θ 0 := by
    have hle : A 2 ≤ B 2 := ((hτ 2).1.trans (hτ 2).2).le
    rw [show M j θ 0 = M i φ 0 from hX.symm]
    exact ⟨hanti (Ioo_subset_Icc_self (hmI _ (left_mem_Icc.2 hle)).1) (Ioo_subset_Icc_self hφ)
      (hτ 2).1, hanti (Ioo_subset_Icc_self hφ) (Ioo_subset_Icc_self
        (hmI _ (right_mem_Icc.2 hle)).1) (hτ 2).2⟩
  -- what holds at small lifts
  have hgood : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < R / 16 ∧
      MeetsOnce M σ (fun z => sideLine c σ t₀ z + u * β z) j (A 0) (B 0) (sj u) ∧
      MeetsOnce M σ (fun z => sideLine c σ t₀ z + u * β z) k (A 1) (B 1) (sk u) ∧
      M j (sj u) 0 ∈ Ioo (M i (B 2) 0) (M i (A 2) 0) ∧
      M k (sk u) 0 ∈ Ioo (M i (B 2) 0) (M i (A 2) 0) := by
    have hu : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < R / 16 :=
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (by positivity)
    filter_upwards [hu, hsj, hsk, hjlim (Ioo_mem_nhds hXA.2 hXA.1),
      hklim (Ioo_mem_nhds (by rw [hpk]; exact hXA.2) (by rw [hpk]; exact hXA.1))]
      with u h1 h2 h3 h4 h5
    exact ⟨h1, ⟨h2.1, h2.2.1, h2.2.2⟩, ⟨h3.1, h3.2.1, h3.2.2⟩, h4, h5⟩
  filter_upwards [hgood, (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hgood,
    hflipj, hflipk, hflipX] with η g₁ g₀ fj fk fX hη P hP₀ hP₁
  replace fj := fj hη
  replace fk := fk hη
  replace fX := fX hη
  set e' : Fin 2 → ℝ := ![-η, η]
  have hPe : ∀ e, (P e).IsProjectionOf (Q (e' e)) := Fin.forall_fin_two.2 ⟨hP₀, hP₁⟩
  have hge : ∀ e, |e' e| < R / 16 := Fin.forall_fin_two.2 ⟨g₀.1, g₁.1⟩
  have hsub : ∀ q, Icc (A q) (B q) ⊆ Icc (τ q - w) (τ q + w) := fun q =>
    Icc_subset_Icc (hAB q).1.1.le (hAB q).2.2.le
  -- the crossings
  obtain ⟨φ₀, ψ₀, H₀⟩ := h.exists_hasCrossings W hj hk hp hlt hwin hτ (hru (-η)) (hQ (-η)) g₀.2.1
    g₀.2.2.1 g₀.2.2.2.1 g₀.2.2.2.2 hP₀
  obtain ⟨φ₁, ψ₁, H₁⟩ := h.exists_hasCrossings W hj hk hp hlt hwin hτ (hru η) (hQ η) g₁.2.1
    g₁.2.2.1 g₁.2.2.2.1 g₁.2.2.2.2 hP₁
  have hφlt : ∀ {p q : ℝ}, p ∈ Ioo (A 2) (B 2) → q ∈ Ioo (A 2) (B 2) →
      M i p 0 < M i q 0 → q < p := fun hp hq => (hanti.lt_iff_gt
    (Ioo_subset_Icc_self (hmI _ (Ioo_subset_Icc_self hp)).1)
    (Ioo_subset_Icc_self (hmI _ (Ioo_subset_Icc_self hq)).1)).1
  have horder : φ₀ < ψ₀ ∧ ψ₁ < φ₁ ∨ ψ₀ < φ₀ ∧ φ₁ < ψ₁ := by
    have h₀ : M i φ₀ 0 = M j (sj (-η)) 0 ∧ M i ψ₀ 0 = M k (sk (-η)) 0 := H₀.place
    have h₁ : M i φ₁ 0 = M j (sj η) 0 ∧ M i ψ₁ 0 = M k (sk η) 0 := H₁.place
    rcases fX with ⟨f₀, f₁⟩ | ⟨f₀, f₁⟩
    · exact .inr ⟨hφlt H₀.mem.1 H₀.mem.2 (by linarith), hφlt H₁.mem.2 H₁.mem.1 (by linarith)⟩
    · exact .inl ⟨hφlt H₀.mem.2 H₀.mem.1 (by linarith), hφlt H₁.mem.1 H₁.mem.2 (by linarith)⟩
  obtain ⟨T, Md, Bt, X, Y, Z, hend, HL⟩ :=
    exists_layers hσ (P := P) (M := M) (θ := θ) (κ := κ) (s := ![sj (-η), sj η])
      (t := ![sk (-η), sk η]) (φ := ![φ₀, φ₁]) (ψ := ![ψ₀, ψ₁]) (Fin.forall_fin_two.2 ⟨H₀, H₁⟩)
      ⟨hτ 0, hτ 1⟩ (Fin.forall_fin_two.2 ⟨⟨g₀.2.1.mem, g₀.2.2.1.mem⟩, g₁.2.1.mem, g₁.2.2.1.mem⟩)
      (fun q q' hq v hv w hw => W.apart q q' hq v w (hwin q v (Ioo_subset_Icc_self hv))
        (hwin q' w (Ioo_subset_Icc_self hw))) hpos
      (fj.imp (fun f => ⟨sub_neg.1 f.1, sub_pos.1 f.2⟩) fun f => ⟨sub_pos.1 f.1, sub_neg.1 f.2⟩)
      (fk.imp (fun f => ⟨sub_neg.1 f.1, sub_pos.1 f.2⟩) fun f => ⟨sub_pos.1 f.1, sub_neg.1 f.2⟩)
      horder
  refine ⟨⟨A, B, hτ 0, hτ 1, HL.isMoveArcs hR (changedInDisc_of_near (N := fun e => Q (e' e)) hPe
    (fun e => hfix (e' e) (hge e)) hsub hrun hloc)
    (fun q => (hτ q).1.trans (hτ q).2) (fun q => ?_) fun q q' hq v hv w hw =>
      W.apart q q' hq v w (hwin q v hv) (hwin q' w hw), ?_⟩, fun u hu l v =>
    eq_of_notMem ((hfix (-η) g₀.1 l v).imp_left fun h => ⟨ball_subset_closedBall h.1,
      ball_subset_closedBall h.2⟩) ((hfix u (hu.trans_lt g₁.1) l v).imp_left fun h =>
        ⟨ball_subset_closedBall h.1, ball_subset_closedBall h.2⟩)⟩
  · linarith [(hAB q).1.1, (hAB q).2.2, W.small]
  · obtain ⟨hTM, hTB, hMB⟩ := HL.ne
    rw [HL.crossings 0]
    rcases hend with rfl | rfl
    · right
      rintro z (rfl | rfl | rfl)
      exacts [hTM.symm, hTB.symm, hTB.symm]
    · left
      rintro z (rfl | rfl | rfl)
      exacts [hTB, hTB, hMB]

end FloerLinks.Sweep

end

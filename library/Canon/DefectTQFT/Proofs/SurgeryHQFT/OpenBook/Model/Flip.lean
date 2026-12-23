/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Isotopy
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Projection

/-!
# The quadrilateral of a flip

Two triangulations at the same centres that differ by the exchange of the diagonals of a
quadrilateral give one map of the square into the page, through which the two lower faces of the
tetrahedron of the flip are the old triangles and the two upper faces the new ones.  Inside the
square it avoids the boundary of the page, since a segment on the rim or a slit has two vertices
and a point inside the quadrilateral sees three.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.exists_quad`: the map of the square.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.exists_ratios`: the ratios of a convex quadrilateral.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

variable {n N : ℕ}

/-- A sum against the image of barycentric coordinates is the sum of the pullback. -/
theorem sum_map_smul {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Type*} [AddCommMonoid A]
    [Module ℝ A] (f : ι → κ) (q : stdSimplex ℝ ι) (g : κ → A) :
    ∑ m, (stdSimplex.map f q : stdSimplex ℝ κ) m • g m = ∑ l, q l • g (f l) := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl => by
    rw [(Finset.mem_filter.1 hl).2]

theorem map_succAbove_apply_self (i : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    (stdSimplex.map i.succAbove q : stdSimplex ℝ (Fin 4)) i = 0 := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.1 hl).2 (Fin.succAbove_ne i l)

variable {ρ : Equiv.Perm (Fin 4)} {r : Ratios}

/-- A point of the tetrahedron is known from its projection and its lower weight. -/
theorem eq_of_proj_eq_of_weight {y y' : stdSimplex ℝ (Fin 4)} (h : proj ρ r y = proj ρ r y')
    (hlow : lowWeight ρ r y = lowWeight ρ r y') : y = y' := by
  have e := congrArg Subtype.val h
  simp only [proj, Prod.mk.injEq] at e
  have e₁ := sided_injective (r.pos _) (r.pos _) e.1
  have e₂ := sided_injective (r.pos _) (r.pos _) e.2
  have a := abs_add_abs_proj ρ r y
  rw [e₁, e₂, abs_add_abs_proj, hlow] at a
  simp only [lowWeight, highWeight, min_def] at hlow a
  refine stdSimplex.ext (funext fun i => ?_)
  obtain ⟨i, rfl⟩ := ρ.surjective i
  rw [← coeff_mul_scaled ρ r y i, ← coeff_mul_scaled ρ r y' i]
  congr 1
  split_ifs at hlow a <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- Points over the same point of the square have the same straight point when the diagonals cut
in the given ratios. -/
theorem sum_eq_of_proj_eq {A : Type*} [AddCommGroup A] [Module ℝ A] {Q : Fin 4 → A}
    (hX : r.coeff 0 • Q (ρ 0) + r.coeff 2 • Q (ρ 2) =
      r.coeff 1 • Q (ρ 1) + r.coeff 3 • Q (ρ 3))
    {y y' : stdSimplex ℝ (Fin 4)} (h : proj ρ r y = proj ρ r y') :
    ∑ m, y m • Q m = ∑ m, y' m • Q m := by
  have e := congrArg Subtype.val h
  simp only [proj, Prod.mk.injEq] at e
  have e₁ := sided_injective (r.pos _) (r.pos _) e.1
  have e₂ := sided_injective (r.pos _) (r.pos _) e.2
  have hy := sum_perm ρ y
  have hy' := sum_perm ρ y'
  simp only [← coeff_mul_scaled ρ r _ _] at hy hy'
  rw [← Equiv.sum_comp ρ, ← Equiv.sum_comp ρ (fun m => y' m • Q m), Fin.sum_univ_four,
    Fin.sum_univ_four, ← coeff_mul_scaled ρ r y 0, ← coeff_mul_scaled ρ r y 1,
    ← coeff_mul_scaled ρ r y 2, ← coeff_mul_scaled ρ r y 3, ← coeff_mul_scaled ρ r y' 0,
    ← coeff_mul_scaled ρ r y' 1, ← coeff_mul_scaled ρ r y' 2, ← coeff_mul_scaled ρ r y' 3]
  set u := scaled ρ r y
  set u' := scaled ρ r y'
  have hs : (u 0 - u' 0) + (u 1 - u' 1) = 0 := by
    rw [show u 2 = u 0 + (u' 2 - u' 0) by linarith, show u 3 = u 1 - (u' 1 - u' 3) by linarith]
      at hy
    linear_combination hy - hy' - (u 0 - u' 0) * r.sum₀ - (u 1 - u' 1) * r.sum₁
  rw [show u 2 = u' 2 + (u 0 - u' 0) by linarith, show u 3 = u' 3 + (u 1 - u' 1) by linarith,
    show u 1 = u' 1 - (u 0 - u' 0) by linarith]
  linear_combination (norm := module) (u 0 - u' 0) • hX

/-- **The ratios of a convex quadrilateral**: when the four triangles cut off by the diagonals have
areas of one sign, the diagonals cut each other inside. -/
theorem exists_ratios {P : Fin 4 → ℂ}
    (h₁ : 0 < cross (P 0) (P 1) (P 2) * cross (P 0) (P 2) (P 3))
    (h₂ : 0 < cross (P 0) (P 1) (P 3) * cross (P 1) (P 2) (P 3)) :
    ∃ r : Ratios, r.coeff 0 • P 0 + r.coeff 2 • P 2 = r.coeff 1 • P 1 + r.coeff 3 • P 3 := by
  set a := cross (P 0) (P 1) (P 2) with ha
  set b := cross (P 0) (P 2) (P 3) with hb
  set c := cross (P 0) (P 1) (P 3) with hc
  set d := cross (P 1) (P 2) (P 3) with hd
  have hsum : a + b = c + d := by rw [ha, hb, hc, hd]; unfold cross; ring
  have hab : a + b ≠ 0 := fun e => by
    rw [eq_neg_of_add_eq_zero_left e] at h₁
    linarith [mul_self_nonneg b]
  have hcd : c + d ≠ 0 := hsum ▸ hab
  have key : d • P 0 + c • P 2 = b • P 1 + a • P 3 := by
    apply Complex.ext <;> simp [ha, hb, hc, hd, cross] <;> ring
  have pos : ∀ x y : ℝ, 0 < x * y → 0 < x / (x + y) ∧ 0 < y / (x + y) := fun x y h => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨div_pos hx (by linarith), div_pos hy (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg hx (by linarith), div_pos_of_neg_of_neg hy (by linarith)⟩
  obtain ⟨pa, pb⟩ := pos a b h₁
  obtain ⟨pc, pd⟩ := pos c d h₂
  let r : Ratios :=
    { coeff := ![d / (c + d), b / (a + b), c / (c + d), a / (a + b)]
      pos := fun i => by fin_cases i <;> assumption
      sum₀ := by simp [← add_div, add_comm d c, div_self hcd]
      sum₁ := by simp [← add_div, add_comm b a, div_self hab] }
  refine ⟨r, ?_⟩
  have := congrArg (fun z : ℂ => (a + b)⁻¹ • z) key
  simp only [smul_add, smul_smul] at this
  simpa [r, div_eq_inv_mul, ← hsum] using this

/-- The weights at the vertices of a point of the tetrahedron. -/
def spread (v : Fin 4 → Vertex n) (y : stdSimplex ℝ (Fin 4)) (u : Vertex n) : ℝ :=
  ∑ m, y m • if v m = u then (1 : ℝ) else 0

theorem spread_apply {v : Fin 4 → Vertex n} (hv : Injective v) (y : stdSimplex ℝ (Fin 4))
    (m : Fin 4) : spread v y (v m) = y m := by
  simp [spread, hv.eq_iff]

section Face

variable {tri : Fin N → Fin 3 → Vertex n} {v : Fin 4 → Vertex n} {i : Fin N}
  {σ : Equiv.Perm (Fin 3)} {a : Fin 4} (hσ : ∀ l, tri i (σ l) = v (a.succAbove l))
include hσ

theorem point_face (P : Vertex n → ℂ) (q : stdSimplex ℝ (Fin 3)) :
    point P tri i (stdSimplex.map σ q) =
      ∑ m, (stdSimplex.map a.succAbove q : stdSimplex ℝ (Fin 4)) m • P (v m) := by
  rw [point, sum_map_smul σ q fun l => P (tri i l),
    sum_map_smul a.succAbove q fun m => P (v m)]
  simp only [hσ]

theorem weight_face (q : stdSimplex ℝ (Fin 3)) :
    weight tri i (stdSimplex.map σ q) = spread v (stdSimplex.map a.succAbove q) := by
  funext u
  have e : ∀ q' : stdSimplex ℝ (Fin 3), weight tri i q' u =
      ∑ l, q' l • if tri i l = u then (1 : ℝ) else 0 := fun q' =>
    Finset.sum_congr rfl fun l _ => by split <;> simp
  rw [e, spread, sum_map_smul σ q fun l => if tri i l = u then (1 : ℝ) else 0,
    sum_map_smul a.succAbove q fun m => if v m = u then (1 : ℝ) else 0]
  simp only [hσ]

end Face

/-- Triangles with the same point have a segment of the boundary in common. -/
theorem Triangulates.onEdge_congr {c : Fin n → ℂ} {tri tri' : Fin N → Fin 3 → Vertex n}
    (h : Triangulates c tri) (h' : Triangulates c tri') {i j : Fin N}
    {q q' : stdSimplex ℝ (Fin 3)} (he : point (position c) tri i q = point (position c) tri' j q')
    (hb : IsBound tri i q) :
    ∃ u u', u ≠ u' ∧ OnEdge tri i q u u' ∧ OnEdge tri' j q' u u' := by
  rcases hb with ⟨e, hmem, hq⟩ | ⟨k, hq⟩
  · exact ⟨_, _, ne_of_mem_rimEdges hmem, hq,
      (h'.onEdge_rim_iff j q' hmem).2 (he ▸ (h.onEdge_rim_iff i q hmem).1 hq)⟩
  · exact ⟨_, _, by simp, hq,
      (h'.onEdge_slit_iff j q' k).1.2 (he ▸ (h.onEdge_slit_iff i q k).1.1 hq)⟩

/-- A vertex with weight at a point of a segment is one of its ends. -/
theorem eq_or_eq_of_onEdge {tri : Fin N → Fin 3 → Vertex n} {i : Fin N}
    {q : stdSimplex ℝ (Fin 3)} {u u' a : Vertex n} (huu : u ≠ u') (he : OnEdge tri i q u u')
    (ha : weight tri i q a ≠ 0) : a = u ∨ a = u' := by
  obtain ⟨l, rfl, hl⟩ := exists_corner ha
  exact he.corner_eq huu hl

variable (ρ r) in
/-- The lower faces are where the lower weight vanishes. -/
theorem lowWeight_face (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    lowWeight ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) = 0 := by
  have := map_succAbove_apply_self (lowerFace ρ b) q
  rw [lowWeight]
  cases b <;> simp only [lowerFace, cond_true, cond_false] at this ⊢
  · rw [(scaled_eq_zero_iff (i := 0) ρ r _).2 this]
    exact min_eq_left (scaled_nonneg ..)
  · rw [(scaled_eq_zero_iff (i := 2) ρ r _).2 this]
    exact min_eq_right (scaled_nonneg ..)

variable (ρ r) in
/-- The upper faces are where the upper weight vanishes. -/
theorem highWeight_face (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    highWeight ρ r (stdSimplex.map (upperFace ρ b).succAbove q) = 0 := by
  have := map_succAbove_apply_self (upperFace ρ b) q
  rw [highWeight]
  cases b <;> simp only [upperFace, cond_true, cond_false] at this ⊢
  · rw [(scaled_eq_zero_iff (i := 1) ρ r _).2 this]
    exact min_eq_left (scaled_nonneg ..)
  · rw [(scaled_eq_zero_iff (i := 3) ρ r _).2 this]
    exact min_eq_right (scaled_nonneg ..)

variable (ρ r) in
theorem exists_proj_lowerFace (x : Square) :
    ∃ b q, proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) = x := by
  obtain ⟨e, e', -⟩ := exists_proj_eq ρ r x 0
  obtain ⟨b, q, hq⟩ := exists_lowerFace ρ r _ (by simpa using e')
  exact ⟨b, q, hq ▸ e⟩

variable (ρ r) in
theorem exists_proj_upperFace (x : Square) :
    ∃ b q, proj ρ r (stdSimplex.map (upperFace ρ b).succAbove q) = x := by
  obtain ⟨e, -, e'⟩ := exists_proj_eq ρ r x 1
  obtain ⟨b, q, hq⟩ := exists_upperFace ρ r _ (by simpa using e')
  exact ⟨b, q, hq ▸ e⟩

/-- The positive points of a triangle are dense. -/
theorem dense_simplex_pos : Dense {q : stdSimplex ℝ (Fin 3) | ∀ l, 0 < q l} := fun q => by
  have hmem : ∀ m : ℕ, (fun l => (1 - 1 / (m + 1 : ℝ)) * q l + 1 / (m + 1 : ℝ) * (1 / 3)) ∈
      stdSimplex ℝ (Fin 3) := fun m => by
    have h₁ : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have h₂ : 1 / (m + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    refine ⟨fun l => add_nonneg (mul_nonneg (by linarith) (q.2.1 l)) (by positivity), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ l, q l = 1 from q.2.2]
    simp
    ring
  refine mem_closure_of_tendsto (f := fun m : ℕ => (⟨_, hmem m⟩ : stdSimplex ℝ (Fin 3)))
    (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun m l => ?_)
  · rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro l
    have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t' := ((t.const_sub 1).mul_const (q l)).add (t.mul_const (1 / 3))
    rw [sub_zero, one_mul, zero_mul, add_zero] at t'
    exact t' 
  · have h₁ : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have h₂ : 1 / (m + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h₂) (q.2.1 l)) (by positivity)

variable {w : List (Fin (n - 1) × Bool)} {s : ℝ} {tri tri' : Fin N → Fin 3 → Vertex n}
  {p : Bool → Fin N} {v : Fin 4 → Vertex n} (hv : Injective v)
  {σ σ' : Bool → Equiv.Perm (Fin 3)}
  (hlow : ∀ b l, tri (p b) (σ b l) = v ((lowerFace ρ b).succAbove l))
  (hup : ∀ b l, tri' (p b) (σ' b l) = v ((upperFace ρ b).succAbove l))

include hv hlow hup in
/-- A lower and an upper point over the same point inside the square have one straight point,
which is not on the boundary. -/
theorem not_isBound_of_proj_eq {c : Fin n → ℂ} (h : Triangulates c tri)
    (h' : Triangulates c tri')
    (hX : r.coeff 0 • position c (v (ρ 0)) + r.coeff 2 • position c (v (ρ 2)) =
      r.coeff 1 • position c (v (ρ 1)) + r.coeff 3 • position c (v (ρ 3)))
    {b b' : Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (e : proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) =
      proj ρ r (stdSimplex.map (upperFace ρ b').succAbove q'))
    (hin : proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) ∈ innerSquare) :
    point (position c) tri (p b) (stdSimplex.map (σ b) q) =
        point (position c) tri' (p b') (stdSimplex.map (σ' b') q') ∧
      ¬ IsBound tri (p b) (stdSimplex.map (σ b) q) := by
  have hpt : point (position c) tri (p b) (stdSimplex.map (σ b) q) =
      point (position c) tri' (p b') (stdSimplex.map (σ' b') q') := by
    rw [point_face (hlow b), point_face (hup b')]
    exact sum_eq_of_proj_eq (Q := fun m => position c (v m)) hX e
  refine ⟨hpt, fun hb => ?_⟩
  obtain ⟨u, u', huu, he, he'⟩ := h.onEdge_congr h' hpt hb
  set y := stdSimplex.map (lowerFace ρ b).succAbove q with hy
  set y' := stdSimplex.map (upperFace ρ b').succAbove q' with hy'
  have hpos := (proj_mem_innerSquare ρ r y).1 hin
  rw [lowWeight_face, zero_add] at hpos
  have hpos' := (proj_mem_innerSquare ρ r y').1 (e ▸ hin)
  rw [highWeight_face, add_zero] at hpos'
  have mem : ∀ m, y m ≠ 0 ∨ y' m ≠ 0 → v m = u ∨ v m = u' := fun m hm =>
    hm.elim (fun hm => eq_or_eq_of_onEdge huu he
        (by rwa [weight_face (hlow b), spread_apply hv]))
      fun hm => eq_or_eq_of_onEdge huu he' (by rwa [weight_face (hup b'), spread_apply hv])
  have n1 : y (ρ 1) ≠ 0 := fun z => by
    rw [highWeight, (scaled_eq_zero_iff (i := 1) ρ r y).2 z] at hpos
    exact absurd hpos (min_le_left _ _).not_gt
  have n3 : y (ρ 3) ≠ 0 := fun z => by
    rw [highWeight, (scaled_eq_zero_iff (i := 3) ρ r y).2 z] at hpos
    exact absurd hpos (min_le_right _ _).not_gt
  have n0 : y' (ρ 0) ≠ 0 := fun z => by
    rw [lowWeight, (scaled_eq_zero_iff (i := 0) ρ r y').2 z] at hpos'
    exact absurd hpos' (min_le_left _ _).not_gt
  have d₁₃ := hv.ne (ρ.injective.ne (show (1 : Fin 4) ≠ 3 by decide))
  have d₀₁ := hv.ne (ρ.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
  have d₀₃ := hv.ne (ρ.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
  rcases mem _ (Or.inl n1) with a | a <;> rcases mem _ (Or.inl n3) with c | c <;>
    rcases mem _ (Or.inr n0) with d | d <;> simp [a, c, d] at d₁₃ d₀₁ d₀₃

include hv hlow in
/-- Lower points over one point of the square have the same image in the stage, if the points
inside are off the boundary. -/
theorem stage_eq_of_proj_eq (h : Triangulates (centres w s) tri)
    (hnb : ∀ b q, proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) ∈ innerSquare →
      ¬ IsBound tri (p b) (stdSimplex.map (σ b) q))
    {b b' : Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (e : proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) =
      proj ρ r (stdSimplex.map (lowerFace ρ b').succAbove q')) :
    stage h (p b) (stdSimplex.map (σ b) q) = stage h (p b') (stdSimplex.map (σ b') q') := by
  have ey : stdSimplex.map (lowerFace ρ b).succAbove q =
      stdSimplex.map (lowerFace ρ b').succAbove q' :=
    eq_of_proj_eq_of_weight e (by rw [lowWeight_face, lowWeight_face])
  have hW : weight tri (p b) (stdSimplex.map (σ b) q) =
      weight tri (p b') (stdSimplex.map (σ b') q') := by
    rw [weight_face (hlow b), weight_face (hlow b'), ey]
  refine (stage_eq_iff h _ _ _ _).2 ⟨hW, fun k hk => ?_⟩
  by_cases hbb : b = b'
  · rw [hbb]
  exfalso
  have z₁ := map_succAbove_apply_self (lowerFace ρ b) q
  have z₂ := map_succAbove_apply_self (lowerFace ρ b') q'
  rw [← ey] at z₂
  set y := stdSimplex.map (lowerFace ρ b).succAbove q with hy
  have z : y (ρ 0) = 0 ∧ y (ρ 2) = 0 := by
    cases b <;> cases b' <;> first | exact absurd rfl hbb | exact ⟨z₁, z₂⟩ | exact ⟨z₂, z₁⟩
  have two : ∀ u, weight tri (p b) (stdSimplex.map (σ b) q) u ≠ 0 →
      u = v (ρ 1) ∨ u = v (ρ 3) := fun u hu => by
    rw [weight_face (hlow b), spread, ← Equiv.sum_comp ρ, Fin.sum_univ_four, ← hy, z.1, z.2,
      zero_smul, zero_smul, zero_add, add_zero] at hu
    by_contra hne
    push Not at hne
    rw [if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2)] at hu
    simp at hu
  have hyy : y (ρ 1) ≠ 0 ∧ y (ρ 3) ≠ 0 := by
    rw [← spread_apply hv y (ρ 1), ← spread_apply hv y (ρ 3), ← weight_face (hlow b)]
    rcases two _ hk.2.1 with a | a <;> rcases two _ hk.2.2 with c | c
    · exact absurd (a.trans c.symm) (by simp)
    · exact ⟨a ▸ hk.2.1, c ▸ hk.2.2⟩
    · exact ⟨c ▸ hk.2.2, a ▸ hk.2.1⟩
    · exact absurd (a.trans c.symm) (by simp)
  refine hnb b q ((proj_mem_innerSquare ρ r _).2 ?_) (Or.inr ⟨k, hk.1⟩)
  rw [lowWeight_face, zero_add]
  exact lt_min ((scaled_nonneg ρ r _ 1).lt_of_ne fun e' => hyy.1
      ((scaled_eq_zero_iff ρ r _).1 e'.symm))
    ((scaled_nonneg ρ r _ 3).lt_of_ne fun e' => hyy.2 ((scaled_eq_zero_iff ρ r _).1 e'.symm))

variable (ρ r) in
/-- A positive point of an upper face lies over the inside of the square. -/
theorem proj_upperFace_mem_inner {b : Bool} {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    proj ρ r (stdSimplex.map (upperFace ρ b).succAbove q) ∈ innerSquare := by
  set y' := stdSimplex.map (upperFace ρ b).succAbove q with hy'
  have hne : ∀ i : Fin 4, i = 0 ∨ i = 2 → 0 < y' (ρ i) := fun i hi => by
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (show ρ i ≠ upperFace ρ b from fun e => by
      have := ρ.injective e
      rcases hi with rfl | rfl <;> cases b <;> simp at this)
    have hsum := sum_map_smul (upperFace ρ b).succAbove q fun m => if m = ρ i then (1 : ℝ) else 0
    simp [← hl] at hsum
    rw [← hl, hy', stdSimplex.map_coe, hsum]
    exact hq l
  rw [proj_mem_innerSquare, highWeight_face, add_zero]
  exact lt_min (div_pos (hne 0 (Or.inl rfl)) (r.pos 0))
    (div_pos (hne 2 (Or.inr rfl)) (r.pos 2))

include hv hlow hup in
/-- **The quadrilateral of a flip.** -/
theorem exists_quad (h : Triangulates (centres w s) tri) (h' : Triangulates (centres w s) tri')
    (hX : r.coeff 0 • position (centres w s) (v (ρ 0)) +
        r.coeff 2 • position (centres w s) (v (ρ 2)) =
      r.coeff 1 • position (centres w s) (v (ρ 1)) +
        r.coeff 3 • position (centres w s) (v (ρ 3))) :
    ∃ Q : C(Square, page n), Injective Q ∧ (∀ x ∈ innerSquare, Q x ∈ innerPage n) ∧
      (∀ b q, stage h (p b) (stdSimplex.map (σ b) q) =
        Q (proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q))) ∧
      ∀ b q, stage h' (p b) (stdSimplex.map (σ' b) q) =
        Q (proj ρ r (stdSimplex.map (upperFace ρ b).succAbove q)) := by
  have notBound : ∀ b q, proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q) ∈ innerSquare →
      ¬ IsBound tri (p b) (stdSimplex.map (σ b) q) := fun b q hin => by
    obtain ⟨b', q', e⟩ := exists_proj_upperFace ρ r
      (proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q))
    exact (not_isBound_of_proj_eq hv hlow hup h h' hX e.symm hin).2
  have hcmap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ),
      Continuous (stdSimplex.map (S := ℝ) f) := fun f => stdSimplex.continuous_map f
  have hf : Continuous fun x : Bool × stdSimplex ℝ (Fin 3) =>
      proj ρ r (stdSimplex.map (lowerFace ρ x.1).succAbove x.2) :=
    continuous_prod_of_discrete_left.2 fun b => by
      exact (continuous_proj ρ r).comp (hcmap (lowerFace ρ b).succAbove)
  have hg : Continuous fun x : Bool × stdSimplex ℝ (Fin 3) =>
      stage h (p x.1) (stdSimplex.map (σ x.1) x.2) :=
    continuous_prod_of_discrete_left.2 fun b => by
      exact (stage h (p b)).continuous.comp (hcmap (σ b))
  let f : C(Bool × stdSimplex ℝ (Fin 3), Square) := ⟨_, hf⟩
  let g : C(Bool × stdSimplex ℝ (Fin 3), page n) := ⟨_, hg⟩
  have hq : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous fun x => by
    obtain ⟨b, q, e⟩ := exists_proj_lowerFace ρ r x
    exact ⟨(b, q), e⟩
  have hfac : FactorsThrough g f := fun x y e => stage_eq_of_proj_eq hv hlow h notBound e
  set Q := hq.lift g hfac
  have hQ : ∀ b q, stage h (p b) (stdSimplex.map (σ b) q) =
      Q (proj ρ r (stdSimplex.map (lowerFace ρ b).succAbove q)) := fun b q =>
    (DFunLike.congr_fun (hq.lift_comp g hfac) (b, q)).symm
  refine ⟨Q, fun x x' e => ?_, fun x hx => ?_, hQ, fun b => ?_⟩
  · obtain ⟨b, q, rfl⟩ := exists_proj_lowerFace ρ r x
    obtain ⟨b', q', rfl⟩ := exists_proj_lowerFace ρ r x'
    rw [← hQ, ← hQ, stage_eq_iff, weight_face (hlow b), weight_face (hlow b')] at e
    congr 1
    refine stdSimplex.ext (funext fun m => ?_)
    rw [← spread_apply hv _ m, e.1, spread_apply hv]
  · obtain ⟨b, q, rfl⟩ := exists_proj_lowerFace ρ r x
    rw [← hQ]
    by_contra hn
    exact notBound b q hx ((isBound_iff_notMem h _ _).2 hn)
  · refine congrFun (Continuous.ext_on dense_simplex_pos
      ((stage h' (p b)).continuous.comp (hcmap _))
      (Q.continuous.comp ((continuous_proj ρ r).comp (hcmap _))) fun q hq' => ?_)
    obtain ⟨b₀, q₀, e₀⟩ := exists_proj_lowerFace ρ r
      (proj ρ r (stdSimplex.map (upperFace ρ b).succAbove q))
    obtain ⟨hpt, hnb⟩ := not_isBound_of_proj_eq hv hlow hup h h' hX e₀
      (e₀ ▸ proj_upperFace_mem_inner ρ r hq')
    show _ = Q _
    rw [← e₀, ← hQ]
    apply Subtype.ext
    simp only [stage_apply, stagePoint, lift]
    congr 2
    exact ((push_eq_push_iff h.isCentres _ _ _ _).2 ⟨hpt, fun k g₀ g₁ => absurd
      (Or.inr ⟨k, (h.onEdge_slit_iff _ _ k).1.2 ⟨g₀, g₁.le⟩⟩) hnb⟩).symm

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end

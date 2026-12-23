import Canon.Lemmas.ExtendedBloch.Decorated.Basic
import Canon.Lemmas.ExtendedBloch.Flattening

/-!
# The flattened tetrahedron of a decorated simplex

A decorated simplex with four vertices has a shape, the cross ratio of its vertices, and three
log parameters, the alternating sums `l₀₃ + l₁₂ - l₀₂ - l₁₃` and its two relatives. They make a
flattening of the shape. The five faces of a decorated simplex with five vertices satisfy the
linear identities of a lifted five-term relation, and the wedge of the first two log parameters is
the alternating sum over the faces of a function of their three numbers.

## Main results

* `DecoratedSimplex.flatFst_flatP`, `DecoratedSimplex.flatSnd_flatQ`
* `DecoratedSimplex.evalChain_boundary`: functional equations descend to boundaries.
-/

noncomputable section

open Complex CrossRatioCocycle Finset RogersSheets
open scoped Real MatrixGroups

namespace DecoratedSimplex

namespace Simplex

/-- The four representing vectors of a decorated tetrahedron are pairwise independent. -/
theorem distinct_rep (σ : Simplex 4) : Distinct (σ.vertex 0).rep (σ.vertex 1).rep
    (σ.vertex 2).rep (σ.vertex 3).rep :=
  ⟨σ.area_ne_zero (by decide), σ.area_ne_zero (by decide), σ.area_ne_zero (by decide),
    σ.area_ne_zero (by decide), σ.area_ne_zero (by decide), σ.area_ne_zero (by decide)⟩

/-- The shape: the cross ratio of the four vertices. -/
def shape (σ : Simplex 4) : ℂ :=
  ratio (σ.vertex 0).rep (σ.vertex 1).rep (σ.vertex 2).rep (σ.vertex 3).rep

/-- The shape from any vectors over the same points. -/
theorem shape_eq_ratio (σ : Simplex 4) (v : Fin 4 → ℂ × ℂ)
    (hv : ∀ i, ∃ r : ℂ, r ≠ 0 ∧ (σ.vertex i).rep = r • v i) :
    σ.shape = ratio (v 0) (v 1) (v 2) (v 3) := by
  choose r hr hrv using hv
  rw [shape, hrv, hrv, hrv, hrv, ratio_smul _ _ _ _ (hr 0) (hr 1) (hr 2) (hr 3)]

/-- The shape is not zero. -/
theorem shape_ne_zero (σ : Simplex 4) : σ.shape ≠ 0 :=
  ratio_ne_zero σ.distinct_rep

/-- The shape is not one. -/
theorem shape_ne_one (σ : Simplex 4) : σ.shape ≠ 1 :=
  ratio_ne_one σ.distinct_rep

/-- The shape does not change under the action. -/
theorem shape_smul (g : SL(2, ℂ)) (σ : Simplex 4) : (g • σ).shape = σ.shape := by
  refine ((g • σ).shape_eq_ratio (fun i => act g (σ.vertex i).rep) fun i => ?_).trans ?_
  · have h : (g • σ).vertex i = .mk (act g (σ.vertex i).rep)
        (act_ne_zero g (σ.vertex i).rep_ne_zero) := by
      rw [smul_vertex]
      conv_lhs => rw [← (σ.vertex i).mk_rep]
      exact smul_mk _ _ _
    obtain ⟨r, hr, hrv⟩ := SignedVec.rep_mk (act g (σ.vertex i).rep)
      (act_ne_zero g (σ.vertex i).rep_ne_zero)
    exact ⟨r, by rcases hr with rfl | rfl <;> norm_num, h ▸ hrv⟩
  · simp only [shape, ratio, area_act]

/-- The log parameter at the edges `01` and `23`. -/
def w0 (σ : Simplex 4) : ℂ :=
  σ.len 0 3 + σ.len 1 2 - σ.len 0 2 - σ.len 1 3

/-- The log parameter at the edges `03` and `12`. -/
def w1 (σ : Simplex 4) : ℂ :=
  σ.len 0 2 + σ.len 1 3 - σ.len 0 1 - σ.len 2 3

/-- Twice the exponential of an alternating sum of the numbers. -/
theorem exp_two_mul_sum (σ : Simplex 4) {a b c d a' b' c' d' : Fin 4} (h : a ≠ b) (h' : c ≠ d)
    (k : a' ≠ b') (k' : c' ≠ d') :
    exp (2 * (σ.len a b + σ.len c d - σ.len a' b' - σ.len c' d')) =
      (area (σ.vertex a).rep (σ.vertex b).rep * area (σ.vertex c).rep (σ.vertex d).rep /
        (area (σ.vertex a').rep (σ.vertex b').rep * area (σ.vertex c').rep (σ.vertex d').rep)) ^ 2
      := by
  simp only [mul_sub, mul_add, exp_sub, exp_add, σ.exp_len _ _ h, σ.exp_len _ _ h',
    σ.exp_len _ _ k, σ.exp_len _ _ k', areaSq]
  rw [div_pow, mul_pow, mul_pow, div_div]

/-- A logarithm of a square is a logarithm up to a multiple of `π i`. -/
theorem exists_eq_log_add {w u : ℂ} (hu : u ≠ 0) (h : exp (2 * w) = u ^ 2) :
    ∃ p : ℤ, w = log u + p * π * I := by
  rw [← exp_log hu, ← exp_nat_mul] at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  push_cast at hn
  linear_combination hn / 2

/-- The first log parameter is one of the shape. -/
theorem exists_flatP (σ : Simplex 4) : ∃ p : ℤ, σ.w0 = flatFst σ.shape p :=
  exists_eq_log_add σ.shape_ne_zero (by
    rw [w0, exp_two_mul_sum σ (by decide) (by decide) (by decide) (by decide), shape, ratio]
    ring)

/-- The second log parameter is one of the shape. -/
theorem exists_flatQ (σ : Simplex 4) : ∃ q : ℤ, σ.w1 = flatSnd σ.shape q := by
  obtain ⟨q, hq⟩ := exists_eq_log_add (w := -σ.w1) (u := 1 - σ.shape)
    (sub_ne_zero.2 σ.shape_ne_one.symm) (by
      rw [mul_neg, exp_neg, w1, exp_two_mul_sum σ (by decide) (by decide) (by decide) (by decide),
        shape, one_sub_ratio σ.distinct_rep, ← inv_pow, inv_div]
      ring)
  exact ⟨-q, by rw [flatSnd, ← neg_inj, hq]; push_cast; ring⟩

/-- The first integer of the flattening. -/
def flatP (σ : Simplex 4) : ℤ :=
  σ.exists_flatP.choose

/-- The second integer of the flattening. -/
def flatQ (σ : Simplex 4) : ℤ :=
  σ.exists_flatQ.choose

/-- The first log parameter in terms of the flattening. -/
theorem flatFst_flatP (σ : Simplex 4) : flatFst σ.shape σ.flatP = σ.w0 :=
  σ.exists_flatP.choose_spec.symm

/-- The second log parameter in terms of the flattening. -/
theorem flatSnd_flatQ (σ : Simplex 4) : flatSnd σ.shape σ.flatQ = σ.w1 :=
  σ.exists_flatQ.choose_spec.symm

/-- The integers are determined by the log parameter. -/
theorem flatFst_injective (z : ℂ) : Function.Injective (flatFst z) := fun p p' h => by
  have h' : ((p : ℂ) - p') * (π * I) = 0 := by
    simp only [flatFst] at h
    linear_combination h
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (by simp [Real.pi_ne_zero]))

/-- The integers are determined by the second log parameter. -/
theorem flatSnd_injective (z : ℂ) : Function.Injective (flatSnd z) := fun q q' h => by
  have h' : ((q : ℂ) - q') * (π * I) = 0 := by
    simp only [flatSnd] at h
    linear_combination h
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (by simp [Real.pi_ne_zero]))

/-- The action keeps the first integer. -/
theorem flatP_smul (g : SL(2, ℂ)) (σ : Simplex 4) : (g • σ).flatP = σ.flatP :=
  flatFst_injective σ.shape <| by
    rw [flatFst_flatP]
    conv_lhs => rw [← shape_smul g σ, flatFst_flatP]
    rfl

/-- The action keeps the second integer. -/
theorem flatQ_smul (g : SL(2, ℂ)) (σ : Simplex 4) : (g • σ).flatQ = σ.flatQ :=
  flatSnd_injective σ.shape <| by
    rw [flatSnd_flatQ]
    conv_lhs => rw [← shape_smul g σ, flatSnd_flatQ]
    rfl

/-- The five shapes of a decorated simplex with five vertices. -/
theorem shape_face (σ : Simplex 5) :
    ∃ x y : ℂ, x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y ∧ ∀ i, (σ.face i).shape =
      ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i := by
  set r := fun i => (σ.vertex i).rep
  have h : ∀ {i j : Fin 5}, i ≠ j → area (r i) (r j) ≠ 0 := fun hij => σ.area_ne_zero hij
  have e : ∀ i : Fin 5, (σ.face i).shape =
      ratio (r (i.succAbove 0)) (r (i.succAbove 1)) (r (i.succAbove 2)) (r (i.succAbove 3)) :=
    fun i => rfl
  have d : ∀ i : Fin 5, Distinct (r (i.succAbove 0)) (r (i.succAbove 1)) (r (i.succAbove 2))
      (r (i.succAbove 3)) := fun i => (σ.face i).distinct_rep
  have hx : 1 - (σ.face 0).shape =
      area (r 1) (r 2) * area (r 3) (r 4) / (area (r 2) (r 4) * area (r 1) (r 3)) := by
    rw [e 0, one_sub_ratio (d 0)]
    rfl
  have hy : 1 - (σ.face 1).shape =
      area (r 0) (r 2) * area (r 3) (r 4) / (area (r 2) (r 4) * area (r 0) (r 3)) := by
    rw [e 1, one_sub_ratio (d 1)]
    rfl
  have ex : (σ.face 0).shape =
      area (r 1) (r 4) * area (r 2) (r 3) / (area (r 2) (r 4) * area (r 1) (r 3)) := rfl
  have ey : (σ.face 1).shape =
      area (r 0) (r 4) * area (r 2) (r 3) / (area (r 2) (r 4) * area (r 0) (r 3)) := rfl
  have x0 := (σ.face 0).shape_ne_zero
  have y0 := (σ.face 1).shape_ne_zero
  have q2 : (σ.face 2).shape = (σ.face 1).shape / (σ.face 0).shape := by
    rw [show (σ.face 2).shape =
      area (r 0) (r 4) * area (r 1) (r 3) / (area (r 1) (r 4) * area (r 0) (r 3)) from rfl, ex, ey]
    field_simp [h (show (2 : Fin 5) ≠ 3 by decide), h (show (2 : Fin 5) ≠ 4 by decide),
      h (show (1 : Fin 5) ≠ 3 by decide), h (show (0 : Fin 5) ≠ 3 by decide),
      h (show (1 : Fin 5) ≠ 4 by decide)]
  refine ⟨(σ.face 0).shape, (σ.face 1).shape, x0, (σ.face 0).shape_ne_one, y0,
    (σ.face 1).shape_ne_one, fun hxy => (σ.face 2).shape_ne_one (by rw [q2, hxy, div_self y0]),
    fun i => ?_⟩
  fin_cases i
  · rfl
  · rfl
  · exact q2
  · change (σ.face 3).shape = _
    rw [show (σ.face 3).shape =
      area (r 0) (r 4) * area (r 1) (r 2) / (area (r 1) (r 4) * area (r 0) (r 2)) from rfl]
    simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [show ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (1 - z⁻¹) / (1 - w⁻¹) = (1 - z) / z * (w / (1 - w)) from
      fun z w hz hw => by
        rw [show 1 - z⁻¹ = -((1 - z) / z) by field_simp; ring,
          show 1 - w⁻¹ = -((1 - w) / w) by field_simp; ring, neg_div_neg_eq, div_div_eq_mul_div]
        ring, hx, hy, ex, ey]
    · field_simp [h (show (0 : Fin 5) ≠ 2 by decide), h (show (3 : Fin 5) ≠ 4 by decide),
        h (show (2 : Fin 5) ≠ 4 by decide), h (show (1 : Fin 5) ≠ 3 by decide),
        h (show (0 : Fin 5) ≠ 3 by decide), h (show (2 : Fin 5) ≠ 3 by decide),
        h (show (1 : Fin 5) ≠ 4 by decide)]
    · exact x0
    · exact y0
  · change (σ.face 4).shape = _
    rw [show (σ.face 4).shape =
      area (r 0) (r 3) * area (r 1) (r 2) / (area (r 1) (r 3) * area (r 0) (r 2)) from rfl]
    simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [hx, hy]
    field_simp [h (show (0 : Fin 5) ≠ 2 by decide), h (show (3 : Fin 5) ≠ 4 by decide),
      h (show (2 : Fin 5) ≠ 4 by decide), h (show (1 : Fin 5) ≠ 3 by decide),
      h (show (0 : Fin 5) ≠ 3 by decide)]

/-- The linear identities of the five faces. -/
theorem w_face (σ : Simplex 5) :
    (σ.face 2).w0 = (σ.face 1).w0 - (σ.face 0).w0 ∧
    (σ.face 3).w0 = (σ.face 1).w0 - (σ.face 0).w0 + (σ.face 1).w1 - (σ.face 0).w1 ∧
    (σ.face 3).w1 = (σ.face 2).w1 - (σ.face 1).w1 ∧
    (σ.face 4).w0 = (σ.face 1).w1 - (σ.face 0).w1 ∧
    (σ.face 4).w1 = (σ.face 2).w1 - (σ.face 1).w1 - (σ.face 0).w0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [w0, w1, face_len, Fin.succAbove, Fin.isValue,
    Fin.reduceCastSucc, Fin.reduceSucc, Fin.reduceLT, ↓reduceIte] <;> ring

end Simplex

/-- Five flattenings whose shapes and log parameters make a lifted five-term relation. -/
def IsFiveTerm (x : Fin 5 → ℂ) (p q : Fin 5 → ℤ) : Prop :=
  (∃ a b : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b ∧
    ∀ i, x i = ![a, b, b / a, (1 - a⁻¹) / (1 - b⁻¹), (1 - a) / (1 - b)] i) ∧
  flatFst (x 2) (p 2) = flatFst (x 1) (p 1) - flatFst (x 0) (p 0) ∧
  flatFst (x 3) (p 3) = flatFst (x 1) (p 1) - flatFst (x 0) (p 0) + flatSnd (x 1) (q 1) -
    flatSnd (x 0) (q 0) ∧
  flatSnd (x 3) (q 3) = flatSnd (x 2) (q 2) - flatSnd (x 1) (q 1) ∧
  flatFst (x 4) (p 4) = flatSnd (x 1) (q 1) - flatSnd (x 0) (q 0) ∧
  flatSnd (x 4) (q 4) = flatSnd (x 2) (q 2) - flatSnd (x 1) (q 1) - flatFst (x 0) (p 0)

/-- The faces of a decorated simplex with five vertices make a lifted five-term relation. -/
theorem isFiveTerm_face (σ : Simplex 5) : IsFiveTerm (fun i => (σ.face i).shape)
    (fun i => (σ.face i).flatP) fun i => (σ.face i).flatQ :=
  ⟨σ.shape_face, by simpa only [Simplex.flatFst_flatP, Simplex.flatSnd_flatQ] using σ.w_face⟩

variable {A : Type*} [AddCommGroup A]

/-- The additive extension to chains of a function of the shape and the two integers. -/
def evalChain (Φ : ℂ → ℤ → ℤ → A) : Chain 4 →+ A :=
  Finsupp.liftAddHom fun σ => zmultiplesHom A (Φ σ.shape σ.flatP σ.flatQ)

/-- The additive extension on a simplex. -/
theorem evalChain_single (Φ : ℂ → ℤ → ℤ → A) (σ : Simplex 4) (a : ℤ) :
    evalChain Φ (Finsupp.single σ a) = a • Φ σ.shape σ.flatP σ.flatQ := by
  rw [evalChain, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

/-- A function killing the lifted five-term relations kills boundaries. -/
theorem evalChain_boundary (Φ : ℂ → ℤ → ℤ → A)
    (hΦ : ∀ x p q, IsFiveTerm x p q → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0)
    (c : Chain 5) : evalChain Φ (boundary 4 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ a =>
    simp only [boundary_single, map_zsmul, map_sum, evalChain_single, one_smul]
    rw [hΦ _ _ _ (isFiveTerm_face σ), smul_zero]

/-- The additive extension is invariant under the action. -/
theorem evalChain_mapDomain_smul (Φ : ℂ → ℤ → ℤ → A) (g : SL(2, ℂ)) (c : Chain 4) :
    evalChain Φ (c.mapDomain (g • ·)) = evalChain Φ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb]
  | single σ a =>
    rw [Finsupp.mapDomain_single, evalChain_single, evalChain_single, Simplex.shape_smul,
      Simplex.flatP_smul, Simplex.flatQ_smul]

variable (w : ℂ →+ ℂ →+ A)

/-- The function of a decorated triangle whose coboundary is the wedge. -/
def triangleWedge (τ : Simplex 3) : A :=
  w (τ.len 0 1) (τ.len 0 2) - w (τ.len 0 1) (τ.len 1 2) + w (τ.len 0 2) (τ.len 1 2)

/-- The wedge of the first two log parameters is an alternating sum over the faces. -/
theorem wedge_w0_w1 (hw : ∀ x, w x x = 0) (σ : Simplex 4) :
    w σ.w0 σ.w1 = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • triangleWedge w (σ.face i) := by
  have hskew : ∀ x y, w y x = -w x y := fun x y => by
    have := hw (x + y)
    simp only [map_add, AddMonoidHom.add_apply, hw, add_zero, zero_add] at this
    exact eq_neg_of_add_eq_zero_left this
  simp only [Fin.sum_univ_four, triangleWedge, Simplex.face_len, Fin.succAbove, Fin.isValue,
    Fin.reduceCastSucc, Fin.reduceSucc, Fin.reduceLT, ↓reduceIte, Simplex.w0, Simplex.w1,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, pow_zero, pow_one, one_smul]
  norm_num
  set p := σ.len 0 1
  set q := σ.len 0 2
  set r := σ.len 0 3
  set s := σ.len 1 2
  set t := σ.len 1 3
  set u := σ.len 2 3
  rw [hskew p q, hskew p r, hskew p s, hskew p t, hskew q r, hskew q s, hskew q t, hw t, hw q]
  abel

/-- `triangleWedge` is invariant under the action. -/
theorem triangleWedge_smul (g : SL(2, ℂ)) (τ : Simplex 3) :
    triangleWedge w (g • τ) = triangleWedge w τ :=
  rfl

end DecoratedSimplex

namespace CrossRatioCocycle

variable {A : Type*} [AddCommGroup A]

/-- A function killing the five-term relations in cross ratio form kills them in the form
`x, y, y / x, …`. -/
theorem suslin_of_fiveTermZero (f : ℂ → A) (hf : FiveTermZero f) {x y : ℂ} (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    f x - f y + f (y / x) - f ((1 - x⁻¹) / (1 - y⁻¹)) + f ((1 - x) / (1 - y)) = 0 := by
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
  have hy1' : 1 - y ≠ 0 := sub_ne_zero.2 hy1.symm
  have hx1'' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hy1'' : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  have h := hf (x - y, 1 - y) (0, 1) (1, 0) (1, 1) (x, 1)
    ⟨by simp [area, hxy'], by simp [area, hy1''], by simpa [area, sub_eq_zero] using hx1,
      by simp [area], by simp [area], by simp [area]⟩
    ⟨by simp [area, hxy'], by simp [area, hy1''],
      by
        have : area (x - y, 1 - y) (x, (1 : ℂ)) = y * (x - 1) := by simp [area]; ring
        rw [this]; exact mul_ne_zero hy0 hx1'',
      by simp [area], by simp [area, hx0], by simp [area]⟩
    (by simpa [area, sub_eq_zero] using hx1.symm)
  have aO : area ((x - y, 1 - y) : ℂ × ℂ) (0, 1) = x - y := by simp [area]
  have aI : area ((x - y, 1 - y) : ℂ × ℂ) (1, 0) = y - 1 := by simp [area]
  have aC : area ((x - y, 1 - y) : ℂ × ℂ) (1, 1) = x - 1 := by simp [area]
  have aD : area ((x - y, 1 - y) : ℂ × ℂ) (x, 1) = y * (x - 1) := by simp [area]; ring
  have oI : area ((0 : ℂ), (1 : ℂ)) (1, 0) = -1 := by simp [area]
  have oC : area ((0 : ℂ), (1 : ℂ)) (1, 1) = -1 := by simp [area]
  have oD : area ((0 : ℂ), (1 : ℂ)) (x, 1) = -x := by simp [area]
  have e0 : ratio ((0 : ℂ), (1 : ℂ)) (1, 0) (1, 1) (x, 1) = x := by simp [ratio, area]
  have e1 : ratio ((x - y, 1 - y) : ℂ × ℂ) (1, 0) (1, 1) (x, 1) = y := by
    rw [ratio, aD, aC, show area ((1 : ℂ), (0 : ℂ)) (1, 1) = 1 by simp [area],
      show area ((1 : ℂ), (0 : ℂ)) (x, 1) = 1 by simp [area], mul_one, one_mul,
      mul_div_cancel_right₀ _ hx1'']
  have e2 : ratio ((x - y, 1 - y) : ℂ × ℂ) (0, 1) (1, 1) (x, 1) = y / x := by
    rw [ratio, aD, aC, oC, oD]
    field_simp
  have e3 : ratio ((x - y, 1 - y) : ℂ × ℂ) (0, 1) (1, 0) (x, 1) = (1 - x⁻¹) / (1 - y⁻¹) := by
    rw [ratio, aD, aI, oI, oD]
    field_simp
  have e4 : ratio ((x - y, 1 - y) : ℂ × ℂ) (0, 1) (1, 0) (1, 1) = (1 - x) / (1 - y) := by
    rw [ratio, aC, aI, oI, oC, ← neg_sub (1 : ℂ) x, ← neg_sub (1 : ℂ) y]
    field_simp
  rwa [e0, e1, e2, e3, e4] at h

end CrossRatioCocycle

end

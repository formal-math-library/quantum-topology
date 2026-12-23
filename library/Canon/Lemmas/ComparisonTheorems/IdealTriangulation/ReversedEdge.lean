/-
The middle of an edge that is glued to itself with its ends exchanged.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EdgeChart

/-!
# The middle of a reversed edge

If the gluings of truncated tetrahedra take an edge to itself with its ends exchanged, the walk
around the edge goes half around before it comes back.  A ball then covers a neighbourhood of the
middle of the edge, and exactly the opposite points of the ball are identified: the neighbourhood is
a cone on the projective plane.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_antipodal_map`: the map from the ball.
* `ComparisonTheorems.IdealTriangulation.exists_antipodal_map_of_eqvGen`: the same for a triangulation.
-/

open Equiv TuraevViro Complex Topology
open scoped Real

noncomputable section

namespace ComparisonTheorems.IdealTriangulation

/-- Half a turn in the plane. -/
theorem planar_add_half {N : ℕ} (hN : N ≠ 0) {j m : ℤ} (hm : Odd m) (h : 2 * j = m * N) (k : ℤ)
    (a d : ℝ) : planar N (k + j) a d = -planar N k a d := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 : (2 : ℝ) * j = m * N := by exact_mod_cast h
  have h2 : (2 * π * ((k + j : ℤ) + d / (a + d)) / N : ℝ) =
      2 * π * (k + d / (a + d)) / N + m * π := by
    push_cast
    field_simp
    linear_combination h1
  have h3 : exp ((m * π : ℝ) * I) = -1 := by
    obtain ⟨n, rfl⟩ := hm
    rw [← exp_pi_mul_I]
    refine exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast
    ring
  have h4 : ∀ x : ℝ, exp ((x + m * π : ℝ) * I) = -exp (x * I) := fun x => by
    rw [ofReal_add, add_mul, Complex.exp_add, h3, mul_neg_one]
  rw [planar, planar, h2, h4, mul_neg]

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}
  (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2) {φ : Tet × Perm (Fin 4)}

/-- A walk around an edge that comes back with the ends of the edge exchanged goes half around. -/
theorem exists_odd_of_zpow_turn {j : ℤ} (hj : (turn hperm ^ j) φ = reorder Tet (swap 0 1) φ) :
    ∃ m : ℤ, Odd m ∧ 2 * j = m * sectors hperm φ := by
  have h1 : (turn hperm ^ (2 * j)) φ = φ := by
    rw [two_mul, zpow_add, Perm.mul_apply, hj, ← Perm.mul_apply,
      ← ((commute_turn hperm).zpow_right j).eq, Perm.mul_apply, hj, ← Perm.mul_apply, reorder_mul,
      swap_mul_self, reorder_one, Perm.one_apply]
  have h2 : ¬ (sectors hperm φ : ℤ) ∣ j := fun h => by
    have h3 := congrArg (fun ψ => ψ.2 0) (hj.symm.trans ((zpow_turn_eq_iff hperm φ j).2 h))
    exact absurd (φ.2.injective h3) (by decide)
  obtain ⟨m, hm⟩ := (zpow_turn_eq_iff hperm φ _).1 h1
  refine ⟨m, ?_, by rw [hm, mul_comm]⟩
  by_contra hodd
  obtain ⟨n, rfl⟩ := Int.not_odd_iff_even.1 hodd
  exact h2 ⟨n, by linarith⟩

/-- The position of a point near the middle of an edge, as a point of space. -/
def model (N : ℕ) (a : ℤ × Piece) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(planar N a.1 (a.2.1 2) (a.2.1 3)).re, (planar N a.1 (a.2.1 2) (a.2.1 3)).im,
    a.2.1 0 - a.2.1 1]

/-- The position as a point of space determines the position. -/
theorem model_eq_iff {N : ℕ} {a b : ℤ × Piece} :
    model N a = model N b ↔ position N a.1 a.2 = position N b.1 b.2 := by
  constructor
  · intro h
    have h1 : planar N a.1 (a.2.1 2) (a.2.1 3) = planar N b.1 (b.2.1 2) (b.2.1 3) :=
      Complex.ext (congrArg (fun x => x 0) h) (congrArg (fun x => x 1) h)
    have h0 : a.2.1 0 - a.2.1 1 = b.2.1 0 - b.2.1 1 := congrArg (fun x => x 2) h
    have h2 := add_eq_of_planar_eq (add_nonneg' _) (add_nonneg' _) h1
    have h3 := add_eq_one a.2
    have h4 := add_eq_one b.2
    exact Prod.ext h1 (Prod.ext (by dsimp only [position]; linarith)
      (by dsimp only [position]; linarith))
  · intro h
    have h1 := congrArg (fun e => e.1) h
    have h2 := congrArg (fun e => e.2.1) h
    have h3 := congrArg (fun e => e.2.2) h
    dsimp only [position] at h1 h2 h3
    simp only [model, h1, h2, h3]

/-- The middle of an edge in the coordinates of a flag. -/
def middle : Piece :=
  ⟨![1 / 2, 1 / 2, 0, 0], mem_piece.2 ⟨fun i => by fin_cases i <;> norm_num,
    by simp only [Fin.sum_univ_four, Matrix.cons_val]; norm_num,
    fun i => by fin_cases i <;> norm_num⟩⟩

/-- The position as a point of space is continuous. -/
theorem continuous_model (N : ℕ) (k : ℤ) : Continuous fun w => model N (k, w) := by
  have h := continuous_planar N k (continuous_pieceCoord 2) (continuous_pieceCoord 3)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact continuous_re.comp h
  · exact continuous_im.comp h
  · exact (continuous_pieceCoord 0).sub (continuous_pieceCoord 1)

/-- Every point of a small ball is the position of a point near the middle of the edge. -/
theorem exists_model_eq {N : ℕ} (hN : N ≠ 0) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < 1 / 12) :
    ∃ a : ℤ × Piece, model N a = y ∧ a.2.1 2 + a.2.1 3 < 1 / 12 := by
  obtain ⟨k, c, d, hc, hd, hcd, hz⟩ := exists_planar_eq hN (⟨y 0, y 1⟩ : ℂ)
  have h1 : c + d < 1 / 12 := by
    rw [hcd]
    refine lt_of_le_of_lt ?_ hy
    rw [Complex.norm_def, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_mk, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y 2)]
  have h2 : |y 2| < 1 / 12 := lt_of_le_of_lt (PiLp.norm_apply_le y 2) hy
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  refine ⟨(k, ⟨![(1 - (c + d) + y 2) / 2, (1 - (c + d) - y 2) / 2, c, d],
    mem_piece.2 ⟨?_, ?_, ?_⟩⟩), ?_, h1⟩
  · intro i
    fin_cases i
    · change 0 ≤ (1 - (c + d) + y 2) / 2
      linarith
    · change 0 ≤ (1 - (c + d) - y 2) / 2
      linarith
    · exact hc
    · exact hd
  · simp only [Fin.sum_univ_four, Matrix.cons_val]
    ring
  · intro i
    fin_cases i
    · change (1 - (c + d) + y 2) / 2 ≤ 2 / 3
      linarith
    · change (1 - (c + d) - y 2) / 2 ≤ 2 / 3
      linarith
    · change c ≤ 2 / 3
      linarith
    · change d ≤ 2 / 3
      linarith
  · ext j
    fin_cases j
    · exact congrArg re hz
    · exact congrArg im hz
    · change (1 - (c + d) + y 2) / 2 - (1 - (c + d) - y 2) / 2 = y 2
      ring

/-- **The middle of an edge that is glued to itself with its ends exchanged.**  A ball covers a
neighbourhood of the middle, exactly the opposite points of the ball being identified. -/
theorem exists_antipodal_map [Finite Tet] {j : ℤ}
    (hj : (turn hperm ^ j) φ = reorder Tet (swap 0 1) φ) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → GluedSpace side perm fun _ _ => True,
      f 0 = toGluedSpace side perm (flagPoint φ middle) ∧ ContinuousOn f (Metric.ball 0 (1 / 12)) ∧
      (∀ U ⊆ Metric.ball 0 (1 / 12), IsOpen U → IsOpen (f '' U)) ∧
      ∀ x ∈ Metric.ball 0 (1 / 12), ∀ y ∈ Metric.ball 0 (1 / 12), f x = f y ↔ x = y ∨ x = -y := by
  have := GluedSpace.t2Space_of_forall_ideal (side := side) (perm := perm)
    (ideal := fun _ _ => True) fun _ _ => trivial
  set N := sectors hperm φ with hN
  have hN0 : N ≠ 0 := sectors_ne_zero hperm φ
  have hNφ : (turn hperm ^ N) φ = φ := by
    rw [← zpow_natCast]
    exact (zpow_turn_eq_iff hperm φ _).2 dvd_rfl
  let g : ℤ × Piece → GluedSpace side perm fun _ _ => True := fun a => edgePoint hperm φ a.1 a.2
  have hfac : Function.FactorsThrough g (model N) := fun a b h =>
    edgePoint_eq_of_position_eq hperm hN0 hNφ (model_eq_iff.1 h)
  let f := Function.extend (model N) g fun _ => g (0, middle)
  have hf : ∀ a, f (model N a) = g a := hfac.extend_apply _
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have h0 : model N (0, middle) = 0 := by
      ext i
      fin_cases i
      · change (planar N 0 0 0).re = 0
        simp [planar]
      · change (planar N 0 0 0).im = 0
        simp [planar]
      · change (1 / 2 : ℝ) - 1 / 2 = 0
        norm_num
    rw [← h0, hf]
    rfl
  · have := compactSpace_truncatedTetrahedron fun _ => True
    let q : Fin N × Piece → EuclideanSpace ℝ (Fin 3) := fun a => model N ((a.1 : ℕ), a.2)
    have hqc : Continuous q :=
      continuous_prod_of_discrete_left.2 fun i => continuous_model N (i : ℕ)
    have hq : IsQuotientMap (Set.rangeFactorization q) :=
      .of_surjective_continuous Set.rangeFactorization_surjective (hqc.subtype_mk _)
    have hgc : Continuous fun a : Fin N × Piece => edgePoint hperm φ (a.1 : ℕ) a.2 :=
      continuous_prod_of_discrete_left.2 fun i => isQuotientMap_toGluedSpace.continuous.comp
        (continuous_flagPoint ((turn hperm ^ ((i : ℕ) : ℤ)) φ))
    have hc : ContinuousOn f (Set.range q) := by
      rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
      exact hgc.congr fun a => (hf ((a.1 : ℕ), a.2)).symm
    refine hc.mono fun y hy => ?_
    obtain ⟨⟨k, w⟩, rfl, -⟩ := exists_model_eq hN0 (mem_ball_zero_iff.1 hy)
    obtain ⟨i, m, rfl⟩ := exists_fin hN0 k
    exact ⟨(i, w), model_eq_iff.2 (Prod.ext (planar_add_mul hN0 _ m _ _).symm rfl)⟩
  · intro U hU hUo
    let A : Set (ℂ × ℝ × ℝ) := {e | ‖e.1‖ < 1 / 12 ∧ !₂[e.1.re, e.1.im, e.2.1 - e.2.2] ∈ U}
    have hA : IsOpen A := by
      refine .and (isOpen_lt continuous_fst.norm continuous_const) (hUo.preimage ?_)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact continuous_re.comp continuous_fst
      · exact continuous_im.comp continuous_fst
      · exact continuous_snd.fst.sub continuous_snd.snd
    convert isOpen_setOf_position hperm φ N hA fun e he => he.1.le using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨k, w⟩, rfl, hw⟩ := exists_model_eq hN0 (mem_ball_zero_iff.1 (hU hy))
      refine ⟨k, w, ⟨?_, hy⟩, (hf (k, w)).symm⟩
      change ‖planar N k (w.1 2) (w.1 3)‖ < 1 / 12
      rwa [norm_planar N k (add_nonneg' w)]
    · rintro ⟨k, w, ⟨-, hw⟩, rfl⟩
      exact ⟨model N (k, w), hw, hf (k, w)⟩
  · intro x hx y hy
    obtain ⟨⟨k, w⟩, rfl, hw⟩ := exists_model_eq hN0 (mem_ball_zero_iff.1 hx)
    obtain ⟨⟨l, v⟩, rfl, hv⟩ := exists_model_eq hN0 (mem_ball_zero_iff.1 hy)
    have hneg : ∀ j : ℤ, (turn hperm ^ j) φ = reorder Tet (swap 0 1) φ →
        model N (l + j, permute v (swap 0 1)) = -model N (l, v) := by
      intro j hj
      obtain ⟨m, hm, hjm⟩ := exists_odd_of_zpow_turn hperm hj
      have h1 := planar_add_half hN0 hm hjm l (v.1 2) (v.1 3)
      ext i
      fin_cases i
      · exact congrArg re h1
      · exact congrArg im h1
      · exact (neg_sub (v.1 0) (v.1 1)).symm
    rw [hf, hf]
    constructor
    · intro h
      rcases position_eq_or hperm φ hw.le hv.le h with h | ⟨j, hj, h⟩
      · exact Or.inl (model_eq_iff.2 h)
      · exact Or.inr ((model_eq_iff.2 h).trans (hneg j hj))
    · rintro (h | h)
      · rw [← hf, ← hf, h]
      · rw [← hneg j hj] at h
        rw [← hf, h, hf]
        change toGluedSpace side perm (flagPoint ((turn hperm ^ (l + j)) φ) _) = _
        rw [zpow_add, Perm.mul_apply, hj, ← Perm.mul_apply,
          ← ((commute_turn hperm).zpow_right l).eq, Perm.mul_apply, flagPoint_reorder]
        rfl

/-- **The middle of a reversed edge of a triangulation.**  If all vertices are truncated and an edge
is glued to itself with its ends exchanged, a ball covers a neighbourhood of the middle of this
edge, exactly the opposite points of the ball being identified. -/
theorem exists_antipodal_map_of_eqvGen {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (hI : ∀ t a, T.ideal t a) {t : T.Tet} {b c : Fin 4} (hbc : b ≠ c)
    (h : Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t, c, b))
    (p : truncatedTetrahedron (T.ideal t)) (hb : p.1 b = 1 / 2) (hc : p.1 c = 1 / 2) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → M,
      f 0 = T.homeo (Quot.mk _ ⟨t, p⟩) ∧ ContinuousOn f (Metric.ball 0 (1 / 12)) ∧
      (∀ U ⊆ Metric.ball 0 (1 / 12), IsOpen U → IsOpen (f '' U)) ∧
      ∀ x ∈ Metric.ball 0 (1 / 12), ∀ y ∈ Metric.ball 0 (1 / 12), f x = f y ↔ x = y ∨ x = -y := by
  have hσ : ∀ b c : Fin 4, b ≠ c → ∃ σ : Perm (Fin 4), σ 0 = b ∧ σ 1 = c := by decide
  obtain ⟨σ, rfl, rfl⟩ := hσ b c hbc
  obtain ⟨j, hj⟩ := (eqvGen_swap_iff T (t, σ)).1 h
  obtain ⟨f, h0, h1, h2, h3⟩ := exists_antipodal_map T.perm_apex hj
  obtain ⟨e, he⟩ := exists_homeomorph_of_forall_ideal T hI
  refine ⟨e ∘ f, ?_, e.continuous.comp_continuousOn h1, fun U hU hUo => ?_, fun x hx y hy => ?_⟩
  · have hp : p.1 = (flagPoint (t, σ) middle).2.1 := by
      have hs := add_eq_one (permute ⟨p.1, p.2.1, fun i _ => p.2.2 i (hI t i)⟩ σ)
      have hn := p.2.1.1
      change p.1 (σ 0) + p.1 (σ 1) + (p.1 (σ 2) + p.1 (σ 3)) = 1 at hs
      have h2 : p.1 (σ 2) = 0 := by linarith [hn (σ 2), hn (σ 3)]
      have h3 : p.1 (σ 3) = 0 := by linarith [hn (σ 2), hn (σ 3)]
      funext i
      obtain ⟨i, rfl⟩ := σ.surjective i
      change _ = (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) (σ.symm (σ i))
      rw [symm_apply_apply]
      fin_cases i
      exacts [hb, hc, h2, h3]
    have hp' : p.1 ∈ Piece := hp ▸ (flagPoint (t, σ) middle).2.2
    have h4 : flagPoint (t, σ) middle = ⟨t, p.1, hp'⟩ :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext hp.symm))
    change e (f 0) = _
    rw [h0, h4]
    exact he t p.1 hp' p.2
  · rw [Set.image_comp]
    exact e.isOpenMap _ (h2 U hU hUo)
  · exact e.injective.eq_iff.trans (h3 x hx y hy)

end ComparisonTheorems.IdealTriangulation

/-
The lowest eigenvalue of the Casimir of an orthogonal representation of su(2).
-/
import Canon.Lemmas.Analysis.NahmPole.ModelOperator
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The ladder of an orthogonal representation of `su(2)`

Three skew operators `c a` with the relations of `su(2)` act on pairs of vectors `p, q` on which
`c 2` is a rotation with speed `m`: the combinations `c 0 p - c 1 q`, `c 0 q + c 1 p` rotate with
speed `m + 1`.  At the highest speed they vanish, so the Casimir is `m (m + 1)` there, and one step
down from it shows that a Casimir below two has spin zero or one half.  Hence it is at least two
when the operators have no common zero and three quarters is no eigenvalue of the Casimir, which
holds when `c 2` rotates nothing with speed one half.

## Main results

* `NahmPole.casimir_comm`: the Casimir commutes with the operators.
* `NahmPole.exists_top`: the highest speed in an invariant subspace.
* `NahmPole.two_mul_le_casimir_of_eigenvalue`: the Casimir is at least two without spin one half.
* `NahmPole.exists_spin_half`: the operators on four vectors of spin one half.
* `NahmPole.two_mul_le_casimir`: the Casimir is at least two without speed one half.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : Fin 3 → V →ₗ[ℝ] V}

/-- The pair `p`, `q` is rotated by `c 2` with speed `m`. -/
def IsWeightPair (c : Fin 3 → V →ₗ[ℝ] V) (m : ℝ) (p q : V) : Prop :=
  c 2 p = m • q ∧ c 2 q = -(m • p)

/-- The second vector of a pair negated reverses the speed. -/
theorem IsWeightPair.reverse {m : ℝ} {p q : V} (h : IsWeightPair c m p q) :
    IsWeightPair c (-m) p (-q) := by
  simp [IsWeightPair, h.1, h.2]

/-- The combinations one step up the ladder rotate one faster. -/
theorem IsWeightPair.raise (hb : IsTriple c) {m : ℝ} {p q : V} (h : IsWeightPair c m p q) :
    IsWeightPair c (m + 1) (c 0 p - c 1 q) (c 0 q + c 1 p) := by
  obtain ⟨-, h0, h1⟩ := hb
  obtain ⟨hp, hq⟩ := h
  have e1 : ∀ x, c 2 (c 0 x) = c 0 (c 2 x) + c 1 x := fun x => by
    rw [← h1]; simp
  have e0 : ∀ x, c 2 (c 1 x) = c 1 (c 2 x) - c 0 x := fun x => by
    rw [← h0]; simp
  constructor <;>
    simp only [map_sub, map_add, map_smul, map_neg, e0, e1, hp, hq] <;> module

/-- Where the step up vanishes the Casimir is `m (m + 1)`. -/
theorem IsWeightPair.casimir_eq (hb : IsTriple c) {m : ℝ} {p q : V} (h : IsWeightPair c m p q)
    (hu : c 0 p = c 1 q) (hv : c 0 q = -c 1 p) : casimir c p = (m * (m + 1)) • p := by
  obtain ⟨h2, -, -⟩ := hb
  obtain ⟨hp, hq⟩ := h
  have e2 : c 2 q = c 0 (c 1 q) - c 1 (c 0 q) := by rw [← h2]; rfl
  rw [hq, hv, map_neg, ← hu, sub_neg_eq_add] at e2
  simp only [casimir, Fin.sum_univ_three, hp, map_smul, hq]
  rw [← e2]
  module

/-- The Casimir commutes with the operators. -/
theorem casimir_comm (hb : IsTriple c) (a : Fin 3) (p : V) :
    casimir c (c a p) = c a (casimir c p) := by
  obtain ⟨h2, h0, h1⟩ := hb
  have e2 : ∀ x, c 1 (c 0 x) = c 0 (c 1 x) - c 2 x := fun x => by rw [← h2]; simp
  have e0 : ∀ x, c 2 (c 1 x) = c 1 (c 2 x) - c 0 x := fun x => by rw [← h0]; simp
  have e1 : ∀ x, c 2 (c 0 x) = c 0 (c 2 x) + c 1 x := fun x => by rw [← h1]; simp
  fin_cases a <;>
    simp [casimir, Fin.sum_univ_three, e2, e0, e1] <;> abel

/-- The Casimir as a linear map. -/
def casimirMap (c : Fin 3 → V →ₗ[ℝ] V) : V →ₗ[ℝ] V := -∑ a, c a ∘ₗ c a

/-- Its values. -/
theorem casimirMap_apply (p : V) : casimirMap c p = casimir c p := by
  simp [casimirMap, casimir]

/-- The Casimir is symmetric. -/
theorem casimirMap_isSymmetric (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) :
    (casimirMap c).IsSymmetric := fun p q => by
  simp [casimirMap, inner_sum, sum_inner, hc]

/-- The square of a skew operator is symmetric. -/
theorem isSymmetric_sq (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) (a : Fin 3) :
    (c a ∘ₗ c a).IsSymmetric := fun p q => by simp [hc]

variable [FiniteDimensional ℝ V]

/-- A nonzero subspace invariant under `c 2` contains a rotated pair or a zero of `c 2`. -/
theorem exists_speed (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) {W : Submodule ℝ V} (hW : W ≠ ⊥)
    (hinv : ∀ p ∈ W, c 2 p ∈ W) :
    (∃ p ∈ W, p ≠ 0 ∧ c 2 p = 0) ∨
      ∃ m > (0 : ℝ), ∃ p ∈ W, ∃ q ∈ W, p ≠ 0 ∧ IsWeightPair c m p q := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  have hS := (isSymmetric_sq hc 2).restrict_invariant fun p hp => hinv _ (hinv p hp)
  set i : Fin (Module.finrank ℝ W) := ⟨0, Module.finrank_pos⟩
  set p : W := hS.eigenvectorBasis rfl i with hp
  set r := hS.eigenvalues rfl i
  have h0 : (p : V) ≠ 0 := fun h =>
    (hS.eigenvectorBasis rfl).orthonormal.ne_zero i (Subtype.ext h)
  have he : c 2 (c 2 p) = r • (p : V) :=
    congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
  have hr : r * ‖(p : V)‖ ^ 2 = -‖c 2 p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← he, hc,
      real_inner_self_eq_norm_sq]
  by_cases hz : c 2 p = 0
  · exact Or.inl ⟨p, p.2, h0, hz⟩
  have hneg : r < 0 := by
    have : 0 < ‖c 2 p‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖(p : V)‖]
  set m := √(-r) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by linarith)
  refine Or.inr ⟨m, hm0, p, p.2, m⁻¹ • c 2 p, W.smul_mem _ (hinv _ p.2), h0, ?_, ?_⟩
  · rw [smul_inv_smul₀ hm0.ne']
  · rw [map_smul, he, smul_smul, ← neg_smul]
    congr 1
    field_simp
    rw [hm, Real.sq_sqrt (by linarith)]
    ring

omit [FiniteDimensional ℝ V] in
/-- The square of the speed of a pair is an eigenvalue of `-(c 2)²`. -/
theorem IsWeightPair.sq_apply {m : ℝ} {p q : V} (h : IsWeightPair c m p q) :
    c 2 (c 2 p) = (-m ^ 2) • p := by
  rw [h.1, map_smul, h.2]
  module

/-- Speeds are finitely many. -/
theorem finite_speeds (W : Submodule ℝ V) :
    {m : ℝ | 0 < m ∧ ∃ p ∈ W, ∃ q ∈ W, p ≠ 0 ∧ IsWeightPair c m p q}.Finite := by
  refine Set.Finite.of_finite_image (f := fun m : ℝ => -m ^ 2) ?_ ?_
  · refine (Module.End.finite_hasEigenvalue (c 2 ∘ₗ c 2)).subset ?_
    rintro _ ⟨m, ⟨-, p, -, q, -, hp, h⟩, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 h.sq_apply, hp⟩
  · rintro m ⟨hm, -⟩ n ⟨hn, -⟩ h
    exact (pow_left_inj₀ hm.le hn.le two_ne_zero).1 (by simpa using h)

/-- The highest speed in an invariant subspace without zeros of all the operators: the Casimir
there is `m (m + 1)`. -/
theorem exists_top (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) (hb : IsTriple c)
    {W : Submodule ℝ V} (hW : W ≠ ⊥) (hinv : ∀ a, ∀ p ∈ W, c a p ∈ W)
    (h0 : ∀ p ∈ W, (∀ a, c a p = 0) → p = 0) :
    ∃ m > (0 : ℝ), ∃ p ∈ W, ∃ q ∈ W, p ≠ 0 ∧ IsWeightPair c m p q ∧
      casimir c p = (m * (m + 1)) • p ∧
      ∀ n > (0 : ℝ), ∀ p' ∈ W, ∀ q' ∈ W, p' ≠ 0 → IsWeightPair c n p' q' → n ≤ m := by
  set T := {m : ℝ | 0 < m ∧ ∃ p ∈ W, ∃ q ∈ W, p ≠ 0 ∧ IsWeightPair c m p q}
  have hT : T.Nonempty := by
    by_contra hT
    -- without speeds `c 2` vanishes on the subspace, hence so do the others
    have hz : ∀ p ∈ W, c 2 p = 0 := by
      intro p hp
      by_contra hne
      have hR : W.map (c 2) ≠ ⊥ := fun h =>
        hne ((Submodule.mem_bot ℝ).1 (h ▸ Submodule.mem_map_of_mem hp))
      have hRW : W.map (c 2) ≤ W := Submodule.map_le_iff_le_comap.2 fun x hx => hinv 2 x hx
      rcases exists_speed hc hR (fun x hx => Submodule.mem_map_of_mem (hRW hx)) with
        ⟨x, hx, hx0, hx2⟩ | ⟨m, hm, x, hx, y, hy, hx0, hxy⟩
      · obtain ⟨w, -, rfl⟩ := hx
        refine hx0 (inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_)
        rw [hc, hx2, inner_zero_right, neg_zero]
      · exact hT ⟨m, hm, x, hRW hx, y, hRW hy, hx0, hxy⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨-, e0, e1⟩ := hb
    refine hx0 (h0 x hx fun a => ?_)
    fin_cases a
    · show c 0 x = 0
      rw [← e0]
      simp [hz x hx, hz _ (hinv 1 x hx)]
    · show c 1 x = 0
      rw [← e1]
      simp [hz x hx, hz _ (hinv 0 x hx)]
    · exact hz x hx
  obtain ⟨m, ⟨hm, p, hp, q, hq, hp0, h⟩, hmax⟩ := T.exists_max_image id (finite_speeds W) hT
  have hu := W.sub_mem (hinv 0 p hp) (hinv 1 q hq)
  have hv := W.add_mem (hinv 0 q hq) (hinv 1 p hp)
  have hr := h.raise hb
  have hz : c 0 p - c 1 q = 0 := by
    by_contra hne
    linarith [hmax (m + 1) ⟨by linarith, _, hu, _, hv, hne, hr⟩, show id (m + 1) = m + 1 from rfl,
      show id m = m from rfl]
  have hz' : c 0 q + c 1 p = 0 := by
    have := hr.1
    rw [hz, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by linarith)
  exact ⟨m, hm, p, hp, q, hq, hp0, h, h.casimir_eq hb (sub_eq_zero.1 hz)
    (eq_neg_of_add_eq_zero_left hz'),
    fun n hn p' hp' q' hq' hp'0 h' => hmax n ⟨hn, p', hp', q', hq', hp'0, h'⟩⟩

/-- **The Casimir is at least two** when the operators have no common zero and three quarters is no
eigenvalue of it. -/
theorem two_mul_le_casimir_of_eigenvalue (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (hb : IsTriple c) (h0 : ∀ p, (∀ a, c a p = 0) → p = 0)
    (hhalf : ∀ p, casimir c p = (3 / 4 : ℝ) • p → p = 0) (p : V) :
    2 * ⟪p, p⟫ ≤ ⟪p, casimir c p⟫ := by
  have hS := casimirMap_isSymmetric hc
  have key : ∀ i, 2 ≤ hS.eigenvalues rfl i := by
    intro i
    set lam := hS.eigenvalues rfl i
    by_contra hlt
    push Not at hlt
    set W := Module.End.eigenspace (casimirMap c) lam
    have hW : W ≠ ⊥ := (hS.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector.elim
      fun x hx h => hx.2 ((Submodule.mem_bot ℝ).1 (h ▸ hx.1))
    have hev : ∀ x ∈ W, casimir c x = lam • x := fun x hx => by
      rw [← casimirMap_apply, Module.End.mem_eigenspace_iff.1 hx]
    have hinv : ∀ a, ∀ x ∈ W, c a x ∈ W := fun a x hx =>
      Module.End.mem_eigenspace_iff.2 (by rw [casimirMap_apply, casimir_comm hb, hev x hx, map_smul])
    obtain ⟨m, hm, x, hx, y, hy, hx0, h, hC, hmax⟩ :=
      exists_top hc hb hW hinv fun x _ => h0 x
    have hlam : lam = m * (m + 1) :=
      smul_left_injective ℝ hx0 (by simp only [← hev x hx, hC])
    have hm1 : m < 1 := by nlinarith
    -- one step down from the top
    have hd := h.reverse.raise hb
    set u := c 0 x - c 1 (-y) with hu
    set v := c 0 (-y) + c 1 x with hv
    have huW : u ∈ W := W.sub_mem (hinv 0 x hx) (hinv 1 _ (W.neg_mem hy))
    have hvW : v ∈ W := W.add_mem (hinv 0 _ (W.neg_mem hy)) (hinv 1 x hx)
    have hu0 : u ≠ 0 := by
      intro hz
      have hz' : v = 0 := (smul_eq_zero.1 (by rw [← hd.1, hz, map_zero])).resolve_left (by linarith)
      have := h.reverse.casimir_eq hb (sub_eq_zero.1 hz) (eq_neg_of_add_eq_zero_left hz')
      rw [hC] at this
      have := smul_left_injective ℝ hx0 this
      nlinarith
    have hn := hmax (-m + 1) (by linarith) u huW v hvW hu0 hd
    -- two steps up from there overtakes the top
    have hup := hd.raise hb
    have hz : c 0 u - c 1 v = 0 := by
      by_contra hne
      linarith [hmax _ (by linarith) _ (W.sub_mem (hinv 0 u huW) (hinv 1 v hvW)) _
        (W.add_mem (hinv 0 v hvW) (hinv 1 u huW)) hne hup]
    have hz' : c 0 v + c 1 u = 0 :=
      (smul_eq_zero.1 (by rw [← hup.1, hz, map_zero])).resolve_left (by linarith)
    have hC' := hd.casimir_eq hb (sub_eq_zero.1 hz) (eq_neg_of_add_eq_zero_left hz')
    rw [hev u huW] at hC'
    have e : lam = (-m + 1) * (-m + 1 + 1) := smul_left_injective ℝ hu0 hC'
    have hmh : m = 1 / 2 := by nlinarith
    refine hx0 (hhalf x ?_)
    rw [hC, hmh]
    norm_num
  set b := hS.eigenvectorBasis rfl
  calc 2 * ⟪p, p⟫ = ∑ i, 2 * (⟪p, b i⟫ * ⟪b i, p⟫) := by
        rw [← Finset.mul_sum, b.sum_inner_mul_inner]
    _ ≤ ∑ i, hS.eigenvalues rfl i * (⟪p, b i⟫ * ⟪b i, p⟫) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (key i)
          (by rw [real_inner_comm (b i) p]; exact mul_self_nonneg _)
    _ = ⟪p, casimir c p⟫ := by
        rw [← casimirMap_apply, ← b.sum_inner_mul_inner p (casimirMap c p)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hS, hS.apply_eigenvectorBasis rfl i]
        simp only [RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left]
        ring

/-- Where the Casimir is three quarters the operators act on four vectors as on quaternions. -/
theorem exists_spin_half (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) (hb : IsTriple c) {z : V}
    (hz : casimir c z = (3 / 4 : ℝ) • z) (hz0 : z ≠ 0) :
    ∃ x y r s : V, x ≠ 0 ∧
      (c 0 x = r ∧ c 0 y = s ∧ c 0 r = (-1 / 4 : ℝ) • x ∧ c 0 s = (-1 / 4 : ℝ) • y) ∧
      (c 1 x = -s ∧ c 1 y = r ∧ c 1 r = (-1 / 4 : ℝ) • y ∧ c 1 s = (1 / 4 : ℝ) • x) ∧
      c 2 x = (1 / 2 : ℝ) • y ∧ c 2 y = (-1 / 2 : ℝ) • x ∧ c 2 r = (-1 / 2 : ℝ) • s ∧
      c 2 s = (1 / 2 : ℝ) • r := by
  set W := Module.End.eigenspace (casimirMap c) (3 / 4)
  have hev : ∀ x ∈ W, casimir c x = (3 / 4 : ℝ) • x := fun x hx => by
    rw [← casimirMap_apply, Module.End.mem_eigenspace_iff.1 hx]
  have hzW : z ∈ W := Module.End.mem_eigenspace_iff.2 (by rw [casimirMap_apply, hz])
  have hinv : ∀ a, ∀ x ∈ W, c a x ∈ W := fun a x hx =>
    Module.End.mem_eigenspace_iff.2 (by rw [casimirMap_apply, casimir_comm hb, hev x hx, map_smul])
  obtain ⟨m, hm, x, hx, y, hy, hx0, h, hC, hmax⟩ :=
    exists_top hc hb (fun h => hz0 ((Submodule.mem_bot ℝ).1 (h ▸ hzW))) hinv fun x hx h0 => by
      have := hev x hx
      simp only [casimir, h0, map_zero, Finset.sum_const_zero, neg_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)
  have hmh : m = 1 / 2 := by
    have : (3 / 4 : ℝ) = m * (m + 1) := smul_left_injective ℝ hx0 (by simp only [← hev x hx, hC])
    nlinarith
  subst hmh
  -- a pair with this speed goes to zero one step up
  have hup : ∀ p ∈ W, ∀ q ∈ W, IsWeightPair c (1 / 2) p q → c 0 p = c 1 q ∧ c 0 q = -c 1 p := by
    intro p hp q hq hpq
    have hr := hpq.raise hb
    have h1 : c 0 p - c 1 q = 0 := by
      by_contra hne
      linarith [hmax _ (by norm_num) _ (W.sub_mem (hinv 0 p hp) (hinv 1 q hq)) _
        (W.add_mem (hinv 0 q hq) (hinv 1 p hp)) hne hr]
    exact ⟨sub_eq_zero.1 h1, eq_neg_of_add_eq_zero_left
      ((smul_eq_zero.1 (by rw [← hr.1, h1, map_zero])).resolve_left (by norm_num))⟩
  obtain ⟨hu, hv⟩ := hup x hx y hy h
  have hr2 : c 2 (c 0 x) = (-1 / 2 : ℝ) • c 0 y := by
    rw [← sub_add_cancel (c 2 (c 0 x)) (c 0 (c 2 x)), show c 2 (c 0 x) - c 0 (c 2 x) = c 1 x from
      LinearMap.congr_fun hb.2.2 x, h.1, map_smul, ← neg_neg (c 1 x), ← hv]
    module
  have hs2 : c 2 (c 0 y) = (1 / 2 : ℝ) • c 0 x := by
    rw [← sub_add_cancel (c 2 (c 0 y)) (c 0 (c 2 y)), show c 2 (c 0 y) - c 0 (c 2 y) = c 1 y from
      LinearMap.congr_fun hb.2.2 y, h.2, map_neg, map_smul, ← hu]
    module
  obtain ⟨hu', hv'⟩ := hup _ (hinv 0 x hx) _ (W.neg_mem (hinv 0 y hy))
    ⟨by rw [hr2]; module, by rw [map_neg, hs2]⟩
  rw [map_neg] at hu' hv'
  have hx' : c 0 (c 0 x) = (-1 / 4 : ℝ) • x := by
    have := hev x hx
    simp only [casimir, Fin.sum_univ_three, h.1, map_smul, h.2,
      show c 1 x = -c 0 y by rw [hv, neg_neg], map_neg, ← hu'] at this
    have e : (2 : ℝ) • c 0 (c 0 x) = (2 : ℝ) • (-1 / 4 : ℝ) • x := by
      linear_combination (norm := module) (-1 : ℝ) • this
    exact smul_right_injective V two_ne_zero e
  have hy' : c 0 (c 0 y) = (-1 / 4 : ℝ) • y := by
    have := hev y hy
    simp only [casimir, Fin.sum_univ_three, h.2, map_smul, map_neg, h.1, ← hu,
      show c 1 (c 0 x) = c 0 (c 0 y) by rw [← neg_neg (c 1 (c 0 x)), ← hv', neg_neg]] at this
    have e : (2 : ℝ) • c 0 (c 0 y) = (2 : ℝ) • (-1 / 4 : ℝ) • y := by
      linear_combination (norm := module) (-1 : ℝ) • this
    exact smul_right_injective V two_ne_zero e
  refine ⟨x, y, c 0 x, c 0 y, hx0, ⟨rfl, rfl, hx', hy'⟩, ⟨by rw [hv, neg_neg], hu.symm, ?_, ?_⟩,
    h.1, by rw [h.2]; module, hr2, hs2⟩
  · rw [← neg_neg (c 1 (c 0 x)), ← hv', neg_neg, hy']
  · rw [← neg_neg (c 1 (c 0 y)), ← hu', hx']
    module

/-- **The Casimir is at least two** when the operators have no common zero and `c 2` rotates
nothing with speed one half. -/
theorem two_mul_le_casimir (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) (hb : IsTriple c)
    (h0 : ∀ p, (∀ a, c a p = 0) → p = 0)
    (hhalf : ∀ p, c 2 (c 2 p) = (-(1 / 4) : ℝ) • p → p = 0) (p : V) :
    2 * ⟪p, p⟫ ≤ ⟪p, casimir c p⟫ := by
  refine two_mul_le_casimir_of_eigenvalue hc hb h0 (fun z hz => ?_) p
  by_contra hz0
  obtain ⟨x, y, -, -, hx0, -, -, hx, hy, -, -⟩ := exists_spin_half hc hb hz hz0
  exact hx0 (hhalf x (by rw [hx, map_smul, hy]; module))

end NahmPole

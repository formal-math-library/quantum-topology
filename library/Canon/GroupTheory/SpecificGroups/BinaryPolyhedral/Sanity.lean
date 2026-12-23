import Canon.GroupTheory.SpecificGroups.BinaryPolyhedral
import Mathlib.Algebra.Pointwise.Stabilizer

open Metric Quaternion Pointwise
open scoped goldenRatio

namespace Quaternion.Sanity

/-- `i`. -/
def iq : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
@[simp] lemma iq_re : iq.re = 0 := rfl
@[simp] lemma iq_imI : iq.imI = 1 := rfl
@[simp] lemma iq_imJ : iq.imJ = 0 := rfl
@[simp] lemma iq_imK : iq.imK = 0 := rfl

/-- `j`. -/
def jq : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
@[simp] lemma jq_re : jq.re = 0 := rfl
@[simp] lemma jq_imI : jq.imI = 0 := rfl
@[simp] lemma jq_imJ : jq.imJ = 1 := rfl
@[simp] lemma jq_imK : jq.imK = 0 := rfl

/-- `k`. -/
def kq : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
@[simp] lemma kq_re : kq.re = 0 := rfl
@[simp] lemma kq_imI : kq.imI = 0 := rfl
@[simp] lemma kq_imJ : kq.imJ = 0 := rfl
@[simp] lemma kq_imK : kq.imK = 1 := rfl

/-- `(1 + i + j + k)/2`, the rotation by `2π/3` about `i + j + k`. -/
noncomputable def hq : ℍ[ℝ] := ⟨1/2, 1/2, 1/2, 1/2⟩
@[simp] lemma hq_re : hq.re = 1/2 := rfl
@[simp] lemma hq_imI : hq.imI = 1/2 := rfl
@[simp] lemma hq_imJ : hq.imJ = 1/2 := rfl
@[simp] lemma hq_imK : hq.imK = 1/2 := rfl

/-- `(3 + 4i)/5`, the rotation about `i` by `θ` with `cos θ = -7/25`. -/
noncomputable def rq : ℍ[ℝ] := ⟨3/5, 4/5, 0, 0⟩
@[simp] lemma rq_re : rq.re = 3/5 := rfl
@[simp] lemma rq_imI : rq.imI = 4/5 := rfl
@[simp] lemma rq_imJ : rq.imJ = 0 := rfl
@[simp] lemma rq_imK : rq.imK = 0 := rfl

/-- The point of `S³` given by a quaternion of norm square `1`. -/
noncomputable def ofNormSq (q : ℍ[ℝ]) (h : normSq q = 1) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨q, by
    have h1 := normSq_eq_norm_mul_self q
    have h0 := norm_nonneg q
    rw [mem_sphere_zero_iff_norm]
    nlinarith⟩

/-- `i ∈ S³`. -/
noncomputable def iS : sphere (0 : ℍ[ℝ]) 1 :=
  ofNormSq iq (by
    simp only [normSq_def', iq_re, iq_imI, iq_imJ, iq_imK, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, zero_add, add_zero])
/-- `j ∈ S³`. -/
noncomputable def jS : sphere (0 : ℍ[ℝ]) 1 :=
  ofNormSq jq (by
    simp only [normSq_def', jq_re, jq_imI, jq_imJ, jq_imK, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, zero_add, add_zero])
/-- `k ∈ S³`. -/
noncomputable def kS : sphere (0 : ℍ[ℝ]) 1 :=
  ofNormSq kq (by
    simp only [normSq_def', kq_re, kq_imI, kq_imJ, kq_imK, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, zero_add, add_zero])
/-- `-1 ∈ S³`. -/
noncomputable def negOneS : sphere (0 : ℍ[ℝ]) 1 :=
  ofNormSq (-1) (by simp only [normSq_neg, map_one])
/-- `(1 + i + j + k)/2 ∈ S³`. -/
noncomputable def halfS : sphere (0 : ℍ[ℝ]) 1 := ofNormSq hq (by norm_num [normSq_def'])
/-- `(3 + 4i)/5 ∈ S³`. -/
noncomputable def rotS : sphere (0 : ℍ[ℝ]) 1 := ofNormSq rq (by norm_num [normSq_def'])

@[simp] lemma coe_iS : (iS : ℍ[ℝ]) = iq := rfl
@[simp] lemma coe_negOneS : (negOneS : ℍ[ℝ]) = -1 := rfl
@[simp] lemma coe_halfS : (halfS : ℍ[ℝ]) = hq := rfl
@[simp] lemma coe_rotS : (rotS : ℍ[ℝ]) = rq := rfl

/-- Conjugation by a unit quaternion, through `ConjAct` of the units, is `v ↦ u v ū`. -/
lemma conj_smul (u : sphere (0 : ℍ[ℝ]) 1) (b : ℍ[ℝ]) :
    ConjAct.toConjAct (unitSphereToUnits ℍ[ℝ] u) • b = (u : ℍ[ℝ]) * b * star (u : ℍ[ℝ]) := by
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.val_inv_eq_inv_val,
    unitSphereToUnits_apply_coe]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [self_mul_star, normSq_eq_norm_mul_self, norm_eq_of_mem_sphere u]
  simp only [mul_one, coe_one]

lemma mem_rotationPreimage_iff {V : Set ℍ[ℝ]} (hV : V.Finite) (u : sphere (0 : ℍ[ℝ]) 1) :
    u ∈ rotationPreimage V ↔ ∀ ⦃b⦄, b ∈ V → (u : ℍ[ℝ]) * b * star (u : ℍ[ℝ]) ∈ V := by
  change ConjAct.toConjAct (unitSphereToUnits ℍ[ℝ] u) ∈ MulAction.stabilizer _ V ↔ _
  rw [MulAction.mem_stabilizer_set' hV]
  simp only [conj_smul]

local macro "pick_tac" : tactic =>
  `(tactic| repeat (first | exact Or.inl rfl | exact rfl | refine Or.inr ?_))

local macro "mem_tac" : tactic =>
  `(tactic| ((try dsimp only); (try simp only [neg_neg, neg_zero]); pick_tac))

local macro "finite_tac" : tactic =>
  `(tactic| repeat (first | exact Set.finite_singleton _ | refine Set.Finite.insert _ ?_))

lemma tetrahedronVertices_finite : tetrahedronVertices.Finite := by
  unfold tetrahedronVertices; finite_tac

lemma octahedronVertices_finite : octahedronVertices.Finite := by
  unfold octahedronVertices; finite_tac

lemma icosahedronVertices_finite : icosahedronVertices.Finite := by
  unfold icosahedronVertices; finite_tac

lemma conj_i (v : ℍ[ℝ]) : iq * v * star iq = ⟨v.re, v.imI, -v.imJ, -v.imK⟩ := by
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    iq_re, iq_imI, iq_imJ, iq_imK, zero_mul, one_mul, mul_zero, mul_one, zero_sub, sub_zero,
    zero_add, add_zero, mul_neg, sub_neg_eq_add, neg_zero, neg_neg, sub_self]

lemma conj_half (v : ℍ[ℝ]) : hq * v * star hq = ⟨v.re, v.imK, v.imI, v.imJ⟩ := by
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    hq_re, hq_imI, hq_imJ, hq_imK, one_div, mul_neg, sub_neg_eq_add] <;> ring

lemma conj_rot (v : ℍ[ℝ]) : rq * v * star rq =
    ⟨v.re, v.imI, -7/25 * v.imJ - 24/25 * v.imK, 24/25 * v.imJ - 7/25 * v.imK⟩ := by
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    rq_re, rq_imI, rq_imJ, rq_imK, zero_mul, mul_zero, sub_zero, zero_add, add_zero, mul_neg,
    sub_neg_eq_add, neg_zero, sub_self] <;> ring

/-- The action of a subgroup of `S³` is left multiplication by the quaternion product. Catches a
group structure on the sphere other than quaternion multiplication, or a right action.
Catalogue: ht-con-free-left-multiplication-action-of-a-subgroup-of-s-on-s-via. -/
theorem coe_smul (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) (g : G) (x : sphere (0 : ℍ[ℝ]) 1) :
    ((g • x : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * x := rfl

/-- The action is free. Catches an action (e.g. conjugation) with fixed points.
Catalogue: ht-con-free-left-multiplication-action-of-a-subgroup-of-s-on-s-via. -/
theorem smul_eq_self_iff (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) (g : G)
    (x : sphere (0 : ℍ[ℝ]) 1) : g • x = x ↔ g = 1 := by
  constructor
  · intro h
    have h' : (g : sphere (0 : ℍ[ℝ]) 1) * x = 1 * x := by rw [one_mul]; exact h
    exact Subtype.ext (mul_right_cancel h')
  · rintro rfl
    exact one_smul _ x

/-- The action is free in Mathlib's sense: `IsCancelSMul`, through
`isCancelSMul_iff_eq_one_of_smul_eq`.
Catalogue: ht-con-free-left-multiplication-action-of-a-subgroup-of-s-on-s-via. -/
theorem isCancelSMul (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) :
    IsCancelSMul G (sphere (0 : ℍ[ℝ]) 1) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x h => (smul_eq_self_iff G g x).mp h

/-- `-1 ∈ S³` acts by the antipodal map. Catches a sphere of the wrong radius or centre, or a
multiplication other than the quaternion one.
Catalogue: ht-con-free-left-multiplication-action-of-a-subgroup-of-s-on-s-via. -/
theorem coe_negOneS_mul (x : sphere (0 : ℍ[ℝ]) 1) :
    ((negOneS * x : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = -(x : ℍ[ℝ]) := by
  change (-1 : ℍ[ℝ]) * x = _
  simp only [neg_mul, one_mul]

/-- The generator `b = j` lies in `Q₄ₘ`. Catches a wrong second generator.
Catalogue: ht-def-generalized-quaternion-group. -/
theorem jS_mem_generalizedQuaternionGroup (m : ℕ) [NeZero m] :
    jS ∈ generalizedQuaternionGroup m :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- `Q₈ ∋ i`: for `m = 2` the generator `e^{πi/2}` is `i`. Catches `a = e^{2πi/m}` (which
gives `a = -1` and `Q₈ = ⟨j⟩`), or a wrong embedding `ℂ → ℍ`.
Catalogue: ht-def-generalized-quaternion-group. -/
theorem iS_mem_generalizedQuaternionGroup_two : iS ∈ generalizedQuaternionGroup 2 := by
  apply Subgroup.subset_closure
  left
  have h : Complex.exp (Real.pi * Complex.I / (2 : ℕ)) = Complex.I := by
    have e : (Real.pi : ℂ) * Complex.I / (2 : ℕ) = Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_div_two_mul_I]
  rw [h]
  ext <;> simp only [coe_iS, iq_re, iq_imI, iq_imJ, iq_imK, re_coeComplex, imI_coeComplex,
    imJ_coeComplex, imK_coeComplex, Complex.I_re, Complex.I_im]

/-- In `Q₈`, `k = ij`. Catalogue: ht-def-generalized-quaternion-group. -/
theorem kS_mem_generalizedQuaternionGroup_two : kS ∈ generalizedQuaternionGroup 2 := by
  have h : kS = iS * jS := by
    apply Subtype.ext
    change kq = iq * jq
    ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, kq_re, kq_imI, kq_imJ, kq_imK, iq_re,
      iq_imI, iq_imJ, iq_imK, jq_re, jq_imI, jq_imJ, jq_imK, mul_zero, mul_one, sub_self,
      add_zero, zero_add, sub_zero]
  rw [h]
  exact mul_mem iS_mem_generalizedQuaternionGroup_two (jS_mem_generalizedQuaternionGroup 2)

@[simp] lemma coe_jS : (jS : ℍ[ℝ]) = jq := rfl

/-- The points of `S³` with `imI = imK = 0` (the circle in the plane `ℝ ⊕ ℝj`), a subgroup. -/
def realJPlane : Subgroup (sphere (0 : ℍ[ℝ]) 1) where
  carrier := {x | (x : ℍ[ℝ]).imI = 0 ∧ (x : ℍ[ℝ]).imK = 0}
  mul_mem' {a b} ha hb := by
    obtain ⟨a2, a4⟩ := ha
    obtain ⟨b2, b4⟩ := hb
    simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_mul, imI_mul, imK_mul, a2, a4, b2, b4]
    constructor <;> ring
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_one, imI_one, imK_one, and_self]
  inv_mem' {a} ha := by
    have h1 : normSq (a : ℍ[ℝ]) = 1 := by
      rw [normSq_eq_norm_mul_self, norm_eq_of_mem_sphere a, one_mul]
    obtain ⟨a2, a4⟩ := ha
    simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_inv, inv_def, h1, inv_one, one_smul,
      imI_star, imK_star, a2, a4, neg_zero, and_self]

/-- The points of `S³` with integer coordinates (`{±1, ±i, ±j, ±k}`), a subgroup (helper
term). -/
def intPoints : Subgroup (sphere (0 : ℍ[ℝ]) 1) where
  carrier := {x | (x : ℍ[ℝ]).re ∈ (Int.castRingHom ℝ).range ∧
    (x : ℍ[ℝ]).imI ∈ (Int.castRingHom ℝ).range ∧ (x : ℍ[ℝ]).imJ ∈ (Int.castRingHom ℝ).range ∧
    (x : ℍ[ℝ]).imK ∈ (Int.castRingHom ℝ).range}
  mul_mem' {a b} ha hb := by
    obtain ⟨a1, a2, a3, a4⟩ := ha
    obtain ⟨b1, b2, b3, b4⟩ := hb
    simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_mul, re_mul, imI_mul, imJ_mul, imK_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      repeat (first | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | assumption)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_one, re_one, imI_one, imJ_one, imK_one]
    exact ⟨one_mem _, zero_mem _, zero_mem _, zero_mem _⟩
  inv_mem' {a} ha := by
    have h1 : normSq (a : ℍ[ℝ]) = 1 := by
      rw [normSq_eq_norm_mul_self, norm_eq_of_mem_sphere a, one_mul]
    obtain ⟨a1, a2, a3, a4⟩ := ha
    simp only [Set.mem_ofPred_eq, Metric.unitSphere.coe_inv, inv_def, h1, inv_one, one_smul,
      re_star, imI_star, imJ_star, imK_star]
    exact ⟨a1, neg_mem a2, neg_mem a3, neg_mem a4⟩

lemma generalizedQuaternionGroup_one_gen :
    ((Complex.exp (Real.pi * Complex.I / (1 : ℕ)) : ℂ) : ℍ[ℝ]) = -1 := by
  rw [Nat.cast_one, div_one, Complex.exp_pi_mul_I]
  ext <;> simp only [re_coeComplex, imI_coeComplex, imJ_coeComplex, imK_coeComplex,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, re_neg, imI_neg, imJ_neg,
    imK_neg, re_one, imI_one, imJ_one, imK_one, neg_zero]

/-- The degenerate case `m = 1`: `Q₄ = ⟨-1, j⟩ = ⟨j⟩`, cyclic of order 4. Catches an
`m = 1` group other than `⟨j⟩` (e.g. `a = e^{2πi/m} = 1` would still give `⟨j⟩`, but a
generator `e^{πi/(2m)}` would give `Q₈`).
Catalogue: ht-def-generalized-quaternion-group. -/
theorem generalizedQuaternionGroup_one : generalizedQuaternionGroup 1 = Subgroup.zpowers jS := by
  apply le_antisymm
  · rw [generalizedQuaternionGroup, Subgroup.closure_le]
    rintro x (hx | hx)
    · rw [generalizedQuaternionGroup_one_gen] at hx
      have : x = jS ^ 2 := by
        apply Subtype.ext
        rw [hx, Metric.unitSphere.coe_pow, coe_jS, sq]
        ext <;> simp only [re_neg, imI_neg, imJ_neg, imK_neg, re_one, imI_one, imJ_one, imK_one,
          neg_zero, re_mul, imI_mul, imJ_mul, imK_mul, jq_re, jq_imI, jq_imJ, jq_imK, mul_zero,
          mul_one, sub_self, zero_sub, sub_zero, add_zero]
      rw [this]
      exact Subgroup.npow_mem_zpowers jS 2
    · have : x = jS := Subtype.ext hx
      rw [this]
      exact Subgroup.mem_zpowers jS
  · rw [Subgroup.zpowers_le]
    exact jS_mem_generalizedQuaternionGroup 1

/-- Exclusion: `i ∉ Q₄`. Catches a group that is too large (e.g. `⊤`, or generators
`e^{πi/m}, i, j`). Catalogue: ht-def-generalized-quaternion-group. -/
theorem iS_not_mem_generalizedQuaternionGroup_one : iS ∉ generalizedQuaternionGroup 1 := by
  intro h
  have hle : generalizedQuaternionGroup 1 ≤ realJPlane := by
    rw [generalizedQuaternionGroup_one, Subgroup.zpowers_le]
    exact ⟨rfl, rfl⟩
  have := (hle h).1
  simp only [coe_iS, iq_imI, one_ne_zero] at this

/-- Exclusion: `(1 + i + j + k)/2 ∉ Q₈`, so `Q₈ ≠ T*₂₄`. Catches a group that is too large (e.g.
`⊤`, or a binary polyhedral group in place of `Q₈`).
Catalogue: ht-def-generalized-quaternion-group. -/
theorem halfS_not_mem_generalizedQuaternionGroup_two : halfS ∉ generalizedQuaternionGroup 2 := by
  intro h
  have hle : generalizedQuaternionGroup 2 ≤ intPoints := by
    rw [generalizedQuaternionGroup, Subgroup.closure_le]
    rintro x (hx | hx)
    · have : x = iS := by
        apply Subtype.ext
        rw [hx, coe_iS]
        have e : (Real.pi : ℂ) * Complex.I / (2 : ℕ) = Real.pi / 2 * Complex.I := by
          push_cast
          ring
        rw [e, Complex.exp_pi_div_two_mul_I]
        ext <;> simp only [re_coeComplex, imI_coeComplex, imJ_coeComplex, imK_coeComplex,
          Complex.I_re, Complex.I_im, iq_re, iq_imI, iq_imJ, iq_imK]
      rw [this]
      exact ⟨zero_mem _, one_mem _, zero_mem _, zero_mem _⟩
    · have : x = jS := Subtype.ext hx
      rw [this]
      exact ⟨zero_mem _, zero_mem _, one_mem _, zero_mem _⟩
  obtain ⟨n, hn⟩ := (hle h).1
  simp only [eq_intCast, coe_halfS, hq_re] at hn
  have h2 : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- `T*₂₄ ∋ -1`. Catches a stabiliser under left multiplication instead of conjugation (the
tetrahedron is not centrally symmetric), i.e. the rotation group itself rather than its preimage.
Catalogue: ht-def-binary-polyhedral-groups. -/
theorem negOneS_mem_binaryTetrahedralGroup : negOneS ∈ binaryTetrahedralGroup := by
  rw [binaryTetrahedralGroup, mem_rotationPreimage_iff tetrahedronVertices_finite]
  intro b hb
  simpa only [coe_negOneS, neg_mul, one_mul, star_neg, star_one, mul_neg, mul_one, neg_neg]
    using hb

/-- `T*₂₄ ∋ i`. Catches a wrong tetrahedron (one not symmetric under the half-turn about
`i`). Catalogue: ht-def-binary-polyhedral-groups. -/
theorem iS_mem_binaryTetrahedralGroup : iS ∈ binaryTetrahedralGroup := by
  rw [binaryTetrahedralGroup, mem_rotationPreimage_iff tetrahedronVertices_finite]
  simp only [coe_iS, conj_i]
  rintro b (rfl | rfl | rfl | rfl) <;> mem_tac

/-- Example: `T*₂₄ ∋ (1 + i + j + k)/2`. Catches a tetrahedron whose vertices are not permuted by
the cyclic rotation `i → j → k`. Catalogue: ht-def-binary-polyhedral-groups. -/
theorem halfS_mem_binaryTetrahedralGroup : halfS ∈ binaryTetrahedralGroup := by
  rw [binaryTetrahedralGroup, mem_rotationPreimage_iff tetrahedronVertices_finite]
  simp only [coe_halfS, conj_half]
  rintro b (rfl | rfl | rfl | rfl) <;> mem_tac

/-- Non-instance: `(3 + 4i)/5 ∉ T*₂₄`. Catches a trivial stabiliser condition (the whole of `S³`).
Catalogue: ht-def-binary-polyhedral-groups. -/
theorem rotS_not_mem_binaryTetrahedralGroup : rotS ∉ binaryTetrahedralGroup := by
  rw [binaryTetrahedralGroup, mem_rotationPreimage_iff tetrahedronVertices_finite]
  simp only [coe_rotS, conj_rot]
  intro h
  have := h (b := ⟨0, 1, 1, 1⟩) (by unfold tetrahedronVertices; mem_tac)
  rcases this with h | h | h | h <;> injection h with _ _ h3 _ <;> norm_num at h3

/-- `O*₄₈ ∋ (1 + i + j + k)/2`, so `T*₂₄`'s cyclic element lies in `O*₄₈`. Catches a wrong
octahedron. Catalogue: ht-def-binary-polyhedral-groups. -/
theorem halfS_mem_binaryOctahedralGroup : halfS ∈ binaryOctahedralGroup := by
  rw [binaryOctahedralGroup, mem_rotationPreimage_iff octahedronVertices_finite]
  simp only [coe_halfS, conj_half]
  rintro b (rfl | rfl | rfl | rfl | rfl | rfl) <;> mem_tac

/-- Non-instance: `(3 + 4i)/5 ∉ O*₄₈`. Catalogue: ht-def-binary-polyhedral-groups. -/
theorem rotS_not_mem_binaryOctahedralGroup : rotS ∉ binaryOctahedralGroup := by
  rw [binaryOctahedralGroup, mem_rotationPreimage_iff octahedronVertices_finite]
  simp only [coe_rotS, conj_rot]
  intro h
  have := h (b := ⟨0, 0, 1, 0⟩) (by unfold octahedronVertices; mem_tac)
  rcases this with h | h | h | h | h | h <;> injection h with _ _ _ h4 <;> norm_num at h4

/-- `I*₁₂₀ ∋ i, (1 + i + j + k)/2`. Catches an icosahedron not in the standard position
`(0, ±1, ±φ)` (cyclically), e.g. with a wrong golden-ratio coordinate pattern.
Catalogue: ht-def-binary-polyhedral-groups. -/
theorem iS_halfS_mem_binaryIcosahedralGroup :
    iS ∈ binaryIcosahedralGroup ∧ halfS ∈ binaryIcosahedralGroup := by
  simp only [binaryIcosahedralGroup, mem_rotationPreimage_iff icosahedronVertices_finite,
    coe_iS, coe_halfS, conj_i, conj_half]
  constructor
  · rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      mem_tac
  · rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      mem_tac

/-- `(1 + i)/√2`, the rotation by `π/2` about `i`. -/
noncomputable def qq : ℍ[ℝ] := ⟨1 / √2, 1 / √2, 0, 0⟩
@[simp] lemma qq_re : qq.re = 1 / √2 := rfl
@[simp] lemma qq_imI : qq.imI = 1 / √2 := rfl
@[simp] lemma qq_imJ : qq.imJ = 0 := rfl
@[simp] lemma qq_imK : qq.imK = 0 := rfl

lemma one_div_sqrt_two_sq : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `(1 + i)/√2 ∈ S³`. -/
noncomputable def quarterS : sphere (0 : ℍ[ℝ]) 1 :=
  ofNormSq qq (by
    simp only [normSq_def', qq_re, qq_imI, qq_imJ, qq_imK]
    nlinarith [one_div_sqrt_two_sq])

@[simp] lemma coe_quarterS : (quarterS : ℍ[ℝ]) = qq := rfl

lemma conj_quarter (v : ℍ[ℝ]) : qq * v * star qq = ⟨v.re, v.imI, -v.imK, v.imJ⟩ := by
  have h := one_div_sqrt_two_sq
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    qq_re, qq_imI, qq_imJ, qq_imK]
  · linear_combination (2 * v.re) * h
  · linear_combination (2 * v.imI) * h
  · linear_combination (-2 * v.imK) * h
  · linear_combination (2 * v.imJ) * h

/-- Separation `T*₂₄ ≠ O*₄₈`: `(1 + i)/√2 ∉ T*₂₄`, the quarter-turn about `i` being a symmetry
of the cube but not of the tetrahedron. Catches a binary tetrahedral group that is too large
(e.g. equal to `O*₄₈`). Catalogue: ht-def-binary-polyhedral-groups. -/
theorem quarterS_not_mem_binaryTetrahedralGroup : quarterS ∉ binaryTetrahedralGroup := by
  rw [binaryTetrahedralGroup, mem_rotationPreimage_iff tetrahedronVertices_finite]
  simp only [coe_quarterS, conj_quarter]
  intro h
  have := h (b := ⟨0, 1, 1, 1⟩) (by unfold tetrahedronVertices; mem_tac)
  rcases this with h | h | h | h <;> injection h with _ h2 h3 h4 <;>
    dsimp only at h2 h3 h4 <;> linarith

/-- `O*₄₈ ∋ (1 + i)/√2`, the quarter-turn about `i`. Catches a binary octahedral group that
is too small (e.g. equal to `T*₂₄`). Catalogue: ht-def-binary-polyhedral-groups. -/
theorem quarterS_mem_binaryOctahedralGroup : quarterS ∈ binaryOctahedralGroup := by
  rw [binaryOctahedralGroup, mem_rotationPreimage_iff octahedronVertices_finite]
  simp only [coe_quarterS, conj_quarter]
  rintro b (rfl | rfl | rfl | rfl | rfl | rfl) <;> mem_tac

/-- Non-instance `(1 + i)/√2 ∉ I*₁₂₀`, so `I*₁₂₀ ≠ O*₄₈`: the quarter-turn about `i` sends the
vertex `j + φk` to `−φj + k`, which is not a vertex of the icosahedron. Catches a binary
icosahedral group that is too large (e.g. `⊤`, or one built from a wrong vertex set that the
quarter-turn stabilises). Catalogue: ht-def-binary-polyhedral-groups. -/
theorem quarterS_not_mem_binaryIcosahedralGroup : quarterS ∉ binaryIcosahedralGroup := by
  rw [binaryIcosahedralGroup, mem_rotationPreimage_iff icosahedronVertices_finite]
  simp only [coe_quarterS, conj_quarter]
  intro h
  have := h (b := ⟨0, 0, 1, φ⟩) (by unfold icosahedronVertices; exact Or.inl rfl)
  have hφ : (1 : ℝ) < φ := Real.one_lt_goldenRatio
  unfold icosahedronVertices at this
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
    injection h with _ h2 h3 h4 <;> dsimp only at h2 h3 h4 <;> linarith

end Quaternion.Sanity

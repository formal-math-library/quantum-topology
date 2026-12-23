/-
Lusztig's canonical basis of the negative part is Kashiwara's lower global basis.
-/
import Canon.Lemmas.Crystal.Global.Base
import Canon.Lemmas.Crystal.Global.Integrality
import Canon.Lemmas.Crystal.Global.NormOne
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The canonical basis of `f` is the lower global basis

Lusztig's canonical basis `B` of the negative part `f` is generated from `1` by a rule: if `b'`
is in `B` and not in `θ_i f`, then the element `b` of the signed basis with
`b - θ_i^(n) b' ∈ θ_i^(n+1) f` is in `B`.  This file shows that `B` is Kashiwara's lower global
basis `G(B(∞))`, given the crystal basis of `f` and the invariant of the construction of the
global basis.

Write `L` for the crystal lattice `L(∞)`.

* The global basis lies in the signed basis: its members are homogeneous, fixed by the bar
  involution, in the integral form and almost orthonormal.
* Every element of the signed basis is, up to sign, a member of the global basis: this is the
  count of an element of norm one in a lattice with an orthonormal basis at `q = 0`.
* The global basis is closed under the rule.  Let `b'` be a member not in `θ_i f`; then
  `ẽ_i b' ∈ q L`.  Let `G` be the member congruent to `f̃_i^n b'` modulo `q L` and to `θ_i^(n) b'`
  modulo the products `θ_i^(s) y` with `s > n`, and let `b = ± G'` be as in the rule, with `G'` a
  member.  Then `D = b - G` lies in `θ_i^(n+1) f`, so `f̃_i^(n+1) ẽ_i^(n+1) D = D`, while
  `ẽ_i^(n+1) G ∈ q L`.  If `ẽ_i^(n+1) G' ∈ q L` then `D ∈ q L`, so `b = G`, the sign being
  excluded by the independence of `B(∞)`.  Otherwise `f̃_i^(n+1) ẽ_i^(n+1) G' ≡ G'` modulo `q L`,
  which forces `G ∈ q L`: impossible.
* Every member of the global basis is produced by the rule, by induction on the height: a member
  `G` of nonzero weight is congruent to some `θ_i^(c) g` modulo the products `θ_i^(s) y` with
  `s > c`, where `c ≥ 1` and `g` is a member with `ẽ_i g ∈ q L`; such a `g` is not in `θ_i f`.

## Main statements

* `QuantumGroup.LusztigAlgebraB.mem_signedBasis_of_mem_globalBasis`,
  `QuantumGroup.LusztigAlgebraB.exists_eq_or_eq_neg_of_mem_signedBasis`: the signed basis is the
  union of the global basis and its negative.
* `QuantumGroup.LusztigAlgebraB.mem_globalBasis_of_sub_mem`: the global basis is closed under
  the rule.
* `QuantumGroup.LusztigAlgebraB.canonicalBasis_eq_globalBasis`: the two bases coincide.
-/

namespace QuantumGroup

open scoped Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- If the class of `x` modulo `q L(∞)` is in `B(∞)` and `ẽ_i^m x` is not in `q L(∞)`, then
`f̃_i^m ẽ_i^m x` is congruent to `x` modulo `q L(∞)`. -/
theorem LoopOutput.kashiwaraF_pow_kashiwaraE_pow_sub_mem (h : LoopOutput C) (i : I) (m : ℕ)
    {x : LusztigAlgebraB C}
    (hb : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈ LusztigAlgebraB.crystalImage C)
    (hx : (LusztigAlgebraB.kashiwaraE C i ^ m) x ∉
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    (LusztigAlgebraB.kashiwaraF C i ^ m) ((LusztigAlgebraB.kashiwaraE C i ^ m) x) - x ∈
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, sub_self]
    exact zero_mem _
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply] at hx
    have he : LusztigAlgebraB.kashiwaraE C i x ∉
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C :=
      fun hc => hx (LusztigAlgebraB.kashiwaraE_pow_mem_X_smul h i m hc)
    have hb' : (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraE C i x) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈
        LusztigAlgebraB.crystalImage C := by
      rcases h.e_basis i hb with h1 | h1
      · exact h1
      · exact absurd ((Submodule.Quotient.mk_eq_zero _).mp h1) he
    have h1 := LusztigAlgebraB.kashiwaraF_mem_X_smul C i (ih hb' hx)
    rw [map_sub] at h1
    have h2 := (Submodule.Quotient.eq _).mp ((h.f_eq_iff i hb' hb).mpr rfl)
    have h3 := add_mem h1 h2
    rw [sub_add_sub_cancel] at h3
    rwa [pow_succ' (LusztigAlgebraB.kashiwaraF C i), pow_succ (LusztigAlgebraB.kashiwaraE C i),
      Module.End.mul_apply, Module.End.mul_apply]

/-- The sum of two elements whose classes modulo `q L(∞)` are in `B(∞)` is not in `q L(∞)`. -/
theorem LoopOutput.add_notMem_X_smul (h : LoopOutput C) {x y : LusztigAlgebraB C}
    (hx : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈ LusztigAlgebraB.crystalImage C)
    (hy : (Submodule.Quotient.mk y : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
        ∈ LusztigAlgebraB.crystalImage C) :
    x + y ∉ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  classical
  intro hxy
  have hli := h.isCrystalBasis.basis_indep
  have h0 : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) + Submodule.Quotient.mk y = 0 := by
    rw [← Submodule.Quotient.mk_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hxy
  by_cases hne : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) = Submodule.Quotient.mk y
  · rw [← hne, ← two_smul ℚ] at h0
    exact hli.ne_zero ⟨_, hx⟩ ((smul_eq_zero_iff_right two_ne_zero).mp h0)
  · have h1 := linearIndependent_iff'.mp hli {⟨_, hx⟩, ⟨_, hy⟩} (fun _ => 1)
      (by
        rw [Finset.sum_pair (fun hc => hne (Subtype.ext_iff.mp hc)), one_smul, one_smul]
        exact h0) ⟨_, hx⟩ (Finset.mem_insert_self _ _)
    exact one_ne_zero h1

end IntegrableModule.RootForm

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- The members of the global basis of `f` are not in `q L(∞)`. -/
theorem notMem_X_smul_of_mem_globalBasis {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    G ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C :=
  ((mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hG)).1

/-- The members of the global basis of `f` belong to Lusztig's signed basis. -/
theorem mem_signedBasis_of_mem_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    G ∈ signedBasis C := by
  refine ⟨exists_mem_weightSpace_of_mem_globalBasis h hf hG,
    mem_integralForm_of_mem_globalBasis h hf hG, hG.2.2.1, ?_⟩
  intro b hb b' hb'
  rw [Set.mem_singleton_iff] at hb hb'
  rw [hb, hb']
  exact isAlmostOrthonormal_globalBasis h hf G hG G hG

/-- Every element of Lusztig's signed basis of `f` is, up to sign, a member of the global
basis: an element of the integral form that is fixed by the bar involution and of norm
`1 + q ℤ[[q]]` is, up to sign, a member of a bar-invariant basis of the integral form that is
orthonormal at `q = 0`. -/
theorem exists_eq_or_eq_neg_of_mem_signedBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {x : LusztigAlgebraB C} (hx : x ∈ signedBasis C) :
    ∃ G ∈ globalBasis C, x = G ∨ x = -G := by
  classical
  obtain ⟨-, hxZ, hxbar, hxform⟩ := hx
  have hxx := mem_regularAtZero_and_evalZero_of_expansion _ (hxform x rfl x rfl).choose_spec
  rw [if_pos rfl] at hxx
  obtain ⟨j, hj⟩ := Crystal.exists_eq_or_eq_neg_of_norm_one (form C) (bar C).toAddMonoidHom
    (bar_smul C) (fun G : globalBasis C => (G : LusztigAlgebraB C)) (fun j => j.2.2.2.1)
    (global_basis_of_globalInv h (toSubmodule_rationalForm_le_iSup C) hf).2.2.2.2.1
    (fun j j' => h.form_mem_regularAtZero j.2.2.1 j'.2.2.1)
    (fun j j' => by
      rw [evalZero_form_of_mem_globalBasis h hf j.2 j'.2]
      by_cases hjj : j = j'
      · rw [if_pos hjj, if_pos (congrArg Subtype.val hjj)]
      · rw [if_neg hjj, if_neg fun hc => hjj (Subtype.ext hc)])
    (x := x) (by rw [Subtype.range_coe, span_int_globalBasis h hf]; exact hxZ) hxbar hxx.1 hxx.2
  exact ⟨j, j.2, hj⟩

/-- For a member `g` of the global basis of `f` with `ẽ_i g ∈ q L(∞)` and `c ≥ 0`, some member
of the global basis is congruent to `f̃_i^c g` modulo `q L(∞)` and to `θ_i^(c) g` modulo the
products `θ_i^(s) y` with `s > c`. -/
theorem exists_mem_globalBasis_sub_mem_lowerForm (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) (i : I) (c : ℕ) {g : LusztigAlgebraB C} (hg : g ∈ globalBasis C)
    (he : kashiwaraE C i g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    ∃ G ∈ globalBasis C, G - (kashiwaraF C i ^ c) g ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
      G - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c * g ∈ lowerForm C i (c + 1) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨g, hg, ?_, ?_⟩
    · rw [pow_zero, Module.End.one_apply, sub_self]
      exact zero_mem _
    · rw [dividedPower_theta_zero, one_mul, sub_self]
      exact zero_mem _
  · obtain ⟨η, hη⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hg
    obtain ⟨Gl, hG1, -, hG3, -, hG5, -⟩ := exists_ladder h hf i (η + Finsupp.single i c)
    refine ⟨Gl ⟨(c, g), hc, hg, ⟨η, rfl, hη⟩, he⟩, hG1 _, hG5 _, ?_⟩
    refine (Submodule.span_le (p := lowerForm C i (c + 1))).mpr ?_ (hG3 _)
    rintro _ ⟨j', hj', rfl⟩
    exact dividedPower_mul_mem_lowerForm C i hj' j'.2.2.1.1

/-- The global basis of `f` is closed under the rule that generates Lusztig's canonical basis:
if `b'` is a member not in `θ_i f` and `b` is an element of the signed basis with
`b - θ_i^(n) b' ∈ θ_i^(n+1) f`, then `b` is a member. -/
theorem mem_globalBasis_of_sub_mem (h : IntegrableModule.RootForm.LoopOutput C) (hf : ∀ r, GlobalInv C r)
    {i : I} {n : ℕ} {b b' : LusztigAlgebraB C} (hb' : b' ∈ globalBasis C)
    (hdiv : ¬ ∃ y, b' = theta C i * y) (hb : b ∈ signedBasis C)
    (hrule : ∃ y, b - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) n * b' = theta C i ^ (n + 1) * y) : b ∈ globalBasis C := by
  obtain ⟨η, hη⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hb'
  have he : kashiwaraE C i b' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    rcases (hf η.degree).lower η le_rfl b' hb' hη i with h1 | h1
    · exact h1
    · exact absurd (exists_eq_theta_mul_of_mem_lowerForm C i h1) hdiv
  obtain ⟨Gs, hGs, hGsF, hGsL⟩ := exists_mem_globalBasis_sub_mem_lowerForm h hf i n hb' he
  obtain ⟨G2, hG2, hbG2⟩ := exists_eq_or_eq_neg_of_mem_signedBasis h hf hb
  obtain ⟨y, hy⟩ := hrule
  obtain ⟨z, hz⟩ := exists_eq_theta_pow_mul_of_mem_lowerForm C i (n + 1) hGsL
  have hD : b - Gs = theta C i ^ (n + 1) * (y - z) := by
    rw [mul_sub, ← hy, ← hz, sub_sub_sub_cancel_right]
  have hfix := kashiwaraF_pow_kashiwaraE_pow_theta_pow_mul C i (n + 1) (y - z)
  rw [← hD] at hfix
  have heGs : (kashiwaraE C i ^ (n + 1)) Gs ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    have h0 : (kashiwaraE C i ^ (n + 1)) ((kashiwaraF C i ^ n) b') = kashiwaraE C i b' := by
      rw [pow_succ', Module.End.mul_apply, kashiwaraE_pow_kashiwaraF_pow_apply]
    have h1 := kashiwaraE_pow_mem_X_smul h i (n + 1) hGsF
    rw [map_sub, h0] at h1
    have h2 := add_mem h1 he
    rwa [sub_add_cancel] at h2
  by_cases hE : (kashiwaraE C i ^ (n + 1)) G2 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C
  · have hEb : (kashiwaraE C i ^ (n + 1)) b ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      rcases hbG2 with rfl | rfl
      · exact hE
      · rw [map_neg]
        exact neg_mem hE
    have hDq : b - Gs ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      rw [← hfix, map_sub]
      exact kashiwaraF_pow_mem_X_smul C i (n + 1) (sub_mem hEb heGs)
    rcases hbG2 with rfl | rfl
    · rw [eq_of_mk_eq_of_mem_globalBasis h hf hG2 hGs ((Submodule.Quotient.eq _).mpr hDq)]
      exact hGs
    · exfalso
      have h1 := neg_mem hDq
      rw [neg_sub, sub_neg_eq_add] at h1
      exact h.add_notMem_X_smul (mk_mem_crystalImage_of_mem_globalBasis hGs)
        (mk_mem_crystalImage_of_mem_globalBasis hG2) h1
  · exfalso
    have hL3 := h.kashiwaraF_pow_kashiwaraE_pow_sub_mem i (n + 1)
      (mk_mem_crystalImage_of_mem_globalBasis hG2) hE
    have hbL3 : (kashiwaraF C i ^ (n + 1)) ((kashiwaraE C i ^ (n + 1)) b) - b ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      rcases hbG2 with rfl | rfl
      · exact hL3
      · rw [map_neg, map_neg, neg_sub_neg, ← neg_sub]
        exact neg_mem hL3
    have h1 := kashiwaraF_pow_mem_X_smul C i (n + 1) heGs
    rw [map_sub, map_sub] at hfix
    have h2 : (kashiwaraF C i ^ (n + 1)) ((kashiwaraE C i ^ (n + 1)) Gs) -
        ((kashiwaraF C i ^ (n + 1)) ((kashiwaraE C i ^ (n + 1)) b) - b) = Gs := by
      rw [sub_sub_eq_add_sub, add_comm, ← sub_sub_eq_add_sub, hfix, sub_sub_cancel]
    refine notMem_X_smul_of_mem_globalBasis hGs ?_
    rw [← h2]
    exact sub_mem h1 hbL3

/-- Every member of the global basis of `f` belongs to Lusztig's canonical basis. -/
theorem mem_canonicalBasis_of_mem_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    G ∈ canonicalBasis C := by
  intro S hS
  obtain ⟨ξ, hξ⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hG
  induction hd : ξ.degree using Nat.strong_induction_on generalizing ξ G with
  | _ d ih =>
    by_cases h0 : ξ = 0
    · subst h0
      rw [eq_one_of_mem_globalBasis_of_mem_weightSpace_zero hG hξ]
      exact hS.1
    · obtain ⟨i, c, g, η, hc, hg, hgη, hηξ, he, -, hL⟩ := exists_sub_mem_lowerForm h hf h0 hG hξ
      have hlt : η.degree < d := by
        rw [← hd, ← hηξ, map_add, Finsupp.degree_single]
        omega
      have hgS : g ∈ S := ih η.degree hlt hg η hgη rfl
      obtain ⟨z, hz⟩ := exists_eq_theta_pow_mul_of_mem_lowerForm C i (c + 1) hL
      refine hS.2 i c G g hgS ?_ (mem_signedBasis_of_mem_globalBasis h hf hG) ⟨z, hz⟩
      rintro ⟨y, rfl⟩
      have h1 := kashiwaraF_mem_X_smul C i he
      rw [kashiwaraF_kashiwaraE_theta_mul] at h1
      exact notMem_X_smul_of_mem_globalBasis hg h1

/-- **Lusztig's canonical basis of `f` is Kashiwara's lower global basis**, given the crystal
basis of `f` and the invariant of the construction of the global basis at every height. -/
theorem canonicalBasis_eq_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) : canonicalBasis C = globalBasis C := by
  refine Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨one_mem_globalBasis C, ?_⟩) fun G hG =>
    mem_canonicalBasis_of_mem_globalBasis h hf hG
  intro i n b b' hb' hdiv hb hrule
  exact mem_globalBasis_of_sub_mem h hf hb' hdiv hb hrule

end LusztigAlgebraB

end QuantumGroup

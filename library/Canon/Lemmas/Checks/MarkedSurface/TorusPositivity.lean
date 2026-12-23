/-
On the torus neither the bangles nor the bands form a positive basis of the skein algebra.
-/
import Canon.Algebra.PositiveBasis
import Canon.Lemmas.MarkedSurface.Band.TorusTwo
import Canon.Lemmas.MarkedSurface.Band.TorusValue
import Canon.Lemmas.MarkedSurface.BraceletNaturality
import Canon.Lemmas.MarkedSurface.TorusAxes
import Canon.Lemmas.MarkedSurface.TorusDiagonals
import Canon.MarkedSurface.Lamination
import Mathlib.Algebra.Order.Ring.Int

/-!
# The bangles and the bands of the torus are not positive

Thurston (*A positive basis for surface skein algebras*, Corollary 4.16): of the three bases of
the skein algebra of a closed torus only the bracelets are positive.  The witness here is the
product of the diagonal and the antidiagonal, which is `z² + w² - 4` for the classes `z` and `w`
of the two factors: `-4` is a coefficient in the basis of the bangles, and `-2` is one in the
basis of the bands, whose members include `z² - 1` and `w² - 1`.

## Main results

* `Checks.MarkedSurface.mk_torusDiagonal_mul_mk_torusAntidiagonal_eq`: the product of the two
  diagonals.
* `Checks.MarkedSurface.not_isPositiveBasis_bangle_torus`: the bangles are no positive basis.
* `Checks.MarkedSurface.not_isPositiveBasis_band_torus`: the bands are no positive basis.
-/

open Set MarkedSurface

namespace Checks.MarkedSurface

/-- In a positive basis over the integers no product of two members is the sum of two members
less a multiple `n • e`, `n ≥ 2`, of a member `e` different from the first of the two. -/
theorem mul_ne_of_isPositiveBasis {A : Type*} [Ring A] {B : Set A}
    (hB : Algebra.IsPositiveBasis ℤ fun b : B => (b : A)) {a b c d e : A} (ha : a ∈ B)
    (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (he : e ∈ B) (hce : c ≠ e) {n : ℤ} (hn : 2 ≤ n) :
    a * b ≠ c + d - n • e := by
  classical
  intro h
  obtain ⟨hli, -, hmul⟩ := hB
  obtain ⟨m, hm, hab⟩ := hmul ⟨a, ha⟩ ⟨b, hb⟩
  have hv : Finsupp.linearCombination ℤ (fun b : B => (b : A)) m =
      Finsupp.linearCombination ℤ (fun b : B => (b : A))
        (Finsupp.single ⟨c, hc⟩ 1 + Finsupp.single ⟨d, hd⟩ 1 - n • Finsupp.single ⟨e, he⟩ 1) := by
    rw [map_sub, map_add, map_zsmul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      one_smul, ← h]
    exact hab.symm
  have h0 := hm ⟨e, he⟩
  rw [hli hv] at h0
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Subtype.mk.injEq, if_true, if_neg hce, smul_eq_mul, mul_one] at h0
  split_ifs at h0 <;> linarith

/-! ### The product of the two diagonals -/

/-- The union of the diagonal and the antidiagonal is a curve diagram of the torus. -/
theorem isCurveDiagram_union_torusDiagonals :
    IsCurveDiagram (∅ : Set (Circle × Circle))
      ({q : Circle × Circle | q.2 = q.1} ∪ {q : Circle × Circle | q.2 = q.1⁻¹}) := by
  have hD : IsClosed {q : Circle × Circle | q.2 = q.1} := isClosed_eq continuous_snd continuous_fst
  have hA : IsClosed {q : Circle × Circle | q.2 = q.1⁻¹} :=
    isClosed_eq continuous_snd continuous_fst.inv
  refine ⟨(hD.union hA).isCompact, fun p hp _ => ?_, fun p _ hp => absurd hp (notMem_empty p),
    by simp⟩
  by_cases hpD : p.2 = p.1
  · by_cases hpA : p.2 = p.1⁻¹
    · obtain ⟨e, he, he0, h1, h2⟩ := transverse_torusDiagonals.1 p ⟨hpD, hpA⟩ (notMem_empty p)
      refine Or.inr ⟨e, he, he0, ?_⟩
      rw [union_inter_distrib_right, image_union, h1, h2, ← union_inter_distrib_right]
      congr 1
      ext z
      exact or_comm
    · refine Or.inl ((planarAt_torusDiagonal hpD).of_inter_eq hA.isOpen_compl hpA ?_)
      rw [union_inter_distrib_right, inter_compl_self, union_empty]
  · refine Or.inl ((planarAt_torusAntidiagonal (hp.resolve_left hpD)).of_inter_eq
      hD.isOpen_compl hpD ?_)
    rw [union_inter_distrib_right, inter_compl_self, empty_union]

/-- The loops that run twice around one of the two factors have the classes `z² - 2` and
`w² - 2`, where `z` and `w` are the classes of the loops that run once around. -/
theorem mk_torusDouble_eq :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 2 ∧
      SkeinAlgebra.mk (∅ : Set (Circle × Circle))
          (Homeomorph.prodComm Circle Circle '' torusDouble) =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} ^ 2 - 2 := by
  have h : SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDouble =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 2 := by
    rw [SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 torusDouble_isCurveDiagram
      isResolution_torusDouble, ← SkeinAlgebra.mk_torus_loop_sq,
      SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval
        (isResolution_torusDouble.isCurveDiagram_right torusDouble_isCurveDiagram)
        (isCurveDiagram_empty _) ⟨torusDoubleDisc, torusDoubleKink, isDisk_torusDoubleDisc,
          (empty_union _).symm, inter_empty _, inter_empty _, empty_inter _⟩,
      SkeinAlgebra.mk_empty]
    ring
  obtain ⟨φ, hφ, -⟩ := exists_algEquiv_image_bracelet (M := (∅ : Set (Circle × Circle)))
    (Homeomorph.prodComm Circle Circle) (image_empty _)
  refine ⟨h, ?_⟩
  rw [← hφ, h, map_sub, map_pow, hφ, image_prodComm_torus_loop, map_ofNat]

/-- The product of the diagonal and the antidiagonal of the torus is `z² + w² - 4`. -/
theorem mk_torusDiagonal_mul_mk_torusAntidiagonal_eq :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1} *
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = q.1⁻¹} =
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 +
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} ^ 2 - 4 := by
  have hK := isCurveDiagram_union_torusDiagonals
  rw [← SkeinAlgebra.mk_union_of_transverse isCurveDiagram_torusDiagonal
    isCurveDiagram_torusAntidiagonal hK transverse_torusDiagonals,
    SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 hK isResolution_torusDiagonals,
    mk_torusDouble_eq.1, mk_torusDouble_eq.2]
  ring

/-! ### The two bases -/

/-- The square of the class of the loop `Circle × {1}` is neither `1` nor `2`: its coefficient at
the empty diagram, in the basis of the irreducible diagrams, is zero. -/
theorem mk_torus_loop_sq_ne :
    SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 ≠ 1 ∧
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 1 ≠ 1 := by
  obtain ⟨G, -, h1, h0⟩ := SkeinAlgebra.exists_addMonoidHom_rat_torus
  constructor
  · intro h
    rw [h] at h0
    exact one_ne_zero (h1.symm.trans h0)
  · intro h
    rw [sub_eq_iff_eq_add.1 h, TensorProduct.add_tmul, map_add] at h0
    exact absurd ((congrArg₂ (· + ·) h1 h1).symm.trans h0) (by norm_num)

/-- On the torus the loops `Circle × {1}` and `{1} × Circle`, the diagonal and the antidiagonal
are integer laminations, each with every weight: they are images of the first under
homeomorphisms. -/
theorem isIntegerLamination_single_torus (n : ℕ) {C : Set (Circle × Circle)}
    (hC : C ∈ ({{q | q.2 = 1}, {q | q.1 = 1}, {q | q.2 = q.1}, {q | q.2 = q.1⁻¹}} :
      Set (Set (Circle × Circle)))) :
    IsIntegerLamination (∅ : Set (Circle × Circle)) (Finsupp.single C n) := by
  obtain ⟨f, rfl⟩ : ∃ f : Circle × Circle ≃ₜ Circle × Circle, f '' {q | q.2 = 1} = C := by
    rcases hC with rfl | rfl | rfl | rfl
    exacts [⟨Homeomorph.refl _, image_id _⟩, ⟨_, image_prodComm_torus_loop⟩,
      ⟨_, image_shearMulRight_torus_loop⟩, ⟨_, image_shearMulRight_symm_torus_loop⟩]
  have hsupp := Finsupp.support_single_subset
    (a := f '' {q : Circle × Circle | q.2 = 1}) (b := n)
  refine ⟨fun C hC => ?_, fun C hC C' hC' hne => ?_⟩
  · obtain rfl := Finset.mem_singleton.1 (hsupp hC)
    have hi := isIrreducible_torus_loop.image f
    have hc := isConnected_torus_loop.image f f.continuous.continuousOn
    rw [image_empty] at hi
    rw [sdiff_empty] at hc ⊢
    exact ⟨hi, hc⟩
  · exact absurd ((Finset.mem_singleton.1 (hsupp hC)).trans
      (Finset.mem_singleton.1 (hsupp hC')).symm) hne

/-- **The bangles of the torus are not positive** (Corollary 4.16 of the source). -/
theorem not_isPositiveBasis_bangle_torus :
    ¬ Algebra.IsPositiveBasis ℤ
      fun b : ↥(bangle (∅ : Set (Circle × Circle)) '' {μ | IsIntegerLamination ∅ μ}) =>
        (b : SkeinAlgebra (∅ : Set (Circle × Circle))) := by
  intro hB
  have hmem : ∀ (n : ℕ), ∀ C ∈ ({{q | q.2 = 1}, {q | q.1 = 1}, {q | q.2 = q.1},
      {q | q.2 = q.1⁻¹}} : Set (Set (Circle × Circle))),
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) C ^ n ∈
        bangle (∅ : Set (Circle × Circle)) '' {μ | IsIntegerLamination ∅ μ} := fun n C hC =>
    ⟨_, isIntegerLamination_single_torus n hC, Finsupp.prod_single_index (pow_zero _)⟩
  have h1 := hmem 0 _ (Or.inl rfl)
  have hD := hmem 1 {q | q.2 = q.1} (by simp)
  have hA := hmem 1 {q | q.2 = q.1⁻¹} (by simp)
  rw [pow_zero] at h1
  rw [pow_one] at hD hA
  refine mul_ne_of_isPositiveBasis hB hD hA (hmem 2 _ (Or.inl rfl))
    (hmem 2 _ (Or.inr (Or.inl rfl))) h1
    mk_torus_loop_sq_ne.1 (n := 4) (by norm_num) ?_
  rw [mk_torusDiagonal_mul_mk_torusAntidiagonal_eq]
  simp

/-- **The bands of the torus are not positive** (Corollary 4.16 of the source). -/
theorem not_isPositiveBasis_band_torus :
    ¬ Algebra.IsPositiveBasis ℤ
      fun b : ↥(band (∅ : Set (Circle × Circle)) '' {μ | IsIntegerLamination ∅ μ}) =>
        (b : SkeinAlgebra (∅ : Set (Circle × Circle))) := by
  intro hB
  have hmem : ∀ (n : ℕ), ∀ C ∈ ({{q | q.2 = 1}, {q | q.1 = 1}, {q | q.2 = q.1},
      {q | q.2 = q.1⁻¹}} : Set (Set (Circle × Circle))),
      Polynomial.aeval (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) C)
          (Polynomial.Chebyshev.S ℤ n) ∈
        band (∅ : Set (Circle × Circle)) '' {μ | IsIntegerLamination ∅ μ} := fun n C hC => by
    refine ⟨_, isIntegerLamination_single_torus n hC, ?_⟩
    rw [band, Finsupp.prod_single_index (by simp), if_pos (inter_empty _)]
  have h1 := hmem 0 _ (Or.inl rfl)
  have hD := hmem 1 {q | q.2 = q.1} (by simp)
  have hA := hmem 1 {q | q.2 = q.1⁻¹} (by simp)
  have hz := hmem 2 _ (Or.inl rfl)
  have hw := hmem 2 _ (Or.inr (Or.inl rfl))
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.Chebyshev.S_zero,
    Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_two, map_one, map_sub, map_pow,
    Polynomial.aeval_X] at hD hA hz hw h1
  refine mul_ne_of_isPositiveBasis hB hD hA hz hw h1 mk_torus_loop_sq_ne.2 (n := 2) le_rfl ?_
  rw [mk_torusDiagonal_mul_mk_torusAntidiagonal_eq, zsmul_eq_mul]
  push_cast
  ring

end Checks.MarkedSurface

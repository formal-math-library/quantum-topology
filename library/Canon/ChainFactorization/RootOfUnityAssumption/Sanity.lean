/-
Tests for the standing hypothesis at a root of unity and for the weights of the transparent objects:
GL_N and SL₂ satisfy it with the weights `ℓ Λ`, and so does GL_N × PGL₂; SL₃ at three, GSp₄, SO₄ and
the pairs in GL₂ × GL₂ with equal determinants fail it; for a degenerate form there are more such
weights.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Canon.QuantumGroup.GlDatum
import Canon.Lemmas.ChainFactorization.RootOfUnityProduct
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.ShortProofs.CharacterVariety.StandardBraiding
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for the root of unity hypothesis
-/

namespace ChainFactorization.RootOfUnityTests

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The order of an odd `ℓ` may be cancelled against `2`. -/
theorem dvd_two_mul_iff {ℓ : ℕ} (h : Odd ℓ) (a : ℤ) : (ℓ : ℤ) ∣ 2 * a ↔ (ℓ : ℤ) ∣ a :=
  ⟨fun h2 => IsCoprime.dvd_of_dvd_mul_left
    (Int.isCoprime_iff_nat_coprime.2 (by simpa using h.coprime_two_right)) h2,
    fun h2 => h2.mul_left 2⟩

/-- For odd `ℓ` and a root of `q` of order `ℓ`, the weights of the transparent objects are those
that `q^B` pairs to `1` with every weight. -/
theorem mem_mugerLattice_iff_bicharacter (hr : orderOf D.qRoot = orderOf q)
    (h : Odd (orderOf q)) (x : Λ) :
    x ∈ mugerLattice D ↔ ∀ y, D.bicharacter x y = 1 := by
  refine forall_congr' fun y => ?_
  rw [hr, dvd_two_mul_iff h, RibbonDatum.bicharacter, ← orderOf_dvd_iff_zpow_eq_one, hr]

/-- For every root of `q`, these are the weights whose double braiding with every weight is
trivial. -/
theorem mem_mugerLattice_iff_doubleBraiding (x : Λ) :
    x ∈ mugerLattice D ↔ ∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1 :=
  ShortProofs.mem_mugerLattice_iff_doubleBraiding x

/-- For a root of `q` with `ℓ`-th power one, `2 d B(x, y)` is to be divisible by the order `ℓ` of `q`,
as in the proof of Theorem 3.2. -/
theorem mem_mugerLattice_iff (hr : D.qRoot ^ orderOf q = 1) (x : Λ) :
    x ∈ mugerLattice D ↔ ∀ y : Λ, (orderOf q : ℤ) ∣ 2 * D.form x y :=
  ShortProofs.mem_mugerLattice_iff hr x

/-- For a root of `q` with `ℓ`-th power one, the multiples of `ℓ` are in the lattice. -/
theorem nsmul_mem_mugerLattice (hr : D.qRoot ^ orderOf q = 1) (z : Λ) :
    orderOf q • z ∈ mugerLattice D :=
  (mem_mugerLattice_iff hr _).2 fun y => by
    rw [map_nsmul, AddMonoidHom.smul_apply, nsmul_eq_mul]
    exact (dvd_mul_right _ _).mul_left 2

/-- For a root of order two the lattice has every weight, as `2 d B` is even. -/
theorem mugerLattice_eq_top_of_two (hq : orderOf D.qRoot = 2) : mugerLattice D = ⊤ :=
  eq_top_iff.2 fun x _ y => by rw [hq]; exact dvd_mul_right _ _

/-- The hypothesis alone secures data of the braiding with a root of `q` of `ℓ`-th power one for which
the weights of the transparent objects are those in `ℓ Λ`, as in the proof of Theorem 3.2. -/
theorem exists_choice (h : SatisfiesRootOfUnityAssumption G q) :
    ∃ D : RibbonDatum G ℂ q, D.qRoot ^ orderOf q = 1 ∧
      ∀ x : Λ, x ∈ mugerLattice D ↔ ∃ z : Λ, x = orderOf q • z :=
  let ⟨D, hD⟩ := ShortProofs.exists_isStandardBraiding h
  ⟨D, hD.qRoot_pow, hD.mem_mugerLattice_iff⟩

/-- The hypothesis contains the oddness of `ℓ`. -/
theorem odd_order (h : SatisfiesRootOfUnityAssumption G q) :
    1 < orderOf q ∧ Odd (orderOf q) ∧ ∀ i, (orderOf q).Coprime (G.cartan.d i) :=
  h.isFrobeniusOrder

/-- With a symmetrizer `3`, as in a factor `G₂`, the order is not divisible by three. -/
theorem not_three_dvd (h : SatisfiesRootOfUnityAssumption G q) {i : I} (hi : G.cartan.d i = 3) :
    ¬ 3 ∣ orderOf q := fun h3 => by
  have h1 := Nat.eq_one_of_dvd_coprimes (h.isFrobeniusOrder.coprime i) h3 (by rw [hi])
  omega

/-- The value `q = 1` is excluded. -/
theorem not_one : ¬ SatisfiesRootOfUnityAssumption G 1 := fun h => by
  have := h.isFrobeniusOrder.one_lt
  rw [orderOf_one] at this
  omega

/-- For a semisimple group the form is determined by the roots, so that for every root of `q` of
`ℓ`-th power one the weights of the transparent objects are those in `ℓ Λ` when `ℓ` is prime to the
Cartan determinant. -/
theorem mem_mugerLattice_iff_of_semisimple [DecidableEq I]
    (hG : G.IsFrobeniusOrder q) (hss : ∀ x : Λ, (∀ i, G.coroot i x = 0) → x = 0)
    (hdet : (orderOf q).Coprime G.cartan.cartan.det.natAbs) (hr : D.qRoot ^ orderOf q = 1) (x : Λ) :
    x ∈ mugerLattice D ↔ ∃ z : Λ, x = orderOf q • z := by
  refine ⟨fun hx => ?_, ?_⟩
  · set A := G.cartan.cartan with hA
    have hd := ShortProofs.isCoprime_denom hG hr
    have hc : ∀ i, (orderOf q : ℤ) ∣ G.coroot i x := fun i => by
      have h := (dvd_two_mul_iff hG.odd _).1 ((mem_mugerLattice_iff hr x).1 hx (G.root i))
      rw [D.form_root, ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, smul_eq_mul] at h
      exact (Int.isCoprime_iff_nat_coprime.2 (by simpa using hG.coprime i)).dvd_of_dvd_mul_left
        (hd.dvd_of_dvd_mul_left h)
    choose m hm using hc
    have hk : A.det • x = orderOf q • ∑ j, (A.adjugate.mulVec m) j • G.root j := by
      refine sub_eq_zero.1 (hss _ fun i => ?_)
      have h2 := congrFun (show A.mulVec (A.adjugate.mulVec m) = A.det • m by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]) i
      simp only [map_sub, map_zsmul, map_nsmul, map_sum, G.coroot_root, smul_eq_mul, nsmul_eq_mul,
        hm i, Pi.smul_apply] at h2 ⊢
      rw [← mul_left_comm, ← h2, sub_eq_zero]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_nat_coprime.2
      (show (orderOf q : ℤ).natAbs.Coprime A.det.natAbs by simpa using hdet)
    refine ⟨u • x + v • ∑ j, (A.adjugate.mulVec m) j • G.root j, ?_⟩
    rw [smul_add, smul_comm (orderOf q) v, ← hk, smul_smul v, ← natCast_zsmul, smul_smul,
      ← add_smul, mul_comm _ u, huv, one_smul]
  · rintro ⟨z, rfl⟩
    exact nsmul_mem_mugerLattice hr z

/-- The datum of `GL_N` is a product of one factor. -/
theorem isAllowedProduct_gl (N ℓ : ℕ) : IsAllowedProduct (ReductiveDatum.gl N) ℓ := by
  classical
  refine ⟨1, fun _ => 0, fun _ => ⊤, ?_, fun _ => Submodule.mem_top, fun _ t ht => ?_,
    fun _ => Or.inl ⟨N, (Pi.basisFun ℤ (Fin N)).map
      (LinearEquiv.ofTop (⊤ : Submodule ℤ (Fin N → ℤ)) rfl).symm,
      (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).symm, fun p => ?_⟩⟩
  · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩
  · exact absurd (Subsingleton.elim _ _) ht
  · refine ⟨?_, fun a => ?_⟩
    · simp [ReductiveDatum.gl]
    · simp [ReductiveDatum.gl, Pi.single_apply, eq_comm]

/-- `GL_N` satisfies the hypothesis at every root of unity of odd order above one, and for the form
`(e_a, e_b) = δ_ab` with the root `q` of `q` the weights of the transparent objects are those in
`ℓ Λ`. -/
theorem exists_gl (N : ℕ) (q : ℂˣ) (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    SatisfiesRootOfUnityAssumption (ReductiveDatum.gl N) q ∧
      ∃ D : RibbonDatum (ReductiveDatum.gl N) ℂ q, D.qRoot = q ∧
        ∀ x, x ∈ mugerLattice D ↔ ∃ z, x = orderOf q • z := by
  let B : (Fin N → ℤ) →+ (Fin N → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ a, x a * y a)
      (fun y y' => by simp [mul_add, Finset.sum_add_distrib]))
      (fun x x' => AddMonoidHom.ext fun y => by simp [add_mul, Finset.sum_add_distrib])
  have hd : ∀ i, (ReductiveDatum.gl N).cartan.d i = 1 := fun _ => rfl
  refine ⟨⟨⟨h1, h2, fun i => by rw [hd]; exact Nat.coprime_one_right _⟩, isAllowedProduct_gl N _⟩,
    { denom := 1, denom_ne_zero := one_ne_zero, form := B,
            form_symm := fun x y => by simp [B, mul_comm],
            form_root := fun x i => ?_,
            qRoot := q, qRoot_zpow := zpow_one q, parity := 0, parity_root := fun _ => rfl },
    rfl, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [ReductiveDatum.rootPairing, hd]
    simp [B, ReductiveDatum.gl, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  · have ha : ∀ a : Fin N, (orderOf q : ℤ) ∣ x a := fun a => by
      have h := hx (Pi.single a 1)
      exact (dvd_two_mul_iff h2 _).1 (by simpa [B, Pi.single_apply] using h)
    refine ⟨fun a => x a / orderOf q, funext fun a => ?_⟩
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact (Int.mul_ediv_cancel' (ha a)).symm
  · rintro ⟨z, rfl⟩
    exact nsmul_mem_mugerLattice (pow_orderOf_eq_one q) z

/-- `SL₂` satisfies the hypothesis at every root of unity of odd order above one, a simple factor
with Cartan determinant `2`, and for the form `x y / 2` with the root `q ^ ((ℓ + 1) / 2)` of `q` the
weights of the transparent objects are those in `ℓ Λ`. -/
theorem exists_sl2 (q : ℂˣ) (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    SatisfiesRootOfUnityAssumption ReductiveDatum.sl2 q ∧
      ∃ D : RibbonDatum ReductiveDatum.sl2 ℂ q, D.qRoot ^ orderOf q = 1 ∧
        ∀ x, x ∈ mugerLattice D ↔ ∃ z, x = orderOf q • z := by
  classical
  obtain ⟨m, hm⟩ := h2
  have hF : ReductiveDatum.sl2.IsFrobeniusOrder q := ⟨h1, ⟨m, hm⟩, fun i => by
    fin_cases i
    exact Nat.coprime_one_right _⟩
  refine ⟨⟨hF, ?_⟩, ?_⟩
  · refine ⟨1, fun _ => 0, fun _ => ⊤, ?_, fun _ => Submodule.mem_top, fun _ t ht => ?_,
      fun _ => Or.inr ⟨⟨0, Subsingleton.elim _ _⟩, fun A hA hne hAne => ?_, fun x _ hx => ?_,
        fun T _ hT => ?_⟩⟩
    · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩
    · exact absurd (Subsingleton.elim _ _) ht
    · refine absurd (Set.eq_of_subset_of_subset hA fun i _ => ?_) hAne
      obtain ⟨j, hj⟩ := hne
      rwa [Subsingleton.elim i j]
    · exact hx 0 (Subsingleton.elim _ _)
    · obtain rfl : T = Finset.univ := Finset.eq_univ_of_forall fun i => by
        rw [← Finset.mem_coe, hT]; exact Subsingleton.elim _ _
      rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, Finset.mem_univ 0⟩]
      exact Nat.coprime_two_right.2 ⟨m, hm⟩
  · have hs : (q ^ (m + 1)) ^ (2 : ℕ) = q := by
      rw [← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 by ring, pow_succ, ← hm,
        pow_orderOf_eq_one, one_mul]
    have hr : (q ^ (m + 1)) ^ orderOf q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    revert hF hs hr
    generalize q ^ (m + 1) = r
    rintro hF rfl hr
    refine ⟨LusztigRep.sl2RibbonDatum ℂ r, hr, mem_mugerLattice_iff_of_semisimple hF
      (fun x hx => hx 0) ?_ hr⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ 0]
    exact Nat.coprime_two_right.2 ⟨m, hm⟩

/-- `GL_N × PGL₂` satisfies the hypothesis at every root of unity of odd order above one, also when
the Cartan determinant `N` of the first factor is not prime to the order: the condition on the
determinant is for the simple factor alone, and `PGL₂` is not simply connected. -/
theorem gl_prod_pgl2 (N : ℕ) (q : ℂˣ) (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    SatisfiesRootOfUnityAssumption ((ReductiveDatum.gl N).prod ReductiveDatum.pgl2) q :=
  (exists_gl N q h1 h2).1.prod (satisfiesRootOfUnityAssumption_pgl2 h1 h2)

/-- A semisimple datum with connected diagram that is an allowed product has Cartan determinant
prime to `ℓ`. -/
theorem coprime_det_of_connected [DecidableEq I] [Nonempty I] {ℓ : ℕ} (h : IsAllowedProduct G ℓ)
    (hconn : ∀ A : Set I, A.Nonempty → A ≠ Set.univ →
      ∃ i ∈ A, ∃ j ∉ A, G.cartan.cartan i j ≠ 0)
    (hss : ∀ x : Λ, (∀ i, G.coroot i x = 0) → x = 0) :
    ℓ.Coprime G.cartan.cartan.det.natAbs := by
  obtain ⟨m, c, P, -, hr, hc, hf⟩ := h
  set t := c (Classical.arbitrary I)
  have hall : ∀ i, c i = t := by
    by_contra hne
    obtain ⟨i, hi, j, hj, hij⟩ := hconn {i | c i = t} ⟨_, rfl⟩ fun e =>
      hne fun i => (Set.ext_iff.1 e i).2 trivial
    refine hij ?_
    rw [← G.coroot_root]
    exact hc i (c j) (fun e => hj (e.trans hi)) _ (hr j)
  rcases hf t with ⟨n, ε, e, he⟩ | ⟨-, -, -, hdet⟩
  · exfalso
    let p : Fin (n - 1) := e.symm ⟨Classical.arbitrary I, rfl⟩
    have hz : ∀ i, G.coroot i (∑ a, (ε a : Λ)) = 0 := fun i => by
      obtain ⟨p', hp'⟩ := e.surjective ⟨i, hall i⟩
      have h' := fun a => (he p').2 a
      rw [hp'] at h'
      simp [map_sum, h', Finset.sum_sub_distrib]
    have h0 : ∑ a, ε a = (0 : P t) := Subtype.ext (by
      rw [Submodule.coe_sum]
      exact hss _ hz)
    have h1 : ε.repr (∑ a, ε a) ⟨p, by omega⟩ = 1 := by
      simp [map_sum, Finsupp.single_apply]
    rw [h0] at h1
    simp at h1
  · have h := hdet Finset.univ (by ext i; simp [hall i])
    have he : (G.cartan.cartan.submatrix (fun i => (i : I) : ↥(Finset.univ : Finset I) → I)
        (fun i => (i : I) : ↥(Finset.univ : Finset I) → I)).det = G.cartan.cartan.det :=
      Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) _
    rwa [he] at h

/-- A simple group satisfies the hypothesis exactly when the order of `q` is odd, above `1`, prime to
the symmetrizers and prime to the Cartan determinant. -/
theorem iff_of_connected [DecidableEq I] [Nonempty I]
    (hconn : ∀ A : Set I, A.Nonempty → A ≠ Set.univ →
      ∃ i ∈ A, ∃ j ∉ A, G.cartan.cartan i j ≠ 0)
    (hss : ∀ x : Λ, (∀ i, G.coroot i x = 0) → x = 0) :
    SatisfiesRootOfUnityAssumption G q ↔
      G.IsFrobeniusOrder q ∧ (orderOf q).Coprime G.cartan.cartan.det.natAbs := by
  refine ⟨fun h => ⟨h.isFrobeniusOrder, coprime_det_of_connected h.isAllowedProduct hconn hss⟩,
    fun h => ⟨h.1, 1, fun _ => 0, fun _ => ⊤, ?_, fun _ => Submodule.mem_top,
      fun _ t ht => absurd (Subsingleton.elim _ _) ht, fun t => Or.inr
        ⟨⟨Classical.arbitrary I, Subsingleton.elim _ _⟩, fun A _ hA hA' => ?_,
          fun x _ hx => hss x fun i => hx i (Subsingleton.elim _ _), fun T _ hT => ?_⟩⟩⟩
  · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := hconn A hA fun e =>
      hA' (e.trans (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _).symm)
    exact ⟨i, hi, j, ⟨Subsingleton.elim _ _, hj⟩, hij⟩
  · obtain rfl : T = Finset.univ := Finset.eq_univ_of_forall fun i => by
      rw [← Finset.mem_coe, hT]; exact Subsingleton.elim _ _
    convert h.2 using 2
    convert Matrix.det_submatrix_equiv_self
      (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := I))) G.cartan.cartan <;> rfl

/-- For the form `0` of a torus every weight is one of a transparent object, whatever the root of
unity. -/
theorem mugerLattice_eq_top_of_zero_form
    (D : RibbonDatum (ReductiveDatum.torus ℤ) ℂ q) (hD : D.form = 0) : mugerLattice D = ⊤ :=
  eq_top_iff.2 fun x _ y => by simp [hD]

/-- `SL₃` fails the hypothesis at the order three. -/
theorem not_sl3_three (hq : orderOf q = 3) :
    ¬ SatisfiesRootOfUnityAssumption ReductiveDatum.sl3 q := by
  classical
  intro h
  have h3 := coprime_det_of_connected h.isAllowedProduct ?_ ?_
  · rw [hq] at h3
    revert h3
    decide
  · intro A hne hA
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
      by_contra h'
      exact hA (Set.eq_univ_of_forall fun j => not_not.1 fun hj => h' ⟨j, hj⟩)
    refine ⟨i, hi, j, hj, ?_⟩
    revert i j
    intro i _ j _
    fin_cases i <;> fin_cases j <;> decide
  · intro x hx
    funext i
    exact hx i

/-- `GSp₄` fails the hypothesis at every root of unity: it is no product of a simple group and a
torus, as `2` divides the index of the roots and the central weights. -/
theorem not_gsp4 (G : ReductiveDatum (Fin 2) (Fin 3 → ℤ)) (q : ℂˣ)
    (hroot : G.root = ![![0, 1, -1], ![-1, 0, 2]]) (hc0 : ∀ x, G.coroot 0 x = x 1 - x 2)
    (hc1 : ∀ x, G.coroot 1 x = x 2) : ¬ SatisfiesRootOfUnityAssumption G q := by
  intro h
  have hr1 : G.root 1 = ![-1, 0, 2] := congrFun hroot 1
  obtain ⟨m, c, P, hP, hr, hc, hf⟩ := h.isAllowedProduct
  have ha : G.coroot 0 (G.root 1) = -2 := by
    rw [hc0, hr1]
    rfl
  have he : c 1 = c 0 := by
    by_contra hne
    have h1 := hc 0 _ hne _ (hr 1)
    omega
  -- every weight differs from one in the summand of the roots by a central one
  have key : ∀ y ∈ ⨆ t, P t, ∃ x ∈ P (c 0), x 1 = y 1 ∧ x 2 = y 2 := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem t x hx =>
      by_cases ht : t = c 0
      · exact ⟨x, ht ▸ hx, rfl, rfl⟩
      · have h0 := hc 0 t ht x hx
        have h1 := hc 1 t (fun e => ht (e.trans he)) x hx
        rw [hc0] at h0
        rw [hc1] at h1
        exact ⟨0, zero_mem _, by rw [Pi.zero_apply]; omega, h1.symm⟩
    | zero => exact ⟨0, zero_mem _, rfl, rfl⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨x, hx, h1, h2⟩ := hy
      obtain ⟨x', hx', h1', h2'⟩ := hy'
      exact ⟨x + x', add_mem hx hx', by simp [h1, h1'], by simp [h2, h2']⟩
  rcases hf (c 0) with ⟨n, ε, e, hε⟩ | ⟨-, -, hss, -⟩
  · obtain ⟨p, hp⟩ := e.surjective ⟨0, rfl⟩
    obtain ⟨p', hp'⟩ := e.surjective ⟨1, he⟩
    have h1 := (hε p).2
    have h2 := (hε p').1
    rw [hp] at h1
    rw [hp'] at h2
    have h3 := ha
    rw [h2, map_sub, h1, h1] at h3
    have hpp : p ≠ p' := fun e' => by
      have := hp.symm.trans ((congrArg e e').trans hp')
      simp at this
    have h4 : (p : ℕ) ≠ p' := fun e' => hpp (Fin.ext e')
    simp only [Fin.mk.injEq] at h3
    split_ifs at h3 <;> omega
  · obtain ⟨x, hx, h1, h2⟩ := key ![0, 0, 1] (hP.submodule_iSup_eq_top ▸ Submodule.mem_top)
    have e1 : (2 • x - G.root 1) 1 = 0 := by rw [Pi.sub_apply, Pi.smul_apply, h1, hr1]; rfl
    have e2 : (2 • x - G.root 1) 2 = 0 := by rw [Pi.sub_apply, Pi.smul_apply, h2, hr1]; rfl
    have h3 : 2 • x - G.root 1 = 0 := by
      refine hss _ (sub_mem (nsmul_mem hx 2) (he ▸ hr 1)) fun i _ => ?_
      fin_cases i
      exacts [(hc0 _).trans (by rw [e1, e2, sub_zero]), (hc1 _).trans e2]
    have h4 := congrFun h3 0
    rw [hr1] at h4
    simp at h4
    omega

/-- `SO₄` is not a product of the allowed kinds and fails the hypothesis at every root of
unity. -/
theorem not_so4 :
    ∀ (G : ReductiveDatum (Fin 2) (Fin 2 → ℤ)) (q : ℂˣ),
      G.root 0 = ![1, 1] → G.root 1 = ![1, -1] →
      (∀ x, G.coroot 0 x = x 0 + x 1) → (∀ x, G.coroot 1 x = x 0 - x 1) →
      ¬ SatisfiesRootOfUnityAssumption G q := by
  intro G q hr0 hr1 hc0 hc1 h
  obtain ⟨m, c, P, hP, hr, hc, hf⟩ := h.isAllowedProduct
  have ha : G.cartan.cartan 0 1 = 0 := by
    rw [← G.coroot_root, hc0, hr1]
    rfl
  have hne : c 0 ≠ c 1 := by
    intro e
    rcases hf (c 0) with ⟨n, ε, f, -⟩ | ⟨-, hconn, -, -⟩
    · have hn := Fintype.card_congr f
      have hcard : Fintype.card {i : Fin 2 | c i = c 0} = 2 := by
        rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => ?_)]
        · rfl
        · fin_cases i
          exacts [rfl, e.symm]
      have h3 := ((ε.linearIndependent).map' (P (c 0)).subtype (P (c 0)).ker_subtype
        ).fintype_card_le_finrank
      rw [Fintype.card_fin] at hn h3
      rw [Module.finrank_pi, Fintype.card_fin] at h3
      omega
    · have h01 : ({0} : Set (Fin 2)) ≠ {i | c i = c 0} := fun h' =>
        absurd ((Set.ext_iff.1 h' 1).2 e.symm) (by simp)
      obtain ⟨i, hi, j, ⟨-, hj⟩, hij⟩ := hconn {0} (by simp) (by simp) h01
      fin_cases j
      · exact hj rfl
      · exact hij (by rw [Set.mem_singleton_iff.1 hi]; exact ha)
  have heven : ∀ t, ∀ x ∈ P t, Even (x 0 + x 1) := by
    intro t x hx
    by_cases ht : t = c 0
    · have h' := hc 1 t (fun e => hne (ht.symm.trans e)) x hx
      rw [hc1] at h'
      exact ⟨x 0, by omega⟩
    · have h' := hc 0 t ht x hx
      rw [hc0] at h'
      exact ⟨0, by omega⟩
  have hmem : (![1, 0] : Fin 2 → ℤ) ∈ ⨆ t, P t :=
    hP.submodule_iSup_eq_top ▸ Submodule.mem_top
  have key : ∀ y ∈ ⨆ t, P t, Even (y 0 + y 1) := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem t x hx => exact heven t x hx
    | zero => simp
    | add x y _ _ hx hy =>
      simpa [Pi.add_apply, add_add_add_comm] using hx.add hy
  simpa using key _ hmem

/-- The pairs of matrices in `GL₂` with the same determinant are no product of the allowed kinds:
this group fails the hypothesis at every root of unity. -/
theorem not_gl2_det (G : ReductiveDatum (Fin 2) (Fin 3 → ℤ)) (q : ℂˣ)
    (hr0 : G.root 0 = ![1, -1, 0]) (hr1 : G.root 1 = ![-1, -1, 2])
    (hc0 : ∀ x, G.coroot 0 x = x 0 - x 1) (hc1 : ∀ x, G.coroot 1 x = x 2) :
    ¬ SatisfiesRootOfUnityAssumption G q := by
  intro h
  obtain ⟨m, c, P, hP, hr, hc, hf⟩ := h.isAllowedProduct
  have ha : G.coroot 0 (G.root 1) = 0 := by rw [hc0, hr1]; rfl
  -- every weight has the value of the coroot `i` of its component in the summand of the root `i`
  have key (i : Fin 2) (y : Fin 3 → ℤ) : ∃ x ∈ P (c i), G.coroot i x = G.coroot i y := by
    have hy : y ∈ ⨆ t, P t := hP.submodule_iSup_eq_top ▸ Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | mem t x hx =>
      by_cases ht : t = c i
      · exact ⟨x, ht ▸ hx, rfl⟩
      · exact ⟨0, zero_mem _, by rw [map_zero, hc i t ht x hx]⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨x, hx, h1⟩ := hy
      obtain ⟨x', hx', h1'⟩ := hy'
      exact ⟨x + x', add_mem hx hx', by rw [map_add, map_add, h1, h1']⟩
  have hne : c 0 ≠ c 1 := by
    intro e
    rcases hf (c 0) with ⟨n, ε, f, hε⟩ | ⟨-, hconn, -, -⟩
    · obtain ⟨p, hp⟩ := f.surjective ⟨0, rfl⟩
      obtain ⟨p', hp'⟩ := f.surjective ⟨1, e.symm⟩
      have h1 := (hε p).2
      have h2 := (hε p').1
      have hn : n - 1 = 2 := by
        have := Fintype.card_congr f
        rw [Fintype.card_fin, Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => ?_)] at this
        · exact this
        · fin_cases i
          exacts [rfl, e.symm]
      rw [hp] at h1
      rw [hp'] at h2
      have h3 := ha
      rw [h2, map_sub, h1, h1] at h3
      have hpp : (p : ℕ) ≠ p' := fun e' => by
        have := hp.symm.trans ((congrArg f (Fin.ext e')).trans hp')
        simp at this
      simp only [Fin.mk.injEq] at h3
      split_ifs at h3 <;> omega
    · have h01 : ({0} : Set (Fin 2)) ≠ {i | c i = c 0} := fun h' =>
        absurd ((Set.ext_iff.1 h' 1).2 e.symm) (by simp)
      obtain ⟨i, hi, j, ⟨-, hj⟩, hij⟩ := hconn {0} (by simp) (by simp) h01
      fin_cases j
      · exact hj rfl
      · rw [Set.mem_singleton_iff.1 hi, ← G.coroot_root] at hij
        exact hij ha
  obtain ⟨x, hx, hx0⟩ := key 0 ![1, 0, 0]
  obtain ⟨y, hy, hy1⟩ := key 1 ![0, 0, 1]
  have hx1 := hc 1 _ hne _ hx
  have hy0 := hc 0 _ hne.symm _ hy
  rw [hc0, hc0] at hx0
  rw [hc1] at hx1
  rw [hc0] at hy0
  rw [hc1, hc1] at hy1
  -- the central weights `2 x - α₀` and `2 y - α₁` are odd multiples of the same weight
  have ex : 2 • x - G.root 0 = (2 * x 1 + 1) • ![1, 1, 0] := by
    rw [hr0]
    ext a
    fin_cases a <;> simp at hx0 ⊢ <;> omega
  have ey : 2 • y - G.root 1 = (2 * y 1 + 1) • ![1, 1, 0] := by
    rw [hr1]
    ext a
    fin_cases a <;> simp at hy1 ⊢ <;> omega
  have h0 := Submodule.disjoint_def.1 (hP.submodule_iSupIndep.pairwiseDisjoint hne) _
    (Submodule.smul_mem _ (2 * y 1 + 1) (ex ▸ sub_mem (nsmul_mem hx 2) (hr 0)))
    (smul_comm (2 * x 1 + 1) (2 * y 1 + 1) (![1, 1, 0] : Fin 3 → ℤ) ▸
      Submodule.smul_mem _ _ (ey ▸ sub_mem (nsmul_mem hy 2) (hr 1)))
  have h1 := congrFun h0 0
  simp at h1
  omega

end ChainFactorization.RootOfUnityTests

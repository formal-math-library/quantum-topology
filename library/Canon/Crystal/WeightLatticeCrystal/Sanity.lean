import Canon.Crystal.WeightLatticeCrystal
import Canon.Crystal.CrystalBasis.Sanity
import Canon.Crystal.HighestWeight
import Canon.Lemmas.Crystal.TorusCrystal
import Canon.Lemmas.Crystal.TorusIntegrable
import Canon.Lemmas.Crystal.TorusKashiwara
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.Crystal.TorusPlaneWeights
import Canon.Lemmas.Crystal.TwoStrings
import Canon.Lemmas.Crystal.WeightLatticeExamples

/-!
# Tests for crystal bases over the quantum group of a weight lattice

* The links with the notions for an arbitrary lattice datum.
* The example of the sources: `(L(lam), B(lam))` on `V(lam)`, and the values of `ẽ_i` and `f̃_i`
  at the highest weight vector.
* On every integrable module, the string decomposition, and the values of the source on the
  vectors `F_i^(m) u`.
* The values along the string of the highest weight vector: `ẽ_i` undoes `f̃_i`, and
  `f̃_i ^ 2` gives the divided power `F_i^(2)`.
* On every integrable module, the description of the operators from the lowest vectors and the
  shift of the weights by `α_i`.  These apply to `V(lam)`, which is integrable for this torus.
* The conditions on `(L(lam), B(lam))`, and pairs that break one of them: the empty set of classes,
  `B(lam) ∪ -B(lam)`, the whole space as lattice, and on `V(lam) × V(mu)` two members `b'` with
  one `ẽ_i b'`; `B(lam)` with one sign changed; on a plane with two weights, classes that mix
  the weights.
* The zero lattice is no crystal basis, and for `𝔰𝔩₂` and `lam = 1` the operator `f̃` does not
  kill the highest weight vector.
-/

namespace QuantumGroup

namespace WeightLatticeCrystalSanity

open scoped Pointwise

open IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

section Links

variable (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) M]

/-- The crystal bases are those of the general notion at the data of the torus `q ^ h`. -/
theorem isCrystalBasis_iff [Module ℚ M] (L : Submodule Crystal.regularAtZero M)
    (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) :
    W.IsCrystalBasis M L B ↔ IsCrystalBasis W.torusDatum M L B :=
  Iff.rfl

/-- The operators are those of the general notion at the data of the torus `q ^ h`. -/
theorem kashiwara_eq (i : I) :
    W.kashiwaraF M i =
        Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i ∧
      W.kashiwaraE M i =
        Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i :=
  ⟨rfl, rfl⟩

/-- The values of the source on every integrable module: for `u` with `E_i u = 0` and
`t_i u = q_i ^ l u`, and `m ≤ l`, `f̃_i (F_i^(m) u) = F_i^(m+1) u` and
`ẽ_i (F_i^(m) u) = F_i^(m-1) u`. -/
theorem kashiwara_string (i : I)
    (hM : IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M)
    (hnE : ∀ v : M, ∃ N : ℕ,
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0)
    (hnF : ∀ v : M, ∃ N : ℕ,
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0)
    {m l : ℕ} (hml : m ≤ l) {u : M}
    (hE : Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
      u = 0)
    (hK : Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (W.torusDatum.root i) • u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ l • u) :
    W.kashiwaraF M i
        (Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i m u) =
        Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i
          (m + 1) u ∧
      W.kashiwaraE M i
        (Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i m u) =
        Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i
          (m - 1) u :=
  ⟨Uq.kashiwaraF_dividedF i (Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i)
      hM hnE hnF hml hE hK,
    Uq.kashiwaraE_dividedF i (Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i)
      hM hnE hnF hml hE hK⟩

/-- On every integrable module each vector is in exactly one way a sum of the `F_i^(m) u_m`, with
`u_m` a head of strings of length at least `m`, so the values on these vectors determine `f̃_i`
and `ẽ_i`. -/
theorem string_decomposition (i : I)
    (hM : IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M)
    (hnE : ∀ v : M, ∃ N : ℕ,
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0)
    (hnF : ∀ v : M, ∃ N : ℕ,
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0) :
    Function.Bijective
        (Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i 0) ∧
      W.kashiwaraF M i ∘ₗ
          Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i 0 =
        Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i 1 ∧
      W.kashiwaraE M i ∘ₗ
          Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i 0 =
        Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i (-1) :=
  have hq := Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i
  ⟨Uq.stringSum_bijective i hq hM hnE hnF,
    Crystal.stringShift_comp_stringSum _ _ _ (Uq.stringSum_bijective i hq hM hnE hnF) 1,
    Crystal.stringShift_comp_stringSum _ _ _ (Uq.stringSum_bijective i hq hM hnE hnF) (-1)⟩

/-- The description from the lowest vectors, which exchanges the parts of `E_i` and `F_i`: on an
integrable module, for a weight vector `w` killed by `F_i`, `ẽ_i (E_i^(n) w) = E_i^(n+1) w`, and
`f̃_i (E_i^(n) w) = E_i^(n-1) w` when `E_i^(n) w` is not zero. -/
theorem kashiwara_lowest (i : I)
    (hM : IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M)
    (hnE : ∀ v : M, ∃ N : ℕ,
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0)
    (hnF : ∀ v : M, ∃ N : ℕ,
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0)
    {wt : (P →+ ℤ) →+ ℤ} {w : M}
    (hw : w ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M wt)
    (hF : Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
      w = 0) (n : ℕ) :
    W.kashiwaraE M i (Crystal.dividedPowerInt
          ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
          (Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M
            (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum i)) n w) =
        Crystal.dividedPowerInt ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
          (Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M
            (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum i)) (n + 1) w ∧
      (Crystal.dividedPowerInt ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
          (Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M
            (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum i)) n w ≠ 0 →
        W.kashiwaraF M i (Crystal.dividedPowerInt
            ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
            (Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M
              (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum i)) n w) =
          Crystal.dividedPowerInt ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
            (Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M
              (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum i)) (n - 1) w) :=
  ⟨Uq.kashiwaraE_dividedPowerInt_E_of_mem_weightSpace mk0_X_zpow_ne_one i hM hnE hnF hw hF n,
    Uq.kashiwaraF_dividedPowerInt_E_of_mem_weightSpace mk0_X_zpow_ne_one i hM hnE hnF hw hF n⟩

/-- On an integrable module `f̃_i` lowers the weight of the torus `q ^ h` by `α_i` and `ẽ_i`
raises it by `α_i`. -/
theorem kashiwara_weight (i : I)
    (hM : IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M)
    (hnE : ∀ v : M, ∃ N : ℕ,
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0)
    (hnF : ∀ v : M, ∃ N : ℕ,
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
        v = 0)
    {wt : (P →+ ℤ) →+ ℤ} {x : M}
    (hx : x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M wt) :
    W.kashiwaraF M i x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        W.torusDatum M (wt - AddMonoidHom.eval (W.root i)) ∧
      W.kashiwaraE M i x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        W.torusDatum M (wt + AddMonoidHom.eval (W.root i)) :=
  ⟨Uq.kashiwaraF_mem_weightSpace i (Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i)
      hM hnE hnF hx,
    Uq.kashiwaraE_mem_weightSpace i (Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i)
      hM hnE hnF hx⟩

end Links

variable (lam : P) (hlam : W.IsDominant lam)

/-- `(L(lam), B(lam))` is a crystal basis of `V(lam)`. -/
theorem isCrystalBasis_integrableModule :
    W.IsCrystalBasis (IntegrableModule W lam hlam) (crystalLattice W lam hlam)
      (crystal W lam hlam) :=
  CrystalBasisSanity.isCrystalBasis_integrableModule_torus W lam hlam

/-- `V(lam)` is integrable for the torus `q ^ h`, so the results on integrable modules hold for
it: it is of type one, and every `E_i`, `F_i` is locally nilpotent on it. -/
theorem integrableModule_isIntegrable (i : I) :
    IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) ∧
      (∀ v : IntegrableModule W lam hlam, ∃ N : ℕ,
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^
          N • v = 0) ∧
      ∀ v : IntegrableModule W lam hlam, ∃ N : ℕ,
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^
          N • v = 0 :=
  ⟨isTypeOne_torus W lam hlam, exists_torus_E_pow_smul_eq_zero W lam hlam i,
    exists_torus_F_pow_smul_eq_zero W lam hlam i⟩

/-- `ẽ_i` and `f̃_i` of this quantum group preserve `L(lam)` and map the classes of `B(lam)` into
`B(lam) ∪ {0}`. -/
theorem kashiwara_stable (i : I) (x : crystalLattice W lam hlam) :
    ∃ (hE : W.kashiwaraE (IntegrableModule W lam hlam) i x ∈ crystalLattice W lam hlam)
      (hF : W.kashiwaraF (IntegrableModule W lam hlam) i x ∈ crystalLattice W lam hlam),
      Submodule.Quotient.mk x ∈ crystal W lam hlam →
        Submodule.Quotient.mk (⟨_, hE⟩ : crystalLattice W lam hlam) ∈
            insert 0 (crystal W lam hlam) ∧
          Submodule.Quotient.mk (⟨_, hF⟩ : crystalLattice W lam hlam) ∈
            insert 0 (crystal W lam hlam) := by
  have h := CrystalBasisSanity.isCrystalBasis_integrableModule_torus W lam hlam
  exact ⟨h.stable_e i x x.2, h.stable_f i x x.2, fun hx =>
    ⟨(h.e_basis i x hx).symm, (h.f_basis i x hx).symm⟩⟩

/-- `L(lam)` with no class at all is no crystal basis: `B` spans `L / q L`, and the class of
`u_lam` is not zero. -/
theorem not_isCrystalBasis_empty :
    ¬ W.IsCrystalBasis (IntegrableModule W lam hlam) (crystalLattice W lam hlam) ∅ := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : crystalLattice W lam hlam,
      (x : IntegrableModule W lam hlam) = vector W lam hlam :=
    crystal_induction W lam hlam
      (motive := fun L _ => ∃ x : L, (x : IntegrableModule W lam hlam) = vector W lam hlam)
      ⟨⟨_, RootForm.vector_mem_crystalLattice C (labels W lam)⟩, rfl⟩
  have h1 : Submodule.Quotient.mk x ∈ Submodule.span ℚ (∅ : Set (↥(crystalLattice W lam hlam) ⧸
      Submodule.comap (crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam))) := by
    rw [h.basis_span]
    exact Submodule.mem_top
  rw [Submodule.span_empty, Submodule.mem_bot] at h1
  exact CrystalBasisSanity.zero_not_mem
    (CrystalBasisSanity.isCrystalBasis_integrableModule_torus W lam hlam)
    (h1 ▸ CrystalBasisSanity.mk_vector_mem_crystal W lam hlam x hx)

/-- `L(lam)` with `B(lam) ∪ -B(lam)` is no crystal basis: the members of `B` are linearly
independent. -/
theorem not_isCrystalBasis_union_neg :
    ¬ W.IsCrystalBasis (IntegrableModule W lam hlam) (crystalLattice W lam hlam)
      (crystal W lam hlam ∪ -crystal W lam hlam) := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : crystalLattice W lam hlam,
      (x : IntegrableModule W lam hlam) = vector W lam hlam :=
    crystal_induction W lam hlam
      (motive := fun L _ => ∃ x : L, (x : IntegrableModule W lam hlam) = vector W lam hlam)
      ⟨⟨_, RootForm.vector_mem_crystalLattice C (labels W lam)⟩, rfl⟩
  exact CrystalBasisSanity.neg_not_mem h (Submodule.Quotient.mk x)
    (Or.inl (CrystalBasisSanity.mk_vector_mem_crystal W lam hlam x hx))
    (Or.inr (Set.mem_neg.mpr (by
      rw [neg_neg]
      exact CrystalBasisSanity.mk_vector_mem_crystal W lam hlam x hx)))

/-- The whole space with no class is no crystal basis, although `M / q M` is zero: `L` is the
`A₀`-span of a basis of `M`, and `q⁻¹` is not in `A₀`. -/
theorem not_isCrystalBasis_top :
    ¬ W.IsCrystalBasis (IntegrableModule W lam hlam)
      (⊤ : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam)) ∅ := by
  intro h
  obtain ⟨S, hli, hsp, hS⟩ := h.lattice
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe]; exact le_of_eq hsp.symm)
  obtain ⟨s, hs⟩ : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Submodule.span_empty] at hsp
    have hv : vector W lam hlam ∈ (⊥ : Submodule (RatFunc ℚ) (IntegrableModule W lam hlam)) := by
      rw [hsp]
      trivial
    exact IntegrableModule.vector_ne_zero C (labels W lam)
      ((Submodule.mem_bot (RatFunc ℚ)).mp hv)
  have hcoord : ∀ y ∈ Submodule.span Crystal.regularAtZero S,
      b.repr y ⟨s, hs⟩ ∈ Crystal.regularAtZero := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      have e : b ⟨y, hy⟩ = y := Module.Basis.mk_apply _ _ _
      classical
      rw [← e, b.repr_self, Finsupp.single_apply]
      split
      · exact one_mem _
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, Finsupp.add_apply]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [← algebraMap_smul (RatFunc ℚ) a y, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem a.2 hy
  have h1 := hcoord ((RatFunc.X : RatFunc ℚ)⁻¹ • b ⟨s, hs⟩) (hS ▸ Submodule.mem_top)
  rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at h1
  exact Crystal.inv_X_not_mem_regularAtZero h1

/-- The zero lattice with the empty set is no crystal basis of `V(lam)`. -/
theorem not_isCrystalBasis_bot :
    ¬ W.IsCrystalBasis (IntegrableModule W lam hlam)
      (⊥ : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam)) ∅ := by
  intro h
  have hb : (⊥ : Submodule (RatFunc ℚ) (IntegrableModule W lam hlam)) = ⊤ := by
    simpa using CrystalBasisSanity.span_lattice_eq_top h
  have hv : vector W lam hlam ∈ (⊥ : Submodule (RatFunc ℚ) (IntegrableModule W lam hlam)) := by
    rw [hb]
    trivial
  exact IntegrableModule.vector_ne_zero C (labels W lam) ((Submodule.mem_bot (RatFunc ℚ)).mp hv)

/-- `f̃_i u_lam = θ_i u_lam` and `ẽ_i u_lam = 0`. -/
theorem kashiwara_vector (i : I) :
    W.kashiwaraF (IntegrableModule W lam hlam) i (vector W lam hlam) =
        LusztigAlgebraB.theta C i • vector W lam hlam ∧
      W.kashiwaraE (IntegrableModule W lam hlam) i (vector W lam hlam) = 0 :=
  ⟨(LinearMap.congr_fun (congrFun (kashiwaraF_eq W lam hlam) i) (vector W lam hlam)).trans
      (RootForm.kashiwaraF_vector C (labels W lam) i),
    (LinearMap.congr_fun (congrFun (kashiwaraE_eq W lam hlam) i) (vector W lam hlam)).trans
      (RootForm.kashiwaraE_vector C (labels W lam) i)⟩

/-- Along the string of `u_lam`, `ẽ_i (f̃_i ^ (k + 1) u_lam) = f̃_i ^ k u_lam` for
`k < ⟨h_i, lam⟩`; so `ẽ_i` is not zero and is not the generator `E_i`. -/
theorem kashiwaraE_kashiwaraF_pow_vector (i : I) (k : ℕ) (hk : (k : ℤ) < W.coroot i lam) :
    W.kashiwaraE (IntegrableModule W lam hlam) i
        ((W.kashiwaraF (IntegrableModule W lam hlam) i ^ (k + 1)) (vector W lam hlam)) =
      (W.kashiwaraF (IntegrableModule W lam hlam) i ^ k) (vector W lam hlam) := by
  have hF : W.kashiwaraF (IntegrableModule W lam hlam) i =
      RootForm.kashiwaraF C (labels W lam) i := congrFun (kashiwaraF_eq W lam hlam) i
  have hE : W.kashiwaraE (IntegrableModule W lam hlam) i =
      RootForm.kashiwaraE C (labels W lam) i := congrFun (kashiwaraE_eq W lam hlam) i
  rw [hF, hE]
  exact RootForm.kashiwaraE_kashiwaraF_pow_vector C (labels W lam) i
    ((le_labels_iff W hlam i (k + 1)).mpr (by omega))

/-- `f̃_i (f̃_i u_lam) = F_i^(2) u_lam = θ_i ^ 2 u_lam / (q_i + q_i⁻¹)`, the divided power and
not the plain square of `F_i`. -/
theorem kashiwaraF_pow_two_vector (i : I) :
    (W.kashiwaraF (IntegrableModule W lam hlam) i ^ 2) (vector W lam hlam) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        LusztigAlgebraB.theta C i ^ 2 • vector W lam hlam := by
  have hF : W.kashiwaraF (IntegrableModule W lam hlam) i =
      RootForm.kashiwaraF C (labels W lam) i := congrFun (kashiwaraF_eq W lam hlam) i
  rw [hF]
  exact RootForm.kashiwaraF_pow_two_vector C (labels W lam) i

/-- The last condition (2.2.6): on `V(lam) × V(mu)` with `⟨h_i, lam⟩ ≥ 1`, no crystal basis with
the lattice `L(lam) × L(mu)` contains both the class `b` of `(u_lam, 0)` and the class `b'` of
`(θ_i u_lam, u_mu)`: one has `ẽ_i b' = b`, and `f̃_i b` is the class of `(θ_i u_lam, 0)`, not
`b'`. -/
theorem not_isCrystalBasis_prod_of_mem (mu : P) (hmu : W.IsDominant mu) (i : I)
    (hi : 1 ≤ W.coroot i lam)
    {B : Set (↥((crystalLattice W lam hlam).prod (crystalLattice W mu hmu)) ⧸
      Submodule.comap ((crystalLattice W lam hlam).prod (crystalLattice W mu hmu)).subtype
        ((RatFunc.X : RatFunc ℚ) • (crystalLattice W lam hlam).prod (crystalLattice W mu hmu)))}
    (x y : ↥((crystalLattice W lam hlam).prod (crystalLattice W mu hmu)))
    (hx : (x : IntegrableModule W lam hlam × IntegrableModule W mu hmu) =
      (vector W lam hlam, 0))
    (hy : (y : IntegrableModule W lam hlam × IntegrableModule W mu hmu) =
      (LusztigAlgebraB.theta C i • vector W lam hlam, vector W mu hmu))
    (hxB : Submodule.Quotient.mk x ∈ B) (hyB : Submodule.Quotient.mk y ∈ B) :
    ¬ W.IsCrystalBasis (IntegrableModule W lam hlam × IntegrableModule W mu hmu)
      ((crystalLattice W lam hlam).prod (crystalLattice W mu hmu)) B := by
  intro h
  have hq := Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i
  have hprod := Uq.kashiwaraE_prod i hq (isTypeOne_torus W lam hlam)
    (exists_torus_E_pow_smul_eq_zero W lam hlam i) (exists_torus_F_pow_smul_eq_zero W lam hlam i)
    (isTypeOne_torus W mu hmu) (exists_torus_E_pow_smul_eq_zero W mu hmu i)
    (exists_torus_F_pow_smul_eq_zero W mu hmu i)
  have hprodF := Uq.kashiwaraF_prod i hq (isTypeOne_torus W lam hlam)
    (exists_torus_E_pow_smul_eq_zero W lam hlam i) (exists_torus_F_pow_smul_eq_zero W lam hlam i)
    (isTypeOne_torus W mu hmu) (exists_torus_E_pow_smul_eq_zero W mu hmu i)
    (exists_torus_F_pow_smul_eq_zero W mu hmu i)
  have hEθ : W.kashiwaraE (IntegrableModule W lam hlam) i
      (LusztigAlgebraB.theta C i • vector W lam hlam) = vector W lam hlam := by
    have h0 := kashiwaraE_kashiwaraF_pow_vector W lam hlam i 0 (by omega)
    rwa [zero_add, pow_one, pow_zero, Module.End.one_apply, (kashiwara_vector W lam hlam i).1]
      at h0
  have e2 := (h.f_eq_iff i x y hxB hyB).mpr
    (congrArg Submodule.Quotient.mk (Subtype.ext (by
      change Uq.kashiwaraE _ _ _ i
        (y : IntegrableModule W lam hlam × IntegrableModule W mu hmu) = x
      rw [hy, hprod, hx]
      exact Prod.ext hEθ (kashiwara_vector W mu hmu i).2)))
  rw [Crystal.mk_eq_mk_iff, Submodule.Quotient.eq] at e2
  have e2' : Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam × IntegrableModule W mu hmu) i
          (x : IntegrableModule W lam hlam × IntegrableModule W mu hmu) -
      (y : IntegrableModule W lam hlam × IntegrableModule W mu hmu) ∈
        (RatFunc.X : RatFunc ℚ) •
          (crystalLattice W lam hlam).prod (crystalLattice W mu hmu) := e2
  rw [hx, hy, hprodF] at e2'
  have e3 : -vector W mu hmu ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice W mu hmu := by
    have := ((Crystal.mem_X_smul_prod_iff _ _ _).mp e2').2
    simpa using this
  rw [crystalLattice_eq] at e3
  exact RootForm.vector_not_mem_smul_crystalLattice C (labels W mu) (neg_mem_iff.mp e3)

/-- The condition (2.2.4): when `⟨h_i, lam⟩ ≥ 1`, `B(lam)` with the sign of the class of `u_lam`
alone changed is no crystal basis, as `f̃_i` sends `-u_lam` to the negative of a member. -/
theorem not_isCrystalBasis_neg_vector (i : I) (hi : 1 ≤ W.coroot i lam)
    (x : crystalLattice W lam hlam)
    (hx : (x : IntegrableModule W lam hlam) = vector W lam hlam) :
    ¬ W.IsCrystalBasis (IntegrableModule W lam hlam) (crystalLattice W lam hlam)
      (insert (-Submodule.Quotient.mk x) (crystal W lam hlam \ {Submodule.Quotient.mk x})) := by
  intro h'
  have h := CrystalBasisSanity.isCrystalBasis_integrableModule_torus W lam hlam
  have hxB := CrystalBasisSanity.mk_vector_mem_crystal W lam hlam x hx
  let T := W.kashiwaraE (IntegrableModule W lam hlam) i
  have hTy : T (W.kashiwaraF (IntegrableModule W lam hlam) i x) = x := by
    have h0 := kashiwaraE_kashiwaraF_pow_vector W lam hlam i 0 (by omega)
    rwa [zero_add, pow_one, pow_zero, Module.End.one_apply, ← hx] at h0
  have hTx : T x = 0 := by rw [hx]; exact (kashiwara_vector W lam hlam i).2
  let y : crystalLattice W lam hlam :=
    ⟨W.kashiwaraF (IntegrableModule W lam hlam) i x, h.stable_f i x x.2⟩
  have hx0 : (x : IntegrableModule W lam hlam) ∉
      (RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam := fun h0 =>
    CrystalBasisSanity.zero_not_mem h
      (((Crystal.mk_eq_zero_iff x).mpr ((Submodule.Quotient.mk_eq_zero _).mpr h0)) ▸ hxB)
  have hyB : Submodule.Quotient.mk y ∈ crystal W lam hlam :=
    (h.f_basis i x hxB).resolve_right fun h0 => hx0 (hTy ▸
      CrystalBasisSanity.kashiwaraE_mem_X_smul h i _
      ((Submodule.Quotient.mk_eq_zero _).mp ((Crystal.mk_eq_zero_iff _).mp h0)))
  have e : (⟨Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (IntegrableModule W lam hlam) i (-x : crystalLattice W lam hlam),
        h'.stable_f i _ (-x).2⟩ : crystalLattice W lam hlam) = -y :=
    Subtype.ext (map_neg _ _)
  have h1 := h'.f_basis i (-x) (Or.inl (Submodule.Quotient.mk_neg _))
  rw [e, Submodule.Quotient.mk_neg, neg_eq_zero, Set.mem_insert_iff, neg_inj] at h1
  rcases h1 with (h1 | ⟨h1, -⟩) | h1
  · have h2 : T (y - x : crystalLattice W lam hlam) ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam :=
      CrystalBasisSanity.kashiwaraE_mem_X_smul h i _
        ((Submodule.Quotient.eq _).mp ((Crystal.mk_eq_mk_iff _ _).mp h1))
    rw [Submodule.coe_sub, map_sub, hTx, sub_zero, hTy] at h2
    exact hx0 h2
  · exact CrystalBasisSanity.neg_not_mem h _ hyB h1
  · exact CrystalBasisSanity.zero_not_mem h (h1 ▸ hyB)

/-- The condition (2.2.5): on the plane where the torus of the weight lattice of rank zero has
the weights `0` and `1` on the two coordinate lines, the classes of `(1, 1)` and `(0, 1)` form a
`ℚ`-basis of `L / q L`, but the first contains no weight vector. -/
theorem not_isCrystalBasis_mixed_weights :
    ¬ TorusPlane.weightLattice.IsCrystalBasis TorusPlane TorusPlane.lattice
      {Submodule.Quotient.mk (TorusPlane.latticeVec 1 1),
        Submodule.Quotient.mk (TorusPlane.latticeVec 0 1)} := by
  intro h
  obtain ⟨wt, x, hxW, hx⟩ := h.basis_mem _ (Set.mem_insert _ _)
  have hx' := (Crystal.mk_eq_mk_iff x (TorusPlane.latticeVec 1 1)).mp hx
  rcases TorusPlane.eq_zero_or_eq_zero_of_mem_torusWeightSpace hxW with h0 | h1
  · exact TorusPlane.apply_ne_zero_of_mk_eq hx' 0 h0
  · exact TorusPlane.apply_ne_zero_of_mk_eq hx' 1 h1

/-- For `𝔰𝔩₂` and the weight `1`, `f̃` does not kill the highest weight vector. -/
theorem kashiwaraF_vector_typeAOne :
    WeightLattice.kashiwaraF WeightLattice.typeAOne
        (IntegrableModule WeightLattice.typeAOne 1
          ((WeightLattice.typeAOne_isDominant_iff 1).mpr zero_le_one)) 0
        (vector WeightLattice.typeAOne 1
          ((WeightLattice.typeAOne_isDominant_iff 1).mpr zero_le_one)) ≠ 0 := by
  rw [(kashiwara_vector _ _ _ 0).1]
  have h := theta_pow_smul_vector_ne_zero (CartanDatum.typeA 1)
    (labels WeightLattice.typeAOne 1) 0 (k := 1)
    (by simp [labels, WeightLattice.typeAOne_coroot_apply])
  rw [pow_one] at h
  exact h

end WeightLatticeCrystalSanity

end QuantumGroup

/-
Irreducibility and dimension of the nilpotent cone of a group with a root decomposition.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Conjugation
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.TorusRestriction
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylReflections
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Dimension
import Canon.Lemmas.InvariantTheory.Restriction.ZeroLocus

/-!
# The geometry of the nilpotent cone

Let `G = Spec H` be connected reductive and let a torus `T` in it have a root decomposition.  An
element of the Weyl group moves each regular integral point of `Lie T` into the chamber of a fixed
one: it maximises the sum over the roots of the products of their values, which a root reflection
would otherwise raise.  So the nilpotent cone is the saturation of the positive root vectors; it is
irreducible, and free homogeneous generators of the invariants, as many as the rank of `T`, cut it
out, so its dimension is `dim G - dim T`.

## Main results

* `HopfAlgebra.RootDecomposition.exists_torusWeylGroup_pos`: moving into a chamber.
* `HopfAlgebra.RootDecomposition.isIrreducible_nilpotentCone`: irreducibility.
* `HopfAlgebra.RootDecomposition.dim_nilpotentCone_add_finrank`: the dimension.
-/

noncomputable section

open Module RootPairing

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

namespace RootDecomposition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y}

omit [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Finite ι] in
/-- The differentials of the roots under a reflection. -/
theorem characterDifferential_reflectionPerm (i j : ι)
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    characterDifferential (R.root (R.reflectionPerm i j)) x =
      characterDifferential (R.root j) x - R.pairing j i * characterDifferential (R.root i) x := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq x
  rw [characterDifferential_torusVector, characterDifferential_torusVector,
    characterDifferential_torusVector, root_reflectionPerm, reflection_apply_root, map_sub, map_zsmul,
    zsmul_eq_mul]

variable (F : RootDecomposition φ R)

include F in
/-- **Chambers**: the Weyl group moves each regular integral point to one whose roots have the
signs of a given one. -/
theorem exists_torusWeylGroup_pos {y x : PointDerivation k (AddMonoidAlgebra k X)}
    (hy : ∀ i, ∃ n : ℤ, n ≠ 0 ∧ characterDifferential (R.root i) y = n)
    (hx : ∀ i, ∃ n : ℤ, n ≠ 0 ∧ characterDifferential (R.root i) x = n) :
    ∃ σ ∈ torusWeylGroup φ, ∀ i,
      (∃ n : ℤ, 0 < n ∧ characterDifferential (R.root i) (σ x) = n) →
        ∃ n : ℤ, 0 < n ∧ characterDifferential (R.root i) y = n := by
  have := Fintype.ofFinite ι
  have := finite_torusWeylGroup F.surjective
  choose n hn0 hn using hy
  have hval : ∀ (σ : torusWeylGroup φ) (i : ι), ∃ z : ℤ, z ≠ 0 ∧
      characterDifferential (R.root i) (σ.1 x) = z := fun σ i => by
    obtain ⟨j, hj⟩ := F.exists_root_comp_eq σ.2 i
    obtain ⟨z, hz, hzx⟩ := hx j
    exact ⟨z, hz, by rw [← hzx, ← hj]; rfl⟩
  choose N hN0 hN using hval
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun σ : torusWeylGroup φ => ∑ j, N σ j * n j
  refine ⟨σ.1, σ.2, fun i ⟨z, hz, hzi⟩ => ⟨n i, ?_, hn i⟩⟩
  rw [hN] at hzi
  obtain rfl : N σ i = z := Int.cast_injective hzi
  obtain ⟨s, hs, hsc⟩ := F.exists_rootReflection_mem i
  have hNs : ∀ j, N (⟨s, hs⟩ * σ) j = N σ j - N σ i * R.pairing j i := fun j => by
    refine Int.cast_injective (α := k) ?_
    rw [← hN]
    change characterDifferential (R.root j) (s (σ.1 x)) = _
    rw [hsc, map_sub, map_smul, characterDifferential_torusVector, corootMap_apply, root_coroot'_eq_pairing, hN, hN,
      smul_eq_mul, Int.cast_sub, Int.cast_mul]
  have hnp : ∀ j, n (R.reflectionPerm i j) = n j - R.pairing j i * n i := fun j => by
    refine Int.cast_injective (α := k) ?_
    rw [← hn, characterDifferential_reflectionPerm, hn, hn, Int.cast_sub, Int.cast_mul]
  have hpp : ∀ j, R.pairing (R.reflectionPerm i j) i = -R.pairing j i := fun j => by
    rw [← root_coroot'_eq_pairing, root_reflectionPerm, reflection_apply_root, map_sub, map_smul,
      root_coroot'_eq_pairing, root_coroot'_eq_pairing, pairing_same, smul_eq_mul]
    ring
  have hS : 2 * ∑ j, R.pairing j i * n j = n i * ∑ j, R.pairing j i * R.pairing j i := by
    have h : ∑ j, R.pairing j i * n j =
        ∑ j, (n i * (R.pairing j i * R.pairing j i) - R.pairing j i * n j) :=
      ((R.reflectionPerm i).sum_comp fun j => R.pairing j i * n j).symm.trans
        (Finset.sum_congr rfl fun j _ => by rw [hpp, hnp]; ring)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    linarith
  have hpos : 0 < ∑ j, R.pairing j i * R.pairing j i :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, by simp⟩
  have hmax := hσ (⟨s, hs⟩ * σ)
  simp only [hNs, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hmax
  refine lt_of_le_of_ne ?_ (hn0 i).symm
  by_contra hneg
  have h1 := mul_neg_of_neg_of_pos (not_le.1 hneg) hpos
  have h2 := mul_neg_of_pos_of_neg hz (show ∑ j, R.pairing j i * n j < 0 by linarith)
  linarith

omit [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [Finite ι] in
/-- In the basis of the Lie algebra of the torus dual to a basis of its characters the roots take
integral values. -/
theorem exists_basis_rootForm_integral :
    ∃ b : Basis (Fin (finrank ℤ X)) k (LinearMap.range (PointDerivation.map φ).toLinearMap),
      ∀ i j, ∃ z : ℤ, F.rootForm i (b j) = z := by
  let eT := LinearEquiv.ofInjective (PointDerivation.map φ).toLinearMap
    (map_injective_of_surjective F.surjective)
  let bX := Module.finBasis ℤ X
  let bT : Basis (Fin (finrank ℤ X)) k (PointDerivation k (AddMonoidAlgebra k X)) :=
    (Pi.basisFun k _).map (torusLieEquiv bX).symm
  refine ⟨bT.map eT, fun i j => ⟨bX.repr (R.root i) j, ?_⟩⟩
  rw [Basis.map_apply]
  change F.rootForm i ⟨PointDerivation.map φ (bT j), bT j, rfl⟩ = _
  rw [F.rootForm_map]
  obtain ⟨c, hc⟩ := exists_torusVector_eq (bT j)
  have hbT : ∀ a, c (bX a) = (Pi.single j (1 : k) : Fin (finrank ℤ X) → k) a := fun a => by
    rw [← characterDifferential_torusVector (bX a) c, hc]
    change torusLieEquiv bX (bT j) a = _
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  rw [← hc, characterDifferential_torusVector]
  conv_lhs => rw [← bX.sum_repr (R.root i)]
  rw [map_sum]
  simp [hbT, Pi.single_apply]

include F in
/-- **The nilpotent cone is irreducible.** -/
theorem isIrreducible_nilpotentCone [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    @IsIrreducible _
      (AlgebraicSet.zariskiTopology (polynomialFunctions k (PointDerivation k H)))
      (nilpotentCone k H) := by
  obtain ⟨b, hint⟩ := F.exists_basis_rootForm_integral
  have hc := F.isRootSpanned
  let l := (Finite.equivFin ι).symm
  obtain ⟨y, hy⟩ := exists_regular_integral k R
  refine (Module.finBasis k (PointDerivation k H)).isIrreducible_of_isPrime_vanishingIdeal ?_ ?_
  · have h := isClosed_commonZeros (V := PointDerivation k H)
      (S := {f | ∃ d, 0 < d ∧ f ∈ homogeneousPolynomialFunctions k (PointDerivation k H) d ∧
        f ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions})
      fun _ ⟨_, _, hf, _⟩ => hf.1
    convert h using 1
    ext v
    rw [← forall_invariant_eq_zero_iff_mem_nilpotentCone F.surjective hc v]
    exact ⟨fun h f ⟨d, hd, hf, hf'⟩ => h d hd f hf hf', fun h d hd f hf hf' =>
      h f ⟨d, hd, hf, hf'⟩⟩
  refine hH.isPrime_vanishingIdeal_nilpotentCone (n := Submodule.span k ((F.rootVec ∘ l) ''
    {a | ∃ z : ℤ, 0 < z ∧ characterDifferential (R.root (l a)) y = z})) hc b (fun a => hint (l a)) ?_
    (PointDerivation.map φ y) ?_ _
  · rintro ⟨_, x, rfl⟩ hx
    have hx' : ∀ i, ∃ z : ℤ, z ≠ 0 ∧ characterDifferential (R.root i) x = z := fun i => by
      obtain ⟨a, rfl⟩ := l.surjective i
      obtain ⟨z, hz, hzx⟩ := hx a
      exact ⟨z, hz, (F.rootForm_map (l a) x).symm.trans hzx⟩
    obtain ⟨σ, hσ, hpos⟩ := F.exists_torusWeylGroup_pos hy hx'
    obtain ⟨g, -, hg⟩ := exists_adjointRepresentation_of_mem_torusWeylGroup hσ
    refine ⟨g, ⟨_, σ x, rfl⟩, (hg x).symm, fun a ⟨z, hz, hzx⟩ =>
      Submodule.subset_span ⟨a, hpos (l a) ⟨z, hz, ?_⟩, rfl⟩⟩
    exact (F.rootForm_map (l a) (σ x)).symm.trans hzx
  · rw [Submodule.span_le]
    rintro _ ⟨a, ⟨z, hz, hza⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz ?_)
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
    simp [F.lie_map_rootVec, hza]

include F in
/-- **The dimension of the nilpotent cone**, given homogeneous generators of the invariants, as
many as the rank. -/
theorem dim_nilpotentCone_add_finrank [ConnectedSpace (PrimeSpectrum H)]
    {d : Fin (finrank ℤ X) → ℕ}
    {f : Fin (finrank ℤ X) → (lieAdjointRepresentation k H).polynomialInvariantFunctions}
    (hf : ∀ i, 0 < d i ∧ (f i : PointDerivation k H → k) ∈
      homogeneousPolynomialFunctions k (PointDerivation k H) (d i))
    (hgen : Function.Surjective (MvPolynomial.aeval (R := k) f)) :
    AlgebraicSet.dim (polynomialFunctions k (PointDerivation k H)) (nilpotentCone k H) +
      finrank ℤ X = ringKrullDim H := by
  obtain ⟨b, -⟩ := F.exists_basis_rootForm_integral
  have hc := F.isRootSpanned
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  set c := LinearMap.range (PointDerivation.map φ).toLinearMap
  obtain ⟨s, hs, hroot⟩ := exists_span_eq_top_and_isRoot_charpoly F.surjective hM
  have hrank : finrank k c = finrank ℤ X := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hzero : ∀ i, (f i : PointDerivation k H → k) 0 = 0 := fun i => by
    simpa [(hf i).1.ne'] using (hf i).2.2 0 0
  have hcone : nilpotentCone k H =
      {v | ∀ i, (f i : PointDerivation k H → k) v = 0} := by
    ext v
    rw [← forall_invariant_eq_zero_iff_mem_nilpotentCone F.surjective hc v]
    refine ⟨fun h i => h (d i) (hf i).1 _ (hf i).2 (f i).2, fun h e he G hGe hG => ?_⟩
    obtain ⟨P, hP⟩ := hgen ⟨G, hG⟩
    have hev : ∀ w, G w = MvPolynomial.eval (fun i => (f i : PointDerivation k H → k) w) P :=
      fun w => by
        rw [← MvPolynomial.aeval_eq_eval,
          ← show ((MvPolynomial.aeval f P : (lieAdjointRepresentation k H).polynomialInvariantFunctions)
            : PointDerivation k H → k) w = G w by rw [hP]]
        exact (DFunLike.congr_fun (MvPolynomial.comp_aeval f
          ((Pi.evalAlgHom k (fun _ : PointDerivation k H => k) w).comp
            (lieAdjointRepresentation k H).polynomialInvariantFunctions.val)) P)
    have h0 : G 0 = 0 := by simpa [he.ne'] using hGe.2 0 0
    rw [hev] at h0 ⊢
    rw [funext hzero] at h0
    rw [show (fun i => (f i : PointDerivation k H → k) v) = fun _ => 0 from funext h]
    exact h0
  have hint : ∀ x ∈ c, (∀ i, (f i : PointDerivation k H → k) x = 0) → x = 0 := by
    intro x hx hx0
    have hnil : IsNilpotent (PointDerivation.differential M x) :=
      (show x ∈ nilpotentCone k H by rw [hcone]; exact hx0) M
    have hμ : ∀ μ ∈ s, μ ⟨x, hx⟩ = 0 := fun μ hμ => by
      have h := hroot μ hμ ⟨x, hx⟩
      rw [Polynomial.IsRoot, LieHom.coe_toLinearMap, ← action_eq_lieAction,
        (LinearMap.isNilpotent_iff_charpoly _).1 hnil, Polynomial.eval_pow, Polynomial.eval_X] at h
      exact eq_zero_of_pow_eq_zero h
    have hall : ∀ μ : Dual k c, μ ⟨x, hx⟩ = 0 := fun μ => by
      have := LinearMap.eqOn_span (f := Dual.eval k c ⟨x, hx⟩) (g := 0) (s := s)
        (fun μ hμ' => hμ μ hμ')
      exact this (hs ▸ Submodule.mem_top)
    exact congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff k _).1 hall)
  rw [hcone, ringKrullDim_eq_finrank_pointDerivation (k := k) (H := H),
    show ((finrank ℤ X : ℕ) : WithBot ℕ∞) = (finrank k c : WithBot ℕ∞) by rw [hrank]]
  exact dim_commonZeros_add_finrank c (fun i => (f i : PointDerivation k H → k)) d
    (fun i => (hf i).1) (fun i => (hf i).2) hint (by rw [hrank, Nat.card_eq_fintype_card, Fintype.card_fin])

end RootDecomposition

end HopfAlgebra

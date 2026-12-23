import Canon.Lemmas.ComplementaryLemmas.SlTwoInterval.Shift
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Bar

/-!
# The multiplicity modules of intervals of strands

The algebra of the strands `a, …, b` is the nil affine Hecke algebra of `b + 1 - a` strands, with
the strands shifted. Under this isomorphism the modules `L([a, b], [a', b'], i, λ)` and
`L̄([a, b], [a', b'], i, λ)` are `L(m, n, i, λ)` and `L̄(m, n, i, λ)` for `m = b + 1 - a` and
`n = b' + 1 - a'`.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] {m a b : ℕ}

/-- The strands `a, …, b` among `m` strands. -/
theorem interval_le (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ m) : b + 1 - a + (a - 1) ≤ m := by
  omega

/-- The dots and crossings of the strands `a, …, b` are the shifted ones. -/
theorem range_shiftHom (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ m) :
    (shiftHom k (interval_le ha hab hb)).range = relNilHecke k m a b := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change shiftHom k (interval_le ha hab hb) x ∈ relNilHecke k m a b
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    induction z using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | grade1 g =>
      cases g with
      | idem ν =>
        have h' : RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Gen.idem ν)) =
            (1 : NilAffineHecke k (b + 1 - a)) := NilAffineHecke.idem_eq_one k _
        rw [h', map_one]
        exact one_mem _
      | dot r ν =>
        change shiftHom k (interval_le ha hab hb) (NilAffineHecke.dot k _ r) ∈ _
        rw [shiftHom_dot, ← NilAffineHecke.ev_X, ← NilAffineHecke.poly_eq_ev]
        exact Algebra.subset_adjoin (Or.inl ⟨_, by simp only [strand]; omega,
          by simp only [strand]; omega, rfl⟩)
      | cross j ν =>
        have e : RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Gen.cross j ν)) =
            NilAffineHecke.T k (b + 1 - a) j := by
          rw [NilAffineHecke.T, dif_pos j.2]
          rfl
        rw [e, shiftHom_T, if_pos j.2]
        exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨by omega, by omega⟩, rfl⟩)
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
  · rintro _ (⟨r, h₁, h₂, rfl⟩ | ⟨j, ⟨h₁, h₂⟩, rfl⟩)
    · refine ⟨NilAffineHecke.poly k _ (X ⟨r + 1 - a, by omega⟩), ?_⟩
      refine (shiftHom_poly k _ _).trans ?_
      rw [rename_X]
      congr 2
      exact Fin.ext (by simp only [strand]; omega)
    · refine ⟨NilAffineHecke.T k _ (j + 1 - a), ?_⟩
      refine (shiftHom_T k _ _).trans ?_
      rw [if_pos (by omega)]
      congr 1
      omega

/-- The algebra of the strands `a, …, b` is the nil affine Hecke algebra of `b + 1 - a` strands. -/
def intervalEquiv (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ m) :
    NilAffineHecke k (b + 1 - a) ≃ₐ[k] relNilHecke k m a b :=
  (AlgEquiv.ofInjective _ (shiftHom_injective k (interval_le ha hab hb))).trans
    (Subalgebra.equivOfEq _ _ (range_shiftHom k ha hab hb))

/-- The isomorphism shifts the strands. -/
theorem coe_intervalEquiv (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ m)
    (x : NilAffineHecke k (b + 1 - a)) :
    (intervalEquiv k ha hab hb x : NilAffineHecke k m) = shiftHom k (interval_le ha hab hb) x := rfl

/-- The isomorphism takes the elements of the permutations to those of the permutations of
`a, …, b`. -/
theorem intervalEquiv_permT (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ m)
    (w : Perm (Fin (b + 1 - a))) :
    intervalEquiv k ha hab hb (permT k _ w) = relPermT k m a b ha w := by
  rw [permT, relPermT, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => Subtype.ext ?_
  rw [Function.comp_apply, coe_intervalEquiv, shiftHom_T, relT]
  by_cases h : a + j + 1 ≤ b
  · rw [dif_pos h, if_pos (by omega)]
  · rw [dif_neg h, if_neg (by omega)]
    rfl

/-- The isomorphism takes the nil Hecke algebra of the first strands to the one of the first strands
of the interval. -/
theorem coe_intervalEquiv_mem_iff {i : ℕ} (ha : 1 ≤ a) (hb : b ≤ m) (hi : i + a ≤ b + 1)
    {x : NilAffineHecke k (b + 1 - a)} :
    (intervalEquiv k ha (by omega) hb x : NilAffineHecke k m) ∈ relFiniteNilHecke k m a (b - i) ↔
      x ∈ finiteNilHecke k (b + 1 - a) (b + 1 - a - i) := by
  have h : relFiniteNilHecke k m a (b - i) =
      (finiteNilHecke k (b + 1 - a) (b + 1 - a - i)).map
        (shiftHom k (interval_le ha (by omega) hb)) := by
    rw [finiteNilHecke, AlgHom.map_adjoin, relFiniteNilHecke]
    congr 1
    ext y
    constructor
    · rintro ⟨j, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨_, ⟨j + 1 - a, show j + 1 - a < b + 1 - a - i - 1 by omega, rfl⟩, ?_⟩
      rw [shiftHom_T, if_pos (by omega)]
      congr 1
      omega
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hj : j < b + 1 - a - i - 1 := hj
      exact ⟨j + (a - 1), ⟨by omega, by omega⟩, by rw [shiftHom_T, if_pos (by omega)]⟩
  rw [h, coe_intervalEquiv]
  exact ⟨fun ⟨y, hy, e⟩ => shiftHom_injective k _ e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

variable {n a' b' i : ℕ}

/-- The isomorphism takes the polynomial of a partition to that of the strands `a, …, b`. -/
theorem intervalEquiv_shiftedMonomial (ha : 1 ≤ a) (hb : b ≤ m) (hi : i + a ≤ b + 1)
    (μ : Σ d, Nat.Partition d) :
    intervalEquiv k ha (by omega) hb
        (NilAffineHecke.poly k _ (shiftedMonomial k (b + 1 - a) i (by omega) μ)) =
      relShiftedMonomial k m a b i ha hb hi μ := by
  refine Subtype.ext ?_
  rw [coe_intervalEquiv, shiftHom_poly, shiftedMonomial, rename_rename]
  refine congrArg (fun g => NilAffineHecke.poly k m (rename g _)) (funext fun c => Fin.ext ?_)
  simp only [Function.comp_apply, strand]
  omega

/-- The isomorphisms identify the actions of the algebra of rank `i`. -/
theorem image_shiftPairs (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : b ≤ m) (hb' : b' ≤ n)
    (hi : i + a ≤ b + 1) (hi' : i + a' ≤ b' + 1) :
    Prod.map (intervalEquiv k ha (by omega) hb) (intervalEquiv k ha' (by omega) hb') ''
      shiftPairs k (b + 1 - a) (b' + 1 - a') i (by omega) (by omega) =
        relShiftPairs k m n a b a' b' i ha ha' hb hb' hi hi' := by
  have hX {m a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ m) (hi : i + a ≤ b + 1) (r : Fin i) :
      (intervalEquiv k ha (by omega) hb (NilAffineHecke.poly k _
        (X ⟨r + (b + 1 - a - i), by omega⟩)) : NilAffineHecke k m) =
          NilAffineHecke.poly k m (X ⟨r + (b - i), by omega⟩) := by
    rw [coe_intervalEquiv, shiftHom_poly, rename_X]
    refine congrArg (fun x => NilAffineHecke.poly k m (X x)) (Fin.ext ?_)
    simp only [strand]
    omega
  have hT {m a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ m) (hi : i + a ≤ b + 1) (j : Set.Iio (i - 1)) :
      (intervalEquiv k ha (by omega) hb (NilAffineHecke.T k _ (j + (b + 1 - a - i))) :
        NilAffineHecke k m) = NilAffineHecke.T k m (j + (b - i)) := by
    have hj : (j : ℕ) < i - 1 := j.2
    rw [coe_intervalEquiv, shiftHom_T, if_pos (by omega)]
    congr 1
    omega
  rw [shiftPairs, relShiftPairs, Set.image_union, ← Set.range_comp, Set.image_image, Set.image_univ,
    Set.image_eq_range]
  congr 2
  · exact funext fun r => Prod.ext (Subtype.ext (hX ha hb hi r)) (Subtype.ext (hX ha' hb' hi' r))
  · exact funext fun j => Prod.ext (Subtype.ext (hT ha hb hi j)) (Subtype.ext (hT ha' hb' hi' j))

section Equiv

variable {A B A' B' : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring A'] [Algebra k A']
  [Ring B'] [Algebra k B'] {S : Set (A × B)} {S' : Set (A' × B')}

/-- Isomorphisms of algebras that identify the relations of two tensor products identify the tensor
products. -/
def tensorEquiv (e : A ≃ₐ[k] A') (e' : B ≃ₐ[k] B') (h : Prod.map e e' '' S = S') :
    BalancedTensor k A B S ≃ₗ[k] BalancedTensor k A' B' S' :=
  LinearEquiv.ofLinearMap
    (BalancedTensor.map k e e' fun p hp => h ▸ ⟨p, hp, rfl⟩)
    (BalancedTensor.map k e.symm e'.symm (by
      rw [← h]
      rintro _ ⟨p, hp, rfl⟩
      simpa using hp))
    (Submodule.linearMap_qext _ (TensorProduct.ext' fun x y => by
      simp [BalancedTensor.map]))
    (Submodule.linearMap_qext _ (TensorProduct.ext' fun x y => by
      simp [BalancedTensor.map]))

/-- The value at a tensor. -/
theorem tensorEquiv_tmul (e : A ≃ₐ[k] A') (e' : B ≃ₐ[k] B') (h : Prod.map e e' '' S = S') (x : A)
    (y : B) : tensorEquiv k e e' h (BalancedTensor.tmul k S x y) =
      BalancedTensor.tmul k S' (e x) (e' y) := rfl

end Equiv

variable (l : ℤ) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : b ≤ m) (hb' : b' ≤ n) (hi : i + a ≤ b + 1)
  (hi' : i + a' ≤ b' + 1)

/-- The tensor product of the algebras of the strands `a, …, b` and `a', …, b'` is the one of the
nil affine Hecke algebras of `b + 1 - a` and `b' + 1 - a'` strands. -/
def intervalTensorEquiv : BalancedTensor k _ _
    (shiftPairs k (b + 1 - a) (b' + 1 - a') i (by omega) (by omega)) ≃ₗ[k]
      BalancedTensor k _ _ (relShiftPairs k m n a b a' b' i ha ha' hb hb' hi hi') :=
  tensorEquiv k (intervalEquiv k ha (by omega) hb) (intervalEquiv k ha' (by omega) hb')
    (image_shiftPairs k ha ha' hb hb' hi hi')

/-- The module `L([a, b], [a', b'], i, λ)` is the module `L(m, n, i, λ)` of `b + 1 - a` and
`b' + 1 - a'` strands. -/
theorem map_bimoduleL : (bimoduleL k (b + 1 - a) (b' + 1 - a') i l (by omega) (by omega)).map
    (intervalTensorEquiv k ha ha' hb hb' hi hi').toLinearMap =
      relBimoduleL k m n a b a' b' i l ha ha' hb hb' hi hi' := by
  rw [bimoduleL, relBimoduleL, Submodule.map_span]
  congr 1
  have key (w w' μ) : intervalTensorEquiv k ha ha' hb hb' hi hi'
      (BalancedTensor.tmul k _ (permT k _ w) (NilAffineHecke.poly k _
        (shiftedMonomial k (b' + 1 - a') i (by omega) μ) * permT k _ w')) =
      BalancedTensor.tmul k _ (relPermT k m a b ha w)
        (relShiftedMonomial k n a' b' i ha' hb' hi' μ * relPermT k n a' b' ha' w') := by
    rw [intervalTensorEquiv, tensorEquiv_tmul, map_mul, intervalEquiv_permT, intervalEquiv_permT,
      intervalEquiv_shiftedMonomial]
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, w', hw', μ, hμ, rfl⟩, rfl⟩
    exact ⟨w, hw, w', hw', μ, hμ, key w w' μ⟩
  · rintro ⟨w, hw, w', hw', μ, hμ, rfl⟩
    exact ⟨_, ⟨w, hw, w', hw', μ, hμ, rfl⟩, key w w' μ⟩

/-- The module `L̄([a, b], [a', b'], i, λ)` is the module `L̄(m, n, i, λ)` of `b + 1 - a` and
`b' + 1 - a'` strands. -/
theorem map_bimoduleLBar : (bimoduleLBar k (b + 1 - a) (b' + 1 - a') i l (by omega) (by omega)).map
    (intervalTensorEquiv k ha ha' hb hb' hi hi').toLinearMap =
      relBimoduleLBar k m n a b a' b' i l ha ha' hb hb' hi hi' := by
  rw [bimoduleLBar, relBimoduleLBar, Submodule.map_span]
  congr 1
  have key (w w' μ x y) : intervalTensorEquiv k ha ha' hb hb' hi hi'
      (BalancedTensor.tmul k _ (permT k _ w * x) (y * (NilAffineHecke.poly k _
        (shiftedMonomial k (b' + 1 - a') i (by omega) μ) * permT k _ w'))) =
      BalancedTensor.tmul k _ (relPermT k m a b ha w * intervalEquiv k ha (by omega) hb x)
        (intervalEquiv k ha' (by omega) hb' y *
          (relShiftedMonomial k n a' b' i ha' hb' hi' μ * relPermT k n a' b' ha' w')) := by
    rw [intervalTensorEquiv, tensorEquiv_tmul, map_mul, map_mul, map_mul, intervalEquiv_permT,
      intervalEquiv_permT, intervalEquiv_shiftedMonomial]
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, w', hw', μ, hμ, x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨w, hw, w', hw', μ, hμ, _, (coe_intervalEquiv_mem_iff k ha hb hi).2 hx, _,
      (coe_intervalEquiv_mem_iff k ha' hb' hi').2 hy, key w w' μ x y⟩
  · rintro ⟨w, hw, w', hw', μ, hμ, x, hx, y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (intervalEquiv k ha (by omega) hb).surjective x
    obtain ⟨y, rfl⟩ := (intervalEquiv k ha' (by omega) hb').surjective y
    exact ⟨_, ⟨w, hw, w', hw', μ, hμ, x, (coe_intervalEquiv_mem_iff k ha hb hi).1 hx, y,
      (coe_intervalEquiv_mem_iff k ha' hb' hi').1 hy, rfl⟩, key w w' μ x y⟩

/-- The rank of the module `L([a, b], [a', b'], i, λ)`. -/
theorem finrank_relBimoduleL [Nontrivial k]
    (h : ((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l ≤ 0) :
    Module.finrank k (relBimoduleL k m n a b a' b' i l ha ha' hb hb' hi hi') =
      (b + 1 - a).descFactorial i * (b' + 1 - a').descFactorial i *
        (-(((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l)).toNat.choose i := by
  rw [← map_bimoduleL, LinearEquiv.finrank_map_eq, finrank_bimoduleL k l _ _ h]

/-- The rank of the module `L̄([a, b], [a', b'], i, λ)`. -/
theorem finrank_relBimoduleLBar [Nontrivial k]
    (h : ((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l ≤ 0) :
    Module.finrank k (relBimoduleLBar k m n a b a' b' i l ha ha' hb hb' hi hi') =
      (b + 1 - a).factorial * (b' + 1 - a').factorial *
        (-(((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l)).toNat.choose i := by
  rw [← map_bimoduleLBar, LinearEquiv.finrank_map_eq, finrank_bimoduleLBar k _ _ l h]

end ComplementaryLemmas.SlTwoMultiplicity

/-
The multiplicative group over a field of prime characteristic, with its Frobenius.
-/
import Canon.Lemmas.Hopf.SubgroupPoints
import Canon.RepresentationTheory.FiniteReductive.Frobenius
import Canon.RingTheory.HopfAlgebra.OppositeBorel

/-!
# The multiplicative group with its Frobenius

The multiplicative group over a field `k` is split reductive without roots. It is its one maximal
torus and its one Borel subgroup. In characteristic `p` it has for every power `q = p ^ f` the
Frobenius endomorphism `t ↦ t ^ q`.

## Main definitions

* `ComplementaryLemmas.GmFrobenius.split`: the split reductive group.
* `ComplementaryLemmas.GmFrobenius.withFrobenius`: the reductive group with its Frobenius.

## Main results

* `ComplementaryLemmas.GmFrobenius.minimal_isTorus_iff`: the one maximal torus.
* `ComplementaryLemmas.GmFrobenius.isBorel_iff`: the one Borel subgroup.
-/

noncomputable section

open scoped TensorProduct LaurentPolynomial
open HopfAlgebra HopfPoint HopfAlgebra.IsOppositeBorelPair

namespace ComplementaryLemmas.GmFrobenius

/-- The root datum of the multiplicative group has no roots. -/
def rootDatum : RootDatum Empty ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := by
    refine ⟨⟨fun x y h => ?_, fun g => ⟨g 1, ?_⟩⟩, ⟨fun x y h => ?_, fun g => ⟨g 1, ?_⟩⟩⟩
    · simpa using LinearMap.congr_fun h 1
    · exact LinearMap.ext_ring (by simp)
    · simpa using LinearMap.congr_fun h 1
    · exact LinearMap.ext_ring (by simp)
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty set is a base of the empty set of roots. -/
def base : rootDatum.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

variable (k : Type) [Field k]

/-- Without roots the big cell is the torus. -/
theorem bigCellMap_nil (h : k[T;T⁻¹]) :
    bigCellMap (AlgHom.id k k[T;T⁻¹]) (fun i : Empty => i.elim) [] [] h = MvPolynomial.C h := by
  have key : (bigCellMap (AlgHom.id k k[T;T⁻¹]) (fun i : Empty => i.elim) [] [] : _ →ₐ[k] _) =
      IsScalarTower.toAlgHom k k[T;T⁻¹] (MvPolynomial Empty k[T;T⁻¹]) := by
    refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
    simp only [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
    change AddMonoidAlgebra.lift k (MvPolynomial Empty k[T;T⁻¹]) ℤ
      ((MvPolynomial.C : k[T;T⁻¹] →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k ℤ))
      (AddMonoidAlgebra.single x 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  rw [key]
  rfl

/-- The multiplicative group is split reductive. -/
def split : SplitReductiveGroup k k[T;T⁻¹] Empty ℤ ℤ where
  rootDatum := rootDatum
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, base, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil k x).symm.trans (hxy.trans (bigCellMap_nil k y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one]; exact (bigCellMap_nil k c).symm⟩⟩

section Frobenius

variable (p f : ℕ) [Fact p.Prime] [CharP k p]

/-- The Frobenius endomorphism of the multiplicative group for `q = p ^ f`. -/
def frobenius : k[T;T⁻¹] →ₐc[k] k[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.mulLeft ((p ^ f : ℕ) : ℤ))

omit [Fact p.Prime] [CharP k p] in
theorem frobenius_T (n : ℤ) :
    frobenius k p f (LaurentPolynomial.T n) = LaurentPolynomial.T n ^ p ^ f := by
  rw [LaurentPolynomial.T_pow]
  exact AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

theorem isFrobeniusEndomorphism_frobenius (hf : 1 ≤ f) :
    IsFrobeniusEndomorphism (p ^ f) (frobenius k p f) := by
  have hp : ringChar k = p := ringChar.eq k p
  refine ⟨hp ▸ Fact.out, ⟨f, hf, by rw [hp]⟩, eq_top_iff.2 fun x _ => ?_⟩
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (frobenius_T k p f n))

/-- The multiplicative group over an algebraically closed field of characteristic `p`, with the
Frobenius for `q = p ^ f`. -/
abbrev withFrobenius [IsAlgClosed k] (hf : 1 ≤ f) :
    ReductiveGroupWithFrobenius k k[T;T⁻¹] Empty ℤ ℤ where
  group := split k
  frobenius := frobenius k p f
  q := p ^ f
  isFrobenius := isFrobeniusEndomorphism_frobenius k p f hf

end Frobenius

/-- The multiplicative group is a torus. -/
theorem isTorus_bot : IsTorus k (⊥ : Ideal k[T;T⁻¹]) := by
  have := isHopfIdeal_bot k (A := k[T;T⁻¹])
  refine ⟨⟨this, smooth_quotient_bot k _, connectedSpace_quotient_bot _⟩, this,
    span_isGroupLikeElem_of_span _ (s := Set.range LaurentPolynomial.T)
      (eq_top_iff.2 fun x _ => ?_) ?_⟩
  · induction x using LaurentPolynomial.induction_on' with
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | C_mul_T n a =>
      rw [← LaurentPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    exact ⟨LaurentPolynomial.counit_T n, LaurentPolynomial.comul_T n⟩

variable {k}

/-- The multiplicative group is its one maximal torus. -/
theorem minimal_isTorus_iff {T : Ideal k[T;T⁻¹]} : Minimal (IsTorus k) T ↔ T = ⊥ := by
  refine ⟨fun h => le_bot_iff.1 (h.2 (isTorus_bot k) bot_le), ?_⟩
  rintro rfl
  exact ⟨isTorus_bot k, fun _ _ _ => bot_le⟩

/-- The multiplicative group is its one Borel subgroup. -/
theorem isBorel_iff {B : Ideal k[T;T⁻¹]} : IsBorel k B ↔ B = ⊥ := by
  have h : IsSmoothConnected (AlgebraicClosure k) (⊥ : Ideal (AlgebraicClosure k ⊗[k] k[T;T⁻¹])) :=
    ⟨isHopfIdeal_bot _, smooth_quotient_bot _ _, connectedSpace_quotient_bot _⟩
  constructor
  · intro hB
    refine le_bot_iff.1 fun b hb => ?_
    have := hB.2 ⟨h, isSolvable_closure_of_isCocomm _⟩ bot_le (Ideal.mem_map_of_mem _ hb)
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k _).injective
      ((Ideal.mem_bot.1 this).trans (map_zero _).symm)
  · rintro rfl
    rw [IsBorel, Ideal.map_bot]
    exact ⟨⟨h, isSolvable_closure_of_isCocomm _⟩, fun _ _ _ => bot_le⟩

end ComplementaryLemmas.GmFrobenius

end

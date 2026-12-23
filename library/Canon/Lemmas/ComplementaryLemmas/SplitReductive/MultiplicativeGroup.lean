import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup

/-!
# The multiplicative group as a split reductive group

The multiplicative group `𝔾_m = Spec k[t, t⁻¹]` is split reductive with the root datum
`(ℤ, ∅, ℤ, ∅)`. The loop `t^l` of a coweight `l` is the power `t^l` of the uniformiser.

## Main definitions and results

* `rootPairing`, `rootPairingBase`: the root datum of `𝔾_m` and its only base.
* `splitGm`: the multiplicative group as a split reductive group.
* `gmPointValue_tPow`: the loops of its coweights.
-/

noncomputable section

open HopfAlgebra RootPairing AlgebraicGeometry

namespace ComplementaryLemmas.MultiplicativeGroup

/-- The multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
theorem isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The root datum of `𝔾_m`: characters and cocharacters are the integers, and there are no
roots. -/
def rootPairing : RootPairing Empty ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The only base of the root datum of `𝔾_m`. -/
def rootPairingBase : rootPairing.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- Without roots the big cell is the torus. -/
theorem bigCellMap_nil {k H X ι : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (h : H) : bigCellMap torus u [] [] h = MvPolynomial.C (torus h) := by
  simp only [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
  change AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
    ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X))
    (torus h) = _
  have key : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
      ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)) =
      IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    AddMonoidAlgebra.algHom_ext (fun x => by
      rw [AddMonoidAlgebra.lift_single, one_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.algebraMap_eq]
      rfl) (Subsingleton.elim _ _)
  rw [key, IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq]

/-- The multiplicative group is a split reductive group without roots. -/
def splitGm (k : Type*) [CommRing k] : SplitReductiveGroup k (LaurentPolynomial k) Empty ℤ ℤ where
  rootDatum := rootPairing
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, rootPairingBase, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- The loop of a coweight `l` of `𝔾_m` is the power `t^l` of the uniformiser. -/
theorem gmPointValue_tPow (F : Type*) [Field F] (l : ℤ) :
    gmPointValue F (LaurentSeries F) (AffineGrassmannian.tPow F (LaurentPolynomial F)
      (((splitGm F).cocharacter l).comp (splitGm F).torus)) = LaurentSeries.singleUnit F l := by
  have h : (splitGm F).cocharacter l (AddMonoidAlgebra.single 1 1) =
      AddMonoidAlgebra.single l 1 := by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (1 : ℤ) (1 : F)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    exact congrArg (AddMonoidAlgebra.single · 1) (one_mul l)
  refine Units.ext ?_
  change LaurentPolynomial.toLaurentSeriesAlgHom F
    ((splitGm F).cocharacter l (AddMonoidAlgebra.single 1 1)) = _
  rw [h, LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def,
    map_one, one_mul]
  rfl

end ComplementaryLemmas.MultiplicativeGroup

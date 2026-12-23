import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

open HopfAlgebra Coalgebra

namespace BunGWidening.SplitOverRing

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing.

Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem mul_isPerfPair : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root datum on `(ℤ, ℤ)`, the root datum of `𝔾_m`.

Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def emptyDatum : RootDatum Empty ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := mul_isPerfPair
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root datum.

Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def emptyBase : emptyDatum.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With both lists empty the big-cell map is `C ∘ torus`: `H → k[X] → k[X][x_i : i ∈ ι]`.

Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
lemma bigCellMap_nil {k H X ι : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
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

/-- The split torus `𝔾_m = Spec k[ℤ]` over a commutative ring `k`, split reductive with no roots.

Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
def splitTorus (k : Type) [CommRing k] :
    SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyDatum
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- On the torus `λ(t) g λ(t)⁻¹ = g` is constant in `t`.

Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
lemma conjTwoRhoCheck_torus {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (g : Points k (AddMonoidAlgebra k ℤ) R) (h : AddMonoidAlgebra k ℤ) :
    ((splitTorus k).conjTwoRhoCheck emptyBase g).val.ofConv h =
      LaurentPolynomial.C (g.val.ofConv h) := by
  have hc : ∀ a c : Points k (AddMonoidAlgebra k ℤ) (LaurentPolynomial R), a * c * a⁻¹ = c :=
    fun a c => mul_inv_cancel_comm a c
  simp only [SplitReductiveGroup.conjTwoRhoCheck]
  rw [hc]
  show (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) (g.val.ofConv h) = _
  rw [IsScalarTower.toAlgHom_apply, LaurentPolynomial.C_eq_algebraMap]

/-- `2ρ̌ = 0` for `𝔾_m` over `ℤ`: the sum of the positive coroots is empty.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem twoRhoCheck_torus_int : (splitTorus ℤ).twoRhoCheck emptyBase = 0 := by
  simp only [SplitReductiveGroup.twoRhoCheck]
  exact finsum_of_isEmpty _

/-- `2ρ = 0` for `𝔾_m` over `ℤ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem twoRho_torus_int : (splitTorus ℤ).twoRho emptyBase = 0 := by
  simp only [SplitReductiveGroup.twoRho]
  exact finsum_of_isEmpty _

/-- The Borel of `𝔾_m` over `ℤ` is all of `𝔾_m(ℤ)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem borel_torus_int : (splitTorus ℤ).borel emptyBase ℤ = Set.univ := by
  ext g
  simp only [Set.mem_univ, iff_true]
  exact ⟨fun h => Polynomial.C (g.val.ofConv h), fun h => by
    rw [Polynomial.toLaurent_C, conjTwoRhoCheck_torus]⟩

/-- The maximal unipotent subgroup of `𝔾_m` over `ℤ` is trivial.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem unipotentRadical_torus_int : (splitTorus ℤ).unipotentRadical emptyBase ℤ = {1} := by
  ext g
  constructor
  · rintro ⟨φ, hφ⟩
    have hg : ∀ h, g.val.ofConv h = algebraMap ℤ ℤ (counit h) := fun h => by
      have h1 := (hφ h).1
      rw [conjTwoRhoCheck_torus, ← Polynomial.toLaurent_C] at h1
      rw [← (hφ h).2, Polynomial.toLaurent_injective h1, Polynomial.eval_C]
    exact Units.ext (WithConv.ofConv_injective (AlgHom.ext hg))
  · rintro rfl
    exact ⟨fun h => Polynomial.C (algebraMap ℤ ℤ (counit h)), fun h =>
      ⟨by rw [Polynomial.toLaurent_C, conjTwoRhoCheck_torus]; rfl, Polynomial.eval_C⟩⟩

/-- The base ring `ℤ` of the witness is not a field: the source's `F` is.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem base_not_isField : ¬ IsField ℤ := Int.not_isField

/-- No field `F` maps to `ℤ`: the witness is no base change of a group over a field.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem isEmpty_ringHom_field_int (F : Type*) [Field F] : IsEmpty (F →+* ℤ) := by
  refine ⟨fun φ => ?_⟩
  have h2 : (2 : F) ≠ 0 := fun h => by
    have := congrArg φ h
    rw [map_ofNat, map_zero] at this
    omega
  have h := congrArg φ (inv_mul_cancel₀ h2)
  rw [map_mul, map_ofNat, map_one] at h
  omega

/-- Over the field `ℚ`, as in the source, `2ρ̌ = 0` for `𝔾_m` too.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.1, unnumbered.
Catalogue: rt-not-split-reductive-group-g-maximal-unipotent-u-borel-b. -/
theorem twoRhoCheck_torus_rat :
    IsField ℚ ∧ (splitTorus ℚ).twoRhoCheck emptyBase = 0 := by
  refine ⟨Field.toIsField ℚ, ?_⟩
  simp only [SplitReductiveGroup.twoRhoCheck]
  exact finsum_of_isEmpty _

end BunGWidening.SplitOverRing

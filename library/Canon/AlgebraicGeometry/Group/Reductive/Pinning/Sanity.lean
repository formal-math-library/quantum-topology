import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.LinearAlgebra.RootSystem.Chamber
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section

open HopfAlgebra RootPairing

namespace ReductivePinningSanity

/-- Multiplication `R × R → R` is a perfect pairing. -/
instance mulIsPerfPair (R : Type*) [CommRing R] : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root pairing on `(R, R)`: the root datum of `𝔾_m` when `R = ℤ`. -/
def emptyPairing (R : Type*) [CommRing R] : RootPairing Empty R R R where
  toLinearMap := LinearMap.mul R R
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase (R : Type*) [CommRing R] : (emptyPairing R).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With no roots the big cell is the torus: `H → k[X] → k[X][x_α : α ∈ ∅]`. -/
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

/-- The split torus `𝔾_m = Spec k[ℤ]`, split reductive with no roots. -/
def splitTorus (k : Type) [CommRing k] :
    SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyPairing ℤ
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase ℤ, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- With no roots, the torus `T ↪ G` is all of `G`: the big cell `D(f) = T` is dense in `G`. -/
theorem torus_injective_of_isEmpty {k H ι X Y : Type} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [Finite ι] [IsEmpty ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) :
    Function.Injective G.torus := by
  obtain ⟨u, -, -, -, lneg, lpos, -, -, -, -, hinj, -⟩ := G.exists_rootHom
  obtain rfl : lneg = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ => isEmptyElim i
  obtain rfl : lpos = [] := List.eq_nil_iff_forall_not_mem.mpr fun i _ => isEmptyElim i
  intro x y hxy
  apply hinj
  simp only [bigCellMap_nil]
  exact congrArg MvPolynomial.C hxy

lemma units_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- The roots `α_u = 2u` of `rankOne`. -/
def rankOneRoot : ℤˣ ↪ ℚ := ⟨fun u => 2 * ((u : ℤ) : ℚ), fun u v h => by
  rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
    first | rfl | norm_num at h⟩

/-- The coroots `α^∨_u = u` of `rankOne`. -/
def rankOneCoroot : ℤˣ ↪ ℚ := ⟨fun u => ((u : ℤ) : ℚ), fun u v h => by
  rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
    first | rfl | norm_num at h⟩

@[simp] lemma rankOneRoot_apply (u : ℤˣ) : rankOneRoot u = 2 * ((u : ℤ) : ℚ) := rfl
@[simp] lemma rankOneCoroot_apply (u : ℤˣ) : rankOneCoroot u = ((u : ℤ) : ℚ) := rfl

/-- The rank-one pairing of type `A₁` over `ℚ`, indexed by `ℤˣ`: `α_u = 2u`, `α^∨_u = u`. -/
def rankOne : RootPairing ℤˣ ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := rankOneRoot
  coroot := rankOneCoroot
  root_coroot_two u := by rcases units_cases u with rfl | rfl <;> norm_num
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;> norm_num
  reflectionPerm_coroot u v := by
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;> norm_num

@[simp] lemma rankOne_root (u : ℤˣ) : rankOne.root u = 2 * ((u : ℤ) : ℚ) := rfl
@[simp] lemma rankOne_coroot (u : ℤˣ) : rankOne.coroot u = ((u : ℤ) : ℚ) := rfl
@[simp] lemma rankOne_pairing (x y : ℚ) : rankOne.toLinearMap x y = x * y := rfl

/-- The base `{α_1}` of `rankOne`. -/
def rankOneBase : rankOne.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp only [rankOne_root, Units.val_one, Int.cast_one, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp only [rankOne_coroot, Units.val_one, Int.cast_one, ne_eq, one_ne_zero, not_false_eq_true]
  root_mem_or_neg_mem i := by
    rcases units_cases i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -rankOne.root (-1) = rankOne.root 1 := by norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
  coroot_mem_or_neg_mem i := by
    rcases units_cases i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -rankOne.coroot (-1) = rankOne.coroot 1 := by norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)

lemma rankOneBase_isPos_iff (u : ℤˣ) : rankOneBase.IsPos u ↔ u = 1 := by
  have h1 : rankOneBase.IsPos 1 :=
    Base.isPos_of_mem_support (by simp only [rankOneBase, Finset.mem_singleton])
  rcases units_cases u with rfl | rfl
  · simpa only [iff_true] using h1
  · refine ⟨fun hn => ((Base.IsPos.neg_iff_not rankOneBase 1).mp hn h1).elim, fun h => ?_⟩
    exact absurd (congrArg (fun v : ℤˣ => (v : ℤ)) h) (by norm_num)

lemma rankOne_posCoroots : rankOne.coroot '' {i | rankOneBase.IsPos i} = {1} := by
  ext x
  simp only [rankOne_coroot, rankOneBase_isPos_iff, Set.ofPred_eq_eq_singleton,
    Set.image_singleton, Units.val_one, Int.cast_one, Set.mem_singleton_iff]

/-- The split torus `𝔾_m` is a split reductive group (with empty root system). -/
theorem nonempty_splitReductiveGroup_torus (k : Type) [CommRing k] :
    Nonempty (SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ) := ⟨splitTorus k⟩

/-- The trivial group `Spec k` carries no split structure with character lattice `ℤ`. -/
theorem isEmpty_splitReductiveGroup_trivial (k : Type) [CommRing k] [Nontrivial k]
    (ι Y : Type) [Finite ι] [AddCommGroup Y] [Module.Finite ℤ Y] :
    IsEmpty (SplitReductiveGroup k k ι ℤ Y) := ⟨fun G => by
  obtain ⟨c, hc⟩ := G.torus_surjective (AddMonoidAlgebra.single 1 1)
  have h1 := AlgHom.commutes (G.torus : k →ₐ[k] AddMonoidAlgebra k ℤ) c
  simp only [Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply] at h1
  rw [show G.torus c = (G.torus : k →ₐ[k] AddMonoidAlgebra k ℤ) c from rfl, h1] at hc
  rcases AddMonoidAlgebra.single_inj.mp hc with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (by norm_num)
  · exact one_ne_zero h⟩

section AdditiveGroup

open Polynomial in
attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra in
/-- Non-example (a connected group that is not reductive): the additive group `𝔾_a` over a
domain has no split structure, whatever the root datum. Its only torus is trivial, so that there
would be no roots and the torus would be the whole group. -/
theorem isEmpty_splitReductiveGroup_ga (k : Type) [CommRing k] [IsDomain k] (ι X Y : Type)
    [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] :
    IsEmpty (SplitReductiveGroup k k[X] ι X Y) := ⟨fun G => by
  classical
  have hcomul := CoalgHomClass.map_comp_comul_apply G.torus (Polynomial.X : k[X])
  rw [HopfPoint.AdditiveGroup.comul_X] at hcomul
  simp only [map_add, TensorProduct.map_tmul, LinearMap.coe_coe, map_one] at hcomul
  have hz : G.torus (Polynomial.X : k[X]) = 0 := by
    set f := G.torus (Polynomial.X : k[X])
    ext a
    let c : AddMonoidAlgebra k X →ₗ[k] k :=
      Finsupp.lapply a ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
    have hc : ∀ g, c g = g.coeff a := fun g => rfl
    let L := LinearMap.mul' k k ∘ₗ TensorProduct.map c c
    have hL : ∀ g, L (Coalgebra.comul g) = c g := fun g => by
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp only [map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | single x r =>
        rcases eq_or_ne x a with rfl | h <;>
          simp [L, hc, AddMonoidAlgebra.comul_single, *]
    have h := hL f
    rw [← hcomul] at h
    simp only [L, LinearMap.comp_apply, map_add, TensorProduct.map_tmul, LinearMap.mul'_apply,
      hc] at h
    rcases eq_or_ne a 0 with rfl | ha
    · simp [AddMonoidAlgebra.one_def] at h ⊢
      simpa using h
    · simp [AddMonoidAlgebra.one_def, ha] at h ⊢
      exact h.symm
  have hC : ∀ q : k[X], G.torus q = algebraMap k _ (q.eval 0) := fun q => by
    induction q using Polynomial.induction_on with
    | C r => simpa using AlgHomClass.commutes G.torus r
    | add q r hq hr => rw [map_add, hq, hr, Polynomial.eval_add, map_add]
    | monomial n r _ => simp [hz, pow_succ]
  have hX : ∀ x : X, x = 0 := fun x => by
    by_contra hx
    obtain ⟨q, hq⟩ := G.torus_surjective (AddMonoidAlgebra.single x 1)
    have := congrArg (fun g : AddMonoidAlgebra k X => g.coeff x) ((hC q).symm.trans hq)
    simp [AddMonoidAlgebra.coe_algebraMap, hx] at this
  have : IsEmpty ι := ⟨fun i => by
    have h := G.rootDatum.root_coroot_two i
    rw [hX (G.rootDatum.root i), map_zero, LinearMap.zero_apply] at h
    norm_num at h⟩
  have hinj : Function.Injective G.torus := torus_injective_of_isEmpty G
  exact Polynomial.X_ne_zero (hinj (hz.trans (map_zero G.torus).symm))⟩

end AdditiveGroup

open PrimeSpectrum in
/-- A split reductive group over a domain is connected: the big cell embeds its coordinate ring
in a polynomial ring over `k[X]`, a domain, so that its spectrum is irreducible. -/
theorem connectedSpace_primeSpectrum {k H ι X Y : Type} [CommRing k] [IsDomain k]
    [CommRing H] [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) :
    ConnectedSpace (PrimeSpectrum H) := by
  have : IsAddTorsionFree X := ⟨fun n hn a b hab => by
    apply (LinearMap.IsPerfPair.bijective_left (p := G.rootDatum.toLinearMap)).1
    ext y
    have h := congrArg (fun x => G.rootDatum.toLinearMap x y) hab
    simp only [map_nsmul, LinearMap.smul_apply] at h
    exact IsAddTorsionFree.nsmul_right_injective hn h⟩
  have : AddGroup.FG X := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : TwoUniqueSums X := inferInstance
  obtain ⟨u, -, -, -, lneg, lpos, -, -, -, -, hinj, -⟩ := G.exists_rootHom
  have : IsDomain H := Function.Injective.isDomain
    ((bigCellMap (G.torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos).toRingHom) hinj
  exact { isPreconnected_univ := PreirreducibleSpace.isPreirreducible_univ.isPreconnected
          toNonempty := inferInstance }

/-- A non-maximal torus is excluded: `𝔾_m²` carries no split structure of rank one. In
particular `T = 𝔾_m ⊆ 𝔾_m²` (the first factor) with no roots is not split reductive. -/
theorem isEmpty_splitReductiveGroup_gm2 (k : Type) [CommRing k] [IsDomain k] :
    IsEmpty (SplitReductiveGroup k (AddMonoidAlgebra k (ℤ × ℤ)) Empty ℤ ℤ) := ⟨fun G => by
  obtain ⟨φ, hφ⟩ := AddMonoidAlgebra.mapDomainBialgHomEquiv.surjective G.torus
  have hinj := torus_injective_of_isEmpty G
  rw [← hφ] at hinj
  have hφi : Function.Injective φ := fun a b hab => by
    refine AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) (hinj ?_)
    change AddMonoidAlgebra.mapDomainBialgHom k φ _ = AddMonoidAlgebra.mapDomainBialgHom k φ _
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapDomainBialgHom_single, hab]
  have hv : φ (φ (0, 1), -φ (1, 0)) = φ 0 := by
    have : ((φ (0, 1), -φ (1, 0)) : ℤ × ℤ) = φ (0, 1) • (1, 0) + (-φ (1, 0)) • (0, 1) := by
      ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.fst_add,
        Prod.snd_add, add_zero, zero_add]
    rw [this, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, map_zero]
    ring
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp (hφi hv)
  have h10 : ((1, 0) : ℤ × ℤ) = 0 := hφi (by rw [map_zero]; exact neg_eq_zero.mp h2)
  exact one_ne_zero (congrArg Prod.fst h10)⟩

/-- `GL₂` over a domain is split reductive, with the root datum of `GL₂`
(roots `±(e₁ - e₂)`, coroots `±(1, -1)`); every clause is exercised with a nonempty root set. -/
theorem nonempty_splitReductiveGroup_gl2 (k : Type) [CommRing k] [IsDomain k] :
    Nonempty (SplitReductiveGroup k (GL2.GL2 k) Bool GL2.XG (ℤ × ℤ)) := ⟨GL2.gl2Split⟩

/-- In a split structure of `GL₂` on the diagonal torus the character
`det = e₁ + e₂` is trivial on every coroot, as the root subgroups of `α` and `-α` have determinant
`1`. The datum with the same roots and coroots `±(2, 0)` is thereby excluded. -/
theorem gl2_coroot_det
    (G : SplitReductiveGroup ℚ (GL2.GL2 ℚ) Bool GL2.XG (ℤ × ℤ))
    (hG : G.torus = GL2.torusGL2 ℚ) (i : Bool) :
    G.rootDatum.coroot' i GL2.e₁ + G.rootDatum.coroot' i GL2.e₂ = 0 := by
  obtain ⟨u, -, hc, -⟩ := G.exists_rootHom
  have h := hc i
  rw [mul_inv_eq_iff_eq_mul] at h
  let D : Points ℚ (GL2.GL2 ℚ) (LaurentPolynomial ℚ) → LaurentPolynomial ℚ := fun p =>
    p.val.ofConv (GL2.x 0 0 * GL2.x 1 1 - GL2.x 0 1 * GL2.x 1 0)
  have hmul : ∀ p q, D (p * q) = D p * D q := fun p q => by
    simp only [D, map_sub, map_mul, GL2.mul_val, Fin.sum_univ_two]
    ring
  have hroot : ∀ v y, ∃ c : ℚ, c ≠ 0 ∧ D (rootPoint v y) = algebraMap ℚ _ c := fun v y => by
    obtain ⟨c, hc0, hcv⟩ := Polynomial.isUnit_iff.mp
      (IsUnit.map v (IsUnit.of_mul_eq_one GL2.dinv GL2.det_mul_dinv))
    exact ⟨c, hc0.ne_zero, by simp only [D, GL2.rootPoint_val, ← hcv, Polynomial.aeval_C]⟩
  have hconst : ∀ v y z, D (rootPoint v y) = D (rootPoint v z) := fun v y z => by
    simp only [D, GL2.rootPoint_val]
    obtain ⟨c, -, hcv⟩ := Polynomial.isUnit_iff.mp
      (IsUnit.map v (IsUnit.of_mul_eq_one GL2.dinv GL2.det_mul_dinv))
    rw [← hcv, Polynomial.aeval_C, Polynomial.aeval_C]
  have hD := congrArg D h
  simp only [hmul] at hD
  rw [hconst (u i) (universalUnit ℚ : LaurentPolynomial ℚ) 1,
    hconst (u (G.rootDatum.reflectionPerm i i)) (-(↑(universalUnit ℚ)⁻¹ : LaurentPolynomial ℚ))
      (-1)] at hD
  have hne : D (rootPoint (u i) 1) * D (rootPoint (u (G.rootDatum.reflectionPerm i i)) (-1)) *
      D (rootPoint (u i) 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
      (obtain ⟨c, hc0, hcv⟩ := hroot _ _
       rw [hcv]
       exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hc0)
  have ht := mul_right_cancel₀ hne (hD.symm.trans (one_mul _).symm)
  rw [hG] at ht
  simp only [D, map_sub, map_mul, GL2.torusPoint_val, GL2.torusAlgHom_x] at ht
  have hval : ∀ y : ℤ, (((universalUnit ℚ) ^ y : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) =
      LaurentPolynomial.T y := fun y => by
    rw [show universalUnit ℚ = (AddMonoidAlgebra.of ℚ ℤ).toHomUnits (Multiplicative.ofAdd 1) from
      Units.ext rfl, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  simp only [cocharacterPoint, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    AddMonoidAlgebra.lift_single, MonoidHom.coe_comp, AddMonoidHom.coe_toMultiplicative,
    LinearMap.toAddMonoidHom_coe, Function.comp_apply, toAdd_ofAdd, zpowersHom_apply,
    Units.coeHom_apply, one_smul, map_zero, mul_zero, sub_zero, hval, ← LaurentPolynomial.T_add]
    at ht
  exact AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ))
    (ht.trans AddMonoidAlgebra.one_def)

open GL2 in
/-- A root subgroup moves with its own weight: the lower unitriangular map is no root
homomorphism for `e₁ - e₂`, so no pinning of `GL₂` may send the simple root there. -/
theorem not_isRootHom_lower :
    ¬ IsRootHom (torusGL2 ℚ : GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ XG) αGL (rootHomGL2 ℚ false) := by
  rintro ⟨-, -, h⟩
  rw [mul_inv_eq_iff_eq_mul] at h
  have h10 := congrArg (fun p : Points ℚ (GL2 ℚ) _ => p.val.ofConv (x 1 0)) h
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x,
    rootHomGL2_false_x] at h10
  simp [universalTorusPoint, AddMonoidAlgebra.lift_single] at h10
  have := congrArg (Polynomial.coeff · 1) h10
  simp [Polynomial.coeff_mul_X, AddMonoidAlgebra.single_mul_single] at this
  have h2 := LinearMap.congr_fun
    (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ)) this) (1, 0)
  simp [e₁, e₂] at h2

open Polynomial in
attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra in
/-- A subgroup that commutes with the torus is no root subgroup: for the trivial map of `𝔾_m` to
`𝔾_a`, the identity of `𝔾_a` is no root homomorphism of weight `1`. -/
theorem not_isRootHom_fixed :
    ¬ IsRootHom ((Algebra.ofId ℚ (AddMonoidAlgebra ℚ ℤ)).comp (aeval (0 : ℚ))) (1 : ℤ)
      (AlgHom.id ℚ ℚ[X]) := by
  rintro ⟨-, -, h⟩
  have h1 : ∀ t : Multiplicative ℤ →* Polynomial (AddMonoidAlgebra ℚ ℤ),
      torusPoint ((Algebra.ofId ℚ (AddMonoidAlgebra ℚ ℤ)).comp (aeval (0 : ℚ))) t = 1 := fun t => by
    refine Units.ext (WithConv.ofConv_injective (Polynomial.algHom_ext ?_))
    change AddMonoidAlgebra.lift ℚ _ ℤ t (Algebra.ofId ℚ _ (aeval (0 : ℚ) (X : ℚ[X]))) =
      algebraMap ℚ _ (HopfPoint.AdditiveGroup.counitAlgHom ℚ X)
    simp [HopfPoint.AdditiveGroup.counitAlgHom]
  rw [h1, one_mul, inv_one, mul_one] at h
  have h2 := congrArg (fun p : Points ℚ ℚ[X] _ => p.val.ofConv X) h
  change aeval X ((AlgHom.id ℚ ℚ[X]) X) = aeval _ ((AlgHom.id ℚ ℚ[X]) X) at h2
  simp [universalTorusPoint] at h2
  have h3 := Polynomial.C_injective (h2.trans Polynomial.C_1.symm)
  exact absurd (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ))
    (h3.trans AddMonoidAlgebra.one_def)) one_ne_zero

/-- A disconnected group has no split structure: `𝔾_m × μ₂` with no roots and the torus of rank
one is excluded, although that torus is open in it. -/
theorem isEmpty_splitReductiveGroup_gm_muTwo :
    IsEmpty (SplitReductiveGroup ℚ (AddMonoidAlgebra ℚ (ℤ × ZMod 2)) Empty ℤ ℤ) := ⟨fun G => by
  obtain ⟨φ, hφ⟩ := AddMonoidAlgebra.mapDomainBialgHomEquiv.surjective G.torus
  have hinj := torus_injective_of_isEmpty G
  rw [← hφ] at hinj
  have h2 : φ (0, 1) + φ (0, 1) = 0 := by rw [← map_add]; exact map_zero φ
  have h0 : φ (0, 1) = φ 0 := by rw [map_zero]; omega
  have h := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ))
    (hinj (a₁ := AddMonoidAlgebra.single ((0, 1) : ℤ × ZMod 2) 1)
      (a₂ := AddMonoidAlgebra.single 0 1) (by
      change AddMonoidAlgebra.mapDomainBialgHom ℚ φ _ = AddMonoidAlgebra.mapDomainBialgHom ℚ φ _
      rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapDomainBialgHom_single,
        h0]))
  exact one_ne_zero (congrArg Prod.snd h)⟩

/-- `GL₂` has exactly the two roots `±(e₁ - e₂)`. -/
theorem gl2Split_roots (k : Type) [CommRing k] [IsDomain k] :
    (GL2.gl2Split (k := k)).roots = {GL2.αGL, -GL2.αGL} := by
  ext χ
  simp only [SplitReductiveGroup.roots, GL2.gl2Split, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff, Bool.exists_bool, GL2.gl2Datum_root, Bool.false_eq_true, if_false,
    if_true]
  exact ⟨fun h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm),
    fun h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

/-- The split torus has no roots. -/
theorem splitTorus_roots (k : Type) [CommRing k] : (splitTorus k).roots = ∅ := by
  ext x
  simp only [SplitReductiveGroup.roots, Set.mem_range, IsEmpty.exists_iff,
    Set.mem_empty_iff_false]

open Pointwise in
/-- Every root is positive or negative: `ᴳR = ᴳR_+ ∪ -ᴳR_+`. -/
theorem roots_eq_positiveRoots_union_neg {k H : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base) :
    G.roots = G.positiveRoots b ∪ -G.positiveRoots b := by
  let := G.rootDatum.indexNeg
  have hneg : ∀ i, G.rootDatum.root (-i) = -G.rootDatum.root i := fun i => by
    simp only [indexNeg_neg, root_reflectionPerm, reflection_apply_self]
  ext x
  simp only [SplitReductiveGroup.roots, SplitReductiveGroup.positiveRoots, Set.mem_range,
    Set.mem_union, Set.mem_neg, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Base.IsPos.or_neg b i with h | h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨-i, h, hneg i⟩
  · rintro (⟨i, -, rfl⟩ | ⟨i, -, hi⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨-i, by rw [hneg, hi, neg_neg]⟩

open Pointwise in
/-- No root is both positive and negative: `ᴳR_+ ∩ -ᴳR_+ = ∅`. -/
theorem disjoint_positiveRoots_neg {k H : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base) :
    Disjoint (G.positiveRoots b) (-G.positiveRoots b) := by
  let := G.rootDatum.indexNeg
  have hneg : ∀ i, G.rootDatum.root (-i) = -G.rootDatum.root i := fun i => by
    simp only [indexNeg_neg, root_reflectionPerm, reflection_apply_self]
  rw [Set.disjoint_left]
  rintro x ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
  obtain rfl : j = -i := G.rootDatum.root.injective (by rw [hji, hneg])
  exact (Base.IsPos.neg_iff_not b i).mp hj hi

/-- The set of all roots is never a positive system (for a nonempty root system). -/
theorem not_isPositiveSystem_univ {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Nonempty ι] :
    ¬ P.IsPositiveSystem Set.univ := by
  let := P.indexNeg
  rintro ⟨b, hb⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : i ∈ {j | b.IsPos j} := hb ▸ Set.mem_univ i
  have h2 : -i ∈ {j | b.IsPos j} := hb ▸ Set.mem_univ (-i)
  exact (Base.IsPos.neg_iff_not b i).mp h2 h1

/-- `{α_1}` is a positive system of `A₁`. -/
theorem rankOne_isPositiveSystem : rankOne.IsPositiveSystem {1} :=
  ⟨rankOneBase, by
    ext u; simp only [Set.mem_singleton_iff, rankOneBase_isPos_iff, Set.ofPred_eq_eq_singleton]⟩

/-- The coweight `h = 0` cuts out no positive roots (the inequality is strict). -/
theorem positiveSystemOf_zero {ι R M N : Type*} [CommRing R] [Preorder R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) :
    P.positiveSystemOf (0 : N) = ∅ := by
  ext i
  simp only [positiveSystemOf, map_zero, lt_self_iff_false, Set.ofPred_false,
    Set.mem_empty_iff_false]

/-- For regular `h`, exactly one of `α`, `-α` is positive. -/
theorem neg_mem_positiveSystemOf_iff {ι R M N : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) {h : N} (hreg : P.IsRegularCoweight h) (i : ι) :
    P.reflectionPerm i i ∈ P.positiveSystemOf h ↔ i ∉ P.positiveSystemOf h := by
  simp only [positiveSystemOf, Set.mem_ofPred_eq, root_reflectionPerm,
    reflection_apply_self, map_neg, LinearMap.neg_apply, Left.neg_pos_iff, not_lt]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (hreg i)⟩

/-- In `A₁`, `h = 1` cuts out `{α_1}`, the positive roots of the base `{α_1}`. -/
theorem rankOne_positiveSystemOf_one : rankOne.positiveSystemOf (1 : ℚ) = {1} := by
  ext u
  rcases units_cases u with rfl | rfl <;>
    simp only [positiveSystemOf, rankOne_root, rankOne_pairing, mul_one, Nat.ofNat_pos,
      mul_pos_iff_of_pos_left, Int.cast_pos, Set.mem_ofPred_eq, Units.val_neg, Units.val_one,
      Int.reduceNeg, Int.neg_pos, Int.reduceLT, zero_lt_one, Set.mem_singleton_iff,
      Units.ext_iff, reduceCtorEq]

/-- `0` lies in the (closed) dominant chamber. -/
theorem zero_mem_dominantChamber {ι R M N : Type*} [CommRing R] [CharZero R] [Preorder R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    (b : P.Base) : (0 : N) ∈ b.dominantChamber := by
  intro i _; simp only [map_zero, le_refl]

/-- In `A₁`, `α^∨ = 1` is dominant and `-α^∨` is not. -/
theorem rankOne_dominantChamber : (1 : ℚ) ∈ rankOneBase.dominantChamber ∧
    (-1 : ℚ) ∉ rankOneBase.dominantChamber := by
  refine ⟨fun i hi => ?_, fun h => ?_⟩
  · obtain rfl := (rankOneBase_isPos_iff i).mp hi; norm_num
  · have := h 1 ((rankOneBase_isPos_iff 1).mpr rfl); norm_num at this

/-- For the torus (no roots) every cocharacter is dominant. -/
theorem emptyPairing_dominantChamber (b : (emptyPairing ℤ).Base) :
    b.dominantChamber = Set.univ := by
  ext l; simp only [Set.mem_univ, iff_true]; intro i; exact i.elim

/-- The cocharacter `2 ∈ X_•(𝔾_m)` is `t ↦ t²`: it sends the character `n` to `2n`. -/
theorem splitTorus_cocharacter_two (k : Type) [CommRing k] (n : ℤ) :
    (splitTorus k).cocharacter 2 (AddMonoidAlgebra.single n 1) =
      AddMonoidAlgebra.single (n * 2) 1 := by
  show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1

/-- The split torus has a pinning (no simple roots). -/
theorem nonempty_pinning_splitTorus (k : Type) [CommRing k] : Nonempty (splitTorus k).Pinning :=
  ⟨⟨emptyBase ℤ, fun i => i.1.elim, fun i => i.1.elim⟩⟩

/-- The pinning of the split torus is unique: a pinning carries no data beyond `B` and the `u_α`. -/
theorem subsingleton_pinning_splitTorus (k : Type) [CommRing k] :
    Subsingleton (splitTorus k).Pinning := ⟨fun p q => by
  obtain ⟨⟨s, _, _, _, _⟩, u, _⟩ := p
  obtain ⟨⟨t, _, _, _, _⟩, v, _⟩ := q
  obtain rfl : s = t := by ext i; exact i.elim
  obtain rfl : u = v := funext fun i => i.1.elim
  rfl⟩

/-- `GL₂` (over a domain) has a pinning: the upper triangular Borel and
`u_α(y) = [[1, y], [0, 1]]`, a root homomorphism for the simple root `e₁ - e₂`. -/
theorem nonempty_pinning_gl2 (k : Type) [CommRing k] [IsDomain k] :
    Nonempty (GL2.gl2Split (k := k)).Pinning := ⟨GL2.gl2Pinning⟩

/-- A pinning's `u_α` is a closed immersion: it is never the constant map `x ↦ 1` (the
comorphism `H → k → k[x]` through the counit). -/
theorem Pinning.rootHom_ne_const {k H ι X Y : Type} [CommRing k] [Nontrivial k] [CommRing H]
    [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y} (p : G.Pinning)
    (i : p.base.support) :
    p.rootHom i ≠ (Algebra.ofId k (Polynomial k)).comp (Bialgebra.counitAlgHom k H) := by
  intro h
  obtain ⟨c, hc⟩ := (p.isRootHom i).1 Polynomial.X
  rw [h, AlgHom.comp_apply, Algebra.ofId_apply, Polynomial.algebraMap_eq] at hc
  have := congrArg (Polynomial.coeff · 1) hc
  simp only [Polynomial.coeff_C, Polynomial.coeff_X_one, one_ne_zero, if_false] at this
  exact zero_ne_one this

/-- `𝔾_{m,ℤ}` is a Chevalley group scheme for the root datum of `𝔾_m`. -/
theorem nonempty_chevalleyGroupScheme_torus :
    Nonempty (ChevalleyGroupScheme.{0} (emptyPairing ℤ)) :=
  ⟨⟨AddMonoidAlgebra ℤ ℤ, splitTorus ℤ, rfl⟩⟩

/-- Uniqueness for `GL_1 = 𝔾_m`: every Chevalley group scheme for the root datum of
`𝔾_m` is `𝔾_{m,ℤ}`, i.e. `ℤ[G] ≅ ℤ[ℤ]`; this excludes `𝔾_m²` and any second scheme. -/
theorem chevalleyGroupScheme_torus_unique (G : ChevalleyGroupScheme.{0} (emptyPairing ℤ)) :
    Nonempty (G.H ≃ₐ[ℤ] AddMonoidAlgebra ℤ ℤ) :=
  ⟨AlgEquiv.ofBijective (G.split.torus : G.H →ₐ[ℤ] AddMonoidAlgebra ℤ ℤ)
    ⟨torus_injective_of_isEmpty G.split, G.split.torus_surjective⟩⟩

/-- The cocharacters of the torus of a Chevalley group scheme are those of its root datum `P`:
`y` sends a character `x` to the character `⟨x, y⟩` of `𝔾_m`. -/
theorem chevalleyGroupScheme_cocharacter {ι X Y : Type} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] (P : RootDatum ι X Y)
    (G : ChevalleyGroupScheme.{0} P) (x : X) (y : Y) :
    G.split.cocharacter y (AddMonoidAlgebra.single x 1) =
      AddMonoidAlgebra.single (P.toLinearMap x y) 1 := by
  rw [show P.toLinearMap x y = G.split.rootDatum.toLinearMap x y by rw [G.rootDatum_eq]]
  exact AddMonoidAlgebra.mapDomain_single

/-- The base change `G_k = k ⊗_ℤ ℤ[G_ℤ]` of a Chevalley group scheme is a Hopf `k`-algebra. -/
noncomputable example {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] {P : RootDatum ι X Y}
    (G : ChevalleyGroupScheme.{0} P) (k : Type) [CommRing k] :
    HopfAlgebra k (G.BaseChange k) := inferInstance

/-- The base change of `𝔾_{m,ℤ}` is a Hopf `k`-algebra, i.e. `G_k` is a group scheme over `k`. -/
theorem nonempty_hopfAlgebra_baseChange_torus (k : Type) [CommRing k] :
    Nonempty (HopfAlgebra k
      (ChevalleyGroupScheme.BaseChange ⟨AddMonoidAlgebra ℤ ℤ, splitTorus ℤ, rfl⟩ k)) :=
  ⟨inferInstance⟩

/-- `-ρ` is anti-dominant (here `ρ = 1`, `⟨-ρ, α^∨⟩ = -1`). -/
theorem rankOne_isAntidominant_neg_rho : rankOneBase.IsAntidominant (-1 : ℚ) := by
  intro i hi n
  obtain rfl := (rankOneBase_isPos_iff i).mp hi
  push_cast
  simp only [map_neg, rankOne_coroot, Units.val_one, Int.cast_one, LinearMap.neg_apply,
    rankOne_pairing, mul_one, ne_eq]
  linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]

/-- A non-integral weight with positive pairing (`⟨1/2, α^∨⟩ = 1/2`) is anti-dominant. -/
theorem rankOne_isAntidominant_half : rankOneBase.IsAntidominant (1 / 2 : ℚ) := by
  intro i hi n
  obtain rfl := (rankOneBase_isPos_iff i).mp hi
  push_cast
  simp only [one_div, rankOne_coroot, Units.val_one, Int.cast_one, rankOne_pairing, mul_one,
    ne_eq]
  linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]

/-- `ρ` is not anti-dominant (`⟨ρ, α^∨⟩ = 1`). -/
theorem rankOne_not_isAntidominant_rho : ¬ rankOneBase.IsAntidominant (1 : ℚ) :=
  fun h => h 1 ((rankOneBase_isPos_iff 1).mpr rfl) 0 (by
    simp only [rankOne_coroot, Units.val_one, Int.cast_one, rankOne_pairing, mul_one, zero_add,
      Nat.cast_one])

lemma rankOne_dominanceLE_iff (m l : ℚ) :
    rankOneBase.DominanceLE m l ↔ ∃ n : ℕ, (n : ℚ) = l - m := by
  simp only [Base.DominanceLE, rankOne_coroot, rankOne_posCoroots,
    AddSubmonoid.mem_closure_singleton, nsmul_eq_mul, mul_one]

/-- `0 ≤ α^∨` in the dominance order. -/
theorem rankOne_dominanceLE_zero_one : rankOneBase.DominanceLE 0 1 :=
  (rankOne_dominanceLE_iff 0 1).mpr ⟨1, by norm_num⟩

/-- `α^∨ ≰ 0`: the order is not symmetric. -/
theorem rankOne_not_dominanceLE_one_zero : ¬ rankOneBase.DominanceLE 1 0 := by
  rw [rankOne_dominanceLE_iff]; rintro ⟨n, hn⟩; linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]

/-- `0 ≰ α^∨/2`: differences must be sums of coroots, not positive real multiples. -/
theorem rankOne_not_dominanceLE_zero_half : ¬ rankOneBase.DominanceLE 0 (1 / 2) := by
  rw [rankOne_dominanceLE_iff]; rintro ⟨n, hn⟩
  rcases n with _ | n
  · norm_num at hn
  · push_cast at hn; linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]

/-- The split torus `𝔾_m` over `ℚ` with no roots: the degenerate split reductive group on record
(the root homomorphism and coroot clauses are empty, and the big cell is the torus itself). -/
def torusSplitRat : SplitReductiveGroup ℚ (AddMonoidAlgebra ℚ ℤ) Empty ℤ ℤ :=
  splitTorus ℚ

/-- The pinning of the split torus `𝔾_m`: no simple roots, so no root homomorphisms. It is the
degenerate pinning on record: with no simple root the isomorphism clause `𝔾_a ≅ U_α` is empty. -/
def torusPin : torusSplitRat.Pinning :=
  ⟨emptyBase ℤ, fun i => i.1.elim, fun i => i.1.elim⟩

/-- `𝔾_{m,ℤ}` as the Chevalley group scheme of the empty root datum on `(ℤ, ℤ)`: the degenerate
Chevalley group scheme on record (no roots, the torus is the whole group). -/
def torusChev : ChevalleyGroupScheme.{0} (emptyPairing ℤ) :=
  ⟨AddMonoidAlgebra ℤ ℤ, splitTorus ℤ, rfl⟩

/-- `GL₂` over `ℚ`, with coordinate ring `ℚ[x₀₀, x₀₁, x₁₀, x₁₁, det⁻¹]`, is a split reductive
group: the diagonal torus `T = Spec ℚ[X]` with `X = Hom(ℤ², ℤ)`, roots `±(e₁ - e₂)`, coroots
`±(1, -1)`, root homomorphisms `u_α(y) = [[1, y], [0, 1]]` and `u_{-α}(y) = [[1, 0], [y, 1]]`,
and the big cell `D(x₀₀ det) ≅ U⁻ × T × U⁺`. -/
def gl2SplitRat : SplitReductiveGroup ℚ (GL2.GL2 ℚ) Bool GL2.XG (ℤ × ℤ) :=
  GL2.gl2Split

/-- The pinning of `GL₂` over `ℚ`: the upper triangular Borel `B ⊇ T` (base `{e₁ - e₂}`) and
`u_α(y) = [[1, y], [0, 1]]` for the simple root `α = e₁ - e₂`. -/
def gl2Pin : gl2SplitRat.Pinning :=
  GL2.gl2Pinning

/-- The Chevalley group scheme `GL_{2,ℤ} = Spec ℤ[x_ij, det⁻¹]` for the root datum of `GL₂`. -/
def gl2Chev : ChevalleyGroupScheme.{0} GL2.gl2Datum :=
  ⟨GL2.GL2 ℤ, GL2.gl2Split, rfl⟩

/-- Over any domain, the diagonal torus of `GL₂` is a proper closed subgroup: `x₀₁ ≠ 0` in
`k[GL₂]` (it maps to `y` under `u_α`) but `x₀₁` vanishes on `T`. -/
theorem gl2_torus_not_injective (k : Type) [CommRing k] [IsDomain k] :
    ¬ Function.Injective (GL2.gl2Split (k := k)).torus := by
  intro h
  have h0 : (GL2.gl2Split (k := k)).torus (GL2.x 0 1) = (GL2.gl2Split (k := k)).torus 0 := by
    rw [map_zero]
    exact GL2.torusAlgHom_x 0 1
  have hx := congrArg (GL2.rootHomGL2 k true) (h h0)
  rw [GL2.rootHomGL2_true_x, map_zero] at hx
  exact Polynomial.X_ne_zero hx

/-- Identification of `gl2SplitRat` on points: a point `t ∈ T(R) = Hom(X, Rˣ)` of the torus is
the diagonal matrix `diag(t(e₁), t(e₂))` of `GL₂(R)`. -/
theorem gl2SplitRat_torusPoint {R : Type} [CommRing R] [Algebra ℚ R]
    (t : Multiplicative GL2.XG →* R) (i j : Fin 2) :
    (torusPoint (gl2SplitRat.torus : GL2.GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ GL2.XG) t).val.ofConv
      (GL2.x i j) =
      ![![t (Multiplicative.ofAdd GL2.e₁), 0], ![0, t (Multiplicative.ofAdd GL2.e₂)]] i j := by
  rw [show gl2SplitRat.torus = GL2.torusGL2 ℚ from rfl, GL2.torusPoint_val, GL2.torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      AddMonoidAlgebra.lift_single, one_smul, map_zero]

/-- The torus of `GL₂` is closed and of rank two. -/
theorem gl2SplitRat_split_torus :
    Function.Surjective gl2SplitRat.torus ∧ Module.finrank ℤ GL2.XG = 2 := by
  refine ⟨GL2.torus_surjective, ?_⟩
  rw [Module.finrank_eq_card_basis (Module.Basis.finTwoProd ℤ).dualBasis, Fintype.card_fin]

/-- Separation from the degenerate `torusSplitRat`: `gl2SplitRat` has the two roots `±(e₁ - e₂)` and
its torus is a proper subgroup, whereas `torusSplitRat` has no roots and its torus is all of `G`. -/
theorem gl2SplitRat_ne_degenerate :
    gl2SplitRat.roots = {GL2.αGL, -GL2.αGL} ∧ ¬ Function.Injective gl2SplitRat.torus ∧
      torusSplitRat.roots = ∅ ∧ Function.Injective torusSplitRat.torus :=
  ⟨gl2Split_roots ℚ, gl2_torus_not_injective ℚ, splitTorus_roots ℚ,
    torus_injective_of_isEmpty torusSplitRat⟩

/-- Identification of `gl2Pin` on points: its only simple root is `α = e₁ - e₂`, and
`u_α(y) ∈ GL₂(R)` is the upper unitriangular matrix `[[1, y], [0, 1]]`. -/
theorem gl2Pin_rootPoint {R : Type} [CommRing R] [Algebra ℚ R] (y : R) (i j : Fin 2) :
    gl2Pin.base.support = {true} ∧
      (rootPoint (gl2Pin.rootHom ⟨true, Finset.mem_singleton_self true⟩) y).val.ofConv
        (GL2.x i j) = ![![1, y], ![0, 1]] i j := by
  refine ⟨rfl, ?_⟩
  rw [GL2.rootPoint_val,
    show gl2Pin.rootHom ⟨true, Finset.mem_singleton_self true⟩ = GL2.rootHomGL2 ℚ true from rfl,
    GL2.rootHomGL2_true_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_zero, map_one, Polynomial.aeval_X]

/-- The positive roots of the base of `gl2Pin` are `{e₁ - e₂}`. Their sum `2ρ` is
the character `e₁ - e₂`. -/
theorem gl2Pin_positiveRoots : gl2SplitRat.positiveRoots gl2Pin.base = {GL2.αGL} := by
  ext χ
  simp only [SplitReductiveGroup.positiveRoots, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h => ⟨true, (GL2.gl2Base_isPos_iff true).mpr rfl, h ▸ rfl⟩⟩
  rintro ⟨i, hi, rfl⟩
  obtain rfl := (GL2.gl2Base_isPos_iff i).mp hi
  rfl

/-- A pinning takes the root subgroup of the simple root itself: no pinning of `GL₂` in which
`e₁ - e₂` is simple sends it to the lower unitriangular matrices, the root subgroup of `e₂ - e₁`. -/
theorem pinning_rootHom_ne_lower (p : gl2SplitRat.Pinning) (h : true ∈ p.base.support) :
    p.rootHom ⟨true, h⟩ ≠ GL2.rootHomGL2 ℚ false := fun e => by
  have hr := p.isRootHom ⟨true, h⟩
  rw [e] at hr
  exact not_isRootHom_lower hr

/-- Separation from the degenerate `torusPin`: `gl2Pin` has a simple root, while every pinning of
`torusSplitRat` has none. -/
theorem gl2Pin_ne_degenerate :
    gl2Pin.base.support.Nonempty ∧ ∀ p : torusSplitRat.Pinning, p.base.support = ∅ :=
  ⟨⟨true, Finset.mem_singleton_self true⟩, fun p => by ext i; exact i.elim⟩

theorem gl2Chev_identification :
    gl2Chev.H = GL2.GL2 ℤ ∧ gl2Chev.split.roots = {GL2.αGL, -GL2.αGL} :=
  ⟨rfl, gl2Split_roots ℤ⟩

/-- `k ⊗_ℤ ℤ[GL₂]` is a Hopf `k`-algebra. -/
theorem gl2Chev_baseChange (k : Type) [CommRing k] :
    Nonempty (HopfAlgebra k (gl2Chev.BaseChange k)) :=
  ⟨inferInstance⟩

/-- Separation from the degenerate `torusChev`: `torusChev` is its own torus (`ℤ[G] → ℤ[X]` is
injective), while `GL_{2,ℤ}` has roots and its torus is a proper subgroup. -/
theorem gl2Chev_ne_degenerate :
    gl2Chev.split.roots.Nonempty ∧ ¬ Function.Injective gl2Chev.split.torus ∧
      Function.Injective torusChev.split.torus :=
  ⟨⟨GL2.αGL, by rw [(gl2Chev_identification).2]; exact Set.mem_insert _ _⟩,
    gl2_torus_not_injective ℤ, torus_injective_of_isEmpty torusChev.split⟩

/-- For `GL₂` with `T` the diagonal matrices, the
cocharacter `y ∈ Y = ℤ²` sends `x ∈ Rˣ = 𝔾_m(R)` to the diagonal matrix `diag(x^{y₁}, x^{y₂})`. -/
theorem gl2SplitRat_cocharacterPoint {R : Type} [CommRing R] [Algebra ℚ R] (y : ℤ × ℤ)
    (x : Rˣ) (i j : Fin 2) :
    (torusPoint (gl2SplitRat.torus : GL2.GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ GL2.XG)
      (cocharacterPoint (gl2SplitRat.rootDatum.toLinearMap.flip y) x)).val.ofConv (GL2.x i j) =
      ![![((x ^ y.1 : Rˣ) : R), 0], ![0, ((x ^ y.2 : Rˣ) : R)]] i j := by
  rw [show gl2SplitRat.torus = GL2.torusGL2 ℚ from rfl, GL2.torusPoint_val, GL2.torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp only [cocharacterPoint, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, AddMonoidAlgebra.lift_single, MonoidHom.coe_comp,
      AddMonoidHom.coe_toMultiplicative, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
      toAdd_ofAdd, LinearMap.flip_apply, zpowersHom_apply, Units.coeHom_apply, one_smul,
      map_zero] <;>
    rfl

/-- The big-cell clause of `gl2SplitRat` at explicit data: with `U⁻ = U_{-α}` (the list
`[false]`) and `U⁺ = U_α` (the list `[true]`), the product `U⁻ × T × U⁺ → GL₂` is an open
immersion onto a dense principal open; `f` is not named. -/
theorem gl2SplitRat_bigCell :
    IsDenseBasicOpenImmersion (bigCellMap
      (gl2SplitRat.torus : GL2.GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ GL2.XG) (GL2.rootHomGL2 ℚ)
      [false] [true]) :=
  GL2.bigCell_isDense

/-- The root homomorphism `u'(y) = [[1, 2y], [0, 1]]` of `GL₂` over `ℚ`, a second choice of
isomorphism `𝔾_a ≅ U_α` for the simple root `α = e₁ - e₂`. -/
def rootHomTwo : GL2.GL2 ℚ →ₐ[ℚ] Polynomial ℚ :=
  GL2.liftGL2 ![![1, Polynomial.C 2 * Polynomial.X], ![0, 1]] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero,
      isUnit_one])

/-- The matrix coefficients of `rootHomTwo`: `x_{ij} ↦ [[1, 2y], [0, 1]]_{ij}`. -/
lemma rootHomTwo_x (i j : Fin 2) :
    rootHomTwo (GL2.x i j) = ![![1, Polynomial.C 2 * Polynomial.X], ![0, 1]] i j := by
  rw [rootHomTwo, GL2.liftGL2_x]

/-- `u'(y) = [[1, 2y], [0, 1]]` is a root homomorphism for `α = e₁ - e₂`: a closed immersion
(`2` is a unit of `ℚ`), additive, and `t u'(y) t⁻¹ = u'(α(t) y)`. -/
lemma isRootHom_rootHomTwo :
    IsRootHom (GL2.torusGL2 ℚ : GL2.GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ GL2.XG)
      (GL2.gl2Datum.root true) rootHomTwo := by
  refine ⟨fun p => ⟨Polynomial.aeval ((2 : ℚ)⁻¹ • GL2.x 0 1) p, ?_⟩, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, map_smul, rootHomTwo_x]
    have h : (2 : ℚ)⁻¹ • (Polynomial.C 2 * Polynomial.X : Polynomial ℚ) = Polynomial.X := by
      rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ two_ne_zero, Polynomial.C_1, one_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h]
    exact Polynomial.aeval_X_left_apply p
  · refine GL2.point_ext fun i j => ?_
    simp only [GL2.mul_val, Fin.sum_univ_two, GL2.rootPoint_val]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, rootHomTwo_x, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_one, map_zero, map_mul, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Polynomial.aeval_X, mul_one, one_mul, mul_zero, zero_mul,
        add_zero, zero_add] <;>
      ring1
  · rw [mul_inv_eq_iff_eq_mul]
    refine GL2.point_ext fun i j => ?_
    have hα : universalTorusPoint ℚ GL2.XG (Multiplicative.ofAdd (GL2.gl2Datum.root true)) *
        universalTorusPoint ℚ GL2.XG (Multiplicative.ofAdd GL2.e₂) =
        universalTorusPoint ℚ GL2.XG (Multiplicative.ofAdd GL2.e₁) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      simp only [GL2.gl2Datum_root, ↓reduceIte, sub_add_cancel]
    simp only [GL2.mul_val, Fin.sum_univ_two, GL2.rootPoint_val, GL2.torusPoint_val,
      GL2.torusAlgHom_x]
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        AddMonoidAlgebra.lift_single, one_smul, rootHomTwo_x, map_one, map_zero, map_mul,
        Polynomial.aeval_C, Polynomial.algebraMap_apply, AddMonoidAlgebra.coe_algebraMap,
        Algebra.algebraMap_self, RingHom.coe_id, Function.comp_apply, id_eq, Polynomial.aeval_X,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at hα ⊢ <;>
      first | ring1 |
        linear_combination -(Polynomial.C (AddMonoidAlgebra.single 0 2) * Polynomial.X) * hα

/-- A second pinning of `gl2SplitRat`: the same Borel (base `{e₁ - e₂}`) as `gl2Pin`, with the
root homomorphism `u'(y) = [[1, 2y], [0, 1]]`. -/
def gl2PinTwo : gl2SplitRat.Pinning :=
  ⟨GL2.gl2Base, fun _ => rootHomTwo, fun i => by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = true := Finset.mem_singleton.mp hi
    exact isRootHom_rootHomTwo⟩

/-- The image of `x₀₁` under the root homomorphism of a pinning of `gl2SplitRat` at the root
`e₁ - e₂`, or `0` if that root is not simple for the pinning. -/
def pinX01 (p : gl2SplitRat.Pinning) : Polynomial ℚ :=
  if h : true ∈ p.base.support then p.rootHom ⟨true, h⟩ (GL2.x 0 1) else 0

/-- `gl2Pin` sends `x₀₁` to `y`. -/
lemma pinX01_gl2Pin : pinX01 gl2Pin = Polynomial.X := by
  rw [pinX01, dif_pos (show true ∈ gl2Pin.base.support from Finset.mem_singleton_self true)]
  exact GL2.rootHomGL2_true_x 0 1

/-- `gl2PinTwo` sends `x₀₁` to `2y`. -/
lemma pinX01_gl2PinTwo : pinX01 gl2PinTwo = Polynomial.C 2 * Polynomial.X := by
  rw [pinX01, dif_pos (show true ∈ gl2PinTwo.base.support from Finset.mem_singleton_self true)]
  exact rootHomTwo_x 0 1

/-- The two pinnings `gl2Pin` and `gl2PinTwo` of `GL₂` are different: the choice of `𝔾_a ≅ U_α`
is data beyond the Borel. -/
theorem gl2Pin_ne_gl2PinTwo : gl2Pin ≠ gl2PinTwo := fun h => by
  have h1 := congrArg (Polynomial.coeff · 1)
    ((pinX01_gl2Pin.symm.trans (congrArg pinX01 h)).trans pinX01_gl2PinTwo)
  simp only [Polynomial.coeff_X_one, Polynomial.coeff_C_mul, mul_one] at h1
  norm_num at h1

/-- Separation on the pinning data: `gl2SplitRat` has more than one pinning (the isomorphisms
`𝔾_a ≅ U_α` are a real choice), while `torusSplitRat` has at most one. -/
theorem gl2Pin_not_subsingleton :
    ¬ Subsingleton gl2SplitRat.Pinning ∧ Subsingleton torusSplitRat.Pinning :=
  ⟨fun _ => gl2Pin_ne_gl2PinTwo (Subsingleton.elim _ _), subsingleton_pinning_splitTorus ℚ⟩

/-- A split reductive group over `ℤ` is a Chevalley group scheme for its own root datum: the
clause `rootDatum_eq` holds by `rfl`, so it only indexes the structure by `P`. -/
def chevOfSplit {H : Type} [CommRing H] [HopfAlgebra ℤ H] {ι X Y : Type} [Finite ι]
    [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (S : SplitReductiveGroup ℤ H ι X Y) : ChevalleyGroupScheme.{0} S.rootDatum :=
  ⟨H, S, rfl⟩

/-- `gl2Chev` is `chevOfSplit` at the split group `GL₂` over `ℤ`. -/
theorem gl2Chev_eq_chevOfSplit : gl2Chev = chevOfSplit GL2.gl2Split := rfl

section BaseChange

/-- The matrix coefficient `x_{ij}` of `ℤ[GL₂]`, as an element of the coordinate ring of
`gl2Chev`. -/
def chevX (i j : Fin 2) : gl2Chev.H := GL2.x i j

/-- `det⁻¹ ∈ ℤ[GL₂]`, as an element of the coordinate ring of `gl2Chev`. -/
def chevDinv : gl2Chev.H := GL2.dinv

/-- `det · det⁻¹ = 1` in the coordinate ring of `gl2Chev`. -/
lemma chev_det_mul_dinv :
    (chevX 0 0 * chevX 1 1 - chevX 0 1 * chevX 1 0) * chevDinv = 1 :=
  GL2.det_mul_dinv

variable (k : Type) [CommRing k]

/-- The ring map `ℤ[GL₂] → k[GL₂]`, `x_{ij} ↦ x_{ij}`. -/
def gl2IntToK : gl2Chev.H →ₐ[ℤ] GL2.GL2 k :=
  GL2.liftGL2 (fun i j => GL2.x i j) (IsUnit.of_mul_eq_one GL2.dinv GL2.det_mul_dinv)

/-- `gl2IntToK` sends `x_{ij}` to `x_{ij}`. -/
lemma gl2IntToK_x (i j : Fin 2) : gl2IntToK k (chevX i j) = GL2.x i j :=
  GL2.liftGL2_x _ _ i j

/-- `h ↦ 1 ⊗ h`, from `ℤ[GL₂]` to the coordinate ring `k ⊗_ℤ ℤ[GL₂]` of `Ǧ_k`. -/
def gl2IncludeRight : gl2Chev.H →ₐ[ℤ] gl2Chev.BaseChange k :=
  Algebra.TensorProduct.includeRight

/-- `k ⊗_ℤ ℤ[GL₂] → k[GL₂]`, `c ⊗ h ↦ c · h`. -/
def baseChangeToGL2 : gl2Chev.BaseChange k →ₐ[k] GL2.GL2 k :=
  Algebra.TensorProduct.lift (Algebra.ofId k (GL2.GL2 k)) (gl2IntToK k)
    (fun _ _ => Commute.all _ _)

/-- `baseChangeToGL2` sends `1 ⊗ h` to the image of `h` in `k[GL₂]`. -/
lemma baseChangeToGL2_includeRight (h : gl2Chev.H) :
    baseChangeToGL2 k (gl2IncludeRight k h) = gl2IntToK k h := by
  rw [baseChangeToGL2, gl2IncludeRight, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- `k[GL₂] → k ⊗_ℤ ℤ[GL₂]`, `x_{ij} ↦ 1 ⊗ x_{ij}`. -/
def gl2ToBaseChange : GL2.GL2 k →ₐ[k] gl2Chev.BaseChange k :=
  GL2.liftGL2 (fun i j => gl2IncludeRight k (chevX i j))
    (IsUnit.of_mul_eq_one (gl2IncludeRight k chevDinv) (by
      simpa only [map_mul, map_sub, map_one] using
        congrArg (gl2IncludeRight k) chev_det_mul_dinv))

/-- `gl2ToBaseChange` sends `x_{ij}` to `1 ⊗ x_{ij}`. -/
lemma gl2ToBaseChange_x (i j : Fin 2) :
    gl2ToBaseChange k (GL2.x i j) = gl2IncludeRight k (chevX i j) :=
  GL2.liftGL2_x _ _ i j

/-- `Ǧ_k = Ǧ_ℤ ⊗_ℤ k` at `gl2Chev`: `k ⊗_ℤ ℤ[x_ij, det⁻¹] ≅ k[x_ij, det⁻¹]` as `k`-algebras. -/
def gl2ChevBaseChangeEquiv : gl2Chev.BaseChange k ≃ₐ[k] GL2.GL2 k :=
  AlgEquiv.ofAlgHom (baseChangeToGL2 k) (gl2ToBaseChange k)
    (GL2.algHom_ext fun i j => by
      show baseChangeToGL2 k (gl2ToBaseChange k (GL2.x i j)) = GL2.x i j
      rw [gl2ToBaseChange_x, baseChangeToGL2_includeRight, gl2IntToK_x])
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      (GL2.algHom_ext (k := ℤ) fun i j => by
        show gl2ToBaseChange k (baseChangeToGL2 k (gl2IncludeRight k (chevX i j))) =
          gl2IncludeRight k (chevX i j)
        rw [baseChangeToGL2_includeRight, gl2IntToK_x, gl2ToBaseChange_x]))

/-- The base change `Ǧ_k = Ǧ_ℤ ⊗_ℤ k` of `gl2Chev` to any commutative ring `k` has
the coordinate ring of `GL_{2,k}`: `k ⊗_ℤ ℤ[GL₂] ≅ k[GL₂]` as `k`-algebras (the coalgebra
structures are not compared here). -/
theorem nonempty_gl2Chev_baseChange_equiv :
    Nonempty (gl2Chev.BaseChange k ≃ₐ[k] GL2.GL2 k) := ⟨gl2ChevBaseChangeEquiv k⟩

end BaseChange

end ReductivePinningSanity


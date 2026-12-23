import Canon.Lemmas.Export.Invariant.BraidStabilisationTrace
import Canon.Lemmas.Export.Invariant.CrossingBraid
import Canon.Lemmas.Export.Invariant.WeylProduct
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra

/-!
# The crossing of Weyl modules at every value of a weight-lattice root

Let `L` be the weight denominator of a datum of finite type and `s ^ L = ζ` in a commutative ring.
The crossing of a finite product of Weyl modules at `ζ`, whose diagonal factor on weights `x`, `y`
is `s` to the power `L * (x, y)`, is invertible and satisfies the braid relation: it is the image of
the crossing over `ℤ[T, T⁻¹]`, which embeds in a field where the parameter has a root of the order
of the Cartan determinant.

## Main results

* `Export.isBaseChangeAlong_weylCrossing`: the crossing is a base change.
* `Export.bijective_weylCrossing`, `Export.braid_weylCrossing`: invertibility and braid relation.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {J : Type*} [Fintype J]
  [DecidableEq J] (g : J → I → ℤ)

/-- The integer `L * (x, y)`, for the form without normalisation of the symmetrizers. -/
def rootExponent (x y : I → ℤ) : ℤ :=
  (C.formDenominator : ℤ) * C.scaledWeightForm x y / C.index

/-- The action on the product of the Weyl modules. -/
def weylAction (B : Type*) [CommRing B] (ζ : Bˣ) :
    RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B]
      Module.End B (∀ j, Tilting.WeylModule C B ζ (g j)) :=
  piAction fun j => Tilting.WeylModule.action C B ζ (g j)

/-- The crossing of the product of the Weyl modules with itself, for a root `s` of the parameter. -/
def weylCrossing (B : Type*) [CommRing B] (ζ s : Bˣ) (w : List I) :
    Module.End B
      ((∀ j, Tilting.WeylModule C B ζ (g j)) ⊗[B] (∀ j, Tilting.WeylModule C B ζ (g j))) :=
  crossingMap (fun x y => ((s ^ rootExponent C x y : Bˣ) : B)) (fun i => ζ ^ C.d i)
    (weylAction C g B ζ) (weylAction C g B ζ) w

/-- The parameter `T` of `ℤ[T, T⁻¹]`. -/
def rootUnit : (LaurentPolynomial ℤ)ˣ :=
  (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

/-- The evaluation `ℤ[T, T⁻¹] → B`, `T ↦ s`. -/
def rootEval {B : Type*} [CommRing B] (s : Bˣ) : LaurentPolynomial ℤ →+* B :=
  LaurentPolynomial.eval₂ (Int.castRingHom B) s

omit [Fintype J] [DecidableEq J] in
/-- The evaluation sends `T` to the unit. -/
theorem map_rootUnit {B : Type*} [CommRing B] (s : Bˣ) :
    Units.map (rootEval s : LaurentPolynomial ℤ →* B) rootUnit = s :=
  Units.ext ((LaurentPolynomial.eval₂_T _ _ 1).trans (congrArg Units.val (zpow_one s)))

variable {C g}

/-- A root of the parameter in `ℚ(X)` which is the image of `T`. -/
def genericRoot (C : CartanDatum I) : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.index

/-- A root of the order of the Cartan determinant of the image of `T ^ L`. -/
def genericIndexRoot (C : CartanDatum I) : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.formDenominator

omit [Fintype J] [DecidableEq J] in
/-- The two roots are roots of the same parameter. -/
theorem genericIndexRoot_zpow_index :
    genericIndexRoot C ^ C.index = genericRoot C ^ C.formDenominator := by
  rw [genericIndexRoot, genericRoot, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
    mul_comm]

omit [Fintype J] [DecidableEq J] in
/-- The two roots give the same diagonal factor. -/
theorem genericRoot_zpow_rootExponent (hC : C.IsFiniteType) (x y : I → ℤ) :
    genericRoot C ^ rootExponent C x y = genericIndexRoot C ^ C.scaledWeightForm x y := by
  rw [genericRoot, genericIndexRoot, rootExponent, ← zpow_mul,
    Int.mul_ediv_cancel' (index_dvd_formDenominator_mul_scaledWeightForm hC x y), zpow_mul,
    zpow_natCast]

omit [Fintype J] [DecidableEq J] in
/-- The root in `ℚ(X)` is transcendental. -/
theorem transcendental_genericRoot (hC : C.IsFiniteType) :
    Transcendental ℤ (genericRoot C : RatFunc ℚ) := by
  have h : genericRoot C = Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.index.toNat := by
    have h0 : ((C.index.toNat : ℕ) : ℤ) = C.index := Int.toNat_of_nonneg hC.det_cartan_pos.le
    rw [genericRoot, ← zpow_natCast, h0]
  rw [h, Units.val_pow_eq_pow_val, Units.val_mk0]
  exact transcendental_int_ratFunc_X.pow (Int.pos_iff_toNat_pos.1 hC.det_cartan_pos)

omit [Fintype J] [DecidableEq J] in
/-- Its evaluation is injective. -/
theorem rootEval_genericRoot_injective (hC : C.IsFiniteType) :
    Function.Injective (rootEval (genericRoot C)) := by
  have e : (rootEval (genericRoot C) : LaurentPolynomial ℤ → RatFunc ℚ) =
      laurentAEval (R₀ := ℤ) (genericRoot C) := by
    funext f
    change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) _ f =
      LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ f
    rw [RingHom.ext_int (algebraMap ℤ (RatFunc ℚ)) (Int.castRingHom (RatFunc ℚ))]
  rw [e]
  exact laurentAEval_injective _ (transcendental_genericRoot hC)

omit [Fintype J] [DecidableEq J] in
/-- The parameter in `ℚ(X)` has infinite order. -/
theorem genericIndexRoot_pow_ne_one (hC : C.IsFiniteType) (n : ℕ) (hn : n ≠ 0) :
    (genericIndexRoot C ^ C.index) ^ n ≠ 1 := by
  intro h
  rw [genericIndexRoot_zpow_index, ← pow_mul] at h
  have hL : C.formDenominator ≠ 0 := (Nat.sInf_mem (nonempty_formDenominatorSet hC)).1.ne'
  refine transcendental_genericRoot hC
    ⟨Polynomial.X ^ (C.formDenominator * n) - Polynomial.C 1,
      Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (mul_ne_zero hL hn)) 1, ?_⟩
  have h2 := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
  simp [h2]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Bases of the lattices of the Weyl modules exist. -/
theorem exists_latticeBases (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) :
    ∃ n : J → ℕ, Nonempty (∀ j, Basis (Fin (n j)) (laurentSubalgebra ℤ ℚ)
      (Tilting.WeylModule.IntegralForm C (g j))) := by
  have h : ∀ j, ∃ n : ℕ, Nonempty (Basis (Fin n) (laurentSubalgebra ℤ ℚ)
      (Tilting.WeylModule.IntegralForm C (g j))) := by
    intro j
    have hj : g j = fun i => ((g j i).toNat : ℤ) :=
      funext fun i => (Int.toNat_of_nonneg (hg j i)).symm
    rw [hj]
    have := Tilting.WeylModule.IntegralForm.free C (fun i => (g j i).toNat) hC
    have := Tilting.WeylModule.IntegralForm.finite C (fun i => (g j i).toNat) hC
    exact ⟨_, ⟨Module.finBasis _ _⟩⟩
  choose n hn using h
  exact ⟨n, ⟨fun j => (hn j).some⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- The action of a product of Weyl modules is of type one. -/
theorem isTypeOne_weylAction (B : Type*) [CommRing B] (ζ : Bˣ) :
    IsTypeOne (weylAction C g B ζ) :=
  isTypeOne_piAction B ζ fun j => Tilting.WeylModule.isTypeOne C B ζ (g j)

variable {ι : J → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
  (b : ∀ j, Basis (ι j) (laurentSubalgebra ℤ ℚ) (Tilting.WeylModule.IntegralForm C (g j)))

omit [Fintype I] [DecidableEq I] in
/-- A product of Weyl modules is a base change along every homomorphism. -/
theorem toMatrixAlgEquiv_weylAction {B₀ B : Type*} [CommRing B₀] [CommRing B] (φ : B₀ →+* B)
    {ζ₀ : B₀ˣ} {ζ : Bˣ} (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
    (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    LinearMap.toMatrixAlgEquiv (piBasis B ζ g b) (weylAction C g B ζ (ofLusztigForm _ B ζ u)) =
      (LinearMap.toMatrixAlgEquiv (piBasis B₀ ζ₀ g b)
        (weylAction C g B₀ ζ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ := by
  rw [weylAction, weylAction, toMatrixAlgEquiv_piBasis, toMatrixAlgEquiv_piBasis, Matrix.map_map,
    ← hζ, ← comp_specializationHom]
  rfl

include b in
/-- Over `ℤ[T, T⁻¹]` the divided powers vanish from some order on and there are finitely many
weights. -/
theorem exists_bound_weylAction (hC : C.IsFiniteType) :
    (∃ N : ℕ, ∀ i t, N ≤ t →
      weylAction C g _ (rootUnit ^ C.formDenominator)
          (E (RootDatum.rootLattice C) _ (rootUnit ^ C.formDenominator) i t) = 0 ∧
        weylAction C g _ (rootUnit ^ C.formDenominator)
          (F (RootDatum.rootLattice C) _ (rootUnit ^ C.formDenominator) i t) = 0) ∧
      (Function.support (weightProj (weylAction C g _ (rootUnit ^ C.formDenominator)))).Finite := by
  have hζ : Units.map (rootEval (genericRoot C) :
      LaurentPolynomial ℤ →* RatFunc ℚ) (rootUnit ^ C.formDenominator) =
      genericIndexRoot C ^ C.index := by
    rw [map_pow, map_rootUnit, genericIndexRoot_zpow_index]
  have hρ := toMatrixAlgEquiv_weylAction b _ hζ
  have hinj := rootEval_genericRoot_injective hC
  obtain ⟨N, hN⟩ := exists_forall_E_F_eq_zero_of_field (genericIndexRoot_pow_ne_one hC)
    (isTypeOne_weylAction (g := g) (RatFunc ℚ) _) (piBasis (RatFunc ℚ) _ g b)
  have : Module.Finite (RatFunc ℚ)
      (∀ j, Tilting.WeylModule C (RatFunc ℚ) (genericIndexRoot C ^ C.index) (g j)) :=
    Module.Finite.of_basis (piBasis (RatFunc ℚ) _ g b)
  refine ⟨⟨N, fun i t ht => ⟨?_, ?_⟩⟩, (finite_support_weightProj
    (ρ := weylAction C g (RatFunc ℚ) (genericIndexRoot C ^ C.index))).subset
    (support_weightProj_subset_of_baseChange hinj hζ hρ (isTypeOne_weylAction _ _))⟩
  · exact eq_zero_of_baseChange_eq_zero hinj hρ
      (u := ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, t, rfl⟩))⟩) (hN i t ht).1
  · exact eq_zero_of_baseChange_eq_zero hinj hρ
      (u := ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, t, rfl⟩))⟩) (hN i t ht).2

/-- The crossing at a root `s` is the image of that over `ℤ[T, T⁻¹]` under `T ↦ s`. -/
theorem isBaseChangeAlong_weylCrossing (hC : C.IsFiniteType) {B : Type*} [CommRing B] {ζ s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) (w : List I) :
    LinearMap.IsBaseChangeAlong (rootEval s)
      ((piBasis _ (rootUnit ^ C.formDenominator) g b).tensorProduct
        (piBasis _ (rootUnit ^ C.formDenominator) g b))
      ((piBasis _ (rootUnit ^ C.formDenominator) g b).tensorProduct
        (piBasis _ (rootUnit ^ C.formDenominator) g b))
      ((piBasis B ζ g b).tensorProduct (piBasis B ζ g b))
      ((piBasis B ζ g b).tensorProduct (piBasis B ζ g b))
      (weylCrossing C g _ (rootUnit ^ C.formDenominator) rootUnit w)
      (weylCrossing C g B ζ s w) := by
  obtain ⟨⟨N, hN⟩, hf⟩ := exists_bound_weylAction b hC
  have hζ : Units.map (rootEval s : LaurentPolynomial ℤ →* B)
      (rootUnit ^ C.formDenominator) = ζ := by
    rw [map_pow, map_rootUnit, hs]
  refine isBaseChangeAlong_crossingMap hζ (toMatrixAlgEquiv_weylAction b _ hζ)
    (toMatrixAlgEquiv_weylAction b _ hζ) (isTypeOne_weylAction _ _) (isTypeOne_weylAction _ _)
    hN hN hf hf (fun x y => ?_) (fun i => by rw [map_pow, hζ]) w
  rw [map_val_zpow, map_rootUnit]

omit [Fintype J] [DecidableEq J] in
/-- In `ℚ(X)` the crossing is the braiding of the R-matrix. -/
theorem weylCrossing_genericRoot (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    weylCrossing C g (RatFunc ℚ) (genericIndexRoot C ^ C.index) (genericRoot C) w =
      braiding C (genericIndexRoot C) (weylAction C g _ _) (weylAction C g _ _) w := by
  rw [← crossingMap_eq_braiding (genericIndexRoot C) _ _ hw, weylCrossing]
  congr 1
  funext x y
  rw [genericRoot_zpow_rootExponent hC]

include b in
/-- The crossing is bijective. -/
theorem bijective_weylCrossing (hC : C.IsFiniteType) {B : Type*} [CommRing B] {ζ s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) (w : List I) :
    Function.Bijective (weylCrossing C g B ζ s w) := by
  obtain ⟨⟨N, hN⟩, hf⟩ := exists_bound_weylAction b hC
  have hζ : Units.map (rootEval (genericRoot C) :
      LaurentPolynomial ℤ →* RatFunc ℚ) (rootUnit ^ C.formDenominator) =
      genericIndexRoot C ^ C.index := by
    rw [map_pow, map_rootUnit, genericIndexRoot_zpow_index]
  have h0 : IsUnit (weylCrossing C g _ (rootUnit ^ C.formDenominator) rootUnit w) :=
    (Module.End.isUnit_iff _).2 (bijective_crossingMap (rootEval_genericRoot_injective hC) hζ
      (genericIndexRoot_pow_ne_one hC) (isTypeOne_weylAction _ _) (piBasis _ _ g b) hN hf
      (fun x y => rootUnit ^ rootExponent C x y) w)
  have h1 : IsUnit (LinearMap.toMatrixAlgEquiv ((piBasis B ζ g b).tensorProduct (piBasis B ζ g b))
      (weylCrossing C g B ζ s w)) := by
    rw [show LinearMap.toMatrixAlgEquiv _ _ = _ from isBaseChangeAlong_weylCrossing b hC hs w]
    exact (h0.map (LinearMap.toMatrixAlgEquiv _)).map
      (rootEval s).mapMatrix
  exact (Module.End.isUnit_iff _).1 ((MulEquiv.isUnit_map _).1 h1)

include b in
/-- The crossing satisfies the braid relation. -/
theorem braid_weylCrossing (hC : C.IsFiniteType) {B : Type*} [CommRing B] {ζ s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) {w : List I} (hw : C.IsLongestWord w) :
    LinearMap.rTensor _ (weylCrossing C g B ζ s w) ∘ₗ
        YangBaxter.lTensorAssoc B _ (weylCrossing C g B ζ s w) ∘ₗ
          LinearMap.rTensor _ (weylCrossing C g B ζ s w) =
      YangBaxter.lTensorAssoc B _ (weylCrossing C g B ζ s w) ∘ₗ
        LinearMap.rTensor _ (weylCrossing C g B ζ s w) ∘ₗ
          YangBaxter.lTensorAssoc B _ (weylCrossing C g B ζ s w) := by
  refine braid_of_isBaseChangeAlong (isBaseChangeAlong_weylCrossing b hC hs w)
    (braid_descend (rootEval_genericRoot_injective hC)
      (isBaseChangeAlong_weylCrossing b hC (genericIndexRoot_zpow_index (C := C)).symm w) ?_)
  rw [weylCrossing_genericRoot hC hw]
  exact braid_braiding (genericIndexRoot_pow_ne_one hC) (isTypeOne_weylAction _ _)
    (piBasis (RatFunc ℚ) _ g b) hw

end Export

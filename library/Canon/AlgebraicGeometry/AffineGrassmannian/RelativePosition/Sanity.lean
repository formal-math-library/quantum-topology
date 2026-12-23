/-
Tests for the relative position of vector bundles on a disc.
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.RelativePosition
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the relative position

* every dominant coweight is a relative position, and the one of the identity is zero;
* in rank one it is the order of the series, not a degree;
* the matrix with rows `(X, 1)`, `(0, X)` has position `(2, 0)`, not `(1, 1)`;
* it only depends on the double coset, is reversed by inversion and is unchanged by extending the
  field, to an algebraic closure in particular;
* over `ℤ × ℤ` it can take different values at different points.
-/

namespace DiscVectorBundle.RelativePositionSanity

open scoped LaurentSeries PowerSeries TensorProduct
open Module DiscVectorBundle

universe u

noncomputable section

/-- The trivial bundle of rank `n`. -/
abbrev trivialBundle (R : Type u) [CommRing R] (n : ℕ) : DiscVectorBundle R n where
  carrier := Fin n → R⟦X⟧
  rankAtStalk_eq := fun p => by
    have : Nontrivial R⟦X⟧ := by
      refine nontrivial_of_ne 0 1 fun h => p.isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one, ← h]
      exact p.asIdeal.zero_mem
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, finrank_fin_fun]

/-- The standard basis of the trivial bundle. -/
def stdBasis (R : Type u) [CommRing R] (n : ℕ) :
    Basis (Fin n) R⟦X⟧ (trivialBundle R n).carrier :=
  Pi.basisFun R⟦X⟧ (Fin n)

/-- The unit `X ^ m` of the Laurent series. -/
def xPow (R : Type u) [CommRing R] (m : ℤ) : R⸨X⸩ˣ where
  val := HahnSeries.single m 1
  inv := HahnSeries.single (-m) 1
  val_inv := by simp
  inv_val := by simp

/-- The modification of the trivial bundle that multiplies the basis by given units. -/
def scaling {R : Type u} [CommRing R] {n : ℕ} (a : Fin n → R⸨X⸩ˣ) :
    Modification (trivialBundle R n) (trivialBundle R n) :=
  (Algebra.TensorProduct.basis R⸨X⸩ (stdBasis R n)).equiv
    ((Algebra.TensorProduct.basis R⸨X⸩ (stdBasis R n)).unitsSMul a) (Equiv.refl _)

theorem scaling_tmul {R : Type u} [CommRing R] {n : ℕ} (a : Fin n → R⸨X⸩ˣ) (i : Fin n) :
    scaling a ((1 : R⸨X⸩) ⊗ₜ stdBasis R n i) = (a i : R⸨X⸩) • ((1 : R⸨X⸩) ⊗ₜ stdBasis R n i) := by
  rw [← Algebra.TensorProduct.basis_apply, scaling, Basis.equiv_apply, Equiv.refl_apply,
    Basis.unitsSMul_apply, Units.smul_def]

theorem mapModification_tmul {R R' : Type u} [CommRing R] [CommRing R'] {n : ℕ} (f : R →+* R')
    {M N : DiscVectorBundle R n} (β : Modification M N) (m : M.carrier) (m' : N.carrier)
    (a : R⸨X⸩) (h : β ((1 : R⸨X⸩) ⊗ₜ m) = a • ((1 : R⸨X⸩) ⊗ₜ m')) :
    letI : Algebra R⟦X⟧ R'⟦X⟧ := (PowerSeries.map f).toAlgebra
    mapModification f β ((1 : R'⸨X⸩) ⊗ₜ[R'⟦X⟧] ((1 : R'⟦X⟧) ⊗ₜ[R⟦X⟧] m)) =
      coeffMap f a • ((1 : R'⸨X⸩) ⊗ₜ[R'⟦X⟧] ((1 : R'⟦X⟧) ⊗ₜ[R⟦X⟧] m')) := by
  let _ : Algebra R⟦X⟧ R'⟦X⟧ := (PowerSeries.map f).toAlgebra
  let _ : Algebra R⸨X⸩ R'⸨X⸩ := (coeffMap f).toAlgebra
  let _ : Algebra R⟦X⟧ R'⸨X⸩ :=
    ((algebraMap R'⟦X⟧ R'⸨X⸩).comp (PowerSeries.map f)).toAlgebra
  have : IsScalarTower R⟦X⟧ R'⟦X⟧ R'⸨X⸩ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R⟦X⟧ R⸨X⸩ R'⸨X⸩ := IsScalarTower.of_algebraMap_eq fun x =>
    (coeffMap_ofPowerSeries f x).symm
  let e : ∀ M : DiscVectorBundle R n,
      (R'⸨X⸩ ⊗[R'⟦X⟧] (R'⟦X⟧ ⊗[R⟦X⟧] M.carrier)) ≃ₗ[R'⸨X⸩]
        R'⸨X⸩ ⊗[R⸨X⸩] M.Punctured := fun M =>
    TensorProduct.AlgebraTensorModule.cancelBaseChange R⟦X⟧ R'⟦X⟧ R'⸨X⸩ R'⸨X⸩ M.carrier ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R⟦X⟧ R⸨X⸩ R'⸨X⸩ R'⸨X⸩ M.carrier).symm
  have he : ∀ (M : DiscVectorBundle R n) (x : M.carrier),
      e M ((1 : R'⸨X⸩) ⊗ₜ[R'⟦X⟧] ((1 : R'⟦X⟧) ⊗ₜ[R⟦X⟧] x)) =
        (1 : R'⸨X⸩) ⊗ₜ[R⸨X⸩] ((1 : R⸨X⸩) ⊗ₜ[R⟦X⟧] x) := fun M x => by simp [e]
  change (e N).symm (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R'⸨X⸩ R'⸨X⸩) β
    (e M ((1 : R'⸨X⸩) ⊗ₜ[R'⟦X⟧] ((1 : R'⟦X⟧) ⊗ₜ[R⟦X⟧] m)))) = _
  rw [he, TensorProduct.AlgebraTensorModule.congr_tmul, h, LinearEquiv.refl_apply,
    TensorProduct.tmul_smul, ← algebraMap_smul R'⸨X⸩ a, map_smul, ← he N m']
  exact congrArg (coeffMap f a • ·) ((e N).symm_apply_apply _)

/-- The basis induced on the bundle over another coefficient ring. -/
def mapBasis {R R' : Type u} [CommRing R] [CommRing R'] {n : ℕ} (f : R →+* R')
    {M : DiscVectorBundle R n} (e : Basis (Fin n) R⟦X⟧ M.carrier) :
    Basis (Fin n) R'⟦X⟧ (M.map f).carrier :=
  letI : Algebra R⟦X⟧ R'⟦X⟧ := (PowerSeries.map f).toAlgebra
  Algebra.TensorProduct.basis R'⟦X⟧ e

theorem mapBasis_apply {R R' : Type u} [CommRing R] [CommRing R'] {n : ℕ} (f : R →+* R')
    {M : DiscVectorBundle R n} (e : Basis (Fin n) R⟦X⟧ M.carrier) (i : Fin n) :
    letI : Algebra R⟦X⟧ R'⟦X⟧ := (PowerSeries.map f).toAlgebra
    mapBasis f e i = (1 : R'⟦X⟧) ⊗ₜ[R⟦X⟧] e i := by
  let _ : Algebra R⟦X⟧ R'⟦X⟧ := (PowerSeries.map f).toAlgebra
  exact Algebra.TensorProduct.basis_apply e i

variable {K : Type u} [Field K] {n : ℕ}

/-- The identity has relative position zero. -/
theorem relativePosition_refl (M : DiscVectorBundle K n) :
    relativePosition (LinearEquiv.refl K⸨X⸩ M.Punctured) = ⟨fun _ => 0, antitone_const⟩ :=
  relativePosition_eq _ _ (Module.finBasisOfFinrankEq _ _ M.finrank_eq)
    (Module.finBasisOfFinrankEq _ _ M.finrank_eq) fun i => by
      simp

/-- Every dominant coweight occurs. -/
theorem relativePosition_scaling (l : DominantCoweight n) :
    relativePosition (scaling fun i => xPow K (l.1 i)) = l :=
  relativePosition_eq _ _ (stdBasis K n) (stdBasis K n) fun i => scaling_tmul _ i

/-- Diagonal exponents are put in decreasing order. -/
theorem relativePosition_unsorted :
    (relativePosition (scaling fun i => xPow K ((![0, 5] : Fin 2 → ℤ) i))).1 = ![5, 0] := by
  rw [relativePosition_eq _ ⟨![5, 0], by decide⟩ ((stdBasis K 2).reindex (Equiv.swap 0 1))
    ((stdBasis K 2).reindex (Equiv.swap 0 1))]
  intro i
  rw [Basis.reindex_apply, scaling_tmul]
  fin_cases i <;> rfl

/-- In rank one the position is the exponent split off from a unit power series. -/
theorem relativePosition_rankOne (m : ℤ) (c : K⟦X⟧ˣ) :
    relativePosition (scaling fun _ : Fin 1 =>
      xPow K m * Units.map (algebraMap K⟦X⟧ K⸨X⸩).toMonoidHom c) =
      ⟨fun _ => m, antitone_const⟩ :=
  relativePosition_eq _ _ (stdBasis K 1) ((stdBasis K 1).unitsSMul fun _ => c) fun i => by
    rw [scaling_tmul, Basis.unitsSMul_apply, Units.smul_def, TensorProduct.tmul_smul,
      ← algebraMap_smul K⸨X⸩ (c : K⟦X⟧), smul_smul]
    rfl

/-- The position is nonzero as soon as the modification is `X`. -/
theorem relativePosition_X_ne_zero :
    relativePosition (scaling fun _ : Fin 1 => xPow K 1) ≠ ⟨fun _ => 0, antitone_const⟩ := by
  rw [show (fun _ : Fin 1 => xPow K 1) = fun i => xPow K ((fun _ => (1 : ℤ)) i) from rfl,
    relativePosition_scaling ⟨fun _ => 1, antitone_const⟩]
  intro h
  simpa using congr_fun (congr_arg Subtype.val h) 0

/-- Only the double coset matters: changing the bundles by isomorphisms over the whole disc
keeps the position. -/
theorem relativePosition_congr {M M' N N' : DiscVectorBundle K n}
    (g : M'.carrier ≃ₗ[K⟦X⟧] M.carrier) (h : N.carrier ≃ₗ[K⟦X⟧] N'.carrier)
    (β : Modification M N) :
    relativePosition (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K⸨X⸩ K⸨X⸩) g
      ≪≫ₗ β ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K⸨X⸩ K⸨X⸩) h) =
      relativePosition β := by
  obtain ⟨e, f, hd⟩ := relativePosition_spec β
  refine relativePosition_eq _ _ (e.map g.symm) (f.map h) fun i => ?_
  simp [hd i]

/-- The inverse has the negated position, in reverse order. -/
theorem relativePosition_symm {M N : DiscVectorBundle K n} (β : Modification M N) :
    (relativePosition β.symm).1 = fun i => -(relativePosition β).1 i.rev := by
  obtain ⟨e, f, hd⟩ := relativePosition_spec β
  rw [relativePosition_eq β.symm ⟨fun i => -(relativePosition β).1 i.rev,
    fun i j hij => neg_le_neg ((relativePosition β).2 (Fin.rev_le_rev.2 hij))⟩
    (f.reindex Fin.revPerm) (e.reindex Fin.revPerm)]
  intro i
  simp only [Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  rw [LinearEquiv.symm_apply_eq, map_smul, hd, smul_smul, HahnSeries.single_mul_single]
  simp [show HahnSeries.single (0 : ℤ) (1 : K) = 1 from rfl]

/-- Extending the field keeps the position. -/
theorem relativePosition_map {L : Type u} [Field L] (φ : K →+* L) {M N : DiscVectorBundle K n}
    (β : Modification M N) :
    relativePosition (mapModification φ β) = relativePosition β := by
  obtain ⟨e, f, hd⟩ := relativePosition_spec β
  refine relativePosition_eq (mapModification φ β) _ (mapBasis φ e) (mapBasis φ f)
    fun i => ?_
  rw [mapBasis_apply, mapBasis_apply,
    mapModification_tmul φ β _ _ _ (hd i)]
  congr 1
  ext m
  simp only [coeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    LaurentSeries.coeff_mapCoeffAlgHom, RingHom.toIntAlgHom_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- The position over `K` is the one over an algebraic closure. -/
theorem relativePosition_algebraicClosure {M N : DiscVectorBundle K n} (β : Modification M N) :
    relativePosition (mapModification (algebraMap K (AlgebraicClosure K)) β) =
      relativePosition β :=
  relativePosition_map _ β

/-- Over a field the fibrewise position is the position. -/
theorem relativePositionAtPoint_field {M N : DiscVectorBundle K n} (β : Modification M N)
    (x : PrimeSpectrum K) : relativePositionAtPoint β x = relativePosition β :=
  relativePosition_map _ β

/-- The matrix with rows `(X, 1)` and `(0, X)`. -/
def jordan : Modification (trivialBundle K 2) (trivialBundle K 2) :=
  let B := Algebra.TensorProduct.basis K⸨X⸩ (stdBasis K 2)
  B.equivFun ≪≫ₗ
    LinearEquiv.ofLinearMap
      (LinearMap.pi ![(HahnSeries.single (1 : ℤ) (1 : K)) • LinearMap.proj 0 + LinearMap.proj 1,
        (HahnSeries.single (1 : ℤ) (1 : K)) • LinearMap.proj 1])
      (LinearMap.pi ![(HahnSeries.single (-1 : ℤ) (1 : K)) • LinearMap.proj 0 -
          (HahnSeries.single (-2 : ℤ) (1 : K)) • LinearMap.proj 1,
        (HahnSeries.single (-1 : ℤ) (1 : K)) • LinearMap.proj 1])
      (by
        refine LinearMap.ext fun v => funext fun i => ?_
        have h0 : (HahnSeries.single (0 : ℤ) (1 : K)) = 1 := rfl
        fin_cases i <;>
          simp [mul_sub, ← mul_assoc, HahnSeries.single_mul_single, h0])
      (by
        refine LinearMap.ext fun v => funext fun i => ?_
        have h0 : (HahnSeries.single (0 : ℤ) (1 : K)) = 1 := rfl
        fin_cases i <;>
          simp [mul_add, ← mul_assoc, HahnSeries.single_mul_single, h0]) ≪≫ₗ
    B.equivFun.symm

/-- The change of basis `(x, y) ↦ (x, y - X x)`. -/
def shearDown : (Fin 2 → K⟦X⟧) ≃ₗ[K⟦X⟧] (Fin 2 → K⟦X⟧) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi ![LinearMap.proj 0,
      LinearMap.proj 1 - (PowerSeries.X : K⟦X⟧) • LinearMap.proj 0])
    (LinearMap.pi ![LinearMap.proj 0,
      LinearMap.proj 1 + (PowerSeries.X : K⟦X⟧) • LinearMap.proj 0])
    (by refine LinearMap.ext fun v => funext fun i => ?_; fin_cases i <;> simp)
    (by refine LinearMap.ext fun v => funext fun i => ?_; fin_cases i <;> simp)

/-- The change of basis `(x, y) ↦ (y, X y - x)`. -/
def turn : (Fin 2 → K⟦X⟧) ≃ₗ[K⟦X⟧] (Fin 2 → K⟦X⟧) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi ![LinearMap.proj 1,
      (PowerSeries.X : K⟦X⟧) • LinearMap.proj 1 - LinearMap.proj 0])
    (LinearMap.pi ![(PowerSeries.X : K⟦X⟧) • LinearMap.proj 0 - LinearMap.proj 1,
      LinearMap.proj 0])
    (by refine LinearMap.ext fun v => funext fun i => ?_; fin_cases i <;> simp)
    (by refine LinearMap.ext fun v => funext fun i => ?_; fin_cases i <;> simp)

/-- A modification that is not diagonal: its position is `(2, 0)`, though the diagonal reads
`(1, 1)`. -/
theorem relativePosition_jordan :
    (relativePosition (jordan (K := K))).1 = ![2, 0] := by
  let B := Algebra.TensorProduct.basis K⸨X⸩ (stdBasis K 2)
  have key : ∀ v : Fin 2 → K⟦X⟧, ∀ k,
      B.repr ((1 : K⸨X⸩) ⊗ₜ v) k = algebraMap K⟦X⟧ K⸨X⸩ (v k) := fun v k => by
    rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, one_smul,
      Finsupp.mapRange_apply]
    rfl
  have es : ∀ i, (stdBasis K 2).map shearDown i =
      (![![1, -PowerSeries.X], ![0, 1]] : Fin 2 → Fin 2 → K⟦X⟧) i := fun i => by
    rw [Basis.map_apply, show stdBasis K 2 i = Pi.single i 1 from Pi.basisFun_apply ..]
    funext k
    fin_cases i <;> fin_cases k <;> simp [shearDown]
  have et : ∀ i, (stdBasis K 2).map turn i =
      (![![0, -1], ![1, PowerSeries.X]] : Fin 2 → Fin 2 → K⟦X⟧) i := fun i => by
    rw [Basis.map_apply, show stdBasis K 2 i = Pi.single i 1 from Pi.basisFun_apply ..]
    funext k
    fin_cases i <;> fin_cases k <;> simp [turn]
  rw [relativePosition_eq _ ⟨![2, 0], fun a b _ => by fin_cases a <;> fin_cases b <;> simp_all⟩ ((stdBasis K 2).map shearDown)
    ((stdBasis K 2).map turn)]
  intro i
  apply B.equivFun.injective
  funext k
  have h0 : (HahnSeries.single (0 : ℤ) (1 : K)) = 1 := rfl
  have hr : ∀ (v : Fin 2 → K⟦X⟧) (k), (stdBasis K 2).repr v k = v k := fun _ _ => rfl
  rw [es, et, jordan, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [B, Basis.equivFun_apply] at key ⊢
  rw [key]
  fin_cases i <;> fin_cases k <;>
    simp [hr, h0, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]

/-- The modification of the trivial line bundle over `ℤ × ℤ` by `(X, 1)`. -/
def jump : Modification (trivialBundle (ℤ × ℤ) 1) (trivialBundle (ℤ × ℤ) 1) :=
  scaling fun _ =>
    { val := HahnSeries.single (1 : ℤ) ((1, 0) : ℤ × ℤ) + HahnSeries.single 0 (0, 1)
      inv := HahnSeries.single (-1 : ℤ) ((1, 0) : ℤ × ℤ) + HahnSeries.single 0 (0, 1)
      val_inv := by
        simp only [add_mul, mul_add, HahnSeries.single_mul_single]
        norm_num
        simp only [show ((0, 0) : ℤ × ℤ) = 0 from rfl, map_zero, add_zero, zero_add]
        rw [← HahnSeries.single_add]
        rfl
      inv_val := by
        simp only [add_mul, mul_add, HahnSeries.single_mul_single]
        norm_num
        simp only [show ((0, 0) : ℤ × ℤ) = 0 from rfl, map_zero, add_zero, zero_add]
        rw [← HahnSeries.single_add]
        rfl }

/-- The first and second point of the spectrum of `ℤ × ℤ`. -/
def point (b : Bool) : PrimeSpectrum (ℤ × ℤ) :=
  ⟨RingHom.ker (if b then RingHom.fst ℤ ℤ else RingHom.snd ℤ ℤ), RingHom.ker_isPrime _⟩

/-- The position varies with the point: it is `1` at one and `0` at the other. -/
theorem relativePositionAtPoint_jump (b : Bool) :
    relativePositionAtPoint jump (point b) =
      ⟨fun _ => if b then 1 else 0, antitone_const⟩ := by
  let φ := algebraMap (ℤ × ℤ) (point b).asIdeal.ResidueField
  have h0 : ∀ z : ℤ × ℤ, (if b then z.1 else z.2) = 0 → φ z = 0 := fun z hz =>
    Ideal.algebraMap_residueField_eq_zero.2 (by cases b <;> simpa [point] using hz)
  have h1 : φ (1, 0) + φ (0, 1) = 1 := by
    rw [← map_add, show ((1, 0) + (0, 1) : ℤ × ℤ) = 1 from rfl, map_one]
  refine relativePosition_eq _ _ (mapBasis φ (stdBasis (ℤ × ℤ) 1))
    (mapBasis φ (stdBasis (ℤ × ℤ) 1)) fun i => ?_
  rw [mapBasis_apply,
    mapModification_tmul (algebraMap (ℤ × ℤ) (point b).asIdeal.ResidueField) jump _ _ _
      (scaling_tmul _ i)]
  congr 1
  cases b
  · have e : φ (1, 0) = 0 := h0 _ rfl
    rw [e, zero_add] at h1
    ext m
    simp only [coeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      LaurentSeries.coeff_mapCoeffAlgHom, RingHom.toIntAlgHom_apply, HahnSeries.coeff_add,
      HahnSeries.coeff_single, map_add, apply_ite φ, map_zero, e, h1, φ] at *
    split_ifs <;> simp_all
  · have e : φ (0, 1) = 0 := h0 _ rfl
    rw [e, add_zero] at h1
    ext m
    simp only [coeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      LaurentSeries.coeff_mapCoeffAlgHom, RingHom.toIntAlgHom_apply, HahnSeries.coeff_add,
      HahnSeries.coeff_single, map_add, apply_ite φ, map_zero, e, h1, φ] at *
    split_ifs <;> simp_all

end

end DiscVectorBundle.RelativePositionSanity

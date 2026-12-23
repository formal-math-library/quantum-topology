/-
The series of the symmetrised integral in irreducible representations of sl_n as coloured
invariants of Weyl modules.
-/
import Canon.Bridge.Proofs.QuantumLie.KillingColouredTrace
import Canon.Bridge.Proofs.QuantumLie.TypeAOpposition
import Canon.Bridge.Proofs.WRT.PerturbativePSU.ColourTrace
import Canon.Lemmas.Jacobi.TensorColours.DirectSum
import Canon.Lemmas.Jacobi.TensorColours.Scale
import Canon.Lemmas.Kontsevich.ClosedBraid.ColourValue
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieSuper.RationalScalars
import Canon.Lemmas.LieSuper.SlTensor
import Canon.Lemmas.LieSuper.SlTrace.Restriction
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingSeries
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredLaurent
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.UnknotValue

/-!
# The series of `σ Ž(T)` for `sl_n` as coloured invariants

For irreducible representations of `gl_n` of highest weights `ν`, one for every component of a
string link, the dimensions times the series of the traces of the symmetrised integral are the
expansion at `q = exp h` of the quantum dimensions times the coloured invariant of the closure in
the Weyl modules of the differences of `ν`, read with the nodes reversed.

## Main results

* `OhtsukiGauss.ofPowerSeries_tensorSeries_framedLinkIntegral_eq`
* `OhtsukiGauss.ofPowerSeries_tensorSeries_framedLinkIntegral_hump`
* `OhtsukiGauss.ofPowerSeries_prod_dim_mul_mk_tensorPolynomial_symmetrizedIntegral`
-/

open scoped Manifold LaurentPolynomial Matrix
open Canon.LusztigSpecialisation (IsColouredInvariant WeylModule)

noncomputable section

namespace OhtsukiGauss

attribute [local instance 100] LieRing.ofAssociativeRing

open Jacobi SlTrace LieAlgebra.SpecialLinear
open QuantumGroup (CartanDatum)
open QuantumGroup.quantizedEnveloping (expUnit)

/-- A ring homomorphism carries the value of an integral Laurent polynomial at a unit to its
value at the image of the unit. -/
theorem map_eval₂_intCast {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (u : Aˣ) (v : Bˣ)
    (h : φ u = v) (P : ℤ[T;T⁻¹]) :
    φ (LaurentPolynomial.eval₂ (Int.castRingHom A) u P) =
      LaurentPolynomial.eval₂ (Int.castRingHom B) v P := by
  have hu : Units.map (φ : A →* B) u = v := Units.ext h
  induction P using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | C_mul_T d a =>
    rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, map_mul, ← hu,
      ← map_zpow, Units.coe_map, eq_intCast, eq_intCast, map_intCast]
    rfl

/-- The weight series of a multiplied family determines that of the family. -/
theorem tensorSeries_eq_eval₂_of_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {f g : ι → ι → ι → ℂ} (hf : IsStructureTensor f) (hg : IsStructureTensor g) {Jc : Fin p → Type*}
    [∀ c, Fintype (Jc c)] [∀ c, DecidableEq (Jc c)] {X Y : ∀ c, ι → Matrix (Jc c) (Jc c) ℂ}
    (hX : IsTensorFamily f X) (hY : IsTensorFamily g Y) {c : ℂ} (hc : c ≠ 0)
    (hYX : ∀ i a, Y i a = c • X i a) (a : ChordDiagram.Space.Completed ℂ p) (P : ℤ[T;T⁻¹]) (t : ℂ)
    (h : tensorSeries hg hY 1 a =
      LaurentPolynomial.eval₂ (Int.castRingHom _) (expUnit (c ^ 2 * t)) P) :
    tensorSeries hf hX 1 a = LaurentPolynomial.eval₂ (Int.castRingHom _) (expUnit t) P := by
  have hscale : tensorSeries hf hX 1 a =
      PowerSeries.rescale (c ^ 2)⁻¹ (tensorSeries hg hY 1 a) := by
    ext e
    rw [tensorSeries_scale hf hg hX hY c 1 hYX, PowerSeries.coeff_rescale, coeff_tensorSeries,
      coeff_tensorSeries, ← mul_assoc, ← mul_pow, one_mul, inv_mul_cancel₀ (pow_ne_zero 2 hc)]
  rw [hscale, h, map_eval₂_intCast _ _ (expUnit t)]
  change PowerSeries.rescale _ (PowerSeries.rescale _ (PowerSeries.exp ℂ)) = _
  rw [PowerSeries.rescale_rescale, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]
  rfl

/-- A multiple of a trace orthonormal basis of `sl_n` is orthonormal for the Killing form. -/
theorem exists_smul_orthonormal_killing {n N : ℕ} (hn : n ≠ 0)
    (b : Module.Basis (Fin N) ℂ (sl (Fin n) ℂ))
    (hb : ∀ i j, slWeightSeries.form ℂ n (b i) (b j) = if i = j then 1 else 0) :
    ∃ (c : ℂ) (bK : Module.Basis (Fin N) ℂ (sl (Fin n) ℂ)), c ≠ 0 ∧ c ^ 2 = (2 * (n : ℂ))⁻¹ ∧
      (∀ a, bK a = c • b a) ∧
      ∀ i j, killingForm ℂ (sl (Fin n) ℂ) (bK i) (bK j) = if i = j then 1 else 0 := by
  have hn0 : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hn)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 * (n : ℂ))⁻¹ two_pos
  have hc0 : c ≠ 0 := fun h => inv_ne_zero hn0 (by rw [← hc, h, zero_pow two_ne_zero])
  have hbK : ∀ a, b.unitsSMul (fun _ => Units.mk0 c hc0) a = c • b a := fun a => by
    simp [Module.Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨c, b.unitsSMul fun _ => Units.mk0 c hc0, hc0, hc, hbK, fun i j => ?_⟩
  rw [hbK, hbK, map_smul, map_smul, LinearMap.smul_apply, killingForm_sl, smul_smul, ← pow_two,
    hc, smul_eq_mul, show ((b i).1 * (b j).1).trace = _ from hb i j]
  split_ifs
  · rw [mul_one, inv_mul_cancel₀ hn0]
  · simp

variable {k : ℕ} {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}
  (π : ∀ j, Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ →ₗ[ℂ] Matrix (Fin (d j)) (Fin (d j)) ℂ)
  (hπ : ∀ j x y, π j (x * y - y * x) = π j x * π j y - π j y * π j x)
  (hirr : ∀ j, ∀ W : Submodule ℂ (Fin (d j) → ℂ), (∀ x, ∀ w ∈ W, π j x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
  (v : ∀ j, Fin (d j) → ℂ) (hv : ∀ j, v j ≠ 0)
  (hup : ∀ j a b, a < b → π j (Matrix.single a b 1) *ᵥ v j = 0)
  (ν : J → Fin (k + 2) → ℂ)
  (hwt : ∀ j x, π j (Matrix.diagonal x) *ᵥ v j = (∑ i, ν j i * x i) • v j)
  {G : J → Fin (k + 1) → ℕ} (hG : Function.Injective G)
  (hν : ∀ j (i : Fin (k + 1)), ν j i.castSucc - ν j i.succ = (G j i.rev : ℂ))
  {N : ℕ} (b : Module.Basis (Fin N) ℂ (sl (Fin (k + 2)) ℂ))
  (hb : ∀ i j, slWeightSeries.form ℂ (k + 2) (b i) (b j) = if i = j then 1 else 0)

include hv hup hwt hν in
omit [Fintype J] [DecidableEq J] in
/-- The vector `v j` is highest of weight `-w₀ (G j)` for the simple coroots. -/
theorem exists_highest_restrictSl {H : LieSubalgebra ℂ (sl (Fin (k + 2)) ℂ)}
    (bH : LieAlgebra.Basis (Fin (k + 1)) H)
    (hbH : ∀ i, (bH.h i : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) =
        Matrix.single i.castSucc i.castSucc (1 : ℂ) - Matrix.single i.succ i.succ 1 ∧
      (bH.e i : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) = Matrix.single i.castSucc i.succ (1 : ℂ))
    {w₀ : List (Fin (k + 1))} (hw₀ : (CartanDatum.typeA (k + 1)).IsLongestWord w₀) (j : J) :
    ∃ u : Fin (d j) → ℂ, u ≠ 0 ∧ (∀ i, restrictSl (π j) (hπ j) (bH.e i) *ᵥ u = 0) ∧
      ∀ i, restrictSl (π j) (hπ j) (bH.h i) *ᵥ u =
        (((-(CartanDatum.typeA (k + 1)).weightWord w₀ fun l => (G j l : ℤ)) i : ℤ) : ℂ) • u := by
  refine ⟨v j, hv j, fun i => ?_, fun i => ?_⟩
  · rw [restrictSl_apply, (hbH i).2]
    exact hup j _ _ Fin.castSucc_lt_succ
  · rw [restrictSl_apply, (hbH i).1, ← Matrix.diagonal_single, ← Matrix.diagonal_single,
      Matrix.diagonal_sub, hwt, hw₀.typeA_weightWord, neg_neg, Function.comp_apply,
      Int.cast_natCast, ← hν]
    congr 1
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

include hirr hv hup hwt hG hν in
/-- The weight of the framed integral for a basis orthonormal for the Killing form is the
coloured invariant at the Killing parameter. -/
theorem isColouredInvariant_blockRep_framedLinkIntegral
    {H : LieSubalgebra ℂ (sl (Fin (k + 2)) ℂ)} (bH : LieAlgebra.Basis (Fin (k + 1)) H)
    (hbA : ∀ i j, bH.A i j = (CartanDatum.typeA (k + 1)).cartan j i)
    (hbH : ∀ i, (bH.h i : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) =
        Matrix.single i.castSucc i.castSucc (1 : ℂ) - Matrix.single i.succ i.succ 1 ∧
      (bH.e i : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) = Matrix.single i.castSucc i.succ (1 : ℂ))
    (bK : Module.Basis (Fin N) ℂ (sl (Fin (k + 2)) ℂ))
    (hKill : ∀ i j, killingForm ℂ (sl (Fin (k + 2)) ℂ) (bK i) (bK j) = if i = j then 1 else 0)
    {f : Fin N → Fin N → Fin N → ℂ} (hf : IsStructureTensor f) {m : ℕ} (κ : Fin m → J)
    (hXK : IsTensorFamily f fun (i : Fin m) a => restrictSl (π (κ i)) (hπ (κ i)) (bK a))
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L.toSphere e) {lab : Fin n → Fin m}
    (hlab : ∀ p, e (lab p) = ReshetikhinTuraev.Component.mk w p) (u : (LaurentSeries ℂ)ˣ)
    (hu : (u : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
      ((4 * (k + 2 : ℕ) : ℂ)⁻¹ / ((Canon.CartanDatum.typeA (k + 1)).weightDenominator : ℂ))
      (PowerSeries.exp ℂ))) :
    IsColouredInvariant (Canon.CartanDatum.typeA (k + 1))
      (u ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) u
      (fun j => WeylModule (Canon.CartanDatum.typeA (k + 1))
        (u ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (G j))
      (Canon.BraidGroup.ofWord w) (κ ∘ lab)
      (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun e => tensorChordWeight hf hXK
        ((Kontsevich.framedLinkIntegral L).term e))) := by
  classical
  have := isSimple_sl k
  have hC := CartanDatum.isFiniteType_typeA (k + 1)
  have hC' := (CartanDatum.isSimple_typeA (Nat.le_add_left 1 k)).2.1
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff _).2 hC
  obtain ⟨-, -, ψ, -, -, hE, hF, hH⟩ :=
    (QuantumGroup.UhB.drinfeldJimboRibbon bH _ hbA hC hC' w₀ hw₀ 0).2
  let ρ : ∀ j, sl (Fin (k + 2)) ℂ →ₗ⁅ℂ⁆ Matrix (Fin (d j)) (Fin (d j)) ℂ :=
    fun j => restrictSl (π j) (hπ j)
  rw [Kontsevich.ofPowerSeries_colouredWeight_framedLinkIntegral_eq_trace bK hKill
    (blockRep ρ) completeOrthogonalIdempotents_blockProjection
    (fun j x => commute_blockProjection ρ j x) κ (tensorChordWeight hf hXK)
    (fun u hu => tensorChordWeight_eq_sum_blockRep ρ (fun a => bK a) _ κ hXK u hu)
    L bH _ hbA hC hC' w₀ hw₀ 0 ψ ⟨hE, hF, hH⟩ hw hlab]
  refine QuantumInvariant.isColouredInvariant_colourTrace_of_isLift bH _ hbA hC hC' ⟨0, rfl⟩
    w₀ hw₀ 0 ⟨hE, hF, hH⟩ (V := fun j => Fin (d j) → ℂ)
    (fun j => (Matrix.toLinAlgEquiv' (R := ℂ)).toAlgHom.toLieHom.comp (ρ j)) (fun j W hW => ?_)
    G hG (fun j => ?_) (LinearEquiv.piCurry ℂ fun j (_ : Fin (d j)) => ℂ) (blockRep ρ)
    (fun x v j => funext fun a => ?_) blockProjection (fun j v l => funext fun a => ?_) w
    hw.bijective hlab κ u ?_
  · exact eq_bot_or_eq_top_of_restrictSl (π j) (hπ j) (hirr j) W hW
  · exact exists_highest_restrictSl π hπ v hv hup ν hwt hν bH hbH hw₀ j
  · exact QuantumInvariant.blockDiagonal'_mulVec_apply (fun j => ρ j x) v j a
  · refine (QuantumInvariant.blockDiagonal'_mulVec_apply (Pi.single j 1) v l a).trans ?_
    rcases eq_or_ne l j with rfl | h
    · simp [Sigma.curry]
    · simp [h]
  · rw [hu, killingForm_sl, (hbH 0).1, show (CartanDatum.typeA (k + 1)).d 0 = 1 from rfl]
    congr 4
    simp [Matrix.sub_mul, Matrix.mul_sub]
    ring

include hirr hv hup hwt hG hν in
/-- **The weight of the framed integral in one representation for every component** is the
coloured invariant of a labelled closure at `q = exp h`. -/
theorem ofPowerSeries_tensorSeries_framedLinkIntegral_eq {m : ℕ} (κ : Fin m → J)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L.toSphere e) {lab : Fin n → Fin m}
    (hlab : ∀ p, e (lab p) = ReshetikhinTuraev.Component.mk w p)
    {s : (LaurentSeries ℂ)ˣ}
    (hs : (s : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
      ((2 * (Canon.CartanDatum.typeA (k + 1)).weightDenominator : ℂ)⁻¹) (PowerSeries.exp ℂ)))
    {x : LaurentSeries ℂ}
    (hx : IsColouredInvariant (Canon.CartanDatum.typeA (k + 1))
      (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) s
      (fun j => WeylModule (Canon.CartanDatum.typeA (k + 1))
        (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (G j))
      (Canon.BraidGroup.ofWord w) (κ ∘ lab) x) :
    HahnSeries.ofPowerSeries ℤ ℂ (tensorSeries (isStructureTensor_slStructure b hb)
      (isTensorFamily_slStructure b hb fun c => restrictSl (π (κ c)) (hπ (κ c))) 1
      (Kontsevich.framedLinkIntegral L)) = x := by
  classical
  have := isSimple_sl k
  set n' : ℂ := ((k + 2 : ℕ) : ℂ) with hn'
  have hn0 : n' ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set C := CartanDatum.typeA (k + 1)
  obtain ⟨H, bH, hA, hbH⟩ := exists_basis_cartanMatrix_A_coe ℂ (k + 1)
  have hC : C.IsFiniteType := CartanDatum.isFiniteType_typeA _
  have hbA : ∀ i j, bH.A i j = C.cartan j i := fun i j => by
    rw [hA, CartanDatum.typeA_cartan_apply]
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  obtain ⟨c, bK, hc0, hc, hbK, hKill⟩ := exists_smul_orthonormal_killing
    (show k + 2 ≠ 0 by omega) b hb
  let ρ : ∀ j, sl (Fin (k + 2)) ℂ →ₗ⁅ℂ⁆ Matrix (Fin (d j)) (Fin (d j)) ℂ :=
    fun j => restrictSl (π j) (hπ j)
  have hXK : IsTensorFamily (fun i j l => c * slStructure b i j l)
      fun (i : Fin m) a => ρ (κ i) (bK a) := by
    simpa only [hbK, map_smul] using
      (isTensorFamily_slStructure b hb fun i : Fin m => ρ (κ i)).const_smul c
  -- one Laurent polynomial
  obtain ⟨P, hP⟩ := Canon.LusztigSpecialisation.exists_laurent_isColouredInvariant
    (C.isFiniteType_toOther hC) G (Canon.BraidGroup.ofWord w) (κ ∘ lab) hx.2.2.2.1
  set L₀ := (Canon.CartanDatum.typeA (k + 1)).weightDenominator
  set uK : (LaurentSeries ℂ)ˣ := Units.map (HahnSeries.ofPowerSeries ℤ ℂ).toMonoidHom
    (expUnit ((4 * n' : ℂ)⁻¹ / L₀))
  have hD2 : IsColouredInvariant C.toOther (uK ^ L₀) uK
      (fun j => WeylModule C.toOther (uK ^ L₀) (G j)) (Canon.BraidGroup.ofWord w) (κ ∘ lab)
      (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun e => tensorChordWeight
        ((isStructureTensor_slStructure b hb).const_mul c) hXK
          ((Kontsevich.framedLinkIntegral L).term e))) := isColouredInvariant_blockRep_framedLinkIntegral π hπ hirr v hv hup ν hwt hG hν bH
    hbA (fun i => ⟨(hbH i).1, (hbH i).2.1⟩) bK hKill
    ((isStructureTensor_slStructure b hb).const_mul c) κ hXK L hw hlab uK rfl
  have hK : HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun e => tensorChordWeight
      ((isStructureTensor_slStructure b hb).const_mul c) hXK
        ((Kontsevich.framedLinkIntegral L).term e)) =
      HahnSeries.ofPowerSeries ℤ ℂ (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
        (expUnit ((4 * n' : ℂ)⁻¹ / L₀)) P) := by
    rw [map_eval₂_intCast _ _ uK rfl]
    exact hD2.unique (C.isFiniteType_toOther hC) (hP _ uK rfl)
  have hS := HahnSeries.ofPowerSeries_injective hK
  rw [tensorSeries_eq_eval₂_of_scale (isStructureTensor_slStructure b hb) _
      (isTensorFamily_slStructure b hb fun c => ρ (κ c)) hXK hc0 (fun i a => by rw [hbK, map_smul])
      _ P ((2 * L₀ : ℂ)⁻¹) (by
        rw [show c ^ 2 * (2 * (L₀ : ℂ))⁻¹ = (4 * n' : ℂ)⁻¹ / L₀ by
          rw [hc, ← hn']; ring, ← hS]
        ext e
        rw [coeff_tensorSeries, PowerSeries.coeff_mk, one_pow, one_mul]),
    map_eval₂_intCast _ _ s hs.symm]
  exact (hP _ s rfl).unique (C.isFiniteType_toOther hC) hx

include hirr hv hup hwt hG hν in
/-- **The weight of the unknot in one representation** is the quantum dimension. -/
theorem ofPowerSeries_tensorSeries_framedLinkIntegral_hump (j : J) {s : (LaurentSeries ℂ)ˣ}
    (hs : (s : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
      ((2 * (Canon.CartanDatum.typeA (k + 1)).weightDenominator : ℂ)⁻¹) (PowerSeries.exp ℂ))) :
    HahnSeries.ofPowerSeries ℤ ℂ (tensorSeries (isStructureTensor_slStructure b hb)
      (isTensorFamily_slStructure b hb fun _ : Fin 1 => restrictSl (π j) (hπ j)) 1
      (Kontsevich.framedLinkIntegral ⟨Kontsevich.hump, 0⟩)) =
      (Canon.CartanDatum.typeA (k + 1)).weylQuantumDimension
        (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (G j) := by
  have hC := (CartanDatum.typeA (k + 1)).isFiniteType_toOther (CartanDatum.isFiniteType_typeA _)
  obtain ⟨x, hx⟩ := Canon.LusztigSpecialisation.exists_isColouredInvariant_weylModule G hC
    (s := s) rfl (Canon.BraidGroup.ofWord ([] : List (Fin (1 - 1) × Bool))) (fun _ => j)
    fun _ => rfl
  have hw : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Kontsevich.hump, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1).toSphere
      (fun _ => ReshetikhinTuraev.Component.mk [] 0) := by
    obtain ⟨f, L', hf, hiso, he, hfr⟩ := Braid.isFramedClosure_nil_unknot
    exact ⟨f, L', hf,
      (Knot.Link.IsotopicB.toSphere Kontsevich.Invariance.unknot_isotopic_hump).symm.trans hiso,
      he, hfr⟩
  rw [ofPowerSeries_tensorSeries_framedLinkIntegral_eq π hπ hirr v hv hup ν hwt hG hν b hb
    (fun _ => j) ⟨Kontsevich.hump, 0⟩ hw (lab := fun _ => 0)
    (fun p => congrArg _ (Subsingleton.elim 0 p)) hs hx]
  rw [Canon.BraidGroup.ofWord_nil] at hx
  rw [hx.eq_prod_one, Fin.prod_univ_one]
  rfl

include hirr hv hup hwt hG hν in
/-- **The series of `σ Ž(T)` in irreducible representations of `sl_n`** is, times the dimensions,
the expansion at `q = exp ħ` of the quantum dimensions times the coloured invariant of a braid
whose framed closure is that of `T`. -/
theorem ofPowerSeries_prod_dim_mul_mk_tensorPolynomial_symmetrizedIntegral {m : ℕ} (κ : Fin m → J)
    (Φ : MvPolynomial (Colour m × Fin N) ℂ →ₗ[ℂ] ℂ)
    (hΦ : ∀ c : Colour m → List (Fin N), Φ (∏ s, indexProd ℂ m s (c s)) =
      ∏ s, (((c s).length.factorial : ℂ)⁻¹ * ((c s).permutations.map
        (tensorTrace (fun s a => restrictSl (π (κ s)) (hπ (κ s)) (b a)) s)).sum))
    {T : TangleB m 0} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin m → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w L.toSphere e) {lab : Fin n → Fin m}
    (hlab : ∀ p, e (lab p) = ReshetikhinTuraev.Component.mk w p)
    {s : (LaurentSeries ℂ)ˣ}
    (hs : (s : LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
      ((2 * (Canon.CartanDatum.typeA (k + 1)).weightDenominator : ℂ)⁻¹) (PowerSeries.exp ℂ)))
    {x : LaurentSeries ℂ}
    (hx : IsColouredInvariant (Canon.CartanDatum.typeA (k + 1))
      (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) s
      (fun j => WeylModule (Canon.CartanDatum.typeA (k + 1))
        (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (G j))
      (Canon.BraidGroup.ofWord w) (κ ∘ lab) x) :
    HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, PowerSeries.C (d (κ i) : ℂ)) *
      PowerSeries.mk fun e => Φ (tensorPolynomial ℂ m (isStructureTensor_slStructure b hb)
        (GradedCompletion.component _ e (Aarhus.symmetrizedIntegral T L.framing)))) =
      (∏ i, (Canon.CartanDatum.typeA (k + 1)).weylQuantumDimension
        (s ^ (Canon.CartanDatum.typeA (k + 1)).weightDenominator) (G (κ i))) * x := by
  have hX := isTensorFamily_slStructure b hb fun i => restrictSl (π (κ i)) (hπ (κ i))
  have hJ : ∀ i, (Fintype.card (Fin (d (κ i))) : ℂ) ≠ 0 := fun i h => by
    rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at h
    exact hv (κ i) (funext fun a => h.elim a)
  have hsc : ∀ (i : Fin m) (Q : Matrix (Fin (d (κ i))) (Fin (d (κ i))) ℂ),
      (∀ a, Commute Q (restrictSl (π (κ i)) (hπ (κ i)) (b a))) → ∃ r : ℂ, Q = r • 1 :=
    fun i Q hQ => exists_eq_smul_one_of_forall_commute (restrictSl (π (κ i)) (hπ (κ i)))
      (eq_bot_or_eq_top_of_restrictSl _ _ (hirr (κ i))) fun y => by
        rw [← b.sum_repr y, map_sum]
        exact Commute.sum_right _ _ _ fun a _ => by
          rw [map_smul]
          exact (hQ a).smul_right _
  have key := Aarhus.prod_card_mul_mk_tensorPolynomial_symmetrizedIntegral
    (isStructureTensor_slStructure b hb) hX Φ hΦ hJ hsc 1 hT hTL
  simp only [one_pow, one_mul, Fintype.card_fin] at key
  rw [key, map_mul, map_prod,
    ofPowerSeries_tensorSeries_framedLinkIntegral_eq π hπ hirr v hv hup ν hwt hG hν b hb κ L hw
      hlab hs hx]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    ofPowerSeries_tensorSeries_framedLinkIntegral_hump π hπ hirr v hv hup ν hwt hG hν b hb (κ i) hs

end OhtsukiGauss

end

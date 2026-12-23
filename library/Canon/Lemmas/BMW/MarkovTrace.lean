import Canon.Lemmas.BMW.TensorRep
import Canon.Lemmas.BMW.MarkovFamily
import Canon.Lemmas.BMW.Family
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

section

/-!
# The Markov trace of a Birman–Murakami–Wenzl braiding datum

A braiding datum over a field `F` with a square root `i` of `-1` gives, for every `n`, a
representation of the Birman–Murakami–Wenzl algebra with parameters `a = -i a_D` and
`z = i (q - q⁻¹)` on the tensor power `V^{⊗ n}`: the crossing generators act by `i X` and the
cup–cap generators by `-E` on neighbouring tensor factors. The traces of these operators
against the tensor powers of the charge, divided by powers of the loop value, form a Markov
family in the sense of `BMWAlgebraB.IsMarkovFamily`.

## Main results

* `BMW.Datum.rep`: the representation on the tensor power.
* `BMW.Datum.markovTrace`: the weighted trace.
* `BMW.Datum.isMarkovFamily`, `BMW.Datum.exists_isMarkovFamily`: the Markov family.
-/

open TensorProduct

namespace BMW

section Site

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- The tensor power of `f` on `V^{⊗ (n + 1)}` is `f` on the last factor times the tensor
power of `f` on the first `n` factors. -/
theorem map_succ_eq_oneSite_mul (n : ℕ) (f : Module.End F V) :
    (PiTensorProduct.map fun _ : Fin (n + 1) => f) =
      YangBaxter.oneSite F V (Fin.last n) f *
        (YangBaxter.joinLast F V n).conj
          (LinearMap.rTensor V (PiTensorProduct.map fun _ : Fin n => f)) := by
  rw [← YangBaxter.joinLast_conj_map, ← YangBaxter.joinLast_conj_lTensor, Module.End.mul_eq_comp,
    ← LinearEquiv.conj_comp, LinearMap.lTensor, LinearMap.rTensor, ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id]

/-- The zeroth tensor power of an endomorphism is the identity. -/
theorem map_tensorPower_zero (f : Module.End F V) :
    (PiTensorProduct.map fun _ : Fin 0 => f) = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, Module.End.one_apply]
  congr 1
  funext j
  exact j.elim0

variable [FiniteDimensional F V]

/-- For neighbouring positions `i` and `j = i + 1` there is a homomorphism of algebras from
the endomorphisms of `(V ⊗ V) ⊗ V` to those of the tensor power that sends an operator on the
first two factors to the same operator at position `i` and an operator on the last two
factors to the same operator at position `j`. -/
theorem exists_adjacentSite_algHom {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) :
    ∃ Φ : Module.End F ((V ⊗[F] V) ⊗[F] V) →ₐ[F] Module.End F (⨂[F]^n V),
      (∀ A, Φ (LinearMap.rTensor V A) = YangBaxter.adjacentSite F V n i A) ∧
      (∀ A, Φ (YangBaxter.lTensorAssoc F V A) = YangBaxter.adjacentSite F V n j A) := by
  have hjn := j.isLt
  have hj : ∀ A, YangBaxter.adjacentSite F V n j A =
      YangBaxter.twoSite F V (i := (⟨i.val + 1, by omega⟩ : Fin n))
        (j := (⟨i.val + 2, by omega⟩ : Fin n)) (by simp [Fin.ext_iff]) A := by
    intro A
    unfold YangBaxter.adjacentSite
    congr 2 <;> simp [h]
  refine ⟨YangBaxter.threeSite (i := (⟨i.val, by omega⟩ : Fin n))
    (j := (⟨i.val + 1, by omega⟩ : Fin n)) (l := (⟨i.val + 2, by omega⟩ : Fin n))
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
    fun A => ?_, fun A => ?_⟩
  · rw [YangBaxter.threeSite_rTensor]
    rfl
  · rw [YangBaxter.threeSite_lTensorAssoc, hj]

/-- Through `joinLast`, an operator at position `i` of `V^{⊗ n}`, tensored with the identity,
is the same operator at position `i` of `V^{⊗ (n + 1)}`. -/
theorem joinLast_conj_rTensor_adjacentSite (n : ℕ) (i : Fin (n - 1))
    (A : Module.End F (V ⊗[F] V)) :
    (YangBaxter.joinLast F V n).conj (LinearMap.rTensor V (YangBaxter.adjacentSite F V n i A)) =
      YangBaxter.adjacentSite F V (n + 1)
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) A := by
  unfold YangBaxter.adjacentSite
  rw [YangBaxter.joinLast_conj_rTensor_twoSite]

/-- The trace of `A ⊗ id` times the tensor power of `f` on `V^{⊗ (n + 1)}` is the trace of
`A` times the tensor power of `f` on `V^{⊗ n}`, times the trace of `f`. -/
theorem trace_conj_rTensor_mul_map (n : ℕ) (A : Module.End F (⨂[F]^n V)) (f : Module.End F V) :
    LinearMap.trace F (⨂[F]^(n + 1) V)
        ((YangBaxter.joinLast F V n).conj (LinearMap.rTensor V A) *
          PiTensorProduct.map fun _ : Fin (n + 1) => f) =
      LinearMap.trace F (⨂[F]^n V) (A * PiTensorProduct.map fun _ : Fin n => f) *
        LinearMap.trace F V f := by
  rw [← YangBaxter.joinLast_conj_map, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj', LinearMap.rTensor, ← TensorProduct.map_comp, LinearMap.id_comp,
    LinearMap.trace_tensorProduct', Module.End.mul_eq_comp]

/-- The trace identity for the last strand: if the partial trace of `Y ∘ (id ⊗ f)` is the
scalar `c`, then inside the trace against the tensor power of `f` the operator `Y` at the last
position of `V^{⊗ (n + 2)}`, after an operator `A ⊗ id`, contributes the factor `c`. -/
theorem trace_conj_rTensor_mul_adjacentSite_mul_map (n : ℕ) (A : Module.End F (⨂[F]^(n + 1) V))
    (f : Module.End F V) (Y : Module.End F (V ⊗[F] V)) (c : F)
    (hY : YangBaxter.partialTraceRight F V V (Y ∘ₗ LinearMap.lTensor V f) = c • LinearMap.id) :
    LinearMap.trace F (⨂[F]^(n + 2) V)
        ((YangBaxter.joinLast F V (n + 1)).conj (LinearMap.rTensor V A) *
          YangBaxter.adjacentSite F V (n + 2) (Fin.last n) Y *
          PiTensorProduct.map fun _ : Fin (n + 2) => f) =
      c * LinearMap.trace F (⨂[F]^(n + 1) V)
        (A * PiTensorProduct.map fun _ : Fin (n + 1) => f) := by
  have hadj : YangBaxter.adjacentSite F V (n + 2) (Fin.last n) Y =
      YangBaxter.twoSite F V (i := (Fin.last n).castSucc) (j := Fin.last (n + 1))
        (Fin.castSucc_lt_last (Fin.last n)).ne Y := by
    unfold YangBaxter.adjacentSite
    congr 2
  have hlast : YangBaxter.oneSite F V (Fin.last (n + 1)) f =
      YangBaxter.twoSite F V (i := (Fin.last n).castSucc) (j := Fin.last (n + 1))
        (Fin.castSucc_lt_last (Fin.last n)).ne (LinearMap.lTensor V f) := by
    rw [LinearMap.lTensor, YangBaxter.twoSite_map, ← Module.End.one_eq_id, map_one, one_mul]
  rw [map_succ_eq_oneSite_mul, hadj, hlast, ← mul_assoc,
    mul_assoc _ (YangBaxter.twoSite F V _ Y), ← map_mul,
    YangBaxter.trace_rTensor_mul_twoSite_mul_rTensor, Module.End.mul_eq_comp Y, hY, map_smul,
    ← Module.End.one_eq_id, map_one, mul_smul_comm, mul_one, smul_mul_assoc, map_smul,
    smul_eq_mul]

/-- The trace of the identity of the zeroth tensor power is `1`. -/
theorem trace_tensorPower_zero : LinearMap.trace F (⨂[F]^0 V) 1 = 1 := by
  rw [LinearMap.trace_one,
    (PiTensorProduct.isEmptyEquiv (R := F) (s := fun _ : Fin 0 => V) (Fin 0)).finrank_eq,
    Module.finrank_self, Nat.cast_one]

end Site

namespace Datum

open YangBaxter

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (b : Module.Basis ι F V) (d : Datum F F ι)

/-- The braiding operator at position `k` of the tensor power. -/
noncomputable def siteX (n : ℕ) (k : Fin (n - 1)) : Module.End F (⨂[F]^n V) :=
  adjacentSite F V n k (d.opX b)

/-- The inverse braiding operator at position `k` of the tensor power. -/
noncomputable def siteXinv (n : ℕ) (k : Fin (n - 1)) : Module.End F (⨂[F]^n V) :=
  adjacentSite F V n k (d.opXinv b)

/-- The operator `E` at position `k` of the tensor power. -/
noncomputable def siteE (n : ℕ) (k : Fin (n - 1)) : Module.End F (⨂[F]^n V) :=
  adjacentSite F V n k (d.opE b)

variable {n : ℕ}

/-- At every position the inverse braiding operator is a right inverse of the braiding
operator. -/
theorem siteX_mul_siteXinv (k : Fin (n - 1)) : d.siteX b n k * d.siteXinv b n k = 1 := by
  rw [siteX, siteXinv, ← map_mul, opX_mul_opXinv, map_one]

/-- At every position the inverse braiding operator is a left inverse of the braiding
operator. -/
theorem siteXinv_mul_siteX (k : Fin (n - 1)) : d.siteXinv b n k * d.siteX b n k = 1 := by
  rw [siteX, siteXinv, ← map_mul, opXinv_mul_opX, map_one]

/-- The skein relation in the Dubrovnik form at position `k`. -/
theorem siteX_sub_siteXinv (k : Fin (n - 1)) :
    d.siteX b n k - d.siteXinv b n k = (d.q - d.q⁻¹) • (1 - d.siteE b n k) := by
  rw [siteX, siteXinv, siteE, ← map_sub, opX_sub_opXinv, map_smul, map_sub, map_one]

/-- At position `k` the braiding operator absorbs into `E` on the left. -/
theorem siteX_mul_siteE (k : Fin (n - 1)) :
    d.siteX b n k * d.siteE b n k = d.a⁻¹ • d.siteE b n k := by
  rw [siteX, siteE, ← map_mul, opX_mul_opE, map_smul]

/-- At position `k` the braiding operator absorbs into `E` on the right. -/
theorem siteE_mul_siteX (k : Fin (n - 1)) :
    d.siteE b n k * d.siteX b n k = d.a⁻¹ • d.siteE b n k := by
  rw [siteX, siteE, ← map_mul, opE_mul_opX, map_smul]

/-- Braiding operators at positions that differ by at least two commute. -/
theorem siteX_comm {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    d.siteX b n i * d.siteX b n j = d.siteX b n j * d.siteX b n i :=
  (adjacentSite_commute h _ _).eq

/-- The braid relation between braiding operators at neighbouring positions. -/
theorem siteX_braid {i j : Fin (n - 1)} (h : j.val = i.val + 1) :
    d.siteX b n i * d.siteX b n j * d.siteX b n i =
      d.siteX b n j * d.siteX b n i * d.siteX b n j := by
  obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
  have := congrArg Φ (d.opX_braid b)
  simp only [map_mul, hL, hR] at this
  exact this

/-- The relation `E_i E_j E_i = E_i` for neighbouring positions. -/
theorem siteE_siteE_siteE {i j : Fin (n - 1)} (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    d.siteE b n i * d.siteE b n j * d.siteE b n i = d.siteE b n i := by
  rcases h with h | h
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opE_L_R_L b)
    simp only [map_mul, hL, hR] at this
    exact this
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opE_R_L_R b)
    simp only [map_mul, hL, hR] at this
    exact this

/-- The relation `X_i X_j E_i = E_j E_i` for neighbouring positions. -/
theorem siteX_siteX_siteE {i j : Fin (n - 1)} (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    d.siteX b n i * d.siteX b n j * d.siteE b n i = d.siteE b n j * d.siteE b n i := by
  rcases h with h | h
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opX_L_R_opE_L b)
    simp only [map_mul, hL, hR] at this
    exact this
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opX_R_L_opE_R b)
    simp only [map_mul, hL, hR] at this
    exact this

/-- The relation `E_i X_j X_i = E_i E_j` for neighbouring positions. -/
theorem siteE_siteX_siteX {i j : Fin (n - 1)} (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    d.siteE b n i * d.siteX b n j * d.siteX b n i = d.siteE b n i * d.siteE b n j := by
  rcases h with h | h
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opE_L_opX_R_L b)
    simp only [map_mul, hL, hR] at this
    exact this
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opE_R_opX_L_R b)
    simp only [map_mul, hL, hR] at this
    exact this

/-- The relation `E_i X_j E_i = a E_i` for neighbouring positions. -/
theorem siteE_siteX_siteE {i j : Fin (n - 1)} (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    d.siteE b n i * d.siteX b n j * d.siteE b n i = d.a • d.siteE b n i := by
  rcases h with h | h
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opE_L_opX_R_opE_L b)
    simp only [map_mul, map_smul, hL, hR] at this
    exact this
  · obtain ⟨Φ, hL, hR⟩ := exists_adjacentSite_algHom (F := F) (V := V) h
    have := congrArg Φ (d.opE_R_opX_L_opE_R b)
    simp only [map_mul, map_smul, hL, hR] at this
    exact this

section Kauffman

variable (i : F) (hi : i * i = -1)

/-- The crossing generator of the Kauffman form at position `k`: the unit `i X` with inverse
`-i X⁻¹`, for a square root `i` of `-1`. -/
noncomputable def siteG (n : ℕ) (k : Fin (n - 1)) : (Module.End F (⨂[F]^n V))ˣ where
  val := i • d.siteX b n k
  inv := (-i) • d.siteXinv b n k
  val_inv := by
    rw [smul_mul_smul_comm, siteX_mul_siteXinv, mul_neg, hi, neg_neg, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, siteXinv_mul_siteX, neg_mul, hi, neg_neg, one_smul]

include hi in
/-- The inverse of a square root of `-1` is its negative. -/
theorem inv_eq_neg_of_mul_self : i⁻¹ = -i :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, hi, neg_neg])

variable (a z : Fˣ) (ha : (a : F) = -(i * d.a)) (hz : (z : F) = i * (d.q - d.q⁻¹))

include hi ha in
/-- The inverse of the Kauffman twist parameter. -/
theorem val_inv_kauffman : ((a⁻¹ : Fˣ) : F) = i * d.a⁻¹ := by
  rw [Units.val_inv_eq_inv_val, ha, ← neg_inv, mul_inv, inv_eq_neg_of_mul_self i hi]
  ring

/-- The representation of the Birman–Murakami–Wenzl algebra with parameters `a = -i a_D` and
`z = i (q - q⁻¹)` on the tensor power `V^{⊗ n}`: the generator `g k` acts by `i X` and the
generator `e k` by `-E` at position `k`. -/
noncomputable def rep (n : ℕ) : BMWAlgebraB F a z n →ₐ[F] Module.End F (⨂[F]^n V) :=
  BMWAlgebraB.lift a z (d.siteG b i hi n) (fun k => (-1 : F) • d.siteE b n k)
    (fun k => by
      change i • d.siteX b n k + (-i) • d.siteXinv b n k = _
      rw [hz]
      linear_combination (norm := module) i • d.siteX_sub_siteXinv b k)
    (fun k l h => by
      change i • d.siteX b n k * i • d.siteX b n l * i • d.siteX b n k =
        i • d.siteX b n l * i • d.siteX b n k * i • d.siteX b n l
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [d.siteX_braid b h])
    (fun k l h => by
      change i • d.siteX b n k * i • d.siteX b n l = i • d.siteX b n l * i • d.siteX b n k
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [d.siteX_comm b h])
    (fun k l h => by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [d.siteE_siteE_siteE b h]
      congr 1
      norm_num)
    (fun k l h => by
      change i • d.siteX b n k * i • d.siteX b n l * (-1 : F) • d.siteE b n k =
        (-1 : F) • d.siteE b n l * (-1 : F) • d.siteE b n k
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [d.siteX_siteX_siteE b h]
      congr 1
      linear_combination -hi)
    (fun k l h => by
      change (-1 : F) • d.siteE b n k * i • d.siteX b n l * i • d.siteX b n k =
        (-1 : F) • d.siteE b n k * (-1 : F) • d.siteE b n l
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [d.siteE_siteX_siteX b h]
      congr 1
      linear_combination -hi)
    (fun k => by
      change i • d.siteX b n k * (-1 : F) • d.siteE b n k = _
      rw [d.val_inv_kauffman i hi a ha]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, siteX_mul_siteE]
      congr 1
      ring)
    (fun k => by
      change (-1 : F) • d.siteE b n k * i • d.siteX b n k = _
      rw [d.val_inv_kauffman i hi a ha]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, siteE_mul_siteX]
      congr 1
      ring)
    (fun k l h => by
      change (-1 : F) • d.siteE b n k * i • d.siteX b n l * (-1 : F) • d.siteE b n k = _
      rw [ha]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [d.siteE_siteX_siteE b h, smul_smul]
      congr 1
      ring)

/-- The representation sends the generator `g k` to `i X` at position `k`. -/
theorem rep_g (n : ℕ) (k : Fin (n - 1)) :
    d.rep b i hi a z ha hz n (BMWAlgebraB.g a z k) = i • d.siteX b n k :=
  BMWAlgebraB.lift_g ..

/-- The representation sends the inverse of the generator `g k` to `-i X⁻¹` at position `k`. -/
theorem rep_g_inv (n : ℕ) (k : Fin (n - 1)) :
    d.rep b i hi a z ha hz n (((BMWAlgebraB.g a z k)⁻¹ : (BMWAlgebraB F a z n)ˣ) :
      BMWAlgebraB F a z n) = (-i) • d.siteXinv b n k :=
  BMWAlgebraB.lift_g_inv ..

/-- The representation sends the generator `e k` to `-E` at position `k`. -/
theorem rep_e (n : ℕ) (k : Fin (n - 1)) :
    d.rep b i hi a z ha hz n (BMWAlgebraB.e a z k) = (-1 : F) • d.siteE b n k :=
  BMWAlgebraB.lift_e ..

/-- The tensor power of the charge operator. -/
noncomputable def powμ (n : ℕ) : Module.End F (⨂[F]^n V) :=
  PiTensorProduct.map fun _ : Fin n => d.opμ b

/-- The braiding operator at position `k` commutes with the tensor power of the charge. -/
theorem siteX_commute_powμ (k : Fin (n - 1)) : Commute (d.siteX b n k) (d.powμ b n) :=
  twoSite_commute_map _ _ _ (d.opX_comp_map_opμ b)

/-- The inverse braiding operator at position `k` commutes with the tensor power of the
charge. -/
theorem siteXinv_commute_powμ (k : Fin (n - 1)) : Commute (d.siteXinv b n k) (d.powμ b n) :=
  twoSite_commute_map _ _ _ (d.opXinv_comp_map_opμ b)

/-- The operator `E` at position `k` commutes with the tensor power of the charge. -/
theorem siteE_commute_powμ (k : Fin (n - 1)) : Commute (d.siteE b n k) (d.powμ b n) :=
  twoSite_commute_map _ _ _ (d.opE_comp_map_opμ b)

/-- Every operator of the representation commutes with the tensor power of the charge. -/
theorem rep_commute_powμ (n : ℕ) (x : BMWAlgebraB F a z n) :
    Commute (d.rep b i hi a z ha hz n x) (d.powμ b n) := by
  refine BMWAlgebraB.induction a z (C := fun x => Commute (d.rep b i hi a z ha hz n x)
    (d.powμ b n)) (fun r => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) x
  · rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_left r _
  · rw [rep_g]
    exact (d.siteX_commute_powμ b k).smul_left i
  · rw [rep_g_inv]
    exact (d.siteXinv_commute_powμ b k).smul_left (-i)
  · rw [rep_e]
    exact (d.siteE_commute_powμ b k).smul_left (-1)
  · rw [map_add]
    exact hx.add_left hy
  · rw [map_mul]
    exact hx.mul_left hy

/-- The representations on `n` and on `n + 1` strands are compatible with the standard map of
the tower: an included element acts by its operator tensored with the identity. -/
theorem rep_incl (n : ℕ) (x : BMWAlgebraB F a z n) :
    d.rep b i hi a z ha hz (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ n) x) =
      (joinLast F V n).conj (LinearMap.rTensor V (d.rep b i hi a z ha hz n x)) := by
  have h : (d.rep b i hi a z ha hz (n + 1)).comp (BMWAlgebraB.incl a z (Nat.le_succ n)) =
      (((joinLast F V n).conjAlgEquiv F).toAlgHom.comp
        (Module.End.rTensorAlgHom (R := F) (M := ⨂[F]^n V) (N := V))).comp
        (d.rep b i hi a z ha hz n) := by
    refine BMWAlgebraB.algHom_ext a z (fun k => ?_) (fun k => ?_)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, BMWAlgebraB.incl_g, rep_g, rep_g, map_smul,
        siteX, siteX]
      change _ = i • (joinLast F V n).conj (LinearMap.rTensor V _)
      rw [joinLast_conj_rTensor_adjacentSite]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, BMWAlgebraB.incl_e, rep_e, rep_e, map_smul,
        siteE, siteE]
      change _ = (-1 : F) • (joinLast F V n).conj (LinearMap.rTensor V _)
      rw [joinLast_conj_rTensor_adjacentSite]
  exact congrArg (fun φ => φ x) h

include hi ha hz in
/-- The loop value of the Kauffman form is the negative of the loop value of the datum. -/
theorem delta_kauffman : BMWAlgebraB.delta a z = -d.loopValue := by
  rw [BMWAlgebraB.delta, d.val_inv_kauffman i hi a ha, Units.val_inv_eq_inv_val, ha, hz, loopValue,
    mul_inv, inv_eq_neg_of_mul_self i hi]
  linear_combination ((d.a - d.a⁻¹) / (d.q - d.q⁻¹)) * hi

/-- The Markov trace on `n` strands: the trace of the operator of `x` times the tensor power
of the charge, divided by the `n`-th power of the loop value. -/
noncomputable def markovTrace (n : ℕ) : BMWAlgebraB F a z n →ₗ[F] F :=
  (d.loopValue⁻¹ ^ n) • (LinearMap.trace F (⨂[F]^n V) ∘ₗ LinearMap.mulRight F (d.powμ b n) ∘ₗ
    (d.rep b i hi a z ha hz n).toLinearMap)

/-- The value of the Markov trace. -/
theorem markovTrace_apply (n : ℕ) (x : BMWAlgebraB F a z n) :
    d.markovTrace b i hi a z ha hz n x =
      d.loopValue⁻¹ ^ n * LinearMap.trace F (⨂[F]^n V) (d.rep b i hi a z ha hz n x * d.powμ b n) :=
  rfl

/-- The Markov traces are compatible with the standard maps of the tower. -/
theorem markovTrace_incl (hδ : d.loopValue ≠ 0) (n : ℕ) (x : BMWAlgebraB F a z n) :
    d.markovTrace b i hi a z ha hz (n + 1) (BMWAlgebraB.incl a z (Nat.le_succ n) x) =
      d.markovTrace b i hi a z ha hz n x := by
  rw [markovTrace_apply, markovTrace_apply, rep_incl, powμ, trace_conj_rTensor_mul_map, trace_opμ,
    pow_succ]
  field_simp
  rfl

/-- The Markov trace on one strand sends `1` to `1`. -/
theorem markovTrace_one (hδ : d.loopValue ≠ 0) : d.markovTrace b i hi a z ha hz 1 1 = 1 := by
  have h := d.markovTrace_incl b i hi a z ha hz hδ 0 1
  rw [map_one] at h
  rw [h, markovTrace_apply, map_one, one_mul, powμ, map_tensorPower_zero, trace_tensorPower_zero,
    pow_zero, one_mul]

/-- The Markov trace is a trace. -/
theorem markovTrace_mul_comm (n : ℕ) (x y : BMWAlgebraB F a z n) :
    d.markovTrace b i hi a z ha hz n (x * y) = d.markovTrace b i hi a z ha hz n (y * x) := by
  rw [markovTrace_apply, markovTrace_apply, map_mul (d.rep b i hi a z ha hz n),
    map_mul (d.rep b i hi a z ha hz n)]
  congr 1
  rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc,
      ← (d.rep_commute_powμ b i hi a z ha hz n x).eq,
    mul_assoc]

/-- The Markov property for the last crossing generator. -/
theorem markovTrace_mul_g (hδ : d.loopValue ≠ 0) (n : ℕ) (x : BMWAlgebraB F a z (n + 1)) :
    BMWAlgebraB.delta a z • d.markovTrace b i hi a z ha hz (n + 2)
        (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
          ((BMWAlgebraB.g a z (Fin.last n) : (BMWAlgebraB F a z (n + 2))ˣ) :
            BMWAlgebraB F a z (n + 2))) =
      (a : F) • d.markovTrace b i hi a z ha hz (n + 1) x := by
  have hδ' : d.loopValue * d.loopValue⁻¹ = 1 := mul_inv_cancel₀ hδ
  rw [markovTrace_apply, markovTrace_apply, map_mul (d.rep b i hi a z ha hz (n + 2)), rep_incl,
    rep_g, mul_smul_comm,
    smul_mul_assoc, map_smul, siteX, powμ, powμ,
    trace_conj_rTensor_mul_adjacentSite_mul_map n _ _ _ d.a (d.partialTraceRight_opX b),
    d.delta_kauffman i hi a z ha hz, ha, smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_succ]
  linear_combination (-(i * d.a * d.loopValue⁻¹ ^ (n + 1) *
    LinearMap.trace F (⨂[F]^(n + 1) V) (d.rep b i hi a z ha hz (n + 1) x *
      PiTensorProduct.map fun _ : Fin (n + 1) => d.opμ b))) * hδ'

/-- The Markov property for the inverse of the last crossing generator. -/
theorem markovTrace_mul_g_inv (hδ : d.loopValue ≠ 0) (n : ℕ) (x : BMWAlgebraB F a z (n + 1)) :
    BMWAlgebraB.delta a z • d.markovTrace b i hi a z ha hz (n + 2)
        (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
          (((BMWAlgebraB.g a z (Fin.last n))⁻¹ : (BMWAlgebraB F a z (n + 2))ˣ) :
            BMWAlgebraB F a z (n + 2))) =
      ((a⁻¹ : Fˣ) : F) • d.markovTrace b i hi a z ha hz (n + 1) x := by
  have hδ' : d.loopValue * d.loopValue⁻¹ = 1 := mul_inv_cancel₀ hδ
  rw [markovTrace_apply, markovTrace_apply, map_mul (d.rep b i hi a z ha hz (n + 2)), rep_incl,
    rep_g_inv, mul_smul_comm, smul_mul_assoc, map_smul, siteXinv, powμ, powμ,
    trace_conj_rTensor_mul_adjacentSite_mul_map n _ _ _ d.a⁻¹ (d.partialTraceRight_opXinv b),
    d.delta_kauffman i hi a z ha hz, d.val_inv_kauffman i hi a ha, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, pow_succ]
  linear_combination (i * d.a⁻¹ * d.loopValue⁻¹ ^ (n + 1) *
    LinearMap.trace F (⨂[F]^(n + 1) V) (d.rep b i hi a z ha hz (n + 1) x *
      PiTensorProduct.map fun _ : Fin (n + 1) => d.opμ b)) * hδ'

/-- The Markov property for the last cup–cap generator. -/
theorem markovTrace_mul_e (hδ : d.loopValue ≠ 0) (n : ℕ) (x : BMWAlgebraB F a z (n + 1)) :
    BMWAlgebraB.delta a z • d.markovTrace b i hi a z ha hz (n + 2)
        (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
          (BMWAlgebraB.e a z (Fin.last n) : BMWAlgebraB F a z (n + 2))) =
      d.markovTrace b i hi a z ha hz (n + 1) x := by
  have hδ' : d.loopValue * d.loopValue⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hE : partialTraceRight F V V (d.opE b ∘ₗ LinearMap.lTensor V (d.opμ b)) =
      (1 : F) • LinearMap.id := by
    rw [one_smul, partialTraceRight_opE]
  rw [markovTrace_apply, markovTrace_apply, map_mul (d.rep b i hi a z ha hz (n + 2)), rep_incl,
    rep_e, mul_smul_comm, smul_mul_assoc, map_smul, siteE, powμ, powμ,
    trace_conj_rTensor_mul_adjacentSite_mul_map n _ _ _ 1 hE,
    d.delta_kauffman i hi a z ha hz, smul_eq_mul, smul_eq_mul, pow_succ]
  linear_combination (d.loopValue⁻¹ ^ (n + 1) *
    LinearMap.trace F (⨂[F]^(n + 1) V) (d.rep b i hi a z ha hz (n + 1) x *
      PiTensorProduct.map fun _ : Fin (n + 1) => d.opμ b)) * hδ'

/-- The traces `markovTrace` form a Markov family on the tower of Birman–Murakami–Wenzl
algebras with parameters `a = -i a_D` and `z = i (q - q⁻¹)`, as soon as the loop value of the
datum is not zero. -/
theorem isMarkovFamily (hδ : d.loopValue ≠ 0) :
    BMWAlgebraB.IsMarkovFamily a z (d.markovTrace b i hi a z ha hz) where
  one := d.markovTrace_one b i hi a z ha hz hδ
  tower := d.markovTrace_incl b i hi a z ha hz hδ
  comm := d.markovTrace_mul_comm b i hi a z ha hz
  mul_g := d.markovTrace_mul_g b i hi a z ha hz hδ
  mul_g_inv := d.markovTrace_mul_g_inv b i hi a z ha hz hδ
  mul_e := d.markovTrace_mul_e b i hi a z ha hz hδ

end Kauffman

/-- A braiding datum with nonzero loop value over a field with a square root `i` of `-1`
gives a Markov family on the Birman–Murakami–Wenzl algebras with parameters `a = -i a_D` and
`z = i (q - q⁻¹)`, where `a_D` and `q` are the parameters of the datum. -/
theorem exists_isMarkovFamily (d : Datum F F ι) (i : F) (hi : i * i = -1)
    (hδ : d.loopValue ≠ 0) (a z : Fˣ) (ha : (a : F) = -(i * d.a))
    (hz : (z : F) = i * (d.q - d.q⁻¹)) :
    ∃ τ : ∀ n, BMWAlgebraB F a z n →ₗ[F] F, BMWAlgebraB.IsMarkovFamily a z τ :=
  ⟨_, d.isMarkovFamily (Pi.basisFun F ι) i hi a z ha hz hδ⟩

end Datum

end BMW


end

section

/-!
# Markov families on Birman–Murakami–Wenzl algebras over the complex numbers

The odd orthogonal family of braiding data, over the complex numbers and for a real number
`q > 1`, gives for every `m` a Markov family on the Birman–Murakami–Wenzl algebras with
parameters `a = -i q ^ (2 * m)` and `z = i (q - q⁻¹)`. We choose `q` such that `q - q⁻¹` is
transcendental; then `z` is transcendental, and the values of `a` are pairwise distinct. These
are the specialisations to which the descent theorem of `Canon.Lemmas.BMW.Generic` applies.
-/

namespace BMW

/-- There is a real number `q > 1` such that `q - q⁻¹` is transcendental over the rationals. -/
theorem exists_one_lt_transcendental_sub_inv :
    ∃ q : ℝ, 1 < q ∧ Transcendental ℚ (q - q⁻¹) := by
  set w : ℝ := liouvilleNumber 2 ^ 2 with hw
  have hL : Transcendental ℤ (liouvilleNumber ((2 : ℕ) : ℝ)) :=
    transcendental_liouvilleNumber (le_refl 2)
  have hwZ : Transcendental ℤ w := by
    have := hL.pow (n := 2) (by norm_num)
    simpa [hw] using this
  have hwQ : Transcendental ℚ w := fun h =>
    hwZ ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h)
  have hw0 : w ≠ 0 := by
    intro h0
    apply hwQ
    rw [h0]
    exact isAlgebraic_zero
  have hwpos : 0 < w := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
  have hs : 2 < Real.sqrt (w ^ 2 + 4) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hss : Real.sqrt (w ^ 2 + 4) ^ 2 = w ^ 2 + 4 := Real.sq_sqrt (by positivity)
  refine ⟨(w + Real.sqrt (w ^ 2 + 4)) / 2, by linarith, ?_⟩
  have hq0 : (w + Real.sqrt (w ^ 2 + 4)) / 2 ≠ 0 := by
    have : 0 < (w + Real.sqrt (w ^ 2 + 4)) / 2 := by linarith
    exact this.ne'
  have h : (w + Real.sqrt (w ^ 2 + 4)) / 2 - ((w + Real.sqrt (w ^ 2 + 4)) / 2)⁻¹ = w := by
    field_simp
    nlinarith
  rw [h]
  exact hwQ

/-- There are complex parameters `a m`, for `m : ℕ`, pairwise distinct, and a complex parameter
`z`, transcendental over the rationals, such that the Birman–Murakami–Wenzl algebras over the
complex numbers with parameters `a m` and `z` have a Markov family for every `m`. -/
theorem exists_isMarkovFamily_complex :
    ∃ (am : ℕ → ℂˣ) (z : ℂˣ), Function.Injective (fun m => (am m : ℂ)) ∧
      Transcendental ℚ (z : ℂ) ∧
      ∀ m, ∃ τ : ∀ n, BMWAlgebraB ℂ (am m) z n →ₗ[ℂ] ℂ, BMWAlgebraB.IsMarkovFamily (am m) z τ := by
  obtain ⟨q, hq1, hqt⟩ := exists_one_lt_transcendental_sub_inv
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have hw : 0 < q - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    linarith
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0
  have hzC : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    have h : q ^ 2 - 1 ≠ 0 := by nlinarith
    exact_mod_cast h
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hz0 : Complex.I * ((q : ℂ) - (q : ℂ)⁻¹) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    have h : q - q⁻¹ ≠ 0 := hw.ne'
    exact_mod_cast h
  have ha0 : ∀ m : ℕ, -(Complex.I * (1 * (q : ℂ) ^ (2 * m))) ≠ 0 := fun m =>
    neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero _ hqC)))
  refine ⟨fun m => Units.mk0 _ (ha0 m), Units.mk0 _ hz0, ?_, ?_, fun m => ?_⟩
  · intro m m' h
    simp only [Units.val_mk0, neg_inj, one_mul] at h
    have h2 := mul_left_cancel₀ Complex.I_ne_zero h
    have h3 : q ^ (2 * m) = q ^ (2 * m') := by exact_mod_cast h2
    have h4 := pow_right_injective₀ hqpos hq1.ne' h3
    omega
  · rw [Units.val_mk0]
    intro halg
    have h1 : IsAlgebraic ℚ ((Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)) ^ 2) := halg.pow 2
    have h2 : (Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)) ^ 2 = -(((q - q⁻¹ : ℝ) : ℂ) ^ 2) := by
      push_cast
      rw [mul_pow, Complex.I_sq]
      ring
    rw [h2] at h1
    have h3 : IsAlgebraic ℚ (((q - q⁻¹ : ℝ) : ℂ) ^ 2) := by
      have := h1.neg
      rwa [neg_neg] at this
    have h4 : IsAlgebraic ℚ ((q - q⁻¹ : ℝ) : ℂ) := h3.of_pow (by norm_num)
    exact hqt ((isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 h4)
  · set d := (Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m with hd
    have hdq : d.q = (q : ℂ) := Datum.iter_q _ m
    have hda : d.a = 1 * (q : ℂ) ^ (2 * m) := Datum.iter_a _ m
    refine d.exists_isMarkovFamily Complex.I hI ?_ _ _ ?_ ?_
    · have hQ : (1 : ℝ) ≤ q ^ (2 * m) := one_le_pow₀ hq1.le
      have hQi : (q ^ (2 * m))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
      have hpos : 0 < 1 + (q ^ (2 * m) - (q ^ (2 * m))⁻¹) / (q - q⁻¹) := by
        have : 0 ≤ (q ^ (2 * m) - (q ^ (2 * m))⁻¹) / (q - q⁻¹) :=
          div_nonneg (by linarith) hw.le
        linarith
      have h : d.loopValue = ((1 + (q ^ (2 * m) - (q ^ (2 * m))⁻¹) / (q - q⁻¹) : ℝ) : ℂ) := by
        rw [Datum.loopValue, hdq, hda]
        push_cast
        ring
      rw [h]
      exact Complex.ofReal_ne_zero.2 hpos.ne'
    · rw [Units.val_mk0, hda]
    · rw [Units.val_mk0, hdq]

end BMW


end

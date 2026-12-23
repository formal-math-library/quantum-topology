/-
Elements with the values of the Blanchfield form of a Seifert matrix generate the module.
-/
import Canon.Lemmas.Alexander.Blanchfield.SeifertPairing
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty

/-!
# A pairing with the values of a Seifert matrix on some elements

Let `H` be presented by `P = T V - Vᵀ` with `det (V - Vᵀ) = ± 1`, let `B` be a sesquilinear
pairing on `H`, and let `e 1, …, e r` satisfy the relations of the columns of `P` and have the
values `(1 - T) P⁻¹` under `B`.  Then the `e i` generate `H` with exactly these relations, and
`B` is Hermitian and nonsingular.  Indeed the map of the module of `P` to `H` that the `e i`
define is injective, as the form of `P` is nonsingular; its image has an orthogonal complement;
and a finitely generated module over a commutative ring has no proper split quotient isomorphic
to itself.

## Main results

* `Alexander.exists_presentation_of_pairing_values`: the statement.
-/

open LaurentPolynomial Matrix

namespace Alexander

variable {r : ℕ} (V : Matrix (Fin r) (Fin r) ℤ)
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K]
  (σ : K →+* K) (hσ : ∀ f, σ (algebraMap ℤ[T;T⁻¹] K f) = algebraMap ℤ[T;T⁻¹] K (invert f))
  {H : Type*} [AddCommGroup H] [_root_.Module ℤ[T;T⁻¹] H]

include hσ in
/-- **Generators read off a pairing.**  Let `H` be presented by `T V - Vᵀ`, let `B` be additive in
each variable, linear in the first and conjugate-linear in the second, and let the elements
`e i` satisfy the relations of `T V - Vᵀ` and have the values `B (e i) (e j)` of the form of
`V`.  Then `x ↦ ∑ i, x i • e i` maps onto `H` with kernel the image of `T V - Vᵀ`, the pairing
`B` is given by the form of `V` on all of `H`, and it is Hermitian and nonsingular. -/
theorem exists_presentation_of_pairing_values (hV : IsUnit (V - V.transpose).det)
    (hH : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] H
      ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C))
    (B : H → H → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K))
    (hadd : ∀ a a' b, B (a + a') b = B a b + B a' b)
    (hsmul : ∀ (f : ℤ[T;T⁻¹]) a b, B (f • a) b = f • B a b)
    (hadd' : ∀ a b b', B a (b + b') = B a b + B a b')
    (hsmul' : ∀ (f : ℤ[T;T⁻¹]) a b, B a (f • b) = invert f • B a b)
    (e : Fin r → H)
    (hrel : ∀ j, ∑ i, ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) i j • e i = 0)
    (hval : ∀ i j, B (e i) (e j) = Submodule.mkQ _
      (((1 - algebraMap ℤ[T;T⁻¹] K (T 1)) •
        (((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).map (algebraMap ℤ[T;T⁻¹] K))⁻¹) j i)) :
    Function.Surjective (Fintype.linearCombination ℤ[T;T⁻¹] e) ∧
      LinearMap.ker (Fintype.linearCombination ℤ[T;T⁻¹] e) =
        LinearMap.range ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).mulVecLin ∧
      (∀ x y, B (Fintype.linearCombination ℤ[T;T⁻¹] e x) (Fintype.linearCombination ℤ[T;T⁻¹] e y) =
        Submodule.mkQ _ ((fun i => σ (algebraMap ℤ[T;T⁻¹] K (y i))) ⬝ᵥ
          (((1 - algebraMap ℤ[T;T⁻¹] K (T 1)) •
            (((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).map (algebraMap ℤ[T;T⁻¹] K))⁻¹) *ᵥ
              fun i => algebraMap ℤ[T;T⁻¹] K (x i)))) ∧
      (∀ a b v, B a b = Submodule.mkQ _ v → B b a = Submodule.mkQ _ (σ v)) ∧
      (∀ a, (∀ b, B a b = 0) → a = 0) ∧
      ∀ ψ : H → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K),
        (∀ b b', ψ (b + b') = ψ b + ψ b') → (∀ (f : ℤ[T;T⁻¹]) b, ψ (f • b) = invert f • ψ b) →
          ∃ a, ∀ b, B a b = ψ b := by
  obtain ⟨p, hp, hker⟩ := id hH
  obtain ⟨β, hβ, hβa, hβs, hβh, hβn, hβo⟩ :=
    exists_hermitian_pairing_eq_of_seifertMatrix V σ hσ hV p hp hker
  set P := (T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C with hP
  set M : Matrix (Fin r) (Fin r) K :=
    (1 - algebraMap ℤ[T;T⁻¹] K (T 1)) • (P.map (algebraMap ℤ[T;T⁻¹] K))⁻¹ with hM
  set Φ := Fintype.linearCombination ℤ[T;T⁻¹] e with hΦ
  have hΦr : LinearMap.range P.mulVecLin ≤ LinearMap.ker Φ := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, hΦ, Fintype.linearCombination_apply]
    simp only [mulVecLin_apply, mulVec, dotProduct, Finset.sum_smul, mul_comm (P _ _), mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hrel, smul_zero, Finset.sum_const_zero]
  -- the map of the module to itself that sends the generators to the `e i`
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : H →ₗ[ℤ[T;T⁻¹]] H, ∀ x, Θ (p x) = Φ x := by
    refine ⟨(Submodule.liftQ _ Φ (hker ▸ hΦr)).comp
      (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun x => ?_⟩
    simp [LinearMap.quotKerEquivOfSurjective_symm_apply]
  -- the pairing on the image
  have hB0 : ∀ b, B 0 b = 0 := fun b => by simpa using hsmul 0 0 b
  have hB0' : ∀ a, B a 0 = 0 := fun a => by simpa using hsmul' 0 a 0
  have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → H) b,
      B (∑ i ∈ s, f i) b = ∑ i ∈ s, B (f i) b :=
    fun s f b => map_sum (AddMonoidHom.mk' (fun a => B a b) fun a a' => hadd a a' b) f s
  have hsum' : ∀ a (s : Finset (Fin r)) (f : Fin r → H),
      B a (∑ i ∈ s, f i) = ∑ i ∈ s, B a (f i) :=
    fun a s f => map_sum (AddMonoidHom.mk' (B a) (hadd' a)) f s
  have hgen : ∀ x y, B (Φ x) (Φ y) = Submodule.mkQ _
      ((fun i => σ (algebraMap ℤ[T;T⁻¹] K (y i))) ⬝ᵥ
        M *ᵥ fun i => algebraMap ℤ[T;T⁻¹] K (x i)) := by
    intro x y
    simp only [hΦ, Fintype.linearCombination_apply, hsum, hsum', hsmul, hsmul', hval, ← map_smul,
      ← map_sum, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, hσ]
    ring
  have hΘB : ∀ a b, B (Θ a) (Θ b) = β a b := by
    intro a b
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    rw [hΘ, hΘ, hgen, hβ]
  have hinj : ∀ a, Θ a = 0 → a = 0 := fun a ha => hβn a fun b => by rw [← hΘB, ha, hB0]
  -- the projection to the image along its orthogonal complement
  choose q hq using fun h : H => hβo (fun b => B h (Θ b))
    (fun b b' => by simp only [map_add, hadd']) fun f b => by simp only [map_smul, hsmul']
  have hq1 : ∀ h a, (∀ b, β a b = B h (Θ b)) → q h = a := fun h a ha => by
    refine sub_eq_zero.1 (hβn _ fun b => ?_)
    rw [show q h - a = q h + (-1 : ℤ[T;T⁻¹]) • a by rw [neg_one_smul, sub_eq_add_neg], hβa, hβs,
      hq, ha, neg_one_smul, add_neg_cancel]
  let Q : H →ₗ[ℤ[T;T⁻¹]] H :=
    { toFun := q
      map_add' := fun h h' => hq1 _ _ fun b => by rw [hβa, hq, hq, hadd]
      map_smul' := fun f h => hq1 _ _ fun b => by rw [hβs, hq, hsmul, RingHom.id_apply] }
  have hQ : ∀ a, Q (Θ a) = a := fun a => hq1 _ _ fun b => (hΘB a b).symm
  have : _root_.Module.Finite ℤ[T;T⁻¹] H := _root_.Module.Finite.of_surjective p hp
  have hQi : Function.Injective Q :=
    OrzechProperty.injective_of_surjective_endomorphism Q fun a => ⟨Θ a, hQ a⟩
  have hΘs : Function.Surjective Θ := fun h => ⟨Q h, hQi (hQ (Q h))⟩
  have hΦs : Function.Surjective Φ := fun h => by
    obtain ⟨a, rfl⟩ := hΘs h
    obtain ⟨x, rfl⟩ := hp a
    exact ⟨x, (hΘ x).symm⟩
  refine ⟨hΦs, le_antisymm (fun x hx => ?_) hΦr, hgen, fun a b v hv => ?_, fun a ha => ?_,
    fun ψ hψa hψs => ?_⟩
  · rw [← hker, LinearMap.mem_ker]
    exact hinj _ (by rw [hΘ]; exact hx)
  · obtain ⟨a', rfl⟩ := hΘs a
    obtain ⟨b', rfl⟩ := hΘs b
    rw [hΘB] at hv ⊢
    exact hβh _ _ _ hv
  · obtain ⟨a', rfl⟩ := hΘs a
    rw [hβn a' fun b => by rw [← hΘB]; exact ha (Θ b), map_zero]
  · obtain ⟨a, ha⟩ := hβo (fun b => ψ (Θ b)) (fun b b' => by rw [map_add, hψa])
      fun f b => by rw [map_smul, hψs]
    exact ⟨Θ a, fun b => by
      obtain ⟨b', rfl⟩ := hΘs b
      rw [hΘB]
      exact ha b'⟩

end Alexander

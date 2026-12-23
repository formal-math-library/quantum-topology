import Canon.Lemmas.DerivedGeometry.EtaleLift.RegularSequence
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Equations with a split Jacobian form a regular sequence

Let `f₁, …, f_c` be polynomials in `n` variables over a field of characteristic zero, `N` an
`n × c` matrix of polynomials and `D = det (J N)` for the Jacobian matrix `J` of the `f`. In one
more variable `t` the sequence `t D - 1, f₁, …, f_c` is weakly regular: modulo `t D - 1` the
derivation `x ↦ t N adj(J N) eᵢ` takes the value one at `fᵢ` and kills the other equations, so
Krull's intersection theorem applies as in the square case.

## Main results

* `DerivedGeometry.SplitJacobian.isWeaklyRegular_relations`: the regularity.
* `DerivedGeometry.SplitJacobian.ker_eq_ofList`: when `J N` is one modulo the equations, they
  present the same algebra.
-/

universe u

open MvPolynomial RingTheory

namespace DerivedGeometry.SplitJacobian

variable {k : Type u} [CommRing k] {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) k)
  (N : Matrix (Fin n) (Fin c) (MvPolynomial (Fin n) k))

/-- The Jacobian matrix of the equations. -/
noncomputable def jacobian : Matrix (Fin c) (Fin n) (MvPolynomial (Fin n) k) :=
  Matrix.of fun j l => pderiv l (f j)

/-- The polynomials in the first variables. -/
noncomputable abbrev lift : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Option (Fin n)) k :=
  rename some

/-- The equation that inverts `det (J N)`. -/
noncomputable def inverter : MvPolynomial (Option (Fin n)) k :=
  X none * lift (jacobian f * N).det - 1

/-- The relations. -/
noncomputable def relations : List (MvPolynomial (Option (Fin n)) k) :=
  inverter f N :: List.ofFn fun j => lift (f j)

/-- The inverter and the first `i` equations. -/
noncomputable def partialIdeal (i : ℕ) : Ideal (MvPolynomial (Option (Fin n)) k) :=
  Ideal.span (insert (inverter f N) ((fun j => lift (f j)) '' {j : Fin c | (j : ℕ) < i}))

/-- The initial segments of the relations generate the partial ideals. -/
theorem ofList_relations_take (i : ℕ) :
    Ideal.ofList ((relations f N).take (i + 1)) = partialIdeal f N i := by
  rw [Ideal.ofList, partialIdeal]
  congr 1
  ext p
  simp only [relations, List.take_succ_cons, List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_image]
  refine or_congr_right ?_
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_ofFn, lt_min_iff] at hj
    exact ⟨⟨j, hj.2⟩, hj.1, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by simp [hj, j.2], by simp⟩

/-- The values on the variables of the derivation dual to the equation `fᵢ`. -/
noncomputable def dualValue (i : Fin c) (l : Fin n) : MvPolynomial (Option (Fin n)) k :=
  X none * lift ((N * (jacobian f * N).adjugate) l i)

/-- The derivation that sends the variables to the dual values and `t` to zero. -/
noncomputable def dualDerivationAux (i : Fin c) :
    Derivation k (MvPolynomial (Option (Fin n)) k) (MvPolynomial (Option (Fin n)) k) :=
  mkDerivation k fun o => o.elim 0 (dualValue f N i)

/-- The derivation that is one on `fᵢ` and zero on the other equations, modulo the inverter. -/
noncomputable def dualDerivation (i : Fin c) :
    Derivation k (MvPolynomial (Option (Fin n)) k) (MvPolynomial (Option (Fin n)) k) :=
  mkDerivation k fun o => o.elim
    (-(X none ^ 2 * dualDerivationAux f N i (lift (jacobian f * N).det))) (dualValue f N i)

/-- The value of the dual derivation on the equations. -/
theorem dualDerivation_equation (i j : Fin c) :
    dualDerivation f N i (lift (f j)) =
      X none * lift (jacobian f * N).det * (if j = i then 1 else 0) := by
  rw [StandardEtale.derivation_lift]
  simp only [show ∀ l, dualDerivation f N i (X (some l)) = dualValue f N i l from
    fun l => by simp [dualDerivation], dualValue, mul_left_comm _ (X none), ← map_mul,
    ← Finset.mul_sum, ← map_sum]
  have h : ∑ l, pderiv l (f j) * (N * (jacobian f * N).adjugate) l i =
      (jacobian f * (N * (jacobian f * N).adjugate)) j i := rfl
  rw [h, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The dual derivation multiplies the inverter by something. -/
theorem dualDerivation_inverter (i : Fin c) :
    dualDerivation f N i (inverter f N) =
      -(X none * dualDerivationAux f N i (lift (jacobian f * N).det)) * inverter f N := by
  have h0 : dualDerivation f N i (X none) =
      -(X none ^ 2 * dualDerivationAux f N i (lift (jacobian f * N).det)) := by
    simp [dualDerivation]
  have h1 : ∀ p, dualDerivation f N i (lift p) = dualDerivationAux f N i (lift p) := fun p => by
    simp [StandardEtale.derivation_lift, dualDerivation, dualDerivationAux]
  rw [inverter, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, h1, h0]
  simp only [smul_eq_mul]
  ring

/-- The dual derivation preserves the earlier relations. -/
theorem dualDerivation_mem (i : Fin c) {p : MvPolynomial (Option (Fin n)) k}
    (hp : p ∈ partialIdeal f N i) : dualDerivation f N i p ∈ partialIdeal f N i := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, hj, rfl⟩
    · rw [dualDerivation_inverter]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · have hne : j ≠ i := fun h => (ne_of_lt (Set.mem_ofPred.1 hj)) (congrArg Fin.val h)
      simp [dualDerivation_equation, hne]
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x hxI hx =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_right _ _ hxI)

/-- An equation is regular modulo the inverter and the earlier ones. -/
theorem isSMulRegular_equation [Algebra ℚ k] [IsNoetherianRing k] (i : Fin c) :
    IsSMulRegular (MvPolynomial (Option (Fin n)) k ⧸ partialIdeal f N i) (lift (f i)) := by
  let D : (MvPolynomial (Option (Fin n)) k ⧸ partialIdeal f N i) →+
      MvPolynomial (Option (Fin n)) k ⧸ partialIdeal f N i :=
    QuotientAddGroup.map _ _ (dualDerivation f N i).toLinearMap.toAddMonoidHom
      fun _ hp => dualDerivation_mem f N i hp
  refine isSMulRegular_of_leibniz (lift (f i)) D fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    show Submodule.Quotient.mk (dualDerivation f N i (lift (f i) * z)) =
      Submodule.Quotient.mk z + lift (f i) • Submodule.Quotient.mk (dualDerivation f N i z)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq,
      Derivation.leibniz, dualDerivation_equation, if_pos rfl]
    have h : lift (f i) • dualDerivation f N i z + z • (X none * lift (jacobian f * N).det * 1) -
        (z + lift (f i) • dualDerivation f N i z) = z * inverter f N := by
      simp only [inverter, smul_eq_mul]
      ring
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

/-- The relations form a weakly regular sequence. -/
theorem isWeaklyRegular_relations [IsDomain k] [Algebra ℚ k] [IsNoetherianRing k] :
    Sequence.IsWeaklyRegular (MvPolynomial (Option (Fin n)) k) (relations f N) := by
  refine ⟨fun i h => ?_⟩
  cases i with
  | zero =>
    have h0 : (Ideal.ofList ((relations f N).take 0) • ⊤ :
        Submodule (MvPolynomial (Option (Fin n)) k) (MvPolynomial (Option (Fin n)) k)) = ⊥ := by
      simp
    rw [(Submodule.quotEquivOfEqBot _ h0).isSMulRegular_congr _]
    refine (IsRegular.of_ne_zero fun e => ?_).left
    have := congrArg (aeval fun o : Option (Fin n) => o.elim (0 : k) fun _ => 0) e
    simp [relations, inverter] at this
  | succ i =>
    have hi : i < c := by simpa [relations] using h
    have he : (relations f N)[i + 1] = lift (f ⟨i, hi⟩) := by simp [relations]
    rw [he]
    have h1 : (Ideal.ofList ((relations f N).take (i + 1)) • ⊤ :
        Submodule (MvPolynomial (Option (Fin n)) k) (MvPolynomial (Option (Fin n)) k)) =
          partialIdeal f N i := by
      rw [ofList_relations_take]
      exact Ideal.mul_top _
    rw [(Submodule.quotEquivOfEq _ _ h1).isSMulRegular_congr _]
    exact isSMulRegular_equation f N ⟨i, hi⟩

/-- When `J N` is one modulo the equations, the relations present the same algebra. -/
theorem ker_eq_ofList {T : Type u} [CommRing T] [Algebra k T]
    {φ : MvPolynomial (Fin n) k →ₐ[k] T} (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (hN : (jacobian f * N).map φ = 1) :
    RingHom.ker (aeval fun o : Option (Fin n) => o.elim (1 : T) fun l => φ (X l)) =
      Ideal.ofList (relations f N) := by
  set ψ : MvPolynomial (Option (Fin n)) k →ₐ[k] T :=
    aeval fun o : Option (Fin n) => o.elim (1 : T) fun l => φ (X l) with hψdef
  have hψ : ∀ p, ψ (lift p) = φ p := fun p =>
    (aeval_rename _ _ _).trans (AlgHom.congr_fun (aeval_unique φ).symm p)
  have hD : φ (jacobian f * N).det = 1 := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hN, Matrix.det_one]
  have hf : ∀ p ∈ Ideal.span (Set.range f), lift p ∈ Ideal.ofList (relations f N) := fun p hp => by
    have := Ideal.mem_map_of_mem lift hp
    rw [Ideal.map_span] at this
    refine Ideal.span_le.2 ?_ this
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩))
  refine le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)
  · have ht : X none - 1 ∈ Ideal.ofList (relations f N) := by
      have h := hf ((jacobian f * N).det - 1) (by
        rw [← hker, RingHom.mem_ker, map_sub, hD, map_one, sub_self])
      rw [show X none - (1 : MvPolynomial (Option (Fin n)) k) =
        inverter f N - X none * lift ((jacobian f * N).det - 1) by
          rw [inverter, map_sub, map_one]; ring]
      exact sub_mem (Ideal.subset_span List.mem_cons_self) (Ideal.mul_mem_left _ _ h)
    let ρ : MvPolynomial (Option (Fin n)) k →ₐ[k] MvPolynomial (Fin n) k :=
      aeval fun o => o.elim 1 X
    have hρ : ∀ q, q - lift (ρ q) ∈ Ideal.ofList (relations f N) := fun q => by
      have e : (Ideal.Quotient.mkₐ k (Ideal.ofList (relations f N))).comp (lift.comp ρ) =
          Ideal.Quotient.mkₐ k (Ideal.ofList (relations f N)) :=
        MvPolynomial.algHom_ext fun o => by
          cases o with
          | none =>
            show Ideal.Quotient.mk (Ideal.ofList (relations f N)) (lift (ρ (X none))) =
              Ideal.Quotient.mk _ (X none)
            rw [Ideal.Quotient.eq, aeval_X, Option.elim, map_one, ← neg_sub]
            exact neg_mem ht
          | some l =>
            show Ideal.Quotient.mk (Ideal.ofList (relations f N)) (lift (ρ (X (some l)))) =
              Ideal.Quotient.mk _ (X (some l))
            rw [aeval_X, Option.elim, lift, rename_X]
      rw [← Ideal.Quotient.eq]
      exact (AlgHom.congr_fun e q).symm
    have hρψ : φ.comp ρ = ψ := MvPolynomial.algHom_ext fun o => by
      cases o <;> simp [ρ, hψdef]
    rw [← sub_add_cancel p (lift (ρ p))]
    refine add_mem (hρ p) (hf _ ?_)
    rw [← hker, RingHom.mem_ker]
    exact (AlgHom.congr_fun hρψ p).trans hp
  · rintro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [SetLike.mem_coe, RingHom.mem_ker, inverter, map_sub, map_mul, map_one, hψ, hD,
        aeval_X, Option.elim, mul_one, sub_self]
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
      rw [SetLike.mem_coe, RingHom.mem_ker, hψ, ← RingHom.mem_ker, hker]
      exact Ideal.subset_span ⟨j, rfl⟩

end DerivedGeometry.SplitJacobian

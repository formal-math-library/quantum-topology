/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicGenerated
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RelativeCoherence
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame

/-!
# The operators along some of the coordinates of a frame

The normal forms in some of the fields of a differential frame are a subring, with these fields as a
frame.  If the characteristic covectors of a module vanish on the remaining fields, then the
characteristic variety over this subring is given by the same covectors.  So is that of a quotient
on which the remaining fields need not act.

## Main definitions and results

* `DifferentialFrame.operatorsAlong`, `DifferentialFrame.along`: the subring and its frame.
* `DifferentialFrame.IsCharacteristic.of_along`: modules over the subring.
* `DifferentialFrame.IsCharacteristic.of_surjective`: quotients.
-/

open MvPolynomial

universe u v

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n m : ℕ} (Φ : DifferentialFrame R D n)
  (e : Fin m → Fin n)

/-- Products of operators along some of the coordinates are operators along these coordinates. -/
theorem exists_nf_rename_mul (s t : MvPolynomial (Fin m) R) :
    ∃ u, Φ.nf (rename e u) = Φ.nf (rename e s) * Φ.nf (rename e t) := by
  induction s using MvPolynomial.induction_on generalizing t with
  | C c => exact ⟨C c * t, by simp [nf_C_mul]⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp t
    obtain ⟨v, hv⟩ := hq t
    exact ⟨u + v, by simp only [map_add, hu, hv, add_mul]⟩
  | mul_X p i hp =>
    obtain ⟨v, hv⟩ : ∃ v, Φ.nf (rename e v) = Φ.op (e i) * Φ.nf (rename e t) := by
      induction t using MvPolynomial.induction_on' with
      | monomial α c =>
        refine ⟨monomial α c * X i + monomial α (Φ.der (e i) c), ?_⟩
        rw [map_add, map_add, map_mul, rename_X, nf_mul_X, rename_monomial, rename_monomial,
          nf_monomial, nf_monomial, ← mul_assoc, Φ.op_coeff, add_mul, mul_assoc, mul_assoc,
          ← opMonomial_single, ← opMonomial_add, ← opMonomial_add, add_comm (Finsupp.single _ _)]
      | add p q hp hq =>
        obtain ⟨u, hu⟩ := hp
        obtain ⟨v, hv⟩ := hq
        exact ⟨u + v, by simp only [map_add, hu, hv, mul_add]⟩
    obtain ⟨u, hu⟩ := hp v
    exact ⟨u, by rw [hu, hv, map_mul, rename_X, nf_mul_X, mul_assoc]⟩

/-- The operators along some of the coordinates of a frame. -/
def operatorsAlong : Subring D where
  carrier := Set.range fun s => Φ.nf (rename e s)
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, by simp⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨-s, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact Φ.exists_nf_rename_mul e s t

variable {e} (he : Function.Injective e)

/-- The frame of the operators along some of the coordinates. -/
def along : DifferentialFrame R (Φ.operatorsAlong e) m where
  coeff := Φ.coeff.codRestrict (Φ.operatorsAlong e) fun c => ⟨C c, by simp⟩
  der i := Φ.der (e i)
  op i := ⟨Φ.op (e i), X i, by simp⟩
  op_commute i j := Subtype.ext (Φ.op_commute (e i) (e j))
  op_coeff i f := Subtype.ext (Φ.op_coeff (e i) f)
  normalForm_bijective := by
    have h (s : MvPolynomial (Fin m) R) : ((normalFormHom (Φ.coeff.codRestrict (Φ.operatorsAlong e)
        fun c => ⟨C c, by simp⟩) (fun i => ⟨Φ.op (e i), X i, by simp⟩)
          (fun i j => Subtype.ext (Φ.op_commute (e i) (e j))) s : Φ.operatorsAlong e) : D) =
        Φ.nf (rename e s) := by
      induction s using MvPolynomial.induction_on' with
      | monomial α c =>
        unfold normalFormHom
        erw [AddMonoidAlgebra.liftNC_single]
        rw [rename_monomial, nf_monomial]
        refine congrArg (Φ.coeff c * ·)
          ((map_monomialHom (Φ.operatorsAlong e).subtype _ _ _).trans ?_)
        induction α using Finsupp.induction_linear with
        | zero => simp [opMonomial_zero]
        | add α β hα hβ => rw [ofAdd_add, map_mul, hα, hβ, Finsupp.mapDomain_add, opMonomial_add]
        | single i d =>
          rw [monomialHom_single, Finsupp.mapDomain_single, opMonomial, monomialHom_single]
          rfl
      | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
    refine ⟨fun s t hst => rename_injective e he (Φ.nf.injective ?_), ?_⟩
    · rw [← h, ← h]
      exact congrArg Subtype.val hst
    · rintro ⟨_, s, rfl⟩
      exact ⟨s, Subtype.ext (h s)⟩

private theorem killCompl_X {j : Fin n} (hj : j ∉ Set.range e) :
    killCompl he (X j : MvPolynomial (Fin n) R) = 0 := by
  rw [killCompl, aeval_X, dif_neg hj]

variable {Φ} {M : Type*} [AddCommGroup M] [Module D M] [IsNoetherianRing R]
  (h : ∀ P ∈ Φ.characteristicPrimes M, ∀ j ∉ Set.range e, X j ∈ P.asIdeal)

include h

/-- If the remaining variables vanish on the characteristic variety of a module, the points for
the operators along some of the coordinates are points for all operators. -/
theorem comap_killCompl_mem_characteristicPrimes {θ : PrimeSpectrum (MvPolynomial (Fin m) R)}
    (hθ : θ ∈ (Φ.along he).characteristicPrimes M) :
    θ.comap (killCompl he).toRingHom ∈ Φ.characteristicPrimes M := by
  obtain ⟨T, G', hG', hT⟩ := hθ
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.1 hG'.finite
  let S : Submodule D M := Submodule.span D t
  have hTS : ∀ x ∈ T, x ∈ S := fun x hx =>
    Submodule.span_le_restrictScalars (Φ.operatorsAlong e) D _ (ht ▸ hx)
  have h₁ : θ ∈ (Φ.along he).characteristicPrimes S :=
    characteristicPrimes_subset_of_injective
      ({ toFun := fun x => ⟨x, hTS x x.2⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : T →ₗ[Φ.operatorsAlong e] S)
      (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)) (hG'.characteristicPrimes_eq ▸ hT)
  obtain ⟨G, hG⟩ := exists_isGood Φ S
  have hX (j) (hj : j ∉ Set.range e) :
      X j ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP, hP'⟩
    exact h ⟨P, hP'⟩ ⟨S, G, hG, hP⟩ j hj
  rw [(hG.relative (Ψ := Φ.along he) (e := e) (fun _ _ => rfl) (fun _ _ => rfl)
    hX).characteristicPrimes_eq] at h₁
  -- symbols may be replaced by those without the remaining variables
  have h₂ (s : MvPolynomial (Fin n) R) : s - rename e (killCompl he s) ∈
      (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical := by
    induction s using MvPolynomial.induction_on with
    | C c => simp [← algebraMap_eq]
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p j hp =>
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [map_mul, map_mul, ← rename_X, killCompl_rename_app, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hp
      · rw [map_mul, killCompl_X he hj, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (hX j hj)
  refine ⟨S, G, hG, fun s hs => ?_⟩
  obtain ⟨N, hN⟩ := (Submodule.sub_mem_iff_right _ (Ideal.le_radical hs)).1 (h₂ s)
  refine θ.2.mem_of_pow_mem N (h₁ (Module.mem_annihilator.2 fun y => ?_))
  obtain ⟨y, rfl⟩ := (G.grRelative (Ψ := Φ.along he) (e := e) (fun _ _ => rfl)
    (fun _ _ => rfl)).surjective y
  refine (G.grRelative_smul _ _ _ y).symm.trans ?_
  rw [map_pow]
  exact (congrArg _ (Module.mem_annihilator.1 hN y)).trans (map_zero _)

variable {K : Type*} [CommRing K] [IsDomain K] {η : Fin m → K} {ζ : Fin n → K}
  (hζ : ∀ i, ζ (e i) = η i) (hζ' : ∀ j ∉ Set.range e, ζ j = 0)

include hζ hζ'

/-- If the covectors of a module vanish on the remaining fields, the covectors for the operators
along some of the coordinates are covectors for all operators. -/
theorem IsCharacteristic.of_along {q : R →+* K} (hη : (Φ.along he).IsCharacteristic M q η) :
    Φ.IsCharacteristic M q ζ := by
  have h₁ : eval₂Hom q ζ = (eval₂Hom q η).comp (killCompl he).toRingHom := by
    refine ringHom_ext (fun r => by simp) fun j => ?_
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have h₂ : killCompl he (X (e i) : MvPolynomial (Fin n) R) = X i := by
        rw [← rename_X, killCompl_rename_app]
      simp [h₂, hζ]
    · simp [killCompl_X he hj, hζ' j hj]
  rw [IsCharacteristic, h₁, PrimeSpectrum.comap_comp_apply]
  exact comap_killCompl_mem_characteristicPrimes he h hη

include he

/-- **Covectors of a quotient** of a module whose covectors vanish on some of the fields: the
quotient need only respect the functions and the remaining fields. -/
theorem IsCharacteristic.of_surjective {B : Type u} {E N : Type*} [CommRing B] [IsNoetherianRing B]
    [Ring E] [AddCommGroup N] [Module E N] {Ψ : DifferentialFrame B E m} {π : M →+ N}
    (hπ : Function.Surjective π) {φ : R →+* B}
    (hφ : ∀ r x, π (Φ.coeff r • x) = Ψ.coeff (φ r) • π x)
    (hop : ∀ i x, π (Φ.op (e i) • x) = Ψ.op i • π x) {q : B →+* K}
    (hη : Ψ.IsCharacteristic N q η) : Φ.IsCharacteristic M (q.comp φ) ζ := by
  classical
  algebraize [φ]
  obtain ⟨η', h₁, h₂⟩ := IsCharacteristic.exists_of_span_eq_top (Φ := Φ.along he) (Ψ := Ψ)
    (ℓ := fun _ : Unit => π) (e := id) (c := fun i l => if i = l then 1 else 0)
    (a := fun i l => if i = l then 1 else 0) (by simp [hπ.range_eq, Set.iUnion_const]) (fun _ => hφ)
    (fun _ i x => by
      simp only [id, apply_ite Ψ.coeff, map_one, map_zero, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact (hop i x).symm) (by simp) hη
  obtain rfl : η' = η := funext fun i => by simpa [apply_ite q] using (h₁ i).symm
  exact of_along he h hζ hζ' h₂

end DifferentialFrame

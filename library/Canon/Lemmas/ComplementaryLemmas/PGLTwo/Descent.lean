/-
Invertible matrices that commute with their Galois conjugates.
-/
import Canon.Lemmas.ComplementaryLemmas.PGLTwo.Points
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Invertible matrices that commute with their Galois conjugates

* `ComplementaryLemmas.PGLTwo.exists_map_eq_prod`: the product of the conjugates of such a matrix is
  defined over the ground field, and its determinant is the norm.
* `ComplementaryLemmas.PGLTwo.exists_glSquare_eq_prod`: the same for a point of `PGL₂` that lies on a
  cocharacter.
-/

noncomputable section

namespace ComplementaryLemmas.PGLTwo

open Matrix

/-- Two homomorphisms from commutative monoids take the same value on two products when they do so
on the factors. -/
theorem map_prod_eq_map_prod {ι A B M : Type*} [CommMonoid A] [CommMonoid B] [Monoid M]
    (φ : A →* M) (ψ : B →* M) {a : ι → A} {b : ι → B} (h : ∀ i, φ (a i) = ψ (b i)) (s : Finset ι) :
    φ (∏ i ∈ s, a i) = ψ (∏ i ∈ s, b i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, map_one]
  | cons i s hi ih => rw [Finset.prod_cons, Finset.prod_cons, map_mul, map_mul, h, ih]

section Norm

variable {L E : Type} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E] [IsGalois L E]

/-- An invertible matrix that the Galois group fixes has entries in the ground field. -/
theorem exists_map_eq {m : GL (Fin 2) E}
    (hm : ∀ σ : E ≃ₐ[L] E, GeneralLinearGroup.map (σ : E →+* E) m = m) :
    ∃ h : GL (Fin 2) L, GeneralLinearGroup.map (algebraMap L E) h = m := by
  have hf (i j : Fin 2) : ∃ a : L, algebraMap L E a = m i j := by
    refine IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 fun σ => ?_)
    exact (GeneralLinearGroup.map_apply _ i j m).symm.trans (congrArg (fun g => g.val i j) (hm σ))
  choose a ha using hf
  have hd : algebraMap L E (Matrix.of a).det = m.val.det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext ha)
  have h₀ : (Matrix.of a).det ≠ 0 := fun h => m.det_ne_zero (by rw [← hd, h, map_zero])
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ h₀, GeneralLinearGroup.ext fun i j => ha i j⟩

/-- The product of the Galois conjugates of an invertible matrix that commutes with them is defined
over the ground field, and its determinant is the norm. -/
theorem exists_map_eq_prod {A : Type*} [CommGroup A] (ψ : A →* GL (Fin 2) E) (a : (E ≃ₐ[L] E) → A)
    (m : GL (Fin 2) E) (ha : ∀ σ, ψ (a σ) = GeneralLinearGroup.map (σ : E →+* E) m) :
    ∃ h : GL (Fin 2) L, GeneralLinearGroup.map (algebraMap L E) h = ψ (∏ σ, a σ) ∧
      (h.det : L) = Algebra.norm L (m.det : E) := by
  obtain ⟨h, hh⟩ := exists_map_eq (L := L) (m := ψ (∏ σ, a σ)) fun τ => by
    have e := map_prod_eq_map_prod ((GeneralLinearGroup.map (τ : E →+* E)).comp ψ) ψ (a := a)
      (b := fun σ => a (τ * σ)) (fun σ => by
        rw [ha, MonoidHom.comp_apply, ha]
        rfl) Finset.univ
    rw [MonoidHom.comp_apply] at e
    rw [e]
    exact congrArg ψ (Equiv.prod_comp (Equiv.mulLeft τ) a)
  refine ⟨h, hh, (algebraMap L E).injective ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms]
  have hd : (GeneralLinearGroup.map (algebraMap L E) h).det =
      ∏ σ : E ≃ₐ[L] E, (GeneralLinearGroup.map (σ : E →+* E) m).det := by
    rw [hh, ← MonoidHom.comp_apply, map_prod]
    exact Finset.prod_congr rfl fun σ _ => by rw [MonoidHom.comp_apply, ha]
  simp only [GeneralLinearGroup.map_det] at hd
  exact (congrArg Units.val hd).trans (Units.coe_prod _ _)

end Norm

section Idempotent

variable {K : Type} [Field K] {e : Matrix (Fin 2) (Fin 2) K}

/-- The determinant of an idempotent matrix of trace one. -/
theorem det_eq_zero_of_idempotent (he : e * e = e) (ht : e.trace = 1) : e.det = 0 := by
  have h := congrFun (congrFun he 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two]
  linear_combination e 0 0 * ht - h

/-- The invertible matrix with eigenvalue `a` on the image of an idempotent `e` of trace one and
eigenvalue `1` on its kernel. -/
theorem det_one_add_smul (he : e * e = e) (ht : e.trace = 1) (a : K) :
    (1 + (a - 1) • e).det = a := by
  have hd := det_eq_zero_of_idempotent he ht
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at ht
  simp
  linear_combination (a - 1) ^ 2 * hd + (a - 1) * ht

/-- That invertible matrix. -/
def ofIdempotent (he : e * e = e) (ht : e.trace = 1) (a : Kˣ) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero (1 + ((a : K) - 1) • e) (by
    rw [det_one_add_smul he ht]
    exact a.ne_zero)

/-- Its matrix. -/
theorem val_ofIdempotent (he : e * e = e) (ht : e.trace = 1) (a : Kˣ) :
    (ofIdempotent he ht a).val = 1 + ((a : K) - 1) • e := rfl

/-- Its determinant. -/
theorem det_ofIdempotent (he : e * e = e) (ht : e.trace = 1) (a : Kˣ) :
    (ofIdempotent he ht a).det = a := Units.ext (det_one_add_smul he ht (a : K))

/-- It is multiplicative. -/
theorem ofIdempotent_mul (he : e * e = e) (ht : e.trace = 1) (a b : Kˣ) :
    ofIdempotent he ht (a * b) = ofIdempotent he ht a * ofIdempotent he ht b := by
  apply Units.ext
  rw [Units.val_mul, val_ofIdempotent, val_ofIdempotent, val_ofIdempotent]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, he]
  rw [add_assoc, ← add_smul, ← add_smul, Units.val_mul]
  congr 2
  ring

/-- Two such matrices commute only if the idempotents do. -/
theorem commute_of_commute_ofIdempotent {e' : Matrix (Fin 2) (Fin 2) K} (he : e * e = e)
    (ht : e.trace = 1) (he' : e' * e' = e') (ht' : e'.trace = 1) {a b : Kˣ} (ha : a ≠ 1)
    (hb : b ≠ 1) (h : Commute (ofIdempotent he ht a) (ofIdempotent he' ht' b)) :
    Commute e e' := by
  have ha' : (a : K) - 1 ≠ 0 := sub_ne_zero.2 fun h => ha (Units.ext h)
  have hb' : (b : K) - 1 ≠ 0 := sub_ne_zero.2 fun h => hb (Units.ext h)
  have h₁ := h.units_val
  rw [val_ofIdempotent, val_ofIdempotent] at h₁
  have h₂ := (h₁.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  rwa [add_sub_cancel_left, add_sub_cancel_left, Commute.smul_left_iff₀ ha',
    Commute.smul_right_iff₀ hb'] at h₂

/-- Such matrices commute if the idempotents do. -/
theorem commute_ofIdempotent {e' : Matrix (Fin 2) (Fin 2) K} (he : e * e = e)
    (ht : e.trace = 1) (he' : e' * e' = e') (ht' : e'.trace = 1) (a b : Kˣ) (h : Commute e e') :
    Commute (ofIdempotent he ht a) (ofIdempotent he' ht' b) :=
  Commute.units_of_val ((Commute.one_left _).add_left
    ((Commute.one_right _).add_right ((h.smul_left _).smul_right _)))

end Idempotent

section Descend

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

/-- A conjugate of `diag(a, 1)`. -/
theorem val_conj_diagonal (g : GL (Fin 2) Ω) (a : Ωˣ) : (g * diagonal a * g⁻¹).val =
    1 + ((a : Ω) - 1) • (g.val * !![1, 0; 0, 0] * g⁻¹.val) := by
  have hd : (diagonal a).val = 1 + ((a : Ω) - 1) • !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal]
  rw [Units.val_mul, Units.val_mul, hd, mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm,
    smul_mul_assoc]

/-- A cocharacter of `PGL₂` over `Ω` that is defined over `E` comes from an idempotent matrix
over `E`. -/
theorem exists_idempotent (g : GL (Fin 2) Ω) {a : Eˣ} (ha : a ^ 2 ≠ 1) {N : Matrix Pair Pair E}
    (hN : IsSquare N)
    (h : N.map (algebraMap E Ω) = glSquare (g * diagonal (Units.map (algebraMap E Ω) a) * g⁻¹)) :
    ∃ e : Matrix (Fin 2) (Fin 2) E, e.map (algebraMap E Ω) =
      g.val * !![1, 0; 0, 0] * g⁻¹.val := by
  have ha₁ : (a : E) - 1 ≠ 0 := fun h₀ => ha (Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((a : E) + 1) * h₀))
  have ha₂ : (a : E) + 1 ≠ 0 := fun h₀ => ha (Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((a : E) - 1) * h₀))
  obtain ⟨m, rfl⟩ := hN.exists_glSquare
  rw [← glSquare_map] at h
  obtain ⟨u, hu⟩ := exists_mul_scalar_of_glSquare_eq h
  have hu' : (u : Ω) • m.val.map (algebraMap E Ω) =
      1 + (algebraMap E Ω a - 1) • (g.val * !![1, 0; 0, 0] * g⁻¹.val) := by
    refine Eq.trans ?_ ((congrArg (fun x => x.val) hu).trans (val_conj_diagonal g _))
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one]
    rfl
  have ht : (u : Ω) * algebraMap E Ω m.val.trace = algebraMap E Ω (a + 1) := by
    have h₁ := congrArg Matrix.trace hu'
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_units_conj,
      Matrix.trace_one, Matrix.trace_fin_two_of, Matrix.trace_fin_two] at h₁
    simp at h₁
    rw [Matrix.trace_fin_two, map_add, map_add, map_one, h₁]
    ring
  have ht₀ : m.val.trace ≠ 0 := fun h₀ => ha₂ ((algebraMap E Ω).injective (by
    rw [← ht, h₀, map_zero, mul_zero]))
  refine ⟨((a : E) - 1)⁻¹ • (((a + 1) / m.val.trace) • m.val - 1), ?_⟩
  ext i j
  have h₁ := congrFun (congrFun hu' i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at h₁
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub,
    map_inv₀, map_div₀]
  have ht₁ : algebraMap E Ω m.val.trace ≠ 0 := (map_ne_zero _).2 ht₀
  have h₂ : algebraMap E Ω ((1 : Matrix (Fin 2) (Fin 2) E) i j) = (1 : Matrix _ _ Ω) i j := by
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap E Ω), map_one, map_zero]
  have h₃ : algebraMap E Ω a - 1 ≠ 0 := by
    rw [← map_one (algebraMap E Ω), ← map_sub]
    exact (map_ne_zero _).2 ha₁
  rw [← ht, mul_div_cancel_right₀ _ ht₁, h₁, h₂, add_sub_cancel_left, map_one,
    inv_mul_cancel_left₀ h₃]

/-- An infinite field has a unit whose square is not killed by a given power. -/
theorem exists_zpow_sq_ne_one [Infinite E] {y : ℤ} (hy : y ≠ 0) : ∃ z : Eˣ, (z ^ y) ^ 2 ≠ 1 := by
  by_contra! h
  have hn : NeZero (y.natAbs * 2) := ⟨mul_ne_zero (Int.natAbs_ne_zero.2 hy) two_ne_zero⟩
  have hz (z : Eˣ) : z ∈ rootsOfUnity (y.natAbs * 2) E := by
    rw [mem_rootsOfUnity, pow_mul]
    obtain e | e := Int.natAbs_eq y
    · rw [← zpow_natCast z, ← e, h]
    · rw [← _root_.inv_inj, ← inv_pow, ← zpow_natCast z, ← _root_.zpow_neg, ← e, h, inv_one]
  have hf : Finite Eˣ := Finite.of_injective
    (fun z => (⟨z, hz z⟩ : rootsOfUnity (y.natAbs * 2) E)) fun _ _ e => congrArg Subtype.val e
  have hf' : Finite {a : E // a ≠ 0} := Finite.of_equiv _ unitsEquivNeZero
  exact (Set.finite_singleton (0 : E)).infinite_compl.to_subtype.not_finite hf'

/-- The values of a cocharacter of `PGL₂` over `Ω` that is defined over `E`. -/
theorem exists_ofIdempotent [Infinite E] (g : GL (Fin 2) Ω) {y : ℤ} (hy : y ≠ 0)
    {N : Eˣ → Matrix Pair Pair E} (hN : ∀ z, IsSquare (N z))
    (h : ∀ z, (N z).map (algebraMap E Ω) =
      glSquare (g * diagonal (Units.map (algebraMap E Ω) (z ^ y)) * g⁻¹)) :
    ∃ (e : Matrix (Fin 2) (Fin 2) E) (he : e * e = e) (ht : e.trace = 1),
      ∀ z, N z = glSquare (ofIdempotent he ht (z ^ y)) := by
  obtain ⟨z₀, hz₀⟩ := exists_zpow_sq_ne_one (E := E) hy
  obtain ⟨e, he₀⟩ := exists_idempotent g hz₀ (hN z₀) (h z₀)
  have hinj : Function.Injective fun M : Matrix (Fin 2) (Fin 2) E => M.map (algebraMap E Ω) :=
    Matrix.map_injective (algebraMap E Ω).injective
  have he : e * e = e := hinj (by
    have h₁ : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) Ω) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simp only [Matrix.map_mul, he₀]
    rw [mul_assoc, mul_assoc, mul_assoc, Units.inv_mul_cancel_left, ← mul_assoc _ _ g⁻¹.val, h₁])
  have ht : e.trace = 1 := (algebraMap E Ω).injective (by
    have h₁ := congrArg Matrix.trace he₀
    rw [Matrix.trace_units_conj, Matrix.trace_fin_two_of, Matrix.trace_fin_two] at h₁
    rw [Matrix.trace_fin_two, map_add, map_one]
    simpa using h₁)
  have hinj' : Function.Injective fun M : Matrix Pair Pair E => M.map (algebraMap E Ω) :=
    Matrix.map_injective (algebraMap E Ω).injective
  refine ⟨e, he, ht, fun z => hinj' ((h z).trans (Eq.trans ?_ (glSquare_map _ _)))⟩
  refine congrArg glSquare (Units.ext ((val_conj_diagonal g _).trans ?_))
  rw [← he₀]
  ext i j
  have h₂ : algebraMap E Ω ((1 : Matrix (Fin 2) (Fin 2) E) i j) = (1 : Matrix _ _ Ω) i j := by
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap E Ω), map_one, map_zero]
  change (1 : Matrix _ _ Ω) i j + (algebraMap E Ω (z ^ y : Eˣ) - 1) * algebraMap E Ω (e i j) =
    algebraMap E Ω ((1 : Matrix _ _ E) i j + ((z ^ y : Eˣ) - 1) * e i j)
  rw [map_add, map_mul, map_sub, map_one, h₂]

end Descend

section Conjugates

variable {E : Type} [Field E] {e : Matrix (Fin 2) (Fin 2) E}

/-- The image of an idempotent matrix. -/
theorem map_mul_self (he : e * e = e) (σ : E →+* E) : e.map σ * e.map σ = e.map σ := by
  rw [← Matrix.map_mul, he]

/-- The trace of the image of a matrix of trace one. -/
theorem trace_map_eq_one (ht : e.trace = 1) (σ : E →+* E) : (e.map σ).trace = 1 := by
  rw [Matrix.trace_fin_two] at ht ⊢
  rw [← map_one σ, ← ht, map_add]
  rfl

/-- The image of the invertible matrix of an idempotent. -/
theorem map_ofIdempotent (he : e * e = e) (ht : e.trace = 1) (σ : E →+* E) (a : Eˣ) :
    GeneralLinearGroup.map σ (ofIdempotent he ht a) =
      ofIdempotent (map_mul_self he σ) (trace_map_eq_one ht σ) (Units.map σ a) := by
  ext i j
  have h : σ ((1 : Matrix (Fin 2) (Fin 2) E) i j) = (1 : Matrix _ _ E) i j := by
    rw [Matrix.one_apply, apply_ite σ, map_one, map_zero]
  change σ ((1 : Matrix _ _ E) i j + ((a : E) - 1) * e i j) =
    (1 : Matrix _ _ E) i j + (σ a - 1) * σ (e i j)
  rw [map_add, map_mul, map_sub, map_one, h]

/-- If an invertible matrix and its conjugate commute up to a scalar, so do their idempotents. -/
theorem commute_map_of_glSquare (he : e * e = e) (ht : e.trace = 1) (σ : E →+* E) {a : Eˣ}
    (ha : a ^ 2 ≠ 1) (h : Commute (glSquare (ofIdempotent he ht a))
      (glSquare (GeneralLinearGroup.map σ (ofIdempotent he ht a)))) :
    Commute e (e.map σ) := by
  set m := ofIdempotent he ht a with hm
  set n := GeneralLinearGroup.map σ m with hn
  obtain ⟨u, hu⟩ := exists_mul_scalar_of_glSquare_eq (g := m * n) (h := n * m) (by
    rw [map_mul, map_mul]
    exact h)
  have hu₂ : u ^ 2 = 1 := by
    have hd := congrArg GeneralLinearGroup.det hu
    rw [map_mul, map_mul, map_mul, GeneralLinearGroup.det_scalar, mul_comm n.det,
      Fintype.card_fin] at hd
    exact mul_eq_left.1 hd
  have hs : GeneralLinearGroup.scalar (Fin 2) u * GeneralLinearGroup.scalar (Fin 2) u = 1 := by
    rw [← map_mul, ← pow_two, hu₂, map_one]
  have hmn : m * n = n * m * GeneralLinearGroup.scalar (Fin 2) u := by
    rw [← hu, mul_assoc, hs, mul_one]
  have hc : Commute (m ^ 2) n := by
    change m ^ 2 * n = n * m ^ 2
    rw [pow_two, mul_assoc, hmn, ← mul_assoc, ← mul_assoc, hmn, mul_assoc (n * m),
      GeneralLinearGroup.scalar_commute, ← mul_assoc, mul_assoc, hs, mul_one, mul_assoc]
  rw [pow_two, hm, ← ofIdempotent_mul, ← pow_two, hn, hm, map_ofIdempotent] at hc
  refine commute_of_commute_ofIdempotent _ _ _ _ ha (fun h₁ => ha ?_) hc
  rw [Units.map_injective σ.injective (h₁.trans (map_one _).symm), one_pow]

end Conjugates

/-- Let `f` be a homomorphism to `PGL₂` from a commutative group that is generated by Galois
conjugates `t σ z` of a cocharacter `t 1 z`, which over `Ω` is conjugate to `z ↦ diag(z ^ y, 1)`.
The product of the conjugates of `z` is sent to the class of a matrix over the ground field whose
determinant is the norm of `z ^ y`. -/
theorem exists_glSquare_eq_prod {L E Ω T : Type} [Field L] [Field E] [Field Ω] [Algebra L E]
    [FiniteDimensional L E] [IsGalois L E] [Infinite E] [Algebra E Ω] [CommGroup T]
    (f : T →* Matrix Pair Pair E) (t : (E ≃ₐ[L] E) → Eˣ → T) (hf : ∀ x, IsSquare (f x))
    (ht : ∀ σ z, f (t σ z) = (f (t 1 z)).map σ) (g : GL (Fin 2) Ω) (y : ℤ)
    (h : ∀ z, (f (t 1 z)).map (algebraMap E Ω) =
      glSquare (g * diagonal (Units.map (algebraMap E Ω) (z ^ y)) * g⁻¹)) (x : Eˣ) :
    ∃ m : GL (Fin 2) L, (glSquare m).map (algebraMap L E) = f (∏ σ, t σ x) ∧
      (m.det : L) = Algebra.norm L ((x ^ y : Eˣ) : E) := by
  have hm : ∃ m : GL (Fin 2) E, m.det = x ^ y ∧ f (t 1 x) = glSquare m ∧
      ∀ σ τ : E ≃ₐ[L] E, Commute (GeneralLinearGroup.map (σ : E →+* E) m)
        (GeneralLinearGroup.map (τ : E →+* E) m) := by
    obtain rfl | hy := eq_or_ne y 0
    · refine ⟨1, by rw [map_one, zpow_zero], ?_, fun σ τ => by rw [map_one]; exact .one_left _⟩
      refine Matrix.map_injective (algebraMap E Ω).injective ((h x).trans ?_)
      rw [zpow_zero, map_one, map_one, mul_one, mul_inv_cancel, ← map_one (GeneralLinearGroup.map
        (algebraMap E Ω)), glSquare_map]
    · obtain ⟨e, he, hr, hN⟩ := exists_ofIdempotent g hy (fun z => hf (t 1 z)) h
      obtain ⟨z, hz⟩ := exists_zpow_sq_ne_one (E := E) hy
      have hc (σ : E ≃ₐ[L] E) : Commute e (e.map σ) :=
        commute_map_of_glSquare he hr (σ : E →+* E) hz (by
          rw [glSquare_map, ← hN]
          exact (ht σ z) ▸ (Commute.all (t 1 z) (t σ z)).map f)
      refine ⟨ofIdempotent he hr (x ^ y), det_ofIdempotent he hr _, hN x, fun σ τ => ?_⟩
      rw [map_ofIdempotent, map_ofIdempotent]
      have e₁ : (e.map (σ⁻¹ * τ : E ≃ₐ[L] E)).map σ = e.map τ :=
        Matrix.ext fun i j => AlgEquiv.apply_symm_apply σ (τ (e i j))
      exact commute_ofIdempotent _ _ _ _ _ _
        (e₁ ▸ (hc (σ⁻¹ * τ)).map (RingHom.mapMatrix (σ : E →+* E)))
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := hm
  obtain ⟨A, _, ψ, a, ha⟩ : ∃ (A : Type) (_ : CommGroup A) (ψ : A →* GL (Fin 2) E)
      (a : (E ≃ₐ[L] E) → A), ∀ σ, ψ (a σ) = GeneralLinearGroup.map (σ : E →+* E) m := by
    let S := Subgroup.closure (Set.range fun σ : E ≃ₐ[L] E =>
      GeneralLinearGroup.map (σ : E →+* E) m)
    have : IsMulCommutative S := Subgroup.isMulCommutative_closure (by
      rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
      exact hm₃ σ τ)
    open scoped IsMulCommutative in
    exact ⟨S, inferInstance, S.subtype, fun σ => ⟨_, Subgroup.subset_closure ⟨σ, rfl⟩⟩,
      fun _ => rfl⟩
  obtain ⟨n, hn, hd⟩ := exists_map_eq_prod (L := L) ψ a m ha
  refine ⟨n, ?_, by rw [hd, hm₁]⟩
  rw [← glSquare_map, hn]
  refine map_prod_eq_map_prod (glSquare.comp ψ) f (fun σ => ?_) Finset.univ
  rw [MonoidHom.comp_apply, ha, glSquare_map, ht, hm₂]
  rfl

end ComplementaryLemmas.PGLTwo

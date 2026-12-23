import Canon.Lemmas.AltlandZirnbauer.ModeSymmetry
import Canon.Lemmas.FreeFermion.MomentumModel

/-!
# An antiunitary with at most one Clifford generator

An antiunitary of a complex Hilbert space, alone or with one involution, is the symmetry of one of
the eight real classes: the involution gives the second antiunitary of the classes with both.

## Main results

* `AltlandZirnbauer.ModeSymm.ends_zero`: the classes AI, D, AII and C.
* `AltlandZirnbauer.ModeSymm.ends_one`: the classes BDI, DIII, CII and CI.
-/

noncomputable section

namespace AltlandZirnbauer.ModeSymm

open FreeFermion
open scoped InnerProductSpace

variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a : ℤˣ} {m : ℕ}

/-- An antilinear map which preserves inner products and has a sign as its square is antiunitary. -/
def toAntiunitary (J : E →ₛₗ[starRingEnd ℂ] E) (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (b : ℤˣ)
    (hb : ∀ x, J (J x) = sgn b • x) : E ≃ₗᵢ⋆[ℂ] E where
  toFun := J
  map_add' := J.map_add
  map_smul' := J.map_smulₛₗ
  invFun x := sgn b • J x
  left_inv x := (congrArg (sgn b • ·) (hb x)).trans (by
    rw [smul_smul, sgn_mul_self, one_smul])
  right_inv x := (J.map_smulₛₗ (sgn b) (J x)).trans (by
    rw [hb, conj_sgn, smul_smul, sgn_mul_self, one_smul])
  norm_map' x := by
    have h := hJ x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- The squares of the antiunitaries of the classes with only one. -/
theorem squares_of_degree_zero {L : RealLabel} {c : ℤˣ}
    (hL : (CartanLabel.real L).degree = .inl (3 - 2 * ((a : ℤ) : ZMod 8) - ((c : ℤ) : ZMod 8))) :
    (c = 1 ∧ (CartanLabel.real L).timeReversalSquare = some a ∧
      (CartanLabel.real L).particleHoleSquare = none) ∨
    (c = -1 ∧ (CartanLabel.real L).timeReversalSquare = none ∧
      (CartanLabel.real L).particleHoleSquare = some a) := by
  revert L a c
  decide

/-- The squares of the antiunitaries of the classes with both. -/
theorem squares_of_degree_one {L : RealLabel} {c s : ℤˣ}
    (hL : (CartanLabel.real L).degree =
      .inl (3 - 2 * ((a : ℤ) : ZMod 8) - ((c : ℤ) : ZMod 8) + ((c * s : ℤˣ) : ℤ))) :
    (c = 1 ∧ (CartanLabel.real L).timeReversalSquare = some a ∧
      (CartanLabel.real L).particleHoleSquare = some (s * a)) ∨
    (c = -1 ∧ (CartanLabel.real L).timeReversalSquare = some (s * a) ∧
      (CartanLabel.real L).particleHoleSquare = some a) := by
  rcases Int.units_eq_one_or c with rfl | rfl <;> revert L a s <;> decide

/-- The gapped families on the space of a system are the admissible ones. -/
theorem extends_of_iff {L : CartanLabel} {V : ClassSpace L} {s : Fin m → ℤˣ}
    {D : ModeSymm κ V.carrier a s} {c : ℤˣ} (h : ∀ {K : Type} [Neg K]
      (A : K → (V.carrier →L[ℂ] V.carrier)), D.IsGapped c A ↔ V.IsAdmissible A) : D.Extends c V :=
  ⟨.id, .id, fun _ _ => rfl, fun A => ⟨fun hA => ⟨A, (h A).1 hA, fun _ => rfl⟩, fun ⟨H, hH, e⟩ => by
    obtain rfl : A = H := funext e
    exact (h A).2 hH⟩⟩

/-- The gapped families with one antiunitary. -/
theorem isGapped_iff_one {s : Fin 0 → ℤˣ} (D : ModeSymm Unit E a s) (c : ℤˣ) {K : Type} [Neg K]
    (A : K → (E →L[ℂ] E)) : D.IsGapped c A ↔
      (∀ k, (A k : E →ₗ[ℂ] E).IsSymmetric ∧ Function.Bijective (A k)) ∧
        ∀ k x, D.J () (A k x) = sgn c • A (-k) (D.J () x) :=
  and_congr_right fun _ => (and_iff_left fun i => i.elim0).trans ⟨fun h => h (), fun h _ => h⟩

/-- The antiunitary is injective. -/
theorem J_injective {s : Fin m → ℤˣ} (D : ModeSymm Unit E a s) : Function.Injective (D.J ()) := by
  intro x y h
  have h1 := congrArg (D.J ()) h
  rw [D.J_J, D.J_J] at h1
  exact smul_right_injective E (by simp [sgn] : sgn a ≠ 0) h1

/-- The gapped families with one involution, by the antiunitary `J` and its product `J'` with the
involution. -/
theorem isGapped_iff_two {s : Fin 1 → ℤˣ} (D : ModeSymm Unit E a s) {J' : E → E} {w : ℂ}
    (hw : w ≠ 0) (hf : ∀ x, D.J () (J' x) = w • D.f 0 x) (c : ℤˣ) {K : Type} [Neg K]
    (A : K → (E →L[ℂ] E)) :
    D.IsGapped c A ↔ (∀ k, (A k : E →ₗ[ℂ] E).IsSymmetric ∧ Function.Bijective (A k)) ∧
      (∀ k x, D.J () (A k x) = sgn c • A (-k) (D.J () x)) ∧
        ∀ k x, J' (A k x) = -(sgn c • A (-k) (J' x)) := by
  have h0 : (∀ t k x, D.J t (A k x) = sgn c • A (-k) (D.J t x)) ↔
      ∀ k x, D.J () (A k x) = sgn c • A (-k) (D.J () x) := ⟨fun h => h (), fun h _ => h⟩
  rw [IsGapped, h0]
  refine and_congr_right fun _ => and_congr_right fun hJ => ?_
  have hc (x : E) : sgn c • sgn c • x = x := by rw [smul_smul, sgn_mul_self, one_smul]
  have hA (k : K) : A (- -k) = A k := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h := congrArg (D.J ()) (hJ k x)
    rw [D.J_J, LinearMap.map_smulₛₗ, conj_sgn, hJ, hc, D.J_J, map_smul] at h
    exact (smul_right_injective E (by simp [sgn] : sgn a ≠ 0) h).symm
  have h1 (k : K) (x : E) : D.J () (-(sgn c • A (-k) (J' x))) = -(w • A k (D.f 0 x)) := by
    rw [map_neg, LinearMap.map_smulₛₗ, conj_sgn, hJ, hc, hA, hf, map_smul]
  constructor
  · intro h k x
    refine D.J_injective ?_
    rw [h1, hf, h 0 k x, smul_neg]
  · intro h i k x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h2 := congrArg (D.J ()) (h k x)
    rw [h1, hf, ← smul_neg] at h2
    exact smul_right_injective E hw h2

/-- The square roots of a sign are real or imaginary as the sign says. -/
theorem exists_sqrt_sgn (s : ℤˣ) :
    ∃ z : ℂ, z ≠ 0 ∧ z * z = sgn s ∧ starRingEnd ℂ z = sgn s * z := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨Complex.I, by simp⟩

/-- The admissible families of a class with both antiunitaries. -/
theorem isAdmissible_iff_two {L : RealLabel} (V : ClassSpace (.real L)) {t p : ℤˣ}
    (hT : (CartanLabel.real L).timeReversalSquare = some t)
    (hP : (CartanLabel.real L).particleHoleSquare = some p) {K : Type} [Neg K]
    (A : K → (V.carrier →L[ℂ] V.carrier)) : V.IsAdmissible A ↔
      (∀ k, (A k : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric ∧ Function.Bijective (A k)) ∧
        (∀ k x, V.timeReversalOp t hT (A k x) = A (-k) (V.timeReversalOp t hT x)) ∧
          ∀ k x, V.particleHoleOp p hP (A k x) = -A (-k) (V.particleHoleOp p hP x) := by
  refine and_congr_right fun _ => and_congr ⟨fun h => h t hT, fun h ε hε => ?_⟩
    ⟨fun h => h.1 p hP, fun h => ⟨fun ε hε => ?_, fun h' => by cases h'⟩⟩
  · obtain rfl : t = ε := Option.some.inj (hT.symm.trans hε)
    exact h
  · obtain rfl : p = ε := Option.some.inj (hP.symm.trans hε)
    exact h

/-- Two commuting antiunitaries give an antiunitary and an involution. -/
theorem exists_modeSymm_of_pair {a s : ℤˣ} (J J' : E ≃ₗᵢ⋆[ℂ] E) (h : ∀ x, J (J x) = sgn a • x)
    (h' : ∀ x, J' (J' x) = sgn (s * a) • x) (hc : ∀ x, J (J' x) = J' (J x)) :
    ∃ (D : ModeSymm Unit E a fun _ : Fin 1 => s) (w : ℂ), w ≠ 0 ∧ (∀ x, D.J () x = J x) ∧
      ∀ x, J (J' x) = w • D.f 0 x := by
  obtain ⟨u, hu0, huu, hu⟩ := exists_sqrt_sgn s
  have hu' : sgn s * (u * u) = 1 := by rw [huu, sgn_mul_self]
  have hs (T : E ≃ₗᵢ⋆[ℂ] E) (z : ℂ) (x : E) : T (z • x) = (starRingEnd ℂ) z • T x :=
    T.toLinearEquiv.map_smulₛₗ z x
  let P : E →ₗ[ℂ] E :=
    { toFun := fun x => u • J (J' x)
      map_add' := fun x y => by simp
      map_smul' := fun z x => by simp [hs, smul_comm u z] }
  have hP (x : E) : P x = u • J (J' x) := rfl
  have hPP (x : E) : P (P x) = x := by
    rw [hP, hP, hs, hs, Complex.conj_conj, ← hc (J' x), h, h', smul_smul, smul_smul, smul_smul,
      sgn_mul]
    refine (congrArg (· • x) ?_).trans (one_smul ℂ x)
    linear_combination hu' + sgn s * (u * u) * sgn_mul_self a
  have hi (x y : E) : ⟪P x, P y⟫_ℂ = ⟪x, y⟫_ℂ := by
    have hT (T : E ≃ₗᵢ⋆[ℂ] E) (x y : E) : ⟪T x, T y⟫_ℂ = ⟪y, x⟫_ℂ :=
      inner_anti T.toLinearIsometry x y
    rw [hP, hP, inner_smul_left, inner_smul_right, hT, hT, hu]
    linear_combination ⟪x, y⟫_ℂ * hu'
  exact ⟨{
    J := fun _ => J.toLinearEquiv.toLinearMap
    f := fun _ => P
    inner_J := fun _ => inner_anti J.toLinearIsometry
    J_J := fun _ => h
    inner_f := fun _ x y => by rw [← hi, hPP]
    f_f := fun _ => hPP
    f_anti := fun i l hil => (hil (Subsingleton.elim i l)).elim
    f_J := fun _ _ x => by
      show P (J x) = sgn s • J (P x)
      rw [hP, hP, ← hc, h, hs, h, hu, smul_smul, smul_smul, smul_smul]
      congr 1
      linear_combination -u * sgn a * sgn_mul_self s },
    u⁻¹, inv_ne_zero hu0, fun _ => rfl, fun x => by
        show J (J' x) = u⁻¹ • P x
        rw [hP, inv_smul_smul₀ hu0]⟩

/-- The admissible families of a class with time reversal alone. -/
theorem isAdmissible_iff_timeReversal {L : RealLabel} (V : ClassSpace (.real L)) {t : ℤˣ}
    (hT : (CartanLabel.real L).timeReversalSquare = some t)
    (hP : (CartanLabel.real L).particleHoleSquare = none) {K : Type} [Neg K]
    (A : K → (V.carrier →L[ℂ] V.carrier)) : V.IsAdmissible A ↔
      (∀ k, (A k : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric ∧ Function.Bijective (A k)) ∧
        ∀ k x, V.timeReversalOp t hT (A k x) = A (-k) (V.timeReversalOp t hT x) := by
  refine and_congr_right fun _ => ⟨fun h => h.1 t hT, fun h => ⟨fun ε hε => ?_, fun ε hε => ?_,
    fun h' => by cases h'⟩⟩
  · obtain rfl : t = ε := Option.some.inj (hT.symm.trans hε)
    exact h
  · cases hP.symm.trans hε

/-- The admissible families of a class with particle-hole conjugation alone. -/
theorem isAdmissible_iff_particleHole {L : RealLabel} (V : ClassSpace (.real L)) {p : ℤˣ}
    (hT : (CartanLabel.real L).timeReversalSquare = none)
    (hP : (CartanLabel.real L).particleHoleSquare = some p) {K : Type} [Neg K]
    (A : K → (V.carrier →L[ℂ] V.carrier)) : V.IsAdmissible A ↔
      (∀ k, (A k : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric ∧ Function.Bijective (A k)) ∧
        ∀ k x, V.particleHoleOp p hP (A k x) = -A (-k) (V.particleHoleOp p hP x) := by
  refine and_congr_right fun _ => ⟨fun h => h.2.1 p hP, fun h => ⟨fun ε hε => ?_, fun ε hε => ?_,
    fun h' => by cases h'⟩⟩
  · cases hT.symm.trans hε
  · obtain rfl : p = ε := Option.some.inj (hP.symm.trans hε)
    exact h

/-- A space with the antiunitaries of a real class. -/
def classSpace (L : RealLabel) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T C : E ≃ₗᵢ⋆[ℂ] E)
    (hT : ∀ ε ∈ (CartanLabel.real L).timeReversalSquare, ∀ x, T (T x) = sgn ε • x)
    (hC : ∀ ε ∈ (CartanLabel.real L).particleHoleSquare, ∀ x, C (C x) = sgn ε • x)
    (h : ∀ x, T (C x) = C (T x)) : ClassSpace (.real L) where
  carrier := E
  finiteDimensional := inferInstance
  timeReversalOp _ _ := T
  particleHoleOp _ _ := C
  chiralOp h := nomatch h
  timeReversalOp_sq := hT
  particleHoleOp_sq := hC
  commute_ops _ _ _ _ := h
  chiralOp_sq h := nomatch h

/-- Without involutions these are the classes AI, D, AII and C. -/
theorem ends_zero {L : RealLabel} (c : ℤˣ) (s : Fin 0 → ℤˣ)
    (hL : (CartanLabel.real L).degree = .inl (3 - 2 * ((a : ℤ) : ZMod 8) - ((c : ℤ) : ZMod 8))) :
    (∀ V : ClassSpace (.real L), ∃ D : ModeSymm Unit V.carrier a s, D.Extends c V) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (D : ModeSymm Unit E a s), ∃ V : ClassSpace (.real L), D.Extends c V := by
  have hD {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : E ≃ₗᵢ⋆[ℂ] E)
      (hJ : ∀ x, J (J x) = sgn a • x) : ∃ D : ModeSymm Unit E a s, ∀ x, D.J () x = J x :=
    ⟨{ J := fun _ => J.toLinearEquiv.toLinearMap
       f := fun i => i.elim0
       inner_J := fun _ => inner_anti J.toLinearIsometry
       J_J := fun _ => hJ
       inner_f := fun i => i.elim0
       f_f := fun i => i.elim0
       f_anti := fun i => i.elim0
       f_J := fun i => i.elim0 }, fun _ => rfl⟩
  rcases squares_of_degree_zero hL with ⟨rfl, hT, hP⟩ | ⟨rfl, hT, hP⟩
  · have h (V : ClassSpace (.real L)) (D : ModeSymm Unit V.carrier a s)
        (hJ : ∀ x, D.J () x = V.timeReversalOp a hT x) : D.Extends 1 V := extends_of_iff fun A => by
      rw [isGapped_iff_one, isAdmissible_iff_timeReversal V hT hP]
      simp only [hJ, sgn_one, one_smul]
    refine ⟨fun V => (hD _ (V.timeReversalOp_sq a hT)).imp fun D => h V D, fun E _ _ _ D => ?_⟩
    let J := toAntiunitary (D.J ()) (D.inner_J ()) a (D.J_J ())
    let V := classSpace L E J J (fun ε hε => by
      obtain rfl : a = ε := Option.some.inj (hT.symm.trans hε)
      exact D.J_J ()) (fun ε hε => by cases hP.symm.trans hε) fun _ => rfl
    exact ⟨V, h V D fun _ => rfl⟩
  · have h (V : ClassSpace (.real L)) (D : ModeSymm Unit V.carrier a s)
        (hJ : ∀ x, D.J () x = V.particleHoleOp a hP x) : D.Extends (-1) V :=
      extends_of_iff fun A => by
        rw [isGapped_iff_one, isAdmissible_iff_particleHole V hT hP]
        simp only [hJ, sgn_neg_one, neg_smul, one_smul]
    refine ⟨fun V => (hD _ (V.particleHoleOp_sq a hP)).imp fun D => h V D, fun E _ _ _ D => ?_⟩
    let J := toAntiunitary (D.J ()) (D.inner_J ()) a (D.J_J ())
    let V := classSpace L E J J (fun ε hε => by cases hT.symm.trans hε) (fun ε hε => by
      obtain rfl : a = ε := Option.some.inj (hP.symm.trans hε)
      exact D.J_J ()) fun _ => rfl
    exact ⟨V, h V D fun _ => rfl⟩

/-- An antiunitary and an involution give two commuting antiunitaries. -/
theorem exists_pair_of_modeSymm {s : Fin 1 → ℤˣ} (D : ModeSymm Unit E a s) :
    ∃ (J' : E ≃ₗᵢ⋆[ℂ] E) (w : ℂ), w ≠ 0 ∧ (∀ x, J' (J' x) = sgn (s 0 * a) • x) ∧
      (∀ x, D.J () (J' x) = J' (D.J () x)) ∧ ∀ x, D.J () (J' x) = w • D.f 0 x := by
  obtain ⟨u, hu0, huu, hu⟩ := exists_sqrt_sgn (s 0)
  have hu' : sgn (s 0) * (u * u) = 1 := by rw [huu, sgn_mul_self]
  let P : E →ₛₗ[starRingEnd ℂ] E :=
    { toFun := fun x => u • D.J () (D.f 0 x)
      map_add' := fun x y => by simp
      map_smul' := fun z x => by simp [smul_comm u] }
  have hP (x : E) : P x = u • D.J () (D.f 0 x) := rfl
  have hPP (x : E) : P (P x) = sgn (s 0 * a) • x := by
    rw [hP, hP, map_smul, LinearMap.map_smulₛₗ, D.f_J, LinearMap.map_smulₛₗ, D.f_f, D.J_J, conj_sgn,
      smul_smul, smul_smul, smul_smul, sgn_mul, hu]
    congr 1
    linear_combination sgn (s 0) * sgn a * hu'
  have hi (x y : E) : ⟪P x, P y⟫_ℂ = ⟪y, x⟫_ℂ := by
    rw [hP, hP, inner_smul_left, inner_smul_right, D.inner_J, D.inner_f, D.f_f, hu]
    linear_combination ⟪y, x⟫_ℂ * hu'
  refine ⟨toAntiunitary P hi _ hPP, (starRingEnd ℂ) u * sgn a,
    mul_ne_zero (by simpa using hu0) (by simp [sgn]), hPP, fun x => ?_, fun x => ?_⟩
  · show D.J () (P x) = P (D.J () x)
    rw [hP, hP, LinearMap.map_smulₛₗ, D.f_J, LinearMap.map_smulₛₗ, smul_smul, hu, conj_sgn]
    congr 1
    ring
  · show D.J () (P x) = _
    rw [hP, LinearMap.map_smulₛₗ, D.J_J, smul_smul]

/-- With one involution these are the classes BDI, DIII, CII and CI. -/
theorem ends_one {L : RealLabel} (c : ℤˣ) (s : Fin 1 → ℤˣ)
    (hL : (CartanLabel.real L).degree =
      .inl (3 - 2 * ((a : ℤ) : ZMod 8) - ((c : ℤ) : ZMod 8) + ((c * s 0 : ℤˣ) : ℤ))) :
    (∀ V : ClassSpace (.real L), ∃ D : ModeSymm Unit V.carrier a s, D.Extends c V) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (D : ModeSymm Unit E a s), ∃ V : ClassSpace (.real L), D.Extends c V := by
  obtain ⟨s, rfl⟩ : ∃ s₀, s = fun _ => s₀ := ⟨s 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  rcases squares_of_degree_one hL with ⟨rfl, hT, hP⟩ | ⟨rfl, hT, hP⟩
  · have h (V : ClassSpace (.real L)) (D : ModeSymm Unit V.carrier a fun _ => s) {w : ℂ}
        (hw : w ≠ 0) (hJ : ∀ x, D.J () x = V.timeReversalOp a hT x)
        (hf : ∀ x, D.J () (V.particleHoleOp _ hP x) = w • D.f 0 x) : D.Extends 1 V :=
      extends_of_iff fun A => by
        rw [D.isGapped_iff_two hw hf, isAdmissible_iff_two V hT hP]
        simp only [hJ, sgn_one, one_smul]
    refine ⟨fun V => ?_, fun E _ _ _ D => ?_⟩
    · obtain ⟨D, w, hw, hJ, hf⟩ := exists_modeSymm_of_pair _ _ (V.timeReversalOp_sq a hT)
        (V.particleHoleOp_sq _ hP) (V.commute_ops a hT _ hP)
      exact ⟨D, h V D hw hJ fun x => (hJ _).trans (hf x)⟩
    · obtain ⟨J', w, hw, h1, h2, hf⟩ := exists_pair_of_modeSymm D
      let J := toAntiunitary (D.J ()) (D.inner_J ()) a (D.J_J ())
      let V := classSpace L E J J' (fun ε hε => by
        obtain rfl : a = ε := Option.some.inj (hT.symm.trans hε)
        exact D.J_J ()) (fun ε hε => by
        obtain rfl : s * a = ε := Option.some.inj (hP.symm.trans hε)
        exact h1) h2
      exact ⟨V, h V D hw (fun _ => rfl) hf⟩
  · have h (V : ClassSpace (.real L)) (D : ModeSymm Unit V.carrier a fun _ => s) {w : ℂ}
        (hw : w ≠ 0) (hJ : ∀ x, D.J () x = V.particleHoleOp a hP x)
        (hf : ∀ x, D.J () (V.timeReversalOp _ hT x) = w • D.f 0 x) : D.Extends (-1) V :=
      extends_of_iff fun A => by
        rw [D.isGapped_iff_two hw hf, isAdmissible_iff_two V hT hP]
        simp only [hJ, sgn_neg_one, neg_smul, one_smul, neg_neg]
        exact and_congr_right fun _ => and_comm
    refine ⟨fun V => ?_, fun E _ _ _ D => ?_⟩
    · obtain ⟨D, w, hw, hJ, hf⟩ := exists_modeSymm_of_pair _ _ (V.particleHoleOp_sq a hP)
        (V.timeReversalOp_sq _ hT) fun x => (V.commute_ops _ hT _ hP x).symm
      exact ⟨D, h V D hw hJ fun x => (hJ _).trans (hf x)⟩
    · obtain ⟨J', w, hw, h1, h2, hf⟩ := exists_pair_of_modeSymm D
      let J := toAntiunitary (D.J ()) (D.inner_J ()) a (D.J_J ())
      let V := classSpace L E J' J (fun ε hε => by
        obtain rfl : s * a = ε := Option.some.inj (hT.symm.trans hε)
        exact h1) (fun ε hε => by
        obtain rfl : a = ε := Option.some.inj (hP.symm.trans hε)
        exact D.J_J ()) fun x => (h2 x).symm
      exact ⟨V, h V D hw (fun _ => rfl) hf⟩

end AltlandZirnbauer.ModeSymm

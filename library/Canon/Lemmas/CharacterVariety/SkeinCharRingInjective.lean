import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.CharacterVariety.FormalCovariants
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The skein algebra of a group is its universal character ring

Over a field `k` of characteristic zero, the homomorphism from the skein algebra of a group `G`
to the universal `SL₂` character ring of `G`, which sends the class `[g]` to the trace of the
universal matrix of `g`, is an isomorphism, for every group `G` (Przytycki–Sikora,
Theorem 7.1). Surjectivity is the first fundamental theorem for `2 × 2` matrices
(`Canon.Lemmas.CharacterVariety.CharRingTraces`); this file proves injectivity.

The proof reconstructs a representation from its would-be trace. Let `t` be a trace-like
function on `G` with values in a commutative ring `T` without additive torsion, for instance
`g ↦ [g]` with values in the skein algebra. In the formal algebra of covariants of `t`
(`Canon.Lemmas.CharacterVariety.FormalCovariants`), the classes `F h a b` satisfy
`F h * J⁻¹ * F k = det • F (h * k)`, `F 1 = det • J` and `F h 0 1 - F h 1 0 = t h • det`, where
`J` is the standard symplectic matrix. So, once the determinant is inverted, the matrices
`det⁻¹ • F h * J⁻¹` form a representation of `G` in `SL₂` with trace `t`. Cayley's identity
shows that no nonzero constant is killed by a power of the determinant, so that `T` embeds in
the localised algebra. Applied to the skein algebra this gives a representation whose trace
homomorphism is injective, hence the homomorphism to the universal character ring is
injective.

## Main results

* `FormalCovariants.exists_rep_of_isTraceLike`: a trace-like function with values in a ring
  without additive torsion is the trace of a representation in `SL₂` of a ring extension.
* `CharacterVariety.GroupSkeinAlgebra.toCharRing_injective`: injectivity of the homomorphism
  from the skein algebra of a group to its universal character ring.
* `CharacterVariety.GroupSkeinAlgebra.equivCharRing`: the isomorphism of Przytycki–Sikora.
-/

namespace FormalCovariants

open MvPolynomial

universe u v

variable {T : Type u} [CommRing T] {G : Type v} [Group G] {t : G → T}

variable (t) in
/-- The class of the indeterminate `F h a b` in the formal algebra of covariants. -/
noncomputable def entry (h : G) (a b : Fin 2) : Cov t :=
  mk t (X (h, a, b))

variable (t) in
/-- The class of the determinant in the formal algebra of covariants. -/
noncomputable def detCov : Cov t :=
  mk t (det T G)

/-- The class of `F 1 0 1` is the determinant. -/
theorem entry_one_zero_one : entry t 1 0 1 = detCov t :=
  rfl

/-- Antisymmetry: `F h⁻¹ a b = -F h b a`. -/
theorem entry_inv (h : G) (a b : Fin 2) : entry t h⁻¹ a b = -entry t h b a := by
  rw [entry, entry, mk_X (t := t) a b (g := h⁻¹) (u := 1) (v := h) (one_mul _),
    mk_X (t := t) b a (g := h) (u := h) (v := 1) (by rw [inv_one, mul_one]), br_swap]

/-- The diagonal classes of the neutral element vanish. -/
theorem entry_one_self (a : Fin 2) : entry t 1 a a = 0 := by
  rw [entry, mk_X (t := t) a a (g := 1) (u := 1) (v := 1) (by rw [inv_one, mul_one]), br_self]

/-- The class `F 1 1 0` is the opposite of the determinant. -/
theorem entry_one_one_zero : entry t 1 1 0 = -detCov t := by
  have h := entry_inv (t := t) 1 1 0
  rwa [inv_one, entry_one_zero_one] at h

/-- The homogeneous form of multiplicativity: `F h * J⁻¹ * F k = det • F (h * k)`. -/
theorem entry_mul (h k : G) (a b : Fin 2) :
    entry t h a 1 * entry t k 0 b - entry t h a 0 * entry t k 1 b
      = detCov t * entry t (h * k) a b := by
  have hp := br_plucker (t := t) (h, a) (k⁻¹, b) (1, 0) (1, 1)
  rw [← mk_X (t := t) a b (g := h * k) (u := h) (v := k⁻¹) (by rw [inv_inv]),
    ← mk_X (t := t) 0 1 (g := 1) (u := 1) (v := 1) (by rw [inv_one, mul_one]),
    ← mk_X (t := t) a 0 (g := h) (u := h) (v := 1) (by rw [inv_one, mul_one]),
    ← mk_X (t := t) b 1 (g := k⁻¹) (u := k⁻¹) (v := 1) (by rw [inv_one, mul_one]),
    ← mk_X (t := t) a 1 (g := h) (u := h) (v := 1) (by rw [inv_one, mul_one]),
    ← mk_X (t := t) b 0 (g := k⁻¹) (u := k⁻¹) (v := 1) (by rw [inv_one, mul_one])] at hp
  have h1 := entry_inv (t := t) k b 1
  have h0 := entry_inv (t := t) k b 0
  simp only [entry, detCov, det] at h1 h0 ⊢
  rw [h1, h0] at hp
  linear_combination -hp

/-- The homogeneous form of the trace: `F h 0 1 - F h 1 0 = t h • det`. -/
theorem entry_trace (h : G) :
    entry t h 0 1 - entry t h 1 0 = mk t (C (t h)) * detCov t := by
  have hl := br_lin_left (t := t) 1 h 0 (1, 1)
  rw [one_mul, one_mul,
    ← mk_X (t := t) 0 1 (g := h) (u := h) (v := 1) (by rw [inv_one, mul_one]),
    ← mk_X (t := t) 0 1 (g := h⁻¹) (u := h⁻¹) (v := 1) (by rw [inv_one, mul_one]),
    ← mk_X (t := t) 0 1 (g := 1) (u := 1) (v := 1) (by rw [inv_one, mul_one])] at hl
  have h1 := entry_inv (t := t) h 0 1
  simp only [entry, detCov, det] at h1 ⊢
  rw [h1] at hl
  linear_combination hl

/-- The homogeneous form of the determinant: `det (F h) = det ^ 2`. -/
theorem entry_det (h : G) :
    entry t h 0 0 * entry t h 1 1 - entry t h 0 1 * entry t h 1 0 = detCov t ^ 2 := by
  have hm := entry_mul (t := t) h h⁻¹ 0 1
  rw [mul_inv_cancel, entry_one_zero_one, entry_inv h 0 1, entry_inv h 1 1] at hm
  linear_combination hm

/-! ### The representation over the localisation at the determinant -/

variable (t) in
/-- The formal algebra of covariants with the determinant inverted. -/
abbrev Loc : Type _ :=
  Localization.Away (detCov t)

variable (t) in
/-- The inverse of the determinant in the localisation. -/
noncomputable def detInv : Loc t :=
  IsLocalization.Away.invSelf (detCov t)

/-- The determinant times its inverse is `1` in the localisation. -/
theorem algebraMap_detCov_mul_detInv : algebraMap (Cov t) (Loc t) (detCov t) * detInv t = 1 :=
  IsLocalization.Away.mul_invSelf (detCov t)

variable (t) in
/-- The matrix of `h` in the representation over the localisation: `det⁻¹ • F h * J⁻¹`. -/
noncomputable def repMatrix (h : G) : Matrix (Fin 2) (Fin 2) (Loc t) :=
  !![detInv t * algebraMap (Cov t) (Loc t) (entry t h 0 1),
    -(detInv t * algebraMap (Cov t) (Loc t) (entry t h 0 0));
    detInv t * algebraMap (Cov t) (Loc t) (entry t h 1 1),
    -(detInv t * algebraMap (Cov t) (Loc t) (entry t h 1 0))]

/-- The matrices of the representation have determinant one. -/
theorem det_repMatrix (h : G) : (repMatrix t h).det = 1 := by
  have hd := congrArg (algebraMap (Cov t) (Loc t)) (entry_det (t := t) h)
  have hi := algebraMap_detCov_mul_detInv (t := t)
  rw [map_sub, map_mul, map_mul, map_pow] at hd
  rw [repMatrix, Matrix.det_fin_two_of]
  linear_combination (detInv t) ^ 2 * hd
    + (algebraMap (Cov t) (Loc t) (detCov t) * detInv t + 1) * hi

/-- The matrix of the neutral element is the identity. -/
theorem repMatrix_one : repMatrix t (1 : G) = 1 := by
  have hi := algebraMap_detCov_mul_detInv (t := t)
  rw [repMatrix, entry_one_self, entry_one_self, entry_one_zero_one, entry_one_one_zero,
    Matrix.one_fin_two, map_zero, map_neg, mul_zero, neg_zero, mul_neg, neg_neg, mul_comm, hi]

/-- The matrices of the representation multiply as the group elements do. -/
theorem repMatrix_mul (h k : G) : repMatrix t (h * k) = repMatrix t h * repMatrix t k := by
  have hi := algebraMap_detCov_mul_detInv (t := t)
  have e := fun a b => congrArg (algebraMap (Cov t) (Loc t)) (entry_mul (t := t) h k a b)
  simp only [map_sub, map_mul] at e
  have e01 : detInv t * algebraMap (Cov t) (Loc t) (entry t (h * k) 0 1)
      = detInv t * algebraMap (Cov t) (Loc t) (entry t h 0 1)
          * (detInv t * algebraMap (Cov t) (Loc t) (entry t k 0 1))
        + -(detInv t * algebraMap (Cov t) (Loc t) (entry t h 0 0))
          * (detInv t * algebraMap (Cov t) (Loc t) (entry t k 1 1)) := by
    linear_combination (-(detInv t) ^ 2) * e 0 1 - (detInv t
      * algebraMap (Cov t) (Loc t) (entry t (h * k) 0 1)) * hi
  have e00 : -(detInv t * algebraMap (Cov t) (Loc t) (entry t (h * k) 0 0))
      = detInv t * algebraMap (Cov t) (Loc t) (entry t h 0 1)
          * -(detInv t * algebraMap (Cov t) (Loc t) (entry t k 0 0))
        + -(detInv t * algebraMap (Cov t) (Loc t) (entry t h 0 0))
          * -(detInv t * algebraMap (Cov t) (Loc t) (entry t k 1 0)) := by
    linear_combination ((detInv t) ^ 2) * e 0 0 + (detInv t
      * algebraMap (Cov t) (Loc t) (entry t (h * k) 0 0)) * hi
  have e11 : detInv t * algebraMap (Cov t) (Loc t) (entry t (h * k) 1 1)
      = detInv t * algebraMap (Cov t) (Loc t) (entry t h 1 1)
          * (detInv t * algebraMap (Cov t) (Loc t) (entry t k 0 1))
        + -(detInv t * algebraMap (Cov t) (Loc t) (entry t h 1 0))
          * (detInv t * algebraMap (Cov t) (Loc t) (entry t k 1 1)) := by
    linear_combination (-(detInv t) ^ 2) * e 1 1 - (detInv t
      * algebraMap (Cov t) (Loc t) (entry t (h * k) 1 1)) * hi
  have e10 : -(detInv t * algebraMap (Cov t) (Loc t) (entry t (h * k) 1 0))
      = detInv t * algebraMap (Cov t) (Loc t) (entry t h 1 1)
          * -(detInv t * algebraMap (Cov t) (Loc t) (entry t k 0 0))
        + -(detInv t * algebraMap (Cov t) (Loc t) (entry t h 1 0))
          * -(detInv t * algebraMap (Cov t) (Loc t) (entry t k 1 0)) := by
    linear_combination ((detInv t) ^ 2) * e 1 0 + (detInv t
      * algebraMap (Cov t) (Loc t) (entry t (h * k) 1 0)) * hi
  rw [repMatrix, repMatrix, repMatrix, Matrix.mul_fin_two, e01, e00, e11, e10]

variable (t) in
/-- The representation of `G` in `SL₂` of the localised formal algebra of covariants. -/
noncomputable def rep : G →* Matrix.SpecialLinearGroup (Fin 2) (Loc t) where
  toFun h := ⟨repMatrix t h, det_repMatrix h⟩
  map_one' := Subtype.ext repMatrix_one
  map_mul' h k := Subtype.ext (repMatrix_mul h k)

variable (t) in
/-- The structure map from the ring of coefficients to the localised formal algebra of
covariants. -/
noncomputable def coeffHom : T →+* Loc t :=
  (algebraMap (Cov t) (Loc t)).comp ((mk t).comp C)

/-- The trace of the representation is the given trace-like function. -/
theorem trace_rep (h : G) : Matrix.trace (rep t h).1 = coeffHom t (t h) := by
  have hi := algebraMap_detCov_mul_detInv (t := t)
  have ht := congrArg (algebraMap (Cov t) (Loc t)) (entry_trace (t := t) h)
  rw [map_sub, map_mul] at ht
  show Matrix.trace (repMatrix t h) = algebraMap (Cov t) (Loc t) (mk t (C (t h)))
  rw [repMatrix, Matrix.trace_fin_two_of]
  linear_combination (detInv t) * ht + algebraMap (Cov t) (Loc t) (mk t (C (t h))) * hi

/-- The structure map is injective when `t` is trace-like and the ring of coefficients has no
additive torsion. -/
theorem coeffHom_injective (ht : IsTraceLike t)
    (hT : ∀ n : ℕ, n ≠ 0 → ∀ s : T, (n : T) * s = 0 → s = 0) :
    Function.Injective (coeffHom t) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨⟨m, n, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (detCov t)) (Loc t) _).1 hs
  refine hT _ (cayleyConst_ne_zero n) s (cayleyConst_mul_eq_zero ht n s ?_)
  rw [← mk_eq_zero_iff, map_mul, map_pow, mul_comm]
  exact hm

/-- **Reconstruction of a representation from a trace-like function.** Let `t` be a function
on a group `G` with values in a commutative ring `T` without additive torsion, such that
`t 1 = 2` and `t g * t h = t (g * h) + t (g * h⁻¹)`. Then there are a commutative ring `B`, an
injective ring homomorphism `φ : T → B` and a representation of `G` in `SL₂(B)` whose trace is
`φ ∘ t`. -/
theorem exists_rep_of_isTraceLike (ht : IsTraceLike t)
    (hT : ∀ n : ℕ, n ≠ 0 → ∀ s : T, (n : T) * s = 0 → s = 0) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (φ : T →+* B)
      (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) B),
      Function.Injective φ ∧ ∀ g, Matrix.trace (ρ g).1 = φ (t g) :=
  ⟨Loc t, inferInstance, coeffHom t, rep t, coeffHom_injective ht hT, trace_rep⟩

end FormalCovariants

namespace CharacterVariety

namespace GroupSkeinAlgebra

universe u v

/-- The classes of the elements of a group in its skein algebra form a trace-like function. -/
theorem isTraceLike_of (k : Type u) [CommRing k] (G : Type v) [Group G] :
    FormalCovariants.IsTraceLike (of k : G → GroupSkeinAlgebra k G) :=
  ⟨of_one, of_mul_of⟩

variable (k : Type u) [Field k] [CharZero k] (G : Type v) [Group G]

/-- **Przytycki–Sikora, Theorem 7.1 (injectivity).** Over a field of characteristic zero, the
homomorphism from the skein algebra of any group to its universal character ring, which sends
the class of `γ` to the trace of the universal matrix of `γ`, is injective. -/
theorem toCharRing_injective : Function.Injective (toCharRing k (Γ := G)) := by
  obtain ⟨B, _, φ, ρ, hφ, hρ⟩ := FormalCovariants.exists_rep_of_isTraceLike (isTraceLike_of k G)
    (fun n hn s hs => by
      have h2 : (n : k) • s = 0 := by
        rw [Algebra.smul_def, map_natCast]
        exact hs
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 hn : (n : k) ≠ 0) s, h2, smul_zero])
  let _ : Algebra k B := (φ.comp (algebraMap k (GroupSkeinAlgebra k G))).toAlgebra
  let φ' : GroupSkeinAlgebra k G →ₐ[k] B := { φ with commutes' := fun _ => rfl }
  have h : traceHom (R := k) ρ = φ' :=
    algHom_ext fun g => (traceHom_of ρ g).trans (hρ g)
  refine toCharRing_injective_of_traceHom_injective ρ ?_
  rw [h]
  exact hφ

/-- **Przytycki–Sikora, Theorem 7.1.** Over a field of characteristic zero, the skein algebra
of any group is isomorphic to its universal character ring, the class of `γ` corresponding to
the trace of the universal matrix of `γ`. -/
noncomputable def equivCharRing : GroupSkeinAlgebra k G ≃ₐ[k] CharRing k G :=
  AlgEquiv.ofBijective (toCharRing k)
    ⟨toCharRing_injective k G, toCharRing_surjective k G⟩

@[simp]
theorem equivCharRing_of (g : G) : equivCharRing k G (of k g) = CharRing.tr k G g :=
  toCharRing_of k g

end GroupSkeinAlgebra

end CharacterVariety

/-
Tests of hermitian linking forms.
-/
import Canon.Alexander.HermitianLinkingForm
import Canon.Lemmas.Alexander.CyclicPairing
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tests of hermitian linking forms

The pairing `(a, b) ↦ a b̄ / δ` on `Λ / (δ)` is one for every symmetric `δ ≠ 0`, in particular
for the module of the trefoil knot, `δ = T - 1 + T⁻¹`.  The free module of rank one has none; the
zero pairing, the pairing `T a b̄ / δ` of the trefoil, which is not hermitian, and the pairing
`(T + T⁻¹) a b̄ / 2` on `Λ / (2)`, which is non-degenerate and hermitian but not nonsingular,
are none, nor is the zero pairing on `Λ / (3, T + 1)`, which is surjective but not injective.
Nonsingularity holds in both arguments alike.
-/

namespace Alexander.HermitianLinkingFormSanity

open CyclicPairing
open scoped LaurentPolynomial
open LaurentPolynomial (T invert)

/-- The extended involution is the involution on the Laurent polynomials. -/
theorem conjugation_algebraMap (r : Λ) : conjugation (ι r) = ι (invert r) := by
  simp [conjugation]

/-- The extended involution sends `T` to its inverse. -/
theorem conjugation_T : conjugation (ι (T 1)) = (ι (T 1))⁻¹ := by
  rw [conjugation_algebraMap, LaurentPolynomial.invert_T]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← LaurentPolynomial.T_add]
  simp

/-- The extended involution is of order two. -/
theorem conjugation_involutive : Function.Involutive (conjugation : Q → Q) := fun q => by
  have h : conjugation.comp conjugation = RingHom.id Q := IsLocalization.ringHom_ext
    (nonZeroDivisors Λ) <| RingHom.ext fun r => by
      simp [conjugation_algebraMap, ι, LaurentPolynomial.involutive_invert r]
  exact RingHom.congr_fun h q

/-- The Laurent polynomials vanish among the values of linking forms. -/
theorem blanchfieldTarget_algebraMap_eq_zero (r : Λ) :
    (Submodule.Quotient.mk (ι r) : BlanchfieldTarget) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨r, rfl⟩)

/-- So does `1`: the values are rational functions up to Laurent polynomials. -/
theorem blanchfieldTarget_one_eq_zero :
    (Submodule.Quotient.mk (1 : Q) : BlanchfieldTarget) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨1, map_one _⟩)

/-- A proper fraction does not vanish: the value `1 / δ` of the trefoil's pairing, at which
`δ = T - 1 + T⁻¹`, is not a Laurent polynomial. -/
theorem blanchfieldTarget_inv_trefoil_ne_zero :
    (Submodule.Quotient.mk (1 / ι trefoil) : BlanchfieldTarget) ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  refine one_ne_zero_trefoil ?_
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  refine ⟨r, IsFractionRing.injective Λ Q ?_⟩
  rw [map_mul, show algebraMap Λ Q r = 1 / ι trefoil from hr, map_one]
  exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective Λ Q)).2 trefoil_ne_zero)

/-- Every value of a linking form is killed by a nonzero Laurent polynomial. -/
theorem blanchfieldTarget_isTorsion : _root_.Module.IsTorsion Λ BlanchfieldTarget := fun v => by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨⟨c, ⟨d, hd⟩⟩, hcd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Λ) q
  refine ⟨⟨d, hd⟩, ?_⟩
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_one]
  refine ⟨c, ?_⟩
  rw [← hcd, Algebra.smul_def]
  exact (IsLocalization.mk'_spec' Q c ⟨d, hd⟩).symm

/-- The pairing `a b̄ / δ` on `Λ / (δ)` is nonsingular and hermitian for every symmetric nonzero
`δ`. -/
theorem isHermitianLinkingForm_cyclicPairing (δ : Λ) (hδ : δ ≠ 0) (hs : invert δ = δ) :
    IsHermitianLinkingForm (cyclicLinear 1 δ hδ hs) := by
  have hδ' : ι δ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Λ Q)).2 hδ
  have hv := cyclicLinear_mk 1 δ hδ hs
  constructor
  · intro a b q h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hv, cls_eq_iff] at h
    obtain ⟨r, hr⟩ := h
    rw [hv, cls_eq_iff]
    refine ⟨invert r, ?_⟩
    have e : invert (1 * a * invert b) = 1 * b * invert a := by
      rw [one_mul, one_mul, map_mul, show invert (invert b) = b from
        LaurentPolynomial.involutive_invert b, mul_comm]
    rw [← conjugation_algebraMap, hr, map_sub, map_div₀, conjugation_algebraMap,
      conjugation_algebraMap, hs, e]
  · intro a a' h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
    have h1 := congrFun h (Ideal.Quotient.mk _ 1)
    rw [hv, hv, map_one invert, cls_eq_iff] at h1
    obtain ⟨r, hr⟩ := h1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨r, IsFractionRing.injective Λ Q ?_⟩
    rw [map_mul, hr]
    field_simp
    simp
  · intro f
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (f (Ideal.Quotient.mk _ 1))
    have hz : cls (ι δ * q) = cls 0 := by
      have : f (δ • Ideal.Quotient.mk (Ideal.span {δ}) 1) = 0 := by
        rw [show δ • Ideal.Quotient.mk (Ideal.span {δ}) (1 : Λ) = Ideal.Quotient.mk _ (δ * 1)
          from rfl, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨1, by ring⟩),
          map_zero]
      rw [map_smulₛₗ, ← hq] at this
      simpa [hs, Algebra.smul_def, ← Submodule.Quotient.mk_smul] using this
    rw [cls_eq_iff, sub_zero] at hz
    obtain ⟨c, hc⟩ := hz
    refine ⟨Ideal.Quotient.mk _ c, funext fun b => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hv, show Ideal.Quotient.mk (Ideal.span {δ}) b = b • Ideal.Quotient.mk _ (1 : Λ) from
      congrArg (Ideal.Quotient.mk (Ideal.span {δ})) (mul_one b).symm, map_smulₛₗ, ← hq,
      ← Submodule.Quotient.mk_smul]
    congr 1
    simp only [Algebra.smul_def, map_mul, map_one, hc, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_ringEquiv]
    field_simp

/-- The Alexander module of the trefoil knot carries a hermitian linking form. -/
theorem isHermitianLinkingForm_trefoil :
    IsHermitianLinkingForm (cyclicLinear 1 trefoil trefoil_ne_zero invert_trefoil) :=
  isHermitianLinkingForm_cyclicPairing _ trefoil_ne_zero invert_trefoil

/-- The zero pairing on the trefoil module is not nonsingular. -/
theorem not_isHermitianLinkingForm_zero :
    ¬ IsHermitianLinkingForm
      (0 : (Λ ⧸ Ideal.span {trefoil}) →ₗ[Λ] (Λ ⧸ Ideal.span {trefoil}) →
        Q ⧸ (1 : Submodule Λ Q)) :=
  fun h => one_ne_zero_trefoil (h.injective (a₁ := Ideal.Quotient.mk _ 1) (a₂ := 0) rfl)

/-- On the finite module `Λ / (3, T + 1)` the zero pairing reaches every conjugate-linear map,
there being no other, but it is no hermitian linking form: it is not injective. -/
theorem not_isHermitianLinkingForm_zero_finite :
    ¬ IsHermitianLinkingForm
      (0 : (Λ ⧸ Ideal.span {(3 : Λ), T 1 + 1}) →ₗ[Λ] (Λ ⧸ Ideal.span {(3 : Λ), T 1 + 1}) →
        Q ⧸ (1 : Submodule Λ Q)) :=
  fun h => one_ne_zero_finite (h.injective (a₁ := Ideal.Quotient.mk _ 1) (a₂ := 0) rfl)

/-- The pairing `T a b̄ / δ` of the trefoil module is linear in the first argument but it is not
hermitian. -/
theorem not_isHermitianLinkingForm_T_mul : ¬ IsHermitianLinkingForm
    (cyclicLinear (T 1) trefoil trefoil_ne_zero invert_trefoil) := by
  intro h
  have hv := cyclicLinear_mk (T 1) trefoil trefoil_ne_zero invert_trefoil
  have h1 := h.map_swap (Ideal.Quotient.mk _ 1) (Ideal.Quotient.mk _ 1) _ (hv 1 1)
  rw [hv, cls_eq_iff, map_div₀, conjugation_algebraMap, conjugation_algebraMap, invert_trefoil]
    at h1
  obtain ⟨r, hr⟩ := h1
  simp only [map_one, mul_one, LaurentPolynomial.invert_T] at hr
  rw [div_sub_div_same, eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective Λ Q)).2
    trefoil_ne_zero), ← map_mul, ← map_sub] at hr
  have h7 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 7))
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)) (IsFractionRing.injective Λ Q hr)
  simp [trefoil] at h7
  rw [show (3 - 1 + 5 : ZMod 7) = 0 by decide, mul_zero] at h7
  exact absurd h7 (by decide)

/-- The pairing `(T + T⁻¹) a b̄ / 2` on `Λ / (2)` is not nonsingular. -/
theorem not_isHermitianLinkingForm_not_surjective :
    ¬ IsHermitianLinkingForm
      (cyclicLinear (T 1 + T (-1)) 2 two_ne (map_ofNat invert 2)) := by
  intro h
  have hv := cyclicLinear_mk (T 1 + T (-1)) (2 : Λ) two_ne (map_ofNat invert 2)
  let f : (Λ ⧸ Ideal.span {(2 : Λ)}) →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
      Q ⧸ (1 : Submodule Λ Q) :=
    { toFun := cyclicPairing 1 2 (Ideal.Quotient.mk _ 1)
      map_add' := fun b b' => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b'
        rw [← map_add, cyclicPairing_mk _ _ two_ne (map_ofNat invert 2),
          cyclicPairing_mk _ _ two_ne (map_ofNat invert 2),
          cyclicPairing_mk _ _ two_ne (map_ofNat invert 2), ← Submodule.Quotient.mk_add]
        congr 1
        simp only [map_mul, map_add, map_one]; ring
      map_smul' := fun r b => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [show r • Ideal.Quotient.mk (Ideal.span {(2 : Λ)}) b = Ideal.Quotient.mk _ (r * b)
          from rfl, cyclicPairing_mk _ _ two_ne (map_ofNat invert 2),
          cyclicPairing_mk _ _ two_ne (map_ofNat invert 2), ← Submodule.Quotient.mk_smul]
        congr 1
        rw [Algebra.smul_def]
        simp only [map_mul, map_one, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_ringEquiv]
        ring }
  obtain ⟨a, ha⟩ := h.surjective f
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : cyclicLinear (T 1 + T (-1)) 2 two_ne (map_ofNat invert 2) (Ideal.Quotient.mk _ a)
      (Ideal.Quotient.mk _ 1) =
      cyclicPairing 1 2 (Ideal.Quotient.mk _ 1) (Ideal.Quotient.mk _ 1) := congrFun ha _
  rw [hv, cyclicPairing_mk _ _ two_ne (map_ofNat invert 2), cls_eq_iff] at h1
  obtain ⟨r, hr⟩ := h1
  rw [div_sub_div_same, eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective Λ Q)).2
    two_ne), ← map_mul, ← map_sub] at hr
  simp only [map_one, mul_one] at hr
  have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 2)) 1)
    (IsFractionRing.injective Λ Q hr)
  rw [map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide] at this
  simp at this
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at this
  simp at this

/-- A free module of rank one carries no hermitian linking form. -/
theorem not_isHermitianLinkingForm_free (β : Λ →ₗ[Λ] Λ → Q ⧸ (1 : Submodule Λ Q)) :
    ¬ IsHermitianLinkingForm β := by
  intro h
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (β 1 1)
  obtain ⟨⟨c, ⟨d, hd⟩⟩, hcd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Λ) q
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hz : d • β 1 1 = 0 := by
    rw [← hq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    refine ⟨c, ?_⟩
    rw [← hcd, Algebra.smul_def]
    exact (IsLocalization.mk'_spec' Q c ⟨d, hd⟩).symm
  have hswap : ∀ a b, β a b = 0 → β b a = 0 := fun a b hab => by
    rw [h.map_swap a b 0 (by simpa using hab)]; simp
  have hlin : ∀ r a b : Λ, β (r * a) b = r • β a b := fun r a b =>
    congrFun (β.map_smul r a) b
  have hd1 : ∀ b, β d b = 0 := fun b => by
    apply hswap
    have : β b d = b • β 1 d := by simpa using hlin b 1 d
    rw [this, hswap d 1 (by
      rw [show β d 1 = d • β 1 1 by simpa using hlin d 1 1]; exact hz), smul_zero]
  exact hd0 (h.injective (by rw [map_zero]; exact funext hd1))

/-- The source's modules come back: a finitely generated module with a hermitian linking form is
a torsion module. -/
theorem isTorsion_of_isHermitianLinkingForm {A : Type} [AddCommGroup A] [_root_.Module Λ A]
    [_root_.Module.Finite Λ A] (β : A →ₗ[Λ] A → Q ⧸ (1 : Submodule Λ Q))
    (h : IsHermitianLinkingForm β) : _root_.Module.IsTorsion Λ A := by
  classical
  intro a
  have hswap : ∀ x y, β x y = 0 → β y x = 0 := fun x y hxy => by
    rw [h.map_swap x y 0 (by simpa using hxy)]; simp
  have hq : ∀ v : Q ⧸ (1 : Submodule Λ Q), ∃ d ∈ nonZeroDivisors Λ, d • v = 0 := fun v => by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨⟨c, ⟨d, hd⟩⟩, hcd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Λ) q
    refine ⟨d, hd, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    refine ⟨c, ?_⟩
    rw [← hcd, Algebra.smul_def]
    exact (IsLocalization.mk'_spec' Q c ⟨d, hd⟩).symm
  obtain ⟨S, hS⟩ := (_root_.Module.Finite.fg_top : (⊤ : Submodule Λ A).FG)
  choose d hd hd0 using fun s : A => hq (β a s)
  refine ⟨⟨∏ s ∈ S, d s, Submonoid.prod_mem _ fun s _ => hd s⟩, h.injective ?_⟩
  rw [map_zero]
  funext b
  apply hswap b
  suffices ⊤ ≤ LinearMap.ker ((LinearMap.proj ((∏ s ∈ S, d s) • a)).comp β) from
    this (Submodule.mem_top (x := b))
  rw [← hS, Submodule.span_le]
  intro s hs
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
  apply hswap
  rw [map_smul, Pi.smul_apply, ← Finset.prod_erase_mul S d hs, mul_smul, hd0, smul_zero]

/-- With the hermitian law, nonsingularity in the first argument is nonsingularity in the second:
every linear map to `Q ⧸ Λ` is pairing against exactly one element. -/
theorem existsUnique_pairing_right {A : Type} [AddCommGroup A] [_root_.Module Λ A]
    (β : A →ₗ[Λ] A → Q ⧸ (1 : Submodule Λ Q)) (h : IsHermitianLinkingForm β)
    (f : A →ₗ[Λ] Q ⧸ (1 : Submodule Λ Q)) : ∃! b, ∀ a, β a b = f a := by
  let c : Q →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom] Q :=
    { toFun := conjugation
      map_add' := map_add conjugation
      map_smul' := fun r x => by
        rw [Algebra.smul_def, map_mul, conjugation_algebraMap, Algebra.smul_def]
        rfl }
  let cm : Q ⧸ (1 : Submodule Λ Q) →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
      Q ⧸ (1 : Submodule Λ Q) := Submodule.mapQ 1 1 c fun x hx => by
    rw [Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    exact Submodule.mem_one.2 ⟨invert r, (conjugation_algebraMap r).symm⟩
  have hcm : ∀ a b, β b a = cm (β a b) := fun a b => by
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (β a b)
    rw [← hq, h.map_swap a b q hq.symm]
    rfl
  have hinv : ∀ x, conjugation (conjugation x) = x := by
    have : conjugation.comp conjugation = RingHom.id Q := IsLocalization.ringHom_ext
      (nonZeroDivisors Λ) (RingHom.ext fun r => by
        rw [RingHom.comp_apply, RingHom.comp_apply, conjugation_algebraMap, conjugation_algebraMap,
          LaurentPolynomial.involutive_invert r]
        rfl)
    exact fun x => RingHom.congr_fun this x
  have hcc : ∀ v, cm (cm v) = v := fun v => by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact congrArg Submodule.Quotient.mk (hinv q)
  obtain ⟨b, hb⟩ := h.surjective (cm.comp f)
  refine ⟨b, fun a => ?_, fun b' hb' => h.injective (funext fun a => ?_)⟩
  · rw [hcm b a, congrFun hb a]
    exact hcc (f a)
  · rw [congrFun hb a, hcm a b', hb' a]
    rfl

/-- The trivial module has its one pairing. -/
theorem isHermitianLinkingForm_trivial :
    IsHermitianLinkingForm (0 : PUnit.{1} →ₗ[Λ] PUnit.{1} → Q ⧸ (1 : Submodule Λ Q)) where
  map_swap := fun _ _ q h => by
    rw [LinearMap.zero_apply, Pi.zero_apply, eq_comm, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_one] at h
    obtain ⟨r, rfl⟩ := h
    rw [conjugation_algebraMap, LinearMap.zero_apply, Pi.zero_apply, eq_comm,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    exact ⟨_, rfl⟩
  injective := fun _ _ _ => rfl
  surjective := fun f => ⟨PUnit.unit, funext fun b => by
    rw [show b = 0 from rfl]
    simp only [LinearMap.zero_apply, Pi.zero_apply]
    exact (map_zero f).symm⟩

end Alexander.HermitianLinkingFormSanity

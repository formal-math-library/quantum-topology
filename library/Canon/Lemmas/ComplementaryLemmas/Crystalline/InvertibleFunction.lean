/-
The first crystalline classes of invertible functions.
-/
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Logarithm
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Value

/-!
# The first crystalline class of an invertible function

An invertible function `t` on a scheme over a perfect field of characteristic `p` has a first
crystalline class: the logarithm of the quotient of two liftings of `t` to a thickening with divided
powers. It is additive in `t`, and the Frobenius multiplies it by `p`.

## Main results

All names are in `ComplementaryLemmas.Crystalline`.

* `logCocycle ha`: the cocycle of a family of invertible functions on the thickenings.
* `logClass t`: the class of an invertible function; `frobeniusOne_logClass`.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.Crystalline

open Thickening DividedPowerLog

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {X : Over (Spec (.of k))}

/-- On a thickening some factorial is zero. -/
theorem exists_factorial (T : Thickening p X) : ∃ N : ℕ, (N.factorial : T.sections) = 0 :=
  exists_factorial_eq_zero hp.out.pos T.isNilpotent

/-- The logarithm of a product on a thickening. -/
theorem log_mul_sub_one (T : Thickening p X) {a b : T.sections} (ha : T.proj (a - 1) = 0)
    (hb : T.proj (b - 1) = 0) :
    log T.dpow (a * b - 1) = log T.dpow (a - 1) + log T.dpow (b - 1) := by
  obtain ⟨N, hN⟩ := exists_factorial T
  rw [← log_add_add_mul T.dpow hN ha hb]
  congr 1
  ring

/-- Morphisms of thickenings keep the logarithm. -/
theorem sectionsHom_log {T T' : Thickening p X} (u : T ⟶ T') {a : T.sections}
    (ha : T.proj (a - 1) = 0) :
    sectionsHom u (log T.dpow (a - 1)) = log T'.dpow (sectionsHom u a - 1) := by
  obtain ⟨N, hN⟩ := exists_factorial T
  have h : T.dpow.IsDPMorphism T'.dpow (sectionsHom u) := Hom.isDPMorphism u
  rw [map_log T.dpow hN h ha, map_sub, map_one]

variable (a b : (T : Thickening p X) → T.sectionsˣ)

/-- A family of invertible functions on the thickenings whose reductions are compatible. -/
def IsCompatible : Prop :=
  ∀ ⦃T T' : Thickening p X⦄ (u : T ⟶ T'), T'.proj (sectionsHom u (a T)) = T'.proj (a T')

variable {a b}

/-- The quotient of two liftings reduces to one. -/
theorem IsCompatible.proj_sub_one (ha : IsCompatible a) {T T' : Thickening p X} (u : T ⟶ T') :
    T'.proj (sectionsHom u (a T) * ↑(a T')⁻¹ - 1) = 0 := by
  rw [map_sub, map_mul, ha u, ← map_mul, Units.mul_inv, sub_self]

/-- **The cocycle of a family of invertible functions with compatible reductions**: the logarithm of
the quotient of two liftings. -/
def logCocycle (ha : IsCompatible a) : cocycles p X :=
  ⟨fun T T' u => log T'.dpow (sectionsHom u (a T) * ↑(a T')⁻¹ - 1), fun T T' T'' u v => by
    have h : sectionsHom (u ≫ v) (a T) * ↑(a T'')⁻¹ =
        sectionsHom v (sectionsHom u (a T) * ↑(a T')⁻¹) * (sectionsHom v (a T') * ↑(a T'')⁻¹) := by
      have h1 : sectionsHom v ↑(a T')⁻¹ * sectionsHom v (a T') = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have h2 : sectionsHom (u ≫ v) (a T : T.sections) = sectionsHom v (sectionsHom u (a T)) := rfl
      rw [h2, map_mul]
      linear_combination (-(sectionsHom v (sectionsHom u (a T)) * ↑(a T'')⁻¹)) * h1
    have h3 : T''.proj (sectionsHom v (sectionsHom u (a T) * ↑(a T')⁻¹) - 1) = 0 := by
      have h4 := ha.proj_sub_one u
      rw [map_sub, map_one, sub_eq_zero] at h4 ⊢
      rw [proj_sectionsHom, h4, map_one]
    change log T''.dpow (sectionsHom (u ≫ v) (a T) * ↑(a T'')⁻¹ - 1) = sectionsHom v
      (log T'.dpow (sectionsHom u (a T) * ↑(a T')⁻¹ - 1)) +
        log T''.dpow (sectionsHom v (a T') * ↑(a T'')⁻¹ - 1)
    rw [sectionsHom_log v (ha.proj_sub_one u), h, log_mul_sub_one T'' h3 (ha.proj_sub_one v)]⟩

/-- The product of two compatible families is compatible. -/
theorem IsCompatible.mul (ha : IsCompatible a) (hb : IsCompatible b) :
    IsCompatible fun T => a T * b T := fun T T' u => by
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, ha u, hb u]

/-- The cocycle of a product is the sum of the cocycles. -/
theorem logCocycle_mul (ha : IsCompatible a) (hb : IsCompatible b) :
    logCocycle (ha.mul hb) = logCocycle ha + logCocycle hb := by
  refine Subtype.ext (funext fun T => funext fun T' => funext fun u => ?_)
  change log T'.dpow (sectionsHom u ↑(a T * b T) * ↑(a T' * b T')⁻¹ - 1) =
    log T'.dpow (sectionsHom u (a T) * ↑(a T')⁻¹ - 1) +
      log T'.dpow (sectionsHom u (b T) * ↑(b T')⁻¹ - 1)
  rw [← log_mul_sub_one T' (ha.proj_sub_one u) (hb.proj_sub_one u), Units.val_mul, map_mul, mul_inv,
    Units.val_mul]
  congr 2
  ring

/-- The class of a family depends only on its reductions. -/
theorem mk_logCocycle_eq (ha : IsCompatible a) (hb : IsCompatible b)
    (h : ∀ T : Thickening p X, T.proj (a T) = T.proj (b T)) :
    CohomologyOne.mk p X (logCocycle ha) = CohomologyOne.mk p X (logCocycle hb) := by
  have h1 (T : Thickening p X) : T.proj (a T * ↑(b T)⁻¹ - 1) = 0 := by
    rw [map_sub, map_mul, h, ← map_mul, Units.mul_inv, sub_self]
  refine (Submodule.Quotient.eq _).2 ⟨fun T => log T.dpow (a T * ↑(b T)⁻¹ - 1), ?_⟩
  funext T T' u
  change sectionsHom u (log T.dpow (a T * ↑(b T)⁻¹ - 1)) - log T'.dpow (a T' * ↑(b T')⁻¹ - 1) =
    log T'.dpow (sectionsHom u (a T) * ↑(a T')⁻¹ - 1) -
      log T'.dpow (sectionsHom u (b T) * ↑(b T')⁻¹ - 1)
  have h2 : T'.proj (sectionsHom u (a T * ↑(b T)⁻¹) - 1) = 0 := by
    have h3 := h1 T
    rw [map_sub, map_one, sub_eq_zero] at h3 ⊢
    rw [proj_sectionsHom, h3, map_one]
  rw [sectionsHom_log u (h1 T), sub_eq_sub_iff_add_eq_add,
    ← log_mul_sub_one T' h2 (hb.proj_sub_one u), ← log_mul_sub_one T' (ha.proj_sub_one u) (h1 T')]
  congr 2
  have h4 : sectionsHom u ↑(b T)⁻¹ * sectionsHom u (b T) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul]
  linear_combination (sectionsHom u (a T) * ↑(b T')⁻¹) * h4 -
    (sectionsHom u (a T) * ↑(b T')⁻¹) * (a T').inv_mul

/-- Units lift to a thickening. -/
theorem exists_lift (T : Thickening p X) (v : T.residueˣ) : ∃ a : T.sectionsˣ, T.proj a = v := by
  obtain ⟨d, hd⟩ := surjective_proj T v
  obtain ⟨e, he⟩ := surjective_proj T ↑v⁻¹
  obtain ⟨N, hN⟩ := exists_factorial T
  have h : d * e - 1 ∈ RingHom.ker T.proj := by
    rw [RingHom.mem_ker, map_sub, map_mul, hd, he, Units.mul_inv, map_one, sub_self]
  have h' : IsNilpotent (d * e - 1) := ⟨N, DividedPowerLog.pow_eq_zero T.dpow hN h⟩
  have h'' : IsUnit (d * e) := by
    have h3 := h'.isUnit_add_one
    rwa [sub_add_cancel] at h3
  exact ⟨(isUnit_of_mul_isUnit_left h'').unit, hd⟩

/-- A lifting of an invertible function on `X` to a thickening. -/
def lift (t : Γ(X.left, ⊤)ˣ) (T : Thickening p X) : T.sectionsˣ :=
  (exists_lift T (Units.map (valueHom T).toMonoidHom t)).choose

theorem proj_lift (t : Γ(X.left, ⊤)ˣ) (T : Thickening p X) :
    T.proj (lift t T) = valueHom T t :=
  (exists_lift T (Units.map (valueHom T).toMonoidHom t)).choose_spec

theorem isCompatible_lift (t : Γ(X.left, ⊤)ˣ) : IsCompatible (p := p) (lift t) := fun T T' u => by
  rw [proj_sectionsHom, proj_lift, proj_lift, residueHom_valueHom]

/-- **The first crystalline class of an invertible function**. -/
def logClass : Additive Γ(X.left, ⊤)ˣ →+ CohomologyOne p X :=
  AddMonoidHom.mk' (fun t => CohomologyOne.mk p X (logCocycle (isCompatible_lift t.toMul)))
    fun s t => by
      rw [← map_add, ← logCocycle_mul]
      refine mk_logCocycle_eq _ _ fun T => ?_
      rw [proj_lift, Units.val_mul, map_mul, proj_lift, proj_lift, toMul_add, Units.val_mul,
        map_mul]

/-- The Frobenius of a compatible family. -/
theorem IsCompatible.frobenius (ha : IsCompatible a) :
    IsCompatible (p := p) (X := X) fun T => (a T.frobenius : T.sectionsˣ) :=
  fun _ _ u => ha (frobeniusMap u)

/-- **The Frobenius multiplies the class of an invertible function by `p`**. -/
theorem frobeniusOne_logClass (t : Additive Γ(X.left, ⊤)ˣ) :
    frobeniusOne p X (logClass t) = p • logClass t := by
  rw [← map_nsmul]
  change CohomologyOne.mk p X (logCocycle (isCompatible_lift t.toMul).frobenius) =
    CohomologyOne.mk p X (logCocycle (isCompatible_lift (p • t).toMul))
  refine mk_logCocycle_eq _ _ fun T => ?_
  rw [proj_lift, toMul_nsmul, Units.val_pow_eq_pow_val, map_pow, ← valueHom_frobenius]
  exact proj_lift t.toMul T.frobenius

end ComplementaryLemmas.Crystalline

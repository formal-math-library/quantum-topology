import Canon.Lemmas.FurtherTheory.StolzTeichner.ComplexFunctions
import Mathlib.RingTheory.Derivation.Lie

/-!
# Wirtinger derivations of smooth functions

The complex valued smooth functions on an open set `V` of `ℝ^p` form a star algebra over `ℂ`. A
derivation of it is fixed by its values on the coordinates, so the partial derivatives are a basis
of the derivations. For `p = n + n` the fields `∂/∂zⱼ` and `∂/∂z̄ⱼ` are another basis, dual to the
functions `zⱼ` and `z̄ⱼ`. These are the holomorphic coordinates of an open set of `ℂ^n`.

## Main definitions

* `ComplementaryLemmas.Wirtinger.smoothStar V`: the star algebra of smooth functions.
* `ComplementaryLemmas.Wirtinger.partialDerivation i`: the partial derivatives.
* `ComplementaryLemmas.Wirtinger.complexCoordinate`, `ComplementaryLemmas.Wirtinger.field`: the functions
  `zⱼ`, `z̄ⱼ` and the fields `∂/∂zⱼ`, `∂/∂z̄ⱼ`.

## Main results

* `ComplementaryLemmas.Wirtinger.derivation_ext`: the values on the coordinates fix a derivation.
* `ComplementaryLemmas.Wirtinger.field_complexCoordinate`: the two families are dual.
* `ComplementaryLemmas.Wirtinger.basis`: the fields `∂/∂zⱼ`, `∂/∂z̄ⱼ` are a basis of the derivations.
* `ComplementaryLemmas.Wirtinger.exists_forall_apply_eq`: star algebra maps to `ℂ` are values at points.
* `ComplementaryLemmas.Wirtinger.starAlgHom_ext`: the functions `zⱼ` tell the points apart.
-/

open TopologicalSpace FurtherTheory
open scoped Manifold ContDiff ComplexOrder

noncomputable section

namespace ComplementaryLemmas.Wirtinger

variable {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

variable (V) in
/-- The complex valued smooth functions on an open set of `ℝ^p`, with complex conjugation. -/
def smoothStar : StarSubalgebra ℂ (V → ℂ) where
  __ := smoothFunctions V
  star_mem' hf := Complex.conjCLE.contDiff.contMDiff.comp hf

/-- The coordinates as elements of the star algebra. -/
def realCoordinate (i : Fin p) : smoothStar V :=
  ⟨(coordinate i : smoothFunctions V), (coordinate i).2⟩

/-- The partial derivatives as derivations of the star algebra. -/
def partialDerivation (i : Fin p) : Derivation ℂ (smoothStar V) (smoothStar V) :=
  Derivation.mk'
    { toFun := fun f => ⟨partialDeriv i ⟨f.1, f.2⟩, (partialDeriv i ⟨f.1, f.2⟩).2⟩
      map_add' := fun f g => Subtype.ext <| congrArg Subtype.val <|
        (partialDeriv (V := V) i).map_add ⟨f.1, f.2⟩ ⟨g.1, g.2⟩
      map_smul' := fun c f => Subtype.ext <| congrArg Subtype.val <|
        (partialDeriv (V := V) i).map_smul c ⟨f.1, f.2⟩ }
    fun f g => Subtype.ext <| (congrArg Subtype.val <|
      partialDeriv_mul (V := V) i ⟨f.1, f.2⟩ ⟨g.1, g.2⟩).trans <|
        (add_comm _ _).trans (congrArg _ (mul_comm _ _))

/-- The partial derivatives are dual to the coordinates. -/
theorem partialDerivation_realCoordinate (i j : Fin p) :
    partialDerivation i (realCoordinate j : smoothStar V) = if i = j then 1 else 0 := by
  refine Subtype.ext ((congrArg Subtype.val (partialDeriv_coordinate (V := V) i j)).trans ?_)
  split_ifs <;> rfl

/-- A derivation of the smooth functions that is zero on the coordinates is zero. -/
theorem derivation_eq_zero {D : Derivation ℂ (smoothStar V) (smoothStar V)}
    (h : ∀ i, D (realCoordinate i) = 0) : D = 0 := by
  refine Derivation.ext fun f => Subtype.ext (funext fun c => ?_)
  obtain ⟨g, hg⟩ := exists_eq_add_sum (V := V) ⟨f.1, f.2⟩ c
  have hf : f = algebraMap ℂ _ (f.1 c) +
      ∑ i, (realCoordinate i - algebraMap ℂ _ ((c.1 i : ℝ) : ℂ)) * ⟨g i, (g i).2⟩ := by
    refine Subtype.ext ((congrArg Subtype.val hg).trans ?_)
    refine (map_add (smoothFunctions V).val _ _).trans
      (Eq.trans ?_ (map_add (smoothStar V).subtype _ _).symm)
    rw [map_sum, map_sum]
    rfl
  rw [hf, map_add, Derivation.map_algebraMap, zero_add, map_sum]
  change (smoothStar V).subtype _ c = 0
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Derivation.leibniz, map_sub, h, Derivation.map_algebraMap, sub_zero, smul_zero, add_zero,
    smul_eq_mul, map_mul, map_sub, Pi.mul_apply, Pi.sub_apply]
  exact mul_eq_zero_of_left (sub_self _) _

/-- The values on the coordinates fix a derivation. -/
theorem derivation_ext {D D' : Derivation ℂ (smoothStar V) (smoothStar V)}
    (h : ∀ i, D (realCoordinate i) = D' (realCoordinate i)) : D = D' :=
  sub_eq_zero.1 (derivation_eq_zero fun i => sub_eq_zero.2 (h i))

/-- Partial derivatives commute with complex conjugation. -/
theorem partialDerivation_star (i : Fin p) (f : smoothStar V) :
    partialDerivation i (star f) = star (partialDerivation i f) := by
  let D : Derivation ℂ (smoothStar V) (smoothStar V) := Derivation.mk'
    { toFun := fun f => star (partialDerivation i (star f))
      map_add' := fun f g => by simp only [star_add, map_add]
      map_smul' := fun c f => by
        rw [star_smul, Derivation.map_smul, star_smul, star_star, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, star_mul', Derivation.leibniz, star_add,
        smul_eq_mul, star_star]
  have hD : D = partialDerivation i := derivation_ext fun j => by
    have h : star (realCoordinate j : smoothStar V) = realCoordinate j :=
      Subtype.ext (funext fun x => Complex.conj_ofReal _)
    change star (partialDerivation i (star (realCoordinate j))) = _
    rw [h, partialDerivation_realCoordinate]
    split_ifs <;> simp
  have := DFunLike.congr_fun hD f
  exact (star_star _).symm.trans (congrArg star this)

/-- A smooth function without zeros is invertible. -/
theorem isUnit_of_forall_ne_zero {f : smoothStar V} (hf : ∀ x, f.1 x ≠ 0) : IsUnit f :=
  .of_mul_eq_one ⟨fun x => (f.1 x)⁻¹, fun x => (contDiffAt_inv ℝ (hf x)).contMDiffAt.comp x (f.2 x)⟩
    (Subtype.ext (funext fun x => mul_inv_cancel₀ (hf x)))

/-- A star algebra map from the smooth functions on `V` to `ℂ` is the value at a point of `V`. -/
theorem exists_forall_apply_eq (φ : smoothStar V →⋆ₐ[ℂ] ℂ) : ∃ x : V, ∀ f, φ f = f.1 x := by
  -- a function on which `φ` vanishes has a zero
  have hzero (f : smoothStar V) (hf : φ f = 0) : ∃ x, f.1 x = 0 := by
    by_contra! h
    exact ((isUnit_of_forall_ne_zero h).map φ).ne_zero hf
  -- the points where `f` and the coordinates have the values that `φ` gives
  have key (f : smoothStar V) : ∃ x : V, (∀ i, φ (realCoordinate i) = ((x.1 i : ℝ) : ℂ)) ∧
      φ f = f.1 x := by
    let g : Option (Fin p) → smoothStar V := fun i => i.elim f realCoordinate
    let d (i : Option (Fin p)) : smoothStar V := g i - algebraMap ℂ _ (φ (g i))
    obtain ⟨x, hx⟩ := hzero (∑ i, star (d i) * d i) (by
      simp only [d, map_sum, map_mul, map_sub, AlgHomClass.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self, mul_zero, Finset.sum_const_zero])
    have hx' : ∑ i, star ((d i).1 x) * (d i).1 x = 0 := by
      refine Eq.trans ?_ ((congrFun (map_sum (smoothStar V).subtype (fun i => star (d i) * d i)
        Finset.univ) x).symm.trans hx)
      rw [Finset.sum_apply]
      rfl
    have hd (i : Option (Fin p)) : φ (g i) = (g i).1 x := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => star_mul_self_nonneg ((d i).1 x)).1 hx' i
        (Finset.mem_univ i)
      exact (sub_eq_zero.1 ((CStarRing.star_mul_self_eq_zero_iff _).1 this)).symm
    exact ⟨x, fun i => hd (some i), hd none⟩
  obtain ⟨x, hx, -⟩ := key 0
  refine ⟨x, fun f => ?_⟩
  obtain ⟨y, hy, hf⟩ := key f
  have : y = x := Subtype.ext (by
    ext i
    exact Complex.ofReal_injective ((hy i).symm.trans (hx i)))
  exact this ▸ hf

section Complex

variable {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin (n + n)))}

/-- The functions `zⱼ = xⱼ + i yⱼ` and `z̄ⱼ = xⱼ - i yⱼ` on an open set of `ℂ^n`, the coordinates
of a point being `x₁, …, xₙ, y₁, …, yₙ`. -/
def complexCoordinate : Fin n ⊕ Fin n → smoothStar U :=
  Sum.elim (fun j => realCoordinate (j.castAdd n) + Complex.I • realCoordinate (j.natAdd n))
    fun j => realCoordinate (j.castAdd n) - Complex.I • realCoordinate (j.natAdd n)

/-- The fields `∂/∂zⱼ = (∂/∂xⱼ - i ∂/∂yⱼ) / 2` and `∂/∂z̄ⱼ = (∂/∂xⱼ + i ∂/∂yⱼ) / 2` on an open set
of `ℂ^n`. -/
def field : Fin n ⊕ Fin n → Derivation ℂ (smoothStar U) (smoothStar U) :=
  Sum.elim
    (fun j => (2⁻¹ : ℂ) • (partialDerivation (j.castAdd n) -
      Complex.I • partialDerivation (j.natAdd n)))
    fun j => (2⁻¹ : ℂ) • (partialDerivation (j.castAdd n) +
      Complex.I • partialDerivation (j.natAdd n))

/-- The fields are dual to the functions. -/
theorem field_complexCoordinate (a b : Fin n ⊕ Fin n) :
    field a (complexCoordinate b : smoothStar U) = if a = b then 1 else 0 := by
  have hxy (i j : Fin n) : i.castAdd n ≠ j.natAdd n := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have h₁ (i j : Fin n) : partialDerivation (i.castAdd n)
      (realCoordinate (j.castAdd n) : smoothStar U) = if i = j then 1 else 0 := by
    simp only [partialDerivation_realCoordinate, Fin.castAdd_inj]
  have h₂ (i j : Fin n) : partialDerivation (i.castAdd n)
      (realCoordinate (j.natAdd n) : smoothStar U) = 0 := by
    rw [partialDerivation_realCoordinate, if_neg (hxy i j)]
  have h₃ (i j : Fin n) : partialDerivation (i.natAdd n)
      (realCoordinate (j.castAdd n) : smoothStar U) = 0 := by
    rw [partialDerivation_realCoordinate, if_neg (hxy j i).symm]
  have h₄ (i j : Fin n) : partialDerivation (i.natAdd n)
      (realCoordinate (j.natAdd n) : smoothStar U) = if i = j then 1 else 0 := by
    simp only [partialDerivation_realCoordinate, Fin.natAdd_inj]
  rcases a with i | i <;> rcases b with j | j <;> by_cases hij : i = j <;>
    simp only [field, complexCoordinate, Sum.elim_inl, Sum.elim_inr, Derivation.smul_apply,
      Derivation.add_apply, Derivation.sub_apply, map_add, map_sub, Derivation.map_smul, h₁, h₂,
      h₃, h₄, hij, if_true, if_false, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, smul_zero,
      sub_zero, zero_sub, add_zero, zero_add, smul_smul, sub_self]
  · match_scalars
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
  · match_scalars
    linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  · match_scalars
    linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  · match_scalars
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I

/-- A derivation that is zero on the functions `zⱼ` and `z̄ⱼ` is zero. -/
theorem derivation_eq_zero_of_complexCoordinate {D : Derivation ℂ (smoothStar U) (smoothStar U)}
    (h : ∀ a, D (complexCoordinate a) = 0) : D = 0 := by
  have hx (j : Fin n) : D (realCoordinate (j.castAdd n)) = 0 := by
    have := congrArg₂ (· + ·) (h (.inl j)) (h (.inr j))
    simp only [complexCoordinate, Sum.elim_inl, Sum.elim_inr, map_add, map_sub,
      add_add_sub_cancel, add_zero, ← two_smul ℂ (D _)] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hy (j : Fin n) : D (realCoordinate (j.natAdd n)) = 0 := by
    have := h (.inl j)
    rw [complexCoordinate, Sum.elim_inl, map_add, hx, zero_add, Derivation.map_smul] at this
    exact (smul_eq_zero.1 this).resolve_left Complex.I_ne_zero
  exact derivation_eq_zero fun i => Fin.addCases hx hy i

/-- The fields commute. -/
theorem field_comm (a b : Fin n ⊕ Fin n) : ⁅field (U := U) a, field (U := U) b⁆ = 0 :=
  derivation_eq_zero_of_complexCoordinate fun c => by
    rw [Derivation.commutator_apply, field_complexCoordinate, field_complexCoordinate]
    split_ifs <;> simp

/-- The value of a derivation on one of the functions `zⱼ` and `z̄ⱼ`. -/
def component (a : Fin n ⊕ Fin n) :
    Derivation ℂ (smoothStar U) (smoothStar U) →ₗ[smoothStar U] smoothStar U where
  toFun D := D (complexCoordinate a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of a combination of the fields on the functions are its coefficients. -/
theorem component_sum (g : Fin n ⊕ Fin n → smoothStar U) (a : Fin n ⊕ Fin n) :
    component a (∑ b, g b • field b) = g a := by
  have h (b : Fin n ⊕ Fin n) : component a (g b • field b) = if b = a then g b else 0 := by
    rw [map_smul, smul_eq_mul]
    refine (congrArg (g b * ·) (field_complexCoordinate b a)).trans ?_
    rw [mul_ite, mul_one, mul_zero]
  rw [map_sum, Finset.sum_congr rfl fun b _ => h b, Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]

/-- A derivation is the combination of the fields with its values on the functions as
coefficients. -/
theorem sum_component_smul_field (D : Derivation ℂ (smoothStar U) (smoothStar U)) :
    ∑ a, component a D • field a = D :=
  sub_eq_zero.1 <| derivation_eq_zero_of_complexCoordinate fun a =>
    sub_eq_zero.2 (component_sum (fun a => component a D) a)

variable (U) in
/-- The fields `∂/∂zⱼ` and `∂/∂z̄ⱼ` are a basis of the derivations. -/
def basis :
    Module.Basis (Fin n ⊕ Fin n) (smoothStar U) (Derivation ℂ (smoothStar U) (smoothStar U)) :=
  .ofEquivFun
    { toFun := fun D a => component a D
      invFun := fun g => ∑ a, g a • field a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := sum_component_smul_field
      right_inv := fun g => funext (component_sum g) }

/-- The members of the basis are the fields. -/
theorem basis_apply (a : Fin n ⊕ Fin n) : basis U a = field a := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  change ∑ b, (Pi.single a (1 : smoothStar U) : _ → smoothStar U) b • field b = field a
  rw [Finset.sum_eq_single a, Pi.single_eq_same, one_smul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- Complex conjugation exchanges `∂/∂zⱼ` and `∂/∂z̄ⱼ`. -/
theorem field_swap_star (a : Fin n ⊕ Fin n) (f : smoothStar U) :
    field a.swap (star f) = star (field a f) := by
  rcases a with i | i
  · simp [field, partialDerivation_star, star_smul]
  · simp [field, partialDerivation_star, star_smul, sub_eq_add_neg]

/-- The functions `zⱼ` tell the points apart: two star algebra maps to `ℂ` that agree on them are
equal. -/
theorem starAlgHom_ext {φ ψ : smoothStar U →⋆ₐ[ℂ] ℂ}
    (h : ∀ j, φ (complexCoordinate (.inl j)) = ψ (complexCoordinate (.inl j))) : φ = ψ := by
  obtain ⟨x, hx⟩ := exists_forall_apply_eq φ
  obtain ⟨y, hy⟩ := exists_forall_apply_eq ψ
  have hxy : x = y := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have hz (j : Fin n) : ((x.1 (j.castAdd n) : ℝ) : ℂ) + Complex.I * ((x.1 (j.natAdd n) : ℝ) : ℂ) =
        ((y.1 (j.castAdd n) : ℝ) : ℂ) + Complex.I * ((y.1 (j.natAdd n) : ℝ) : ℂ) :=
      (hx _).symm.trans ((h j).trans (hy _))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using congrArg Complex.re (hz j)
    · simpa using congrArg Complex.im (hz j)
  exact StarAlgHom.ext fun f => (hx f).trans (hxy ▸ (hy f).symm)

end Complex

end ComplementaryLemmas.Wirtinger

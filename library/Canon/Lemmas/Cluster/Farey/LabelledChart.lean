/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.SubtractionFree
import Canon.Lemmas.Cluster.Farey.Variable
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The chart of a triangulation with labelled edges

A triangulation whose inner edges are labelled gives a chart in the rational functions in a
variable and a coefficient for each label: the edges on the boundary, glued to themselves, carry
the variable and the coefficient one.  A family algebraically independent over the group ring of
a coefficient semifield, with a family in the semifield, evaluates this chart: it gives the
variables to the one family and the coefficients to the other.

## Main definitions

* `Cluster.Farey.Chart.ofEdges`: the chart of a triangulation with labelled edges.
* `Cluster.Farey.Chart.Evaluation.ofCluster`: its evaluation at a cluster with coefficients.

## Main results

* `Cluster.Farey.Chart.Evaluation.value_eq_of_normalized_eq`: elements with equal normalised
  values have equal values at the point of ones.
-/

namespace Cluster.Farey

open MvPolynomial ClusterAlgebra

variable {D ι : Type*}

/-- The generators of the monomials: the coefficient indeterminates and their inverses. -/
def monomialGenerators (ι : Type*) : Set (RationalFunctions (ι ⊕ ι)) :=
  Set.range (fun i => sfX (Sum.inr i)) ∪ Set.range fun i => (sfX (Sum.inr i))⁻¹

/-- The monomials in the coefficient indeterminates. -/
noncomputable def monomials (ι : Type*) : Submonoid (RationalFunctions (ι ⊕ ι)) :=
  Submonoid.closure (monomialGenerators ι)

/-- The inverse of a monomial is a monomial. -/
theorem inv_mem_monomials {m : RationalFunctions (ι ⊕ ι)} (hm : m ∈ monomials ι) :
    m⁻¹ ∈ monomials ι := by
  induction hm using Submonoid.closure_induction with
  | mem m hm =>
    rcases hm with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Submonoid.subset_closure (Or.inr ⟨i, rfl⟩)
    · exact Submonoid.subset_closure (Or.inl ⟨i, (inv_inv _).symm⟩)
  | one => simp [(monomials ι).one_mem]
  | mul a b _ _ ha hb => rw [mul_inv]; exact (monomials ι).mul_mem ha hb

/-- A monomial is subtraction-free of value one. -/
theorem monomials_mem {m : RationalFunctions (ι ⊕ ι)} (hm : m ∈ monomials ι) :
    m ∈ subtractionFree (ι ⊕ ι) ∧ (subtractionFree (ι ⊕ ι)).value m = 1 := by
  induction hm using Submonoid.closure_induction with
  | mem m hm =>
    rcases hm with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact sfX_mem _
    · refine ⟨(subtractionFree _).inv_mem (sfX_mem _).1, ?_⟩
      have := (subtractionFree (ι ⊕ ι)).value_div_eq_one (subtractionFree _).one_mem
        (sfX_mem (Sum.inr i)).1 (subtractionFree _).value_one (sfX_mem _).2
      rwa [one_div] at this
  | one => exact ⟨(subtractionFree _).one_mem, (subtractionFree _).value_one⟩
  | mul a b _ _ ha hb =>
    exact ⟨(subtractionFree _).mul_mem ha.1 hb.1,
      by rw [(subtractionFree _).value_mul ha.1 hb.1, ha.2, hb.2, mul_one]⟩

namespace Chart

variable (rot glue : D → D) (h₃ : ∀ d, rot (rot (rot d)) = d) (h₂ : ∀ d, glue (glue d) = d)
  (edge : D → Option ι) (he : ∀ d, edge (glue d) = edge d)

/-- The chart of a triangulation whose darts are labelled by their inner edges, `none` on the
boundary, in the rational functions in a variable and a coefficient for each label. -/
noncomputable def ofEdges : Chart D (RationalFunctions (ι ⊕ ι)) where
  rot := rot
  glue := glue
  x d := (edge d).elim 1 fun i => sfX (Sum.inl i)
  y d := (edge d).elim 1 fun i => sfX (Sum.inr i)
  pos := subtractionFree (ι ⊕ ι)
  mono := monomials ι
  rot_rot_rot := h₃
  glue_glue := h₂
  x_glue d := by rw [he]
  y_glue d := by rw [he]
  x_mem d := by
    cases edge d
    · exact (subtractionFree _).one_mem
    · exact (sfX_mem _).1
  y_mem d := by
    cases edge d with
    | none => exact (monomials ι).one_mem
    | some i => exact Submonoid.subset_closure (Or.inl ⟨i, rfl⟩)
  mono_le hm := (monomials_mem hm).1
  mono_inv hm := inv_mem_monomials hm
  value_x d := by
    cases edge d
    · exact (subtractionFree _).value_one
    · exact (sfX_mem _).2
  value_mono hm := (monomials_mem hm).2

namespace Evaluation

variable {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  (x : ι → F) (y : ι → P)

/-- The polynomials over the group ring of a polynomial in variables and coefficients: the
coefficients take their values in the semifield. -/
noncomputable def clusterHom :
    MvPolynomial (ι ⊕ ι) ℕ →+* MvPolynomial ι (MonoidAlgebra ℤ P) :=
  eval₂Hom (Nat.castRingHom _)
    (Sum.elim (fun i => X i) fun i => C (MonoidAlgebra.of ℤ P (y i)))

/-- The value at the point where the variables and the coefficients are one. -/
noncomputable def augmentation : MvPolynomial ι (MonoidAlgebra ℤ P) →+* ℤ :=
  eval₂Hom (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)).toRingHom fun _ => 1

/-- The augmentation sends the images of all indeterminates to one. -/
theorem augmentation_elim (s : ι ⊕ ι) :
    augmentation (Sum.elim (fun i => X i) (fun i => C (MonoidAlgebra.of ℤ P (y i))) s) = 1 := by
  cases s <;> simp [augmentation]

/-- The augmentation after the substitution is the value at the point of ones. -/
theorem cast_augmentation_clusterHom (p : MvPolynomial (ι ⊕ ι) ℕ) :
    ((augmentation (clusterHom y p) : ℤ) : ℚ) = onesHom p := by
  have : ((Int.castRingHom ℚ).comp augmentation).comp (clusterHom y) = onesHom := by
    refine MvPolynomial.ringHom_ext (fun n => by simp [onesHom, clusterHom, augmentation])
      fun s => ?_
    simp only [RingHom.comp_apply, clusterHom, onesHom, eval₂Hom_X', augmentation_elim, map_one]
  exact RingHom.congr_fun this p

/-- The value in the field of a polynomial in variables and coefficients. -/
noncomputable def clusterValueHom : MvPolynomial (ι ⊕ ι) ℕ →+* F :=
  (aeval x).toRingHom.comp (clusterHom y)

variable {x}

/-- A nonzero polynomial with natural coefficients has a nonzero value at a cluster. -/
theorem isUnit_clusterValueHom (hx : AlgebraicIndependent (MonoidAlgebra ℤ P) x)
    (p : MvPolynomial (ι ⊕ ι) ℕ) (hp : p ≠ 0) : IsUnit (clusterValueHom x y p) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  exact eval₂Hom_natPoly_ne_zero _ _ (augmentation_elim y) hp
    (hx (h.trans (map_zero (aeval x)).symm))

/-- The value in the semifield of a polynomial in variables and coefficients: variables go to
one. -/
def semifieldPoint : ι ⊕ ι → P :=
  Sum.elim (fun _ => 1) y

/-- The semifield value of one. -/
theorem semifieldValue_one {σ : Type*} (g : σ → P) :
    semifieldValue g (1 : RationalFunctions σ) = 1 := by
  rw [semifieldValue, sfEval_one fun _ hp => isUnit_semifieldHom g hp]
  rfl

/-- The value in the field agrees with that in the semifield on monomials. -/
theorem sfEval_clusterValueHom_monomial (hx : AlgebraicIndependent (MonoidAlgebra ℤ P) x)
    {m : RationalFunctions (ι ⊕ ι)} (hm : m ∈ monomials ι) :
    sfEval (clusterValueHom x y) m =
      (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom.comp (MonoidAlgebra.of ℤ P)
        (semifieldValue (semifieldPoint y) m) := by
  have hθ := isUnit_clusterValueHom y hx
  set c := (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom.comp (MonoidAlgebra.of ℤ P) with hc
  induction hm using Submonoid.closure_induction with
  | mem m hm =>
    have hgen : ∀ i, sfEval (clusterValueHom x y) (sfX (Sum.inr i)) =
        c (semifieldValue (semifieldPoint y) (sfX (Sum.inr i))) := fun i => by
      rw [sfEval_sfX hθ, semifieldValue_sfX]
      simp [clusterValueHom, clusterHom, semifieldPoint, hc]
    rcases hm with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hgen i
    · have hX := (sfX_mem (Sum.inr i : ι ⊕ ι)).1
      have hX' := (subtractionFree (ι ⊕ ι)).inv_mem hX
      have h0 : sfX (Sum.inr i : ι ⊕ ι) ≠ 0 := IsSubtractionFree.ne_zero hX
      refine mul_left_cancel₀ (isUnit_sfEval hθ hX).ne_zero ?_
      rw [← sfEval_mul hθ hX hX', mul_inv_cancel₀ h0, sfEval_one hθ, hgen, ← map_mul,
        ← semifieldValue_mul _ hX hX', mul_inv_cancel₀ h0, semifieldValue_one, map_one]
  | one => rw [sfEval_one hθ, semifieldValue_one, map_one]
  | mul a b ha' hb' ha hb =>
    rw [sfEval_mul hθ (monomials_mem ha').1 (monomials_mem hb').1, ha, hb,
      semifieldValue_mul _ (monomials_mem ha').1 (monomials_mem hb').1, map_mul]

/-- The evaluation of the chart of a triangulation with labelled edges at a cluster with
coefficients. -/
noncomputable def ofCluster (hx : AlgebraicIndependent (MonoidAlgebra ℤ P) x) :
    (ofEdges rot glue h₃ h₂ edge he).Evaluation P F where
  coeff := (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom.comp (MonoidAlgebra.of ℤ P)
  toP := semifieldValue (semifieldPoint y)
  toF := sfEval (clusterValueHom x y)
  toP_add ha hb := semifieldValue_add _ ha hb
  toP_mul ha hb := semifieldValue_mul _ ha hb
  toF_add ha hb := sfEval_add (isUnit_clusterValueHom y hx) ha hb
  toF_mul ha hb := sfEval_mul (isUnit_clusterValueHom y hx) ha hb
  toF_ne_zero ha := (isUnit_sfEval (isUnit_clusterValueHom y hx) ha).ne_zero
  toF_mono hm := sfEval_clusterValueHom_monomial y hx hm
  toP_x d := by
    show semifieldValue _ ((edge d).elim 1 fun i => sfX (Sum.inl i)) = 1
    cases edge d
    · exact semifieldValue_one _
    · exact semifieldValue_sfX _ _

variable (hx : AlgebraicIndependent (MonoidAlgebra ℤ P) x)

/-- The value in the semifield of the coefficient of a dart. -/
theorem toP_y_ofCluster (d : D) :
    (ofCluster rot glue h₃ h₂ edge he y hx).toP ((ofEdges rot glue h₃ h₂ edge he).y d) =
      (edge d).elim 1 y := by
  show semifieldValue _ ((edge d).elim 1 fun i => sfX (Sum.inr i)) = _
  cases edge d
  · exact semifieldValue_one _
  · exact semifieldValue_sfX _ _

/-- The normalised value of the variable of an inner edge is the cluster variable. -/
theorem normalized_x_ofCluster {d : D} {i : ι} (hd : edge d = some i) :
    (ofCluster rot glue h₃ h₂ edge he y hx).normalized ((ofEdges rot glue h₃ h₂ edge he).x d) =
      x i := by
  have hP := (ofCluster rot glue h₃ h₂ edge he y hx).toP_x d
  rw [Evaluation.normalized, hP, map_one, div_one]
  show sfEval _ ((edge d).elim 1 fun i => sfX (Sum.inl i)) = _
  rw [hd, Option.elim_some, sfEval_sfX (isUnit_clusterValueHom y hx)]
  simp [clusterValueHom, clusterHom]

/-- The normalised value of the variable of a boundary edge is one. -/
theorem normalized_x_ofCluster_of_none {d : D} (hd : edge d = none) :
    (ofCluster rot glue h₃ h₂ edge he y hx).normalized ((ofEdges rot glue h₃ h₂ edge he).x d) =
      1 := by
  have hP := (ofCluster rot glue h₃ h₂ edge he y hx).toP_x d
  rw [Evaluation.normalized, hP, map_one, div_one]
  show sfEval _ ((edge d).elim 1 fun i => sfX (Sum.inl i)) = _
  rw [hd, Option.elim_none, sfEval_one (isUnit_clusterValueHom y hx)]

/-- Elements with equal normalised values have equal values at the point of ones. -/
theorem value_eq_of_normalized_eq {a b : RationalFunctions (ι ⊕ ι)}
    (ha : a ∈ subtractionFree (ι ⊕ ι)) (hb : b ∈ subtractionFree (ι ⊕ ι))
    (h : (ofCluster rot glue h₃ h₂ edge he y hx).normalized a =
      (ofCluster rot glue h₃ h₂ edge he y hx).normalized b) :
    (subtractionFree (ι ⊕ ι)).value a = (subtractionFree (ι ⊕ ι)).value b := by
  obtain ⟨p, q, hp, hq, hpq⟩ := ha
  obtain ⟨r, s, hr, hs, hrs⟩ := hb
  have hθ := isUnit_clusterValueHom y hx
  have hones : ∀ p : MvPolynomial (ι ⊕ ι) ℕ, p ≠ 0 → IsUnit (onesHom p) := fun _ h =>
    isUnit_iff_ne_zero.2 (onesHom_pos h).ne'
  change sfEval (clusterValueHom x y) a / _ = sfEval (clusterValueHom x y) b / _ at h
  change sfEval onesHom a = sfEval onesHom b
  set ca := semifieldValue (semifieldPoint y) a
  set cb := semifieldValue (semifieldPoint y) b
  rw [sfEval_eq hθ hp hq hpq, sfEval_eq hθ hr hs hrs, Ring.inverse_eq_inv, Ring.inverse_eq_inv] at h
  rw [sfEval_eq hones hp hq hpq, sfEval_eq hones hr hs hrs, Ring.inverse_eq_inv,
    Ring.inverse_eq_inv]
  have hca : ∀ c : P, ((ofCluster rot glue h₃ h₂ edge he y hx).coeff c : F) =
      aeval x (C (MonoidAlgebra.of ℤ P c) : MvPolynomial ι (MonoidAlgebra ℤ P)) := fun c => by
    simp [ofCluster]
  have hq0 := (hθ q hq).ne_zero
  have hs0 := (hθ s hs).ne_zero
  have h1 := (ofCluster rot glue h₃ h₂ edge he y hx).coeff_ne_zero ca
  have h2 := (ofCluster rot glue h₃ h₂ edge he y hx).coeff_ne_zero cb
  change _ / ((ofCluster rot glue h₃ h₂ edge he y hx).coeff ca) =
    _ / ((ofCluster rot glue h₃ h₂ edge he y hx).coeff cb) at h
  field_simp at h
  simp only [hca, clusterValueHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, ← map_mul] at h
  have key := congrArg (fun t => ((augmentation t : ℤ) : ℚ)) (hx h)
  simp only [map_mul, Int.cast_mul, cast_augmentation_clusterHom] at key
  simp [augmentation] at key
  have e1 := (onesHom_pos hq).ne'
  have e2 := (onesHom_pos hs).ne'
  field_simp
  linear_combination key

end Evaluation

end Chart

end Cluster.Farey

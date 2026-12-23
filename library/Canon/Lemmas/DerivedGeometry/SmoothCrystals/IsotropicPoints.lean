import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.RingTheory.Derivation.Extension
import Canon.Lemmas.RingTheory.Derivation.PoissonBracket

/-!
# Isotropic points of the cotangent bundle

Polynomials over an algebra with coordinates are the functions on its cotangent bundle.  If the
canonical one-form vanishes at a point with values in a field, then the derivations of the field are
combinations of Hamiltonian vector fields of functions that vanish at the point.

## Main result

* `DerivedGeometry.CoordinateSystem.comp_mem_span_poissonBracket`
-/

noncomputable section

open MvPolynomial

namespace DerivedGeometry.CoordinateSystem

variable {k R F : Type*} [Field k] [CommRing R] [Algebra k R] [Field F] [CharZero F]
  [Algebra k F] {n : ℕ} (c : CoordinateSystem k R (Fin n))

/-- **Isotropic points of the cotangent bundle.** If the canonical form vanishes at a point with
values in a field, then the derivations of the field are combinations of Hamiltonian fields of
functions that vanish at the point. -/
theorem comp_mem_span_poissonBracket (φ : MvPolynomial (Fin n) R →ₐ[k] F)
    (h : ∀ D : Derivation k F F, ∑ i, φ (X i) * D (φ (C (c.coord i))) = 0)
    (D : Derivation k F F) : (D : F → F) ∘ φ ∈
      Submodule.span F {v : MvPolynomial (Fin n) R → F |
        ∃ s ∈ RingHom.ker φ, v = φ ∘ poissonBracket c.deriv s} := by
  classical
  let : Algebra (MvPolynomial (Fin n) R) F := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) R) F :=
    .of_algebraMap_eq fun a => (φ.commutes a).symm
  let : Algebra R F := (φ.toRingHom.comp C).toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin n) R) F := .of_algebraMap_eq fun a => rfl
  have : IsScalarTower k R F := .of_algebraMap_eq fun a => (φ.commutes a).symm
  let L := Algebra.linearMap (MvPolynomial (Fin n) R) F
  have ext {u v : Derivation k (MvPolynomial (Fin n) R) F}
      (h1 : ∀ i, u (C (c.coord i)) = v (C (c.coord i))) (h2 : ∀ i, u (X i) = v (X i)) : u = v := by
    have h3 : u.compAlgebraMap R = v.compAlgebraMap R := c.derivation_ext h1
    ext p
    induction p using MvPolynomial.induction_on with
    | C r => exact Derivation.congr_fun h3 r
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [Derivation.leibniz, Derivation.leibniz, hp, h2]
  let dx (i : Fin n) := L.compDer (coeffDerivation (σ := Fin n) (c.deriv i))
  let dX (i : Fin n) := L.compDer ((pderiv (R := R) i).restrictScalars k)
  have sum_apply {ι : Type} (s : Finset ι) (w : ι → Derivation k (MvPolynomial (Fin n) R) F)
      (p : MvPolynomial (Fin n) R) : (∑ i ∈ s, w i) p = ∑ i ∈ s, w i p := by
    exact (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k)
      (A := MvPolynomial (Fin n) R) (M := F)) _ _) p).trans (Finset.sum_apply _ _ _)
  have sum_C (a b : Fin n → F) (j : Fin n) :
      (∑ i, (a i • dx i + b i • dX i)) (C (c.coord j)) = a j := by
    rw [sum_apply, Finset.sum_eq_single j]
    · change a j * φ (coeffDerivation (c.deriv j) (C (c.coord j))) + b j * φ (pderiv j (C _)) = a j
      rw [coeffDerivation_C, c.deriv_coord, if_pos rfl, pderiv_C, C_1, map_one, map_zero]
      ring
    · intro i _ hi
      change a i * φ (coeffDerivation (c.deriv i) (C (c.coord j))) + b i * φ (pderiv i (C _)) = 0
      rw [coeffDerivation_C, c.deriv_coord, if_neg hi, pderiv_C, C_0, map_zero]
      ring
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have sum_X (a b : Fin n → F) (j : Fin n) : (∑ i, (a i • dx i + b i • dX i)) (X j) = b j := by
    rw [sum_apply, Finset.sum_eq_single j]
    · change a j * φ (coeffDerivation (c.deriv j) (X j)) + b j * φ (pderiv j (X j)) = b j
      rw [coeffDerivation_X, pderiv_X_self, map_one, map_zero]
      ring
    · intro i _ hi
      change a i * φ (coeffDerivation (c.deriv i) (X j)) + b i * φ (pderiv i (X j)) = 0
      rw [coeffDerivation_X, pderiv_X_of_ne hi.symm, map_zero]
      ring
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have key (w : Derivation k (MvPolynomial (Fin n) R) F) :
      w = ∑ i, (w (C (c.coord i)) • dx i + w (X i) • dX i) :=
    ext (fun j => (sum_C (fun i => w (C (c.coord i))) (fun i => w (X i)) j).symm) fun j =>
      (sum_X (fun i => w (C (c.coord i))) (fun i => w (X i)) j).symm
  let H (s : MvPolynomial (Fin n) R) := L.compDer (poissonBracket c.deriv s)
  suffices hD : D.compAlgebraMap (MvPolynomial (Fin n) R) ∈
      Submodule.span F {v | ∃ s ∈ RingHom.ker φ, v = H s} by
    change ⇑(D.compAlgebraMap (MvPolynomial (Fin n) R)) ∈ _
    generalize D.compAlgebraMap (MvPolynomial (Fin n) R) = u at hD
    induction hD using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨s, hs, rfl⟩ := hv
      exact Submodule.subset_span ⟨s, hs, rfl⟩
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | smul a v _ hv => exact Submodule.smul_mem _ a hv
  by_contra hD
  obtain ⟨l, hl, hl0⟩ := Submodule.exists_le_ker_of_notMem hD
  have hl1 (w : Derivation k (MvPolynomial (Fin n) R) F) :
      l w = ∑ i, (w (C (c.coord i)) * l (dx i) + w (X i) * l (dX i)) := by
    conv_lhs => rw [key w]
    simp
  let v := ∑ i, (-l (dX i) • dx i + l (dx i) • dX i)
  have hv (s : MvPolynomial (Fin n) R) : v s = l (H s) := by
    have h1 (i : Fin n) : H s (C (c.coord i)) = dX i s := by
      change φ (poissonBracket c.deriv s (C (c.coord i))) = φ (pderiv i s)
      rw [poissonBracket_C, Finset.sum_eq_single i]
      · rw [c.deriv_coord, if_pos rfl, C_1, mul_one]
      · intro j _ hj
        rw [c.deriv_coord, if_neg hj, C_0, mul_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    have h2 (i : Fin n) : H s (X i) = -dx i s := by
      change φ (poissonBracket c.deriv s (X i)) = -φ (coeffDerivation (c.deriv i) s)
      rw [poissonBracket_X, map_neg]
    rw [hl1 (H s), sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, h2]
    change -l (dX i) * dx i s + l (dx i) * dX i s = _
    ring
  obtain ⟨E, hE⟩ := v.exists_extend_field fun s hs => by
    rw [hv]
    exact hl0 (Submodule.subset_span ⟨s, hs, rfl⟩)
  have hE1 (i : Fin n) : E (φ (C (c.coord i))) = -l (dX i) := (hE _).trans (sum_C _ _ i)
  have hE2 (i : Fin n) : E (φ (X i)) = l (dx i) := (hE _).trans (sum_X _ _ i)
  refine hl ?_
  rw [hl1]
  change ∑ i, (D (φ (C (c.coord i))) * _ + D (φ (X i)) * _) = 0
  have h1 := congrArg E (h D)
  have h2 := congrArg D (h E)
  have h3 := h ⁅E, D⁆
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, hE1, hE2,
    Derivation.commutator_apply] at h1 h2 h3
  have h4 := congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) h3
  simp only [← Finset.sum_sub_distrib, sub_zero] at h4
  exact (Finset.sum_congr rfl fun i _ => by ring).trans h4

end DerivedGeometry.CoordinateSystem

end

/-
The torus on points of products of charts.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Weight
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# Moving points of products of charts by the torus

For an algebra map `g` out of the ring of a chart, followed by the coefficientwise map, the
coaction gives the chain of `g` scaled by `T`.  The relations of caps and crossings are kept by
scaling.

## Main results

* `CautisKamnitzer.Chain.map_mapCoeff_coaction`
* `CautisKamnitzer.Chain.CapRel.scale`, `CautisKamnitzer.Chain.CrossRel.scale`
-/

noncomputable section

open LaurentPolynomial LaurentCoaction AlgebraicGeometry Submodule

/-- The coefficientwise maps compose. -/
theorem AlgebraicGeometry.GradedRingDiagram.mapCoeff_comp {A B D : Type} [CommRing A]
    [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D] (f : A →ₐ[ℂ] B)
    (g : B →ₐ[ℂ] D) : (mapCoeff g).comp (mapCoeff f) = mapCoeff (g.comp f) :=
  AlgHom.ext fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T k a => simp only [AlgHom.comp_apply, mapCoeff_C_mul_T]

/-- A point followed by the coaction of a product, on the functions of the first factor. -/
theorem AlgebraicGeometry.GradedRingDiagram.mapCoeff_prodCoaction_includeLeft {P Q : Type}
    [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) (U : P × Q)
    {B : Type} [CommRing B] [Algebra ℂ B]
    (ψ : TensorProduct ℂ (X.ring U.1) (Y.ring U.2) →ₐ[ℂ] B) :
    ((mapCoeff ψ).comp (prodCoaction X Y U)).comp Algebra.TensorProduct.includeLeft =
      (mapCoeff (ψ.comp Algebra.TensorProduct.includeLeft)).comp (X.coaction U.1) := by
  rw [AlgHom.comp_assoc, prodCoaction, Algebra.TensorProduct.lift_comp_includeLeft,
    ← AlgHom.comp_assoc, mapCoeff_comp]

/-- The same on the functions of the second factor. -/
theorem AlgebraicGeometry.GradedRingDiagram.mapCoeff_prodCoaction_includeRight {P Q : Type}
    [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) (U : P × Q)
    {B : Type} [CommRing B] [Algebra ℂ B]
    (ψ : TensorProduct ℂ (X.ring U.1) (Y.ring U.2) →ₐ[ℂ] B) :
    ((mapCoeff ψ).comp (prodCoaction X Y U)).comp Algebra.TensorProduct.includeRight =
      (mapCoeff (ψ.comp Algebra.TensorProduct.includeRight)).comp (Y.coaction U.2) := by
  have e : (prodCoaction X Y U).comp Algebra.TensorProduct.includeRight =
      (mapCoeff Algebra.TensorProduct.includeRight).comp (Y.coaction U.2) :=
    AlgHom.ext fun y => by
      refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _)
        (1 : X.ring U.1) y).trans ?_
      rw [map_one, one_mul]
  rw [AlgHom.comp_assoc, e, ← AlgHom.comp_assoc, mapCoeff_comp]

/-- Where the coaction followed by a point is constant, functions of weight other than zero
vanish. -/
theorem LaurentCoaction.apply_eq_zero_of_mapCoeff_eq {R B : Type} [CommRing R] [Algebra ℂ R]
    [CommRing B] [Algebra ℂ B] {ρ : R →ₐ[ℂ] R[T;T⁻¹]} (φ : R →ₐ[ℂ] B)
    (h : (GradedRingDiagram.mapCoeff φ).comp ρ = (IsScalarTower.toAlgHom ℂ B B[T;T⁻¹]).comp φ)
    {k : ℤ} (hk : k ≠ 0) {f : R} (hf : f ∈ piece ρ k) : φ f = 0 := by
  have h1 := DFunLike.congr_fun h f
  change GradedRingDiagram.mapCoeff φ (ρ f) = C (φ f) at h1
  rw [(mem_piece ρ).1 hf, GradedRingDiagram.mapCoeff_C_mul_T] at h1
  have h2 := congrArg (fun p : B[T;T⁻¹] => p.coeff k) h1
  rw [show C (φ f) = C (φ f) * T (0 : ℤ) by rw [T_zero, mul_one]] at h2
  simpa [coeff_C_mul_T, hk] using h2

/-- The value of an algebra map at an element is the sum of those at its components. -/
theorem LaurentCoaction.map_eq_zero_of_coeff {k R B : Type*} [CommRing k] [CommRing R]
    [Algebra k R] [CommRing B] {ρ : R →ₐ[k] R[T;T⁻¹]} (h : IsCoaction ρ) (φ : R →+* B) {r : R}
    (h0 : ∀ d, φ ((ρ r).coeff d) = 0) : φ r = 0 := by
  rw [← h.1 r, ← AddMonoidAlgebra.sum_coeff_single (ρ r), Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [single_eq_C_mul_T, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one]
  exact h0 d

namespace CautisKamnitzer.Chain

variable {A B R : Type} [CommRing A] [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
  {N n : ℕ} {e : Fin 2 × Fin N → ℤ} {d : ℤ}

/-- A point followed by the coaction is the chain of the point scaled by `T`. -/
theorem map_mapCoeff_coaction (he : IsWeight e d) {U : Chain R N n} {ρ : R →ₐ[ℂ] R[T;T⁻¹]}
    (hρ : U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R))) (g : R →ₐ[ℂ] B) :
    U.map ((GradedRingDiagram.mapCoeff g).comp ρ).toRingHom =
      ((U.map g.toRingHom).map C).scale (he.isShiftCompatible (unitT B)) := by
  have hC : (GradedRingDiagram.mapCoeff g).toRingHom.comp C = C.comp g.toRingHom :=
    RingHom.ext fun x => eval₂_C _ _ x
  have hT : Units.map ((GradedRingDiagram.mapCoeff g).toRingHom : R[T;T⁻¹] →* B[T;T⁻¹]) (unitT R) =
      unitT B := Units.ext <| by
    show eval₂ (C.comp g.toRingHom) (unitT B) (unitT R : R[T;T⁻¹]) = _
    rw [coe_unitT, eval₂_T, zpow_one]
  show U.map ((GradedRingDiagram.mapCoeff g).toRingHom.comp ρ.toRingHom) = _
  rw [← map_map, hρ, scale_zpow_map he, map_map, hC, ← map_map]
  exact scale_congr _ _ (funext fun i => congrArg (fun y => y ^ e i) hT) _

variable {u : Fin 2 × Fin N → Aˣ} {c : Aˣ} {j a : ℕ}

/-- Scaling keeps the relation of a cap. -/
theorem CapRel.scale {M : Chain A N n} {L : Chain A N (n + 2)} (hu : IsShiftCompatible u c)
    (h : CapRel j M L) : CapRel j (M.scale hu) (L.scale hu) :=
  ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk],
    fun k hk hkn => by
      rw [member_scale, member_scale, h.2 k hk hkn, map_scaleEquiv_comap_shift hu]⟩

/-- Scaling keeps the relation of a crossing. -/
theorem CrossRel.scale {L L' : Chain A N n} (hu : IsShiftCompatible u c) (h : CrossRel a L L') :
    CrossRel a (L.scale hu) (L'.scale hu) :=
  fun k hk hne => by rw [member_scale, member_scale, h k hk hne]

end CautisKamnitzer.Chain

end

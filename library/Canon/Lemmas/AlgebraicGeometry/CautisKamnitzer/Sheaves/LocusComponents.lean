/-
Weight components of the ideals of incidence loci.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves

/-!
# Weight components of the ideals of incidence loci

If a relation between chains is kept by base change and by the scalings of the torus, the ideal of
the functions vanishing on its pairs contains their weight components: a related pair moved by the
torus is related, over the Laurent polynomials.  So the structure sheaves of the loci of Cautis and
Kamnitzer are equivariant.

## Main results

* `CautisKamnitzer.component_mem_locusIdeal`
-/

noncomputable section

open LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)

/-- The coaction of a product on the functions of the first factor. -/
theorem prodCoaction_comp_includeLeft (U : P × Q) :
    (prodCoaction X Y U).comp Algebra.TensorProduct.includeLeft =
      (mapCoeff Algebra.TensorProduct.includeLeft).comp (X.coaction U.1) :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

/-- The coaction of a product on the functions of the second factor. -/
theorem prodCoaction_comp_includeRight (U : P × Q) :
    (prodCoaction X Y U).comp Algebra.TensorProduct.includeRight =
      (mapCoeff Algebra.TensorProduct.includeRight).comp (Y.coaction U.2) :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

end AlgebraicGeometry.GradedRingDiagram

namespace CautisKamnitzer

open Chain

variable {N a b n : ℕ}

/-- The universal chain of one factor at the point moved by the torus. -/
theorem map_mapCoeff_chartCoaction (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (U : ChartSet n) {A : Type}
    [CommRing A] [Algebra ℂ A] (ψ : chartOverlap hn U →ₐ[ℂ] A) :
    (chartChain hn U).map ((mapCoeff ψ).comp (chartCoaction hn d w U)).toRingHom =
      (((chartChain hn U).map ψ.toRingHom).map C).scale
        ((isWeight_neg_torusWeight d w).isShiftCompatible (unitT A)) := by
  rw [show ((mapCoeff ψ).comp (chartCoaction hn d w U)).toRingHom =
      (mapCoeff ψ).toRingHom.comp (chartCoaction hn d w U).toRingHom from rfl, ← map_map,
    (chartCoaction_spec hn d w U).1, scale_zpow_map (isWeight_neg_torusWeight d w), map_map, map_map]
  have hC : (mapCoeff ψ).toRingHom.comp C = (C : A →+* A[T;T⁻¹]).comp ψ.toRingHom :=
    RingHom.ext fun r => eval₂_C _ _ r
  rw [hC]
  refine scale_congr _ _ (funext fun i => congrArg (fun t : (A[T;T⁻¹])ˣ =>
    t ^ (-torusWeight d w i)) (Units.ext ?_)) _
  show eval₂ _ _ (unitT (chartOverlap hn U) : (chartOverlap hn U)[T;T⁻¹]) = _
  rw [coe_unitT, eval₂_T, zpow_one]

/-- **The ideal of a stable locus contains the weight components of its elements.** -/
theorem component_mem_locusIdeal {ha : a ≤ N} {hb : b ≤ N} (d : ℤ) (w : Fin 2 → ℤ)
    {Rel : ChainRelation N a N b}
    (hmap : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (K : Chain A N a)
      (L : Chain A N b), Rel A K L → Rel B (K.map f) (L.map f))
    (hscale : ∀ (A : Type) [CommRing A] (u : Fin 2 × Fin N → Aˣ) (c : Aˣ)
      (hu : IsShiftCompatible u c) (K : Chain A N a) (L : Chain A N b),
      Rel A K L → Rel A (K.scale hu) (L.scale hu))
    {U : ChartSet a × ChartSet b} {x : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2}
    (hx : x ∈ locusIdeal ha hb Rel U) (k : ℤ) :
    (prodCoaction (chartDiagram ha d w) (chartDiagram hb d w) U x).coeff k ∈
      locusIdeal ha hb Rel U := by
  intro A _ _ φ hφ
  let ρ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ]
      (chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2)[T;T⁻¹] :=
    prodCoaction (chartDiagram ha d w) (chartDiagram hb d w) U
  let ψ := (mapCoeff φ).comp ρ
  have hcomp : ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      (g : R →ₐ[ℂ] chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2),
      (mapCoeff φ).comp (mapCoeff g) = mapCoeff (φ.comp g) := fun g => AlgHom.ext fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T m r =>
      rw [AlgHom.comp_apply, mapCoeff_C_mul_T, mapCoeff_C_mul_T, mapCoeff_C_mul_T]
      rfl
  have hl : ψ.comp Algebra.TensorProduct.includeLeft =
      (mapCoeff (φ.comp Algebra.TensorProduct.includeLeft)).comp (chartCoaction ha d w U.1) := by
    rw [← hcomp, AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact congrArg _ (prodCoaction_comp_includeLeft (chartDiagram ha d w) (chartDiagram hb d w) U)
  have hr : ψ.comp Algebra.TensorProduct.includeRight =
      (mapCoeff (φ.comp Algebra.TensorProduct.includeRight)).comp (chartCoaction hb d w U.2) := by
    rw [← hcomp, AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact congrArg _ (prodCoaction_comp_includeRight (chartDiagram ha d w) (chartDiagram hb d w) U)
  have h0 : mapCoeff φ (ρ x) = 0 := hx (A[T;T⁻¹]) ψ (by
    rw [hl, hr, map_mapCoeff_chartCoaction, map_mapCoeff_chartCoaction]
    exact hscale _ _ _ _ _ _ (hmap _ _ C _ _ hφ))
  show φ.toRingHom ((ρ x).coeff k) = 0
  rw [← coeff_eval₂_C_comp φ.toRingHom (ρ x) k]
  exact (congrArg (fun f : A[T;T⁻¹] => f.coeff k) h0).trans (by simp)

end CautisKamnitzer

end

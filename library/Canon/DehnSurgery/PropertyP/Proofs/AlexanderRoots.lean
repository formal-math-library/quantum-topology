/-
Eigencharacters on the commutator subgroup of a knot group and roots of the Alexander polynomial.
-/
import Canon.DehnSurgery.PropertyP.Proofs.LinkingHom
import Canon.DehnSurgery.PropertyP.Proofs.SlopeZero
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.RingTheory.ModuleOrder

/-!
# Eigencharacters and roots of the Alexander polynomial

An eigencharacter with eigenvalue `χ` on the commutator subgroup of a knot group is a linear map
from the Alexander module to `ℂ`, with `T` acting on `ℂ` as `χ`.  The module is killed by the
determinant of a square presentation, which is an Alexander polynomial, so that polynomial
vanishes at `χ`.  With the slope `0` of the pillowcase criterion this gives all surgeries of slope
at most `2` in absolute value, for knots whose Alexander polynomial has no root on the unit
circle, from the graph property alone.

## Main results

* `GaugeAnalysis.hasNoUnitEigencharacter_of_eval₂_ne_zero`: no roots on the unit circle, no
  eigencharacters.
* `GaugeAnalysis.exists_su2_nonabelian_of_forall_curve_of_eval₂_ne_zero`: the consequence for the
  surgeries.
-/

open scoped Manifold ContDiff LaurentPolynomial commutatorElement
open Metric Gauge LaurentPolynomial

noncomputable section

namespace GaugeAnalysis

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An eigencharacter with eigenvalue `χ` on a commutator subgroup vanishes if a Laurent
polynomial that kills the Alexander module does not vanish at `χ`. -/
theorem eq_zero_of_eval₂_ne_zero {G : Type*} [Group G] {μ : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) (n : G →* Multiplicative ℤ)
    (hn : Function.Surjective n) (hker : n.ker = commutator G)
    (hnμ : n μ = Multiplicative.ofAdd 1) {D : ℤ[T;T⁻¹]}
    (hD : ∀ m : Alexander.Module n hn, D • m = 0) (χ : ℂˣ)
    (hev : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) χ D ≠ 0) (φ : G → ℂ)
    (hadd : ∀ x ∈ commutator G, ∀ y ∈ commutator G, φ (x * y) = φ x + φ y)
    (hμφ : ∀ x ∈ commutator G, φ (μ * x * μ⁻¹) = χ * φ x) :
    ∀ x ∈ commutator G, φ x = 0 := by
  have hmem : ∀ {x : G}, x ∈ n.ker → x ∈ commutator G := fun h => hker ▸ h
  have hφ1 : φ 1 = 0 := by
    have h := hadd 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h
    exact left_eq_add.1 h
  have hφinv : ∀ x ∈ commutator G, φ x⁻¹ = -φ x := fun x hx => by
    have h := hadd x⁻¹ (inv_mem hx) x hx
    rw [inv_mul_cancel, hφ1] at h
    linear_combination -h
  have hnorm : (commutator G).Normal := inferInstance
  -- conjugation by every element is multiplication by a power of the eigenvalue
  let Z : Subgroup G :=
    { carrier := {g | ∀ x ∈ commutator G,
        φ (g * x * g⁻¹) = ((χ ^ (n g).toAdd : ℂˣ) : ℂ) * φ x}
      one_mem' := fun x _ => by simp
      mul_mem' := fun {a b} ha hb x hx => by
        rw [show a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ by group,
          ha _ (hnorm.conj_mem _ hx _), hb _ hx, map_mul, toAdd_mul, zpow_add, Units.val_mul]
        ring
      inv_mem' := fun {a} ha x hx => by
        have h := ha _ (hnorm.conj_mem _ hx a⁻¹)
        rw [show a * (a⁻¹ * x * a⁻¹⁻¹) * a⁻¹ = x by group] at h
        rw [map_inv, toAdd_inv, zpow_neg, h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul] }
  have hcomm : commutator G ≤ Z := fun a ha x hx => by
    rw [hadd _ (mul_mem ha hx) _ (inv_mem ha), hadd _ ha _ hx, hφinv _ ha,
      MonoidHom.mem_ker.1 (hker.symm ▸ ha : a ∈ n.ker)]
    simp
  have : Z.Normal := ⟨fun a ha g => by
    rw [show g * a * g⁻¹ = ⁅g, a⁆ * a by rw [commutatorElement_def]; group]
    exact Z.mul_mem (hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (Subgroup.mem_top _))) ha⟩
  have hle : Subgroup.normalClosure {μ} ≤ Z :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 fun x hx => by
      simp [hμφ x hx, hnμ])
  rw [hμ] at hle
  let ev : ℤ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) χ
  let _ : _root_.Module ℤ[T;T⁻¹] ℂ := Module.compHom ℂ ev
  let f : n.ker →* Multiplicative ℂ :=
    { toFun := fun k => Multiplicative.ofAdd (φ k)
      map_one' := by rw [OneMemClass.coe_one, hφ1]; rfl
      map_mul' := fun a b => by
        rw [Subgroup.coe_mul, hadd _ (hmem a.2) _ (hmem b.2)]
        rfl }
  let L := Alexander.Module.liftLinear n hn f fun g k => by
    show φ (g * k * g⁻¹) = ev (LaurentPolynomial.T (n g).toAdd) * φ k
    rw [LaurentPolynomial.eval₂_T, hle (Subgroup.mem_top g) k (hmem k.2)]
  intro x hx
  have h := congrArg L (hD (Alexander.Module.mk n hn ⟨x, hker.symm ▸ hx⟩))
  rw [map_smul, map_zero, Alexander.Module.liftLinear_mk] at h
  exact (mul_eq_zero.1 (show ev D * φ x = 0 from h)).resolve_left hev

/-- **No roots on the unit circle, no eigencharacters.** -/
theorem hasNoUnitEigencharacter_of_eval₂_ne_zero (T : Knot.Tube K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hroot : ∀ χ : ℂˣ, ‖(χ : ℂ)‖ = 1 → χ ≠ 1 →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) χ Δ ≠ 0) :
    HasNoUnitEigencharacter (T.meridianClass 0) := by
  obtain ⟨n, hn, hker, hnμ⟩ := exists_linkingHom T
  obtain ⟨r, P, ⟨E⟩, hord⟩ := Alexander.Module.exists_square_presentation_of_knot K
    (T.basePoint 0) (MulEquiv.refl _) n hn
  have hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module n hn) P :=
    ⟨E.symm.toLinearMap ∘ₗ Submodule.mkQ _,
      E.symm.surjective.comp (Submodule.mkQ_surjective _), by
        rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]⟩
  have hDA := Alexander.isAlexanderPolynomial_complement_of_isOrder_of_mulEquiv K
    (T.basePoint 0) (MulEquiv.refl _) n hn hord
  have hassoc : Associated Δ P.det := by
    rcases hΔ.associated_or hDA with h | h
    · exact h
    · exact h.trans hDA.associated_invert_of_knot
  intro χ φ hχ hne hadd hconj
  have hχ0 : χ ≠ 0 := fun h => by simp [h] at hχ
  refine eq_zero_of_eval₂_ne_zero (LowDimensionalTopology.normalClosure_meridianClass T) n hn hker hnμ
    (D := P.det) (fun m => ?_) (Units.mk0 χ hχ0) ?_ φ hadd hconj
  · exact (hP.det_smul_eq_zero (Function.Embedding.refl _) m :)
  · obtain ⟨u, hu⟩ := hassoc
    rw [← hu, map_mul]
    exact mul_ne_zero (hroot _ hχ fun h => hne (congrArg Units.val h))
      ((u.isUnit.map _).ne_zero)

/-- **Small surgeries on knots without roots on the unit circle.**  If every smooth odd periodic
graph in the pillowcase meets the representations of the knot group and an Alexander polynomial
of the knot has no root on the unit circle, then every surgery of slope at most `2` in absolute
value, slope `0` included, has a representation in `SU(2)` with non-commutative image. -/
theorem exists_su2_nonabelian_of_forall_curve_of_eval₂_ne_zero {T : Knot.Tube K}
    {p q : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : DehnSurgery.IsKnotFilling T p q M)
    (hq : 0 < q) (hr : |(p : ℚ) / q| ≤ 2) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hroot : ∀ χ : ℂˣ, ‖(χ : ℂ)‖ = 1 → χ ≠ 1 →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) χ Δ ≠ 0)
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Odd g → Function.Periodic g (2 * Real.pi) →
      ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
          Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
        u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ = torusSU2 (Circle.exp (Real.pi + g α)))
    (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a :=
  exists_su2_nonabelian_of_abs_le_two_of_forall_curve hM hq hr
    (hasNoUnitEigencharacter_of_eval₂_ne_zero T hΔ hroot) H x

end GaugeAnalysis

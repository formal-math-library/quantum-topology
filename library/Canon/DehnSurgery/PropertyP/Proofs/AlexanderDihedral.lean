/-
Dihedral quotients of knot groups from the value of the Alexander polynomial at -1.
-/
import Canon.DehnSurgery.PropertyP.Proofs.Dihedral
import Canon.DehnSurgery.PropertyP.Proofs.LinkingHom
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.Alexander.ValueAtOne
import Canon.Lemmas.Alexander.CyclicCover
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Surgeries on knots whose determinant is not one

If an odd prime `p` divides the value at `-1` of an Alexander polynomial of a knot, the reduction
of a square presentation of the Alexander module modulo `(p, T + 1)` is singular, so the module
maps onto `ZMod p` with `T` acting as `-1`, and the crossed homomorphism of the module gives a
homomorphism of the knot group onto a non-commutative subgroup of the dihedral group of order
`2 p`.  The binary dihedral lift then gives representations in `SU(2)` of every surgery of slope
`a / b` with `4 ∣ a`, in particular of slope `0`.

## Main results

* `GaugeAnalysis.exists_dihedral_of_dvd_eval₂_neg_one`: the dihedral quotient.
* `GaugeAnalysis.exists_su2_nonabelian_of_eval₂_neg_one_ne`: the surgeries.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric LaurentPolynomial

noncomputable section

namespace GaugeAnalysis

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Evaluation at `-1` commutes with reduction modulo `p`. -/
theorem eval₂_neg_one_zmod (p : ℕ) (f : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom (ZMod p)) (-1) f = ((eval₂ (RingHom.id ℤ) (-1) f : ℤ) : ZMod p) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T n a =>
    have hu : (((-1 : (ZMod p)ˣ) ^ n : (ZMod p)ˣ) : ZMod p) = (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) := by
      rcases Int.even_or_odd n with h | h
      · simp [h.neg_one_zpow]
      · simp [h.neg_one_zpow]
    rw [map_mul, map_mul, eval₂_C, eval₂_C, eval₂_T, eval₂_T, hu]
    simp

/-- **A dihedral quotient.**  If an odd prime divides the value at `-1` of an Alexander
polynomial of a knot, the group of the knot has a homomorphism with non-commutative image to the
dihedral group of twice that order. -/
theorem exists_dihedral_of_dvd_eval₂_neg_one (T : Knot.Tube K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (hdvd : (p : ℤ) ∣ eval₂ (RingHom.id ℤ) (-1) Δ) :
    ∃ f : FundamentalGroup K.complement (T.basePoint 0) →* DihedralGroup p,
      ∃ a b, f a * f b ≠ f b * f a := by
  obtain ⟨n, hn, -, hnμ⟩ := exists_linkingHom T
  obtain ⟨r, P, ⟨E⟩, hord⟩ := Alexander.Module.exists_square_presentation_of_knot K
    (T.basePoint 0) (MulEquiv.refl _) n hn
  have hDA := Alexander.isAlexanderPolynomial_complement_of_isOrder_of_mulEquiv K
    (T.basePoint 0) (MulEquiv.refl _) n hn hord
  have hassoc : Associated Δ P.det := by
    rcases hΔ.associated_or hDA with h | h
    · exact h
    · exact h.trans hDA.associated_invert_of_knot
  let ev : ℤ[T;T⁻¹] →+* ZMod p := eval₂ (Int.castRingHom (ZMod p)) (-1)
  have hdet : (ev.mapMatrix P).det = 0 := by
    rw [← RingHom.map_det]
    obtain ⟨u, hu⟩ := hassoc
    rw [← hu, map_mul, show ev Δ = 0 from
      (eval₂_neg_one_zmod p Δ).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd), zero_mul]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  let _ : _root_.Module ℤ[T;T⁻¹] (ZMod p) := Module.compHom (ZMod p) ev
  -- a linear map from the module onto `ZMod p`
  let q : (Fin r → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ZMod p := Fintype.linearCombination ℤ[T;T⁻¹] v
  have hq : ∀ w, q w = ∑ i, ev (w i) * v i := fun w => Fintype.linearCombination_apply _ _ w
  have hrange : LinearMap.range P.mulVecLin ≤ LinearMap.ker q := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, hq]
    calc ∑ i, ev ((P.mulVecLin y) i) * v i
        = ∑ j, Matrix.vecMul v (ev.mapMatrix P) j * ev (y j) := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMul,
            RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hv]; simp
  let L : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] ZMod p :=
    (Submodule.liftQ _ q hrange).comp E.toLinearMap
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv0
  obtain ⟨k, hk⟩ : ∃ k : n.ker, L (Alexander.Module.mk n hn k) ≠ 0 := by
    obtain ⟨k, hk⟩ := Alexander.Module.mk_surjective n hn
      (E.symm (Submodule.Quotient.mk (Pi.single i 1)))
    refine ⟨k, ?_⟩
    rw [hk]
    show (Submodule.liftQ _ q hrange) (E (E.symm _)) ≠ 0
    rw [E.apply_symm_apply, Submodule.liftQ_apply, hq, Finset.sum_eq_single i
      (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, map_one, one_mul]
    exact hi
  -- the crossed homomorphism in the dihedral group
  let c : FundamentalGroup K.complement (T.basePoint 0) → ZMod p := fun g =>
    L (Alexander.crossClass n hn (T.meridianClass 0) hnμ g)
  let e : FundamentalGroup K.complement (T.basePoint 0) → ℤ := fun g => (n g).toAdd
  let s : DihedralGroup p := .sr 0
  have hs : ∀ x, s * DihedralGroup.r x * s⁻¹ = DihedralGroup.r (-x) := fun x => by simp [s]
  have hT : ∀ m : ℤ, ev (LaurentPolynomial.T m) = (((Int.negOnePow m : ℤˣ) : ℤ) : ZMod p) :=
    fun m => by
      rw [show ev (LaurentPolynomial.T m) = _ from eval₂_neg_one_zmod p _, eval₂_T]
      rfl
  have hc : ∀ g h, c (g * h) = c g + (((Int.negOnePow (e g) : ℤˣ) : ℤ) : ZMod p) * c h :=
    fun g h => by
      simp only [c, e]
      rw [Alexander.crossClass_mul, map_add, map_smul, ← hT]
      rfl
  let f : FundamentalGroup K.complement (T.basePoint 0) →* DihedralGroup p :=
    MonoidHom.mk' (fun g => DihedralGroup.r (c g) * s ^ e g) fun g h => by
      rw [hc, ← DihedralGroup.r_mul_r,
        ← zpow_mul_map_mul_zpow_inv s DihedralGroup.r hs (e g) (c h),
        show e (g * h) = e g + e h by simp only [e, map_mul, toAdd_mul]]
      group
  refine ⟨f, k, T.meridianClass 0, fun h => hk ?_⟩
  have hcμ : c (T.meridianClass 0) = 0 := by simp [c, Alexander.crossClass_self]
  have heμ : e (T.meridianClass 0) = 1 := by simp [e, hnμ]
  have hek : e k = 0 := by simp [e, MonoidHom.mem_ker.1 k.2]
  have hck : c k = L (Alexander.Module.mk n hn k) := by
    simp [c, Alexander.crossClass_of_mem_ker]
  have h' : DihedralGroup.r (c k) * s = s * DihedralGroup.r (c k) := by
    simpa [f, hcμ, heμ, hek] using h
  have h2 : DihedralGroup.r (c k) = DihedralGroup.r (-c k) := by
    rw [← hs, ← h']
    group
  have h3 : ((2 : ℕ) : ZMod p) * c k = 0 := by
    push_cast
    linear_combination DihedralGroup.r.inj h2
  rw [← hck]
  exact ((ZMod.isUnit_iff_coprime 2 p).2 (Nat.coprime_two_left.2 hp)).mul_right_eq_zero.1 h3

/-- **Surgeries on knots of determinant other than one.**  If the value at `-1` of an Alexander
polynomial of a knot is not `± 1`, every surgery of slope `a / b` with `4 ∣ a`, in particular of
slope `0`, has a representation in `SU(2)` with non-commutative image. -/
theorem exists_su2_nonabelian_of_eval₂_neg_one_ne {T : Knot.Tube K} {a b : ℤ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : DehnSurgery.IsKnotFilling T a b M) (ha : 4 ∣ a) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hdet : (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs ≠ 1) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ g h, ρ g * ρ h ≠ ρ h * ρ g := by
  have hodd : Odd (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs :=
    Int.natAbs_odd.2 (hΔ.odd_eval₂_neg_one hΔ.ne_zero_of_knot)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hdet
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hodd.of_dvd_nat hdvd
  obtain ⟨f, hf⟩ := exists_dihedral_of_dvd_eval₂_neg_one T hΔ hpodd (Int.natCast_dvd.2 hdvd)
  exact exists_su2_nonabelian_of_dihedral hM ha hpodd f hf x

end GaugeAnalysis

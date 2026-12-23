import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Lescop.HasZeta
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.MelvinMorton.ConwayDiagram
import Canon.Lescop.Formula
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialInversion

/-!
# `ζ` of a knot from a diagram

On one variable the numerator of a closed braid is the Conway polynomial of its closure diagram.
So the exponential sum of the Alexander–Conway function of a knot is the symmetrised Alexander
polynomial of each of its diagrams, and `ζ` is `Δ''(1) / 2 - 1 / 24`.

## Main results

* `Canon.BraidWord.potentialNumerator_const_eq_aeval_conway`
* `Lescop.hasZeta_of_isDiagramOf_knot`
-/

noncomputable section

open Complex
open scoped Manifold

namespace Canon.BraidWord

/-- On one variable the numerator of a closed braid is the Conway polynomial of its closure
diagram. -/
theorem potentialNumerator_const_eq_aeval_conway {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    {a : ℂ} (ha : exp a ≠ exp (-a)) :
    potentialNumerator w (fun _ => a) = Polynomial.aeval (exp a - exp (-a))
      (LinkPoly.conway (_root_.Braid.closureDiagram w) (_root_.Braid.closureOrientation w)) := by
  set v : ℂˣ := Units.mk0 (exp a) (exp_ne_zero a)
  have hv : (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ) = exp a - exp (-a) := by simp [v, exp_neg]
  have hz : (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ) ≠ 0 := hv ▸ sub_ne_zero.2 ha
  -- the numerator as a function of the braids
  let F : (Σ n, _root_.Braid.BraidGroup n) → ℂ
    | ⟨0, _⟩ => 0
    | ⟨_ + 1, β⟩ => potentialNumerator (_root_.Braid.exists_mk_eq β).choose fun _ => a
  have hF : ∀ {k : ℕ} (u : List (Fin (k + 1 - 1) × Bool)),
      F ⟨k + 1, _root_.Braid.BraidGroup.mk _ (FreeGroup.mk u)⟩ = burauValue v u := fun u =>
    (potentialNumerator_eq_of_ofWord_eq (_root_.Braid.ofWord_eq_ofWord_of_mk_eq
      (_root_.Braid.exists_mk_eq (_root_.Braid.BraidGroup.mk _ (FreeGroup.mk u))).choose_spec)
        _).trans (potentialNumerator_const u a)
  obtain ⟨C, hC⟩ := exists_isConwayInvariant
  have hFM : ∀ x y, _root_.Braid.MarkovEquiv x y → F x = F y := by
    rintro ⟨i, α⟩ ⟨j, β⟩ h
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exact absurd (h.fst_eq_zero_iff.1 rfl) j.succ_ne_zero
    · exact absurd (h.fst_eq_zero_iff.2 rfl) i.succ_ne_zero
    obtain ⟨u, rfl⟩ := _root_.Braid.exists_mk_eq α
    obtain ⟨u', rfl⟩ := _root_.Braid.exists_mk_eq β
    obtain ⟨L, hL⟩ := _root_.Braid.ClosedBraid.exists_isClosedBraid u
    have hcl : _root_.Braid.IsClosure (_root_.Braid.BraidGroup.mk _ (FreeGroup.mk u)) L :=
      ⟨u, L, rfl, hL, Knot.Link.IsotopicB.refl L⟩
    have hpos : L.toPeriodOne.numComponents ≠ 0 := by
      obtain ⟨f, hf, -⟩ := hL
      exact (hf 0).exists.choose.pos.ne'
    rw [hF, hF, ← potentialNumerator_const, ← potentialNumerator_const,
      potentialNumerator_const_eq_conway hC hpos hcl.closureDiagram_represents ha,
      potentialNumerator_const_eq_conway hC hpos
        (h.isClosure_iff.1 hcl).closureDiagram_represents ha]
  have hFS : ∀ (n : ℕ) (α γ : _root_.Braid.BraidGroup n) (i : Fin (n - 1)),
      F ⟨n, α * _root_.Braid.BraidGroup.σ i * γ⟩ -
        F ⟨n, α * (_root_.Braid.BraidGroup.σ i)⁻¹ * γ⟩ =
          ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) * F ⟨n, α * γ⟩ := by
    rintro (_ | k) α γ i
    · exact i.elim0
    obtain ⟨p, rfl⟩ := _root_.Braid.exists_mk_eq α
    obtain ⟨q, rfl⟩ := _root_.Braid.exists_mk_eq γ
    rw [← _root_.Braid.BraidGroup.mk_of, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, show FreeGroup.of i = FreeGroup.mk [(i, true)] from rfl, FreeGroup.inv_mk,
      FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      hF, hF, hF]
    simp only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_singleton,
      Bool.not_true, List.append_assoc, List.singleton_append]
    rw [burauValue_rotate hz p, burauValue_rotate hz p, burauValue_rotate hz p]
    exact burauValue_skein (v := v) i (q ++ p)
  -- the Conway polynomial as a function of the braids
  let G : (Σ n, _root_.Braid.BraidGroup n) → ℂ := fun x =>
    Polynomial.aeval ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ))
      (_root_.Braid.extendByZero (fun _ _ β => Burau.conwayPolynomial β) x)
  have hGM : ∀ x y, _root_.Braid.MarkovEquiv x y → G x = G y := fun x y h =>
    by simp only [G, _root_.Braid.extendByZero_markovEquiv Burau.conwayPolynomial_spec.1 x y h]
  have hGS : ∀ (n : ℕ) (α γ : _root_.Braid.BraidGroup n) (i : Fin (n - 1)),
      G ⟨n, α * _root_.Braid.BraidGroup.σ i * γ⟩ -
        G ⟨n, α * (_root_.Braid.BraidGroup.σ i)⁻¹ * γ⟩ =
          ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) * G ⟨n, α * γ⟩ := fun n α γ i => by
    simp only [G]
    rw [← map_sub, _root_.Braid.extendByZero_skein Burau.conwayPolynomial_spec.2.2, map_mul,
      Polynomial.aeval_X]
  have h1 : F ⟨1, 1⟩ = G ⟨1, 1⟩ := by
    rw [← map_one (_root_.Braid.BraidGroup.mk 1), FreeGroup.one_eq_mk, hF]
    simp only [G, _root_.Braid.extendByZero_mk]
    rw [← FreeGroup.one_eq_mk, map_one, Burau.conwayPolynomial_spec.2.1, map_one]
    simp [burauValue, burauMinor, BraidGroup.ofWord]
  have key := _root_.Braid.eq_of_skein_of_markovEquiv hz hFM hGM hFS hGS h1 m
    (_root_.Braid.BraidGroup.mk _ (FreeGroup.mk w))
  rw [hF, ← potentialNumerator_const] at key
  simp only [G, _root_.Braid.extendByZero_mk, hv] at key
  rw [key, LinkPoly.isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w]

end Canon.BraidWord

namespace Lescop

open Diagram Canon

/-- The exponents of a Laurent polynomial in `T = t ^ (1 / 2)`, halved, as vectors of one
entry. -/
def halfExponents : LaurentPolynomial ℤ →+* AddMonoidAlgebra ℤ (Fin 1 → ℚ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    (AddMonoidHom.mk' (fun (k : ℤ) (_ : Fin 1) => (k : ℚ) / 2) fun a b => by
      ext; simp [add_div])

/-- A symmetric sum in one variable has no linear term. -/
theorem sum_mul_apply_eq_zero {p : AddMonoidAlgebra ℤ (Fin 1 → ℚ)} (h : negExponents p = p) :
    (p.coeff.sum fun v c => (c : ℚ) * v 0) = 0 := by
  have e : (p.coeff.sum fun v c => (c : ℚ) * v 0) = -p.coeff.sum fun v c => (c : ℚ) * v 0 := by
    conv_lhs => rw [← h]
    rw [negExponents, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain,
      AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring, ← Finsupp.sum_neg]
    exact Finsupp.sum_congr fun v _ => by simp
  linarith

/-- `ζ` of a symmetric sum in one variable as a second derivative. -/
theorem linkZeta_halfExponents {Q : LaurentPolynomial ℤ}
    (h : negExponents (halfExponents Q) = halfExponents Q) :
    linkZeta Finset.univ (halfExponents Q) = secondDerivative Q / 2 - 1 / 24 := by
  have hlin := sum_mul_apply_eq_zero h
  simp only [halfExponents, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain,
    AddMonoidHom.mk'_apply, AddMonoidAlgebra.coeff_ofCoeff] at hlin
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring] at hlin
  rw [linkZeta, if_pos (by simp), secondDerivative, expCoeff, halfExponents,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain,
    AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
  congr 1
  simp only [Finsupp.sum] at hlin ⊢
  rw [Finset.sum_div, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (mul_eq_zero_of_right (1 / 2 : ℚ) hlin)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp
  ring

/-- The values of the symmetrised Alexander polynomial at squares. -/
theorem squaresHom_halfExponents_symmetrizedAlexander (D : PD) (o : D.Orientation)
    (u : Fin 1 → ℂ) :
    squaresHom u (halfExponents (LinkPoly.symmetrizedAlexander D o)) =
      Polynomial.aeval (exp (u 0) - exp (-u 0)) (LinkPoly.conway D o) := by
  have hT : ∀ k : ℤ, squaresHom u (halfExponents (LaurentPolynomial.T k)) =
      exp ((k : ℂ) * u 0) := fun k => by
    simp only [halfExponents, LaurentPolynomial.T, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidHom.mk'_apply, squaresHom_single]
    congr 1
    simp
    ring
  have hz : (squaresHom u).comp halfExponents
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) = exp (u 0) - exp (-u 0) := by
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, hT, hT]
    simp
  rw [← RingHom.comp_apply, LinkPoly.symmetrizedAlexander, Polynomial.aeval_def,
    Polynomial.hom_eval₂, hz, Polynomial.aeval_def]
  congr 1
  exact RingHom.ext_int _ _

/-- The exponential sum of the Alexander–Conway function of a closed braid that is a knot, from a
diagram of the knot. -/
theorem eq_halfExponents_symmetrizedAlexander {D : PD} {o : D.Orientation}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : D.IsDiagramOf o L) {n : ℕ} {v : List (Fin (n + 1 - 1) × Bool)}
    (hL' : _root_.Braid.IsClosedBraid v L') (hiso : L'.IsotopicB L)
    {p : AddMonoidAlgebra ℤ (Fin 1 → ℚ)}
    (hf : L'.toPeriodOne.IsAlexanderConwayFunction (alexanderConwayValue p)) :
    p = halfExponents (LinkPoly.symmetrizedAlexander D o) := by
  obtain ⟨w, hmk, hd⟩ := (show _root_.Braid.IsClosure _ L from
    ⟨v, L', rfl, hL', hiso⟩).exists_isDiagramOf
  obtain ⟨s, hs⟩ := hL'
  obtain ⟨φ, hφ, g, -, hlab, -⟩ := hs.exists_isLabelledClosure
  refine alexanderConwayValue_injective 1 (alexanderConwayValue_eq_of_forall fun u hu => ?_)
  have hg : ∀ i, g i = 0 := fun i => Subsingleton.elim _ _
  have hnum : alexanderConwayValue p u * (exp (u 0) - exp (-u 0)) =
      BraidWord.potentialNumerator v fun _ => u 0 := by
    simpa [hg, Function.comp_def] using hf.2 φ hφ n v g hlab u (hu _)
  replace hnum := hnum.trans ((BraidWord.potentialNumerator_eq_of_ofWord_eq
      (_root_.Braid.ofWord_eq_ofWord_of_mk_eq hmk.symm) _).trans
    ((BraidWord.potentialNumerator_const_eq_aeval_conway w (hu 0)).trans
      (by rw [LinkPoly.conway_eq_of_isDiagramOf hd h])))
  rw [alexanderConwayValue_eq_squaresHom (halfExponents _) u, if_pos rfl,
    squaresHom_halfExponents_symmetrizedAlexander, Fin.prod_univ_one,
    eq_div_iff (sub_ne_zero.2 (hu 0))]
  exact hnum

/-- **`ζ` of a knot from a diagram.** -/
theorem hasZeta_of_isDiagramOf_knot {D : PD} {o : D.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : D.IsDiagramOf o L) :
    L.toPeriodOne.HasZeta
      (secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 - 1 / 24) := by
  obtain ⟨n, w, hw⟩ := ColoredJones.exists_isClosure_mk L
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw))
  obtain ⟨v, L', -, hL', hiso⟩ := hw
  obtain ⟨f, hf⟩ := L'.toPeriodOne.exists_isAlexanderConwayFunction one_ne_zero
  obtain ⟨p, -, -, rfl⟩ := hf.1.2
  refine Link.HasZeta.of_isIsotopic ⟨p, hf, ?_⟩ (Knot.Link.isIsotopic_toPeriodOne hiso)
  have hsymm : negExponents p = p := by
    refine alexanderConwayValue_injective _ (funext fun u => ?_)
    have h1 := (alexanderConwayValue_apply_neg p u).symm.trans (hf.apply_neg u)
    simpa using h1
  obtain rfl := eq_halfExponents_symmetrizedAlexander h hL' hiso hf
  exact (linkZeta_halfExponents hsymm).symm

end Lescop

end

/-
The parity coloured bracket of Kirby and Melvin in the category of a level.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Bridge.Proofs.SpinModular.Link.GradedValue
import Canon.Bridge.Proofs.SpinModular.SU2.ColouredValue
import Canon.Bridge.Proofs.SpinModular.SU2.ThreadSign
import Canon.Bridge.Proofs.WRT.TraceBracket
import Canon.WRT.SpinRefinement

/-!
# The parity coloured bracket as a weighted value at a level

At `A = -exp (π i / (2 r))` the bracket of a framed link with each component coloured by the odd
or the even part of the Kirby colour is, with `r = k + 2`, the value at level `k` of an isotopic
framed link in space with each component coloured by the dimensions of the weights of that parity.

## Main results

* `WRT.exists_weightedValue_of_isParityColouredValue`
-/

noncomputable section

open scoped Manifold ContDiff

open CategoryTheory MonoidalCategory

namespace Canon.Sl2Level

open Skein.SpaceBracket SlicedTangle RibbonValue

variable {k : ℕ}

/-- A link in space with the colours of given parities, weighted by dimensions, is at level `k`
the sum of its signed threaded brackets at the root of the level. -/
theorem weightedValue_parity_eq_sum_threadValue [Fintype (SimpleClass (Sl2Level k))]
    [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] (L : SpatialFramedLink)
    (p : Fin L.numComponents → ℤˣ) :
    weightedValue ℂ L (fun s : SimpleClass (Sl2Level k) => s.rep)
        (fun i => SpinModular.degreeWeight ℂ (parity k) (Additive.ofMul (p i))) =
      ∑ b : Fin L.numComponents → Fin (k + 1),
        (∏ i, (if (-1 : ℤˣ) ^ (b i : ℕ) = p i then qNat (param k) ((b i : ℕ) + 1) else 0) *
            ((((((b i : ℕ) : ℤ)) * (L.framingNumber i + 1)).negOnePow : ℤ) : ℂ)) *
          threadValue ((CartanDatum.typeA 1).levelRoot (k + 2)) L.toFramedLink
            fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℂ ((b i : ℕ) : ℤ) := by
  classical
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  rw [weightedValue_eq_sum_eval L hd]
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (classEquiv k)) _ _ fun b => ?_).symm
  rw [Finset.prod_mul_distrib, mul_assoc, ← endScalar_eval_simpleObj_eq_threadValue L hd b]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
  · show _ = SpinModular.degreeWeight ℂ (parity k) _ (classEquiv k (b i))
    simp only [SpinModular.degreeWeight, parity_classEquiv, Additive.ofMul.injective.eq_iff]
    exact if_congr Iff.rfl (qdim_rep_classEquiv _).symm rfl
  · refine congrArg (fun g : 𝟙_ (Sl2Level k) ⟶ 𝟙_ _ => endScalar ℂ g) ?_
    exact eval_closed_congr (fun i => (rep_classEquiv_iso (b i)).some.symm) d

end Canon.Sl2Level

namespace WRT

open Canon Canon.LinkDiagram Canon.Skein.SpaceBracket Diagram

/-- The root of Witten at `k + 2` is the negative of the root of the level `k`. -/
theorem wittenRoot_eq_neg_levelRoot (k : ℕ) :
    wittenRoot (k + 2) = -(Canon.CartanDatum.typeA 1).levelRoot (k + 2) := by
  refine Units.ext ?_
  rw [Units.val_neg, CartanDatum.levelRoot, Units.val_mk0, NaturalModule.weightDenominator_A1,
    wittenRoot, Units.val_mk0]
  push_cast
  ring_nf

/-- The value of the colour `e_i` at `-a`, `a` the root of the level `k`. -/
theorem eval_chebyshev_neg_levelRoot (a : ℂˣ) {q : ℂˣ} (hq : a ^ 2 = q) (i : ℕ) :
    (Polynomial.Chebyshev.S ℂ (i : ℤ)).eval (-(((-a) ^ 2 : ℂˣ) : ℂ) - (((-a) ^ 2)⁻¹ : ℂˣ)) =
      (-1) ^ i * qNat q (i + 1) := by
  rw [← LinkPoly.eval₂_unknotColourValue, unknotColourValue_eq, map_mul, map_pow, map_neg, map_one,
    show LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-a) = evalAt (-a) from rfl]
  refine congrArg _ ?_
  rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl,
    QuantumInvariant.evalAt_bracketQInt, neg_sq, hq]

variable {k m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {d : Fin m → ℤˣ} {F : ℂ}

/-- **The parity coloured bracket at `-exp (π i / (2 (k + 2)))` is a weighted value at level
`k`.** -/
theorem exists_weightedValue_of_isParityColouredValue
    [Fintype (SimpleClass (Sl2Level k))] [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep]
    (h : IsParityColouredValue (k + 2) (wittenRoot (k + 2)) L d F) :
    ∃ (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ c, IsFraming (L₀.toPeriodOne.curve c) (v c)),
      L.toLink.IsotopicB L₀.toSphere ∧
        (∀ c, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber c = L.framing c) ∧
        L.toLink.linkingMatrix L.framing =
          (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix ∧
        F = RibbonValue.weightedValue ℂ ⟨L₀.toPeriodOne, v, hv⟩
          (fun s : SimpleClass (Sl2Level k) => s.rep)
          fun i => SpinModular.degreeWeight ℂ (Sl2Level.parity k) (Additive.ofMul (d i)) := by
  classical
  obtain ⟨P, o, f, e, ⟨he, K, D, comp, par, hiso, hD, hm, hcomp, hfe⟩, rfl⟩ := h
  obtain ⟨g, hg, hf⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  set F₀ : SpatialFramedLink := ⟨K.toPeriodOne, g, hg⟩
  have hmat := linkingMatrix_eq_periodOne hiso hg hf
  refine ⟨K, g, hg, hiso, hf, hmat, ?_⟩
  let E : P.Component ≃ Fin m := Equiv.ofBijective e he
  obtain ⟨V, hVc⟩ := hm.exists_visits_toLinkDiagram hD
  let W : (P.toLinkDiagram o).Drawing K.toPeriodOne :=
    ⟨V, ((Finite.equivFin _).trans (finCongr V.free.symm)).symm⟩
  let κ : P.Component ≃ (P.toLinkDiagram o).Component := E.trans W.componentEquiv.symm
  have hWκ : ∀ a, W.componentEquiv (κ a) = E a := fun a =>
    W.componentEquiv.apply_symm_apply _
  have hκ : ∀ d, κ (P.componentOf d) =
      (P.toLinkDiagram o).componentOf ((P.slotDart o).symm d) := fun d => by
    apply W.componentEquiv.injective
    obtain ⟨⟨x, t⟩, rfl⟩ := (P.slotDart o).surjective d
    rw [hWκ, show E (P.componentOf _) = _ from hcomp _, Equiv.symm_apply_apply, ← hVc,
      PD.isOver_slotDart]
    refine Eq.trans ?_ ((W.componentEquiv_componentAt _).symm.trans
      (congrArg W.componentEquiv ((P.toLinkDiagram o).componentAt_visitOfSlot (x, t))))
    refine congrArg (fun v => (V.strand v).1) (Prod.ext rfl ?_)
    fin_cases t <;> rfl
  have hlk : ∀ a, P.linking o a a = (P.toLinkDiagram o).selfWrithe (κ a) := fun a => by
    rw [W.selfWrithe_eq_framingNumber, hWκ]
    exact (hm.framingNumber_blackboard hD E hcomp _ a).symm
  set a := (Canon.CartanDatum.typeA 1).levelRoot (k + 2) with ha
  set q := Sl2Level.param k
  have hexp : ∀ (p : ℤˣ) (z : ℤ), twistedColor (wittenRoot (k + 2))
      ((Finset.range (k + 2 - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = p) z =
      ∑ i : Fin (k + 1), Polynomial.C ((if (-1 : ℤˣ) ^ (i : ℕ) = p then
          (-1) ^ (i : ℕ) * qNat q ((i : ℕ) + 1) else 0) *
        ((twistFactor (-a) i ^ z : ℂˣ) : ℂ)) * Polynomial.Chebyshev.S ℂ ((i : ℕ) : ℤ) := fun p z => by
    rw [wittenRoot_eq_neg_levelRoot, ← ha, twistedColor, show k + 2 - 1 = k + 1 from rfl,
      Finset.sum_filter, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hp
    · rw [eval_chebyshev_neg_levelRoot a (Sl2Level.levelRoot_sq k)]
    · rw [zero_mul, map_zero, zero_mul]
  rw [parityColouredSum]
  simp only [hexp]
  rw [LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ, wittenRoot_eq_neg_levelRoot, ← ha]
  refine Eq.trans ?_ (Sl2Level.weightedValue_parity_eq_sum_threadValue F₀ d).symm
  refine Fintype.sum_equiv (E.arrowCongr (Equiv.refl _)) _ _ fun φ => ?_
  set b : Fin m → Fin (k + 1) := E.arrowCongr (Equiv.refl _) φ with hb
  have hbE : ∀ s, b (E s) = φ s := fun s => by simp [hb]
  let ν : Fin m → ℕ := fun i => (b i : ℕ)
  have h2 := W.threadValue_eq_evalAt_coloredBracket (-a) hg fun i => (ν i : ℤ)
  have h3 := threadValue_chebyshev_neg F₀ a ν
  rw [show (fun s => Polynomial.Chebyshev.S ℂ ((φ s : ℕ) : ℤ)) =
      fun s => Polynomial.Chebyshev.S ℂ ((fun x => (ν (W.componentEquiv x) : ℤ)) (κ s)) from
    funext fun s => by simp only [ν, hWκ, hbE]]
  refine (congrArg₂ (· * ·) Finset.prod_mul_distrib
    ((LinkPoly.cableBracketsAgree_of_componentEquiv P hκ).multiBracketAt_chebyshev (-a)
      fun x => (ν (W.componentEquiv x) : ℤ))).trans ?_
  have h4 : (∏ s, ((twistFactor (-a) (φ s) ^ (f s - P.linking o s s) : ℂˣ) : ℂ)) *
      evalAt (-a) ((P.toLinkDiagram o).coloredBracket fun x => (ν (W.componentEquiv x) : ℤ)) =
      threadValue (-a) F₀.toFramedLink
        fun i : Fin m => Polynomial.Chebyshev.S ℂ (ν i : ℤ) := by
    refine Eq.trans (congrArg (· * _) ?_) h2.symm
    rw [← κ.prod_comp]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [evalAt_twist, hWκ, hlk,
      show ν (E s) = (φ s : ℕ) from congrArg Fin.val (hbE s)]
    exact congrArg (fun z : ℤ => ((twistFactor (-a) _ ^ (z - _) : ℂˣ) : ℂ))
      ((hfe s).trans (hf (E s)).symm)
  refine ((mul_assoc _ _ _).trans (congrArg (_ * ·) (h4.trans h3))).trans ?_
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  refine (congrArg (_ * ·) (E.prod_comp fun i : Fin m =>
    (-1 : ℂ) ^ ((ν i : ℤ) * F₀.framingNumber i)).symm).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Fintype.prod_equiv E _ _ fun s => ?_
  rw [hbE, show ν (E s) = (φ s : ℕ) from congrArg Fin.val (hbE s)]
  show (if (-1 : ℤˣ) ^ (φ s : ℕ) = d (E s) then _ else (0 : ℂ)) * _ = _
  split_ifs
  · rw [mul_add, mul_one, Int.negOnePow_add, Units.val_mul, Int.cast_mul, Int.cast_negOnePow,
      Int.cast_negOnePow, zpow_natCast]
    ring
  · rw [zero_mul, zero_mul]

end WRT

end

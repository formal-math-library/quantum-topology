/-
The sum and the invariant of Reshetikhin and Turaev on a framed link of period one.
-/
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.WRT.ColouredBracket
import Canon.Bridge.Proofs.WRT.MarkedLinking
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Lemmas.WRT.LinkNatural
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket

/-!
# The values of a framed link in the two parts of the library

A diagram of a framed link of the sphere has the coloured sum and the indices of inertia of every
diagram that represents, with its blackboard framing, the corresponding framed link of period one.
So the sums `WRT.IsLinkSum` and the values `WRT.IsLinkValue` at `A = -a` are the bracket of the
Kirby colour and the value `τ_ζ` of that link at the fourth root `a`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Metric

namespace WRT

open Canon Canon.LinkDiagram Canon.Skein.SpaceBracket Diagram

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A diagram of a framed link of the sphere has the coloured sums and the indices of inertia of a
blackboard diagram of a framed link of period one with the same link and framings. -/
theorem exists_colouredSum_and_inertia_eq {P : PD} {o : P.Orientation} {f : P.Component → ℤ}
    (hP : P.IsFramedDiagramOfSphere o f L) :
    ∃ (F : SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents) (D' : LinkDiagram),
      L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere ∧
      (∀ i, F.framingNumber (e i) = L.framing i) ∧ D'.RepresentsFramed F ∧
      (∀ (A : ℂˣ) (N : ℕ),
        colouredSum A (Finset.range N) P o f = bracketEval A (D'.kirbyBracket N)) ∧
      ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).posInertia = D'.positiveIndex ∧
      ((framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).negInertia = D'.negativeIndex := by
  classical
  obtain ⟨K, D, comp, par, e, hiso, hD, hm, he, hfe⟩ := hP
  obtain ⟨g, hg, hf⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  let F : SpatialFramedLink := ⟨K.toPeriodOne, g, hg⟩
  obtain ⟨D', hD'⟩ := F.exists_representsFramed
  refine ⟨F, Equiv.refl (Fin n), D', ?_, hf, hD', ?_⟩
  · rw [show Knot.Link.ofPeriodOne F.toLink (Equiv.refl (Fin n)) = K from
      Knot.Link.ofPeriodOne_toPeriodOne K]
    exact hiso
  obtain ⟨V, hcomp⟩ := hm.exists_visits_toLinkDiagram hD
  let W : (P.toLinkDiagram o).Drawing K.toPeriodOne :=
    ⟨V, ((Finite.equivFin _).trans (finCongr V.free.symm)).symm⟩
  let κ : P.Component ≃ (P.toLinkDiagram o).Component := e.trans W.componentEquiv.symm
  have hWκ : ∀ a, W.componentEquiv (κ a) = e a := fun a =>
    W.componentEquiv.apply_symm_apply _
  have hκ : ∀ d, κ (P.componentOf d) =
      (P.toLinkDiagram o).componentOf ((P.slotDart o).symm d) := fun d => by
    apply W.componentEquiv.injective
    obtain ⟨⟨c, t⟩, rfl⟩ := (P.slotDart o).surjective d
    rw [hWκ, he, Equiv.symm_apply_apply, ← hcomp, PD.isOver_slotDart]
    refine Eq.trans ?_ ((W.componentEquiv_componentAt _).symm.trans
      (congrArg W.componentEquiv ((P.toLinkDiagram o).componentAt_visitOfSlot (c, t))))
    refine congrArg (fun v => (V.strand v).1) (Prod.ext rfl ?_)
    fin_cases t <;> rfl
  have hlk : ∀ a, P.linking o a a = (P.toLinkDiagram o).selfWrithe (κ a) := fun a => by
    rw [W.selfWrithe_eq_framingNumber, hWκ]
    exact (hm.framingNumber_blackboard hD e he _ a).symm
  refine ⟨fun A N => colouredSum_eq_evalAt_kirbyBracket A N W
    (LinkPoly.cableBracketsAgree_of_componentEquiv P hκ) hlk
    (fun a => (congrArg F.framingNumber (hWκ a)).trans ((hf (e a)).trans (hfe a).symm)) hD', ?_⟩
  let B : Matrix (Fin n) (Fin n) ℤ := F.linkingMatrix
  have hmat : framedLinkingMatrix P o f = B.submatrix e e := by
    ext a b
    show (if a = b then f a else P.linking o a b) = F.linkingMatrix (e a) (e b)
    rcases eq_or_ne a b with rfl | h
    · rw [if_pos rfl, hfe]
      exact ((dif_pos rfl).trans (hf (e a))).symm
    · rw [if_neg h, hm.linking_eq_linkingNumber hD e he h]
      exact (dif_neg (e.injective.ne h)).symm
  have hB : (B.map (Int.cast : ℤ → ℝ)).toQuadraticForm'.toMatrix (Pi.basisFun ℝ _) =
      B.map (Int.cast : ℤ → ℝ) :=
    Knot.IntFramedLink.toMatrix_toQuadraticForm' _ (F.isSymm_linkingMatrix.map _)
  rw [hmat, ← Matrix.submatrix_map, Matrix.posInertia_submatrix_equiv,
    Matrix.negInertia_submatrix_equiv, hD'.indices_eq_inertia.1, hD'.indices_eq_inertia.2, ← hB,
    QuadraticForm.posInertia_toMatrix, QuadraticForm.negInertia_toMatrix]
  exact ⟨rfl, rfl⟩

/-- The coloured brackets of the unknots with framing `1` and `-1` are the brackets with the
Kirby colour of the two curls. -/
theorem colouredStabilizer_eq_kirbyBracket_curl (A : ℂˣ) (N : ℕ) :
    colouredStabilizer A (Finset.range N) 1 = bracketEval A (curl.kirbyBracket N) ∧
      colouredStabilizer A (Finset.range N) (-1) = bracketEval A (curl.mirror.kirbyBracket N) := by
  have key : ∀ B : ℂˣ, colouredStabilizer B (Finset.range N) 1 =
      bracketEval B (curl.kirbyBracket N) := fun B => by
    rw [colouredStabilizer, twistedColor, Polynomial.eval_finsetSum, kirbyBracket_curl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, map_mul, map_pow,
      show bracketEval B (unknotColourValue i) = _ from LinkPoly.eval₂_unknotColourValue B i,
      bracketEval_T, show bracketEval B (LaurentPolynomial.C ((i : ℤ).negOnePow : ℤ)) =
        (((i : ℤ).negOnePow : ℤ) : ℂ) from LaurentPolynomial.eval₂_C _ _ _,
      Int.coe_negOnePow_natCast, twistFactor, zpow_one,
      show (i : ℤ) * i + 2 * i = ((i * (i + 2) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    push_cast
    ring
  refine ⟨key A, ?_⟩
  rw [kirbyBracket_mirror, bracketEval_invert, ← key]
  simp only [colouredStabilizer, twistedColor, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, twistFactor, zpow_neg, zpow_one, inv_pow, mul_inv_rev, inv_inv]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [neg_sub_left ((A : ℂ) ^ 2)⁻¹, neg_sub_left ((A : ℂ) ^ 2), add_comm, ← inv_pow (-1 : ℂ),
    inv_neg, inv_one]
  ring

/-- Framed links of period one with the link and the framings of one framed link of the sphere
are isotopic without directions. -/
theorem isIsotopicUnoriented_of_isotopicB_toSphere {F G : SpatialFramedLink}
    {a : Fin n ≃ Fin F.numComponents} {b : Fin n ≃ Fin G.numComponents}
    (hF : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink a).toSphere)
    (hG : L.toLink.IsotopicB (Knot.Link.ofPeriodOne G.toLink b).toSphere)
    (hfF : ∀ i, F.framingNumber (a i) = L.framing i)
    (hfG : ∀ i, G.framingNumber (b i) = L.framing i) : F.IsIsotopicUnoriented G :=
  Knot.IntFramedLink.isIsotopicUnoriented_of_isotopicB <|
    Knot.IntFramedLink.isotopicB_of_toLink (L := .ofPeriodOne F a) (L' := .ofPeriodOne G b)
      (Knot.Link.isotopic_of_isotopic_toSphere_both hF hG) fun i => (hfG i).trans (hfF i).symm

/-- At a fourth root `a`, the sums of a framed link at `A = -a` are the bracket with the Kirby
colour of a blackboard diagram, and its values the invariant `τ_ζ` computed from it. -/
theorem isLinkSum_and_isLinkValue_iff (a : ℂˣ) {r : ℕ} (hr : 2 ≤ r) {F : SpatialFramedLink}
    {e : Fin n ≃ Fin F.numComponents}
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i)
    {D : LinkDiagram} (hD : D.RepresentsFramed F) :
    (∀ s, IsLinkSum r (-a) L s ↔ s = bracketEval a (D.kirbyJones r)) ∧
      ∀ t, IsLinkValue r (-a) L t ↔ t = D.wrtValue r a := by
  have key : ∀ (P : PD) (o : P.Orientation) (f : P.Component → ℤ),
      P.IsFramedDiagramOfSphere o f L →
      colouredSum (-a) (Finset.range (r - 1)) P o f = bracketEval a (D.kirbyJones r) ∧
        diagramInvariant (-a) r P o f = D.wrtValue r a := by
    intro P o f hP
    obtain ⟨G, b, D', hG, hfG, hD', hs, hp, hq⟩ := exists_colouredSum_and_inertia_eq hP
    have hiso := isIsotopicUnoriented_of_isotopicB_toSphere hG hL hfG hf
    obtain ⟨M, hM, hMG⟩ := hD'
    have hD'' : D'.RepresentsFramed G := ⟨M, hM, hMG⟩
    have h1 := (hs (-a) (r - 1)).trans (hM.bracketEval_kirbyJones r a).symm
    refine ⟨h1.trans (congrArg (bracketEval a) (hD''.kirbyJones_eq hD hiso r)), ?_⟩
    have hK' := KnotExample.curlMirror_isProjectionOf_curlKnot
    have hK := hK'.mirror
    rw [LinkDiagram.mirror_mirror] at hK
    rw [← hD''.wrtValue_eq hD hiso r a, diagramInvariant_of_ne_one _ (by omega), h1, hp, hq,
      LinkDiagram.wrtValue, if_neg (by omega), hK.bracketEval_kirbyJones,
      hK'.bracketEval_kirbyJones, (colouredStabilizer_eq_kirbyBracket_curl _ _).1,
      (colouredStabilizer_eq_kirbyBracket_curl _ _).2]
  obtain ⟨P, o, f, hP⟩ := exists_isFramedDiagramOfSphere L
  constructor
  · refine fun s => ⟨?_, fun h => ?_⟩
    · rintro ⟨-, P', o', f', hP', rfl⟩
      exact (key P' o' f' hP').1
    · exact h ▸ (key P o f hP).1 ▸ isLinkSum_of_isFramedDiagramOfSphere hP hr
  · refine fun t => ⟨?_, fun h => ?_⟩
    · rw [isLinkValue_iff_of_two_le hr]
      rintro ⟨P', o', f', hP', rfl⟩
      exact (key P' o' f' hP').2
    · exact h ▸ (key P o f hP).2 ▸ isLinkValue_of_isFramedDiagramOfSphere hP hr

end WRT

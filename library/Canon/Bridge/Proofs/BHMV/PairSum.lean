/-
The invariant of a pair read from a framed diagram as a threaded bracket of a link in space.
-/
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.KnotPolynomial.ColoredBracket
import Canon.Bridge.Proofs.KnotPolynomial.LinkColours
import Canon.Bridge.Proofs.WRT.DrawnBracket
import Canon.Bridge.Proofs.WRT.MarkedLinking
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.WRT.Pair
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationFunctional

/-!
# The pair formula on a diagram as a threaded bracket

On a diagram of a framed link in space whose components are divided into surgery and link
components, the formula `WRT.pairDiagramValue` is, at the same unit, the normalised bracket of
the framed link threaded with the Kirby colour of the level on the surgery components and with
the core on the others.  The constants `η` and `κ` are those of `Canon.LinkDiagram`.

## Main results

* `Matrix.signature_map_intCast`: the signature of a symmetric integer matrix by eigenvalues and
  by definite subspaces.
* `WRT.multiBracketAt_twisted_eq_threadValue`: colours with twists on a code as a threaded bracket.
* `WRT.kappa_eq_bhmvKappa`: the constants `κ` agree.
* `WRT.pairDiagramValue_eq_threadValue`: the formula of a pair as a threaded bracket.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The eigenvalue signature of a symmetric integer matrix is the signature of its form. -/
theorem signature_map_intCast (A : Matrix m m ℤ) (hA : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℝ)).signature = Canon.IntegralForm.signature A := by
  obtain ⟨hp, hn⟩ := posInertia_eq_sigPos_toQuadraticForm (A.map (Int.cast : ℤ → ℝ)) (hA.map _)
  rw [signature, hp, hn]
  rfl

end Matrix

namespace Canon.Skein.SpaceBracket

open LaurentPolynomial FrameParity

/-- At a unit a change of the framings multiplies the bracket threaded with Chebyshev colours by
the twist factors of the colours to the changes of the framing numbers. -/
theorem threadValue_natColour_of_framing {R : Type*} [CommRing R] (A : Rˣ) (K : Canon.Link)
    {f g : Fin K.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ j, IsFraming (K.curve j) (f j)) (hg : ∀ j, IsFraming (K.curve j) (g j))
    (m : Fin K.numComponents → ℕ) :
    threadValue A (⟨K, g, hg⟩ : SpatialFramedLink).toFramedLink
        (fun j : Fin K.numComponents => Polynomial.Chebyshev.S R (m j : ℤ)) =
      (∏ j, ((WRT.twistFactor A (m j) ^
        ((⟨K, g, hg⟩ : SpatialFramedLink).framingNumber j -
          (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber j) : Rˣ) : R)) *
        threadValue A (⟨K, f, hf⟩ : SpatialFramedLink).toFramedLink
          (fun j : Fin K.numComponents => Polynomial.Chebyshev.S R (m j : ℤ)) := by
  have hA : Units.map (evalAt A : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit = A :=
    Units.ext (by simp [evalAt_T])
  have e : ∀ (L : FramedLink (𝓡 3) E3) (k : Fin L.numComponents → ℤ),
      threadValue A L (fun j => Polynomial.Chebyshev.S R (k j)) =
        evalAt A (threadValue (isUnit_T (R := ℤ) 1).unit L
          fun j => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (k j)) :=
    fun L k => by rw [← threadValue_map, hA]; simp [Polynomial.Chebyshev.map_S]
  refine (e _ _).trans ((congrArg (evalAt A)
    (threadValue_colour_of_framing K hf hg fun j => (m j : ℤ))).trans ?_)
  rw [map_mul, map_prod]
  simp only [WRT.evalAt_twist]
  exact congrArg₂ (· * ·) rfl (e _ _).symm

end Canon.Skein.SpaceBracket

namespace WRT

open Canon Canon.LinkDiagram Canon.Skein Canon.Skein.SpaceBracket Diagram

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-- Combinations of colours with the twists that correct the blackboard framing of a code have
the threaded bracket of the link with the prescribed framings. -/
theorem multiBracketAt_twisted_eq_threadValue {R : Type*} [CommRing R] (A : Rˣ)
    (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf K) (e : P.Component ≃ Fin n)
    (he : ∀ d, e (P.componentOf d) = comp d) {f : P.Component → ℤ}
    {g : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ j, Canon.IsFraming (K.toPeriodOne.curve j) (g j)}
    (hf : ∀ a, (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber (e a) = f a)
    {ι : Type*} [Fintype ι] (v : Fin n → ι → R) (m : Fin n → ι → ℕ) :
    LinkPoly.multiBracketAt A P (fun a => ∑ x, Polynomial.C (v (e a) x *
        ((twistFactor A (m (e a) x) ^ (f a - P.linking o a a) : Rˣ) : R)) *
          Chebyshev.S R (m (e a) x : ℤ)) =
      threadValue A (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin n => ∑ x, v i x • Chebyshev.S R (m i x : ℤ) := by
  classical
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
  let F₀ : SpatialFramedLink := K.toPeriodOne.blackboard W.generic.immersed
  have hlk : ∀ a, P.linking o a a = F₀.framingNumber (e a) := fun a =>
    (hm.framingNumber_blackboard hD e he _ a).symm
  rw [LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ]
  refine Eq.trans ?_ (threadValue_sum A
    (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink v
    fun (i : Fin n) x => Chebyshev.S R (m i x : ℤ)).symm
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)) _ _ fun φ => ?_
  let ν : Fin n → ℕ := fun i => m i (φ (e.symm i))
  have hb : LinkPoly.multiBracketAt A P (fun a => Chebyshev.S R (m (e a) (φ a) : ℤ)) =
      threadValue A F₀.toFramedLink fun i : Fin n => Chebyshev.S R (ν i : ℤ) := by
    refine Eq.trans ?_
      ((LinkPoly.cableBracketsAgree_of_componentEquiv P hκ).multiBracketAt_chebyshev
      A fun x => (ν (W.componentEquiv x) : ℤ)) |>.trans
        ((W.evalAt_coloredBracket_eq_threadValue A _).trans ?_)
    · exact congrArg (LinkPoly.multiBracketAt A P)
        (funext fun a => by rw [hWκ]; simp only [ν, Equiv.symm_apply_apply])
    · exact congrArg (threadValue A F₀.toFramedLink)
        (funext fun i => by rw [W.componentEquiv.apply_symm_apply])
  rw [hb]
  refine Eq.trans ?_ (congrArg (_ * ·) (threadValue_natColour_of_framing A K.toPeriodOne
    F₀.isFraming hg ν).symm)
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) ?_ rfl
  refine Eq.trans (Fintype.prod_equiv e _ (fun j : Fin n => v j (φ (e.symm j)) *
    ((twistFactor A (ν j) ^
      ((⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber j -
        F₀.framingNumber j) : Rˣ) : R))
    fun a => ?_) Finset.prod_mul_distrib
  simp only [ν, Equiv.symm_apply_apply, hlk, hf]

/-- The colours of the level are the images of `0, …, (p - 1) / 2 - 1` under `bhmvColour`. -/
theorem levelColours_eq_map (p : ℕ) :
    levelColours p = (Finset.range ((p - 1) / 2)).image (bhmvColour p) := by
  ext k
  rcases Nat.even_or_odd p with hp | hp
  · rw [levelColours, if_pos hp]
    obtain ⟨r, rfl⟩ := hp
    simp only [Finset.mem_range, Finset.mem_image, bhmvColour, if_pos (Even.add_self r)]
    exact ⟨fun h => ⟨k, by omega, rfl⟩, fun ⟨i, h, hi⟩ => by omega⟩
  · rw [levelColours, if_neg (Nat.not_even_iff_odd.2 hp)]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, bhmvColour,
      if_neg (Nat.not_even_iff_odd.2 hp)]
    obtain ⟨r, rfl⟩ := hp
    exact ⟨fun ⟨h, ⟨i, hi⟩⟩ => ⟨i, by omega, by omega⟩,
      fun ⟨i, h, hi⟩ => ⟨by omega, ⟨i, by omega⟩⟩⟩

/-- A sum over the colours of the level is a sum over their indices. -/
theorem sum_levelColours {M : Type*} [AddCommMonoid M] (p : ℕ) (φ : ℕ → M) :
    ∑ k ∈ levelColours p, φ k = ∑ i : Fin ((p - 1) / 2), φ (bhmvColour p i) := by
  rw [levelColours_eq_map, Finset.sum_image, Finset.sum_range]
  intro i _ j _ h
  simp only [bhmvColour] at h
  split_ifs at h <;> omega

/-- The twisted colour of the level as a sum over the indices of its colours. -/
theorem twistedColor_levelColours (p : ℕ) (a : ℂˣ) (d : ℤ) :
    twistedColor a (levelColours p) d = ∑ i : Fin ((p - 1) / 2),
      C (bracketEval a (unknotColourValue (bhmvColour p i)) *
        ((twistFactor a (bhmvColour p i) ^ d : ℂˣ) : ℂ)) *
          Chebyshev.S ℂ (bhmvColour p i : ℤ) := by
  rw [twistedColor, sum_levelColours]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show bracketEval a (unknotColourValue (bhmvColour p i)) = _ from
    LinkPoly.eval₂_unknotColourValue a _]

/-- The constant `η` at a level is that of the invariants of pairs. -/
theorem eta_eq_so3Eta (p : ℕ) (A : ℂˣ) : eta p A = Canon.LinkDiagram.so3Eta p A := by
  simp [eta, Canon.LinkDiagram.so3Eta, inv_pow]

/-- The constant `κ` at a level is that of the invariants of pairs. -/
theorem kappa_eq_bhmvKappa (p : ℕ) (A : ℂˣ) : kappa p A = Canon.LinkDiagram.bhmvKappa p A := by
  rw [kappa, eta_eq_so3Eta, bhmvKappa, bracketEval_pairBracket_curl, colouredStabilizer,
    twistedColor_levelColours, eval_finsetSum, Finset.sum_range]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← bracketEval_curl_colour, eval_mul, eval_C, map_mul, coloredBracket_curl]
  generalize bhmvColour p i = n
  simp only [map_mul, show bracketEval A (unknotColourValue n) = _ from
    LinkPoly.eval₂_unknotColourValue A n]
  rw [bracketEval_T, show bracketEval A (LaurentPolynomial.C ((n : ℤ).negOnePow : ℤ)) =
        (((n : ℤ).negOnePow : ℤ) : ℂ) from LaurentPolynomial.eval₂_C _ _ _,
    Int.coe_negOnePow_natCast, twistFactor, zpow_one,
    show (n : ℤ) * n + 2 * n = ((n * (n + 2) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  push_cast
  ring

variable {k l : ℕ}

/-- The formula of a pair on a diagram of a link in space is the normalised bracket of the link,
with the prescribed framings, threaded with the Kirby colour on the surgery components and the
core on the others. -/
theorem pairDiagramValue_eq_threadValue {D : PlaneDiagram (k + l)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + l)}
    {comp : P.Dart → Fin (k + l)} (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf K)
    (e : P.Component ≃ Fin (k + l)) (he : ∀ d, e (P.componentOf d) = comp d)
    {f : P.Component → ℤ} {c : P.Component → Bool}
    (hc : ∀ a, c a = true ↔ ∃ i : Fin k, e a = Fin.castAdd l i)
    {g : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ j, Canon.IsFraming (K.toPeriodOne.curve j) (g j)}
    (hf : ∀ a, (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber (e a) = f a)
    (p : ℕ) (A : ℂˣ) :
    pairDiagramValue p A P o f c =
      Canon.LinkDiagram.so3Eta p A ^ (1 + k) * Canon.LinkDiagram.bhmvKappa p A ^
          (-(IntegralForm.signature
            ((⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).linkingMatrix.submatrix
            (Fin.castAdd l) (Fin.castAdd l)))) *
        threadValue A (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink
          (Fin.addCases (fun _ : Fin k => levelKirbyColour A p) fun _ => X) := by
  classical
  let F : SpatialFramedLink := ⟨K.toPeriodOne, g, hg⟩
  let B : Matrix (Fin (k + l)) (Fin (k + l)) ℤ := F.linkingMatrix
  let u : {a // c a = true} → Fin k := fun a => ((hc a.1).1 a.2).choose
  have hu : ∀ a, e a.1 = Fin.castAdd l (u a) := fun a => ((hc a.1).1 a.2).choose_spec
  have hu' : Function.Bijective u := by
    refine ⟨fun a b h => Subtype.ext (e.injective ?_), fun i => ?_⟩
    · rw [hu, hu, h]
    · refine ⟨⟨e.symm (Fin.castAdd l i), (hc _).2 ⟨i, e.apply_symm_apply _⟩⟩,
        Fin.castAdd_injective k l ?_⟩
      rw [← hu, Equiv.apply_symm_apply]
  have hmat : (framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val = (B.submatrix (Fin.castAdd l) (Fin.castAdd l)).submatrix u u := by
    ext a b
    show (if a.1 = b.1 then f a.1 else P.linking o a.1 b.1) =
      F.linkingMatrix (Fin.castAdd l (u a)) (Fin.castAdd l (u b))
    rw [← hu, ← hu]
    rcases eq_or_ne a.1 b.1 with h | h
    · rw [h, if_pos rfl]
      exact ((dif_pos rfl).trans (hf _)).symm
    · rw [if_neg h, hm.linking_eq_linkingNumber hD e he h]
      exact (dif_neg (e.injective.ne h)).symm
  have hsig : (((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
        IntegralForm.signature (B.submatrix (Fin.castAdd l) (Fin.castAdd l)) := by
    have h := Matrix.signature_map_intCast (B.submatrix (Fin.castAdd l) (Fin.castAdd l))
      (Matrix.IsSymm.submatrix F.isSymm_linkingMatrix (Fin.castAdd l))
    rw [← h, Matrix.signature, Matrix.signature, hmat, ← Matrix.submatrix_map,
      show u = ⇑(Equiv.ofBijective u hu') from rfl,
      Matrix.posInertia_submatrix_equiv, Matrix.negInertia_submatrix_equiv]
  rw [pairDiagramValue, hsig, eta_eq_so3Eta, kappa_eq_bhmvKappa,
    Fintype.card_of_bijective hu', Fintype.card_fin]
  congr 1
  let N := (p - 1) / 2
  let v : Fin (k + l) → Option (Fin N) → ℂ := fun i =>
    Fin.addCases
      (fun _ : Fin k => fun x => x.elim 0 fun b => bracketEval A
        (unknotColourValue (bhmvColour p b)))
      (fun _ => fun x => x.elim 1 0) i
  let w : Option (Fin N) → ℕ := fun x => x.elim 1 fun b => bhmvColour p b
  refine Eq.trans (congrArg (LinkPoly.multiBracketAt A P) (funext fun a => ?_))
    ((multiBracketAt_twisted_eq_threadValue A hm hD e he hf v fun _ => w).trans
      (congrArg (threadValue A F.toFramedLink) (funext fun i => ?_)))
  · rw [Fintype.sum_option]
    by_cases h : c a = true
    · obtain ⟨i, hi⟩ := (hc a).1 h
      simp [h, hi, v, w, twistedColor_levelColours, N]
    · obtain ⟨j, hj⟩ : ∃ j, e a = Fin.natAdd k j := by
        refine Fin.addCases (motive := fun i => e a = i → ∃ j, e a = Fin.natAdd k j)
          (fun i hi => absurd ((hc a).2 ⟨i, hi⟩) h) (fun j hj => ⟨j, hj⟩) (e a) rfl
      simp [h, hj, v, w]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [v, w, N, Fintype.sum_option, levelKirbyColour_eq_sum, Finset.sum_range]
    · simp [v, w, Fintype.sum_option]

end WRT

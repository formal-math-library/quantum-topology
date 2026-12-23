/-
The bracket of the normalised trace and the threaded bracket of a framed link in space.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.Bridge.Proofs.WRT.ColouredBracket
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.WRT.LinkTrace

/-!
# The bracket of the normalised trace as a threaded bracket

The bracket `WRT.traceBracket` of a diagram of a link with labelled components is, for every
framing fields with the prescribed framing numbers, the bracket in space of the link threaded by
the Kirby colour of level `2r` on the surgery components and by the Chebyshev polynomials of the
colours on the others.

## Main results

* `Canon.LinkDiagram.Drawing.threadValue_eq_evalAt_coloredBracket`: threaded Chebyshev
  polynomials of a link with any framings.
* `WRT.traceBracket_eq_threadValue`: the bracket of the trace.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Canon.LinkDiagram

open Skein.SpaceBracket

variable {E : LinkDiagram} {L : Link}

/-- The bracket of a link with framings, threaded by Chebyshev polynomials, is the coloured
bracket of a diagram drawn on it times the twists of the colours to the changes of framing. -/
theorem Drawing.threadValue_eq_evalAt_coloredBracket (W : E.Drawing L) {R : Type*} [CommRing R]
    (A : Rˣ) {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ j, IsFraming (L.curve j) (g j)) (m : Fin L.numComponents → ℤ) :
    threadValue A (⟨L, g, hg⟩ : SpatialFramedLink).toFramedLink
        (fun j : Fin L.numComponents => Polynomial.Chebyshev.S R (m j)) =
      (∏ x, evalAt A (((((-1 : ℤ[T;T⁻¹]ˣ) ^ m (W.componentEquiv x)) *
          (isUnit_T (R := ℤ) 1).unit ^
            (m (W.componentEquiv x) * m (W.componentEquiv x) + 2 * m (W.componentEquiv x))) ^
          ((⟨L, g, hg⟩ : SpatialFramedLink).framingNumber (W.componentEquiv x) -
            E.selfWrithe x) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) *
        evalAt A (E.coloredBracket fun x => m (W.componentEquiv x)) := by
  classical
  set V : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hV
  let F₀ : SpatialFramedLink := L.blackboard W.generic.immersed
  have hE : E.RepresentsFramed F₀ :=
    ⟨L, W.toVisits.isProjectionOf, SpatialFramedLink.isIsotopic_refl _⟩
  have hvia : F₀.IsIsotopicVia F₀ (Equiv.refl (Fin L.numComponents)) :=
    ⟨.refl, fun _ => .id, fun _ _ => rfl, fun i => by
      simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
        ContinuousLinearMap.coe_id', id_eq]
      exact (F₀.isFraming i).homotopic_refl⟩
  have hcable : ∀ j : Fin F₀.numComponents → ℕ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ N, F₀.IsParallelLink j ε N → (E.cable (j ∘ W.componentEquiv)).Represents N := by
    intro j
    have h := W.eventually_cable_represents (F := F₀) (e := Equiv.refl (Fin L.numComponents))
      hvia j
    have he : j ∘ ⇑(W.componentEquiv.trans (Equiv.refl (Fin L.numComponents))) =
        j ∘ ⇑W.componentEquiv := rfl
    exact he ▸ h
  have h₀ : ∀ (j : Fin L.numComponents → ℕ) (P : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      F₀.toFramedLink.IsParallelCopies j P →
        evalAt V (E.cable (j ∘ W.componentEquiv)).kauffmanBracket = linkValue V P :=
    fun j P hP => hE.evalAt_cable_eq (F := F₀) V W.componentEquiv
      (W.toVisits.doubledLinkingMatrix_eq W.componentEquiv W.componentEquiv_componentAt) hcable j hP
  have e₀ : evalAt V (E.coloredBracket fun x => m (W.componentEquiv x)) =
      threadValue V F₀.toFramedLink
        fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i) := by
    have h := evalAt_decoratedBracket_eq_threadValue (F := F₀) V W.componentEquiv h₀
      fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℤ (m i)
    simp only [Polynomial.Chebyshev.map_S] at h
    exact h
  rw [evalAt, LinkPoly.eval₂_T_one_eq_self] at e₀
  have key := threadValue_colour_of_framing L (f := F₀.framing) (g := g) F₀.isFraming hg m
  have hA : Units.map (evalAt A : ℤ[T;T⁻¹] →* R) V = A := Units.ext (by simp [evalAt, hV])
  have e : ∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (k : Fin K.numComponents → ℤ),
      threadValue A K (fun j => Polynomial.Chebyshev.S R (k j)) =
        evalAt A (threadValue V K fun j => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (k j)) :=
    fun K k => by rw [← threadValue_map, hA]; simp [Polynomial.Chebyshev.map_S]
  refine (e _ _).trans ((congrArg (evalAt A) key).trans ?_)
  rw [map_mul, map_prod]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv W.componentEquiv _ _ fun x => ?_).symm
    (congrArg (evalAt A) e₀.symm)
  rw [W.selfWrithe_eq_framingNumber]
  rfl

end Canon.LinkDiagram

namespace WRT

open Canon Canon.LinkDiagram Canon.Skein Canon.Skein.SpaceBracket Diagram

/-- The bracket of the normalised trace on a marked diagram of a link in space is the threaded
bracket of the link with any framings that have the prescribed numbers. -/
theorem traceBracket_eq_threadValue {P : PD} {o : P.Orientation} {n k : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + k)}
    {D : PlaneDiagram (n + k)} {comp : P.Dart → Fin (n + k)} {par : P.Dart → ℝ}
    (hD : D.IsProjectionOf K) (hm : P.IsMarking o D comp par)
    {lab : P.Component → Fin (n + k)} (hlab : Function.Bijective lab)
    (hcomp : ∀ d, lab (P.componentOf d) = comp d)
    {g : Fin (n + k) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ j, IsFraming (K.toPeriodOne.curve j) (g j)) {f : Fin (n + k) → ℤ}
    (hf : ∀ i, (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber i = f i)
    (A : ℂˣ) {r : ℕ} (hr : 2 ≤ r) (c : Fin k → ℕ) :
    traceBracket A r P o lab f c =
      threadValue A (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin (n + k) => Fin.addCases (motive := fun _ => Polynomial ℂ)
          (fun _ => levelKirbyColour A (2 * r))
          (fun j => Polynomial.Chebyshev.S ℂ ((c j : ℤ) - 1)) i := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, r = N + 2 := ⟨r - 2, by omega⟩
  let e : P.Component ≃ Fin (n + k) := Equiv.ofBijective lab hlab
  obtain ⟨V, hVc⟩ := hm.exists_visits_toLinkDiagram hD
  let W : (P.toLinkDiagram o).Drawing K.toPeriodOne :=
    ⟨V, ((Finite.equivFin _).trans (finCongr V.free.symm)).symm⟩
  let κ : P.Component ≃ (P.toLinkDiagram o).Component := e.trans W.componentEquiv.symm
  have hWκ : ∀ a, W.componentEquiv (κ a) = e a := fun a =>
    W.componentEquiv.apply_symm_apply _
  have hκ : ∀ d, κ (P.componentOf d) =
      (P.toLinkDiagram o).componentOf ((P.slotDart o).symm d) := fun d => by
    apply W.componentEquiv.injective
    obtain ⟨⟨x, t⟩, rfl⟩ := (P.slotDart o).surjective d
    rw [hWκ, show e (P.componentOf _) = _ from hcomp _, Equiv.symm_apply_apply, ← hVc,
      PD.isOver_slotDart]
    refine Eq.trans ?_ ((W.componentEquiv_componentAt _).symm.trans
      (congrArg W.componentEquiv ((P.toLinkDiagram o).componentAt_visitOfSlot (x, t))))
    refine congrArg (fun v => (V.strand v).1) (Prod.ext rfl ?_)
    fin_cases t <;> rfl
  have hlk : ∀ a, P.linking o a a = (P.toLinkDiagram o).selfWrithe (κ a) := fun a => by
    rw [W.selfWrithe_eq_framingNumber, hWκ]
    exact (hm.framingNumber_blackboard hD e hcomp _ a).symm
  -- the colours as combinations of Chebyshev polynomials
  let w : Fin (n + k) → Fin (N + 1) → ℂ := Fin.addCases
    (fun _ b => bracketEval A (unknotColourValue (b : ℕ)))
    (fun j b => if b = 0 ∧ c j ≠ 0 then 1 else 0)
  let m : Fin (n + k) → Fin (N + 1) → ℕ := Fin.addCases (fun _ b => b) (fun j _ => c j - 1)
  have hcol : (fun i : Fin (n + k) => Fin.addCases (motive := fun _ => Polynomial ℂ)
      (fun _ => levelKirbyColour A (2 * (N + 2)))
      (fun j => Polynomial.Chebyshev.S ℂ ((c j : ℤ) - 1)) i) =
      fun i => ∑ b, w i b • Polynomial.Chebyshev.S ℂ ((m i b : ℕ) : ℤ) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [w, m, Fin.addCases_left]
      rw [levelKirbyColour_eq_sum, show (2 * (N + 2) - 1) / 2 = N + 1 by omega, Finset.sum_range]
      simp [bhmvColour]
    · simp only [w, m, Fin.addCases_right]
      rcases Nat.eq_zero_or_pos (c j) with h | h
      · simp [h, Polynomial.Chebyshev.S_neg_one]
      · simp [Nat.pos_iff_ne_zero.1 h, Nat.cast_sub (Nat.succ_le_of_lt h)]
  have hleft' : ∀ s, Fin.addCases (motive := fun _ => Polynomial ℂ)
      (fun _ => twistedColor A (Finset.range (N + 2 - 1)) (f (lab s) - P.linking o s s))
      (fun j => bandColor A (c j) (f (lab s) - P.linking o s s)) (lab s) =
      ∑ b, Polynomial.C (w (lab s) b *
          ((twistFactor A (m (lab s) b) ^ (f (lab s) - P.linking o s s) : ℂˣ) : ℂ)) *
        Polynomial.Chebyshev.S ℂ ((m (lab s) b : ℕ) : ℤ) := fun s => by
    generalize f (lab s) - P.linking o s s = d
    refine Fin.addCases (fun i => ?_) (fun j => ?_) (lab s)
    · simp only [w, m, Fin.addCases_left, twistedColor, show N + 2 - 1 = N + 1 from rfl,
        Finset.sum_range, bracketEval, LinkPoly.eval₂_unknotColourValue]
    · simp only [w, m, Fin.addCases_right, bandColor]
      rcases Nat.eq_zero_or_pos (c j) with h | h
      · simp [h, Polynomial.Chebyshev.S_neg_one]
      · rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
        simp [Nat.pos_iff_ne_zero.1 h, Nat.cast_sub (Nat.succ_le_of_lt h)]
  rw [traceBracket, funext hleft', LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ, hcol]
  refine Eq.trans ?_ (threadValue_sum A
    (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink w
    fun i b => Polynomial.Chebyshev.S ℂ ((m i b : ℕ) : ℤ)).symm
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun φ => ?_
  let ν : Fin (n + k) → ℤ := fun i => (m i (φ (e.symm i)) : ℤ)
  have h1 : ∀ s, ν (e s) = (m (lab s) (φ s) : ℤ) := fun s => by
    simp only [ν, Equiv.symm_apply_apply]
    rfl
  have h2 := W.threadValue_eq_evalAt_coloredBracket A hg ν
  refine Eq.trans ?_ (congrArg _ h2.symm)
  rw [show (fun s => Polynomial.Chebyshev.S ℂ ((m (lab s) (φ s) : ℕ) : ℤ)) =
      fun s => Polynomial.Chebyshev.S ℂ ((fun x => ν (W.componentEquiv x)) (κ s)) from
    funext fun s => by simp only [hWκ, h1]]
  refine (congrArg₂ (· * ·) Finset.prod_mul_distrib
    ((LinkPoly.cableBracketsAgree_of_componentEquiv P hκ).multiBracketAt_chebyshev A
      fun x => ν (W.componentEquiv x))).trans ?_
  rw [mul_assoc]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ rfl)
  · refine Fintype.prod_equiv e _ _ fun s => ?_
    simp [Equiv.arrowCongr]
    rfl
  · rw [← κ.prod_comp]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hWκ, h1, evalAt_twist, hlk]
    exact congrArg (fun q : ℤ => ((twistFactor A _ ^ (q - _) : ℂˣ) : ℂ)) (hf (e s)).symm

end WRT

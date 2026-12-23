/-
The coloured Jones function of a framed link as a threaded bracket in space.
-/
import Canon.Bridge.Proofs.Braid.ClosedLinkVia
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.KnotPolynomial.BraidJones
import Canon.Bridge.Proofs.KnotPolynomial.ColouredTrace
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.ColoredJones.MultilinearExtension
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ComponentWrithe
import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Canon.Lemmas.ColoredJones.Existence
import Canon.Lemmas.ColoredJones.OneColour
import Canon.Lemmas.Knot.FramedComponent
import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingFramed
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram

/-!
# The coloured Jones function of a framed link in the two parts of the library

The coloured Jones function of a framed link is the quantum trace of a word with that framed
closed braid.  Read at `T = A⁻¹`, it is the bracket at `A` of the framed link threaded with the
Chebyshev polynomials of the colours, times the sign `(-1) ^ (n (f + 1))` for each component of
colour `n + 1` and framing `f`.

## Main results

* `Knot.FramedLink.exists_isLabelledClosure_linkFunction`: the braid, with its labels.
* `Canon.BraidGroup.IsLabelledClosure.exists_componentEquiv_axisComponent`: its diagram, with the
  components matched along the axis.
* `Knot.FramedLink.invert_linkFunction_eq_threadValue`: the threaded bracket.
-/

noncomputable section

open scoped Manifold
open Real LaurentPolynomial

namespace Diagram.PlaneDiagram

/-- The framing numbers of the vertical field on a link are the writhes of its diagram. -/
theorem IsProjectionOf.framingNumber_eq_finsum {n : ℕ}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PlaneDiagram n}
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) (i : Fin n) :
    K.toPeriodOneFramed.framingNumber i = ∑ᶠ q ∈ D.overCrossings i i, D.localWrithe q := by
  have i1 : K.IsotopicB (Diagram.horizontalFramed K.toLink hD.deriv_horizontal) := by
    have h := hD.blackboard_isotopic_horizontalFramed
    have hK : K = Knot.FramedLink.blackboard K.toLink Diagram.vertical hD.vertical_ne_smul_deriv :=
      hb.eq_blackboard
    rwa [← hK] at h
  obtain ⟨ε₁, hε₁, h1⟩ := hD.exists_pos_linkingIntegral_pushoff_eq
    (K := Diagram.horizontalFramed K.toLink hD.deriv_horizontal)
    (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩) i
  obtain ⟨ε₂, hε₂, h2⟩ := i1.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₃, hε₃, h3⟩ := K.exists_forall_linkingIntegral_pushoff_eq_framingNumber
  have h0 : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  have e1 := h1 _ h0 (min_le_left _ _)
  have e2 := h2 _ h0 ((min_le_right _ _).trans (min_le_left _ _)) i
  have e3 := (h3 _ h0 ((min_le_right _ _).trans (min_le_right _ _)) i).1
  rw [← e2, e3] at e1
  exact_mod_cast mul_left_cancel₀ (by positivity : (4 * π : ℝ) ≠ 0) e1

end Diagram.PlaneDiagram

namespace Canon.BraidGroup.IsLabelledClosure

open Skein.SpaceBracket BraidWord RankOneBridge Canon.MelvinMorton

variable {m : ℕ} {w : BraidWord m} {F : SpatialFramedLink} {g : Fin m → Fin F.numComponents}

/-- The diagram of the closure of a touched word has its components matched with those of each
labelled closure so that the component at a position goes to the label of the position, writhes
are framing numbers and coloured brackets are threaded brackets. -/
theorem exists_componentEquiv_axisComponent (h : IsLabelledClosure (ofWord w) F g)
    (hw : ∀ p, IsTouched w p) :
    ∃ κ : w.closureDiagram.Component ≃ Fin F.numComponents,
      (∀ p, κ (axisComponent hw p) = g p) ∧
      (∀ x, w.closureDiagram.selfWrithe x = F.framingNumber (κ x)) ∧
      ∀ c : Fin F.numComponents → ℤ,
        w.closureDiagram.coloredBracket (c ∘ κ) =
          threadValue (isUnit_T (R := ℤ) 1).unit F.toFramedLink
            fun i => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i) := by
  classical
  obtain ⟨hg, e, hvia, he⟩ := h.exists_closedLink_isIsotopicVia
  obtain ⟨-, place, hs, hl⟩ := w.exists_labelsPositions_closedLink
  let V : w.closureDiagram.Visits w.closedLink := hs.visits hg
  let W : w.closureDiagram.Drawing w.closedLink :=
    ⟨V, ((Finite.equivFin _).trans (finCongr V.free.symm)).symm⟩
  have hD : w.closureDiagram.RepresentsFramed F :=
    ⟨w.closedLink, V.isProjectionOf, e, hvia⟩
  set κ := W.componentEquiv.trans e
  have hlk : ∀ x y, w.closureDiagram.doubledLinkingMatrix x y =
      2 * F.linkingMatrix (κ x) (κ y) := fun x y =>
    (W.toVisits.doubledLinkingMatrix_eq W.componentEquiv W.componentEquiv_componentAt x y).trans
      (congrArg (2 * ·) (hvia.linkingMatrix_eq _ _).symm)
  refine ⟨κ, fun p => ?_, fun x => ?_, fun c => ?_⟩
  · have hv : W.componentEquiv (axisComponent hw p) = (place (edgeAt hw 0 p)).1 :=
      W.componentEquiv_componentAt _
    have hpos := visitPos_edgeAt hw 0 p
    have hslot : w.slotPos ((edgeAt hw 0 p).1,
        w.closureDiagram.inSlot (edgeAt hw 0 p).1 (edgeAt hw 0 p).2) = p := by
      have ht := touches_visitPos w (edgeAt hw 0 p)
      rw [hpos] at ht
      rw [← slotPos_inSlot, hpos]
      exact slotPos_slotOf ht false
    have hfirst := hl.1 (edgeAt hw 0 p).1 (edgeAt hw 0 p).2 fun c' hc' ht => by
      rw [hslot] at ht
      have hf : crossingFrom hw 0 p = (edgeAt hw 0 p).1 := rfl
      rw [← hf, crossingFrom, dif_pos ⟨c', Nat.zero_le _, ht⟩] at hc'
      exact Fin.find_min _ hc' ⟨Nat.zero_le _, ht⟩
    rw [hslot] at hfirst
    exact (congrArg e (hv.trans hfirst.symm)).trans (he p)
  · refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [← LinkDiagram.doubledLinkingMatrix_self, hlk, SpatialFramedLink.linkingMatrix, dif_pos rfl]
  · have hκ := fun j : Fin F.numComponents → ℕ => W.eventually_cable_represents hvia j
    have := LinkDiagram.evalAt_decoratedBracket_eq_threadValue (isUnit_T (R := ℤ) 1).unit κ
      (fun j _ hP => hD.evalAt_cable_eq _ κ hlk hκ j hP) fun i => Polynomial.Chebyshev.S ℤ (c i)
    simp only [Polynomial.Chebyshev.map_S] at this
    exact ((evalAt_variable _).symm.trans this)

end Canon.BraidGroup.IsLabelledClosure

namespace Knot.FramedLink

open Canon.Skein.SpaceBracket

variable {p : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p)

/-- The coloured Jones function of a framed link is the quantum trace of a word of a braid of
which the framed link is a labelled closure, the strand in each position coloured by its label. -/
theorem exists_isLabelledClosure_linkFunction :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (c : Fin m → Fin p),
      (Canon.BraidGroup.ofWord w).IsLabelledClosure K.toPeriodOneFramed c ∧
        ∀ n, ColoredJones.linkFunction K n = ColoredJones.quantumTraceB w fun k => n (c k) := by
  obtain ⟨m, w, K₁, c, ⟨f, hf⟩, hb, hiso, -, hslot, hJ⟩ :=
    (ColoredJones.IsColoredJonesFunction.existsUnique K).choose_spec.1
  obtain ⟨v, hv, g, hg, hF, hnum⟩ := hf.exists_isLabelledClosure
  have hgc : g = c := funext fun k => by
    obtain ⟨t, ht⟩ := ColoredJones.exists_apply_eq_of_isClosedBraidFrom hf (hg k)
    obtain ⟨t', ht'⟩ := hslot k
    exact (K₁.toLink.injective (ht.trans ht'.symm : K₁.toLink (g k) t = K₁.toLink (c k) t')).1
  subst hgc
  refine ⟨m, w, g, ?_, fun n => hJ n⟩
  have hlab : ∀ k, g (Braid.strandPerm w k) = g k := fun k =>
    (hf.1 k).unique ((hg _).trans (Equiv.Perm.SameCycle.refl _ k).apply_left) (hg k)
  have hgf : ∀ i, g (f i) = i := fun i =>
    (hf.1 (f i)).unique (hg (f i)) (Equiv.Perm.SameCycle.refl _ _)
  let F₁ : Canon.SpatialFramedLink := ⟨K₁.toLink.toPeriodOne, v, hv⟩
  have hn : ∀ i : Fin p, K₁.toPeriodOneFramed.framingNumber i = F₁.framingNumber i := fun i => by
    rw [hnum i, Braid.linkingMatrix_self_eq_weightedExponent hf.1 hlab hgf i,
      hf.isProjectionOf_planeDiagram.framingNumber_eq_finsum hb i]
    refine Eq.trans ?_ ((congrArg (fun φ => Braid.weightedExponent φ w g)
      (funext₂ fun x y => ?_ : (fun x y => if x = i ∧ y = i then (1 : ℤ) else 0) =
        fun x y => if x = y then (if x = i then 1 else 0) else 0)).trans
      (hf.weightedExponent_diag hf.isProjectionOf_planeDiagram hlab hgf
        fun x => if x = i then 1 else 0)).symm
    · simp
    · by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_neg hxy, if_neg fun h => hxy (h.1.trans h.2.symm)]
  have h1 : F₁.IsIsotopicVia K₁.toPeriodOneFramed (Equiv.refl (Fin p)) :=
    Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := F₁)
      (G := K₁.toPeriodOneFramed) (Equiv.refl (Fin p)) Canon.AmbientIsotopy.refl (fun _ => .id)
      (fun _ _ => rfl) hn
  obtain ⟨w', hw', L, hL, strand, e, hs, hl, he⟩ := hF
  refine ⟨w', hw', L, hL, strand, e.trans (Equiv.refl (Fin p)), hs, hl,
    (he.trans h1).trans hiso.isIsotopicVia_toPeriodOneFramed⟩

/-- The coloured Jones function at `T = A⁻¹` is, up to the sign of the colours and framings, the
bracket of the framed link threaded with the colours. -/
theorem invert_linkFunction_eq_threadValue (n : Fin p → ℕ) :
    invert (ColoredJones.linkFunction K fun i => n i + 1) =
      C (∏ i, (((n i : ℤ) * (K.toPeriodOneFramed.framingNumber i + 1)).negOnePow : ℤ)) *
        threadValue (isUnit_T (R := ℤ) 1).unit K.toPeriodOneFramed.toFramedLink
          (fun i : Fin p => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n i : ℤ)) := by
  classical
  obtain ⟨m, w, c, hC, hJ⟩ := K.exists_isLabelledClosure_linkFunction
  rw [hJ]
  have hsame : ∀ q, c (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) q) = c q := fun q =>
    (hC.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- at most one strand
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    have : Subsingleton (Fin m) := ⟨fun a b => Fin.ext (by omega)⟩
    have hp : Subsingleton (Fin p) := hC.surjective.subsingleton
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, n i = N := by
      rcases isEmpty_or_nonempty (Fin p) with h | ⟨⟨i₀⟩⟩
      · exact ⟨0, fun i => isEmptyElim i⟩
      · exact ⟨n i₀, fun i => congrArg n (Subsingleton.elim i i₀)⟩
    obtain ⟨hg, e, hvia, -⟩ := hC.exists_closedLink_isIsotopicVia
    have hD : (Canon.BraidWord.closureDiagram ([] : Canon.BraidWord m)).RepresentsFramed
        K.toPeriodOneFramed :=
      ⟨_, Canon.BraidWord.isProjectionOf_closedLink _, e, hvia⟩
    obtain ⟨κ, hlk, hκ⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
    have hf : ∀ i : Fin p, K.toPeriodOneFramed.framingNumber i = 0 := fun i => by
      obtain ⟨x, rfl⟩ := κ.surjective i
      have := (Canon.LinkDiagram.doubledLinkingMatrix_self _ x).symm.trans (hlk x x)
      rw [Canon.SpatialFramedLink.linkingMatrix, dif_pos rfl] at this
      have h0 : (Canon.BraidWord.closureDiagram ([] : Canon.BraidWord m)).selfWrithe x = 0 := by
        have : IsEmpty (Fin (Canon.BraidWord.closureDiagram
          ([] : Canon.BraidWord m)).numCrossings) := Fin.isEmpty'
        simp [Canon.LinkDiagram.selfWrithe]
      omega
    have hb := (Canon.evalAt_variable _).symm.trans (hκ fun i => (N : ℤ))
    simp only [Function.comp_def] at hb
    have hnil := ColoredJones.coloredBracket_closureDiagram_nil (m := m) (N + 1)
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by push_cast; ring] at hnil
    have hp' : m = p := by
      have hcard := Fintype.card_of_bijective (f := c)
        ⟨fun a b _ => Subsingleton.elim a b, hC.surjective⟩
      simpa using hcard
    simp only [hN, hf, zero_add, mul_one] at hb ⊢
    rw [ColoredJones.quantumTrace_const_eq_framed]
    refine Eq.trans ?_ (congrArg (fun b => C (∏ _x : Fin p, ((N : ℤ).negOnePow : ℤ)) * b) hb)
    rw [hnil, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
      ← map_mul, ← hp', ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    have hu : (((N : ℤ).negOnePow) ^ m * ((N : ℤ) * m).negOnePow : ℤˣ) = 1 := by
      rw [Int.negOnePow_def, Int.negOnePow_def, ← zpow_natCast, ← zpow_mul, ← zpow_add,
        Even.neg_one_zpow ⟨(N : ℤ) * m, rfl⟩]
    rw [hu, Units.val_one, map_one, one_mul]
  · -- an ascending word that touches every position
    set w' := Canon.BraidWord.cancellingPairs m ++ w with hw'def
    obtain ⟨hof, -⟩ := Canon.BraidWord.ofWord_cancellingPairs_append w
    have ht : ∀ q, Canon.BraidWord.IsTouched w' q :=
      Canon.BraidWord.isTouched_cancellingPairs_append hm w
    have hC' : (Canon.BraidGroup.ofWord w').IsLabelledClosure K.toPeriodOneFramed c := by
      rw [hof]; exact hC
    have hmk : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w') :=
      (Braid.ofWord_eq_presentedGroup_mk w).symm.trans
        (hof.symm.trans (Braid.ofWord_eq_presentedGroup_mk w'))
    have hcol : ∀ v : List (Fin (m - 1) × Bool), Canon.BraidGroup.ofWord v =
        Canon.BraidGroup.ofWord w → ColoredJones.colourAfter v c = c := fun v hv => by
      refine (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord v)).surjective.injective_comp_right
        ((ColoredJones.colourAfter_comp_toPerm v c).trans ?_)
      rw [hv]
      exact (funext hsame).symm
    obtain ⟨κ, hax, hself, hbr⟩ := Canon.BraidGroup.IsLabelledClosure.exists_componentEquiv_axisComponent hC' ht
    have hframed := Canon.BraidWord.framedColoredJones_eq_braidValue ht (by omega)
      (Canon.BraidWord.isAscending_cancellingPairs_append w) fun x => n (κ x) + 1
    have htrace : invert (ColoredJones.quantumTraceB w fun k => n (c k) + 1) =
        Canon.BraidWord.braidValue Canon.laurentVariable w'
          (Canon.RankOneBridge.axisComponent ht) fun x => n (κ x) + 1 := by
      apply Canon.QHolonomicity.intLaurentToRatFunc_injective
      have hax' : (fun k => n (c k) + 1) =
          (fun x => n (κ x) + 1) ∘ Canon.RankOneBridge.axisComponent ht := funext fun k => by
        rw [Function.comp_apply, hax]
      have haxis : ColoredJones.colourAfter w' (Canon.RankOneBridge.axisComponent ht) =
          Canon.RankOneBridge.axisComponent ht := by
        refine κ.injective.comp_left ?_
        show κ ∘ ColoredJones.colourAfter w' _ = κ ∘ _
        rw [← ColoredJones.colourAfter_comp, show κ ∘ Canon.RankOneBridge.axisComponent ht = c from
          funext hax]
        exact hcol w' hof
      rw [ColoredJones.quantumTrace_congr hmk _ ?_, ← ColoredJones.toA_apply, hax',
        ColoredJones.intLaurentToRatFunc_braidValue _ _ _ haxis]
      rw [show (fun k => n (c k) + 1) = (fun i => n i + 1) ∘ c from rfl,
        ColoredJones.colourAfter_comp, hcol w rfl]
    rw [htrace, ← hframed, Canon.LinkDiagram.framedColoredJones]
    have hcast : (fun x => (((n (κ x) + 1 : ℕ) : ℤ)) - 1) = (fun i => (n i : ℤ)) ∘ κ :=
      funext fun x => by simp
    rw [hcast]
    refine congrArg₂ (fun a b => C a * b) ?_ (hbr fun i : Fin p => (n i : ℤ))
    refine Fintype.prod_equiv κ _ _ fun x => ?_
    rw [hself x]
    push_cast
    ring_nf

end Knot.FramedLink

end

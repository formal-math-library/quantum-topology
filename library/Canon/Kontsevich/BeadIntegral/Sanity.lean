/-
Tests for `Canon.Kontsevich.BeadIntegral`: the bead on a wire, its Kontsevich integral and the
wheels factor.
-/
import Canon.Kontsevich.BeadIntegral
import Canon.Kontsevich.FinalFramedTangle.Sanity
import Canon.Kontsevich.UnknotOpen.Sanity
import Canon.Lemmas.Jacobi.Wheeling.Pairing
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.Kontsevich.BeadOnWire
import Canon.Topology.Knot.Tangle.MorseBead

/-!
# Tests for the Kontsevich integral of the bead on a wire and for `Ω'`

* The tangle: it runs along the framed tangle `FramedTangle.morseBeadOnWire`; the bead has one
  maximum of the height and the wire none.
* `H(z; x)`: its symmetrization is the final framed integral of the tangle, and it is the only
  such series; it begins with the empty diagram.
* Degree one: the strut from the wire to the bead with the coefficient `1`, the linking number.
* The wire forgotten: the part of `H(z; x)` without legs on the wire is the Kontsevich integral
  of the unknot, the wheels element.
* `Ω'`: it is the wheels element, so it begins with `1`, has `1/48` times the two-spoked wheel in
  degree two, no terms of odd degree, and is not trivial.
* What is dropped: diagrams with a leg on the wire and diagrams of another mapping degree.
-/

noncomputable section

open scoped Manifold

namespace Kontsevich.BeadIntegralSanity

open Jacobi Jacobi.TangleSpace Set MeasureTheory
open finalFramedTangleIntegral (unframedTerm framedTerm numMaxima height point innerParameters
  parameters IsChord coefficient deframed ofFeet act)
open stringLinkIntegral (humpPower IsFeetOf IsFeetCode feetDiagram isolated selfChords foot)
open BeadOnWire

attribute [local instance] invertibleTwo

/-! ### The tangle -/

/-- The bead on a wire runs along the library's framed bead on a wire, with the same
orientations. -/
theorem beadOnWire_eq_morseBeadOnWire (i j : Fin 1) (s : ℝ) :
    TangleB.beadOnWire.circle i s =
        (fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1, q 2))
          (FramedTangle.morseBeadOnWire.circ (0 : Fin 1) (Circle.exp (2 * Real.pi * s))) ∧
      TangleB.beadOnWire.arc j s =
        (fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1, q 2))
          (FramedTangle.morseBeadOnWire.arc (0 : Fin 1) s) := by
  refine ⟨?_, rfl⟩
  simp [TangleB.beadOnWire, FramedTangle.morseBeadOnWire, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    -Complex.ofReal_mul]

/-! ### The series `H(z; x)` -/

/-- The symmetrization on the bead of `H(z; x)` is the final framed integral of the tangle. -/
theorem symmetrization_beadIntegral (d : ℕ) :
    symmetrizationAt ℂ 1 beadIntegral.kind (finalFramedTangleIntegral.kind 1 1)
        (Or.inr ⟨Or.inr beadIntegral.isCircleBeside.colour, beadIntegral.isCircleBeside.circle⟩)
        beadIntegral.isCircleBeside.same (beadIntegral.1 d)
      = (finalFramedTangleIntegral TangleB.beadOnWire 0).1 d :=
  beadIntegral.symmetrization.apply_symm_apply _

/-- `H(z; x)` is the only series with this symmetrization. -/
theorem eq_beadIntegral_of_symmetrization (H : ℕ → TangleSpace ℂ beadIntegral.kind)
    (h : ∀ d, beadIntegral.symmetrization (H d)
      = (finalFramedTangleIntegral TangleB.beadOnWire 0).1 d) : H = beadIntegral.1 :=
  funext fun d => beadIntegral.symmetrization.injective
    ((h d).trans (symmetrization_beadIntegral d).symm)

/-- `H(z; x)` begins with the empty diagram. -/
theorem beadIntegral_zero :
    beadIntegral.1 0 = of ℂ beadIntegral.kind (TangleDiagram.empty (Fin (1 + 1))) := by
  refine beadIntegral.symmetrization.injective ((symmetrization_beadIntegral 0).trans ?_)
  exact (FinalFramedTangleSanity.term_zero _ _).trans
    (SymmetrizationAtSanity.symmetrizationAt_of_numLegs_le_one
      (Or.inr ⟨Or.inr beadIntegral.isCircleBeside.colour, beadIntegral.isCircleBeside.circle⟩)
      beadIntegral.isCircleBeside.same (TangleDiagram.empty (Fin (1 + 1)))
      (by simp [TangleDiagram.numLegs, TangleDiagram.empty])).symm

/-! ### Forgetting the wire -/

private theorem kind_bead : (finalFramedTangleIntegral.kind 1 1) 1 = SiteKind.circle := rfl

/-- The projection onto the diagrams without legs on the wire, before symmetrization. -/
def forgetWire : TangleSpace ℂ (finalFramedTangleIntegral.kind 1 1) →ₗ[ℂ] ClosedSpace ℂ :=
  restrictSites ℂ (fun _ : Unit => SiteKind.circle) (finalFramedTangleIntegral.kind 1 1)
    (e := fun _ => (1 : Fin (1 + 1)))
    (Function.injective_of_subsingleton _) (fun _ => kind_bead)

/-- The same among the diagrams with free legs on the bead, read as open diagrams. -/
def forgetWireOpen : TangleSpace ℂ beadIntegral.kind →ₗ[ℂ] OpenSpace ℂ :=
  unlinkOpen ℂ ∘ₗ restrictSites ℂ (fun _ : Unit => SiteKind.circledAsterisk) beadIntegral.kind
    (e := fun _ => (1 : Fin (1 + 1))) (Function.injective_of_subsingleton _)
    (fun _ => beadIntegral.isCircleBeside.colour)

private theorem mem_bead_iff {α : Type} (L : Fin (1 + 1) → List α) :
    (∀ l : α, (∃ i, l ∈ L i) → ∃ _t : Unit, l ∈ L 1) ↔ L 0 ⊆ L 1 := by
  refine ⟨fun h l hl => ((h l ⟨0, hl⟩)).elim fun _ h => h, fun h l ⟨i, hi⟩ => ⟨(), ?_⟩⟩
  fin_cases i
  · exact h hi
  · exact hi

private theorem forall_mem_iff (D : TangleDiagram (Fin (1 + 1))) :
    (∀ l, ∃ _t : Unit, l ∈ D.legs 1) ↔ D.legs 0 = [] := by
  constructor
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_
    obtain ⟨-, h1⟩ := h l
    exact D.legs_disjoint 0 1 (by decide) hl h1
  · intro h l
    obtain ⟨i, hi⟩ := D.legs_cover l
    fin_cases i
    · change l ∈ D.legs 0 at hi
      rw [h] at hi
      exact absurd hi List.not_mem_nil
    · exact ⟨(), hi⟩

/-- Forgetting the wire commutes with the symmetrization on the bead. -/
theorem forgetWire_symmetrization (y : TangleSpace ℂ beadIntegral.kind) :
    forgetWire (beadIntegral.symmetrization y)
      = symmetrizationAt ℂ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (forgetWireOpen y) := by
  induction y using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    have e1 : beadIntegral.symmetrization (of ℂ beadIntegral.kind D) =
        ((D.numLegs 1).factorial : ℂ)⁻¹ •
          ((D.legs 1).permutations.map fun l =>
            of ℂ (finalFramedTangleIntegral.kind 1 1) (D.setLegs 1 l)).sum :=
      SymmetrizationAtSanity.symmetrizationAt_of
        (Or.inr ⟨Or.inr beadIntegral.isCircleBeside.colour, beadIntegral.isCircleBeside.circle⟩)
        beadIntegral.isCircleBeside.same D
    have h0 : ∀ l, (D.setLegs (1 : Fin (1 + 1)) l).legs 0 = D.legs 0 := fun l =>
      TangleDiagram.setLegs_legs_of_ne D l (by decide)
    rw [e1, map_smul, map_list_sum, List.map_map]
    simp only [forgetWireOpen, LinearMap.comp_apply, restrictSites_of]
    by_cases hD : D.legs 0 = []
    · rw [dif_pos ((forall_mem_iff D).2 hD), unlinkOpen_of,
        SymmetrizationAtSanity.symmetrizationAt_of]
      congr 2
      refine List.map_congr_left fun l hl => ?_
      rw [Function.comp_apply, forgetWire, restrictSites_of,
        dif_pos ((forall_mem_iff _).2 ((h0 l).trans hD))]
      refine of_iso (TangleDiagram.Iso.of_same (V := D.V) (L := D.L) rfl (fun t => ?_) ..)
      rfl
    · rw [dif_neg fun h => hD ((forall_mem_iff D).1 h), map_zero, map_zero]
      refine (congrArg _ (List.sum_eq_zero ?_)).trans (smul_zero _)
      intro z hz
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hz
      rw [Function.comp_apply, forgetWire, restrictSites_of,
        dif_neg fun h => hD ((h0 l).symm.trans ((forall_mem_iff _).1 h))]

/-- Forgetting the wire commutes with the connected sum along the bead. -/
theorem forgetWire_connSum (a : ClosedSpace ℂ)
    (y : TangleSpace ℂ (finalFramedTangleIntegral.kind 1 1)) :
    forgetWire (connSum ℂ (finalFramedTangleIntegral.kind 1 1) 1 (Or.inr rfl) a y)
      = connSum ℂ (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a (forgetWire y) := by
  induction a using TangleSpace.induction_on with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp only [map_zero]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
    | hof E =>
      rw [connSum_of_of, forgetWire, restrictSites_of, restrictSites_of]
      have h0 : (TangleDiagram.unionAt (1 : Fin (1 + 1)) D E).legs 0 = [] ↔ E.legs 0 = [] := by
        simp [TangleDiagram.unionAt]
      by_cases hE : E.legs 0 = []
      · rw [dif_pos ((forall_mem_iff E).2 hE), dif_pos ((forall_mem_iff _).2 (h0.2 hE)),
          connSum_of_of]
        refine of_iso (TangleDiagram.Iso.of_same (V := D.V ⊕ E.V) (L := D.L ⊕ E.L) rfl
          (fun t => ?_) ..)
        rfl
      · rw [dif_neg fun h => hE ((forall_mem_iff E).1 h),
          dif_neg fun h => hE (h0.1 ((forall_mem_iff _).1 h)), map_zero]

private theorem isolated_zero_ne_nil {d : ℕ} {W : Fin (1 + 1) → List (Fin d × Bool)}
    (hW : IsFeetCode W) (h : W 0 ≠ []) {S : Finset (Fin d)} (hS : S ⊆ selfChords W) :
    isolated W S 0 ≠ [] := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h
  unfold isolated
  by_cases hfS : f.1 ∈ S
  · obtain ⟨-, i, hfalse, htrue⟩ := Finset.mem_filter.1 (hS hfS)
    have hi : i = 0 := by
      by_contra hne
      rcases f with ⟨j, b⟩
      cases b
      · exact hW.2.1 i 0 hne hfalse hf
      · exact hW.2.1 i 0 hne htrue hf
    subst hi
    refine List.append_ne_nil_of_left_ne_nil (List.ne_nil_of_mem (a := (f.1, false)) ?_) _
    exact List.mem_flatMap.2 ⟨(f.1, false), List.mem_filter.2 ⟨hfalse, by simp [hfS]⟩, by simp⟩
  · exact List.append_ne_nil_of_right_ne_nil _
      (List.ne_nil_of_mem (List.mem_filter.2 ⟨hf, by simp [hfS]⟩))

/-- A chord diagram with a foot on the wire is forgotten with the wire. -/
theorem forgetWire_deframed_eq_zero {d : ℕ} {W : Fin (1 + 1) → List (Fin d × Bool)}
    (hW : IsFeetCode W) (h : W 0 ≠ []) :
    forgetWire (deframed (finalFramedTangleIntegral.kind 1 1) W) = 0 := by
  unfold deframed
  rw [map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [map_smul]
  refine (congrArg _ ?_).trans (smul_zero _)
  unfold ofFeet
  split_ifs with hc
  · rw [forgetWire, restrictSites_of, dif_neg fun hh => isolated_zero_ne_nil hW h
      (Finset.mem_powerset.1 hS) ((forall_mem_iff _).1 hh)]
  · rw [map_zero]

/-- A chord diagram of horizontal chords of the bead alone is killed by the deframing. -/
theorem deframed_eq_zero_of_isFeetOf {d : ℕ} {τ : Fin (d + 1) → ℝ}
    {P : Fin (d + 1) → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ)}
    (hP : ∀ j, IsChord TangleB.beadOnWire (τ j) (P j))
    {W : Fin (1 + 1) → List (Fin (d + 1) × Bool)} (hW : IsFeetOf P W) (h : W 0 = []) :
    deframed (finalFramedTangleIntegral.kind 1 1) W = 0 := by
  obtain ⟨j, l₁, l₂, hl⟩ := exists_adjacent_feet_of_isFeetOf hP hW h
  exact FinalFramedTangleSanity.deframed_eq_zero_of_adjacent_feet _
    (finalFramedTangleIntegral.kind_eq 1 1) (StringLinkSanity.isFeetCode_of_isFeetOf hW) hl

/-- With the wire forgotten, the integral without framing is trivial. -/
theorem forgetWire_unframedTerm (d : ℕ) :
    forgetWire (unframedTerm TangleB.beadOnWire d)
      = if d = 0 then of ℂ _ (TangleDiagram.empty Unit) else 0 := by
  rcases d with _ | d
  · rw [if_pos rfl, FinalFramedTangleSanity.unframedTerm_zero, forgetWire, restrictSites_of,
      dif_pos ((forall_mem_iff _).2 rfl)]
    exact of_iso (TangleDiagram.Iso.of_same (V := Empty) (L := Empty) rfl (fun t => rfl) ..)
  · rw [if_neg (Nat.succ_ne_zero d)]
    refine finsum_induction (fun x => forgetWire x = 0) (map_zero _)
      (fun a b ha hb => by rw [map_add, ha, hb, add_zero]) fun W => ?_
    by_cases hex : ∃ (τ : Fin (d + 1) → ℝ)
        (P : Fin (d + 1) → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ)),
        (∀ j, IsChord TangleB.beadOnWire (τ j) (P j)) ∧ IsFeetOf P W
    · obtain ⟨τ, P, hP, hW⟩ := hex
      rw [map_smul]
      by_cases h : W 0 = []
      · rw [deframed_eq_zero_of_isFeetOf hP hW h, map_zero, smul_zero]
      · rw [forgetWire_deframed_eq_zero (StringLinkSanity.isFeetCode_of_isFeetOf hW) h, smul_zero]
    · have h0 : coefficient TangleB.beadOnWire (d + 1) W = 0 := by
        unfold finalFramedTangleIntegral.coefficient
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
        intro τ _
        exact finsum_mem_eq_zero_of_forall_eq_zero fun P hP => (hex ⟨τ, P, hP⟩).elim
      rw [h0, zero_smul, map_zero]

/-- The normalisation at the one maximum of the bead. -/
theorem term_eq : finalFramedTangleIntegral.term TangleB.beadOnWire 0 =
    act (finalFramedTangleIntegral.kind 1 1) 1 (Or.inr rfl) (humpPower 1)
      (unframedTerm TangleB.beadOnWire) := by
  have hfin : List.finRange (1 + 1) = [(0 : Fin (1 + 1)), 1] := rfl
  unfold finalFramedTangleIntegral.term
  rw [hfin, List.foldr_cons, List.foldr_cons, List.foldr_nil, numMaxima_wire, numMaxima_bead,
    FinalFramedTangleSanity.framedTerm_zero_framing,
    FinalFramedTangleSanity.act_one _ 0 _ StringLinkSanity.humpPower_zero]

/-- With the wire forgotten, the term of degree `d` is that of the symmetrized wheels element. -/
theorem forgetWire_term (d : ℕ) :
    forgetWire ((finalFramedTangleIntegral TangleB.beadOnWire 0).1 d)
      = GradedCompletion.component _ d (completedSymmetrization ℂ (wheelsElement ℂ)) := by
  have hO := Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump
  rw [← ofCompletedChordSpace_finalFramedIntegral_eq_wheels hump Invariance.isMorse_hump hO,
    ChordSpaceSanity.component_ofCompletedChordSpace,
    finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump hO,
    ← FramedSanity.framedIntegral_zero hump]
  change forgetWire (finalFramedTangleIntegral.term TangleB.beadOnWire 0 d) = _
  rw [term_eq]
  unfold finalFramedTangleIntegral.act
  rw [map_sum, Finset.sum_eq_single (d, 0)]
  · rw [forgetWire_connSum, forgetWire_unframedTerm, if_pos rfl, connSum_empty_right]
    rw [StringLinkSanity.humpPower_eq_framedIntegral]
    rw [pow_one]
  · intro p hp hne
    have h1 : p.2 ≠ 0 := fun h0 => hne (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      ext <;> simp_all)
    rw [forgetWire_connSum, forgetWire_unframedTerm, if_neg h1, map_zero]
  · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)) h

/-- The part of `H(z; x)` without legs on the wire, of any mapping degree, is the wheels element:
the Kontsevich integral of the unknot. -/
theorem forgetWireOpen_beadIntegral (d : ℕ) :
    forgetWireOpen (beadIntegral.1 d) = GradedCompletion.component _ d (wheelsElement ℂ) := by
  refine (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
  rw [← forgetWire_symmetrization]
  refine ((congrArg forgetWire (symmetrization_beadIntegral d)).trans (forgetWire_term d)).trans ?_
  rw [completedSymmetrization, GradedCompletion.component_mapL]

/-! ### The term of degree one: the linking number -/

/-- The term of degree one of `H(z; x)` is the strut from the wire to the bead, with the
coefficient `1`: the bead has linking number `1` with the wire, and there is no strut with both
ends on the bead and no isolated chord on the wire, the framings being zero. -/
theorem beadIntegral_one :
    beadIntegral.1 1 = of ℂ beadIntegral.kind (feetDiagram strutWord isFeetCode_strutWord) := by
  have hu := unframedTerm_one
  refine beadIntegral.symmetrization.injective ((symmetrization_beadIntegral 1).trans ?_)
  refine (((FinalFramedTangleSanity.term_one _ _).trans ?_).trans hu).trans ?_
  · rw [FinalFramedTangleSanity.framedTerm_zero_framing]
  · exact (SymmetrizationAtSanity.symmetrizationAt_of_numLegs_le_one
      (Or.inr ⟨Or.inr beadIntegral.isCircleBeside.colour, beadIntegral.isCircleBeside.circle⟩)
      beadIntegral.isCircleBeside.same (feetDiagram strutWord isFeetCode_strutWord)
      (le_refl 1)).symm

/-! ### The series `Ω'` -/

/-- Taking the wheels part is taking the part of mapping degree zero of the open diagrams left
when the wire is forgotten. -/
theorem wheelsPart_eq (y : TangleSpace ℂ beadIntegral.kind) :
    JacobiAlgebra.omegaPrime.wheelsPart y =
      mappingDegreeZero ℂ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)
        (forgetWireOpen y) := by
  induction y using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    simp only [JacobiAlgebra.omegaPrime.wheelsPart, forgetWireOpen, LinearMap.comp_apply,
      mappingDegreeZero_of, restrictSites_of]
    by_cases hl : ∀ l, ∃ _t : Unit, l ∈ D.legs 1
    · rw [dif_pos hl, unlinkOpen_of, mappingDegreeZero_of]
      by_cases h : D.numLegs 1 = D.degree
      · have h' : (D.restrictSites (e := fun _ : Unit => (1 : Fin (1 + 1)))
            (Function.injective_of_subsingleton _) hl).numLegs () =
          (D.restrictSites (e := fun _ : Unit => (1 : Fin (1 + 1)))
            (Function.injective_of_subsingleton _) hl).degree := h
        rw [if_pos h, if_pos h', restrictSites_of, dif_pos hl, unlinkOpen_of]
      · rw [if_neg h, map_zero, map_zero]
        exact (if_neg h).symm
    · rw [dif_neg hl, map_zero, map_zero]
      split_ifs
      · rw [restrictSites_of, dif_neg hl, map_zero]
      · rw [map_zero, map_zero]

/-- A diagram with as many trivalent vertices as legs has mapping degree zero. -/
theorem mappingDegreeZero_of_mem_balancedPart {d : ℕ} {x : OpenSpace ℂ}
    (hx : x ∈ OpenSpace.balancedPart ℂ d) :
    mappingDegreeZero ℂ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) x = x := by
  refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb])
    (fun r a _ ha => by rw [map_smul, ha]) hx
  rintro _ ⟨C, hV, hL, rfl⟩
  have h : C.numLegs () = C.degree := by
    have h1 : C.numLegs () = Fintype.card C.L := by
      rw [TangleDiagram.numLegs, ← List.toFinset_card_of_nodup (C.legs_nodup ()),
        Finset.eq_univ_of_forall fun l => List.mem_toFinset.2 (C.mem_legs_unit l), Finset.card_univ]
    rw [h1, TangleDiagram.degree, hV, hL]
    omega
  rw [mappingDegreeZero_of, if_pos h]

/-- `Ω'` is the wheels element `exp (∑ b₂ₙ ω₂ₙ)`: its coefficients are the modified Bernoulli
numbers. -/
theorem omegaPrime_eq_wheelsElement : JacobiAlgebra.omegaPrime = wheelsElement ℂ := by
  ext d
  rw [JacobiAlgebra.omegaPrime, GradedCompletion.component_mk]
  change JacobiAlgebra.omegaPrime.wheelsPart (beadIntegral.1 d) = _
  rw [wheelsPart_eq, forgetWireOpen_beadIntegral]
  exact mappingDegreeZero_of_mem_balancedPart (component_wheelsElement_mem_balancedPart ℂ d)

/-- `Ω'` begins with the empty diagram. -/
theorem component_zero_omegaPrime :
    GradedCompletion.component _ 0 JacobiAlgebra.omegaPrime = 1 := by
  rw [omegaPrime_eq_wheelsElement, WheelingSanity.component_zero_wheelsElement]

/-- The coefficient of the two-spoked wheel is `a₂ = 1/48`. -/
theorem component_two_omegaPrime :
    GradedCompletion.component _ 2 JacobiAlgebra.omegaPrime = (1 / 48 : ℂ) • wheel ℂ 2 := by
  rw [omegaPrime_eq_wheelsElement, WheelingSanity.component_two_wheelsElement]

/-- There are no wheels with an odd number of spokes. -/
theorem component_omegaPrime_of_odd {d : ℕ} (hd : Odd d) :
    GradedCompletion.component _ d JacobiAlgebra.omegaPrime = 0 := by
  rw [omegaPrime_eq_wheelsElement, WheelingSanity.component_wheelsElement_of_odd ℂ hd]

/-- `Ω'` is not trivial. -/
theorem omegaPrime_ne_one : JacobiAlgebra.omegaPrime ≠ 1 := by
  intro h
  have h2 := congrArg (GradedCompletion.component _ 2) h
  rw [omegaPrime_eq_wheelsElement, GradedCompletion.component_one, if_neg (by decide)] at h2
  exact WheelingSanity.component_two_wheelsElement_ne_zero ℂ h2

/-- `Ω'` is the exponential of wheels alone, with rational coefficients: one series over the
rationals gives it, and the same formula makes sense over every field of characteristic zero. -/
theorem omegaPrime_eq_exp_rational :
    ∃ P : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      JacobiAlgebra.omegaPrime = GradedCompletion.exp P ∧
        ∀ d, GradedCompletion.component _ d P
          = algebraMap ℚ ℂ (modifiedBernoulli d) • wheel ℂ d := by
  obtain ⟨P, h, -, -, hP⟩ := exists_wheelsElement_eq_exp ℂ
  exact ⟨P, omegaPrime_eq_wheelsElement.trans h, hP⟩

/-! ### What is dropped -/

/-- A diagram with a leg on the wire does not contribute to `Ω'`. -/
theorem wheelsPart_of_legs_wire (D : TangleDiagram (Fin (1 + 1))) (h : D.legs 0 ≠ []) :
    JacobiAlgebra.omegaPrime.wheelsPart (of ℂ beadIntegral.kind D) = 0 := by
  rw [wheelsPart_eq, forgetWireOpen, LinearMap.comp_apply, restrictSites_of,
    dif_neg fun hh => h ((forall_mem_iff D).1 hh), map_zero, map_zero]

/-- A diagram of mapping degree other than zero does not contribute to `Ω'`. -/
theorem wheelsPart_of_degree_ne (D : TangleDiagram (Fin (1 + 1))) (h : D.numLegs 1 ≠ D.degree) :
    JacobiAlgebra.omegaPrime.wheelsPart (of ℂ beadIntegral.kind D) = 0 := by
  simp only [JacobiAlgebra.omegaPrime.wheelsPart, LinearMap.comp_apply, mappingDegreeZero_of,
    if_neg h, map_zero]

end Kontsevich.BeadIntegralSanity

end

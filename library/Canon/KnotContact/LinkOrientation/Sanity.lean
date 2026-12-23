/-
Tests of capping operators, regularity and signs on the link of a conormal torus and a fibre
sphere.
-/
import Canon.KnotContact.LinkOrientation
import Canon.KnotContact.CylindricalStructure.Sanity
import Canon.KnotContact.DiscOrientation.Sanity
import Canon.KnotContact.LinkDisc.Sanity
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.KnotContact.LongAxisCapping
import Canon.Lemmas.KnotContact.OrderedSums
import Canon.Lemmas.KnotContact.WaistCocapping
import Canon.Lemmas.FurtherNotions.KnotContact.SignedDiscs
import Canon.Lemmas.FurtherNotions.KnotContact.UnknotDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameWords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PositiveFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RegularCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurnCensus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedCoefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedViews
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluingSequence
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests of the signs of discs on the link

At every nondegenerate chord there are a capping and a cocapping operator that are coherent, and
they stop being so when one of them is reversed.  Strips over nondegenerate chords are regular, for
a generic structure so are all discs that are counted, and the solutions of the linearised equation
of a regular disc have the dimension of its moduli space; the strip over a diameter of the round
circle is not regular.

For operators of its chords a disc has a sign if and only if it is regular and of dimension one, and
then exactly one: that of the disc closed at all its ends by coherent operators.  Over a thin unknot
the signs of discs on the torus are given, and near every knot there are discs with two positive
punctures that have one.  Reversing the operator at infinity or those at a finite puncture reverses
the sign.
-/

noncomputable section

namespace KnotContact.LinkOrientationSanity

open scoped ContDiff
open SingularInstanton

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- Over the torus the boundary condition is that of the conormal torus. -/
theorem linkCondition_torus {x : Phase} (hx : x.1 ≠ p) :
    linkCondition K p J x = coneCondition K J x := by
  simp [linkCondition, coneCondition, linkFrame, hx]

theorem fst_ne_of_mem_unitConormal (hp : ∀ s, K 0 s ≠ p) {x : Phase} (hx : x ∈ unitConormal K) :
    x.1 ≠ p := by
  obtain ⟨s, hs, -⟩ := hx
  exact hs ▸ hp s

/-- A capping operator of a chord of the torus, with equations that carry its orientation, is one of
the chord of the link. -/
theorem isCapping_of_cappingOperator (hp : ∀ s, K 0 s ≠ p)
    (c : LinkChord K p) (hc : c.IsPure) (κ : CappingOperator J (c.toReebChord hc))
    {Q : Fin ((c.toReebChord hc).degree + 2) → (ℂ → Vec) → ℝ} (hQ : κ.IsPositive Q) :
    IsCapping J c (κ.frame, κ.potential, ⟨(c.toReebChord hc).degree + 2, Q⟩) := by
  refine ⟨?_, ⟨κ.cylindrical, ?_⟩, κ.contDiff_frame, κ.totallyReal, κ.contDiffOn_potential,
    hQ.isFraming⟩
  · show (c.toReebChord hc).degree + 2 = c.degree + 2
    rw [LinkChord.degree, dif_pos hc]
  · obtain ⟨R, h1, h2, h3⟩ := κ.static
    rw [linkCondition_torus (fst_ne_of_mem_unitConormal hp hc.1),
      linkCondition_torus (fst_ne_of_mem_unitConormal hp hc.2)]
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun s hs => h1 s ((le_max_left _ _).trans hs),
      fun s hs => h2 s (hs.trans (neg_le_neg (le_max_left _ _))),
      fun z hz hR v => h3 z hz ((le_max_left _ _).trans hR) v⟩

/-- A capping operator of a pure chord of the link gives one of the chord of the torus, oriented by
its equations. -/
theorem cappingOperator_of_isCapping (hp : ∀ s, K 0 s ≠ p) (c : LinkChord K p) (hc : c.IsPure)
    (C : EndOperator) (hC : IsCapping J c C) :
    ∃ κ : CappingOperator J (c.toReebChord hc), κ.frame = C.frame ∧ κ.potential = C.potential ∧
      ∃ h : (c.toReebChord hc).degree + 2 = C.index,
        κ.IsPositive fun i => C.forms (Fin.cast h i) := by
  obtain ⟨F, B, n, Q⟩ := C
  obtain ⟨hn, ⟨hJ, R, -, h1, h2, h3⟩, hF, ht, hB, hQ⟩ := hC
  have hn' : n = (c.toReebChord hc).degree + 2 := by
    rw [LinkChord.capIndex, LinkChord.degree, dif_pos hc] at hn
    exact hn
  subst hn'
  rw [linkCondition_torus (fst_ne_of_mem_unitConormal hp hc.1)] at h1
  rw [linkCondition_torus (fst_ne_of_mem_unitConormal hp hc.2)] at h2
  obtain ⟨κ, hκ, e⟩ := (FurtherNotions.ConormalCaps.framedCapping F B Q hF ht hB hJ ⟨R, h1, h2, h3⟩
    hQ).exists_framed_eq
  exact ⟨κ, congrArg FramedCapping.frame e, congrArg FramedCapping.potential e, rfl, hκ⟩

/-- Equations that vanish frame nothing. -/
theorem not_isFramed_of_zero {C : EndOperator} {r : Vec} (hn : 0 < C.index)
    (h : ∀ i ξ, C.forms i ξ = 0) : ¬ C.IsFramed r := by
  rintro ⟨-, -, -, -, -, -, -, hu⟩
  obtain ⟨x, ⟨-, hx⟩, -⟩ := hu 0 ⟨fun _ _ => rfl, contDiffOn_const, fun i => i.elim0,
    fun n => ⟨1, one_pos, 0, 0, fun w _ _ => by
      simp⟩⟩ (fun _ => 1)
  have := congrFun (congrArg Prod.snd hx) ⟨0, hn⟩
  simp [Border.extend, Border.Q, Border.M, h] at this

/-- An operator whose equations vanish is no capping operator. -/
theorem not_isCapping_of_zero (c : LinkChord K p) {C : EndOperator}
    (h : ∀ i ξ, C.forms i ξ = 0) : ¬ IsCapping J c C := fun hC =>
  not_isFramed_of_zero (by rw [hC.1, LinkChord.capIndex]; omega) h hC.2.2

/-- Capping and cocapping operators belong to a cylindrical structure: there are none for the zero
field. -/
theorem not_isCapping_zeroField (c : LinkChord K p) (C : EndOperator) :
    ¬ IsCapping (fun _ => (0 : Phase →L[ℝ] Phase)) c C ∧
      ¬ IsCocapping (fun _ => (0 : Phase →L[ℝ] Phase)) c C :=
  ⟨fun h => CylindricalStructureSanity.not_isCylindrical_zero h.2.1.1,
    fun h => CylindricalStructureSanity.not_isCylindrical_zero h.2.2.1.1⟩

/-- Nor, at a chord of degree less than two, a cocapping operator. -/
theorem not_isCocapping_of_zero (c : LinkChord K p) (hc : c.degree < 2) {C : EndOperator}
    (h : ∀ i ξ, C.forms i ξ = 0) : ¬ IsCocapping J c C := fun hC =>
  not_isFramed_of_zero (by rw [hC.2.1, LinkChord.cocapIndex]; omega) h hC.2.2.2.1

/-- Every degree is at most two, and the indices of the two operators of a chord then add up to
four: three for the closed disc and one for the translation at the neck. -/
theorem cap_add_cocap (c : LinkChord K p) : c.capIndex + c.cocapIndex = 4 := by
  have h : c.degree ≤ 2 := by
    unfold LinkChord.degree ReebChord.degree
    split_ifs <;> omega
  rw [LinkChord.capIndex, LinkChord.cocapIndex]
  omega

/-- A capping operator whose equations all vanish is coherent with no cocapping operator. -/
theorem not_areCoherent_of_zero (c : LinkChord K p) {C C' : EndOperator} (hn : 0 < C.index)
    (h : ∀ i ξ, C.forms i ξ = 0) :
    ¬ AreCoherent J c C C' := by
  rintro ⟨⟨R, hR⟩, hcoh⟩
  obtain ⟨ε₀, hε, hall⟩ := hcoh R hR
  obtain ⟨⟨Φ, hΦ⟩, hT⟩ := hall (ε₀ / 2) ⟨by linarith, by linarith⟩
  replace hT := hT Φ hΦ
  obtain ⟨⟨-, -, -, -, hu⟩, -⟩ := hT.isFraming one_ne_zero
  have h0 : (0 : ℂ → Vec) ∈ closedTargets :=
    ⟨fun _ _ => rfl, contDiffOn_const, fun _ => 0, contDiffOn_const,
      fun z _ _ => by simp [invertForm]⟩
  obtain ⟨x, ⟨-, hx⟩, -⟩ := hu 0 h0 (fun _ => 1)
  have := congrFun (congrArg Prod.snd hx) (Fin.castAdd C'.index ⟨0, hn⟩)
  simp [Border.extend, Border.Q, Border.M, pairForms, Matrix.mulVec, dotProduct] at this
  simp [h, Fin.append, Fin.addCases, hn]
    at this

/-- A disc whose capping operator at infinity has only vanishing equations has no sign. -/
theorem not_hasSign_of_zero (D : LinkDisc K p J) (cap cocap : LinkChord K p → EndOperator)
    (hn : 0 < (cap D.top).index) (h : ∀ i ξ, (cap D.top).forms i ξ = 0) (σ : ℤˣ) :
    ¬ D.HasSign cap cocap σ := by
  rintro ⟨-, ⟨Q, hQ⟩, hsig⟩
  obtain ⟨ε₀, hε, hall⟩ := hsig Q hQ
  obtain ⟨⟨Φ, hΦ⟩, hT⟩ := hall (ε₀ / 2) ⟨by linarith, by linarith⟩
  replace hT := hT Φ hΦ
  obtain ⟨-, -, -, -, -, hu⟩ := hT.isFraming σ.ne_zero
  obtain ⟨x, ⟨-, hx⟩, -⟩ := hu 0 ⟨fun _ _ => rfl, contDiffOn_const, fun i => i.elim0,
    fun n => ⟨1, one_pos, 0, 0, fun w _ _ => by
      simp⟩⟩ (fun _ => 1)
  have := congrFun (congrArg Prod.snd hx) ⟨0, hn⟩
  simp [Border.extend, Border.Q, Border.M, h] at this

/-! ### Discs with their ends -/

/-- At a negative puncture the capping operator is glued in, at a positive one the cocapping
operator. -/
theorem insertedAt_apply (D : LinkDisc K p J) (cap cocap : LinkChord K p → EndOperator)
    (i : Fin D.arity) :
    (D.isPositive i = false → D.insertedAt cap cocap i = cap (D.chord i)) ∧
      (D.isPositive i = true → D.insertedAt cap cocap i = cocap (D.chord i)) :=
  ⟨fun h => by simp [LinkDisc.insertedAt, h], fun h => by simp [LinkDisc.insertedAt, h]⟩

/-! ### Ends -/

/-- Any two boundary conditions are joined by an operator that is static beyond radius one. -/
theorem exists_static (J : Phase → Phase →L[ℝ] Phase) (U : ℂ → Phase)
    (right left : (Fin 3 → ℝ) →L[ℝ] Vec) :
    ∃ C : EndOperator, C.IsStaticBeyond J U right left 1 := by
  refine ⟨(fun s => if 0 ≤ s then right else left, fun z => ((starRingEnd ℂ) z)⁻¹ •
    linearPotential J U endStrip (z.arg * Complex.I), ⟨0, Fin.elim0⟩), one_pos,
    fun s hs => if_pos (by linarith), fun s hs => if_neg (by linarith), fun z _ _ v => rfl⟩

/-- An operator static beyond a radius is static beyond every larger one. -/
theorem static_mono {C : EndOperator} {U : ℂ → Phase} {right left : (Fin 3 → ℝ) →L[ℝ] Vec}
    {R R' : ℝ} (h : C.IsStaticBeyond J U right left R) (hR : R ≤ R') :
    C.IsStaticBeyond J U right left R' := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨h0.trans_le hR, fun s hs => h1 s (hR.trans hs), fun s hs => h2 s (by linarith),
    fun z hz hz' => h3 z hz (hR.trans hz')⟩

/-! ### The closed disc -/

/-- A function on the half plane with real boundary values, holomorphic inside and bounded, is a
real constant. -/
theorem eqOn_const_of_real_boundary {f : ℂ → ℂ} {M : ℝ} (hc : ContinuousOn f upperHalf)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) (hb : ∀ z ∈ upperHalf, ‖f z‖ ≤ M)
    (hr : ∀ s : ℝ, (f s).im = 0) : ∀ z ∈ upperHalf, f z = ((f Complex.I).re : ℂ) := by
  have key : ∀ a : ℂ, a = Complex.I ∨ a = -Complex.I → ∀ z ∈ upperHalf,
      ‖Complex.exp (a * f z)‖ ≤ 1 := by
    intro a ha z hz
    have hn : ∀ w ∈ upperHalf, ‖Complex.exp (a * f w)‖ ≤ Real.exp M := fun w hw => by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul]
      rcases ha with rfl | rfl <;> simp [hb w hw]
    have hmaps : Set.MapsTo (fun w : ℂ => Complex.I * w) {w : ℂ | 0 ≤ w.re} upperHalf :=
      fun w (hw : 0 ≤ w.re) => by simpa [upperHalf] using hw
    have hcl : closure {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} :=
      closure_minimal (fun w (hw : 0 < w.re) => hw.le)
        (isClosed_le continuous_const Complex.continuous_re)
    have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := 1) (z := -Complex.I * z)
      (f := fun w : ℂ => Complex.exp (a * f (Complex.I * w)))
      ⟨fun w (hw : 0 < w.re) => ((((hd _ (by simpa using hw)).comp w
          (differentiableAt_id.const_mul _)).const_mul a).cexp).differentiableWithinAt,
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((hc.comp (continuous_const.mul continuous_id).continuousOn hmaps).mono hcl))⟩
      ⟨1, one_lt_two, 0, Asymptotics.IsBigO.of_bound (Real.exp M) <|
        Filter.eventually_inf_principal.2 <| Filter.Eventually.of_forall
          fun w (hw : 0 < w.re) => by simpa using hn _ (hmaps hw.le)⟩
      ⟨Real.exp M, Filter.eventually_map.2 <| (Filter.eventually_ge_atTop 0).mono
        fun x hx => hn _ (hmaps (show (0 : ℝ) ≤ (x : ℂ).re by simpa using hx))⟩
      (fun x => by
        have hi : Complex.I * ((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) := by
          rw [mul_left_comm, Complex.I_mul_I]
          simp
        simp only [hi, Complex.norm_exp]
        refine Real.exp_le_one_iff.2 ?_
        rcases ha with rfl | rfl <;> simp [-Complex.ofReal_neg, hr (-x)])
      (by simpa [upperHalf] using hz)
    simpa [← mul_assoc] using h
  have him : ∀ z ∈ upperHalf, (f z).im = 0 := fun z hz => by
    have h1 := key _ (Or.inl rfl) z hz
    have h2 := key _ (Or.inr rfl) z hz
    rw [Complex.norm_exp, Real.exp_le_one_iff] at h1 h2
    simp at h1 h2
    linarith
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzero : ∀ z : ℂ, 0 < z.im → fderiv ℂ f z = 0 := fun z hz => by
    have hev : (fun w => (f w).im) =ᶠ[nhds z] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w (hw : 0 < w.im) => him w hw.le
    have hd0 := (Complex.imCLM.hasFDerivAt.comp z
      ((hd z hz).hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq hev.symm
    have h0 := hd0.unique (hasFDerivAt_const (0 : ℝ) z)
    have e1 := congrArg (fun L => L 1) h0
    have e2 := congrArg (fun L => L Complex.I) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Complex.imCLM_apply, zero_apply] at e1 e2
    rw [← mul_one Complex.I, ← smul_eq_mul, map_smul, smul_eq_mul, Complex.I_mul_im] at e2
    exact ContinuousLinearMap.ext_ring (Complex.ext e2 e1)
  have hI : ∀ z : ℂ, 0 < z.im → f z = f Complex.I := fun z hz =>
    (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hd w hw).differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hopen hw]; exact hzero w hw) hz
      (show (0 : ℝ) < Complex.I.im by simp)
  intro z hz
  have hre : f Complex.I = ((f Complex.I).re : ℂ) :=
    Complex.ext (by simp) (by simpa using him Complex.I (by simp [upperHalf]))
  rw [← hre]
  have hlim : Filter.Tendsto (fun t : ℝ => z + t * Complex.I) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin z upperHalf) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add (Complex.continuous_ofReal.mul
      continuous_const)).tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
        have : 0 ≤ z.im := hz
        simp [upperHalf]; linarith⟩
  refine tendsto_nhds_unique ((hc z hz).tendsto.comp hlim) (tendsto_const_nhds.congr' ?_)
  exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => (hI _ (by
    have : 0 ≤ z.im := hz
    simp; linarith)).symm

/-- On the closed disc the solutions of the trivial operator are the real constant vectors, so the
border that orients it, the real parts of the three values at `i`, separates them. -/
theorem closed_kernel {ξ : ℂ → Vec} (hξ : ξ ∈ closedSections)
    (h : ∀ z, dbarOperator (Fin.elim0 : Fin 0 → ℝ) (fun _ => 0) ξ z = 0) :
    ∀ z ∈ upperHalf, ξ z = fun i => ((ξ Complex.I i).re : ℂ) := by
  obtain ⟨-, hs, hr, g, hg, -, hgξ⟩ := hξ
  have hK : IsCompact (upperHalf ∩ Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn (hs.continuousOn.mono Set.inter_subset_left)
  obtain ⟨C₂, h2⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono Set.inter_subset_left)
  have hbound : ∀ z ∈ upperHalf, ‖ξ z‖ ≤ max C₁ C₂ := fun z hz => by
    rcases le_total ‖z‖ 1 with hn | hn
    · exact (h1 z ⟨hz, by simpa using hn⟩).trans (le_max_left _ _)
    · have h0 : z ≠ 0 := fun e => by simp [e] at hn; linarith
      have hw : invert z ∈ upperHalf := by
        show 0 ≤ (-1 / z).im
        rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_nonneg hz (Complex.normSq_nonneg z)
      have e : ξ z = g (invert z) := by
        rw [hgξ _ hw (by simp [invert, h0])]
        congr 1
        simp [invert]
      rw [e]
      exact (h2 _ ⟨hw, by simpa [invert] using inv_le_one_of_one_le₀ hn⟩).trans (le_max_right _ _)
  intro z hz
  funext i
  refine eqOn_const_of_real_boundary (M := max C₁ C₂)
    ((continuous_apply i).comp_continuousOn hs.continuousOn) (fun w hw => ?_)
    (fun w hw => (norm_le_pi_norm _ i).trans (hbound w hw)) (fun s => hr s i) z hz
  have hnhd : upperHalf ∈ nhds w := Filter.mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw) fun x (hx : 0 < x.im) => hx.le
  have hdξ : DifferentiableAt ℝ ξ w := (hs.contDiffAt hnhd).differentiableAt (by simp)
  have heq := h w
  rw [dbarOperator, if_pos ⟨hw.le, fun j => j.elim0⟩, fderivWithin_of_mem_nhds hnhd] at heq
  have hi := congrFun heq i
  simp only [zero_apply, add_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hi
  set L := fderiv ℝ ξ w with hL
  have hL' : HasFDerivAt (fun v => ξ v i) ((ContinuousLinearMap.proj i).comp L) w :=
    (ContinuousLinearMap.proj i : Vec →L[ℝ] ℂ).hasFDerivAt.comp w hdξ.hasFDerivAt
  refine (differentiableAt_iff_restrictScalars ℝ hL'.differentiableAt).2
    ⟨(L 1 i) • (1 : ℂ →L[ℂ] ℂ), ?_⟩
  rw [hL'.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  have e : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (Complex.ext (by simp) (by simp))
  simp [e]
  linear_combination ((v.im : ℂ) * Complex.I) * hi - ((v.im : ℂ) * L Complex.I i) * Complex.I_mul_I
    - (L 1 i) * Complex.re_add_im v

/-! ### Changes of coordinates -/

/-- Writing a form in the inverted coordinate twice gives it back. -/
theorem invertForm_invertForm (f : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0) :
    invertForm (invertForm f) z = f z := by
  have hc : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  simp only [invertForm, invert, map_div₀, map_neg, map_one, smul_eq_mul, div_div_eq_mul_div]
  rw [show -1 * z / -1 = z by ring]
  field_simp

/-- A form that decays like the square of the distance extends over infinity. -/
theorem mem_closedTargets (v : Vec) : (fun z => if 0 ≤ z.im then
    (((starRingEnd ℂ) z - Complex.I) ^ 2)⁻¹ • v else 0) ∈ closedTargets := by
  have ne : ∀ z : ℂ, 0 ≤ z.im → (starRingEnd ℂ) z - Complex.I ≠ 0 := fun z hz e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  have ne' : ∀ z : ℂ, 0 ≤ z.im → 1 + Complex.I * (starRingEnd ℂ) z ≠ 0 := fun z hz e => by
    refine ne z hz ?_
    linear_combination (-Complex.I) * e + ((starRingEnd ℂ) z) * Complex.I_sq
  have hcd : ∀ (e : ℂ → ℂ), ContDiffOn ℝ ∞ e upperHalf → (∀ z ∈ upperHalf, e z ≠ 0) →
      ContDiffOn ℝ ∞ (fun z => (e z ^ 2)⁻¹ • v) upperHalf := fun e he h0 =>
    ((he.pow 2).inv fun z hz => pow_ne_zero 2 (h0 z hz)).smul contDiffOn_const
  refine ⟨fun z hz => if_neg hz, (hcd _ ((Complex.conjCLE.contDiff.contDiffOn).sub
    contDiffOn_const) ne).congr fun z hz => by rw [if_pos (show 0 ≤ z.im from hz)]; rfl,
    fun z => ((1 + Complex.I * (starRingEnd ℂ) z) ^ 2)⁻¹ • v,
    hcd _ (contDiffOn_const.add (contDiffOn_const.mul Complex.conjCLE.contDiff.contDiffOn)) ne',
    fun z hz h0 => ?_⟩
  have hm : 0 ≤ (invert z).im := by
    simpa [invert, Complex.div_im, neg_div] using div_nonneg hz (Complex.normSq_nonneg z)
  have hc : (starRingEnd ℂ) z ≠ 0 := by simpa using h0
  simp only [invertForm, if_pos hm, smul_smul]
  congr 1
  rw [← mul_inv, ← mul_pow]
  congr 1
  simp [invert, map_div₀]
  field_simp
  ring

/-- Far from the glued region the closed operator is the inverted outer one. -/
theorem closedPotential_far (C C' : EndOperator) :
    closedPotential C C' (1 / 4) (2 * Complex.I) =
      (-(1 / 4 : ℂ)) • C'.potential (Complex.I / 2) := by
  have h : Real.smoothTransition (2 - ‖(2 * Complex.I : ℂ)‖ / Real.sqrt (1 / 4)) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have e : invert (2 * Complex.I) = Complex.I / 2 := by
    rw [invert]
    field_simp
    rw [Complex.I_sq]
  rw [closedPotential, h]
  simp only [invertForm, e, sub_zero, one_smul, map_mul, map_ofNat,
    Complex.conj_I, mul_pow, neg_sq, Complex.I_sq]
  refine ContinuousLinearMap.ext fun v => ?_
  norm_num

/-! ### Discs of the torus -/

open StructureModels (standard)

/-- A disc of the torus is regular if and only if it is regular as a disc of the link. -/
theorem isRegular_toLinkDisc (hp : ∀ s, K 0 s ≠ p) (D : ConeDisc K J) :
    (D.toLinkDisc p).IsRegular ↔ D.IsRegular :=
  (isRegular_torusDisc hp (linkDisc (W := fun _ _ _ => True)
    (cap := fun _ => (D.boundaryFrame, D.potential, ⟨0, Fin.elim0⟩)) D)).symm

/-- A point on the axis of the round circle is off it. -/
theorem unknot_off (s : ℝ) : Knot.unknot 0 s ≠ !₂[0, 0, 5] := fun h => by
  have := congrArg (fun v : Space => v 2) h
  simp [Knot.unknot, Knot.unknotCurve] at this

/-- The strip over a diameter of the round circle is not regular, the fibre being that over a
point of the axis. -/
theorem not_isRegular_diameter (hJ : IsCylindrical standard) :
    ¬ ((PuncturedDiscSanity.trivialCylinder hJ circleDiameter 0).toLinkDisc
      !₂[0, 0, 5]).IsRegular := fun h =>
  DiscOrientationSanity.not_isRegular_diameter hJ ((isRegular_toLinkDisc unknot_off _).1 h)

/-- So not every disc of the link is regular. -/
theorem exists_not_isRegular :
    ∃ D : LinkDisc Knot.unknot !₂[0, 0, 5] standard, ¬ D.IsRegular :=
  ⟨_, not_isRegular_diameter CylindricalStructureSanity.isCylindrical_standard⟩

/-- The strip over the long axis of the ellipse is regular, the fibre being that over a point off
the plane. -/
theorem exists_isRegular :
    ∃ D : LinkDisc ellipse !₂[0, 0, 5] flowStructure, D.arity = 1 ∧ D.IsRegular := by
  obtain ⟨E, -, hE, -, -, hreg⟩ := DiscOrientationSanity.exists_isRegular
  have hp : ∀ s, ellipse 0 s ≠ (!₂[0, 0, 5] : Space) := fun s h => by
    have := congrArg (fun v : Space => v 2) h
    simp [ellipse_apply] at this
  exact ⟨E.toLinkDisc _, hE, (isRegular_toLinkDisc hp _).2 hreg⟩

/-- The long axis of the ellipse, as a chord of the link with the fibre over a point off the plane,
has degree two and a capping operator, with four equations. -/
theorem exists_isCapping : ∃ (J : Phase → Phase →L[ℝ] Phase) (c : LinkChord ellipse !₂[0, 0, 5])
    (C : EndOperator), IsCylindrical J ∧ c.degree = 2 ∧ C.index = 4 ∧ IsCapping J c C := by
  obtain ⟨κ⟩ := LongAxisCapping.nonempty_framedCapping degree_longAxis
  have hc : (longAxis.toLinkChord !₂[0, 0, 5]).IsPure := ⟨longAxis.start_mem, longAxis.finish_mem⟩
  have hp : ∀ s, ellipse 0 s ≠ (!₂[0, 0, 5] : Space) := fun s h => by
    have := congrArg (fun v : Space => v 2) h
    simp [ellipse_apply] at this
  have hd : (longAxis.toLinkChord !₂[0, 0, 5]).degree = 2 := by
    rw [LinkChord.degree, dif_pos hc]
    exact degree_longAxis
  refine ⟨_, _, _, isCylindrical_flowStructure, hd, ?_, isCapping_toEndOperator hp κ⟩
  show longAxis.degree + 2 = 4
  rw [degree_longAxis]

/-- The waist of an oval, as a chord of the link with the fibre over a point off the plane, has
degree zero and a cocapping operator at a negative end, with two equations framed away from the
origin. -/
theorem exists_isCocapping : ∃ (J : Phase → Phase →L[ℝ] Phase)
    (c : LinkChord waistKnot !₂[0, 0, 5]) (C : EndOperator),
    IsCylindrical J ∧ c.degree = 0 ∧ C.index = 2 ∧ IsCocapping J c C := by
  obtain ⟨c, hd, hC⟩ := WaistCocapping.operator_spec (p := !₂[0, 0, 5]) fun s h => by
    have := congrArg (fun v : Space => v 2) h
    simp [ovalKnot_apply, ovalCurve] at this
  exact ⟨_, c, _, isCylindrical_flowStructure, hd, rfl, hC⟩

/-- The equations of a cocapping operator do not read the value at the origin, which the inversion
of the half plane puts at infinity. -/
theorem forms_eq_of_isCocapping {c : LinkChord K p} {C : EndOperator} (hC : IsCocapping J c C)
    (i : Fin C.index) {ξ ξ' : ℂ → Vec} (h : ∀ z ≠ 0, ξ z = ξ' z) :
    C.forms i ξ = C.forms i ξ' := by
  refine Submodule.span_induction (p := fun q _ => q ξ = q ξ') ?_ rfl
    (fun _ _ _ _ e e' => congrArg₂ (· + ·) e e') (fun r _ _ e => congrArg (r * ·) e)
    (hC.2.2.2.2 i)
  rintro _ ⟨z, hz, ℓ, rfl⟩
  exact congrArg ℓ (h z (by simpa using hz.2 0))

/-! ### Indices and orientations -/

/-- A capping and a cocapping operator of one chord have four equations together. -/
theorem index_add {c : LinkChord K p} {C C' : EndOperator} (hC : IsCapping J c C)
    (hC' : IsCocapping J c C') : C.index + C'.index = 4 := by
  rw [hC.1, hC'.2.1, cap_add_cocap]

/-- Away from degree zero a capping operator is no cocapping operator. -/
theorem not_isCocapping_of_isCapping {c : LinkChord K p} {C : EndOperator} (hc : c.degree ≠ 0)
    (hC : IsCapping J c C) : ¬ IsCocapping J c C := fun h => by
  have h1 := hC.1
  have h2 := h.2.1
  rw [LinkChord.capIndex] at h1
  rw [LinkChord.cocapIndex] at h2
  omega

/-- The glued equations of a disc with operators of the indices of their chords count the disc,
two for each finite puncture and the degree at infinity: the index is additive. -/
theorem length_cappedForms (D : LinkDisc K p J) {cap cocap : LinkChord K p → EndOperator}
    (hcap : ∀ c, (cap c).index = c.capIndex) (hcocap : ∀ c, (cocap c).index = c.cocapIndex)
    (Q : Fin 3 → (ℂ → Vec) → ℝ) (ε : ℝ) :
    ((D.cappedForms cap cocap Q ε).length : ℤ) - 2 * D.arity - (cap D.top).index =
      1 - D.dimension := by
  have hterm : ∀ i, ((D.insertedAt cap cocap i).index : ℤ) =
      2 - if D.isPositive i then ((D.chord i).degree : ℤ) else -((D.chord i).degree : ℤ) := by
    intro i
    cases h : D.isPositive i
    · simp only [LinkDisc.insertedAt, h, cond_false, hcap, LinkChord.capIndex]
      push_cast; ring
    · have : (D.chord i).degree ≤ 2 := by
        unfold LinkChord.degree ReebChord.degree
        split_ifs <;> omega
      simp only [LinkDisc.insertedAt, h, cond_true, hcocap, LinkChord.cocapIndex]
      rw [Nat.cast_sub this]
      simp
  simp only [LinkDisc.cappedForms, insertedForms, List.length_append, List.length_ofFn,
    List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, hcap, LinkChord.capIndex,
    Nat.cast_add,
    Nat.cast_sum, hterm, LinkDisc.dimension, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Coherent operators have four equations together: three for the closed disc and one for the
translation at the neck. -/
theorem index_add_of_areCoherent {c : LinkChord K p} {C C' : EndOperator}
    (h : AreCoherent J c C C') : C.index + C'.index = 4 := by
  obtain ⟨⟨R, hR⟩, hcoh⟩ := h
  obtain ⟨ε₀, hε, hall⟩ := hcoh R hR
  obtain ⟨⟨Φ, hΦ⟩, hT⟩ := hall (ε₀ / 2) ⟨by linarith, by linarith⟩
  replace hT := hT Φ hΦ
  simpa [Border.n, Border.m] using hT.index_eq one_ne_zero

/-- An end operator with the equation `i` negated: the orientation reversed. -/
def reverseEquation (C : EndOperator) (i : Fin C.index) : EndOperator :=
  (C.frame, C.potential, ⟨C.index, fun k ξ => if k = i then -C.forms k ξ else C.forms k ξ⟩)

theorem neg_mem_discForms {k : ℕ} {x : Fin k → ℝ} :
    ∀ q ∈ discForms x, (fun u => -q u) ∈ discForms x := fun q hq =>
  show -q ∈ discForms x from Submodule.neg_mem _ hq

theorem border_congr {U T : Type*} {m n : ℕ} {ψ : Fin m → T} {Q Q' : U → Fin n → ℝ}
    {M M' : Matrix (Fin n) (Fin m) ℝ} (hQ : Q = Q') (hM : M = M') :
    (⟨m, n, ψ, Q, M⟩ : Border U T) = ⟨m, n, ψ, Q', M'⟩ := by
  subst hQ hM
  rfl

theorem negRow_eq {U T : Type*} {n : ℕ} (ψ : Fin 0 → T) (a : U → Fin n → ℝ) (i : Fin n) :
    (⟨0, n, ψ, fun ξ k => if k = i then -a ξ k else a ξ k, 0⟩ : Border U T) =
      Border.negRow ⟨0, n, ψ, fun ξ k => a ξ k, 0⟩ i := by
  refine border_congr (funext fun ξ => funext fun k => ?_) (Matrix.ext fun k b => b.elim0)
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    rfl
  · rfl

theorem negRow_negRow_append {U T : Type*} {n n' : ℕ} (ψ : Fin 1 → T) (a : U → Fin n → ℝ)
    (b : U → Fin n' → ℝ) (m : Fin n' → ℝ) (i : Fin n) (i' : Fin n') :
    (⟨1, n + n', ψ, fun ξ => Fin.append (fun k => if k = i then -a ξ k else a ξ k)
        (fun k => if k = i' then -b ξ k else b ξ k),
        Matrix.of fun k _ => Fin.append (fun _ : Fin n => (0 : ℝ))
          (fun k => if k = i' then -m k else m k) k⟩ : Border U T) =
      (Border.negRow ⟨1, n + n', ψ, fun ξ => Fin.append (a ξ) (b ξ),
        Matrix.of fun k _ => Fin.append (fun _ : Fin n => (0 : ℝ)) m k⟩
          (Fin.castAdd n' i)).negRow (Fin.natAdd n i') := by
  refine border_congr (funext fun ξ => funext fun k => ?_) (Matrix.ext fun k l => ?_) <;>
  · refine Fin.addCases (fun u => ?_) (fun u => ?_) k
    · have hne : Fin.castAdd n' u ≠ Fin.natAdd n i' := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      by_cases hu : u = i
      · subst hu
        simp [Border.negRow, Border.Q, Border.M, Function.update_apply, Matrix.updateRow_apply, hne]
      · have hu' : Fin.castAdd n' u ≠ Fin.castAdd n' i := fun e =>
          hu (Fin.castAdd_injective _ _ e)
        simp [Border.negRow, Border.Q, Border.M, Function.update_apply, Matrix.updateRow_apply, hne,
          hu, hu']
    · have hne : Fin.natAdd n u ≠ Fin.castAdd n' i := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      by_cases hu : u = i'
      · subst hu
        first
        | (simp [Border.negRow, Border.Q, hne]; done)
        | (refine Eq.trans ?_ (congrFun Matrix.updateRow_self l).symm
           refine Eq.trans ?_ (neg_inj.2 (congrFun (Matrix.updateRow_ne hne) l).symm)
           simp [Border.M])
      · have hu' : Fin.natAdd n u ≠ Fin.natAdd n i' := fun e =>
          hu (Fin.natAdd_injective _ _ e)
        simp [Border.negRow, Border.Q, Border.M, Function.update_apply, Matrix.updateRow_apply, hne,
          hu, hu']

theorem isFraming_congr {U T : Type*} [AddCommGroup T] [Module ℝ T] {D : U → T} {U0 : Set U}
    {T0 : Set T} {Q0 : Set (U → ℝ)} {b b' : Border U T} (h : b = b')
    [AddCommGroup U] [Module ℝ U] (hb : b'.IsFraming D U0 T0 Q0) :
    b.IsFraming D U0 T0 Q0 :=
  h ▸ hb

theorem transportSign_congr_borders {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {f0 f0' f1 f1' : Border U T} {s : ℤ} (h0 : f0 = f0') (h1 : f1 = f1')
    (h : TransportSign D U0 T0 Q0 f0' f1' s) : TransportSign D U0 T0 Q0 f0 f1 s :=
  h0 ▸ h1 ▸ h

theorem isFramed_reverse {C : EndOperator} {r : Vec} (h : C.IsFramed r) (i : Fin C.index) :
    (reverseEquation C i).IsFramed r := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  exact isFraming_congr (negRow_eq _ (fun ξ k => C.forms k ξ) i)
    (Border.IsFraming.negRow h.2.2.2 neg_mem_discForms i)

/-- Reversing its orientation leaves a capping operator one. -/
theorem isCapping_reverse {c : LinkChord K p} {C : EndOperator} (h : IsCapping J c C)
    (i : Fin C.index) : IsCapping J c (reverseEquation C i) :=
  ⟨h.1, h.2.1, isFramed_reverse h.2.2 i⟩

/-- Reversing its orientation leaves a cocapping operator one. -/
theorem isCocapping_reverse {c : LinkChord K p} {C : EndOperator} (h : IsCocapping J c C)
    (i : Fin C.index) : IsCocapping J c (reverseEquation C i) := by
  refine ⟨h.1, h.2.1, h.2.2.1, isFramed_reverse h.2.2.2.1 i, fun k => ?_⟩
  by_cases hk : k = i
  · have e : (reverseEquation C i).forms k = fun ξ => -C.forms k ξ :=
      funext fun ξ => if_pos hk
    rw [e]
    exact neg_mem_discForms _ (h.2.2.2.2 k)
  · have e : (reverseEquation C i).forms k = C.forms k := funext fun ξ => if_neg hk
    rw [e]
    exact h.2.2.2.2 k

/-- Reversed together, the two operators of a chord stay coherent. -/
theorem areCoherent_reverse {c : LinkChord K p} {C C' : EndOperator} (h : AreCoherent J c C C')
    (i : Fin C.index) (i' : Fin C'.index) :
    AreCoherent J c (reverseEquation C i) (reverseEquation C' i') := by
  obtain ⟨hex, hcoh⟩ := h
  refine ⟨hex, fun R hR => ?_⟩
  obtain ⟨ε₀, hε, hall⟩ := hcoh R hR
  refine ⟨ε₀, hε, fun ε hε' => ⟨(hall ε hε').1, fun Φ hΦ => ?_⟩⟩
  have hT := (hall ε hε').2 Φ hΦ
  obtain ⟨⟨-, -, -⟩, F, hF⟩ := hT.1 0 ⟨le_rfl, zero_le_one⟩
  have h0 : (0 : ℂ → Vec) ∈ closedTargets := hF ▸ F.zero_mem
  have hs : ∀ a ∈ closedTargets, ∀ b ∈ closedTargets, a - b ∈ closedTargets := by
    rw [← hF]
    exact fun a ha b hb => F.sub_mem ha hb
  have h2 := (hT.negRow_left neg_mem_discForms h0 hs (Fin.castAdd C'.index i)).negRow_left
    neg_mem_discForms h0 hs (Fin.natAdd C.index i')
  rw [neg_neg] at h2
  exact transportSign_congr_borders (negRow_negRow_append _ _ _ _ i i') rfl h2

/-- Reversing an equation of the framing at the end of a family changes its sign. -/
theorem transportSign_negRow_right {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {f0 f1 : Border U T} {s : ℤ} (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    (h : TransportSign D U0 T0 Q0 f0 f1 s) (i : Fin f1.n) :
    TransportSign D U0 T0 Q0 f0 (f1.negRow i) (-s) := by
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h.reverse fun t ht => (h.1 t ht).isLinearMap
  have h2 := h1.negRow_left hQ F.zero_mem (fun a ha b hb => F.sub_mem ha hb) i
  simpa using h2.reverse fun t ht => (h2.1 t ht).isLinearMap

/-- Reversing the capping operator of the chord at infinity reverses the sign of a disc that has
that chord at no finite puncture. -/
theorem hasSign_reverse_top (D : LinkDisc K p J) {cap cap' cocap : LinkChord K p → EndOperator}
    {σ : ℤˣ} (i : Fin (cap D.top).index) (htop : cap' D.top = reverseEquation (cap D.top) i)
    (hrest : ∀ j, cap' (D.chord j) = cap (D.chord j)) (h : D.HasSign cap cocap σ) :
    D.HasSign cap' cocap (-σ) := by
  obtain ⟨⟨hct, hcc⟩, hex, hsig⟩ := h
  refine ⟨⟨htop ▸ isCapping_reverse hct i, fun j => by rw [hrest j]; exact hcc j⟩, hex,
    fun Q hQ => ?_⟩
  obtain ⟨ε₀, hε, hall⟩ := hsig Q hQ
  refine ⟨ε₀, hε, fun ε hε' => ?_⟩
  have hins : D.insertedAt cap' cocap = D.insertedAt cap cocap := funext fun j => by
    rw [LinkDisc.insertedAt, LinkDisc.insertedAt, hrest j]
  have hf : (cap' D.top).frame = (cap D.top).frame := by rw [htop]; rfl
  have hp : (cap' D.top).potential = (cap D.top).potential := by rw [htop]; rfl
  have hC : D.cappedForms cap' cocap Q ε = D.cappedForms cap cocap Q ε := by
    exact congrArg (fun f : Fin D.arity → EndOperator =>
      List.ofFn Q ++ (List.ofFn fun j => List.ofFn fun l (ξ : ℂ → Vec) =>
        (f j).forms l fun ζ => ξ (insertedPoint (D.puncture j) ε ζ)).flatten) hins
  have hg : ∀ Φ, D.IsGauge cap' cocap ε Φ ↔ D.IsGauge cap cocap ε Φ := fun Φ => by
    simp only [LinkDisc.IsGauge, LinkDisc.cappedFrame, hins, hf]
  refine ⟨(hall ε hε').1.imp fun Φ => (hg Φ).2, fun Φ hΦ => ?_⟩
  have hT := (hall ε hε').2 Φ ((hg Φ).1 hΦ)
  have hG : D.gaugedPotential cap' cocap ε Φ = D.gaugedPotential cap cocap ε Φ := by
    funext z
    simp only [LinkDisc.gaugedPotential, gaugePotential, LinkDisc.cappedPotential, hins, hp]
  simp only [hG]
  generalize cap' D.top = C at htop ⊢
  generalize D.cappedForms cap' cocap Q ε = L at hC ⊢
  subst htop hC
  have h2 := transportSign_negRow_right neg_mem_discForms hT i
  rw [Units.val_neg]
  exact transportSign_congr_borders rfl (negRow_eq _ (fun ξ k => (cap D.top).forms k ξ) i) h2

/-! ### One sign -/

/-- A sign rests on capping operators: with an operator of the wrong index at infinity there is
none, and the operators glued at a positive finite puncture and at a negative one at its chord have
four equations together. -/
theorem cappingOperators_of_hasSign (D : LinkDisc K p J)
    {cap cocap : LinkChord K p → EndOperator} {σ : ℤˣ} (h : D.HasSign cap cocap σ) :
    (cap D.top).index = D.top.capIndex ∧ ∀ i, D.isPositive i = true →
      (cap (D.chord i)).index + (cocap (D.chord i)).index = 4 :=
  ⟨h.1.1.1, fun i hi => index_add (h.1.2 i).1 ((h.1.2 i).2 hi).1⟩

/-- A disc has at most one sign. -/
theorem hasSign_unique (D : LinkDisc K p J) {cap cocap : LinkChord K p → EndOperator}
    {σ σ' : ℤˣ} (h : D.HasSign cap cocap σ) (h' : D.HasSign cap cocap σ') : σ = σ' := by
  obtain ⟨-, ⟨Q, hQ⟩, hsig⟩ := h
  obtain ⟨ε₀, hε, hall⟩ := hsig Q hQ
  obtain ⟨ε₁, hε₁, hall'⟩ := h'.2.2 Q hQ
  have hm := lt_min hε hε₁
  obtain ⟨⟨Φ, hΦ⟩, hT⟩ := hall (min ε₀ ε₁ / 2)
    ⟨by linarith, by linarith [min_le_left ε₀ ε₁]⟩
  exact Units.ext ((hT Φ hΦ).eq_sign
    ((hall' _ ⟨by linarith, by linarith [min_le_right ε₀ ε₁]⟩).2 Φ hΦ))

theorem negRow_append_left {U T : Type*} {n n' : ℕ} (ψ : Fin 1 → T) (a : U → Fin n → ℝ)
    (b : U → Fin n' → ℝ) (m : Fin n' → ℝ) (i : Fin n) :
    (⟨1, n + n', ψ, fun ξ => Fin.append (fun k => if k = i then -a ξ k else a ξ k) (b ξ),
        Matrix.of fun k _ => Fin.append (fun _ : Fin n => (0 : ℝ)) m k⟩ : Border U T) =
      Border.negRow ⟨1, n + n', ψ, fun ξ => Fin.append (a ξ) (b ξ),
        Matrix.of fun k _ => Fin.append (fun _ : Fin n => (0 : ℝ)) m k⟩ (Fin.castAdd n' i) := by
  refine border_congr (funext fun ξ => funext fun k => ?_) (Matrix.ext fun k l => ?_) <;>
  · refine Fin.addCases (fun u => ?_) (fun u => ?_) k
    · by_cases hu : u = i
      · subst hu
        simp [Border.Q, Border.M, Matrix.updateRow_apply]
      · have hu' : Fin.castAdd n' u ≠ Fin.castAdd n' i := fun e =>
          hu (Fin.castAdd_injective _ _ e)
        simp [Border.Q, Border.M, Matrix.updateRow_apply, hu, hu']
    · have hne : Fin.natAdd n u ≠ Fin.castAdd n' i := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      simp [Border.Q, Border.M, Matrix.updateRow_apply, hne]

/-- Reversing one of two coherent operators destroys coherence. -/
theorem not_areCoherent_reverse_one {c : LinkChord K p} {C C' : EndOperator}
    (h : AreCoherent J c C C') (i : Fin C.index) :
    ¬ AreCoherent J c (reverseEquation C i) C' := by
  intro h'
  obtain ⟨⟨R, hR⟩, hcoh⟩ := h
  obtain ⟨ε₀, hε, hall⟩ := hcoh R hR
  obtain ⟨ε₁, hε₁, hall'⟩ := h'.2 R hR
  have hm := lt_min hε hε₁
  obtain ⟨⟨Φ, hΦ⟩, hT⟩ := hall (min ε₀ ε₁ / 2)
    ⟨by linarith, by linarith [min_le_left ε₀ ε₁]⟩
  replace hT := hT Φ hΦ
  have hT' := (hall' _ ⟨by linarith, by linarith [min_le_right ε₀ ε₁]⟩).2 Φ hΦ
  obtain ⟨-, F, hF⟩ := hT.1 0 ⟨le_rfl, zero_le_one⟩
  have h0 : (0 : ℂ → Vec) ∈ closedTargets := hF ▸ F.zero_mem
  have hs : ∀ a ∈ closedTargets, ∀ b ∈ closedTargets, a - b ∈ closedTargets := by
    rw [← hF]
    exact fun a ha b hb => F.sub_mem ha hb
  have h2 := hT.negRow_left neg_mem_discForms h0 hs (Fin.castAdd C'.index i)
  have h3 := transportSign_congr_borders (negRow_append_left _ _ _ _ i).symm rfl hT'
  exact absurd (h2.eq_sign h3) (by norm_num)

/-! ### Operators at the finite punctures -/

/-- Equations listed with one of them negated are the row negated. -/
theorem negRow_get {U U' T : Type*} {m : ℕ} (ψ : Fin m → T) (g : U → U')
    {L L' : List (U' → ℝ)} (k : Fin L.length) (h : L' = L.set k fun u => -L.get k u) :
    (⟨m, L'.length, ψ, fun ξ i => L'.get i (g ξ), 0⟩ : Border U T) =
      Border.negRow ⟨m, L.length, ψ, fun ξ i => L.get i (g ξ), 0⟩ k := by
  subst h
  have key : ∀ n (hn : n = L.length) (Q : U → Fin n → ℝ),
      (∀ ξ i, Q ξ i = Function.update (fun i => L.get i (g ξ)) k (-L.get k (g ξ)) (Fin.cast hn i)) →
      (⟨m, n, ψ, Q, 0⟩ : Border U T) =
        Border.negRow ⟨m, L.length, ψ, fun ξ i => L.get i (g ξ), 0⟩ k := by
    rintro _ rfl Q hQ
    exact border_congr (funext fun ξ => funext fun i => hQ ξ i)
      (Matrix.ext fun i l => by simp [Border.M, Matrix.updateRow_apply])
  refine key _ (List.length_set ..) _ fun ξ i => ?_
  rcases i with ⟨i, hi⟩
  simp only [List.get_eq_getElem, List.getElem_set, Function.update_apply, Fin.ext_iff,
    Fin.val_cast, eq_comm (a := (k : ℕ))]
  split_ifs <;> rfl

/-- Negating one member of one block of a flattened family negates one member of the whole. -/
theorem exists_flatten_eq_set {α : Type*} {n : ℕ} (pre : List α) (f f' : Fin n → List α)
    (j : Fin n) (hrest : ∀ k, k ≠ j → f' k = f k) (neg : α → α) (i : Fin (f j).length)
    (hj : f' j = (f j).set i (neg ((f j).get i))) :
    ∃ k : Fin (pre ++ (List.ofFn f).flatten).length,
      pre ++ (List.ofFn f').flatten = (pre ++ (List.ofFn f).flatten).set k
        (neg ((pre ++ (List.ofFn f).flatten).get k)) := by
  induction n generalizing pre with
  | zero => exact j.elim0
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · have hr : (fun k : Fin n => f' k.succ) = fun k => f k.succ :=
        funext fun k => hrest _ (Fin.succ_ne_zero k)
      have hi : pre.length + i < (pre ++ (List.ofFn f).flatten).length := by
        simp [List.ofFn_succ]; omega
      refine ⟨⟨pre.length + i, hi⟩, ?_⟩
      simp [List.ofFn_succ, hj, hr, List.set_append_right, List.getElem_append_right,
        List.set_append_left, List.getElem_append_left]
    · obtain ⟨k, hk⟩ := ih (pre ++ f 0) (fun k => f k.succ) (fun k => f' k.succ) j
        (fun k hk => hrest _ fun e => hk (Fin.succ_injective _ e)) i hj
      have e : pre ++ (List.ofFn f).flatten =
          (pre ++ f 0) ++ (List.ofFn fun k => f k.succ).flatten := by
        simp [List.ofFn_succ]
      refine ⟨k.cast (by rw [e]), ?_⟩
      simp only [List.ofFn_succ, List.flatten_cons, hrest 0 (Fin.succ_ne_zero j).symm,
        ← List.append_assoc, List.get_eq_getElem, Fin.val_cast]
      simpa using hk

/-- The equations of a reversed operator, read on other sections. -/
theorem forms_reverse {U : Type*} {C₀ C : EndOperator} (h : C₀ = C) (i : Fin C.index)
    (g : U → ℂ → Vec) (i' : Fin (List.ofFn fun l u => C₀.forms l (g u)).length)
    (hi : (i' : ℕ) = i) :
    (List.ofFn fun l u => (reverseEquation C i).forms l (g u)) =
      (List.ofFn fun l u => C₀.forms l (g u)).set i' fun u =>
        -(List.ofFn fun l u => C₀.forms l (g u)).get i' u := by
  subst h
  refine List.ext_getElem (by simp [reverseEquation, EndOperator.index]) fun l h1 h2 => ?_
  funext u
  simp only [List.getElem_set, List.getElem_ofFn, List.get_eq_getElem, hi]
  by_cases e : (i : ℕ) = l
  · subst e
    rw [if_pos rfl]
    exact if_pos (Fin.ext rfl)
  · rw [if_neg e]
    exact if_neg fun h => e (congrArg Fin.val h).symm

/-- Reversing the operator glued in at one finite puncture reverses the sign. -/
theorem hasSign_reverse_inserted (D : LinkDisc K p J)
    {cap cap' cocap cocap' : LinkChord K p → EndOperator} {σ : ℤˣ} (j : Fin D.arity)
    (i : Fin (D.insertedAt cap cocap j).index) (hcap : D.HasCappingOperators cap' cocap')
    (hj : D.insertedAt cap' cocap' j = reverseEquation (D.insertedAt cap cocap j) i)
    (htop : cap' D.top = cap D.top)
    (hrest : ∀ k ≠ j, D.insertedAt cap' cocap' k = D.insertedAt cap cocap k)
    (h : D.HasSign cap cocap σ) : D.HasSign cap' cocap' (-σ) := by
  obtain ⟨-, hex, hsig⟩ := h
  refine ⟨hcap, hex, fun Q hQ => ?_⟩
  obtain ⟨ε₀, hε, hall⟩ := hsig Q hQ
  refine ⟨ε₀, hε, fun ε hε' => ?_⟩
  have hf (k) : (D.insertedAt cap' cocap' k).frame = (D.insertedAt cap cocap k).frame ∧
      (D.insertedAt cap' cocap' k).potential = (D.insertedAt cap cocap k).potential := by
    rcases eq_or_ne k j with rfl | hk
    · rw [hj]
      exact ⟨rfl, rfl⟩
    · rw [hrest k hk]
      exact ⟨rfl, rfl⟩
  have hg (Φ) : D.IsGauge cap' cocap' ε Φ ↔ D.IsGauge cap cocap ε Φ := by
    simp only [LinkDisc.IsGauge, LinkDisc.cappedFrame, hf, htop]
  refine ⟨(hall ε hε').1.imp fun Φ => (hg Φ).2, fun Φ hΦ => ?_⟩
  have hT := (hall ε hε').2 Φ ((hg Φ).1 hΦ)
  have hG : D.gaugedPotential cap' cocap' ε Φ = D.gaugedPotential cap cocap ε Φ := by
    funext z
    simp only [LinkDisc.gaugedPotential, gaugePotential, LinkDisc.cappedPotential, hf, htop]
  obtain ⟨k, hk⟩ := exists_flatten_eq_set (List.ofFn Q)
    (fun k => List.ofFn fun l (ξ : ℂ → Vec) => (D.insertedAt cap cocap k).forms l fun ζ =>
      ξ (insertedPoint (D.puncture k) ε ζ))
    (fun k => List.ofFn fun l (ξ : ℂ → Vec) => (D.insertedAt cap' cocap' k).forms l fun ζ =>
      ξ (insertedPoint (D.puncture k) ε ζ))
    j (fun k hk => by rw [hrest k hk]) (fun q ξ => -q ξ) ⟨i, by rw [List.length_ofFn]; exact i.2⟩
    (by rw [hj]; exact forms_reverse rfl i _ _ rfl)
  obtain ⟨⟨E, hE, -⟩, F, hF⟩ := hT.1 0 ⟨le_rfl, zero_le_one⟩
  have h2 := hT.negRow_left neg_mem_discForms (hF ▸ F.zero_mem)
    (hF ▸ fun a ha b hb => F.sub_mem ha hb) k
  simp only [hG]
  rw [Units.val_neg, htop]
  exact transportSign_congr_borders (negRow_get _ (fun (ξ : ℂ → Vec) z => Φ z (ξ z)) k hk) rfl h2

/-- Reversing the capping operator glued in at one negative puncture reverses the sign. -/
theorem hasSign_reverse_negative (D : LinkDisc K p J)
    {cap cap' cocap : LinkChord K p → EndOperator} {σ : ℤˣ} (j : Fin D.arity)
    (hj : D.isPositive j = false) (i : Fin (cap (D.chord j)).index)
    (hchord : cap' (D.chord j) = reverseEquation (cap (D.chord j)) i)
    (htop : cap' D.top = cap D.top) (hrest : ∀ k ≠ j, cap' (D.chord k) = cap (D.chord k))
    (h : D.HasSign cap cocap σ) : D.HasSign cap' cocap (-σ) := by
  have h1 : D.insertedAt cap cocap j = cap (D.chord j) := (insertedAt_apply D cap cocap j).1 hj
  refine hasSign_reverse_inserted D j (Fin.cast (congrArg EndOperator.index h1.symm) i)
    ⟨htop ▸ h.1.1, fun k => ?_⟩ ?_ htop (fun k hk => ?_) h
  · rcases eq_or_ne k j with rfl | hk
    · exact ⟨hchord ▸ isCapping_reverse (h.1.2 k).1 i, fun hp => absurd hp (by simp [hj])⟩
    · rw [hrest k hk]
      exact h.1.2 k
  · rw [(insertedAt_apply D cap' cocap j).1 hj, hchord]
    generalize D.insertedAt cap cocap j = C at h1
    subst h1
    rfl
  · rw [LinkDisc.insertedAt, LinkDisc.insertedAt, hrest k hk]

/-- Reversing both operators of the chord at one positive finite puncture, so that they stay
coherent, reverses the sign. -/
theorem hasSign_reverse_positive (D : LinkDisc K p J)
    {cap cap' cocap cocap' : LinkChord K p → EndOperator} {σ : ℤˣ} (j : Fin D.arity)
    (hj : D.isPositive j = true) (i : Fin (cap (D.chord j)).index)
    (i' : Fin (cocap (D.chord j)).index)
    (hcap : cap' (D.chord j) = reverseEquation (cap (D.chord j)) i)
    (hcocap : cocap' (D.chord j) = reverseEquation (cocap (D.chord j)) i')
    (htop : cap' D.top = cap D.top)
    (hrest : ∀ k ≠ j, cap' (D.chord k) = cap (D.chord k) ∧ cocap' (D.chord k) = cocap (D.chord k))
    (h : D.HasSign cap cocap σ) : D.HasSign cap' cocap' (-σ) := by
  have h1 : D.insertedAt cap cocap j = cocap (D.chord j) := (insertedAt_apply D cap cocap j).2 hj
  refine hasSign_reverse_inserted D j (Fin.cast (congrArg EndOperator.index h1.symm) i')
    ⟨htop ▸ h.1.1, fun k => ?_⟩ ?_ htop (fun k hk => ?_) h
  · rcases eq_or_ne k j with rfl | hk
    · rw [hcap, hcocap]
      exact ⟨isCapping_reverse (h.1.2 k).1 i, fun _ => ⟨isCocapping_reverse ((h.1.2 k).2 hj).1 i',
        areCoherent_reverse ((h.1.2 k).2 hj).2 i i'⟩⟩
    · rw [(hrest k hk).1, (hrest k hk).2]
      exact h.1.2 k
  · rw [(insertedAt_apply D cap' cocap' j).2 hj, hcocap]
    generalize D.insertedAt cap cocap j = C at h1
    subst h1
    rfl
  · rw [LinkDisc.insertedAt, LinkDisc.insertedAt, (hrest k hk).1, (hrest k hk).2]

/-- A sign rests on coherent operators: reversing only the cocapping operator at a positive finite
puncture leaves the disc without a sign. -/
theorem not_hasSign_reverse_cocapping (D : LinkDisc K p J)
    {cap cocap cocap' : LinkChord K p → EndOperator} {σ σ' : ℤˣ} (j : Fin D.arity)
    (hj : D.isPositive j = true) (i : Fin (cocap (D.chord j)).index)
    (hcocap : cocap' (D.chord j) = reverseEquation (cocap (D.chord j)) i)
    (h : D.HasSign cap cocap σ) : ¬ D.HasSign cap cocap' σ' := by
  intro h'
  have h1 := ((h'.1.2 j).2 hj).2
  rw [hcocap] at h1
  have h2 : 0 < (cap (D.chord j)).index := by
    rw [(h.1.2 j).1.1, LinkChord.capIndex]
    omega
  exact not_areCoherent_reverse_one h1 ⟨0, h2⟩ (areCoherent_reverse ((h.1.2 j).2 hj).2 ⟨0, h2⟩ i)

/-! ### Coherent operators -/

/-- **Coherent operators exist** at every nondegenerate chord, for every cylindrical structure. -/
theorem exists_areCoherent (hJ : IsCylindrical J) (h : HasNondegenerateLinkChords K p)
    (c : LinkChord K p) : ∃ C C', IsCapping J c C ∧ IsCocapping J c C' ∧ AreCoherent J c C C' :=
  c.exists_areCoherent hJ h.hasMorseLinkChords

theorem reverseEquation_eq (C : EndOperator) (i : Fin C.index) :
    reverseEquation C i = C.negForm i := by
  have h : (fun (k : Fin C.index) (ξ : ℂ → Vec) => if k = i then -C.forms k ξ else C.forms k ξ) =
      fun k ξ => Function.update (fun j => C.forms j ξ) i (-C.forms i ξ) k := by
    funext k ξ
    rw [Function.update_apply]
    split_ifs with hk
    · rw [hk]
    · rfl
  rw [reverseEquation, h]
  rfl

/-- **Of the two orientations of a capping operator exactly one is coherent** with a given
cocapping operator. -/
theorem areCoherent_reverse_iff (h : HasNondegenerateLinkChords K p) {c : LinkChord K p}
    {C C' : EndOperator} (hC : IsCapping J c C) (hC' : IsCocapping J c C') (i : Fin C.index) :
    AreCoherent J c (reverseEquation C i) C' ↔ ¬ AreCoherent J c C C' := by
  refine ⟨fun h1 h2 => not_areCoherent_reverse_one h2 i h1, fun h1 => ?_⟩
  rw [reverseEquation_eq]
  exact (hC.areCoherent_or h.hasMorseLinkChords hC' i).resolve_left h1

/-! ### Regular discs -/

/-- **The strips over nondegenerate chords are regular**, for every cylindrical structure. -/
theorem isRegular_trivialStrip (hJ : IsCylindrical J) (h : HasNondegenerateLinkChords K p)
    (c : LinkChord K p) : (LinkDiscSanity.trivialStrip hJ c one_pos).IsRegular := by
  refine LinkDisc.isRegular_of_eq_cylinder _ h.hasMorseLinkChords ⟨0, Nat.one_pos⟩ rfl rfl rfl
    one_pos fun z hz => ?_
  have h0 : z ≠ 0 := fun h => hz.2 ⟨0, Nat.one_pos⟩ (h.trans Complex.ofReal_zero.symm)
  have h1 := LinkDiscSanity.flowStrip_exp_zero (x := c.start) (L := c.length) (a := 1)
    (w := Complex.log z) (Complex.log_im z ▸ Complex.arg_nonneg_iff.2 hz.1)
    (Complex.log_im z ▸ Complex.arg_le_pi z)
  rw [Complex.exp_log h0] at h1
  refine h1.trans ?_
  simp [LinkDiscSanity.trivialStrip, LinkChord.cylinder, flowCylinder, scaleFibre]

/-- **Regularity is generic**: every knot is isotopic to one with a structure for which all the
discs to be counted are regular. -/
theorem exists_forall_isRegular (K : SpaceKnot) : ∃ (K' : SpaceKnot) (p : Space)
    (J : Phase → Phase →L[ℝ] Phase), K'.IsotopicB K ∧ HasNondegenerateLinkChords K' p ∧
      IsCylindrical J ∧
      ∀ D : LinkDisc K' p J, D.IsDifferentialShape ∨ D.IsProductShape → D.IsRegular := by
  obtain ⟨K', p, -, -, -, hK, h, hl, -⟩ := exists_halfTurns K
  obtain ⟨R, hR⟩ := (((K'.periodic 0).compact_of_continuous (by positivity)
    (K'.contDiff 0).continuous).isBounded).exists_norm_le
  have hstd : IsAdmissible standard :=
    ⟨StructureModels.isCylindrical_standard, 0, fun x _ _ v => StructureModels.standard_apply x v⟩
  obtain ⟨J, -, hJ⟩ := hstd.exists_isRegularStructure (ι := Unit) (K := fun _ => K')
    (p := fun _ => p) (fun _ => h) (fun _ => hl) (R := max R ‖p‖ + 1) (fun _ =>
      ⟨fun s => (hR _ (Set.mem_range_self s)).trans_lt (by linarith [le_max_left R ‖p‖]),
        by linarith [le_max_right R ‖p‖]⟩)
  have h1 := (hJ 0 ()).2.1
  exact ⟨K', p, J 0, hK, h1.nondegenerate, h1.cylindrical, h1.regular⟩

/-- The solutions of the linearised equation of a disc whose punctures and ends may move. -/
def solutions (D : LinkDisc K p J) : Set (ℂ → Vec) :=
  {X | dbarOperator D.puncture D.potential X = 0 ∧
    ∃ v : Fin (D.arity * 2) → ℝ, X - ∑ j, v j • D.endVariation j ∈ D.sections}

/-- **The dimension formula.**  Translation and scaling of the domain and translation in the
symplectisation solve the linearised equation of a disc, and if the disc is regular, then the
solutions have the dimension of its moduli space and two more, for the symmetries of the domain. -/
theorem isRegular_solutions (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J) :
    (D.translationField ∈ solutions D ∧ D.scalingField ∈ solutions D ∧
      D.radialField ∈ solutions D) ∧
    (HasNondegenerateLinkChords K p → D.IsRegular → ∃ (n : ℕ) (b : Fin n → ℂ → Vec),
      (n : ℤ) = D.dimension + 2 ∧ LinearIndependent ℝ b ∧
        solutions D = Submodule.span ℝ (Set.range b)) := by
  have h1 := D.isSolution_symmetryFields hp
  refine ⟨⟨h1 0, h1 1, h1 2⟩, fun h hD => ?_⟩
  obtain ⟨m, Q, hm, hQ, hQ0⟩ := D.exists_isFramedBy h.hasMorseLinkChords hD
  have hs := D.contDiffOn_endVariation
  have hlin i : IsLinearMap ℝ (Q i) := isLinearMap_discForm (hQ.2.1 i)
  have hb (y : Fin m → ℝ) : ∃ X ∈ solutions D, ∀ i, Q i X = y i := by
    obtain ⟨ξ, hξ, v, h2, h3⟩ : ∃ ξ ∈ D.sections, ∃ v : Fin (D.arity * 2) → ℝ,
        dbarOperator D.puncture D.potential ξ + ∑ j, v j • D.endImage j = 0 ∧
          ∀ i, Q i ξ = y i := by
      have hQ' : Border.IsFraming
          (⟨D.arity * 2, m, D.endImage, fun ξ i => Q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
          (dbarOperator D.puncture D.potential) D.sections (discTargets D.puncture)
          (discForms D.puncture) := hQ
      obtain ⟨⟨ξ, v⟩, ⟨h2, h3⟩, -⟩ := hQ'.2.2.2.2 0 (discTargetSpace _).zero_mem y
      refine ⟨ξ, h2, v, congrArg Prod.fst h3, fun i => ?_⟩
      have h4 : Q i ξ + (0 : Matrix (Fin m) (Fin (D.arity * 2)) ℝ).mulVec v i = y i :=
        congrFun (congrArg Prod.snd h3) i
      simpa using h4
    have h4 := dbarOperator_sum (B := D.potential) (s := Finset.univ) hs v
    refine ⟨ξ + ∑ j, v j • D.endVariation j, ⟨?_, v, ?_⟩, fun i => ?_⟩
    · exact (dbarOperator_add hξ.2.1 h4.1).trans ((congrArg (_ + ·) h4.2).trans h2)
    · rw [add_sub_cancel_right]
      exact hξ
    · have h5 : Q i (∑ j, v j • D.endVariation j) = 0 := by
        rw [← IsLinearMap.mk'_apply (hlin i), map_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [map_smul, IsLinearMap.mk'_apply]
          exact mul_eq_zero_of_right _ (hQ0 i j)
      rw [(hlin i).map_add, h5, add_zero, h3]
  choose b hb hbQ using fun i : Fin m => hb (Pi.single i 1)
  have hQb (a : Fin m → ℝ) (k) : Q k (∑ i, a i • b i) = a k := by
    rw [← IsLinearMap.mk'_apply (hlin k), map_sum]
    simp only [map_smul, IsLinearMap.mk'_apply, hbQ, smul_eq_mul]
    simp [Pi.single_apply]
  refine ⟨m, b, hm, Fintype.linearIndependent_iff.2 fun a ha k => ?_, Set.Subset.antisymm ?_ ?_⟩
  · rw [← hQb a k, ha]
    exact (hlin k).map_zero
  · intro X hX
    have h2 := FramedTarget.IsSolution.sum hs (s := Finset.univ) hb fun i => Q i X
    have h3 := FramedTarget.IsSolution.add hs hX (h2.smul hs (-1))
    rw [neg_one_smul, ← sub_eq_add_neg] at h3
    have h4 := h3.eq_zero hs hQ hQ0 fun i => by
      rw [(hlin i).map_sub, hQb, sub_self]
    rw [sub_eq_zero.1 h4]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro X hX
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hX
    exact FramedTarget.IsSolution.sum hs hb a

/-- Regular discs have positive dimension, but for the strips over chords. -/
theorem one_le_dimension (h : HasNondegenerateLinkChords K p) (D : LinkDisc K p J)
    (hD : D.IsRegular) (h' : ¬ (D.arity = 1 ∧ ∀ i, D.chord i = D.top ∧ D.isPositive i = false)) :
    1 ≤ D.dimension :=
  D.one_le_dimension h.hasMorseLinkChords hD h'

/-! ### Discs with a sign -/

/-- Only a rigid disc has a sign: one whose moduli space has dimension one, translation in the
symplectisation included. -/
theorem dimension_eq_one (D : LinkDisc K p J) {cap cocap : LinkChord K p → EndOperator} {σ : ℤˣ}
    (h : D.HasSign cap cocap σ) : D.dimension = 1 :=
  h.dimension_eq_one

/-- No strip over a chord has a sign, for any operators. -/
theorem not_hasSign_trivialStrip (hJ : IsCylindrical J) (c : LinkChord K p)
    (cap cocap : LinkChord K p → EndOperator) (σ : ℤˣ) :
    ¬ (LinkDiscSanity.trivialStrip hJ c one_pos).HasSign cap cocap σ := fun h => by
  have h1 := dimension_eq_one _ h
  have h2 : (LinkDiscSanity.trivialStrip hJ c one_pos).dimension =
      (c.degree : ℤ) + ∑ _ : Fin 1, -(c.degree : ℤ) := rfl
  simp [h2] at h1

/-- **The discs with a sign** are the regular ones of dimension one. -/
theorem exists_hasSign_iff (h : HasNondegenerateLinkChords K p) (D : LinkDisc K p J)
    {cap cocap : LinkChord K p → EndOperator} (hcap : D.HasCappingOperators cap cocap) :
    (∃ σ, D.HasSign cap cocap σ) ↔ D.IsRegular ∧ D.dimension = 1 := by
  refine ⟨fun ⟨σ, hσ⟩ => ⟨fun f hf => ?_, dimension_eq_one D hσ⟩, fun ⟨h1, h2⟩ =>
    (D.existsUnique_hasSign h.hasMorseLinkChords h1 h2 hcap).exists⟩
  obtain ⟨Q, -, hQ, -⟩ := hσ.2.1
  obtain ⟨⟨ξ, v⟩, ⟨h1, h2⟩, -⟩ := hQ.2.2.2.2 f hf 0
  exact ⟨ξ, h1, v, congrArg Prod.fst h2⟩

/-- The discs of the torus have the same signs as discs of the link, for equations that carry the
orientations of the capping operators. -/
theorem hasSign_toLinkDisc (hp : ∀ s, K 0 s ≠ p) (h : HasNondegenerateChords K)
    {cap : ∀ c : ReebChord K, CappingOperator J c}
    {P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ} (hP : ∀ c, (cap c).IsPositive (P c))
    {capL cocap : LinkChord K p → EndOperator} (hcap : ∀ c : ReebChord K,
      capL (c.toLinkChord p) = ((cap c).frame, (cap c).potential, ⟨c.degree + 2, P c⟩))
    (D : ConeDisc K J) (σ : ℤˣ) :
    (D.toLinkDisc p).HasSign capL cocap σ ↔ D.HasSign cap σ := by
  rw [ConeDisc.hasSign_iff_framed h.hasMorseChords hP]
  set E := fun c => (cap c).framed (hP c)
  replace hcap (c : ReebChord K) : capL (c.toLinkChord p) = (E c).toEndOperator := hcap c
  let t : (linkKind (fun _ _ _ => True) (ReebChord.toLinkChord p) fun c =>
    (E c).toEndOperator).Disc := linkDisc D
  rw [LinkDisc.hasSign_iff, and_iff_right]
  · refine Iff.trans ?_ (hasSign_torusDisc hp t σ).symm
    have h1 : (D.toLinkDisc p).insertedAt capL cocap =
        fun i => (E (D.negative i)).toEndOperator := funext fun i => hcap _
    rw [h1, show capL (D.toLinkDisc p).top = _ from hcap _]
    rfl
  · exact ⟨hcap D.positive ▸ isCapping_toEndOperator hp _, fun i =>
      ⟨hcap (D.negative i) ▸ isCapping_toEndOperator hp _, fun h => absurd h Bool.false_ne_true⟩⟩

/-- **The signs over an unknot.**  For suitable operators every pure chord of degree one has four
discs without finite punctures, all with the sign `1`, and from every pure chord of degree two there
are strips of both signs. -/
theorem exists_hasSign_unknot :
    ∃ (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase)
      (cap cocap : LinkChord K p → EndOperator), K.IsotopicB Knot.unknot ∧
      (∃ c e : LinkChord K p, (c.IsPure ∧ c.degree = 1) ∧ e.IsPure ∧ e.degree = 2) ∧
      (∀ c : LinkChord K p, c.IsPure → c.degree = 1 → ∃ D : Fin 4 → LinkDisc K p J,
        (Pairwise fun i j => ¬ (D i).IsSame (D j)) ∧
        ∀ i, (D i).top = c ∧ (D i).arity = 0 ∧ ∀ σ, (D i).HasSign cap cocap σ ↔ σ = 1) ∧
      ∀ e : LinkChord K p, e.IsPure → e.degree = 2 → ∀ δ : ℤˣ, ∃ E : LinkDisc K p J,
        E.IsDifferentialShape ∧ E.top = e ∧ E.arity = 1 ∧ ∀ σ, E.HasSign cap cocap σ ↔ σ = δ := by
  classical
  obtain ⟨K, J, E, hK, hJ, ⟨c₀, e₀, hc₀, he₀⟩, h1, h2⟩ := UnknotDiscs.exists_signs
  obtain ⟨p, hp⟩ := hJ.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  choose cap hE e using fun c => (E c).exists_framed_eq
  let capL (c : LinkChord K p) : EndOperator :=
    if h : c.IsPure then (E (c.toReebChord h)).toEndOperator else (E c₀).toEndOperator
  have hcap (c : ReebChord K) : capL (c.toLinkChord p) =
      ((cap c).frame, (cap c).potential, ⟨c.degree + 2, (E c).forms⟩) :=
    (dif_pos c.isPure_toLinkChord).trans (congrArg FramedCapping.toEndOperator (e c).symm)
  have key {D : ConeDisc K J} {τ : ℤˣ} (h : D.HasFramedSign E τ) (σ : ℤˣ) :
      (D.toLinkDisc p).HasSign capL capL σ ↔ σ = τ := by
    rw [hasSign_toLinkDisc hp.notMem hJ.transverse.1 hE hcap]
    rw [← funext e, ← ConeDisc.hasSign_iff_framed hJ.transverse.1.hasMorseChords hE] at h
    exact ⟨fun h3 => DiscOrientationSanity.hasSign_unique D h3 h, fun h3 => h3 ▸ h⟩
  refine ⟨K, p, J, capL, capL, hK, ⟨c₀.toLinkChord p, e₀.toLinkChord p,
    ⟨c₀.isPure_toLinkChord, c₀.degree_toLinkChord.trans hc₀⟩, e₀.isPure_toLinkChord,
      e₀.degree_toLinkChord.trans he₀⟩, fun c hc hc1 => ?_, fun e he he2 δ => ?_⟩
  · obtain ⟨D, h3, h4⟩ := h1 (c.toReebChord hc) (by rw [← hc1, LinkChord.degree, dif_pos hc])
    refine ⟨fun i => (D i).toLinkDisc p, fun i j hij h => h3 hij
      (ConeDisc.isSame_toLinkDisc.1 h), fun i => ⟨?_, (h4 i).2.1, key (h4 i).2.2⟩⟩
    exact congrArg (ReebChord.toLinkChord p) (h4 i).1
  · obtain ⟨E, h3, h4, h5⟩ := h2 (e.toReebChord he)
      (by rw [← he2, LinkChord.degree, dif_pos he]) δ
    exact ⟨E.toLinkDisc p, fun _ => rfl, congrArg (ReebChord.toLinkChord p) h3, h4, key h5⟩

/-- **Discs of the product with a sign.**  Every knot is isotopic to one that has, with the fibre
over a point near it, two different discs whose second positive puncture is their only finite one;
they are regular, and for coherent operators each has exactly one sign. -/
theorem exists_hasSign_product (K : SpaceKnot) : ∃ (K' : SpaceKnot) (p : Space)
    (cap cocap : LinkChord K' p → EndOperator) (D : Fin 2 → LinkDisc K' p standard),
    K'.IsotopicB K ∧
    (∀ c, IsCapping standard c (cap c) ∧ IsCocapping standard c (cocap c) ∧
      AreCoherent standard c (cap c) (cocap c)) ∧
    ¬ (D 0).IsSame (D 1) ∧
    ∀ i, (D i).IsProductShape ∧ (D i).IsRegular ∧
      ((D i).arity = 1 ∧ (D i).top.degree = 0 ∧ (D i).dimension = 1) ∧
        ∃! σ, (D i).HasSign cap cocap σ := by
  obtain ⟨K', p, a, b, D, hK, h, -, ⟨ha, ha0⟩, ⟨hb, hb1⟩, -, -, hD, -, hword⟩ := exists_halfTurns K
  choose cap cocap hcap using fun c : LinkChord K' p =>
    c.exists_areCoherent StructureModels.isCylindrical_standard h
  refine ⟨K', p, cap, cocap, D, hK, hcap, fun hsame => ?_, fun i => ?_⟩
  · obtain ⟨N, hN⟩ := exists_isSeifertNormal K'
    obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN p
    obtain ⟨γ, hγ, hDγ⟩ := hword N coord hN hcoord
    have h1 : γ 0 = γ 1 := congrFun ((hsame.hasKnotWord (hDγ 0)).eq (hDγ 1)).1 0
    rw [h1, or_self, left_eq_mul] at hγ
    simp [← ofAdd_zero] at hγ
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hD i
    have h5 : (D i).dimension = 1 := by
      rw [(hD i).1.dimension_eq, ha0, hb1]
      rfl
    exact ⟨⟨h1 ▸ ha, by omega, (h3 _).2, (h3 _).1 ▸ hb, fun j hj => by omega⟩, h4,
      ⟨h2, h1 ▸ ha0, h5⟩,
      (D i).existsUnique_hasSign h h4 h5 ⟨(hcap _).1, fun j => ⟨(hcap _).1, fun _ => (hcap _).2⟩⟩⟩

/-- **Discs that differ by symmetries have the same sign**, for a generic structure. -/
theorem hasSign_of_isSame (hJ : IsRegularLinkStructure K p J) {D E : LinkDisc K p J}
    (hD : D.IsDifferentialShape ∨ D.IsProductShape) (hDE : D.IsSame E)
    {cap cocap : LinkChord K p → EndOperator} {σ : ℤˣ} (h : D.HasSign cap cocap σ) :
    E.HasSign cap cocap σ :=
  h.of_isSame hJ.nondegenerate.hasMorseLinkChords ⟨hJ.cylindrical, hJ.standard_at_infinity⟩
    (fun {x u} hu => hJ.regular ⟨D.arity, x, hu.strictMono, D.isPositive, u, D.top, D.chord,
      D.shape, hu.contDiffOn, hu.fibre_ne_zero, hu.holomorphic, hu.boundary, hu.asymptotic_top,
      hu.asymptotic, hJ.cylindrical⟩ hD) (dimension_eq_one D h) hDE

/-! ### Discs closed at all their ends

A coherent cocapping operator at infinity closes the disc.  The sign is that of the closed problem,
whose equations are those of the symmetries, of the operators at the finite punctures in their order
and of the operator at infinity.  At a chord of degree `n` the last have the index `1 - n`, with
translation at the neck as an unknown, and the others together have the index `n + 2`; so the sign
is the same when the operator at infinity comes first. -/

/-- The linearised equation of a disc. -/
abbrev linearProblem (D : LinkDisc K p J) : DiscProblem :=
  (linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)

/-- The unknown at infinity for the operator `C'` put in there at the scale `ε`: translation in the
symplectisation, cut off on the side of `C'` at the radius `R`. -/
def neckImage (D : LinkDisc K p J) (C' : EndOperator) (R ε : ℝ) (z : ℂ) : Vec :=
  ε • invertForm (C'.operator (neckVariation (D.top.radial J) R)) (ε * z)

/-- The disc with the operators `E i` put in at its finite punctures and `C'` at infinity, all at
the scale `ε`, as a problem on the closed disc with the coefficients `T`: the equations `Q` are
followed by those of the `E i` in their order and those of `C'`. -/
def closedProblem (D : LinkDisc K p J) (E : Fin D.arity → EndOperator) (C' : EndOperator)
    (Q : Fin 3 → (ℂ → Vec) → ℝ) (R ε : ℝ)
    (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) : EndProblem :=
  .ofLists T.1 T.2 (List.ofFn D.endImage ++ [neckImage D C' R ε])
    (List.ofFn Q ++ (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
      (E i).forms l fun z => ξ (D.puncture i + ε * z)).flatten ++
        List.ofFn fun l (ξ : ℂ → Vec) => C'.forms l fun z => ξ (invert z / ε))

theorem neckImage_mem (h : HasMorseLinkChords K p) {D : LinkDisc K p J} {C' : EndOperator}
    (hC' : IsCocapping J D.top C') {R ε : ℝ} (hR : C'.IsStatic R) (hε : 0 < ε) :
    neckImage D C' R ε ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  have h1 := comp_affine_mem_discTargets (y := Fin.elim0) (β := 0) hε (fun i => i.elim0)
    ((hC'.isCap h).image_neck_mem hR)
  simp only [Complex.ofReal_zero, add_zero] at h1
  exact h1

/-- The operators at the finite punctures are capping or cocapping operators of the chords there. -/
theorem isEnd_insertedAt (D : LinkDisc K p J) {cap cocap : LinkChord K p → EndOperator}
    (hcap : D.HasCappingOperators cap cocap) (i : Fin D.arity) :
    bif D.isPositive i then IsCocapping J (D.chord i) (D.insertedAt cap cocap i)
      else IsCapping J (D.chord i) (D.insertedAt cap cocap i) := by
  unfold LinkDisc.insertedAt
  cases hi : D.isPositive i
  · exact (hcap.2 i).1
  · exact ((hcap.2 i).2 hi).1

/-- The coefficients of closed problems: for small scales there are some within every bound. -/
theorem exists_isClosedBy (h : HasNondegenerateLinkChords K p) (D : LinkDisc K p J)
    {cap cocap : LinkChord K p → EndOperator} (hcap : D.HasCappingOperators cap cocap)
    {C' : EndOperator} (hC' : IsCocapping J D.top C') :
    ∃ R' : ℝ, ∀ η > 0, ∃ κ > 0, ∃ t > 0, ∀ ε ∈ Set.Ioo 0 t, ∃ T,
      (linearProblem D).IsClosedBy (D.insertedAt cap cocap) C' (fun _ => ε) ε R' κ η T := by
  have hK := h.hasMorseLinkChords
  have hE := isEnd_insertedAt D hcap
  have hends := D.isDisc.hasEnds (T := linkTarget K p J) (s₀ := false) (top := cap D.top) rfl
    subset_rfl (fun _ _ => rfl) hK hcap.1 hE
  have hB : ContDiffOn ℝ ∞ (linearProblem D).potential (puncturedHalf D.puncture) := by
    obtain ⟨-, -, Φ, A, b, hΦ, -⟩ := D.hasIndex hK
    exact hΦ.contDiffOn_potential
  obtain ⟨R₀, hR₀⟩ := hcap.1.exists_isOpposite hC'
  obtain ⟨R', -, h1⟩ := hends.exists_closed D.isDisc.strictMono.injective hB
    (fun i => (hK.isCap (hE i)).1) (hC'.isCap hK) hR₀
  refine ⟨R', fun η hη => ?_⟩
  obtain ⟨κ, hκ, t, ht, h1⟩ := h1 η hη
  refine ⟨κ, hκ, t, ht, fun ε hε => ?_⟩
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8⟩ := h1 (fun _ => ε) ε (fun _ => hε) hε
  exact ⟨T, hT1, hT2, hT3, hT4, fun i => (hT5 i).2.2, hT6, hT7, hT8⟩

/-- A closed problem has the sign of the disc times that of the two operators at infinity. -/
theorem hasClosedSign_closedProblem (h : HasNondegenerateLinkChords K p) (D : LinkDisc K p J)
    {cap cocap : LinkChord K p → EndOperator} {C' : EndOperator} (hC' : IsCocapping J D.top C')
    {σ κ₀ : ℤˣ} {R : ℝ} (hκ₀ : (cap D.top).HasGluedSign C' (D.top.radial J) R κ₀)
    (hR : C'.IsStatic R) (hσ : D.HasSign cap cocap σ) {Q : Fin 3 → (ℂ → Vec) → ℝ}
    (hQ : D.IsSymmetryFraming Q) :
    ∃ η > 0, ∀ κ > 0, ∀ R' : ℝ, ∃ t > 0, ∀ ε ∈ Set.Ioo 0 t, ∀ T,
      (linearProblem D).IsClosedBy (D.insertedAt cap cocap) C' (fun _ => ε) ε R' κ η T →
        (closedProblem D (D.insertedAt cap cocap) C' Q R ε T).HasClosedSign (κ₀ * σ) := by
  have hK := h.hasMorseLinkChords
  obtain ⟨hcap, -, hsign⟩ := (D.hasSign_iff cap cocap σ).1 hσ
  have hE := isEnd_insertedAt D hcap
  have hends := D.isDisc.hasEnds (T := linkTarget K p J) (s₀ := false) (top := cap D.top) rfl
    subset_rfl (fun _ _ => rfl) hK hcap.1 hE
  obtain ⟨A, η, hη, h2⟩ := DiscProblem.exists_hasClosedSign (P := linearProblem D) (D.hasIndex hK)
    (hcap.1.isCap hK) (fun i => (hK.isCap (hE i)).1) hends hQ.2.1 (hsign Q hQ)
    (even_two.mul_left _) hκ₀
  refine ⟨η, hη, fun κ hκ R' => ?_⟩
  obtain ⟨t, ht, h2⟩ := h2 κ hκ R'
  refine ⟨t, ht, fun ε hε T hT => h2 (fun _ => ε) ε T (fun _ z => z) (neckImage D C' R ε)
    (fun _ => hε) hε hT (fun _ z hz _ => ⟨hz, by simpa using hη.le⟩) (neckImage_mem hK hC' hR hε.1)
    ?_⟩
  have h4 (z : ℂ) : ε⁻¹ • neckImage D C' R ε (z / ε) =
      invertForm (C'.operator (neckVariation (D.top.radial J) R)) z := by
    rw [neckImage, inv_smul_smul₀ hε.1.ne',
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.1.ne')]
  simp only [h4]
  exact C'.isNearNeck_self _ _ hη.le

/-- **The sign of a disc is that of the disc closed at all its ends**, by a cocapping operator at
infinity that is coherent with the capping operator there. -/
theorem hasClosedSign_of_hasSign (h : HasNondegenerateLinkChords K p) (D : LinkDisc K p J)
    {cap cocap : LinkChord K p → EndOperator} {C' : EndOperator} (hC' : IsCocapping J D.top C')
    (hcoh : AreCoherent J D.top (cap D.top) C') {σ : ℤˣ} (hσ : D.HasSign cap cocap σ)
    {Q : Fin 3 → (ℂ → Vec) → ℝ} (hQ : D.IsSymmetryFraming Q) :
    ∃ R R' : ℝ, ∃ κ > 0, ∃ η > 0, ∃ t > 0, ∀ ε ∈ Set.Ioo 0 t,
      (∃ T, (linearProblem D).IsClosedBy (D.insertedAt cap cocap) C' (fun _ => ε) ε R' κ η T) ∧
      ∀ T, (linearProblem D).IsClosedBy (D.insertedAt cap cocap) C' (fun _ => ε) ε R' κ η T →
        (closedProblem D (D.insertedAt cap cocap) C' Q R ε T).HasClosedSign σ := by
  have hK := h.hasMorseLinkChords
  obtain ⟨R₂, hR₂⟩ := (hC'.isCap hK).exists_isStatic
  obtain ⟨R, hR, hRR⟩ := ((hcoh.eventually_hasGluedSign hK hσ.1.1 hC').and
    (Filter.eventually_ge_atTop R₂)).exists
  obtain ⟨R', h1⟩ := exists_isClosedBy h D hσ.1 hC'
  obtain ⟨η, hη, h2⟩ := hasClosedSign_closedProblem h D hC' hR (hR₂.mono hRR) hσ hQ
  obtain ⟨κ, hκ, t₁, ht₁, h1⟩ := h1 η hη
  obtain ⟨t₂, ht₂, h2⟩ := h2 κ hκ R'
  rw [one_mul] at h2
  exact ⟨R, R', κ, hκ, η, hη, min t₁ t₂, lt_min ht₁ ht₂, fun ε hε =>
    ⟨h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩, h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩⟩⟩

/-! ### The gluing sequence

The source orients discs by the sequence `C⁺ ⊕ L ⊕ C₁ ⊕ ⋯ ≈ F`, the operator at infinity first, and
the operators of one chord by `C⁺ ⊕ C⁻ ≈ F`. -/

/-- `C' ⊕ C ≈ F`: glued to the closed disc, the cocapping operator `C'` of a chord, with translation
at the neck, and then the capping operator `C` carry the orientation of the real constants. -/
def IsStandardSum (J : Phase → Phase →L[ℝ] Phase) (c : LinkChord K p) (C' C : EndOperator) : Prop :=
  ∀ R, C'.IsStaticBeyond J (c.cylinder true) (linkCondition K p J c.finish)
      (linkCondition K p J c.start) R →
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ Φ : ℂ → Vec →L[ℂ] Vec, IsClosedGauge C C' ε Φ →
      HasClosedSign (gaugePotential Φ (closedPotential C C' ε))
        ⟨1, C'.index + C.index,
          fun _ z => (Φ z).inverse (invertForm (C'.operator (neckVariation (c.radial J) R)) z),
          fun ξ => Fin.append (fun i => C'.forms i fun z => Φ (invert z) (ξ (invert z)))
            fun i => C.forms i fun z => Φ (ε • z) (ξ (ε • z)),
          Matrix.of fun i _ => Fin.append (fun i => C'.forms i (neckVariation (c.radial J) R))
            (fun _ : Fin C.index => (0 : ℝ)) i⟩ 1

/-- Every chord has a capping operator `C` and a cocapping operator `C'` with `C' ⊕ C ≈ F`. -/
theorem exists_isStandardSum (hJ : IsCylindrical J) (h : HasNondegenerateLinkChords K p)
    (c : LinkChord K p) :
    ∃ C C', IsCapping J c C ∧ IsCocapping J c C' ∧ IsStandardSum J c C' C := by
  obtain ⟨C, C', hC, hC', hcoh⟩ := c.exists_areCoherent hJ h.hasMorseLinkChords
  have hi : 0 < C.index := by
    rw [hC.1, LinkChord.capIndex]
    lia
  obtain he | ho := Nat.even_or_odd (C'.index * C.index)
  · refine ⟨C, C', hC, hC', fun R hR => ?_⟩
    obtain ⟨t, ht, h1⟩ := (areCoherent_iff.1 hcoh).2 R hR
    refine ⟨t, ht, fun ε hε Φ hΦ => ?_⟩
    have h2 := TransportSign.of_isReordered ((h1 ε hε).2 Φ hΦ) one_ne_zero
      (FarFloer.Signs.isReordered_append_equations _ _ _ _ _)
    rwa [he.neg_one_pow, one_mul] at h2
  · refine ⟨C.negForm ⟨0, hi⟩, C', hC.negForm _, hC', fun R hR => ?_⟩
    obtain ⟨t, ht, h1⟩ := (areCoherent_iff.1 hcoh).2 R hR
    refine ⟨t, ht, fun ε hε Φ hΦ => ?_⟩
    have h2 := TransportSign.of_isReordered (((h1 ε hε).2 Φ hΦ).negForm ⟨0, hi⟩)
      (neg_ne_zero.2 one_ne_zero) (FarFloer.Signs.isReordered_append_equations _ _ _ _ _)
    rwa [ho.neg_one_pow, neg_mul_neg, one_mul] at h2

/-- The disc `C' ⊕ L ⊕ E₁ ⊕ ⋯`, closed by the operator `C'` at infinity, which comes first with its
translation at the neck, and by the operators `E i` at the finite punctures. -/
def sumProblem (D : LinkDisc K p J) (C' : EndOperator) (E : Fin D.arity → EndOperator)
    (Q : Fin 3 → (ℂ → Vec) → ℝ) (R ε : ℝ)
    (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) : EndProblem :=
  .ofLists T.1 T.2 (neckImage D C' R ε :: List.ofFn D.endImage)
    ((List.ofFn fun l (ξ : ℂ → Vec) => C'.forms l fun z => ξ (invert z / ε)) ++ (List.ofFn Q ++
      (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
        (E i).forms l fun z => ξ (D.puncture i + ε * z)).flatten))

/-- The sequence `C' ⊕ L ⊕ E₁ ⊕ ⋯ ≈ F` gives the disc the sign `σ`: glued at small scales to the
closed disc, it carries `σ` times the orientation of the real constants. -/
def HasSumSign (D : LinkDisc K p J) (C' : EndOperator) (E : Fin D.arity → EndOperator) (σ : ℤˣ) :
    Prop :=
  ∀ Q, D.IsSymmetryFraming Q → ∀ᶠ R in Filter.atTop, ∃ η > 0, ∀ κ > 0, ∀ R' : ℝ, ∃ t > 0,
    ∀ ε ∈ Set.Ioo 0 t, ∀ T, (linearProblem D).IsClosedBy E C' (fun _ => ε) ε R' κ η T →
      (sumProblem D C' E Q R ε T).HasClosedSign σ

/-- The equations of a disc with a sign and of the operators at its finite punctures are as many as
those of the operator at infinity and the unknowns added at the punctures. -/
theorem sum_index_insertedAt (D : LinkDisc K p J) {cap cocap : LinkChord K p → EndOperator} {σ : ℤˣ}
    (h : D.HasSign cap cocap σ) :
    3 + ∑ i, (D.insertedAt cap cocap i).index = (cap D.top).index + D.arity * 2 := by
  obtain ⟨-, ⟨Q, hQ⟩, h⟩ := h
  obtain ⟨ε₀, hε, h⟩ := h Q hQ
  obtain ⟨⟨Φ, hΦ⟩, h⟩ := h (ε₀ / 2) ⟨by linarith, by linarith⟩
  rw [add_comm]
  simpa [LinkDisc.cappedForms, insertedForms, Border.n, Border.m, List.sum_ofFn, Function.comp_def,
    add_assoc] using (h Φ hΦ).index_eq σ.ne_zero

/-- The sign of a standard sum at a neck, read in the order of `AreCoherent`. -/
theorem eventually_hasGluedSign (h : HasNondegenerateLinkChords K p) {c : LinkChord K p}
    {C C' : EndOperator} (hC : IsCapping J c C) (hC' : IsCocapping J c C')
    (hs : IsStandardSum J c C' C) :
    ∀ᶠ R in Filter.atTop, C.HasGluedSign C' (c.radial J) R ((-1) ^ (C.index * C'.index)) := by
  obtain ⟨ρ, Θ, hN⟩ := hC.exists_isNeck h.hasMorseLinkChords hC'
  filter_upwards [hN] with R hR
  obtain ⟨κ, hκ⟩ := hR.exists_hasGluedSign
  obtain ⟨R', hR'⟩ := hC'.2.2.1.2
  obtain ⟨ε₁, hε₁, h1⟩ := hκ.exists_hasClosedSign_neck hR hR'.isStatic
  obtain ⟨ε₂, hε₂, h2⟩ := hs R' hR'
  obtain ⟨ε, hε⟩ := Set.nonempty_Ioo.2 (lt_min hε₁ hε₂)
  obtain ⟨⟨Φ, hΦ⟩, h1⟩ := h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h3 := TransportSign.of_isReordered (h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ Φ hΦ)
    one_ne_zero (FarFloer.Signs.isReordered_append_equations _ _ _ _ _)
  have h4 := (h1 Φ hΦ).unique h3
  have h5 : κ = (-1) ^ (C.index * C'.index) := Units.ext (by push_cast; simpa using h4)
  exact h5 ▸ hκ

/-- **The sign is that of the source's sequence** `C⁺ ⊕ L ⊕ C₁ ⊕ ⋯ ≈ F`, for each cocapping operator
`C⁺` at infinity with `C⁺ ⊕ C⁻ ≈ F`. -/
theorem hasSign_iff_hasSumSign (h : HasNondegenerateLinkChords K p) (D : LinkDisc K p J)
    (hD : D.IsRegular) (h1 : D.dimension = 1) {cap cocap : LinkChord K p → EndOperator}
    (hcap : D.HasCappingOperators cap cocap) {C' : EndOperator} (hC' : IsCocapping J D.top C')
    (hs : IsStandardSum J D.top C' (cap D.top)) (σ : ℤˣ) :
    D.HasSign cap cocap σ ↔ HasSumSign D C' (D.insertedAt cap cocap) σ := by
  have key (τ : ℤˣ) (hτ : D.HasSign cap cocap τ) :
      HasSumSign D C' (D.insertedAt cap cocap) τ := by
    intro Q hQ
    obtain ⟨R₂, hR₂⟩ := (hC'.isCap h.hasMorseLinkChords).exists_isStatic
    filter_upwards [eventually_hasGluedSign h hcap.1 hC' hs, Filter.eventually_ge_atTop R₂] with
      R hR hRR
    obtain ⟨η, hη, h2⟩ := hasClosedSign_closedProblem h D hC' hR (hR₂.mono hRR) hτ hQ
    refine ⟨η, hη, fun κ hκ R' => ?_⟩
    obtain ⟨t, ht, h2⟩ := h2 κ hκ R'
    refine ⟨t, ht, fun ε hε T hT => ?_⟩
    have h3 := (h2 ε hε T hT).swap
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow, one_mul] at h3
    · exact h3
    · simp only [List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn,
        Function.comp_def, List.sum_ofFn, List.length_singleton, sum_index_insertedAt D hτ]
      exact ⟨D.arity + (cap D.top).index * C'.index + D.arity * C'.index, by ring⟩
  refine ⟨key σ, fun hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := (exists_hasSign_iff h D hcap).2 ⟨hD, h1⟩
  obtain ⟨Q, hQ⟩ := hτ.2.1
  obtain ⟨R, ⟨η₁, hη₁, h2⟩, η₂, hη₂, h3⟩ := ((hσ Q hQ).and (key τ hτ Q hQ)).exists
  obtain ⟨R', h4⟩ := exists_isClosedBy h D hcap hC'
  obtain ⟨κ, hκ, t, ht, h4⟩ := h4 (min η₁ η₂) (lt_min hη₁ hη₂)
  obtain ⟨t₁, ht₁, h2⟩ := h2 κ hκ R'
  obtain ⟨t₂, ht₂, h3⟩ := h3 κ hκ R'
  obtain ⟨ε, hε⟩ := Set.nonempty_Ioo.2 (lt_min ht (lt_min ht₁ ht₂))
  obtain ⟨T, hT⟩ := h4 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hη : 0 ≤ min η₁ η₂ := (lt_min hη₁ hη₂).le
  have h5 := h2 ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ T
    (hT.mono le_rfl hη (min_le_left _ _))
  have h6 := h3 ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ T
    (hT.mono le_rfl hη (min_le_right _ _))
  obtain ⟨Φ, hΦ⟩ := h5.1
  rwa [Units.ext ((h5.2 Φ hΦ).unique (h6.2 Φ hΦ))]

/-- The same for operators at infinity that are coherent: there the capping operator comes first, so
the sequence is read with the translation at the neck moved past the equations of the disc. -/
theorem hasSign_iff_hasGluingSign (h : HasNondegenerateLinkChords K p) (D : LinkDisc K p J)
    (hD : D.IsRegular) (h1 : D.dimension = 1) {cap cocap : LinkChord K p → EndOperator}
    (hcap : D.HasCappingOperators cap cocap) (hC' : IsCocapping J D.top (cocap D.top))
    (hcoh : AreCoherent J D.top (cap D.top) (cocap D.top)) (σ : ℤˣ) :
    D.HasSign cap cocap σ ↔ D.HasGluingSign cap cocap σ :=
  LinkDisc.hasSign_iff_hasGluingSign h.hasMorseLinkChords hD h1 hcap hC' hcoh

end KnotContact.LinkOrientationSanity

end

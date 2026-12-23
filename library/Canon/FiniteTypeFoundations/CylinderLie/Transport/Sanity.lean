/-
Tests for the values of `Z̃^Y` and their move to `H_ℚ`.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.CylinderLie.Transport
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization.Sanity
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial.Sanity
import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi.Sanity
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Coordinates
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TransportProbe
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueGroupLike
import Canon.Lemmas.FurtherTheory.CylinderValues.ExactClasp
import Canon.Lemmas.FurtherTheory.CylinderValues.Laws
import Canon.Lemmas.FurtherTheory.CylinderValues.Tripod
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for `IsYValue`

* Examples: the product over the disc has the empty diagram as a value, and so has some homology
  cylinder in every genus; over `F_3` one has a value whose only diagram with exactly one vertex is
  the tripod on `1⁺`, `2⁺`, `3⁺`.
* Every value of `Z̃^Y` has no struts and begins with the empty diagram, also after the colours
  `i⁻`, `i⁺` have become `α_i`, `β_i`.  For an associator every value is the exponential of connected
  diagrams, and with the struts of the identity it is again the LMO invariant.
* Non-examples: zero, and the identity series with its struts; nothing is a value for a series that
  is no associator.
* The monoid homomorphism: for the functor which the values of the LMO invariant form, every homology
  cylinder has one value, that of the product is the empty diagram, and the value of a stack is the
  sum over the gluings of legs `i⁺` of the lower factor to legs `i⁻` of the upper one.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie.TransportSanity

open Jacobi SymplecticJacobi

/-- The tripod `1⁻, 2⁺, 3⁺` is carried to minus the tripod on `α₁, β₂, β₃`. -/
theorem transport_probe :
    (SymplecticJacobi.Series.chiInverseSPhi (standardForm 3) rationalMeridian rationalParallel
        TransportProbe.series.1).component 1 =
      - SymplecticJacobi.Space.ofFin tripod
        ![rationalMeridian 0, rationalParallel 1, rationalParallel 2] := by
  have h := (isIntersectionForm_standardForm 3).2
  exact TransportProbe.value _ _ _ (by rw [(h 0 1).2.2, if_neg (by decide)])
    (by rw [(h 0 2).2.2, if_neg (by decide)])

variable {g : ℕ} {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}

/-- **A value lies in `A^Y`**: its part without struts is itself. -/
theorem yPart_of_isYValue {x : Cylinder g} {u : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (h : IsYValue Φ x u) : JacobiSeries.yPart ℚ (Fin g ⊕ Fin g) u = u := by
  obtain ⟨z, -, rfl⟩ := h
  refine GradedCompletion.ext fun d => ?_
  simp only [JacobiSeries.yPart, GradedCompletion.component_mapL]
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ)).comp
      (DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ)))
    (g := DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs with h
  · rw [DiagramSpace.keep_of, if_pos h]
  · exact map_zero _

/-- The `Y`-part keeps the empty diagram in degree zero. -/
theorem component_zero_yPart {z : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (hz : GradedCompletion.component _ 0 z = 1) :
    GradedCompletion.component _ 0 (JacobiSeries.yPart ℚ (Fin g ⊕ Fin g) z) = 1 := by
  rw [JacobiSeries.yPart, GradedCompletion.component_mapL, hz, DiagramSpace.one_def,
    DiagramSpace.keep_of,
    if_pos (show DiagramSpace.IsSubstantial Set.univ _ _ from fun l => l.elim0)]

/-- **Every value of `Z̃^Y` begins with the empty diagram.** -/
theorem component_zero_of_isYValue
    (h0 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    {x : Cylinder g} {u : JacobiSeries ℚ (Fin g ⊕ Fin g)} (h : IsYValue Φ x u) :
    GradedCompletion.component _ 0 u = 1 := by
  obtain ⟨z, hz, rfl⟩ := h
  exact component_zero_yPart (NormalizationSanity.component_zero_of_isLMOValue h0 hz)

/-- Carried to `H_ℚ`, a value still begins with the empty diagram. -/
theorem component_zero_transport
    (h0 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) {x : Cylinder g}
    {u : JacobiSeries ℚ (Fin g ⊕ Fin g)} (h : IsYValue Φ x u) :
    (SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel u).component 0 =
      SymplecticJacobi.Space.emptyDiagram (RationalHomology g) := by
  simp only [SymplecticJacobi.Series.component, SymplecticJacobi.Series.chiInverseSPhi,
    Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
  rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, component_zero_of_isYValue h0 h,
    DiagramSpace.one_def, DiagramSpace.keep_of, if_pos (by simp), PhiSanity.phi_of_orthogonal _ _ _ _
      (fun l => l.elim0) (fun l => l.elim0) fun a => a.elim0]
  rw [show (fun l : Fin 0 => Sum.elim rationalParallel rationalMeridian (Fin.elim0 l)) =
    Fin.elim0 from funext fun l => l.elim0]
  simp [SymplecticJacobi.Space.emptyDiagram]

/-- **Non-example**: the zero series is a value of no cylinder. -/
theorem not_isYValue_zero
    (h0 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (x : Cylinder g) : ¬ IsYValue Φ x 0 := by
  intro h
  have e := component_zero_transport h0 0 h
  rw [show (SymplecticJacobi.Series.chiInverseSPhi (0 : RationalHomology g →ₗ[ℚ] _ →ₗ[ℚ] ℚ)
      rationalMeridian rationalParallel 0).component 0 = 0 from by
    simp [SymplecticJacobi.Series.component, SymplecticJacobi.Series.chiInverseSPhi,
      JacobiSeries.iDegreePart, GradedCompletion.component]] at e
  replace e := congrArg (so3Weight fun _ : Fin 3 => (0 : RationalHomology g →ₗ[ℚ] ℚ)) e
  rw [map_zero,
    SymplecticJacobi.Space.emptyDiagram, show (Fin.elim0 : Fin 0 → RationalHomology g) =
      fun l => l.elim0 from funext fun l => l.elim0, so3Weight_ofFin _ _ fun l => l.elim0] at e
  simp [colourProduct, Diagram.stateSum, Diagram.vertexProd, Diagram.IsColoring] at e

/-- **Real example**: the product over the disc has the empty diagram as a value. -/
theorem isYValue_product_disc (hA : StrandChord.IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ) :
    IsYValue Φ (1 : Cylinder 0) (JacobiSeries.yPart ℚ _ (TsA.id ℚ 0).1) ∧
      GradedCompletion.component _ 0 (JacobiSeries.yPart ℚ (Fin 0 ⊕ Fin 0) (TsA.id ℚ 0).1) = 1 := by
  refine ⟨⟨TsA.id ℚ 0, ?_, rfl⟩, component_zero_yPart ?_⟩
  · have h : (1 : Cylinder 0).1 = Quot.mk _ cubeCobordism :=
      Quot.sound identity_zero_equivalent_cube
    rw [h, show leftBracketedWord 0 = 1 from rfl]
    exact NormalizationSanity.isLMOValue_cube hA hG
  · simp only [TsA.id, JacobiSeries.component_exp_ofHomogeneous]
    simp

/-- **Values are group-like**, over every surface: each is the exponential of connected diagrams
of positive internal degree. -/
theorem exists_exp_of_isYValue (hA : StrandChord.IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ) {x : Cylinder g} {u : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (h : IsYValue Φ x u) : ∃ y, JacobiSeries.connectedPart ℚ _ y = y ∧
      y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) 1 ∧ u = GradedCompletion.exp y := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨M, hM, hcyl⟩ := x.2
  rw [← hM] at hz
  exact (eq_id_mul_yPart_of_isLMOValue hA hG (readsLinking hA hG) hcyl.2.2 hz).2

/-- **Real example in every genus**: a homology cylinder with the empty diagram as a value. -/
theorem exists_isYValue_one (hA : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    (g : ℕ) : ∃ x : Cylinder g, IsYValue Φ x 1 := by
  obtain ⟨x, hx⟩ := FurtherTheory.CylinderValues.exists_isLMOValue_id hA hG g
  exact ⟨x, _, hx, (FurtherTheory.CylinderValues.yPart_id g).symm⟩

/-- The tripod on three colours is not zero. -/
theorem tripod_ne_zero :
    DiagramSpace.of ℚ Diagram.tripod (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) ≠ 0 := by
  classical
  intro h
  have ev := congrArg (DiagramSpace.crossEval ℚ fun (z : Fin 3 ⊕ Fin 3) a =>
    if Sum.elim id id z = a then (1 : ℚ) else 0) h
  rw [map_zero, DiagramSpace.crossEval_tripod, Finset.sum_eq_single ![0, 1, 2]] at ev
  · simp [Fin.prod_univ_three, epsilon, epsilonInt_zero_one_two] at ev
  · intro a _ ha
    obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
    rw [mul_eq_zero]
    refine Or.inl (Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun h => hl ?_))
    fin_cases l <;> simpa using h.symm
  · simp

/-- **Real example with a tripod**: a homology cylinder over `F_3` with a value that begins with the
empty diagram and whose only diagram with exactly one vertex is the tripod on `1⁺`, `2⁺`, `3⁺`. -/
theorem exists_isYValue_tripod (hA : StrandChord.IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ) :
    ∃ (x : Cylinder 3) (u : JacobiSeries ℚ (Fin 3 ⊕ Fin 3)), IsYValue Φ x u ∧
      GradedCompletion.component _ 0 u = 1 ∧
      ∀ d, GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ 1 u) =
        if d = 2 then DiagramSpace.of ℚ Diagram.tripod Sum.inl else 0 := by
  obtain ⟨x, z, hz, h⟩ := FurtherTheory.CylinderValues.exists_isLMOValue_tripod hA hG
  refine ⟨x, _, ⟨z, hz, rfl⟩, component_zero_of_isYValue hG.component_zero ⟨z, hz, rfl⟩,
    fun d => ?_⟩
  rw [h, FurtherTheory.YTripod.tripodSeries, GradedCompletion.component_ofHomogeneous]

/-- **The LMO invariant again**: with the struts of the identity every value is one of the normalised
LMO invariant. -/
theorem exists_eq_id_mul (hA : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    {x : Cylinder g} {u : JacobiSeries ℚ (Fin g ⊕ Fin g)} (h : IsYValue Φ x u) :
    ∃ z : TsA ℚ g g, IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z ∧
      z.1 = (TsA.id ℚ g).1 * u := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨M, hM, hcyl⟩ := x.2
  refine ⟨z, hz, ?_⟩
  rw [← hM] at hz
  exact (eq_id_mul_yPart_of_isLMOValue hA hG (readsLinking hA hG) hcyl.2.2 hz).1

/-- **Non-example**: the identity series, which has struts for `g ≥ 1`, is a value of no cylinder. -/
theorem not_isYValue_id (i : Fin g) (x : Cylinder g) : ¬ IsYValue Φ x (TsA.id ℚ g).1 := fun h =>
  FurtherTheory.CylinderValues.tsA_id_ne_one i
    ((yPart_of_isYValue h).symm.trans (FurtherTheory.CylinderValues.yPart_id g))

/-- **Only associators give values**: the constant series `2` gives none. -/
theorem not_isYValue_two (x : Cylinder g) (u : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    ¬ IsYValue (algebraMap ℚ _ 2) x u := fun ⟨z, hz, _⟩ =>
  NormalizationSanity.not_isLMOValue_two _ _ _ z hz

section Functor

open CategoryTheory

variable (F : LCobQ ⥤ TsACat ℚ)
  (hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit))
  (hval : ∀ (w v : LCobQ) (M : w ⟶ v)
    (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
      (NonAssocWord.length (v : NonAssocWord Unit))),
    IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
      F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm)
include hval

/-- **Values exist and are unique** for the functor which the values of the LMO invariant form. -/
theorem existsUnique_isYValue (x : Cylinder g) : ∃! u, IsYValue Φ x u := by
  obtain ⟨z, hz, h⟩ := FurtherTheory.CylinderValues.existsUnique_of_functor F hF hval (length_word g)
    (length_word g) (lagClass x)
  exact ⟨_, ⟨z, hz, rfl⟩, fun u ⟨z', hz', hu⟩ => by rw [hu, h z' hz']⟩

/-- **The product has the empty diagram** as its value. -/
theorem isYValue_one : IsYValue Φ (1 : Cylinder g) 1 :=
  ⟨_, FurtherTheory.CylinderValues.isLMOValue_identity_of_functor F hF hval (length_word g),
    (FurtherTheory.CylinderValues.yPart_id g).symm⟩

/-- **Stacking goes to the star product**: the value of `x * y` is the sum over the ways of gluing
some legs `i⁺` of that of `x` to as many legs `i⁻` of that of `y`. -/
theorem exists_isYValue_mul (hA : StrandChord.IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    {x y : Cylinder g} {u v : JacobiSeries ℚ (Fin g ⊕ Fin g)} (hu : IsYValue Φ x u)
    (hv : IsYValue Φ y v) : ∃ w, IsYValue Φ (x * y) w ∧ ∀ n M, 4 * n < M →
      GradedCompletion.component _ n w = DiagramSpace.degreeProj n
        (DiagramSpace.stackGlue (JacobiSeries.truncation u M) (JacobiSeries.truncation v M)) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  refine ⟨_, ⟨_, FurtherTheory.CylinderValues.isLMOValue_mul_of_functor F hF hval ha hb, rfl⟩,
    fun n M hM => FurtherTheory.CylinderValues.component_yPart_comp a b ?_ ?_ hM⟩
  · obtain ⟨M, hM, hcyl⟩ := x.2
    rw [← hM] at ha
    exact (eq_id_mul_yPart_of_isLMOValue hA hG (readsLinking hA hG) hcyl.2.2 ha).1
  · obtain ⟨M, hM, hcyl⟩ := y.2
    rw [← hM] at hb
    exact (eq_id_mul_yPart_of_isLMOValue hA hG (readsLinking hA hG) hcyl.2.2 hb).1

end Functor

end FiniteTypeFoundations.CylinderLie.TransportSanity

end

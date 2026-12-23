/-
A piece on the strip as a piece on the strip with no puncture.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedPieces
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# The piece of a disc on the punctured strip

Without punctures the cylindrical measure is that of the strip and the scale is one, so the sections
are those of the strip and a piece for gluing discs is a piece for gluing on punctured strips.

## Main results

* `FloerAnalysis.Punctured.stripEquiv`: the sections without punctures are those of the strip.
* `FloerAnalysis.Punctured.exists_puncturedPiece_of_piece`: the piece.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

/-- No puncture is spaced. -/
theorem isSpaced_empty : IsSpaced (∅ : Finset ℝ) := by
  simp [IsSpaced]

/-- Without punctures the measure is that of the strip. -/
theorem puncturedMeasure_empty :
    puncturedMeasure (∅ : Finset ℝ) = volume.restrict strip := by
  simp [puncturedMeasure, puncturedDensity]

/-- What holds almost everywhere on the strip holds so without punctures, and conversely. -/
theorem ae_empty_iff {q : ℝ × ℝ → Prop} :
    (∀ᵐ x ∂puncturedMeasure (∅ : Finset ℝ), q x) ↔ ∀ᵐ x ∂volume.restrict strip, q x := by
  rw [puncturedMeasure_empty]

/-- Without punctures the scale is one. -/
theorem scale_empty (x : ℝ × ℝ) : scale (∅ : Finset ℝ) x = 1 := by
  simp [scale, unscale, puncturedDensity]

/-- Without punctures restriction to the strip and extension from it do nothing. -/
theorem mainField_empty {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ℝ × ℝ) :
    mainRestrictField (V := V) (∅ : Finset ℝ) x = ContinuousLinearMap.id ℝ _ ∧
      mainExtendField (V := V) (∅ : Finset ℝ) x = ContinuousLinearMap.id ℝ _ := by
  have hcut : ∀ P : ℝ → ℝ, mainCut P (∅ : Finset ℝ) = fun _ => 1 := fun P => by
    funext y
    simp [mainCut]
  have hu : unscale (∅ : Finset ℝ) x = 1 := by simp [unscale, puncturedDensity]
  constructor
  · rw [mainRestrictField, hcut, hu, fderiv_fun_const, ← jetPull_one]
    simp
  · rw [mainExtendField, hcut, scale_empty, fderiv_fun_const, ← jetPull_one]
    simp

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The restriction of a section to the strip has the same values. -/
theorem coeFn_mainPart_empty (ξ : PuncturedSections d isSpaced_empty p) :
    ((mainPart ξ : chartSpace (CR.realSubspace d) p) :
        Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))
      =ᵐ[volume.restrict strip]
      ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure (∅ : Finset ℝ))) :
        ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) := by
  refine (coeFn_mainRestrict isSpaced_empty _).trans (Eventually.of_forall fun x => ?_)
  simp only [(mainField_empty (V := Fin d → ℂ) x).1, ContinuousLinearMap.id_apply]
  rfl

/-- The section of the punctured strip given by one of the strip. -/
def ofStrip : chartSpace (CR.realSubspace d) p →L[ℝ] PuncturedSections d isSpaced_empty p :=
  ((mainExtend ∅).comp (Submodule.subtypeL _)).codRestrict _
    fun η => mainExtend_mem isSpaced_empty η.2

/-- That section has the same values. -/
theorem coeFn_ofStrip (η : chartSpace (CR.realSubspace d) p) :
    ((ofStrip η : PuncturedSections d isSpaced_empty p) :
        Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure (∅ : Finset ℝ)))
      =ᵐ[volume.restrict strip]
      ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) :
        ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) := by
  refine ae_empty_iff.1 ?_
  refine (coeFn_mainExtend isSpaced_empty _).trans (Eventually.of_forall fun x => ?_)
  simp only [(mainField_empty (V := Fin d → ℂ) x).2, ContinuousLinearMap.id_apply]
  rfl

/-- **The sections without punctures are the sections of the strip.** -/
def stripEquiv : PuncturedSections d isSpaced_empty p ≃L[ℝ] TR.StripSections d p :=
  ContinuousLinearEquiv.equivOfInverse mainPart ofStrip
    (fun ξ => Subtype.ext <| Lp.ext <| ae_empty_iff.2
      ((coeFn_ofStrip _).trans (coeFn_mainPart_empty ξ)))
    fun η => Subtype.ext <| Lp.ext <| (coeFn_mainPart_empty _).trans (coeFn_ofStrip η)

/-- The representatives agree on the strip. -/
theorem rep_eq_rep_stripEquiv (ξ : PuncturedSections d isSpaced_empty p) {x : ℝ × ℝ}
    (hx : x ∈ strip) : rep ξ x = CR.rep (stripEquiv ξ) x := by
  rw [rep_apply ξ ⟨hx, by simp⟩]
  simp [mainCut]
  rfl

/-- Equal measures carry bijective linearisations to each other. -/
theorem exists_equiv_of_measure_eq {α E G G' F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {μ ν : Measure α} (h : μ = ν) {W : Submodule ℝ G} {W' : Submodule ℝ G'} (S : W ≃L[ℝ] W')
    (e : W' ≃L[ℝ] Lp E q μ × F) {f' : W' → Lp E q μ} {f : W → Lp E q ν} {l : W' → F} {l' : W → F}
    (he : ∀ x, e x = (f' x, l x)) (hl : ∀ x, l' x = l (S x))
    (hf : ∀ x, ⇑(f x) =ᵐ[ν] ⇑(f' (S x))) :
    ∃ e' : W ≃L[ℝ] Lp E q ν × F, ∀ x, e' x = (f x, l' x) := by
  subst h
  exact ⟨S.trans e, fun x => by
    rw [ContinuousLinearEquiv.trans_apply, he, ← hl, Lp.ext (hf x)]⟩

section Transfer

open GLUB (Jets Coefficients)

variable {Ω V W W' : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {q : ℝ≥0∞} [Fact (1 ≤ q)] {μ ν : Measure Ω}

omit [CompleteSpace V] [Fact (1 ≤ q)] in
/-- Coefficients for a measure are coefficients for an equal one. -/
theorem exists_coefficients_of_measure_eq (h : μ = ν) (c : Coefficients μ q V) :
    ∃ c' : Coefficients ν q V, c'.radius = c.radius ∧ c'.bound = c.bound ∧ c'.a = c.a ∧
      c'.b = c.b ∧ c'.Da = c.Da ∧ c'.Db = c.Db := by
  subst h
  exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [CompleteSpace V] in
/-- With equal coefficients and almost everywhere equal jets at the base point a zero is carried
to a zero, and the linearisations agree on increments with equal jets. -/
theorem coeFn_op_deriv_congr {J : Jets μ q V W} {J' : Jets ν q V W'} {c : Coefficients μ q V}
    {c' : Coefficients ν q V} (h : μ = ν) (ha : c'.a = c.a) (hb : c'.b = c.b) (hDa : c'.Da = c.Da)
    (hDb : c'.Db = c.Db) {w : W} {w' : W'} (hw : c.InBall J w) (hw' : c'.InBall J' w')
    (h₀ : ∀ᵐ x ∂ν, J'.val w' x = J.val w x ∧ J'.ds w' x = J.ds w x ∧ J'.dt w' x = J.dt w x) :
    (c.op J w = 0 → c'.op J' w' = 0) ∧
      ∀ (δ : W) (δ' : W'), (∀ᵐ x ∂ν, J'.val δ' x = J.val δ x ∧ J'.ds δ' x = J.ds δ x ∧
        J'.dt δ' x = J.dt δ x) → ⇑(c'.deriv J' hw' δ') =ᵐ[ν] ⇑(c.deriv J hw δ) := by
  subst h
  refine ⟨?_, fun δ δ' h₁ => ?_⟩
  · refine fun h₁ => (?_ : c'.op J' w' = c.op J w).trans h₁
    refine Lp.ext ?_
    filter_upwards [c.coeFn_op J hw, c'.coeFn_op J' hw', h₀] with x h₂ h₃ e
    rw [h₂, h₃, Coefficients.opFun, Coefficients.opFun, ha, hb, e.1, e.2.1, e.2.2]
  · filter_upwards [c.coeFn_deriv J hw δ, c'.coeFn_deriv J' hw' δ', h₀, h₁] with x h₂ h₃ e e'
    rw [h₂, h₃, Coefficients.derivFun, Coefficients.derivFun, ha, hDa, hDb, e.1, e.2.2, e'.1,
      e'.2.1, e'.2.2]

end Transfer

/-- The stored jets without punctures are those of the strip. -/
theorem coeFn_jets_stripEquiv {K : ℝ}
    {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K}
    {J : GLUB.Jets (puncturedMeasure (∅ : Finset ℝ)) p (Fin d → ℂ)
      (PuncturedSections d isSpaced_empty p)}
    (hJ : IsStoredJets J) (ξ : PuncturedSections d isSpaced_empty p) :
    ∀ᵐ x ∂puncturedMeasure (∅ : Finset ℝ), J.val ξ x = hW.jets.val (stripEquiv ξ) x ∧
      J.ds ξ x = hW.jets.ds (stripEquiv ξ) x ∧ J.dt ξ x = hW.jets.dt (stripEquiv ξ) x := by
  refine ae_empty_iff.2 ?_
  filter_upwards [ae_empty_iff.1 (hJ ξ), hW.coeFn_jets (stripEquiv ξ), coeFn_mainPart_empty ξ]
    with x a b e
  rw [a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, ← e]
  exact ⟨rfl, rfl, rfl⟩

/-- **A piece on the strip is one on the strip without punctures**, with the same coefficients,
zero, window and normalisation, and it is nondegenerate. -/
theorem exists_puncturedPiece_of_piece {K : ℝ}
    {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K} (hp : 2 < p)
    (hp' : p ≠ ⊤) (P : GLUA.Piece hW) :
    ∃ Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin P.rank → ℝ),
      (Q.coeff.radius = P.coeff.radius ∧ Q.coeff.bound = P.coeff.bound ∧ Q.coeff.a = P.coeff.a ∧
        Q.coeff.b = P.coeff.b ∧ Q.coeff.Da = P.coeff.Da ∧ Q.coeff.Db = P.coeff.Db) ∧
      Q.IsNondegenerate ∧ Q.window = P.window ∧
      (∀ x ∈ strip, rep Q.sol x = CR.rep P.sol x) ∧
      ∀ ξ, Q.functional ξ = P.functional (stripEquiv ξ) := by
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := isSpaced_empty) hp hp'
  have hstored : IsStoredJets J := fun η => by
    filter_upwards [hJ η, rep_ae_eq η] with x hj hr
    exact ⟨hj.1.trans hr.symm, hj.2⟩
  have hμ : volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = puncturedMeasure (∅ : Finset ℝ) :=
    puncturedMeasure_empty.symm
  obtain ⟨c, hr, hB, ha, hb, hDa, hDb⟩ := exists_coefficients_of_measure_eq hμ P.coeff
  obtain ⟨ξ₀, hξ₀⟩ := (stripEquiv (d := d) (p := p)).surjective P.sol
  have hsol := coeFn_jets_stripEquiv (hW := hW) hstored ξ₀
  rw [hξ₀] at hsol
  have hle : ∀ᵐ x ∂puncturedMeasure (∅ : Finset ℝ), ‖J.val ξ₀ x‖ ≤ c.radius / 2 := by
    refine ae_empty_iff.2 ?_
    filter_upwards [ae_empty_iff.1 hsol, hW.coeFn_jets P.sol, P.ae_norm_sol_le] with x a b e
    rw [a.1, b.1, hr]
    exact e
  have hin : c.InBall J ξ₀ := hle.mono fun x hx =>
    mem_closedBall_zero_iff.2 (hx.trans (half_le_self c.radius_pos.le))
  have htr := coeFn_op_deriv_congr hμ ha hb hDa hDb P.inBall hin hsol
  have hop : c.op J ξ₀ = 0 := htr.1 P.op_sol
  obtain ⟨e, he⟩ := P.exists_equiv
  let S : PuncturedSections d isSpaced_empty p →L[ℝ] TR.StripSections d p :=
    (stripEquiv (d := d) (p := p)).toContinuousLinearMap
  refine ⟨
    { jets := J
      isStoredJets := hstored
      coeff := c
      sol := ξ₀
      ae_norm_sol_le := hle
      op_sol := hop
      functional := P.functional.comp S
      window := P.window
      functional_eq_zero := fun ξ hξ => P.functional_eq_zero _ ?_ },
    ⟨hr, hB, ha, hb, hDa, hDb⟩, ?_, rfl, fun x hx => hξ₀ ▸ rep_eq_rep_stripEquiv ξ₀ hx,
    fun ξ => rfl⟩
  · filter_upwards [ae_empty_iff.1 hξ, coeFn_mainPart_empty ξ] with x hx h' hw
    exact h'.trans (hx hw)
  · refine exists_equiv_of_measure_eq (W := PuncturedSections d isSpaced_empty p) (W' := TR.StripSections d p) hμ ?_ e he ?_ ?_
    · exact stripEquiv
    · exact fun _ => rfl
    · intro ξ
      have hk := coeFn_jets_stripEquiv (hW := hW) hstored ξ
      exact htr.2 _ _ hk

end FloerAnalysis.Punctured

/-
Framings of the linearised equation by one evaluation, and their signs along segments.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRepFamily
import Canon.Lemmas.FloerAnalysis.GLUB.GluedClass
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilySign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign

/-!
# Framings by one evaluation

Where the linearised equation, completed by one form at one point of the strip, is bijective, the
border of that form frames the operator of the representative; where it is bijective by itself the
empty border does.  Along a segment of decaying sections at which one border frames throughout,
the orientation of that border is constant.

## Main definitions

* `FloerAnalysis.Continuation.evalBorder p₀ ℓ`: the border of one evaluation.

## Main results

* `FloerAnalysis.Continuation.isFraming_evalBorder`: bijectivity with the evaluation frames.
* `FloerAnalysis.Continuation.IsStraightJoining.isFraming_memberRep_eval`: the same for the
  derivative of the equation.
* `FloerAnalysis.Continuation.familySign_segment`: constancy along segments.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

noncomputable section

namespace FloerAnalysis.Continuation

open FloerAnalysis.Orientation (fieldOperator stripRealisation evalForm sectionEmb)

variable {d : ℕ}

/-- The border with one equation, the value of the form `ℓ` at the point `p₀`. -/
def evalBorder (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) : StripBorder d :=
  ⟨0, 1, Fin.elim0, fun ξ _ => ℓ (ξ p₀), 0⟩

/-- An operator bordered by equations alone is bijective when it is so with their forms. -/
theorem bijective_bordered_of_equations {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : W →L[ℝ] E} {n : ℕ} (e : Fin 0 → E)
    (l : Fin n → W →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin 0) ℝ)
    (h : Function.Bijective fun w => (L w, fun i => l i w)) :
    Function.Bijective (Orientation.bordered L e l M) := by
  have e₁ : ⇑(Orientation.bordered L e l M) =
      (fun w => (L w, fun i => l i w)) ∘ (Prod.fst : W × (Fin 0 → ℝ) → W) := funext fun x => by
    simp [Orientation.bordered_apply, Subsingleton.elim x.2 0]
  rw [e₁]
  exact h.comp (Equiv.prodUnique W (Fin 0 → ℝ)).bijective

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {T : ℝ} {F : Orientation.FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An operator that is bijective with the value of a form at a point is framed by it. -/
theorem isFraming_evalBorder (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hK : Orientation.IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (h : Function.Bijective fun w : TR.StripSections d p =>
      (TR.linOperator (Orientation.familyLead r K) r.potential w, ℓ (CR.rep w p₀))) :
    (evalBorder p₀ ℓ).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d) := by
  have : CompleteSpace (TR.StripSections d p) :=
    completeSpace_stripBoundarySpace hp hp' _ _
  refine ((stripRealisation hp hp').isFraming_iff (hK.realises hp hp' hF hr)
    (hK.isFredholm hp hp' hF hr) (evalBorder p₀ ℓ) (fun j => j.elim0)
    (fun _ => ⟨p₀, ℓ, hp₀, rfl⟩) (fun _ => evalForm hp hp' ⟨p₀, hp₀⟩ ℓ) fun _ u => ?_).2 ?_
  · show ℓ ((u : ℝ × ℝ → Fin d → ℂ) p₀) = ℓ (CR.rep (sectionEmb hp' u) p₀)
    rw [Orientation.rep_sectionEmb]
  exact bijective_bordered_of_equations _ _ _
    (Function.Bijective.comp (g := fun z : _ × ℝ => (z.1, fun _ : Fin 1 => z.2))
      ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) ℝ).symm).bijective h)

/-- A bijective operator is framed by the empty border. -/
theorem isFraming_noBorder (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hK : Orientation.IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    (h : Function.Bijective (TR.linOperator (Orientation.familyLead r K) r.potential :
      TR.StripSections d p → Lp (Fin d → ℂ) p Orientation.stripVolume)) :
    (Orientation.noBorder d).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d) := by
  have : CompleteSpace (TR.StripSections d p) :=
    completeSpace_stripBoundarySpace hp hp' _ _
  refine ((stripRealisation hp hp').isFraming_iff (hK.realises hp hp' hF hr)
    (hK.isFredholm hp hp' hF hr) (Orientation.noBorder d) (fun j => j.elim0) (fun i => i.elim0)
    (fun i => i.elim0) fun i => i.elim0).2 ?_
  exact bijective_bordered_of_equations _ _ _
    ⟨fun a b hab => h.1 (Prod.mk.inj hab).1, fun z => (h.2 z.1).imp fun _ hw =>
      Prod.ext hw (funext fun i => i.elim0)⟩

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

namespace IsStraightJoining

/-- Where the derivative of the equation is bijective with an evaluation, that frames. -/
theorem isFraming_memberRep_eval (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hF : F.ExtendsLocally) (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x y u)
    {ξ : TR.StripSections d p} (hf : IsDecayingSection ρ (CR.rep ξ))
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξ q)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (h : Function.Bijective fun w : TR.StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ K) ξ w, ℓ (CR.rep w p₀))) :
    (evalBorder p₀ ℓ).IsFraming (fieldOperator (Orientation.familyLead (memberRep Φ K (CR.rep ξ)) K)
      (memberRep Φ K (CR.rep ξ)).potential) (stripSections d) (stripTargets d) (stripForms d) :=
  isFraming_evalBorder hp hp' hF hK.toIsTamedJoining (hK.isOver hc hf hw hu) hp₀
    (by rwa [hK.fderiv_eq hp hp' hc hw hf hu] at h)

/-- Where the derivative of the equation is bijective, the empty border frames. -/
theorem isFraming_memberRep_noBorder (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hF : F.ExtendsLocally) (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x y u)
    {ξ : TR.StripSections d p} (hf : IsDecayingSection ρ (CR.rep ξ))
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξ q))
    (h : Function.Bijective (fderiv ℝ (equation (p := p) Φ K) ξ)) :
    (Orientation.noBorder d).IsFraming (fieldOperator (Orientation.familyLead (memberRep Φ K (CR.rep ξ)) K)
      (memberRep Φ K (CR.rep ξ)).potential) (stripSections d) (stripTargets d) (stripForms d) :=
  isFraming_noBorder hp hp' hF hK.toIsTamedJoining (hK.isOver hc hf hw hu)
    (by rwa [hK.fderiv_eq hp hp' hc hw hf hu] at h)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The representative of every decaying section of a chart lies over the class of the disk of
any one ball section of it. -/
theorem isOver_of_ball (hK : IsStraightJoining Tα Tβ K T)
    (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    {f g : ℝ × ℝ → Fin d → ℂ} (hf : IsDecayingSection ρ f) (hg : GLUB.IsBallSection ρ g)
    {u : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x y u)
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, g q)) :
    (memberRep Φ K f).IsOver (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y) := by
  obtain ⟨v, hv, hvu⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc hx hy hf.isBallSection
  rw [GLUB.mk_eq_mk_of_isDiscChart hc hg hf.isBallSection (u := ⟨u, hw⟩) (v := ⟨v, hv⟩) hu hvu]
  exact hK.isOver hc hf hv hvu

end IsStraightJoining

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)} {ψ : WhitneyClass Tα Tβ (a : X) a'}

/-- **Constancy along segments.**  A border that frames at every section of a segment has one
sign along it. -/
theorem familySign_segment (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : IsStraightJoining Tα Tβ K T)
    (hc : TR.IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) {f₀ f₁ : ℝ × ℝ → Fin d → ℂ}
    (hf₀ : IsDecayingSection ρ f₀) (hf₁ : IsDecayingSection ρ f₁)
    (hr : ∀ g, IsDecayingSection ρ g → (memberRep Φ K g).IsOver ψ) {b : StripBorder d}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, b.IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q) K)
        (memberRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q).potential)
      (stripSections d) (stripTargets d) (stripForms d)) :
    Orientation.familySign o ψ (memberRep Φ K f₁) K b =
      Orientation.familySign o ψ (memberRep Φ K f₀) K b := by
  set r := fun τ : ℝ => memberRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q with hrd
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver ψ := fun τ hτ => hr _ (hf₀.segment hf₁ hτ)
  have hfam := hK.isContinuousFamily_segment hc hf₀ hf₁
  obtain ⟨hL, hLc⟩ := hK.toIsTamedJoining.realises_scaled_family (S := Icc (0 : ℝ) 1)
    (c := fun _ => 1) (g := fun τ => τ) hF isCompact_Icc continuousOn_const
    (fun _ _ => right_mem_Icc.2 zero_le_one) continuousOn_id (fun _ hτ => hτ) hseg hfam
  have e : ∀ τ, Orientation.familyScaling (r τ) K 1 =
      fieldOperator (Orientation.familyLead (r τ) K) (r τ).potential := fun τ =>
    hK.toIsTamedJoining.familyScaling_one (r τ)
  have hσ := Orientation.transportSign_of_framing (Orientation.realisation d)
    (Dt := fun τ => Orientation.familyScaling (r τ) K 1) (fun τ hτ => (hL τ hτ).1)
    (fun τ hτ => (hL τ hτ).2) hLc (f := b) fun τ hτ => by rw [e]; exact hb τ hτ
  have key := Orientation.familySign_transport (o := o) hI hF hK.toIsTamedJoining hseg hfam
    (hb 0 (left_mem_Icc.2 zero_le_one)) (hb 1 (right_mem_Icc.2 zero_le_one))
    (Orientation.transportSign_congr (fun τ _ u _ => by rw [e]) hσ)
  simpa [hrd] using key

end FloerAnalysis.Continuation

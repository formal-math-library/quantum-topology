/-
Ratios of systems of orientations multiply under juxtaposition.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Gluing
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep

/-!
# Ratios multiply

For the complex structure `i` two classes that follow each other have representatives that stand
still beyond some time, with complex linear frames that agree where they meet.  Their operators
are normal forms, so their framings moved far apart frame the glued operator, and the ratio of two
systems of orientations is multiplicative under juxtaposition.

## Main results

* `FloerAnalysis.Orientation.exists_isRatioAt_juxtapose`: the product at a glued representative.
* `FloerAnalysis.Orientation.hasSignRatio_juxtapose`: ratios multiply.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In a complex linear frame the operator of the complex structure is a normal form. -/
theorem operator_eq_modelOperator {r : StripRep d X}
    (hinv : ∀ p ∈ HeegaardFloer.strip,
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _)
    (hC : ∀ p ∈ HeegaardFloer.strip, ∀ u, r.frame p (Complex.I • u) = Complex.I • r.frame p u)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ)) :
    r.operator J = modelOperator r.potential := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · simp only [StripRep.operator, fieldOperator, if_pos hp, hJ p.1 hp.1]
    congr 2
    have h : ∀ v, Complex.I • r.frame p v = r.frame p (Gauge.mulI d v) := fun v =>
      (hC p hp v).symm
    rw [h]
    exact DFunLike.congr_fun (hinv p hp) _
  · simp [StripRep.operator, fieldOperator, hp]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
  {o o' : CoherentOrientation 𝒥 Tα Tβ} {x y z : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z} {ε ε' : ℤˣ}
  {F : FramedTori (d := d) Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The product at a glued representative.** Over the juxtaposition of two classes there is a
framed operator of the complex structure at which the ratio is the product of the two ratios. -/
theorem exists_isRatioAt_juxtapose (hfl : HasFlatCharts (d := d) Tα Tβ) (hF : F.ExtendsLocally)
    (hJ : J ∈ 𝒥)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
    (h : HasSignRatio o o' φ ε) (h' : HasSignRatio o o' φ' ε') :
    ∃ (r : StripRep d X) (b : StripBorder d), r.IsOver (juxtapose φ φ') ∧
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
      IsRatioAt o o' (juxtapose φ φ') J r (ε * ε') := by
  obtain ⟨k, R₁, r, hR₁, hr, hst, hC, hS, hSs, hend⟩ :=
    exists_isOver_static hfl hF x.2 y.2 φ 0
  obtain ⟨l, R₂, r', hR₂, hr', hst', hC', hS', hSs', hend'⟩ :=
    exists_isOver_static hfl hF y.2 z.2 φ' k
  set R := max R₁ R₂
  have hR0 : 0 ≤ R := hR₁.trans (le_max_left _ _)
  have h1 : R₁ ≤ R := le_max_left _ _
  have h2 : R₂ ≤ R := le_max_right _ _
  have hstR : r.IsStaticBeyond R := fun s t t' htt ht ht' =>
    hst s t t' htt (h1.trans ht) (h1.trans ht')
  have hstR' : r'.IsStaticBeyond R := fun s t t' htt ht ht' =>
    hst' s t t' htt (h2.trans ht) (h2.trans ht')
  have hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|) ∧
      r.potential (s, |R|) = r'.potential (s, -|R|) := fun s hs => by
    rw [abs_of_nonneg hR0]
    obtain ⟨e1, e2⟩ := (hend s hs R).2 h1
    obtain ⟨e1', e2'⟩ := (hend' s hs (-R)).1 (by linarith)
    exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
  have hop := operator_eq_modelOperator (fun p hp => (hr.2.1 p hp).2) hC hi
  have hop' := operator_eq_modelOperator (fun p hp => (hr'.2.1 p hp).2) hC' hi
  have ha := isGeneric_shiftEnd 0 (F.isGeneric _ x.2)
  have hb := isGeneric_shiftEnd k (F.isGeneric _ y.2)
  have hc := isGeneric_shiftEnd l (F.isGeneric _ z.2)
  obtain ⟨f, hf⟩ := (realisation d).exists_framing ((stripModel d).realises _ _ _ ha hb hS)
    ((stripModel d).isFredholm _ _ _ ha hb hS)
  obtain ⟨f', hf'⟩ := (realisation d).exists_framing ((stripModel d).realises _ _ _ hb hc hS')
    ((stripModel d).isFredholm _ _ _ hb hc hS')
  replace hf : IsModelFraming f r.potential := hf
  replace hf' : IsModelFraming f' r'.potential := hf'
  have hsup : ∀ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsSupContinuous (fun _ : Unit => S) univ := fun S _ _ δ hδ =>
    Eventually.of_forall fun _ p _ => by simpa using hδ.le
  obtain ⟨T₁, hT₁⟩ := exists_isFraming_gluedBorder isCompact_univ ha hb hc (R := R)
    (S := fun _ : Unit => r.potential) (S' := fun _ => r'.potential)
    (fun _ _ => ⟨hS, hSs.mono h1⟩) (fun _ _ => ⟨hS', hSs'.mono h2⟩) (hsup _) (hsup _)
    (f := f) (f' := f') (fun _ _ => hf) fun _ _ => hf'
  obtain ⟨T₀, hT₀⟩ := (h J r hJ hr).glue (h' J r' hJ hr') hJ hr hr' hstR hstR'
    (fun s hs => (hseam s hs).1) (b := f) (b' := f') (by rwa [hop]) (by rwa [hop'])
  set T := max (max T₀ T₁) (|R| + 1)
  have hψ : (r.glue r' T).IsOver (juxtapose φ φ') :=
    isOver_glue_juxtapose x.2 y.2 z.2 hr hr' hstR hstR'
      (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) hseam
  have hopT : (r.glue r' T).operator J = modelOperator (glueField r.potential r'.potential T) :=
    operator_eq_modelOperator (fun p hp => (hψ.2.1 p hp).2) (fun p hp => by
      simp only [StripRep.glue, StripRep.frame]
      split_ifs
      exacts [hC _ ⟨hp.1, mem_univ _⟩, hC' _ ⟨hp.1, mem_univ _⟩]) hi
  have hg : (gluedBorder f f' T).IsFraming ((r.glue r' T).operator J) (stripSections d)
      (stripTargets d) (stripForms d) := by
    rw [hopT]
    exact hT₁ T ((le_max_right _ _).trans (le_max_left _ _)) () (mem_univ _)
  exact ⟨r.glue r' T, gluedBorder f f' T, hψ, hg,
    hT₀ T ((le_max_left _ _).trans (le_max_left _ _)) _ hψ hg⟩

/-- **Ratios multiply under juxtaposition.** -/
theorem hasSignRatio_juxtapose (hfl : HasFlatCharts (d := d) Tα Tβ) (hF : F.ExtendsLocally)
    (hJ : J ∈ 𝒥)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
    (hratio : ∃ δ, HasSignRatio o o' (juxtapose φ φ') δ) (h : HasSignRatio o o' φ ε)
    (h' : HasSignRatio o o' φ' ε') : HasSignRatio o o' (juxtapose φ φ') (ε * ε') := by
  obtain ⟨δ, hδ⟩ := hratio
  obtain ⟨r, b, hr, hb, hrat⟩ := exists_isRatioAt_juxtapose hfl hF hJ hi h h'
  exact (hδ J r hJ hr).unique hrat hJ hr hb ▸ hδ

end FloerAnalysis.Orientation

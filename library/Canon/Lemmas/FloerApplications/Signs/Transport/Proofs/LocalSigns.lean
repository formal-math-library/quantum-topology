/-
The signed counts of every system at nearby tamed paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitSquare
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.OrbitSigns
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts

/-!
# Local constancy of signed counts

For the tori of two crossing families of smooth circles the signed count of a class is, for every
system for all tamed paths at once, the same at nearby tamed paths that have as many orbits: two
systems differ by one sign over the class.  On a pointed diagram this holds near a path of the data
at which the discs of a class of index one are regular.

## Main results

* `FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_straight`: crossing curve families.
* `FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_isPath`: one class of a pointed diagram.
* `FarFloer.Signs.eventually_forall_finsum_diskSign_eq`: given classes of the hat complex.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter Function HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FarFloer.Signs

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}
  {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Every system at once.**  Along tamed paths tending to a straight path with regular discs of
index one, with as many orbits of the class, the signed count of the class is eventually, where
finite, that of the limit for every system. -/
theorem eventually_forall_finsum_diskSign_eq_of_straight (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hab : Crosses a b) (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hJ₀ : IsStraightJoining (torus (range ∘ a)) (torus (range ∘ b)) (fun _ => J₀) 0)
    (hclass : ∀ u, IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 u →
      ∀ᶠ v in 𝓝 u, ∀ (hv : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 v)
        (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 u),
        (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) =
          Quot.mk _ ⟨u, hu⟩)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ᶠ i in l, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) (J i))
    (ht : Tendsto J l (𝓝 J₀))
    (hdiscs₀ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
        x.1 y.1 φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x.1 y.1)
    (hdiscs : ∀ᶠ i in l, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a))
        (torus (range ∘ b)) x.1 y.1 φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x.1 y.1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
        x.1 y.1 φ,
      (∃ z z', u z ≠ u z') ∧ ∃ Φ Ψ V W ρ R r,
        IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 Φ Ψ V W ρ R ∧
        2 * r < ρ ∧ ∃ ξ : StripSections d 4, IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
          Function.Surjective (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ) ∧
          Module.finrank ℝ (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ).ker = 1)
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
      x.1 y.1 φ).Finite)
    (hcard : ∀ᶠ i in l,
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a)) (torus (range ∘ b))
          x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
          x.1 y.1 φ).ncard) :
    ∀ᶠ i in l, (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a))
        (torus (range ∘ b)) x.1 y.1 φ).Finite →
      ∀ o : CoherentOrientation
          {K | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) K} (torus (range ∘ a))
          (torus (range ∘ b)),
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a)) (torus (range ∘ b))
            x.1 y.1 φ, o.diskSign (J i) φ O =
          ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
            x.1 y.1 φ, o.diskSign J₀ φ O := by
  obtain hno | ⟨⟨o⟩⟩ := isEmpty_or_nonempty (CoherentOrientation
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) K}
    (torus (range ∘ a)) (torus (range ∘ b)))
  · exact Eventually.of_forall fun i _ o => hno.elim o
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori ha hb hab has hbs
  have hfl := Orientation.hasFlatCharts_tori ha hb hab has hbs
  have key := eventually_finsum_diskSign_eq o hF (fun z hz => hJ₀.straightα 0 z hz)
    (fun z hz => hJ₀.straightβ 0 z hz) hclass (hJ₀.tamed 0)
    (l := l ⊓ 𝓟 {i | (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a))
      (torus (range ∘ b)) x.1 y.1 φ).Finite})
    (hJ.filter_mono inf_le_left) (ht.mono_left inf_le_left) hdiscs₀
    (hdiscs.filter_mono inf_le_left) hreg hfin
    ((eventually_inf_principal.2 (hcard.mono fun i hi hi' => ⟨hi', hi⟩)))
  filter_upwards [eventually_inf_principal.1 key] with i hi hifin o'
  obtain ⟨ε, hε⟩ := exists_diskSign_eq_unit_mul hfl hF o o' φ
  simp only [hε, ← mul_finsum_mem, hi hifin]

end Curves

variable {D : PointedDiagram} (A : AnalyticData D) {x y : D.Generator}
  {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Every system at once, on a diagram.**  Near a path of the data at which the discs of a class
of index one are regular and finitely many up to translation, tamed paths with as many orbits of
the class have, where finite, the same signed count for every system. -/
theorem eventually_forall_finsum_diskSign_eq_of_isPath (hJ₀ : A.IsPath J₀)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ᶠ i in l, IsTamedPath (lowerTorus D) (upperTorus D) (J i))
    (ht : Tendsto J l (𝓝 J₀))
    (hdiscs : ∀ᶠ i in l,
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D) x.1 y.1 φ,
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w x.1 y.1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D) x.1 y.1 φ,
      IsRegularDisc 4 J₀ (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D) x.1 y.1
      φ).Finite)
    (hcard : ∀ᶠ i in l,
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D) x.1 y.1
          φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D) x.1 y.1
          φ).ncard) :
    ∀ᶠ i in l,
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D) x.1 y.1
          φ).Finite →
      ∀ o : CoherentOrientation {K | IsTamedPath (lowerTorus D) (upperTorus D) K} (lowerTorus D)
          (upperTorus D),
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D)
            x.1 y.1 φ, o.diskSign (J i) φ O =
          ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D)
            x.1 y.1 φ, o.diskSign J₀ φ O := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  refine eventually_forall_finsum_diskSign_eq_of_straight D.isCurveFamily_lower
    D.isCurveFamily_upper
    D.crosses (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (isStraightJoining_const A.toNearlySymmetricData hJ₀ 0)
    (fun u hu => (eventually_class_eq hu).mono fun v hv hv' _ => hv hv') hJ ht
    (fun w hw => hasSmoothDiscs A x y ⟨J₀, hJ₀⟩ w
      (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩).1 hw).1)
    hdiscs (fun u hu => ⟨?_, ?_⟩) hfin hcard
  · obtain ⟨-, hw, hφ, -⟩ := id hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 hμ one_ne_zero hw hφ
  have hd := (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hu
  obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x y ⟨J₀, hJ₀⟩ u hd.1
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁, -⟩ := id (hreg u hu)
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, r, hr, hsmall⟩ :=
    GLUB.exists_small_chart hD₀ hd.1.1 hsm hends hξ₁
  obtain ⟨hsurj, -, hdim⟩ := GLUA.finrank_ker_linearisation_of_isRegularDisc (J := ⟨J₀, hJ₀⟩)
    Orientation.two_lt_four Orientation.four_ne_top
    (hasDiscIndex_of_smooth Orientation.two_lt_four Orientation.four_ne_top (hasSmoothDiscs A))
    (n := 1) hμ hu (hreg u hu) hc hξ
  have he : fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ = TR.linearisation Φ J₀ ξ :=
    (GLUA.hasFDerivAt_stripMap_slice Orientation.two_lt_four Orientation.four_ne_top
      (isStripCoeff_const hc (EuclideanSpace ℝ (Fin 0)) (⟨J₀, hJ₀⟩ : A.PathsOf))
      ⟨mem_univ _, hξ.1⟩).fderiv
  exact ⟨Φ, Ψ, V, W, ρ, R, r, hc, hr, ξ, hξ, hsmall, he ▸ hsurj, he ▸ hdim⟩

/-- **All classes at once.**  Near a path of the data of an admissible diagram that is regular for
the hat complex, tamed paths with as many orbits in each of given free classes of index one have in
those classes, where finite, the same signed counts for every system. -/
theorem eventually_forall_finsum_diskSign_eq (hJ₀ : A.IsPath J₀) (hreg : D.IsHatRegular 4 J₀)
    (hadm : D.IsAdmissible)
    (C : ∀ x y : D.Generator, WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1 → Prop)
    (hC : ∀ x y φ, C x y φ → IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ᶠ i in l, IsTamedPath (lowerTorus D) (upperTorus D) (J i))
    (ht : Tendsto J l (𝓝 J₀))
    (hdiscs : ∀ᶠ i in l, ∀ (x y : D.Generator)
      (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1),
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D) x.1 y.1 φ,
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w x.1 y.1)
    (hcard : ∀ᶠ i in l, ∀ (x y : D.Generator)
      (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1),
      C x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D) x.1 y.1
          φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D) x.1 y.1
          φ).ncard) :
    ∀ᶠ i in l,
      ∀ (o : CoherentOrientation {K | IsTamedPath (lowerTorus D) (upperTorus D) K} (lowerTorus D)
        (upperTorus D)) (x y : D.Generator)
        (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1),
      C x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D) x.1 y.1
          φ).Finite →
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (lowerTorus D) (upperTorus D)
            x.1 y.1 φ, o.diskSign (J i) φ O =
          ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D)
            x.1 y.1 φ, o.diskSign J₀ φ O := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have := D.finite_generator
  have key := fun x y : D.Generator =>
    ((A.finite_classes_of_isPath hJ₀ hadm x y 1).subset
      (show {φ | C x y φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D)
          x.1 y.1 φ).Nonempty} ⊆ _ from
        fun φ h => ⟨(hC x y φ h.1).1, (hC x y φ h.1).2, h.2⟩)).eventually_all.2
    fun φ ⟨hφ, _⟩ =>
      have ⟨hfree, hμ⟩ := hC x y φ hφ
      eventually_forall_finsum_diskSign_eq_of_isPath A hJ₀ hμ hJ ht
      (hdiscs.mono fun i h => h x y φ)
      (fun u hu => FloerAnalysis.Persistence.isRegularDisc_of_isHatRegular A
        (J₀ := (⟨J₀, hJ₀⟩ : A.PathsOf)) hreg
        hfree hu (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
          D.crosses x.2 hμ one_ne_zero hu.2.choose hu.2.choose_spec.1))
      (A.finite_unparametrizedModuli_of_isHatRegular Orientation.two_lt_four
        Orientation.four_ne_top hJ₀ hreg hfree hμ)
      (hcard.mono fun i h => h x y φ hφ)
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => key x y, hcard]
    with i hi hc o x y φ hφ hfin
  by_cases hne : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (lowerTorus D) (upperTorus D)
      x.1 y.1 φ).Nonempty
  · exact hi x y φ ⟨hφ, hne⟩ hfin o
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 := (ncard_eq_zero hfin).1 ((hc x y φ hφ).trans (by rw [hne, ncard_empty]))
    rw [h0, hne]
    simp

end FarFloer.Signs

end

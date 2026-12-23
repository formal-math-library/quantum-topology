/-
The signed counts of a class at nearby tamed paths.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Transport.SignPersistence
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedStraightening
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceOrbits
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives

/-!
# Persistence of signed counts

Let the discs of a class for a tamed path be regular of index one, in finitely many orbits, and let
tamed paths tending to it have as many orbits in the class.  Then the nearby discs of different
orbits lie in different orbits, so they exhaust those of the nearby path, and as each keeps its
sign the signed counts agree.  By the ratio of two systems one system is enough.

## Main results

* `FarFloer.Signs.eventually_finsum_diskSign_eq`: the signed counts agree eventually.
* `FarFloer.Signs.exists_diskSign_eq_unit_mul`: two systems differ by one sign on a class.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (IsTamedPath two_lt_four four_ne_top)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Regular discs of nearby orbits lie in different orbits, and their signs are those of the
limits: along a sequence of tamed paths tending to `J₀` the signed count of the class is eventually
that of `J₀`. -/
theorem eventually_finsum_diskSign_eq_seq
    (o : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ) (hF : F.ExtendsLocally)
    (hα : ∀ z ∈ Tα, ∃ G, TorusChart.IsStraightening J₁ z Tα (TorusChart.coordIm d) G)
    (hβ : ∀ z ∈ Tβ, ∃ G, TorusChart.IsStraightening J₁ z Tβ (TorusChart.coordIm d) G)
    (hclass : ∀ u, IsWhitneyDisk Tα Tβ (x : X) y u → ∀ᶠ v in 𝓝 u,
      ∀ (hv : IsWhitneyDisk Tα Tβ (x : X) y v) (hu : IsWhitneyDisk Tα Tβ (x : X) y u),
        (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ (x : X) y) = Quot.mk _ ⟨u, hu⟩)
    (hJ₀ : IsTamedPath Tα Tβ J₀) {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ᶠ n in atTop, IsTamedPath Tα Tβ (J n)) (ht : Tendsto J atTop (𝓝 J₀))
    (hdiscs₀ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) y)
    (hdiscs : ∀ᶠ n in atTop, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) y)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ,
      (∃ z z', u z ≠ u z') ∧ ∃ Φ Ψ V W ρ R r, IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R ∧
        2 * r < ρ ∧ ∃ ξ : StripSections d 4, IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
          Function.Surjective (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ) ∧
          Module.finrank ℝ (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ).ker = 1)
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ).Finite)
    (hcard : ∀ᶠ n in atTop,
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ).ncard) :
    ∀ᶠ n in atTop,
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ,
          o.diskSign (J n) φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ,
          o.diskSign J₀ φ O := by
  classical
  -- one family over the sequence and its limit
  set good : ℕ → Prop := fun n => IsTamedPath Tα Tβ (J n) ∧
    ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) y
  have hgood : ∀ᶠ n in atTop, good n := hJ.and hdiscs
  set K : OnePoint ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
    fun a => a.elim J₀ fun n => if good n then J n else J₀ with hKdef
  have hKJ : ∀ᶠ n : ℕ in atTop, K n = J n := hgood.mono fun n hn => if_pos hn
  have hK : Continuous K := (OnePoint.continuous_iff_from_nat _).2
    (ht.congr' (hKJ.mono fun n hn => hn.symm))
  have hKgood : ∀ a, IsTamedPath Tα Tβ (K a) ∧
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (K a) Tα Tβ (x : X) y φ,
        IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧
          HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) y := fun a => by
    cases a with
    | infty => exact ⟨hJ₀, hdiscs₀⟩
    | coe n =>
      by_cases hn : good n
      · rw [show K (↑n) = J n from if_pos hn]; exact hn
      · rw [show K (↑n) = J₀ from if_neg hn]; exact ⟨hJ₀, hdiscs₀⟩
  have hKs : ∀ a, IsStraightJoining Tα Tβ (fun _ => K a) 0 := fun a =>
    isStraightJoining_of_tamed hα hβ (hKgood a).1 0
  have hcoe : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat (fun a : OnePoint ℕ => a)).1 continuous_id
  -- the nearby disc of each orbit
  set S := unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ with hS
  choose u hu hO using fun O : S => O.2
  have hdisc : ∀ O : S, ∃ v : ℕ → C(closedBall (0 : ℂ) 1, X), Tendsto v atTop (𝓝 (u O)) ∧
      ∀ᶠ n in atTop, v n ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ ∧
        o.diskSign (J n) φ {w | IsTranslate (v n) w} = o.diskSign J₀ φ O.1 := by
    intro O
    obtain ⟨⟨z, z', hzz⟩, Φ, Ψ, V, W, ρ, R, r, hc, hr, ξ, hξ, hsmall, hsurj, hker⟩ :=
      hreg _ (hu O)
    obtain ⟨hJc₀, hwu, hφu, hhol₀⟩ := id (hu O)
    obtain ⟨hsm₀, hen₀⟩ := hdiscs₀ _ (hu O)
    have hf₀ := isDecayingSection_rep hc hsm₀ hen₀ hξ
    have hlin : TR.linearisation Φ J₀ ξ = fderiv ℝ (equation Φ fun _ => J₀) ξ :=
      (linearisation_eq_repLinOperator (hKs OnePoint.infty) hc hwu hξ hf₀).trans
        ((hKs OnePoint.infty).fderiv_eq two_lt_four four_ne_top hc hwu hf₀ hξ.2).symm
    have : FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ).ker := by
      rw [hlin]
      exact Module.finite_of_finrank_eq_succ hker
    obtain ⟨v, hv, hvd⟩ := Persistence.exists_tendsto_disc two_lt_four four_ne_top hc x.2 y.2
      (l := 𝓝 OnePoint.infty) (fun a => (hKgood a).1.1) hJ₀.1 (hK.tendsto OnePoint.infty) hwu hξ
      hhol₀ (by rw [hlin]; exact hsurj)
    have hvd' : ∀ᶠ a in 𝓝 OnePoint.infty,
        v a ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (K a) Tα Tβ (x : X) y φ := by
      filter_upwards [hvd, hv.eventually (hclass _ hwu)] with a ha hac
      exact ⟨(hKgood a).1.1, ha.1, (hac ha.1 hwu).trans hφu, ha.2⟩
    have hne : ∃ z, u O z ≠ (x : X) := by
      by_contra! hconst
      exact hzz ((hconst z).trans (hconst z').symm)
    have hsign := eventually_diskSign_eq o hF hK hKs (fun a => (hKgood a).2)
      (τ₀ := OnePoint.infty) hc (hu O) hne hξ hr hsmall hsurj hker hv hvd'
    refine ⟨fun n => v n, hv.comp hcoe, ?_⟩
    filter_upwards [hcoe.eventually hvd', hcoe.eventually hsign, hKJ] with n hn hsn hKn
    rw [hKn] at hn
    refine ⟨hn, ?_⟩
    have h := hsn O.1 O.2 (by rw [hO O]; exact IsTranslate.refl _) {w | IsTranslate (v n) w}
      (by rw [hKn]; exact ⟨v n, hn, rfl⟩) (IsTranslate.refl _)
    rwa [hKn] at h
  choose v hv hvS using hdisc
  have : Finite S := hfin.to_subtype
  -- different orbits have different nearby orbits
  have hinj : ∀ O O' : S, ∀ᶠ n in atTop,
      {w | IsTranslate (v O n) w} = {w | IsTranslate (v O' n) w} → O = O' := by
    intro O O'
    by_cases hOO : O = O'
    · exact Eventually.of_forall fun n _ => hOO
    by_contra hcon
    obtain ⟨ν, hν, hev⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    refine hOO (Subtype.ext ?_)
    rw [hO O, hO O']
    exact Persistence.setOf_isTranslate_eq_of_tendsto (hreg _ (hu O')).1
      (fun n => not_not.1 fun h' => hev n fun he => (h' he).elim)
      ((hv O).comp hν.tendsto_atTop) ((hv O').comp hν.tendsto_atTop)
  filter_upwards [eventually_all.2 fun O => hvS O,
    eventually_all.2 fun O => eventually_all.2 fun O' => hinj O O', hcard] with n hn hni hnc
  set e : S → Set C(closedBall (0 : ℂ) 1, X) := fun O => {w | IsTranslate (v O n) w}
  have hmem : range e ⊆ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ := by
    rintro _ ⟨O, rfl⟩
    exact ⟨v O n, (hn O).1, rfl⟩
  have heq : range e = unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J n) Tα Tβ (x : X) y φ := by
    refine eq_of_subset_of_ncard_le hmem (le_of_eq ?_) hnc.1
    rw [hnc.2, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective fun O O' h => hni O O' h]
  rw [← heq, finsum_mem_range fun O O' h => hni O O' h, ← finsum_set_coe_eq_finsum_mem S]
  exact finsum_congr fun O => (hn O).2

/-- **The signed counts persist.**  Along tamed paths tending to `J₀` with as many orbits in the
class the signed count of the class is eventually that of `J₀`. -/
theorem eventually_finsum_diskSign_eq
    (o : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ) (hF : F.ExtendsLocally)
    (hα : ∀ z ∈ Tα, ∃ G, TorusChart.IsStraightening J₁ z Tα (TorusChart.coordIm d) G)
    (hβ : ∀ z ∈ Tβ, ∃ G, TorusChart.IsStraightening J₁ z Tβ (TorusChart.coordIm d) G)
    (hclass : ∀ u, IsWhitneyDisk Tα Tβ (x : X) y u → ∀ᶠ v in 𝓝 u,
      ∀ (hv : IsWhitneyDisk Tα Tβ (x : X) y v) (hu : IsWhitneyDisk Tα Tβ (x : X) y u),
        (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ (x : X) y) = Quot.mk _ ⟨u, hu⟩)
    (hJ₀ : IsTamedPath Tα Tβ J₀) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ᶠ i in l, IsTamedPath Tα Tβ (J i)) (ht : Tendsto J l (𝓝 J₀))
    (hdiscs₀ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) y)
    (hdiscs : ∀ᶠ i in l, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ (x : X) y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (x : X) y)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ,
      (∃ z z', u z ≠ u z') ∧ ∃ Φ Ψ V W ρ R r, IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R ∧
        2 * r < ρ ∧ ∃ ξ : StripSections d 4, IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
          Function.Surjective (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ) ∧
          Module.finrank ℝ (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ).ker = 1)
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ).Finite)
    (hcard : ∀ᶠ i in l,
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ (x : X) y φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ (x : X) y φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ).ncard) :
    ∀ᶠ i in l,
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ (x : X) y φ,
          o.diskSign (J i) φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ (x : X) y φ,
          o.diskSign J₀ φ O :=
  eventually_iff_seq_eventually.2 fun _q hq => eventually_finsum_diskSign_eq_seq o hF hα hβ hclass
    hJ₀ (hq.eventually hJ) (ht.comp hq) hdiscs₀ (hq.eventually hdiscs) hreg hfin
    (hq.eventually hcard)

/-- **One system is enough.**  Two systems for all tamed paths give the orbits of a class signs
that differ by one sign, the same for all tamed paths. -/
theorem exists_diskSign_eq_unit_mul (hfl : Orientation.HasFlatCharts (d := d) Tα Tβ)
    (hF : F.ExtendsLocally) (o o' : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ)
    (φ : WhitneyClass Tα Tβ (x : X) y) :
    ∃ ε : ℤˣ, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set C(closedBall (0 : ℂ) 1, X)),
      o'.diskSign J φ O = ε * o.diskSign J φ O := by
  obtain ⟨ε, hε⟩ := Orientation.exists_hasSignRatio hfl (hasTransports_of_tamed hF fun _ h => h)
    (fun _ h => h.1) (fun _ h₀ _ h₁ => exists_joiningPath_of_tamed h₀ h₁) o o' φ
  exact ⟨ε, diskSign_eq_mul_of_hasSignRatio hε⟩

end FarFloer.Signs

end

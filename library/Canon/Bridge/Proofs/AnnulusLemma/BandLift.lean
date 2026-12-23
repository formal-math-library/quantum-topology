/-
The lifts of a band in a universal covering.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lift of a band

An embedded band, a cylinder over a circle, lifts to a strip in a universal covering: all that is
joined to the strip over the band is in it, a deck transformation moves it one period along, and
when the band is injective on fundamental groups the strip is embedded.

## Main results

* `AnnulusLemma.exists_bandLift`: the strip.
* `AnnulusLemma.mem_range_bandLift`: what is joined to it over the band.
* `AnnulusLemma.bandLift_injective`: it is embedded.
* `AnnulusLemma.exists_deck_bandLift`: the translation.
-/

open Set Topology Function
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace AnnulusLemma

variable {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] {p : T → M}
  (hp : Canon.IsUniversalCover p) {η : Circle × ℝ → M}

/-- The covering of the cylinder by the plane. -/
def bandCover : C(ℝ × ℝ, Circle × ℝ) :=
  ⟨fun z => (Circle.exp z.1, z.2), by fun_prop⟩

/-- The covering of the cylinder lifts paths. -/
theorem exists_lift_bandCover (f : C(unitInterval, Circle × ℝ)) (w : ℝ × ℝ)
    (hw : bandCover w = f 0) :
    ∃ F : C(unitInterval, ℝ × ℝ), F 0 = w ∧ ∀ u, bandCover (F u) = f u := by
  obtain ⟨F, hF, hF0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun u => (f u).1, by fun_prop⟩ w.1 (congrArg Prod.fst hw).symm
  refine ⟨⟨fun u => (F u, (f u).2), by fun_prop⟩, ?_, fun u => ?_⟩
  · exact Prod.ext hF0 (congrArg Prod.snd hw).symm
  · exact Prod.ext (congrFun hF u) rfl

include hp

/-- **The lift of a band** through a given point of the covering. -/
theorem exists_bandLift (hη : Continuous η) {w₀ : T} (hw₀ : p w₀ = η (1, 0)) :
    ∃ L : C(ℝ × ℝ, T), L 0 = w₀ ∧ ∀ z, p (L z) = η (bandCover z) := by
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ((⟨η, hη⟩ : C(Circle × ℝ, M)).comp bandCover) (0 : ℝ × ℝ) w₀ (by simp [bandCover, hw₀])
  exact ⟨L, hL0, congrFun hL⟩

variable {L : C(ℝ × ℝ, T)} (hη : IsEmbedding η) (hL : ∀ z, p (L z) = η (bandCover z))

include hL

include hη in
/-- **All that is joined to the strip over the band is in it.** -/
theorem mem_range_bandLift {z : ℝ × ℝ} {x : T}
    (hx : JoinedIn (p ⁻¹' range η) (L z) x) : x ∈ range L := by
  obtain ⟨Γ, hΓ⟩ := hx
  let f : C(unitInterval, range η) :=
    ⟨fun u => ⟨p (Γ u), hΓ u⟩, by have := hp.isCoveringMap.continuous; fun_prop⟩
  let g : C(unitInterval, Circle × ℝ) :=
    ⟨fun u => hη.toHomeomorph.symm (f u), by fun_prop⟩
  have hg : ∀ u, η (g u) = p (Γ u) := fun u =>
    congrArg Subtype.val (hη.toHomeomorph.apply_symm_apply (f u))
  obtain ⟨F, hF0, hF⟩ := exists_lift_bandCover g z
    (hη.injective (by rw [hg, ← hL, Γ.source]))
  refine ⟨F 1, ?_⟩
  have := congrFun (hp.isCoveringMap.eq_of_comp_eq (L.comp F).continuous Γ.continuous
    (funext fun u => by simp only [comp_apply, ContinuousMap.comp_apply, hL, hF, hg]) 0
    (by rw [ContinuousMap.comp_apply, hF0, Γ.source])) 1
  rwa [ContinuousMap.comp_apply, Γ.target] at this

include hη in
/-- **The strip is embedded** when the band is injective on fundamental groups. -/
theorem bandLift_injective (hinj : ∀ c, Injective
    (FundamentalGroup.map (⟨η, hη.continuous⟩ : C(Circle × ℝ, M)) c)) : Injective L := by
  intro z z' e
  have hz : bandCover z = bandCover z' := hη.injective (by rw [← hL, ← hL, e])
  let γ : Path z z' := PathConnectedSpace.somePath z z'
  let l : Path (bandCover z) (bandCover z) := (γ.map bandCover.continuous).cast rfl hz
  have := hp.simplyConnectedSpace
  have hnull : FundamentalGroup.map (⟨η, hη.continuous⟩ : C(Circle × ℝ, M)) _
      (FundamentalGroup.fromPath (qmk l)) = 1 := by
    let Γ : Path (L z) (L z) := (γ.map L.continuous).cast rfl e
    have hh := (SimplyConnectedSpace.paths_homotopic Γ (Path.refl _)).map
      ⟨p, hp.isCoveringMap.continuous⟩
    have hh' := Path.Homotopic.pathCast hh (hL z).symm (hL z).symm
    refine Quotient.sound ?_
    show (l.map hη.continuous).Homotopic
      ((Path.refl (bandCover z)).map hη.continuous)
    convert hh' using 1 <;> ext u <;> exact (hL _).symm
  have hl : qmk l = qmk (Path.refl (bandCover z)) := hinj _ (hnull.trans (map_one _).symm)
  have h1 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := ⟨fun u => (l u).1, by fun_prop⟩) (γ₁ := ⟨fun _ => Circle.exp z.1, by fun_prop⟩)
    (((Path.Homotopic.Quotient.eq.1 hl).map ⟨Prod.fst, continuous_fst⟩)) z.1
    (congrArg Prod.fst l.source) (by simp)
  rw [← (Circle.isCoveringMap_exp.eq_liftPath_iff' (γ := ⟨fun u => (l u).1, by fun_prop⟩)
        (Γ := ⟨fun u => (γ u).1, by fun_prop⟩) (congrArg Prod.fst l.source)).2
      ⟨funext fun u => rfl, by simp⟩,
    ← (Circle.isCoveringMap_exp.eq_liftPath_iff' (γ := ⟨fun _ => Circle.exp z.1, by fun_prop⟩)
        (Γ := ⟨fun _ => z.1, by fun_prop⟩) (by simp)).2 ⟨funext fun u => rfl, by simp⟩] at h1
  have h2 : z.2 = z'.2 := congrArg (fun c : Circle × ℝ => c.2) hz
  exact Prod.ext (by simpa using h1.symm) h2

/-- **The translation of the strip.** -/
theorem exists_deck_bandLift [LocallyPathConnectedSpace T] : ∃ δ : Canon.deckTransformations p,
    ∀ z, δ • L z = L (z.1 + 2 * Real.pi, z.2) := by
  have hper : ∀ z : ℝ × ℝ, bandCover (z.1 + 2 * Real.pi, z.2) = bandCover z := fun z => by
    simp [bandCover, Circle.periodic_exp z.1]
  have := hp.simplyConnectedSpace
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap
    (show p (L (0 + 2 * Real.pi, 0)) = p (L (0, 0)) by rw [hL, hL, ← hper (0, 0)])
  refine ⟨δ, congrFun (hp.isCoveringMap.eq_of_comp_eq (δ.1.continuous.comp L.continuous)
    (L.continuous.comp (f := fun z : ℝ × ℝ => (z.1 + 2 * Real.pi, z.2)) (by fun_prop))
    (funext fun z => ?_) (0, 0) hδ)⟩
  show p (δ • L z) = p (L (z.1 + 2 * Real.pi, z.2))
  rw [show p (δ • L z) = p (L z) from δ.2 _, hL, hL, hper]

end AnnulusLemma

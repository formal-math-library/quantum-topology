/-
Lemmas only: along a deformation of the complex structure the signed hat counts are locally one.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.CarriedCounts
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.LocalParameter

/-!
# The signed counts near a parameter

Along a deformation of the complex structure of an admissible based diagram take a path that is
regular at a parameter.  At nearby parameters systems of orientations are carried both ways, and
every generic set of paths holds one with the signed counts of the given path between corresponding
generators.

## Main results

* `ComparisonTheorems.HatHomology.eventually_forall_generic_counts_eq`: the paths.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.SymFamily FloerAnalysis.Beltrami FarFloer.Based
open FarFloer.Based.Beltrami.Deformation (diagramAt dataAt isAdmissible_diagramAt)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S')

/-- The generators at two parameters of a deformation correspond. -/
abbrev identifyGenerator (s t : ℝ) : (diagramAt F s).Generator ≃ (diagramAt F t).Generator :=
  (diagramAt F s).pushGenerator (F.identify s t)
    (FarFloer.Based.Beltrami.Deformation.isOrientationPreservingOn_identify F s t)

/-- Two systems for the data at the parameters `t₀` and `t` *match* at a path `J₀` for the first
data when every generic set of paths for the second holds one with the signed counts of `J₀` between
corresponding generators. -/
def SystemsMatch (A₀ : AnalyticData D₀) (t₀ : ℝ)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)) (t : ℝ)
    (o : Systems (dataAt F A₀ t₀)) (o' : Systems (dataAt F A₀ t)) : Prop :=
  ∀ Good, (dataAt F A₀ t).HoldsForGenericPath Good → ∃ K, Good K ∧ ∀ x y,
    o'.signedCount K (identifyGenerator F t₀ t x) (identifyGenerator F t₀ t y)
        (IsHatClass (diagramAt F t) (identifyGenerator F t₀ t x) (identifyGenerator F t₀ t y)) =
      o.signedCount J₀ x y (IsHatClass (diagramAt F t₀) x y)

/-- **The paths.**  At parameters near `t₀` every system for either data has one of the other that
matches it at a given regular path. -/
theorem eventually_forall_generic_counts_eq (A₀ : AnalyticData D₀) (t₀ : ℝ) (hD : D₀.IsAdmissible)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (dataAt F A₀ t₀).IsPath J₀) (hreg : (diagramAt F t₀).IsHatRegular 4 J₀) :
    ∀ᶠ t in 𝓝 t₀, (∀ o, ∃ o', SystemsMatch F A₀ t₀ J₀ t o o') ∧
      ∀ o', ∃ o, SystemsMatch F A₀ t₀ J₀ t o o' := by
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsm⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (dataAt F A₀ t₀).isOpen_nearDiagonal
      (dataAt F A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hF := Beltrami.Deformation.isTrivialisedFamily F A₀ Φ hW hτ₀ hid hbase hmk hsm
  have hoff : ∀ a, EqOn (Φ a) (symmetricHomeomorph (F.identify t₀ (τ a))) Wᶜ :=
    Beltrami.Deformation.eqOn_compl_support F hid
  obtain ⟨B₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := (dataAt F A₀ t₀).exists_isNearlySymmetric
  -- the pullbacks are tamed
  have htame : ∀ᶠ a in 𝓝 t₀, ∀ K, (dataAt F A₀ (τ a)).IsPath K →
      Orientation.IsTamedPath (torus (range ∘ (diagramAt F t₀).lower))
        (torus (range ∘ (diagramAt F t₀).upper))
        (pullbackPath (Φ a) K) := by
    filter_upwards [FarFloer.Signs.eventually_isTamedPath_pullbackPath hF hWV hdiag h₀ hg hJ₀
      (diagramAt F t₀).isCurveFamily_lower (diagramAt F t₀).isCurveFamily_upper
      (fun k => contMDiff_circle_angle ((diagramAt F t₀).lower_isSmoothEmbedding k))
      (fun k => contMDiff_circle_angle ((diagramAt F t₀).upper_isSmoothEmbedding k)) hVT]
      with a ha K hK
    refine ha K ?_
    have hV := image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV (hoff a)
    exact (hV.trans (Beltrami.Deformation.nearDiagonal_dataAt_eq F A₀ t₀ (τ a)).symm).symm ▸ hK
  -- the counts near `J₀`
  have := Beltrami.Deformation.isCountablyGenerated_nearbyPullbacks F A₀ (Φ := Φ) hJ₀.1
  have hsigns := eventually_forall_finsum_diskSign_eq (dataAt F A₀ t₀)
    (J := Prod.snd) (l := Beltrami.Deformation.nearbyPullbacks F A₀ Φ J₀)
    (isAdmissible_diagramAt F hD t₀) hJ₀ hreg
    (by
      filter_upwards [(Beltrami.Deformation.tendsto_fst_nearbyPullbacks F A₀).eventually htame,
        Beltrami.Deformation.eventually_exists_isPath_nearbyPullbacks F A₀] with q hq ⟨K, hK, hKq⟩
      exact hKq ▸ hq K hK)
    (Beltrami.Deformation.tendsto_snd_nearbyPullbacks F A₀)
    (Beltrami.Deformation.eventually_isSmooth_nearbyPullbacks F A₀ hWV hid)
    (Beltrami.Deformation.eventually_forall_ncard_eq_nearbyPullbacks F A₀ hWV hid hF hJ₀ hp hp' hD
      hreg)
  have hgen := Beltrami.Deformation.eventually_forall_generic_pullback F A₀ hW hWV hτ₀ hid hcont
    hbase h₀ hsm hJ₀ (Q := fun J => ∀ (o : CoherentOrientation
        {L | Orientation.IsTamedPath (FarFloer.Based.TR.lowerTorus (diagramAt F t₀))
          (FarFloer.Based.TR.upperTorus (diagramAt F t₀)) L}
        (FarFloer.Based.TR.lowerTorus (diagramAt F t₀))
        (FarFloer.Based.TR.upperTorus (diagramAt F t₀)))
      (x y : (diagramAt F t₀).Generator) φ, IsHatClass (diagramAt F t₀) x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J
        (FarFloer.Based.TR.lowerTorus (diagramAt F t₀))
        (FarFloer.Based.TR.upperTorus (diagramAt F t₀))
        x.1 y.1 φ).Finite →
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J
          (FarFloer.Based.TR.lowerTorus (diagramAt F t₀))
          (FarFloer.Based.TR.upperTorus (diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J₀
          (FarFloer.Based.TR.lowerTorus (diagramAt F t₀))
          (FarFloer.Based.TR.upperTorus (diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J₀ φ O)
    ((Filter.eventually_inf_principal.1 hsigns).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [htame, hgen, Metric.ball_mem_nhds t₀ hε] with a ha ⟨hpaths, htori, hhom⟩ hab
  suffices key : (∀ o, ∃ o', SystemsMatch F A₀ t₀ J₀ (τ a) o o') ∧
      ∀ o', ∃ o, SystemsMatch F A₀ t₀ J₀ (τ a) o o' by
    rwa [hτ a hab] at key
  set h := F.identify t₀ (τ a)
  set hh := Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a)
  have hlow : ∀ s ∈ torus (range ∘ (diagramAt F t₀).lower), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inl hs)
  have hup : ∀ s ∈ torus (range ∘ (diagramAt F t₀).upper), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inr hs)
  -- equal signed counts at a generic path
  have hmatch : ∀ (õ : CoherentOrientation
        {L | Orientation.IsTamedPath (torus (range ∘ (diagramAt F t₀).lower))
          (torus (range ∘ (diagramAt F t₀).upper)) L}
        (torus (range ∘ (diagramAt F t₀).lower)) (torus (range ∘ (diagramAt F t₀).upper)))
      (o' : Systems (dataAt F A₀ (τ a))),
      (∀ K, (dataAt F A₀ (τ a)).IsPath K → ∀ x y : (diagramAt F t₀).Generator,
        o'.signedCount K ((diagramAt F t₀).pushGenerator h hh x)
            ((diagramAt F t₀).pushGenerator h hh y)
            (IsHatClass ((diagramAt F t₀).pushforward h hh)
              ((diagramAt F t₀).pushGenerator h hh x) ((diagramAt F t₀).pushGenerator h hh y)) =
          õ.signedCount (pullbackPath (Φ a) K) x y (IsHatClass (diagramAt F t₀) x y)) →
      ∀ o : Systems (dataAt F A₀ t₀), (∀ (x y : (diagramAt F t₀).Generator) φ O,
          õ.diskSign (x := x) (y := y) J₀ φ O = o.diskSign (x := x) (y := y) J₀ φ O) →
        SystemsMatch F A₀ t₀ J₀ (τ a) o o' := by
    intro õ o' hcarry o ho Good hGood
    obtain ⟨K, hK, ⟨hKG, hKreg⟩, hKQ⟩ :=
      hpaths (fun K => Good K ∧ (diagramAt F (τ a)).IsHatRegular 4 K)
        (NearlySymmetricData.HoldsForGenericPath.and
          hGood ((dataAt F A₀ (τ a)).holdsForGenericPath_isHatRegular hp hp'))
    have hfin : ∀ (x y : (diagramAt F t₀).Generator) φ, IsHatClass (diagramAt F t₀) x y φ →
        (unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) (pullbackPath (Φ a) K)
          (FarFloer.Based.TR.lowerTorus (diagramAt F t₀))
          (FarFloer.Based.TR.upperTorus (diagramAt F t₀)) x.1 y.1 φ).Finite := fun x y φ hφ => by
      have hφ' := isHatClass_iff_avoids.1
        (((diagramAt F t₀).isHatClass_pushClass_iff h hh x y φ).2 hφ)
      exact (diagramAt F t₀).finite_unparametrizedModuli_of_pushClass h hh hlow hup hhom
        (intertwines_pullbackPath (Φ a) K) x y φ
        ((dataAt F A₀ (τ a)).finite_unparametrizedModuli_of_isHatRegular
          hp hp' hK hKreg hφ'.1 hφ'.2)
    refine ⟨K, hKG, fun x y => (hcarry K hK x y).trans ?_⟩
    refine (finsum_congr fun φ => ?_).trans (signedCount_eq_of_diskSign_eq (ho x y) _)
    split_ifs with hφ
    · exact hKQ õ x y φ hφ (hfin x y φ hφ)
    · rfl
  refine ⟨fun o => ?_, fun o' => ?_⟩
  · obtain ⟨õ, hõ⟩ := exists_tamed_extension o
    obtain ⟨o', ho'⟩ := exists_pushed_counts (diagramAt F t₀) h hh hlow hup hhom ha õ
    exact ⟨o', hmatch õ o' ho' o fun x y φ O => hõ J₀ hJ₀ x y φ O⟩
  · obtain ⟨õ, ho'⟩ := exists_pulled_counts (diagramAt F t₀) h hh hlow hup hhom ha o'
    exact ⟨FarFloer.Signs.restrictPaths õ (paths_subset_tamed (dataAt F A₀ t₀)),
      hmatch õ o' ho' _ fun x y φ O => FarFloer.Signs.diskSign_eq_of_sign_eq
        (o := FarFloer.Signs.restrictPaths õ (paths_subset_tamed (dataAt F A₀ t₀))) hJ₀
        (paths_subset_tamed (dataAt F A₀ t₀) hJ₀) (fun _ _ _ _ => rfl) O⟩

end ComparisonTheorems.HatHomology

end

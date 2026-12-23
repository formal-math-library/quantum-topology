/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Family.NearbyPullbacks
import Canon.Lemmas.FloerApplications.Based.CONT.Family.PulledCounts
import Canon.Lemmas.FloerApplications.Based.CONT.Persistence
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerApplications.Based.CONT.UniformSmallEnergy
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.LocalCounts

/-!
# The differential near a parameter, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Proofs.LocalCounts`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

noncomputable section

namespace FarFloer.Based.Beltrami.Deformation

open FloerAnalysis
open FloerAnalysis.Beltrami
open FloerAnalysis.Beltrami.Deformation

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : AnalyticData D₀) {t₀ : ℝ} {τ : ℝ → ℝ}
  {Φ : ∀ a, SymmetricProductSpace (F.At t₀) D₀.d ≃ₘ^∞⟮𝓘(ℝ, Fin D₀.d → ℂ), 𝓘(ℝ, Fin D₀.d → ℂ)⟯
    SymmetricProductSpace (F.At (τ a)) D₀.d}
  {W : Set (SymmetricProductSpace (F.At t₀) D₀.d)}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
  (hWV : W ⊆ (Beltrami.Deformation.dataAt F A₀ t₀).nearDiagonal)
  (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
    Φ a (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
  (hF : IsTrivialisedFamily (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ
    (Beltrami.Deformation.dataAt F A₀ t₀).metric (fun a => (Beltrami.Deformation.dataAt F A₀ (τ
      a)).metric) univ t₀ W)
  (hJ₀ : (Beltrami.Deformation.dataAt F A₀ t₀).IsPath J₀)

include hWV hid hF hJ₀

/-- **The counts persist.**  At a path regular for the hat complex, eventually a class of index
one that avoids the basepoints has as many discs for the pullbacks as for `J₀`. -/
theorem eventually_ncard_nearbyPullbacks {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : (Beltrami.Deformation.diagramAt F t₀).IsHatRegular p J₀) (x y :
      (Beltrami.Deformation.diagramAt F t₀).Generator)
    (φ : WhitneyClass (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower))
      (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper))
      (x : SymmetricProductSpace (Beltrami.Deformation.diagramAt F t₀).Surface
        (Beltrami.Deformation.diagramAt F t₀).d) y)
    (hfree : IsWFree (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower) (range ∘
      (Beltrami.Deformation.diagramAt F t₀).upper)
      (Beltrami.Deformation.diagramAt F t₀).w φ)
    (hμ : IsMaslovIndex (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower) (range ∘
      (Beltrami.Deformation.diagramAt F t₀).upper) φ 1) :
    ∀ᶠ q in Beltrami.Deformation.nearbyPullbacks F A₀ Φ J₀,
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (Beltrami.Deformation.diagramAt
        F t₀).lower))
        (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘ (Beltrami.Deformation.diagramAt F
        t₀).lower))
        (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper)) x.1 y.1 φ).ncard := by
  have := Beltrami.Deformation.isCountablyGenerated_nearbyPullbacks F A₀ (Φ := Φ) hJ₀.1
  set A := Beltrami.Deformation.dataAt F A₀ t₀
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := Beltrami.Deformation.exists_eventually_dirichlet_nearbyPullbacks F A₀ hWV hid
    hF hJ₀ T.contMDiff
  obtain ⟨J, ⟨hBfin, hBoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hBfin hBoff φ
  have key := Persistence.eventually_card_unparametrizedModuli_eq A
    (J₀ := ⟨J₀, hJ₀⟩) (φ := φ) hp hp' (A.hasDiscIndex hp hp')
    (mem_range_self (f := (Beltrami.Deformation.diagramAt F t₀).w))
    (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2)
    (fun a b ψ μ _ hψ _ u hu hne => Persistence.isRegularDisc_of_isHatRegular A hreg hψ hu hne)
    T (Beltrami.Deformation.tendsto_snd_nearbyPullbacks F A₀)
      (Beltrami.Deformation.eventually_isAlmostComplexPath_nearbyPullbacks F A₀)
    hfree hμ
    ((Beltrami.Deformation.eventually_isSmooth_nearbyPullbacks F A₀ hWV hid).mono fun q hq u hu =>
      hq x y φ u hu)
    ⟨C * M, hC.mono fun q hq u hu => hq x y φ u hu M hM⟩
    fun η hη => by
      obtain ⟨r, hr, hev⟩ := AnalyticData.exists_eventually_small_energy_stripForm A hF hWV hJ₀
        (Beltrami.Deformation.tendsto_fst_nearbyPullbacks F A₀)
          (Beltrami.Deformation.tendsto_snd_nearbyPullbacks F A₀)
        (Beltrami.Deformation.eventually_isAlmostComplexPath_nearbyPullbacks F A₀)
        (Beltrami.Deformation.eventually_eq_pullback_complexStructure F A₀ hWV hid) T.contMDiff hη
      refine ⟨r, hr, ?_⟩
      filter_upwards [hev, Beltrami.Deformation.eventually_isSmooth_nearbyPullbacks F A₀ hWV hid]
        with q hq hsm
      exact fun u hu => hq x.1 y.1 φ hfree u hu (hsm x y φ u hu).1
  filter_upwards [key] with q hq
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hq

/-- **The numbers of orbits agree eventually**, in all classes at once: at a path regular for the
hat complex of an admissible diagram the pullbacks have eventually the numbers of `J₀` in the
classes that count. -/
theorem eventually_forall_ncard_eq_nearbyPullbacks {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hD : D₀.IsAdmissible) (hreg : (Beltrami.Deformation.diagramAt F t₀).IsHatRegular
      p J₀) :
    ∀ᶠ q in Beltrami.Deformation.nearbyPullbacks F A₀ Φ J₀, ∀ (x y :
        (Beltrami.Deformation.diagramAt F t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower))
        (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper))
        (x : SymmetricProductSpace (Beltrami.Deformation.diagramAt F t₀).Surface
          (Beltrami.Deformation.diagramAt F t₀).d) y),
      IsWFree (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower) (range ∘
        (Beltrami.Deformation.diagramAt F t₀).upper) (Beltrami.Deformation.diagramAt F t₀).w φ →
      IsMaslovIndex (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower) (range ∘
        (Beltrami.Deformation.diagramAt F t₀).upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘
          (Beltrami.Deformation.diagramAt F t₀).lower))
          (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper)) x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘
          (Beltrami.Deformation.diagramAt F t₀).lower))
          (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper)) x.1 y.1 φ).ncard := by
  have := Beltrami.Deformation.isCountablyGenerated_nearbyPullbacks F A₀ (Φ := Φ) hJ₀.1
  set A := Beltrami.Deformation.dataAt F A₀ t₀
  have hadm := Beltrami.Deformation.isAdmissible_diagramAt F hD t₀
  refine (Beltrami.Deformation.diagramAt F t₀).eventually_forall_ncard_eq hadm A
    (Beltrami.Deformation.eventually_ncard_nearbyPullbacks F A₀ hWV hid hF hJ₀ hp hp' hreg)
    (Beltrami.Deformation.eventually_nonneg_domain_nearbyPullbacks F A₀ hWV hid hF)
    (fun x y => A.finite_classes_of_isPath hJ₀ hadm x y 1) fun x y i M hi φ hφ => ?_
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := Beltrami.Deformation.exists_eventually_dirichlet_nearbyPullbacks F A₀ hWV hid
    hF hJ₀ T.contMDiff
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually
    (hC.and (Beltrami.Deformation.eventually_isSmooth_nearbyPullbacks F A₀ hWV hid)))
  choose hfree _ hne hM using hφ
  choose _ u hu _ using hne
  have hiK : Tendsto (fun n => i (n + K)) atTop (Beltrami.Deformation.nearbyPullbacks F A₀ Φ J₀) :=
    hi.comp (tendsto_add_atTop_nat K)
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => (i (n + K)).2) ((Beltrami.Deformation.tendsto_snd_nearbyPullbacks F A₀).comp hiK)
    (φ := fun n => φ (n + K)) (u := fun n => u (n + K)) (fun n => hu _)
    (fun n => ((hK (n + K) le_add_self).2 x y _ _ (hu _)).1)
    (fun n => (hK (n + K) le_add_self).1 x y _ _ (hu _) M (hM _))
    fun η hη => by
      obtain ⟨r, hr, hev⟩ := AnalyticData.exists_eventually_small_energy_stripForm A hF hWV hJ₀
        (Beltrami.Deformation.tendsto_fst_nearbyPullbacks F A₀)
          (Beltrami.Deformation.tendsto_snd_nearbyPullbacks F A₀)
        (Beltrami.Deformation.eventually_isAlmostComplexPath_nearbyPullbacks F A₀)
        (Beltrami.Deformation.eventually_eq_pullback_complexStructure F A₀ hWV hid) T.contMDiff hη
      exact ⟨r, hr, (hiK.eventually hev).mono fun n hn =>
        hn x.1 y.1 _ (hfree _) _ (hu _) ((hK (n + K) le_add_self).2 x y _ _ (hu _)).1⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  exact ⟨fun n => σ (n + L) + K, (hσ.comp fun _ _ h => Nat.add_lt_add_right h L).add_const K, ψ,
    fun n => hL (n + L) le_add_self⟩

/-- **The differentials agree eventually.**  At a path regular for the hat complex of an
admissible diagram the pullbacks have eventually the differential of `J₀`. -/
theorem eventually_hatDifferential_eq_nearbyPullbacks {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hD : D₀.IsAdmissible) (hreg : (Beltrami.Deformation.diagramAt F t₀).IsHatRegular
      p J₀) :
    ∀ᶠ q in Beltrami.Deformation.nearbyPullbacks F A₀ Φ J₀,
      (Beltrami.Deformation.diagramAt F t₀).hatDifferential q.2 = (Beltrami.Deformation.diagramAt F
        t₀).hatDifferential J₀ :=
  (Beltrami.Deformation.eventually_forall_ncard_eq_nearbyPullbacks F A₀ hWV hid hF hJ₀ hp hp' hD
    hreg).mono fun _ hq => BasedDiagram.hatDifferential_eq_of_ncard_eq hq

end FarFloer.Based.Beltrami.Deformation

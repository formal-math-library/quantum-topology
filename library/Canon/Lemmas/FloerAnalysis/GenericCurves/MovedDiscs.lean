/-
The discs for moved circles are the images of the discs for nearly symmetric paths.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.GenericCurves.Family
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Regular

/-!
# Discs for moved circles

A family of diffeomorphisms of the symmetric product moves the lower torus of a diagram as a
diffeomorphism of the surface does, and fixes the upper torus.  So the holomorphic discs for the
moved circles are the images of the discs for a nearly symmetric path.  Regular discs have regular
images, and the Maslov index is the same, as it is the index of the linearised equation.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_isDisc_of_pushforward`: the discs
  correspond.
-/

open FarFloer FarFloer.Based.TR FloerAnalysis.TR HeegaardFloer HeegaardFloer.ModuliTransport
open Metric Set SymmetricProductSpace
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- A bijection of the symmetric product that is entrywise `h` on the torus of some circles
carries this torus, and nothing else, to the torus of the images of the circles. -/
private theorem apply_mem_torus_iff {S : Type*} [TopologicalSpace S] {d : ℕ} {h : S → S}
    {Ψ : SymmetricProductSpace S d → SymmetricProductSpace S d} (hΨ : Function.Injective Ψ)
    {a : Fin d → Circle → S}
    (ha : ∀ s ∈ torus (range ∘ a), Ψ s = SymmetricProductSpace.map h s)
    (s : SymmetricProductSpace S d) :
    Ψ s ∈ torus (range ∘ fun i => h ∘ a i) ↔ s ∈ torus (range ∘ a) := by
  constructor
  · rintro ⟨q, hq, e⟩
    choose t ht using hq
    have hmem : SymmetricProductSpace.mk (fun k => a k (t k)) ∈ torus (range ∘ a) :=
      ⟨_, fun k => ⟨t k, rfl⟩, rfl⟩
    have h1 : Ψ (SymmetricProductSpace.mk fun k => a k (t k)) = Ψ s := by
      rw [ha _ hmem, map_mk, ← e]
      exact congrArg _ (funext ht)
    exact hΨ h1 ▸ hmem
  · rintro ⟨q, hq, rfl⟩
    rw [ha _ ⟨q, hq, rfl⟩, map_mk]
    exact ⟨_, fun k => (hq k).imp fun t ht => congrArg h ht, rfl⟩

/-- A Whitney disc whose class has the Maslov index `μ` has this index. -/
private theorem hasMaslovIndex_of_isMaslovIndex {D : Based.BasedDiagram} {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1) μ) :
    HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 u μ := by
  have : IsManifold 𝓘(ℂ, Fin D.d → ℂ) 1 (SymmetricProductSpace D.Surface D.d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨ν, hν, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) D.isCurveFamily_lower D.isCurveFamily_upper
    (ContinuousMap.HomotopicWith.refl u hu)
  rwa [(Based.TR.existsUnique_isMaslovIndex _).unique hμ ⟨u, hu, rfl, hν⟩]

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : OpenPartialHomeomorph D.Surface ℂ}
  {Λ : ℂ → P →L[ℝ] ℂ} {U : Set P}
  {Θ : P → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : P → A.PathsOf} {c : P} {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  {hh : IsOrientationPreservingOn h univ}

/-- `Θ c` carries the tori of the diagram to those of the moved circles. -/
private theorem IsMovingFamily.apply_mem_torus (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U)
    (hφ : ⇑h = shift φ fun z => Λ z c) (hfix : ∀ i t, h (D.upper i t) = D.upper i t) :
    (∀ s, Θ c s ∈ lowerTorus (D.pushforward h hh) ↔ s ∈ lowerTorus D) ∧
      ∀ s, Θ c s ∈ upperTorus (D.pushforward h hh) ↔ s ∈ upperTorus D := by
  refine ⟨apply_mem_torus_iff (Θ c).injective fun s hs =>
    (H.lower c hc s hs).trans (congrArg (fun f => SymmetricProductSpace.map f s) hφ.symm),
    apply_mem_torus_iff (Θ c).injective fun s hs => ?_⟩
  refine (H.upper c hc s hs).trans ?_
  obtain ⟨q, hq, rfl⟩ := hs
  refine .trans (congrArg _ (funext fun k => ?_)) (map_mk _ q).symm
  obtain ⟨t, ht⟩ := hq k
  exact ht.symm.trans ((hfix k t).symm.trans (congrArg h ht))

/-- The images under `Θ c` of the discs of the path `G c` are holomorphic discs for the circles
moved by `h`. -/
theorem IsMovingFamily.isDisc_comp (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U)
    (hφ : ⇑h = shift φ fun z => Λ z c) (hfix : ∀ i t, h (D.upper i t) = D.upper i t)
    {A' : Based.AnalyticData (D.pushforward h hh)} {x y : (D.pushforward h hh).Generator}
    {x' y' : D.Generator} (hx : x'.1 = x.1) (hy : y'.1 = y.1)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : IsDisc A (G c) x' y' v) :
    IsDisc A' ⟨complexStructurePath _, A'.isPath_complexStructurePath⟩ x y
      (((Θ c).toHomeomorph : C(_, _)).comp v) := by
  obtain ⟨hlow, hup⟩ := H.apply_mem_torus (hh := hh) hc hφ hfix
  exact ⟨⟨fun z hz => (congrArg (Θ c) (hv.1.1 z hz)).trans ((H.upper c hc _ x'.2.2).trans hx),
    fun z hz => (congrArg (Θ c) (hv.1.2.1 z hz)).trans ((H.upper c hc _ y'.2.2).trans hy),
    fun z hz hr => (hlow _).2 (hv.1.2.2.1 z hz hr), fun z hz hr => (hup _).2 (hv.1.2.2.2 z hz hr)⟩,
    (isHolomorphicDisk_comp_iff (H.intertwines c hc)).2 hv.2⟩

/-- **Discs for moved circles.**  A holomorphic disc for the circles moved by `h` is the image
under `Θ c` of a disc of the path `G c` with the same corners and the same Maslov index, and it is
regular if that disc is. -/
theorem IsMovingFamily.exists_isDisc_of_pushforward (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U)
    (hφ : ⇑h = shift φ fun z => Λ z c) (hfix : ∀ i t, h (D.upper i t) = D.upper i t)
    {A' : Based.AnalyticData (D.pushforward h hh)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hchart : HasDiscCharts A p) (hindex : HasDiscIndex A p) (hindex' : HasDiscIndex A' p)
    {x y : (D.pushforward h hh).Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A' ⟨complexStructurePath _, A'.isPath_complexStructurePath⟩ x y u) :
    ∃ (x' y' : D.Generator) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A (G c) x' y' v ∧ x'.1 = x.1 ∧ y'.1 = y.1 ∧ (∀ z, Θ c (v z) = u z) ∧
      (IsRegularDisc p (G c).1 (lowerTorus D) (upperTorus D) x'.1 y'.1 v →
        IsRegularDisc (d := D.d) p (complexStructurePath (SymmetricProductSpace D.Surface D.d))
          (lowerTorus (D.pushforward h hh)) (upperTorus (D.pushforward h hh)) x.1 y.1 u) ∧
      ∀ μ, HasMaslovIndex SymmetricProductSpace.mk (range ∘ (D.pushforward h hh).lower)
          (range ∘ (D.pushforward h hh).upper) x.1 y.1 u μ →
        HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          x'.1 y'.1 v μ := by
  obtain ⟨hlow, hup⟩ := H.apply_mem_torus (hh := hh) hc hφ hfix
  have hgen : ∀ x : (D.pushforward h hh).Generator, ∃ x' : D.Generator, x'.1 = x.1 ∧
      Θ c x'.1 = x.1 := fun x => by
    obtain ⟨s, hs⟩ := (Θ c).surjective x.1
    have h1 := (hlow s).1 (hs ▸ x.2.1)
    have h2 := (hup s).1 (hs ▸ x.2.2)
    have h3 := H.upper c hc s h2
    exact ⟨⟨s, h1, h2⟩, h3.symm.trans hs, hs⟩
  obtain ⟨x', hx, hx'⟩ := hgen x
  obtain ⟨y', hy, hy'⟩ := hgen y
  obtain ⟨v, hv⟩ : ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      ((Θ c).toHomeomorph : C(_, _)).comp v = u := ⟨(compEquiv (Θ c)).symm u,
    (compEquiv (Θ c)).apply_symm_apply u⟩
  have hval : ∀ z, Θ c (v z) = u z := fun z => DFunLike.congr_fun hv z
  have hvW : IsWhitneyDisk (lowerTorus D) (upperTorus D) x'.1 y'.1 v :=
    ⟨fun z hz => (Θ c).injective ((hval z).trans ((hu.1.1 z hz).trans hx'.symm)),
      fun z hz => (Θ c).injective ((hval z).trans ((hu.1.2.1 z hz).trans hy'.symm)),
      fun z hz hr => (hlow _).1 (hval z ▸ hu.1.2.2.1 z hz hr),
      fun z hz hr => (hup _).1 (hval z ▸ hu.1.2.2.2 z hz hr)⟩
  have hvd : IsDisc A (G c) x' y' v :=
    ⟨hvW, (isHolomorphicDisk_comp_iff (H.intertwines c hc)).1 (hv ▸ hu.2)⟩
  refine ⟨x', y', v, hvd, hx, hy, hval, fun hreg => ?_, fun μ hμ => ?_⟩
  · have h1 := hreg.comp_diffeomorph (H.intertwines c hc) hlow hup
    rwa [hx', hy', hv] at h1
  · obtain ⟨Φ, Φi, V, W, ρ, R, hΦ, ξ, hξ⟩ := hchart (G c) x' y' v hvd
    obtain ⟨ν, hν, -⟩ := Based.TR.existsUnique_isMaslovIndex
      (Quot.mk _ ⟨v, hvW⟩ : WhitneyClass (lowerTorus D) (upperTorus D) x'.1 y'.1)
    have h1 := (hindex (G c) x' y' v hvd Φ Φi V W ρ R hΦ ξ hξ).2 ν hν
    have hΦ' := hΦ.comp_diffeomorph (Ψ := Θ c) hlow hup
    rw [hx', hy'] at hΦ'
    have h2 := (hindex' _ x y u hu _ _ _ _ ρ R hΦ' ξ ⟨hξ.1, fun q hq => by
      rw [← hv]
      exact (MaslovTransport.diskExtension_comp _ v _).trans (congrArg (Θ c) (hξ.2 q hq))⟩).2 μ
        ⟨u, hu.1, rfl, hμ⟩
    have ha : (chartLead (Θ c ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => complexStructurePath _) =
        chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (G c).1 :=
      funext fun _ => funext fun _ => chartA_comp_diffeomorph (H.intertwines c hc) Φ _
    have hb : (chartZero (Θ c ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => complexStructurePath _) =
        chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (G c).1 :=
      funext fun _ => funext fun _ => chartB_comp_diffeomorph (H.intertwines c hc) Φ _
    have h3 : linearisation (Θ c ∘ Φ) (complexStructurePath _) ξ = linearisation Φ (G c).1 ξ := by
      rw [linearisation, linearisation, ha, hb]
    rw [h3, h1] at h2
    exact hasMaslovIndex_of_isMaslovIndex hvW (h2 ▸ hν)

end FloerAnalysis.GenericCurves

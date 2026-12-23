/-
Diffeomorphic diagrams with numbered pairs have equivalent minus complexes, given the persistence
of the differential at nearby parameters.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.NearbyPullbacks
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DeformedProduct
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.LINK.Pushforward

/-!
# The minus complex of numbered diagrams under diffeomorphisms

An orientation preserving diffeomorphism of diagrams with numbered pairs of basepoints gives a
deformation of the complex structure with ends biholomorphic to the two diagrams.  If the paths
pulled back from nearby parameters to a good path have its minus differential, the good paths at
nearby parameters give equivalent complexes, hence those at all parameters do, as the line is
connected, and the biholomorphisms carry the equivalence to the two diagrams (Ozsváth and Szabó,
Holomorphic disks, p.50; Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_deformedAt`: along a deformation.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_of_areDiffeomorphic`: diffeomorphic
  numbered diagrams.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- At the parameters near a given one the paths pulled back to a good path eventually have its
minus differential. -/
def HasPersistence (P : LinkPointed k) {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] (F : Beltrami.Deformation P.D.Surface S') (A₀ : AnalyticData P.D) : Prop :=
  ∀ (t₀ : ℝ) (J₀ : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ)
      (SymmetricProductSpace (F.At t₀) P.D.d)),
    IsGood (P.deformedAt F t₀) (F.dataAt A₀ t₀) J₀ →
    ∀ (τ : ℝ → ℝ)
      (Φ : ∀ a, SymmetricProductSpace (F.At t₀) P.D.d ≃ₘ^∞⟮𝓘(ℝ, Fin P.D.d → ℂ),
        𝓘(ℝ, Fin P.D.d → ℂ)⟯ SymmetricProductSpace (F.At (τ a)) P.D.d)
      (W : Set (SymmetricProductSpace (F.At t₀) P.D.d)),
      W ⊆ (F.dataAt A₀ t₀).nearDiagonal →
      (∀ a, ∀ p : Fin P.D.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
        Φ a (SymmetricProductSpace.mk p) =
          SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k)) →
      IsTrivialisedFamily (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ
        (F.dataAt A₀ t₀).metric (fun a => (F.dataAt A₀ (τ a)).metric) univ t₀ W →
      ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
        (P.deformedAt F t₀).differential q.2 = (P.deformedAt F t₀).differential J₀

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  (F : Beltrami.Deformation P.D.Surface S')

/-- The numbered diagrams of a deformation are diffeomorphic to the first one. -/
theorem areDiffeomorphic_deformedAt (t : ℝ) : P.AreDiffeomorphic (P.deformedAt F t) :=
  ⟨(F.toBase t).symm, ⟨F.isOrientationPreservingOn_fromBase t, rfl, rfl, (range_comp _ _).symm⟩,
    fun _ => ⟨rfl, rfl⟩⟩

variable (hrefl : ∀ R : LinkPointed k, R.IsValid comp → P.AreDiffeomorphic R →
  AreEquivalentForGoodPaths comp IsGood R R)
include hrefl

/-- **Along a deformation.**  The diagrams at any two parameters of a deformation have equivalent
minus complexes for good paths, when the differential persists at nearby parameters. -/
theorem areEquivalentForGoodPaths_deformedAt (hP : P.IsValid comp) (A₀ : AnalyticData P.D)
    (hper : P.HasPersistence F A₀) (t t' : ℝ) :
    AreEquivalentForGoodPaths comp IsGood (P.deformedAt F t) (P.deformedAt F t') := by
  have hv : ∀ s, (P.deformedAt F s).IsValid comp := fun s => isValid_pushforward _ _ hP
  have hself : ∀ s, AreEquivalentForGoodPaths comp IsGood (P.deformedAt F s) (P.deformedAt F s) :=
    fun s => hrefl _ (hv s) (areDiffeomorphic_deformedAt F s)
  have hgood : ∀ s, ∃ J, IsGood (P.deformedAt F s) (F.dataAt A₀ s) J := fun s =>
    let g := holdsForGenericPath_isGood (P.deformedAt F s) (F.dataAt A₀ s)
    let ⟨J, hJ⟩ := Grid.exists_of_holdsForGenericPath (F.dataAt A₀ s).toNearlySymmetricData g
    ⟨J, hJ⟩
  have hlocal : ∀ t₀ J₀, IsGood (P.deformedAt F t₀) (F.dataAt A₀ t₀) J₀ →
      ∀ᶠ s in 𝓝 t₀, ∃ J, IsGood (P.deformedAt F s) (F.dataAt A₀ s) J ∧
        AreRelativelyEquivalent comp (P.deformedAt F t₀) J₀ (P.deformedAt F s) J := by
    intro t₀ J₀ hJ₀
    obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsmooth⟩ :=
      F.exists_product_family (d := P.D.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
        (F.dataAt A₀ t₀).diagonal_subset
    have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
    have hcount := hper t₀ J₀ hJ₀ τ Φ W hWV hid
      (F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsmooth)
    filter_upwards [eventually_exists_areRelativelyEquivalent (comp := comp) P F A₀ hW hWV hτ₀ hid
      hcont hbase h₀ hsmooth hJ₀.1 (fun s => IsGood (P.deformedAt F s) (F.dataAt A₀ s))
      (fun s => holdsForGenericPath_isGood _ _) (hself t₀ _ _ _ _ hJ₀ hJ₀)
      ((Filter.eventually_inf_principal.1 hcount).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩),
      Metric.ball_mem_nhds t₀ hε] with a ha hab
    rw [hτ a hab] at ha
    obtain ⟨J, -, hJ, he⟩ := ha
    exact ⟨J, hJ, he⟩
  let R : ℝ → ℝ → Prop := fun s s' =>
    AreEquivalentForGoodPaths comp IsGood (P.deformedAt F s) (P.deformedAt F s')
  have htrans : ∀ {s s' s''}, R s s' → R s' s'' → R s s'' := fun {s s' s''} h h' =>
    h.trans h' ⟨_, hgood s'⟩ (hv s')
  have hnear : ∀ s, ∀ᶠ s' in 𝓝 s, R s s' := fun s => by
    obtain ⟨L, hL⟩ := hgood s
    filter_upwards [hlocal s L hL] with s' ⟨L', hL', he⟩ A A' J J' hJ hJ'
    exact ((hself s A _ J L hJ hL).trans he (hv s).gradings).trans
      (hself s' _ A' L' J' hL' hJ') (hv s').gradings
  have huniv : {s | R t s} = univ := IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨t, hself t⟩
  · exact (show t' ∈ {s | R t s} from huniv ▸ mem_univ t')
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [hnear s] with s' hs' h
    exact hs (htrans h hs'.symm)
  · exact isOpen_iff_mem_nhds.2 fun s hs => (hnear s).mono fun s' => htrans hs

omit [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- **Diffeomorphic numbered diagrams have equivalent minus complexes** for all data and good
paths, when the differential persists along the deformations of the first. -/
theorem areEquivalentForGoodPaths_of_areDiffeomorphic {Q : LinkPointed k} (hP : P.IsValid comp)
    (hQ : Q.IsValid comp)
    (hper : ∀ (F : Beltrami.Deformation P.D.Surface Q.D.Surface) (A₀ : AnalyticData P.D),
      P.HasPersistence F A₀)
    (h : P.AreDiffeomorphic Q) : AreEquivalentForGoodPaths comp IsGood P Q := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData P.D
  set F := Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, -⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, -⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hv : ∀ s, (P.deformedAt F s).IsValid comp := fun s => isValid_pushforward _ _ hP
  have hgood : ∀ s, ∃ A J, IsGood (P.deformedAt F s) A J := fun s =>
    let g := holdsForGenericPath_isGood (P.deformedAt F s) (F.dataAt A₀ s)
    let ⟨J, hJ⟩ := Grid.exists_of_holdsForGenericPath (F.dataAt A₀ s).toNearlySymmetricData g
    ⟨_, J, hJ⟩
  have hbase : ∀ s p, F.toBase s ((F.toBase s).symm p) = p := fun s => (F.toBase s).apply_symm_apply
  have hrP := hrefl P hP
    ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) P.D.Surface ∞, ⟨fun x _ => by simp [ContinuousLinearMap.det, LinearMap.det_id], rfl, rfl, image_id _⟩,
      fun _ => ⟨rfl, rfl⟩⟩
  have h₀ : AreEquivalentForGoodPaths comp IsGood (P.deformedAt F 0) P :=
    areEquivalentForGoodPaths_of_biholomorphism (hrefl _ (hv 0) (areDiffeomorphic_deformedAt F 0))
      hrP σ₀ hl₀ hu₀ (fun i => ((hσ₀ _).trans (hbase 0 _)).symm)
      (fun i => ((hσ₀ _).trans (hbase 0 _)).symm) hP
  have h₁ : AreEquivalentForGoodPaths comp IsGood (P.deformedAt F 1) Q :=
    areEquivalentForGoodPaths_of_biholomorphism (hrefl _ (hv 1) (areDiffeomorphic_deformedAt F 1))
      (hrefl Q hQ ⟨e, he, hm⟩) σ₁ hl₁ hu₁
      (fun i => ((hσ₁ _).trans ((congrArg e (hbase 1 _)).trans (hm i).1)).symm)
      (fun i => ((hσ₁ _).trans ((congrArg e (hbase 1 _)).trans (hm i).2)).symm) hQ
  exact (h₀.symm.trans (areEquivalentForGoodPaths_deformedAt F hrefl hP A₀ (hper F A₀) 0 1)
    (hgood 0) (hv 0)).trans h₁ (hgood 1) (hv 1)

end FloerAnalysis.Link.LinkPointed

end

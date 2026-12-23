/-
Surgery presentations that see given balls in given charts.
-/
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ChartReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGluing

/-!
# A surgery presentation that sees given balls

A closed connected oriented three-manifold is surgery on a link whose new cores and point at
infinity avoid a given graph.  Pushing them out of balls in which the graph is star-shaped and
carrying the balls by the disc theorem gives a presentation in which given charts of the balls are
seen in given charts of the sphere.  Colours play no part.

## Main results

* `DGGPR.SphereSum.exists_surgery_charts`: normalising given surgery data.
* `DGGPR.SphereSum.exists_surgery_avoiding`: surgery data off a graph exist.
-/

noncomputable section

open Set Function Topology Filter Metric
open Canon
open Canon.Link (tubeCover onSolidTorus onSolidTorus_tubeCover)
open Canon.Link.IsOpenTubeFamily (sphereTube)
open scoped Real Manifold ContDiff

open private exists_isIsotopicToIdIn_off_closedBalls eventually_ball_subset
  eventually_disjoint_balls exists_squeeze_ball exists_gluing_charts
  from Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ChartReading

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : ClosedOrientedManifold 3}

/-- **Surgery data that see given balls in given charts.**  If the new cores and the point at
infinity of a surgery avoid a closed set that is star-shaped in disjoint balls about points of it,
the manifold is surgery on a link that misses given disjoint balls of the sphere, which are
carried onto those balls as their charts say; the new cores still avoid the set, and so does the
point at infinity unless it lies in one of the balls. -/
theorem exists_surgery_charts {F : Set X.carrier} (hF : IsClosed F)
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → X.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X.carrier}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
    (hcore : ∀ i t, σ i (t, 0) ∉ F) (hpole₀ : ψ SphereThree.northPole ∉ F)
    {l : ℕ} {φ : Fin l → E3 → X.carrier}
    (hφ : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ j) ∧ Injective (φ j) ∧
      IsOrientationPreserving (standardOrientation 3) X.orientation (φ j))
    (hφ0 : ∀ j, φ j 0 ∈ F)
    (hstar : ∀ j, ∀ v ∈ closedBall (0 : E3) 4, φ j v ∈ F →
      ∀ s ∈ Icc (0 : ℝ) 1, φ j (s • v) ∈ F)
    (hφd : Pairwise (Disjoint on fun j => φ j '' closedBall 0 4))
    {k : Fin l → E3 → SphereThree} (hk : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (k j) ∧
      Injective (k j) ∧
      IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) (k j))
    (hkd : Pairwise (Disjoint on fun j => k j '' closedBall 0 4)) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ F) ∧
      (∀ j, ∀ v ∈ closedBall (0 : E3) 4, k j v ∉ L.toLink.sphereImage ∧ ψ (k j v) = φ j v) ∧
      ((∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4) →
        ψ SphereThree.northPole ∉ F) := by
  -- cores and pole are pushed out of the balls
  set K := (⋃ i, range fun t => σ i (t, 0)) ∪ {ψ SphereThree.northPole}
  have hσc : ∀ i, Continuous fun t => σ i (t, 0) := fun i =>
    (continuous_iff_continuousAt.2 fun q =>
      (hg.solid_localDiffeomorph i q).contMDiffAt.continuousAt).comp
      (continuous_id.prodMk continuous_const)
  have hσp : ∀ i, Periodic (fun t => σ i (t, 0)) 1 := fun i t => hg.solid_periodic i t 0
  have hK : IsClosed K := IsClosed.union (isClosed_iUnion_of_finite fun i => by
    rw [← (hσp i).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hσc i)).isClosed) isClosed_singleton
  have hKg : Disjoint F K := disjoint_right.2 fun x hx hxg => by
    rcases hx with hx | rfl
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact hcore i t hxg
    · exact hpole₀ hxg
  obtain ⟨D, hD, hDK⟩ := exists_isIsotopicToIdIn_off_closedBalls
    (fun j => (hφ j).1) (fun j => (hφ j).2.1)
    hF hK hKg hφ0 hφd
    fun j x hx hx4 => hstar j x (mem_closedBall_zero_iff.2 hx4) hx
  obtain ⟨D, rfl⟩ := hD.exists_diffeomorph
  have hDg : ∀ x, D x ∈ F → x ∈ F := fun x hx => by
    have h := D.injective (hD.apply_of_notMem (x := D x) fun h => h hx)
    rwa [← h]
  have hg₂ := hg.postcomp_diffeomorph D hD.isCompactlyIsotopicToId.isOrientationPreserving
  have hpole : D (ψ SphereThree.northPole) ∉ F := fun h => hpole₀ (hDg _ h)
  have hcore₂ : ∀ i t, D (σ i (t, 0)) ∉ F := fun i t h => hcore i t (hDg _ h)
  -- the balls pulled back to the sphere
  set ψ₂ := D ∘ ψ
  set σ₂ := fun i => D ∘ σ i
  set K₂ := (⋃ i, range fun t => σ₂ i (t, 0)) ∪ {ψ₂ SphereThree.northPole}
  have hK₂ : K₂ = D '' K := by
    simp only [K, K₂, image_union, image_iUnion, image_singleton, ← range_comp]
    rfl
  have hφc : ∀ j, Continuous (φ j) := fun j => (hφ j).1.contMDiff.continuous
  have hkc : ∀ j, Continuous (k j) := fun j => (hk j).1.contMDiff.continuous
  obtain ⟨P, hPc, hPk, hPN⟩ : ∃ P : Set SphereThree, IsClosed P ∧
      (∀ j, Disjoint P (k j '' closedBall 0 4)) ∧
      ((∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4) → SphereThree.northPole ∈ P) := by
    by_cases h : ∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4
    · exact ⟨{SphereThree.northPole}, isClosed_singleton,
        fun j => disjoint_singleton_left.2 (h j), fun _ => rfl⟩
    · exact ⟨∅, isClosed_empty, fun _ => empty_disjoint _, fun h' => absurd h' h⟩
  have he₁ : ∀ᶠ R in 𝓝[>] (4 : ℝ), 4 < R := self_mem_nhdsWithin
  obtain ⟨R₀, hR₀, ⟨hdφ, hKφ⟩, hdk, hPR⟩ := (he₁.and ((eventually_disjoint_balls hφc hφd
    (K := K₂) (hK₂ ▸ D.toHomeomorph.isClosed_image.2 hK) fun j => hK₂ ▸ hDK j).and
      (eventually_disjoint_balls hkc hkd hPc hPk))).exists
  set R := (4 + R₀) / 2
  have hRR : closedBall (0 : E3) R ⊆ ball 0 R₀ := closedBall_subset_ball (by
    simp only [R]; linarith)
  obtain ⟨ρ, hρi, hρm, hρ, hρc⟩ := exists_squeeze_ball (show (4 : ℝ) < R by
    simp only [R]; linarith)
  have hρR : ∀ v, ρ v ∈ ball (0 : E3) R₀ := fun v => hRR (ball_subset_closedBall (hρm v))
  -- the inverse of the gluing on the balls
  obtain ⟨τa, σa, hτa, hga, hla, -⟩ := hg₂.exists_oriented_avoiding hτ isClosed_empty
    (empty_disjoint _)
  have gF := hga.isFramedSurgeryGluing hla
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  obtain ⟨f, hf, -⟩ := gF.exists_rightInverse
  have hcore : (⋃ i, coreCircle (sphereTube τa i)) = L.toLink.sphereImage := by
    ext q
    simp [coreCircle, hga.tubes.mem_sphereImage_iff]
  have hV : ∀ j, ∀ v ∈ ball (0 : E3) R₀,
      φ j v ∈ (⋃ i, coreCircle (onSolidTorus (σa i)))ᶜ := fun j v hv hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    obtain ⟨⟨t, w⟩, e⟩ := Link.surjective_tubeCover ((z, 0) : Circle × ℂ)
    obtain rfl : w = 0 := congrArg Prod.snd e
    have hz' : σa i (t, 0) = φ j v :=
      (onSolidTorus_tubeCover (hga.solid_periodic i) (t, 0)).symm.trans
        ((congrArg (onSolidTorus (σa i)) e).trans hz)
    rcases hg₂.cover (σa i (t, 0)) with ⟨q, hq, e'⟩ | ⟨i', t', e'⟩
    · exact hga.core_notMem i t ⟨q, hq, e'⟩
    · exact disjoint_left.1 (hKφ j) (.inl (mem_iUnion.2 ⟨i', t', e'⟩)) ⟨v, hv, hz'.symm⟩
  have hfφ : ∀ j, ∀ v ∈ ball (0 : E3) R₀,
      f (φ j v) ∉ L.toLink.sphereImage ∧ ψ₂ (f (φ j v)) = φ j v := fun j v hv =>
    ⟨hcore ▸ (hf _ (hV j v hv)).1, (hf _ (hV j v hv)).2.1⟩
  set a : Fin l → E3 → SphereThree := fun j v => f (φ j (ρ v))
  set b : Fin l → E3 → SphereThree := fun j v => k j (ρ v)
  have ha : ∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (a j) v ∧ Injective (a j) ∧
      PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (a j) v :=
    fun j v => by
    obtain ⟨-, -, hfl, hfo⟩ := hf _ (hV j _ (hρR v))
    have hφl := (hφ j).1 (ρ v)
    have hc := (hρ v).1.comp (hg := hφl)
    refine ⟨hc.comp (hg := hfl), fun x y e => hρi ((hφ j).2.1 ?_), ?_⟩
    · rw [← (hfφ j _ (hρR x)).2, ← (hfφ j _ (hρR y)).2]
      exact congrArg ψ₂ e
    · exact PreservesOrientationAt.comp hfo (PreservesOrientationAt.comp ((hφ j).2.2 _)
        (hρ v).2 (hφl.mdifferentiableAt (by simp))
        ((hρ v).1.mdifferentiableAt (by simp))) (hfl.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))
  have hb : ∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j) v ∧ Injective (b j) ∧
      PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (b j) v :=
    fun j v => ⟨(hρ v).1.comp (hg := (hk j).1 _), (hk j).2.1.comp hρi,
      PreservesOrientationAt.comp ((hk j).2.2 _) (hρ v).2 (((hk j).1 _).mdifferentiableAt (by simp))
        ((hρ v).1.mdifferentiableAt (by simp))⟩
  -- the closed balls in the sphere, and a ball about the pole
  have hCR : ∀ j, IsCompact ((f ∘ φ j) '' closedBall 0 R) := fun j =>
    (isCompact_closedBall (0 : E3) R).image_of_continuousOn fun v hv =>
      (((hf _ (hV j v (hRR hv))).2.2.1.contMDiffAt.continuousAt).comp
        (hφc j).continuousAt).continuousWithinAt
  set A := (⋃ j, (f ∘ φ j) '' closedBall 0 R) ∪ ⋃ j, k j '' closedBall 0 R with hA
  have hAc : IsClosed A := (isClosed_iUnion_of_finite fun j => (hCR j).isClosed).union
    (isClosed_iUnion_of_finite fun j => ((isCompact_closedBall 0 R).image (hkc j)).isClosed)
  have hfA : ∀ j v, a j v ∈ A := fun j v =>
    .inl (mem_iUnion.2 ⟨j, ρ v, ball_subset_closedBall (hρm v), rfl⟩)
  have hbA : ∀ j v, b j v ∈ A := fun j v =>
    .inr (mem_iUnion.2 ⟨j, ρ v, ball_subset_closedBall (hρm v), rfl⟩)
  have had : Pairwise (Disjoint on fun j => a j '' ball 0 2) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    refine disjoint_left.1 (hdφ hij) ⟨_, hρR x, rfl⟩ ⟨_, hρR y, ?_⟩
    rw [← (hfφ j _ (hρR y)).2, ← (hfφ i _ (hρR x)).2]
    exact congrArg ψ₂ e
  have hbd : Pairwise (Disjoint on fun j => b j '' ball 0 2) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    exact disjoint_left.1 (hdk hij) ⟨_, hρR x, rfl⟩ ⟨_, hρR y, e⟩
  set C₀ := ⋃ j, (f ∘ φ j) '' closedBall 0 R
  have hC₀ : IsClosed C₀ := isClosed_iUnion_of_finite fun j => (hCR j).isClosed
  have hC₀L : Disjoint C₀ L.toLink.sphereImage := disjoint_left.2 fun x hx => by
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hx
    exact (hfφ j v (hRR hv)).1
  have aC₀ : ∀ j v, a j v ∈ C₀ := fun j v =>
    mem_iUnion.2 ⟨j, ρ v, ball_subset_closedBall (hρm v), rfl⟩
  have key : ∀ {m : ℕ} (a' b' : Fin m → E3 → SphereThree),
      (∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (a' j) v ∧ Injective (a' j) ∧
        PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (a' j) v) →
      (∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b' j) v ∧ Injective (b' j) ∧
        PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (b' j) v) →
      Pairwise (Disjoint on fun j => a' j '' ball 0 2) →
      Pairwise (Disjoint on fun j => b' j '' ball 0 2) →
      ∀ C : Set SphereThree, IsClosed C → Disjoint C L.toLink.sphereImage →
      (∀ j, a' j '' ball 0 1 ⊆ C) → (∃ j, SphereThree.northPole ∈ b' j '' ball 0 1) →
      ∃ (L' : SpatialFramedLink) (τ' : Fin L'.numComponents → ℝ × ℂ → E3)
        (ψ' : SphereThree → X.carrier)
        (σ' : Fin L'.numComponents → ℝ × ℂ → X.carrier),
        L'.toLink.HasTubeFramings τ' L'.framingNumber ∧
        L'.toLink.IsSurgeryGluing X.orientation τ' ψ' σ' ∧
        (∀ i t, σ' i (t, 0) ∉ F) ∧
        ∀ j, ∀ v ∈ ball (0 : E3) 1, b' j v ∉ L'.toLink.sphereImage ∧
          ψ' (b' j v) = ψ₂ (a' j v) := by
    intro m a' b' ha' hb' had' hbd' C hC hCL haC hN
    obtain ⟨τb, σb, hτb, hgb, hlb, hTC⟩ := hga.exists_oriented_avoiding hτa hC hCL
    obtain ⟨L', hn, τ', ψ', hτ', hg', hv'⟩ := exists_gluing_charts
      (hgb.isFramedSurgeryGluing hlb) ha' hb' had' hbd'
      (fun i j => (hTC i).mono_right (haC j)) hN
    have hσ : ∀ i t, (onSolidTorus (σb (Fin.cast hn i)) ∘ tubeCover) (t, 0) =
        σb (Fin.cast hn i) (t, 0) := fun i t =>
      onSolidTorus_tubeCover (hgb.solid_periodic _) (t, 0)
    refine ⟨L', τ', ψ', _, hτ', hg', fun i t h => ?_, hv'⟩
    rw [hσ i t] at h
    rcases hg₂.cover (σb (Fin.cast hn i) (t, 0)) with ⟨q, hq, e⟩ | ⟨j, u, e⟩
    · exact hgb.core_notMem _ t ⟨q, hq, e⟩
    · exact hcore₂ j u (by rw [show D (σ j (u, 0)) = σb (Fin.cast hn i) (t, 0) from e]; exact h)
  have hball : ∀ j, ∀ v ∈ closedBall (0 : E3) 4, ∃ w ∈ ball (0 : E3) 1,
      b j w = k j v ∧ ψ₂ (a j w) = φ j v := fun j v hv => by
    obtain ⟨w, hw, rfl⟩ := hρc hv
    exact ⟨w, hw, rfl, (hfφ j _ (hρR w)).2⟩
  by_cases hN : ∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4
  · have hNA : SphereThree.northPole ∉ A := fun h => by
      rcases h with h | h <;> obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
      · exact disjoint_left.1 (hKφ j) (.inr rfl) ⟨v, hRR hv,
          ((hfφ j v (hRR hv)).2.symm.trans (congrArg ψ₂ e))⟩
      · exact disjoint_left.1 (hPR j) (hPN hN) ⟨v, hRR hv, e⟩
    have hW : IsOpen (turnChart ⁻¹' (A ∪ L.toLink.sphereImage)ᶜ) :=
      (hAc.union L.toLink.isClosed_sphereImage).isOpen_compl.preimage
        isLocalDiffeomorph_turnChart.contMDiff.continuous
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW 0 (by
      simpa [turnChart_zero, hNA] using L.toLink.northPole_notMem_sphereImage)
    set c : E3 → SphereThree :=
      fun v => turnChart (OpenPartialHomeomorph.univBall (0 : E3) (δ / 2) v)
    have hcm : ∀ v, OpenPartialHomeomorph.univBall (0 : E3) (δ / 2) v ∈ ball (0 : E3) (δ / 2) :=
      fun v => by
      have h := (OpenPartialHomeomorph.univBall (0 : E3) (δ / 2)).map_source (x := v) (by
        rw [OpenPartialHomeomorph.univBall_source]; trivial)
      rwa [OpenPartialHomeomorph.univBall_target _ (half_pos hδ)] at h
    have hcA : ∀ v, c v ∉ A := fun v h =>
      hδW (ball_subset_ball (by linarith) (hcm v)) (.inl h)
    have hc : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c v ∧ Injective c ∧
        PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) c v :=
      fun v => ⟨(isLocalDiffeomorphAt_univBall (half_pos hδ) v).comp
          (hg := isLocalDiffeomorph_turnChart _),
        fun x y e => (OpenPartialHomeomorph.univBall (0 : E3) (δ / 2)).injOn
          (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
          (by rw [OpenPartialHomeomorph.univBall_source]; trivial) (turnChart_injective e),
        PreservesOrientationAt.comp (g := turnChart)
          (f := OpenPartialHomeomorph.univBall (0 : E3) (δ / 2))
          (isOrientationPreserving_turnChart _) (isOrientationPreserving_univBall (half_pos hδ) v)
          ((isLocalDiffeomorph_turnChart _).mdifferentiableAt (by simp))
          ((isLocalDiffeomorphAt_univBall (half_pos hδ) v).mdifferentiableAt (by simp))⟩
    have hpair : ∀ e : Fin l → E3 → SphereThree, (∀ j v, e j v ∈ A) →
        Pairwise (Disjoint on fun j => e j '' ball 0 2) →
        Pairwise (Disjoint on fun j =>
          (Fin.snoc e c : Fin (l + 1) → E3 → SphereThree) j '' ball 0 2) :=
      fun e he hd i j hij => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · exact absurd rfl hij
      · simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
        refine disjoint_left.2 ?_
        rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
        exact hcA x ((show e _ y = c x from h) ▸ he _ y)
      · simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
        refine disjoint_right.2 ?_
        rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
        exact hcA x ((show e _ y = c x from h) ▸ he _ y)
      · simpa only [Function.onFun, Fin.snoc_castSucc] using
          hd fun h => hij (congrArg Fin.castSucc h)
    set C := C₀ ∪ turnChart '' closedBall 0 (δ / 2)
    have hc0 : c 0 = SphereThree.northPole := by
      simp [c, OpenPartialHomeomorph.univBall_apply_zero, turnChart_zero]
    obtain ⟨L', τ', ψ', σ', hτ', hg', hgr, hv⟩ := key (Fin.snoc a c) (Fin.snoc b c)
      (fun j v => by
        induction j using Fin.lastCases
        · simpa using hc v
        · simpa using ha _ v)
      (fun j v => by
        induction j using Fin.lastCases
        · simpa using hc v
        · simpa using hb _ v)
      (hpair a hfA had) (hpair b hbA hbd) C
      (hC₀.union ((isCompact_closedBall (0 : E3) (δ / 2)).image
        isLocalDiffeomorph_turnChart.contMDiff.continuous).isClosed)
      (disjoint_union_left.2 ⟨hC₀L, disjoint_left.2 fun x hx hm => by
        obtain ⟨v, hv, rfl⟩ := hx
        exact hδW (closedBall_subset_ball (by linarith) hv) (.inr hm)⟩)
      (fun j => by
        induction j using Fin.lastCases
        · rintro _ ⟨v, -, rfl⟩
          simp only [Fin.snoc_last]
          exact .inr ⟨_, ball_subset_closedBall (hcm v), rfl⟩
        · rintro _ ⟨v, -, rfl⟩
          simp only [Fin.snoc_castSucc]
          exact .inl (aC₀ _ v))
      ⟨Fin.last l, 0, mem_ball_self one_pos, by simpa using hc0⟩
    refine ⟨L', τ', ψ', σ', hτ', hg', hgr, fun j v hv4 => ?_, fun _ => ?_⟩
    · obtain ⟨w, hw, hbw, haw⟩ := hball j v hv4
      have h := hv j.castSucc w hw
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hbw, haw] at h
      exact h
    · have h := (hv (Fin.last l) 0 (mem_ball_self one_pos)).2
      rw [Fin.snoc_last, Fin.snoc_last, hc0] at h
      rw [h]
      exact hpole
  · obtain ⟨L', τ', ψ', σ', hτ', hg', hgr, hv⟩ := key a b ha hb had hbd C₀ hC₀ hC₀L
      (fun j => image_subset_iff.2 fun v _ => aC₀ j v) (by
        obtain ⟨j, hj⟩ := not_forall.1 hN
        obtain ⟨v, hv, e⟩ := not_not.1 hj
        obtain ⟨w, hw, hbw, -⟩ := hball j v hv
        exact ⟨j, w, hw, hbw.trans e⟩)
    refine ⟨L', τ', ψ', σ', hτ', hg', hgr, fun j v hv4 => ?_, fun h => absurd h hN⟩
    obtain ⟨w, hw, hbw, haw⟩ := hball j v hv4
    obtain ⟨h1, h2⟩ := hv j w hw
    exact ⟨hbw ▸ h1, by rw [← hbw, h2, haw]⟩

section Graph

universe w z

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type z}

/-- A connected manifold is surgery on a link with new cores and point at infinity off a given
graph. -/
theorem exists_surgery_avoiding [ConnectedSpace X.carrier]
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ T.1.image) ∧ ψ SphereThree.northPole ∉ T.1.image := by
  obtain ⟨N, hN, hMN⟩ := exists_isSurgeryEquivalent_orientedSphereThree X
  obtain ⟨φ₀, hφ₀⟩ := hMN.exists_diffeomorph
  obtain ⟨K, τ, ψ₀, σ₀, g₀, -⟩ :=
    hN.exists_isSurgeryGluing_avoiding (m := 0) (c := Fin.elim0) fun j => j.elim0
  have g₁ := g₀.postcomp_diffeomorph φ₀.symm hφ₀.symm_diffeomorph
  let L : SpatialFramedLink := ⟨K, Link.normalField τ 1, g₀.tubes.isFraming_normalField⟩
  have hτ : L.toLink.HasTubeFramings τ L.framingNumber := by
    have hf : K.HasTubeFramings τ fun i =>
        linkingNumber (g₀.tubes.areDisjointLoops_longitude i i).symm :=
      ⟨g₀.tubes, fun i => ⟨(g₀.tubes.areDisjointLoops_longitude i i).symm, rfl⟩⟩
    exact (funext hf.framingNumber_eq).symm ▸ hf
  let k : Fin L.numComponents ⊕ Unit → ℝ → X.carrier :=
    Sum.elim (fun i t => φ₀.symm (σ₀ i (t, 0))) fun _ _ => φ₀.symm (ψ₀ SphereThree.northPole)
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (i | -)
    · exact fun t => ContMDiffAt.comp (g := fun p => φ₀.symm (σ₀ i p)) t
        (g₁.solid_localDiffeomorph i (t, 0)).contMDiffAt
        ((contDiff_id.prodMk contDiff_const).contMDiff t)
    · exact contMDiff_const
  have hclosed : IsClosed (⋃ j, range (k j)) := by
    refine isClosed_iUnion_of_finite fun j => IsCompact.isClosed ?_
    rcases j with i | _
    · exact Periodic.compact_of_continuous (fun t => g₁.solid_periodic i t 0) one_ne_zero
        (hk (.inl i)).continuous
    · simp only [k, Sum.elim_inr, range_const]
      exact isCompact_singleton
  obtain ⟨h, hh, hd⟩ := T.1.exists_isIsotopicToIdIn_disjoint_image hk hclosed subset_rfl
    isOpen_univ (subset_univ _)
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  have hoff : ∀ j t, D.symm (k j t) ∉ T.1.image := fun j t hm =>
    disjoint_left.1 hd ⟨_, hm, D.apply_symm_apply _⟩ (mem_iUnion.2 ⟨j, t, rfl⟩)
  exact ⟨L, τ, _, _, hτ, g₁.postcomp_diffeomorph D.symm
    hh.isCompactlyIsotopicToId.isOrientationPreserving.symm_diffeomorph,
    fun i t => hoff (.inl i) t, hoff (.inr ()) 0⟩

end Graph

end DGGPR.SphereSum

end

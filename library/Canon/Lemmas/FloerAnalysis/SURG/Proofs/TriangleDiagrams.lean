/-
The surface, the frame and the three diagrams of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxSmall
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FrameBands
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleFrameExists
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleLower
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TunnelFrame
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.TrivialFilling

/-!
# The diagrams of the surgery triangle

For a knot in a closed connected oriented three-manifold with a framed tube there is a frame of
the surgery triangle, generic for the auxiliary family and with fingers of the lower circles,
such that for small widths the three
pairs of the quadruple with the lower circles are diagrams of the surgeries with coefficients
`0` and `1` and of the manifold.

## Main results

* `FloerAnalysis.Surgery.IsTriangleCoordinates.complexDiagrams`: with any fillings and frame.
* `FloerAnalysis.Surgery.exists_triangleFrame`: the frame.
* `FloerAnalysis.Surgery.exists_triangleDiagrams`: the diagrams.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open HeegaardFloer (velocity)
open HeegaardFloer.CurveFamily (Crosses)

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {p q r s : ℤ}

omit [CompactSpace X] [T2Space X] [RiemannSurface S] [T2Space M] in
/-- The surface sits continuously in a filling, in the upper piece. -/
theorem SurfaceCollar.continuous_extend (h : SurfaceCollar oY T φ oX C)
    (FF : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ) :
    Continuous (FF.extend ∘ (level C ∘ Φ)) ∧
      ∀ x, (FF.extend ∘ (level C ∘ Φ)) x ∈ FF.upperBody φ := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_,
    fun x => (h.mem_upperBody_iff FF hφ (Φ x) 0).2 le_rfl⟩
  exact ContinuousAt.comp (g := FF.extend) (f := level C ∘ Φ) (x := x)
    (FF.isLocalDiffeomorphAt_extend (h.mem_complement (Φ x, 0))).contMDiffAt.continuousAt
    ((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).continuousAt

/-- **Diagrams from crossing systems.**  Lower circles with discs of the exterior and a system
that crosses them, does not separate and bounds discs of the upper piece of a filling give a
diagram of that filling with a complex structure, the surface included by the collar. -/
theorem SurfaceCollar.isComplexDiagram [Nonempty S] (h : SurfaceCollar oY T φ oX C)
    (FF : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {α β : Fin (t + 1) → Circle → S}
    (hα : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k))
    (hβ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β k))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hαc : IsPreconnected (⋃ k, range (α k))ᶜ) (hβc : IsPreconnected (⋃ k, range (β k))ᶜ)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α k)))
    (hβD : ∀ k, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ FF.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = (FF.extend ∘ (level C ∘ Φ)) (β k u))
    (hcr : Crosses α β) {w : S} (hw : w ∉ (⋃ k, range (α k)) ∪ ⋃ k, range (β k)) :
    HeegaardFloer.IsComplexHeegaardDiagram oM (t + 1) 1 (FF.lowerBody φ) (FF.upperBody φ)
      (fun i => (FF.extend ∘ (level C ∘ Φ)) ∘ α i) (fun i => (FF.extend ∘ (level C ∘ Φ)) ∘ β i)
      ((FF.extend ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => w) (FF.extend ∘ (level C ∘ Φ)) := by
  have hsymm : ∀ c : Circle → S, Φ.symm ∘ (Φ ∘ c) = c := fun c =>
    funext fun u => Φ.symm_apply_apply _
  have himg : ∀ c : Fin (t + 1) → Circle → S,
      (⋃ k, range (Φ ∘ c k)) = Φ '' ⋃ k, range (c k) := fun c => by
    simp only [image_iUnion, range_comp]
  have hconn : ∀ c : Fin (t + 1) → Circle → S, w ∉ ⋃ k, range (c k) →
      IsPreconnected (⋃ k, range (c k))ᶜ → IsConnected (⋃ k, range (Φ ∘ c k))ᶜ := fun c hwc hc => by
    rw [himg, ← image_compl_eq (f := ⇑Φ) Φ.bijective]
    exact IsConnected.image (⟨⟨w, hwc⟩, hc⟩ : IsConnected _) _ Φ.continuous.continuousOn
  have hdisj : ∀ c : Fin (t + 1) → Circle → S,
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (Φ ∘ c i)) (range (Φ ∘ c j)) := fun c hc i j hij => by
    simpa only [range_comp] using (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hc hij)
  have hd := h.isSmoothDiagram FF hφ hH (a := fun k => Φ ∘ α k) (b := fun k => Φ ∘ β k)
    (fun k => isSmoothEmbedding_symm_comp Φ (hα k))
    (fun k => isSmoothEmbedding_symm_comp Φ (hβ k)) (hdisj α hαd) (hdisj β hβd)
    (hconn α (fun hm => hw (Or.inl hm)) hαc) (hconn β (fun hm => hw (Or.inr hm)) hβc)
    (fun k => by simpa only [← range_comp, comp_assoc] using hαD k)
    (fun k => by
      obtain ⟨D, hD, hDu⟩ := hβD k
      exact ⟨D, D.continuous, hD, hDu⟩)
    (fun i j u v e => exists_axesChart_of_velocity Φ (isSmoothEmbedding_symm_comp Φ (hα i))
      (isSmoothEmbedding_symm_comp Φ (hβ j)) e (by
        rw [hsymm, hsymm]
        exact hcr i j u v (Φ.injective e)))
    (w := Φ w) (by
      rw [himg, himg, ← image_union]
      rintro ⟨w', hw', e⟩
      exact hw (Φ.injective e ▸ hw'))
  have e := hd.isComplexHeegaardDiagram hoS hΦ
  rw [show ((FF.extend ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => w) =
    level (FF.extend ∘ C) ∘ ![Φ w] from funext fun m => by rw [Fin.fin_one_eq_zero m]; rfl]
  exact e

/-- The diagram of `FloerAnalysis.Surgery.SurfaceCollar.isComplexDiagram`, without its bodies and
inclusion. -/
theorem SurfaceCollar.exists_complexDiagram [Nonempty S] (h : SurfaceCollar oY T φ oX C)
    (FF : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {α β : Fin (t + 1) → Circle → S}
    (hα : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k))
    (hβ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β k))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hαc : IsPreconnected (⋃ k, range (α k))ᶜ) (hβc : IsPreconnected (⋃ k, range (β k))ᶜ)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α k)))
    (hβD : ∀ k, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ FF.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = (FF.extend ∘ (level C ∘ Φ)) (β k u))
    (hcr : Crosses α β) {w : S} (hw : w ∉ (⋃ k, range (α k)) ∪ ⋃ k, range (β k)) :
    ∃ (H₁ H₂ : Set M) (ι : S → M), HeegaardFloer.IsComplexHeegaardDiagram oM (t + 1) 1 H₁ H₂
      (fun i => ι ∘ α i) (fun i => ι ∘ β i) (ι ∘ fun _ : Fin 1 => w) ι :=
  ⟨_, _, _, h.isComplexDiagram FF hφ hH hoS hΦ hα hβ hαd hβd hαc hβc hαD hβD hcr hw⟩

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous circle inside the image of an embedded circle that bounds a disc bounds one. -/
theorem exists_upperDisc_of_range {A : Set M} {f g : Circle → M} (hf : Topology.IsEmbedding f)
    (hg : Continuous g) (hfg : range g ⊆ range f)
    (h : ∃ D : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧ range D ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = f u) :
    ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = g u := by
  obtain ⟨D, hD, hDA, hDf⟩ := h
  exact MOV.exists_disc_of_range_eq hf hg hfg ⟨⟨D, hD.continuous⟩, hDA, hDf⟩

variable {a₀ θ₀ R : ℝ} {G : Fin t → ℝ × ℝ → S} {A : ℝ × ℝ → S}

namespace IsTriangleCoordinates

/-- **A system of graphs and a slope circle.**  Graphs in the bands and a circle with the image of
a slope circle do not separate and bound discs of the upper piece of a filling of that slope. -/
theorem upperSystem (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (FF : Filling oY T p q r s M oM) {f : Circle → ℝ} (hf : Continuous f)
    {hgt : Fin t → ℝ → ℝ} (hh : ∀ i, Continuous (hgt i)) (hper : ∀ i, Periodic (hgt i) (2 * π))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hsmall : ∀ i u, |hgt i u| < a) {γ : Circle → S}
    (hγ : Continuous γ) (hγr : (level C ∘ Φ) '' range γ = range (slopeLoop T p q r s f))
    (hfeet : Disjoint (range (slopeLoop T p q r s f)) (⋃ i, φ i '' closedFeet)) :
    IsPreconnected (⋃ k, range (Fin.snoc (α := fun _ => Circle → S)
        (fun i => graphCircle (G i) (hgt i)) γ k))ᶜ ∧
      ∀ k, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ FF.upperBody φ ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
          D z = (FF.extend ∘ (level C ∘ Φ)) (Fin.snoc (α := fun _ => Circle → S)
            (fun i => graphCircle (G i) (hgt i)) γ k u) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  obtain ⟨hιc, hιA⟩ := h.continuous_extend (Φ := Φ) FF hφ
  constructor
  · have hslc : Continuous (slopeLoop T p q r s f) := by
      refine HeegaardFloer.CurveFamily.isQuotientMap_exp.continuous_iff.2 ?_
      simp only [comp_def, slopeLoop_exp FF.det]
      exact contMDiff_slopePoint.continuous.comp
        ((hf.comp Circle.exp.continuous).prodMk continuous_id)
    have hΓT : range (slopeLoop T p q r s f) ⊆ T.boundaryTorus 0 :=
      range_subset_iff.2 (slopeLoop_mem_boundaryTorus T p q r s f)
    have hset : (⋃ k, range (Fin.snoc (α := fun _ => Circle → S)
        (fun i => graphCircle (G i) (hgt i)) γ k)) =
        (⋃ i, range fun u => G i (u, hgt i u)) ∪ range γ := by
      refine (circleSet_snoc _ _).trans ?_
      simp only [range_graphCircle ((H.isBand _).periodic_graph (hper _))]
    rw [hset]
    refine isPreconnected_diff_graphs H.isBand H.band_disjoint ?_ ha1 hper hsmall
      (isPreconnected_diff_strips H.isBand H.band_disjoint ?_ ha ha1
        (H.isPreconnected_compl h hφ hγr (isCompact_range hslc).isClosed hΓT hfeet
          (isConnected_boundaryTorus_diff_range_slopeLoop FF.det hf))) <;>
      intro i x hx hm <;>
    exact H.band_notMem i x hx (hΓT (hγr ▸ mem_image_of_mem _ hm))
  · intro k
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      obtain ⟨D, hD, hDA, -, hDu⟩ := FF.exists_slopeDisc hφ hf
        (hfeet.mono_right (iUnion_mono fun i => image_mono fun x (hx : x ∈ tunnelFeet) =>
          (⟨hx.1, hx.2.le⟩ : x ∈ closedFeet)))
      refine exists_upperDisc_of_range (FF.isEmbedding_extend_slopeLoop hf) (hιc.comp hγ) ?_
        ⟨D, hD, hDA, hDu⟩
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hγr ▸ mem_image_of_mem (level C ∘ Φ) (mem_range_self (f := γ) u)
      exact ⟨v, congrArg FF.extend hv⟩
    | cast i =>
      simp only [Fin.snoc_castSucc]
      obtain ⟨D, hD, hDA, -, hDu⟩ := FF.exists_sideDisc hφ i (c := 0) (by simp)
      have hinc : Topology.IsEmbedding fun u : Circle =>
          (⟨(u : ℂ), MOV.circle_mem_closedBall u⟩ : closedBall (0 : ℂ) 1) :=
        Topology.IsEmbedding.subtypeVal.codRestrict _ fun u => MOV.circle_mem_closedBall u
      have hf' : Topology.IsEmbedding fun u => FF.extend (φ i (sidePoint 0 u)) := by
        convert hD.comp hinc using 1
        funext u
        exact (hDu _ u rfl).symm
      have hg : IsBand (G i) := H.isBand i
      refine exists_disc_graphCircle (ι := FF.extend ∘ (level C ∘ Φ)) hιc hιA hg (hh i) (hper i)
        (exists_upperDisc_of_range hf' (hιc.comp ?_) ?_ ⟨D, hD, hDA, hDu⟩)
      · exact (hg.isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
          fun _ => by simp).contMDiff.continuous
      · rintro _ ⟨u, rfl⟩
        have hm : (level C ∘ Φ) (graphCircle (G i) 0 u) ∈
            range fun u => φ i (sidePoint 0 u) := by
          rw [← H.range_core i,
            ← range_graphCircle (hg.periodic_graph (h := fun _ => 0) fun _ => rfl)]
          exact mem_image_of_mem _ (mem_range_self u)
        obtain ⟨v, hv⟩ := hm
        exact ⟨v, congrArg FF.extend hv⟩

omit [RiemannSurface S] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] in
/-- A curve of the coordinates in the cross, read in the three-manifold, and a slope circle that
follows the same coordinates. -/
theorem image_curve_eq (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    (hdet : s * p - q * r = 1) {f : Circle → ℝ} {c σ : ℝ → ℝ × ℝ} (hc : ∀ u, c u ∈ cross R)
    (hσ : range σ = range c)
    (hpt : ∀ θ, slopePoint T p q r s (f (Circle.exp θ), θ) = torusPlane T a₀ θ₀ (σ θ)) :
    (level C ∘ Φ) '' range (fun u => A (c u)) = range (slopeLoop T p q r s f) ∧
      Disjoint (range (slopeLoop T p q r s f)) (⋃ i, φ i '' closedFeet) := by
  have hloop : range (slopeLoop T p q r s f) = torusPlane T a₀ θ₀ '' range c := by
    rw [← hσ, ← range_comp, ← Circle.exp_surjective.range_comp (slopeLoop T p q r s f)]
    refine congrArg range (funext fun θ => ?_)
    simp only [comp_apply, slopeLoop_exp hdet, hpt]
  refine ⟨?_, ?_⟩
  · rw [hloop, ← range_comp, ← range_comp]
    exact congrArg range (funext fun u => H.level_torus _ (hc u))
  · rw [hloop, Set.disjoint_left]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact H.notMem_feet _ (hc u)

end IsTriangleCoordinates

namespace IsTriangleCoordinates

/-- **The three diagrams of a frame in coordinates.**  A frame in the coordinates of a collar,
with lower circles that bound discs of the exterior, makes for small widths the pairs with the
lower circles diagrams of any fillings of the slopes of the meridian, the middle curve and the
longitude, the surface included by the collar. -/
theorem complexDiagrams [Nonempty S] {n : ℕ} {φ : Fin n → E3 → Y} {F : TriangleFrame S n}
    (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (n + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hFr : F.radius ≤ R)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (F.lower k)))
    {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace E3 M₀] [IsManifold (𝓡 3) ∞ M₀]
    {o₀ : Manifold.Orientation (𝓡 3) M₀} (F₀ : Filling oY T 0 1 (-1) 0 M₀ o₀)
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁] [IsManifold (𝓡 3) ∞ M₁]
    {o₁ : Manifold.Orientation (𝓡 3) M₁} (F₁ : Filling oY T 1 1 0 1 M₁ o₁)
    {M₃ : Type*} [TopologicalSpace M₃] [T2Space M₃] [ChartedSpace E3 M₃] [IsManifold (𝓡 3) ∞ M₃]
    {o₃ : Manifold.Orientation (𝓡 3) M₃} (F₃ : Filling oY T 1 0 0 1 M₃ o₃)
    {Q K' : Set S} {circ : S → Fin (n + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q' : S → ZMod 4 → S} {ε : ℝ}
    {hε : 0 < ε} {hε' : ε ≤ 1} (hs : F.IsSmall Q K' circ lo hi ch q' hε hε') :
    (∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) ∧
      HeegaardFloer.IsComplexHeegaardDiagram o₀ (n + 1) 1 (F₀.lowerBody φ) (F₀.upperBody φ)
        (fun k => (F₀.extend ∘ (level C ∘ Φ)) ∘ F.lower k)
        (fun k => (F₀.extend ∘ (level C ∘ Φ)) ∘ F.meridianSystem k)
        ((F₀.extend ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => F.base) (F₀.extend ∘ (level C ∘ Φ)) ∧
      HeegaardFloer.IsComplexHeegaardDiagram o₁ (n + 1) 1 (F₁.lowerBody φ) (F₁.upperBody φ)
        (fun k => (F₁.extend ∘ (level C ∘ Φ)) ∘ F.lower k)
        (fun k => (F₁.extend ∘ (level C ∘ Φ)) ∘ F.middleSystem hε hε' k)
        ((F₁.extend ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => F.base) (F₁.extend ∘ (level C ∘ Φ)) ∧
      HeegaardFloer.IsComplexHeegaardDiagram o₃ (n + 1) 1 (F₃.lowerBody φ) (F₃.upperBody φ)
        (fun k => (F₃.extend ∘ (level C ∘ Φ)) ∘ F.lower k)
        (fun k => (F₃.extend ∘ (level C ∘ Φ)) ∘ F.longitudeSystem ε k)
        ((F₃.extend ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => F.base) (F₃.extend ∘ (level C ∘ Φ)) := by
  have hRp := H.pos
  have hsub : cross F.radius ⊆ cross R := fun x hx => mem_cross.2 ((mem_cross.1 hx).imp
    (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hFr⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans_le hFr⟩)
  have hmer : ∀ v : ℝ, ((0 : ℝ), v) ∈ cross R := fun v =>
    mem_cross.2 (Or.inl ⟨0, by simpa using hRp⟩)
  have hlon : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross R := fun u =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hRp⟩)
  have hε2 := hs.lt_half
  have hεr := hs.le_radius
  obtain ⟨hc0, hc1⟩ := hs.crosses_lower
  have hbn := hs.base_notMem
  have hem₀ := F.isSmoothEmbedding_meridianSystem
  have hem₁ := F.isSmoothEmbedding_middleSystem hε (by linarith) hεr
  have hem₃ := F.isSmoothEmbedding_longitudeSystem hε hε2
  -- the meridian
  obtain ⟨hr₀, hf₀⟩ := H.image_curve_eq F₀.det (f := fun _ => -θ₀) (c := fun v => ((0 : ℝ), v))
    (σ := fun θ => ((0 : ℝ), (a₀ - θ) / (2 * π))) hmer
    ((Surjective.range_comp (f := fun θ : ℝ => (a₀ - θ) / (2 * π))
      (fun v => ⟨a₀ - v * (2 * π), by field_simp; ring⟩) fun v => ((0 : ℝ), v)))
    (fun θ => by
      simp only [slopePoint, torusPlane, torusCoord]
      congr 1
      refine Prod.ext ?_ ?_
      · push_cast
        field_simp
        ring
      · push_cast
        congr 1
        simp)
  rw [← F.range_meridian] at hr₀
  obtain ⟨hp₀, hD₀⟩ := H.upperSystem h hφ F₀ continuous_const (hgt := fun _ => 0)
    (fun _ => continuous_const) (fun _ _ => rfl) (a := 1 / 2) (by norm_num) (by norm_num)
    (fun _ _ => by simp)
    (by simpa [TriangleFrame.meridianSystem] using (hem₀ (Fin.last n)).contMDiff.continuous)
    hr₀ hf₀
  -- the middle curve
  set d : ℝ → ℝ := diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)
  have hd1 : ∀ u : ℝ, d (u + 1) = d u - 1 := fun u => by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this
    exact this
  set g : ℝ → ℝ := fun θ => a₀ - θ - 2 * π * d ((θ - θ₀) / (2 * π)) with hgd
  have hgp : Periodic g (2 * π) := fun θ => by
    simp only [hgd]
    rw [show (θ + 2 * π - θ₀) / (2 * π) = (θ - θ₀) / (2 * π) + 1 by field_simp; ring, hd1]
    ring
  have hg : Continuous g := (continuous_const.sub continuous_id).sub (continuous_const.mul
    ((contDiff_diagonalHeight _ _ hε hε' _).continuous.comp (by fun_prop)))
  obtain ⟨hr₁, hf₁⟩ := H.image_curve_eq F₁.det (f := Manifold.circleDescent g)
    (c := fun u => (u, d u)) (σ := fun θ => ((θ - θ₀) / (2 * π), d ((θ - θ₀) / (2 * π))))
    (fun u => hsub (diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hεr u))
    ((Surjective.range_comp (f := fun θ : ℝ => (θ - θ₀) / (2 * π))
      (fun u => ⟨θ₀ + u * (2 * π), by field_simp; ring⟩) fun u => (u, d u)))
    (fun θ => by
      simp only [slopePoint, torusPlane, torusCoord]
      rw [Manifold.circleDescent_exp hgp]
      simp only [hgd]
      congr 1
      refine Prod.ext ?_ ?_
      · push_cast
        ring
      · push_cast
        congr 2
        field_simp
        ring)
  rw [← F.range_longitude_graph fun u => ⟨-1, by rw [hd1]; push_cast; ring⟩] at hr₁
  obtain ⟨hp₁, hD₁⟩ := H.upperSystem h hφ F₁
    (f := Manifold.circleDescent g)
    (HeegaardFloer.CurveFamily.isQuotientMap_exp.continuous_iff.2
      (hg.congr fun θ => (Manifold.circleDescent_exp hgp θ).symm))
    (hgt := fun _ u => ε * Real.sin u) (fun _ => by fun_prop) (fun _ u => by simp)
    (a := (1 + 2 * ε) / 2) (by linarith) (by linarith)
    (fun _ u => by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [Real.abs_sin_le_one u, abs_nonneg (Real.sin u)])
    (γ := graphCircle F.longitudeChart fun u => d (u / (2 * π)))
    (by simpa [TriangleFrame.middleSystem, d] using (hem₁ (Fin.last n)).contMDiff.continuous)
    hr₁ hf₁
  -- the longitude
  obtain ⟨hr₃, hf₃⟩ := H.image_curve_eq F₃.det (f := fun _ => a₀) (c := fun u => (u, (0 : ℝ)))
    (σ := fun θ => ((θ - θ₀) / (2 * π), (0 : ℝ))) hlon
    ((Surjective.range_comp (f := fun θ : ℝ => (θ - θ₀) / (2 * π))
      (fun u => ⟨θ₀ + u * (2 * π), by field_simp; ring⟩) fun u => (u, (0 : ℝ))))
    (fun θ => by
      simp only [slopePoint, torusPlane, torusCoord]
      congr 1
      refine Prod.ext ?_ ?_
      · push_cast
        ring
      · push_cast
        congr 2
        field_simp
        ring)
  rw [← F.range_longitude] at hr₃
  obtain ⟨hp₃, hD₃⟩ := H.upperSystem h hφ F₃ continuous_const
    (hgt := fun _ u => 2 * ε * Real.sin (u - π / 3)) (fun _ => by fun_prop)
    (fun _ u => by
      simp only [show u + 2 * π - π / 3 = u - π / 3 + 2 * π by ring, Real.sin_add_two_pi])
    (a := (1 + 2 * ε) / 2) (by linarith) (by linarith)
    (fun _ u => by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
      nlinarith [Real.abs_sin_le_one (u - π / 3), abs_nonneg (Real.sin (u - π / 3))])
    (by simpa [TriangleFrame.longitudeSystem] using (hem₃ (Fin.last n)).contMDiff.continuous)
    hr₃ hf₃
  refine ⟨fun i hi => ?_,
    h.isComplexDiagram F₀ hφ hH hoS hΦ F.lower_isSmoothEmbedding hem₀ F.lower_disjoint
      F.disjoint_meridianSystem F.lower_isPreconnected hp₀ hαD hD₀ F.crosses_lower_axes.1
      (fun e => e.elim hbn.1 hbn.2.1),
    h.isComplexDiagram F₁ hφ hH hoS hΦ F.lower_isSmoothEmbedding hem₁ F.lower_disjoint
      (F.disjoint_middleSystem hε (by linarith) hεr) F.lower_isPreconnected hp₁ hαD hD₁ hc0
      (fun e => e.elim hbn.1 hbn.2.2.1),
    h.isComplexDiagram F₃ hφ hH hoS hΦ F.lower_isSmoothEmbedding hem₃ F.lower_disjoint
      (F.disjoint_longitudeSystem hε hε2) F.lower_isPreconnected hp₃ hαD hD₃ hc1
      (fun e => e.elim hbn.1 hbn.2.2.2)⟩
  fin_cases i
  exacts [absurd rfl hi, hp₀, hp₁, hp₃]

end IsTriangleCoordinates

/-- **A frame of the surgery triangle with its coordinates.**  Every framed knot in a closed
connected oriented three-manifold has, on the surface of a tube with tunnels, a frame in its
coordinates with lower circles that bound discs of the exterior and have fingers, generic for the
auxiliary family. -/
theorem exists_triangleFrame [CompactSpace Y] [ConnectedSpace Y] (hT : T.PreservesOrientation oY) :
    ∃ (n : ℕ) (φ : Fin n → E3 → Y) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CompactSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → Y) (S : Type)
      (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S) (_ : Nonempty S)
      (_ : CompactSpace S) (_ : ConnectedSpace S) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
      (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (a₀ θ₀ R : ℝ) (F : TriangleFrame S n),
      IsTunnelCharts T.closedTube φ ∧ IsSmoothHandlebody (n + 1) (tunnelExterior T φ) ∧
      SurfaceCollar oY T φ oX C ∧
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      oS.Preserves oX Φ ∧ _root_.Surface.IsOfType S (n + 1) 0 0 ∧
      IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus ∧ F.radius ≤ R ∧
      (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
        ((level C ∘ Φ) '' range (F.lower k))) ∧
      (∃ U T' : Set S, T'.Finite ∧ T' ⊆ U ∧ HasFingers F.lower F.base U T' ∧
        Disjoint U (circleSet F.coarseSystem)) ∧
      F.IsAuxGeneric := by
  obtain ⟨n, φ, a₀, δ, θ₀, hδ, -, hφ, hH, hfeet, hlong⟩ := exists_tunnelFrame oY T
  obtain ⟨X, _, _, _, _, _, _, oX, C, h⟩ := exists_surfaceCollar oY hφ hH
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure (h.isOfType hT hφ hH) oX (finite_empty (α := X))
  obtain ⟨R, G, A, H⟩ := h.exists_triangleCoordinates hT hφ hoS hΦ hδ hfeet hlong
  have hRp := H.pos
  have hR2 := H.lt_half
  set base : S := A (3 * R / 4, 3 * R / 4) with hbase
  have hb : (3 * R / 4, 3 * R / 4) ∈ cross R :=
    mem_cross.2 (Or.inl ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_pos (by linarith)]; linarith⟩)
  set ι : S → Y := level C ∘ Φ with hιd
  -- a neighbourhood of the basepoint without the coarse picture
  set U : Set S := ((⋃ i, range fun u => G i (u, 0)) ∪ ι ⁻¹' (torusPlane T a₀ θ₀ '' axes))ᶜ
    with hUd
  have hU : IsOpen U := ((isClosed_iUnion_of_finite fun i => by
      rw [← range_graphCircle ((H.isBand i).periodic_graph (h := fun _ => 0) fun _ => rfl)]
      exact (isCompact_range ((H.isBand i).isSmoothEmbedding_graph (h := fun _ => 0)
        contDiff_const (fun _ => rfl) fun _ => by simp).contMDiff.continuous).isClosed).union
    ((isClosed_image_axes T a₀ θ₀).preimage
      ((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous))).isOpen_compl
  have hbU : base ∈ U := by
    rintro (hm | ⟨x, hx, e⟩)
    · obtain ⟨i, u, e⟩ := mem_iUnion.1 hm
      exact H.band_ne i (u, 0) (by simp) _ hb e
    · replace e := e.trans (H.level_torus _ hb)
      obtain ⟨⟨m, hm⟩, k, hk⟩ := (torusPlane_eq_iff T a₀ θ₀).1 e
      have far : ∀ j : ℤ, (3 * R / 4 : ℝ) ≠ j := fun j hj => by
        have a : (0 : ℝ) < j := by linarith
        have b : (j : ℝ) < 1 := by linarith
        have a' : 0 < j := by exact_mod_cast a
        have b' : j < 1 := by exact_mod_cast b
        omega
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact far (j - m) (by push_cast; linarith)
      · exact far (j - k) (by push_cast; linarith)
  -- the lower circles
  obtain ⟨α, hα, hαd, hαc, hαD, hαb, hαP, hαt, T', hT', hT'U, hfing⟩ :=
    h.exists_lowerCircles_fingers hφ hH Φ hU hbU
      (b := Sum.elim (fun i => graphCircle (G i) 0) fun o : Bool =>
        Manifold.circleDescent fun u =>
          A (0 + u • if o then meridianDirection else longitudeDirection))
      (fun j => by
        rcases j with i | o
        · exact (H.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
        · cases o
          exacts [(H.isSmoothEmbedding_axis (Or.inr rfl)).2,
            (H.isSmoothEmbedding_axis (Or.inl rfl)).2])
      (P := insert (A (0, 0)) (phasePoints G ∪ TriangleFrame.auxPlaces G A))
      (((finite_range _).union ((finite_range _).insert _)).insert _)
  obtain ⟨F, hlow, hband, htor, hFb, hFr⟩ := H.exists_frame h hφ hα hαd hαc.isPreconnected
    (fun k i => hαt k (Sum.inl i))
    (fun w hw k => by
      rcases hw with rfl | rfl
      exacts [hαt k (Sum.inr true), hαt k (Sum.inr false)])
    (fun k => (hαP k).mono_right (subset_union_left.trans (subset_insert _ _))) hαb
    (fun k hk => disjoint_left.1 (hαP k) hk (mem_insert _ _))
  subst hlow hband htor
  have hmer : ∀ v : ℝ, ((0 : ℝ), v) ∈ cross R := fun v =>
    mem_cross.2 (Or.inl ⟨0, by simpa using hRp⟩)
  have hlon : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross R := fun u =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hRp⟩)
  refine ⟨n, φ, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oX, C, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oS, Φ, a₀, θ₀, R, F, hφ, hH, h, hoS, hΦ, hS, H, hFr, hαD,
    ⟨U, T', hT', hT'U, hFb ▸ hfing, ?_⟩,
    F.isAuxGeneric_of_disjoint fun k =>
      (hαP k).mono_right (subset_union_right.trans (subset_insert _ _))⟩
  rw [Set.disjoint_left]
  intro x hxU hx
  rw [F.circleSet_coarseSystem, F.circleSet_meridianSystem, F.circleSet_coreLongitude] at hx
  rcases hx with (hm | ⟨v, rfl⟩) | hm | ⟨u, rfl⟩
  · exact hxU (Or.inl hm)
  · exact hxU (Or.inr ⟨(0, v), Or.inl ⟨0, by simp⟩, (H.level_torus _ (hmer v)).symm⟩)
  · exact hxU (Or.inl hm)
  · exact hxU (Or.inr ⟨(u, 0), Or.inr ⟨0, by simp⟩, (H.level_torus _ (hlon u)).symm⟩)

/-- **The diagrams of the surgery triangle.**  For a knot with an oriented framed tube and its
surgeries with coefficients `0` and `1` there are a surface and a frame with fingers such that for
small widths the pairs with the lower circles are diagrams of the two surgeries and of the
manifold. -/
theorem exists_triangleDiagrams [CompactSpace Y] [ConnectedSpace Y]
    (hT : T.PreservesOrientation oY) {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace E3 M₀] [IsManifold (𝓡 3) ∞ M₀] {o₀ : Manifold.Orientation (𝓡 3) M₀}
    (h₀ : Manifold3.IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁]
    [IsManifold (𝓡 3) ∞ M₁] {o₁ : Manifold.Orientation (𝓡 3) M₁}
    (h₁ : Manifold3.IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S) (n : ℕ)
      (F : TriangleFrame S n) (hS : _root_.Surface.IsOfType S (n + 1) 0 0),
      (∃ U T' : Set S, T'.Finite ∧ T' ⊆ U ∧ HasFingers F.lower F.base U T' ∧
        Disjoint U (circleSet F.coarseSystem)) ∧
      F.IsAuxGeneric ∧
      ∀ (Q K' : Set S) (circ : S → Fin (n + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S) (ε : ℝ)
        (hε : 0 < ε) (hε' : ε ≤ 1) (hs : F.IsSmall Q K' circ lo hi ch q' hε hε'),
        ∃ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
          ((F.quadruple hs hS hc).pair 0 1 (by decide)).IsDiagramOf o₀ ∧
          ((F.quadruple hs hS hc).pair 0 2 (by decide)).IsDiagramOf o₁ ∧
          ((F.quadruple hs hS hc).pair 0 3 (by decide)).IsDiagramOf oY := by
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S, _, _, _, _, _, _, oS, Φ, a₀, θ₀, R, F, hφ, hH, h, hoS,
    hΦ, hS, H, hFr, hαD, hfing, haux⟩ := exists_triangleFrame (oY := oY) hT
  obtain ⟨F₀⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := -1) (s := 0) h₀ (by norm_num)
  obtain ⟨F₁⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := 0) (s := 1) h₁ (by norm_num)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, n, F, hS, hfing, haux, ?_⟩
  intro Q K' circ lo hi ch q' ε hε hε' hs
  obtain ⟨hc, d₀, d₁, d₃⟩ := H.complexDiagrams h hφ hH hoS hΦ hFr hαD F₀ F₁
    (Filling.meridian (oY := oY) hT) hs
  exact ⟨hc, ⟨_, _, _, d₀⟩, ⟨_, _, _, d₁⟩, ⟨_, _, _, d₃⟩⟩

end FloerAnalysis.Surgery

end

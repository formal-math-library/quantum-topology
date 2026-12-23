/-
The homeomorphisms of sources given by lifts near the exceptional points.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Lifts

/-!
# The homeomorphisms of the sources

Lifts of the deformed projection on a closed neighbourhood of the exceptional points that carry
the punctures at east infinity to those of late curves give homeomorphisms of the sources that
carry the deformed projection to their projections, respect the punctures and the boundary, and
make their values converge.

## Main results

* `BorderedFloer.Strips.DeformationData.eventually_over`: points over deformed images.
* `BorderedFloer.Strips.IsApproximationOn.exists_homeomorphs`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Strips

/-- For small parameters a point of a branched cover of the strip over the completed deformed image
of a point is a puncture, or on the boundary, exactly when that point is. -/
theorem DeformationData.eventually_over {X : Type*} [TopologicalSpace X]
    [cs : ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
    {v : X → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ) {Pm Pp : Set X}
    (hv : IsStripMap v Pm Pp) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ (Y : Type) [TopologicalSpace Y]
      [ChartedSpace (EuclideanHalfSpace 2) Y] [BorderedRiemannSurface Y] [CompactSpace Y]
      (v' : Y → ℂ) (P' Q' : Set Y), IsStripMap v' P' Q' → ∀ q r,
      completion v' P' Q' q = completion (D.deform b) Pm Pp r →
        (q ∈ P' ↔ r ∈ Pm) ∧ (q ∈ Q' ↔ r ∈ Pp) ∧
        (r ∉ Pm ∪ Pp → q ∉ P' ∪ Q' ∧ v' q = D.deform b r) ∧
        (q ∈ (𝓡∂ 2).boundary Y ↔ r ∈ (𝓡∂ 2).boundary X) := by
  filter_upwards [D.eventually_exists_adapted hv, D.eventually_re_deform_mem hv]
    with b hadapt hre Y _ _ _ _ v' P' Q' hv' q r hcomm
  have hbot : q ∈ P' ↔ r ∈ Pm := by
    obtain ⟨C, -, hC2⟩ := hadapt
    rw [← hv'.completion_eq_one_iff, hcomm, @IsStripMap.completion_eq_one_iff X _ C _ _ _ hC2 r]
  have htop : q ∈ Q' ↔ r ∈ Pp := by
    obtain ⟨C, -, hC2⟩ := hadapt
    rw [← hv'.completion_eq_neg_one_iff, hcomm,
      @IsStripMap.completion_eq_neg_one_iff X _ C _ _ _ hC2 r]
  have hval : r ∉ Pm ∪ Pp → q ∉ P' ∪ Q' ∧ v' q = D.deform b r := fun hr => by
    have hq : q ∉ P' ∪ Q' := fun h => hr (h.imp hbot.1 htop.1)
    refine ⟨hq, toDisc_inj (hv'.strip _ hq) (hre r hr) ?_⟩
    rw [← IsStripMap.completion_of_notMem hq, hcomm, IsStripMap.completion_of_notMem hr]
  refine ⟨hbot, htop, hval, ?_⟩
  by_cases hr : r ∈ Pm ∪ Pp
  · exact iff_of_true (hv'.subset_boundary (hr.imp hbot.2 htop.2)) (hv.subset_boundary hr)
  obtain ⟨hq, hvr⟩ := hval hr
  have hinner : r ∉ (𝓡∂ 2).boundary X → (D.deform b r).re ∈ Ioo (0 : ℝ) 1 := fun hint => by
    obtain ⟨C, hC1, hC2⟩ := hadapt
    exact @IsStripMap.re_mem_Ioo X _ C _ _ _ hC2
      (@BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC1) r
      fun h => hint ((@BorderedRiemannSurface.IsAdapted.mem_boundary_iff X _ C cs _ _ hC1 r).1 h)
  constructor
  · intro hb'
    by_contra hint
    have h1 := hinner hint
    rcases hv'.boundary _ hb' hq with h2 | h2 <;> rw [hvr] at h2 <;> linarith [h1.1, h1.2]
  · intro hb'
    by_contra hint
    have h1 := hv'.re_mem_Ioo hint
    have h2 := hv.boundary r hb' hr
    rw [hvr, D.deform_of_mem_boundary _ hb', re_heightShift] at h1
    rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2]

/-- A point of a simple curve that is no centre of a deformation disc is simple for its completed
projection. -/
theorem IsSimpleCurve.isSimplePoint_of_ne_centres {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {ι κ : Type*}
    (D : DeformationData v ι κ) {q : X} (hq : ∀ i, q ≠ (D.disc i).symm 0) :
    IsSimplePoint (completion v Pm Pp) q := by
  have := h.source.2
  have := h.source.1
  by_cases hqb : q ∈ (𝓡∂ 2).boundary X
  · obtain ⟨-, -, -, hcirc⟩ := h.exists_fibre_count
    exact hcirc q (h.isStripMap.isDiscMap.norm_boundary q hqb)
  · exact D.isSimplePoint_of_ne_centre h.isStripMap hqb fun i hi h0 =>
      hq i (by rw [← h0, (D.disc i).left_inv hi])

namespace IsApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **The homeomorphisms.**  The punctures at east infinity of the late curves may be the images
of any sets in the piece, which move with the index. -/
theorem exists_homeomorphs
    (hA : IsApproximationOn H (closedBall 0 1) J Jn x y ρs x y ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {S K : Set X} (hK : IsClosed K) (hKS : ∀ q ∈ S, K ∈ 𝓝 q)
    (hcS : ∀ i, (D.disc i).symm 0 ∈ S)
    (hsep : ∀ q ∉ S, ∀ r, completion v Pm Pp r = completion v Pm Pp q → u r = u q → r = q)
    {Ψ : ∀ n, X → Xn n} (hΨ : IsLift Pm Pp u D b Pmn Ppn un vn K Ψ) {F : ℕ → Set X}
    (hΨE : ∀ᶠ n in atTop, F n ⊆ K ∧ Ψ n '' F n = En n) :
    ∃ Φ : ∀ n, X → Xn n,
      (∀ᶠ n in atTop, IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧
        Φ n '' F n = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = D.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hv := hA.isStripMap
  have hvn := fun n => (hA.curves n).isStripMap
  have hcS' : ∀ i, ∀ q ∈ (D.disc i).source, D.disc i q = 0 → q ∈ S := fun i q hq h0 => by
    rw [← (D.disc i).left_inv hq, h0]
    exact hcS i
  have hsimple : ∀ q ∉ S, IsSimplePoint (completion v Pm Pp) q := fun q hq =>
    hA.curve.isSimplePoint_of_ne_centres D fun i h => hq (h ▸ hcS i)
  obtain ⟨Φ, hΦ, hlim⟩ := hA.exists_transfer hb hK hKS hsimple hsep hcS' hΨ.lifts hΨ.tendsto
  refine ⟨Φ, ?_, hlim⟩
  filter_upwards [hΦ, hΨE, hb.eventually (D.eventually_over hv)] with n ⟨hhom, heq, hcomm⟩
    ⟨hFK, hE⟩ hover
  have hr := fun r => hover (Xn n) _ _ _ (hvn n) _ r (hcomm r)
  have himg : ∀ {A : Set X} {B : Set (Xn n)}, (∀ r, Φ n r ∈ B ↔ r ∈ A) → Φ n '' A = B :=
    fun {A B} h => by
      rw [show A = Φ n ⁻¹' B from ext fun r => (h r).symm, image_preimage_eq B hhom.surjective]
  refine ⟨hhom, himg fun r => (hr r).1, himg fun r => (hr r).2.1, ?_, fun r => (hr r).2.2.2,
    fun r h => ((hr r).2.2.1 h).2⟩
  rw [← hE]
  exact image_congr fun q hq => heq (hFK hq)

end IsApproximationOn

end BorderedFloer.Strips

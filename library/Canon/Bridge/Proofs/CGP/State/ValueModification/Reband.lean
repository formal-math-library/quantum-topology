/-
Side vectors of a drawing that lie flat in the box of a modification.
-/
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Bridge.Proofs.CGP.State.ValueModification.Chart
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Side vectors that lie flat in a box

A graph drawn by a diagram can meet the box of a modification in the straight strand, its framing
on the negative side of the plane of the box.  The side vectors of a normal form of the diagram
can then be bent, near that piece alone, into the plane of the box, and the embedded graph covers
in the box exactly what the straight strand covers.

## Main definitions

* `CGP.ModelBox.MeetsStraight`: the drawing meets the box in the straight strand.
* `CGP.ModelBox.IsFlatIn`: the side vectors lie in the plane of the box.

## Main results

* `CGP.ModelBox.exists_isFlatIn`: bent side vectors.
* `CGP.ModelBox.strandsAlong_embedded`: what the embedded graph covers in the box.
-/

open CategoryTheory MonoidalCategory Set Filter Canon
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge (SpaceChart chartOfDrawing)
open RibbonGraphB (det3 unitSquare)

universe v u v' u'

noncomputable section

namespace CGP.ModelBox

/-- The space of the box. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (P : RibbonGraphB.InManifold.Drawing C o)
  (Φ : SpaceChart o)

/-- The vector of space of the drawing that stands for the band vector of the straight strand at
a point of the chart of space of the box. -/
def flatVector (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ ((chartOfDrawing P).inv ∘ Φ.chart) (Φ.inv (P.chart p)) (-1, 0, 0)

/-- Where the drawing meets the box it runs up the straight strand, and its framing is on the
negative side of the plane of the box. -/
def MeetsStraight : Prop :=
  ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1,
    P.chart (P.diagram.strand ρ s) ∈ spaceMap Φ '' ColouredTriple.modificationBox →
      ∃ z ∈ Icc (0 : ℝ) 2, P.chart (P.diagram.strand ρ s) = spaceMap Φ !₂[1, 0, z] ∧
        (∃ a > (0 : ℝ), (chartOfDrawing P).push (P.diagram.strand ρ s) (P.diagram.dirVel ρ s) =
          a • Φ.push (1, 0, z) (0, 0, 1)) ∧
        0 < det3 (P.diagram.dirVel ρ s) (flatVector P Φ (P.diagram.strand ρ s))
          (P.diagram.framing ρ s)

/-- Where the drawing meets the box the side vectors of a normal form are the flat ones. -/
def IsFlatIn (R : P.diagram.Realisation) : Prop :=
  ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1,
    P.chart (P.diagram.strand ρ s) ∈ spaceMap Φ '' ColouredTriple.modificationBox →
      R.side ρ s = flatVector P Φ (P.diagram.strand ρ s)

/-- The box of a modification is compact. -/
theorem isCompact_modificationBox : IsCompact (ColouredTriple.modificationBox : Set E3) := by
  have h : (ColouredTriple.modificationBox : Set E3) =
      coords '' (Icc (0 : ℝ) 3 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2)) := by
    ext x
    rw [← coords.apply_symm_apply x, coords.injective.mem_set_image, coords.apply_symm_apply,
      coords_symm_apply]
    simp [ColouredTriple.modificationBox]
    tauto
  rw [h]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image coords.continuous

variable {P Φ}

/-- The differential of a chart of all of space, read on Euclidean space. -/
theorem mfderiv_spaceMap (hΦ : Φ.nhd = univ) (x v : E3) :
    (mfderiv (𝓡 3) (𝓡 3) (spaceMap Φ) x v : E3) = Φ.push (coords.symm x) (coords.symm v) := by
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) coords.symm x =
      (coords.symm : E3 →L[ℝ] ℝ × ℝ × ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact coords.symm.fderiv
  have hc : mfderiv (𝓡 3) (𝓡 3) (Φ.chart ∘ coords.symm) x =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Φ.chart (coords.symm x)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) coords.symm x) :=
    mfderiv_comp x (Φ.mdifferentiableAt_chart (hΦ ▸ mem_univ _))
      (mdifferentiableAt_iff_differentiableAt.2 coords.symm.differentiableAt)
  rw [spaceMap, hc, hd]
  rfl

/-- The flat vector is carried to the band vector of the straight strand. -/
theorem push_flatVector (hΦ : Φ.nhd = univ) {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) {z : ℝ}
    (hpz : P.chart p = spaceMap Φ !₂[1, 0, z]) :
    (chartOfDrawing P).push p (flatVector P Φ p) = Φ.push (1, 0, z) (-1, 0, 0) := by
  have hm : (1, 0, z) ∈ Φ.nhd := hΦ ▸ mem_univ _
  have hx : P.chart p = Φ.chart (1, 0, z) :=
    hpz.trans (congrArg Φ.chart (by simp [coords_symm_apply]))
  have hi : Φ.chart (1, 0, z) ∈ (chartOfDrawing P).image := hx ▸ ⟨p, hp, rfl⟩
  have hc := mfderiv_comp (I'' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (1, 0, z)
    ((chartOfDrawing P).mdifferentiableAt_inv hi) (Φ.mdifferentiableAt_chart hm)
  rw [mfderiv_eq_fderiv] at hc
  rw [flatVector, hx, Φ.inv_chart hm,
    show fderiv ℝ ((chartOfDrawing P).inv ∘ Φ.chart) (1, 0, z) (-1, 0, 0) =
      (chartOfDrawing P).pull (Φ.chart (1, 0, z)) (Φ.push (1, 0, z) (-1, 0, 0)) from
      DFunLike.congr_fun hc (-1, 0, 0)]
  have hp' : (chartOfDrawing P).inv (Φ.chart (1, 0, z)) = p :=
    hx ▸ (chartOfDrawing P).inv_chart hp
  have h := (chartOfDrawing P).push_pull hi (Φ.push (1, 0, z) (-1, 0, 0))
  rwa [hp'] at h

/-- The flat vectors are smooth on the points of the drawing over the chart of space. -/
theorem contDiffOn_flatVector :
    ContDiffOn ℝ ∞ (flatVector P Φ) (P.nhd ∩ P.chart ⁻¹' Φ.image) := by
  have hV : IsOpen (Φ.nhd ∩ Φ.chart ⁻¹' (chartOfDrawing P).image) :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.isOpen_nhd (chartOfDrawing P).isOpen_image
  have hg : ContDiffOn ℝ ∞ ((chartOfDrawing P).inv ∘ Φ.chart)
      (Φ.nhd ∩ Φ.chart ⁻¹' (chartOfDrawing P).image) :=
    contMDiffOn_iff_contDiffOn.1 ((chartOfDrawing P).contMDiffOn_inv.comp
      (Φ.contMDiffOn.mono inter_subset_left) fun q hq => hq.2)
  have hτ : ContDiffOn ℝ ∞ (Φ.inv ∘ P.chart) (P.nhd ∩ P.chart ⁻¹' Φ.image) :=
    contMDiffOn_iff_contDiffOn.1 (Φ.contMDiffOn_inv.comp
      (P.contMDiffOn_chart.mono inter_subset_left) fun q hq => hq.2)
  have hf : ContDiffOn ℝ ∞ (fun q => fderiv ℝ ((chartOfDrawing P).inv ∘ Φ.chart) q (-1, 0, 0))
      (Φ.nhd ∩ Φ.chart ⁻¹' (chartOfDrawing P).image) :=
    (hg.fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply contDiffOn_const
  exact hf.comp hτ fun q hq => ⟨Φ.inv_mem hq.2,
    show Φ.chart (Φ.inv (P.chart q)) ∈ (chartOfDrawing P).image from
      (Φ.chart_inv hq.2).symm ▸ ⟨q, hq.1, rfl⟩⟩

variable [T2Space M]

/-- **Side vectors bent into the plane of the box.** -/
theorem exists_isFlatIn (hΦ : Φ.nhd = univ) (R : P.diagram.Realisation)
    (hin : MeetsStraight P Φ)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare,
      P.chart (P.diagram.plaque c q) ∉ spaceMap Φ '' ColouredTriple.modificationBox) :
    ∃ R' : P.diagram.Realisation, IsFlatIn P Φ R' := by
  set B := spaceMap Φ '' ColouredTriple.modificationBox
  have hB : IsClosed B := (isCompact_modificationBox.image (continuous_iff_continuousAt.2
    fun x => (isLocalDiffeomorphAt_spaceMap hΦ x).contMDiffAt.continuousAt)).isClosed
  have hnhd : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, P.diagram.strand ρ s ∈ P.nhd := fun ρ s hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ hs⟩))
  set W : Set (ℝ × ℝ × ℝ) := P.nhd ∩ P.chart ⁻¹' Φ.image
  have hW : IsOpen W :=
    P.contMDiffOn_chart.continuousOn.isOpen_inter_preimage P.isOpen_nhd Φ.isOpen_image
  set Q : Set (ℝ × ℝ × ℝ) := ⋃ c, P.diagram.plaque c '' unitSquare
  have hQ : IsCompact Q := isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (P.diagram.plaque_contDiff c).continuous
  set S : Fin P.diagram.graph.ribbons → Set ℝ := fun ρ =>
    Icc 0 1 ∩ (fun s => P.chart (P.diagram.strand ρ s)) ⁻¹' B
  have hS : ∀ ρ, IsCompact (S ρ) := fun ρ => by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (P.contMDiffOn_chart.continuousOn.comp
      (P.diagram.strand_contDiff ρ).continuous.continuousOn
      fun s hs => hnhd ρ s hs).preimage_isClosed_of_isClosed isClosed_Icc hB
  set K : Set (ℝ × ℝ × ℝ) := ⋃ ρ, P.diagram.strand ρ '' S ρ
  have hK : IsCompact K := isCompact_iUnion fun ρ =>
    (hS ρ).image (P.diagram.strand_contDiff ρ).continuous
  have hKW : K ⊆ W \ Q := by
    rintro _ hp
    obtain ⟨ρ, s, ⟨hs, hsB⟩, rfl⟩ := mem_iUnion.1 hp |>.imp fun _ => id
    refine ⟨⟨hnhd ρ s hs, ?_⟩, fun hq => ?_⟩
    · obtain ⟨z, -, hz, -⟩ := hin ρ s hs hsB
      exact ⟨coords.symm !₂[1, 0, z], hΦ ▸ mem_univ _, hz.symm⟩
    · obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 hq |>.imp fun _ => id
      exact hcoupon c q hq (he ▸ hsB)
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK (hW.sdiff hQ.isClosed) hKW
  have hu : ContinuousOn (flatVector P Φ) L :=
    contDiffOn_flatVector.continuousOn.mono fun p hp => (hLW hp).1
  set N : Fin P.diagram.graph.ribbons → Set ℝ := fun ρ =>
    {s ∈ Icc (0 : ℝ) 1 ∩ P.diagram.strand ρ ⁻¹' L | det3 (P.diagram.dirVel ρ s)
      (flatVector P Φ (P.diagram.strand ρ s)) (P.diagram.framing ρ s) ≤ 0}
  have hN : ∀ ρ, IsCompact (N ρ) := fun ρ => by
    have hd : IsClosed (Icc (0 : ℝ) 1 ∩ P.diagram.strand ρ ⁻¹' L) :=
      isClosed_Icc.inter (hL.isClosed.preimage (P.diagram.strand_contDiff ρ).continuous)
    refine isCompact_Icc.of_isClosed_subset ?_ fun s hs => hs.1.1
    refine hd.isClosed_le ?_ continuousOn_const
    have h1 : Continuous (P.diagram.dirVel ρ) :=
      ((P.diagram.strand_contDiff ρ).continuous_deriv (by simp)).const_smul
        (RibbonGraphB.outward (P.diagram.graph.dir ρ))
    have h2 := (P.diagram.framing_contDiff ρ).continuous
    have h3 : ContinuousOn (fun s => flatVector P Φ (P.diagram.strand ρ s))
        (Icc (0 : ℝ) 1 ∩ P.diagram.strand ρ ⁻¹' L) :=
      hu.comp (P.diagram.strand_contDiff ρ).continuous.continuousOn fun s hs => hs.2
    have h4 : Continuous fun v : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        det3 v.1 v.2.1 v.2.2 := by unfold det3; fun_prop
    exact h4.comp_continuousOn (h1.continuousOn.prodMk (h3.prodMk h2.continuousOn))
  set Bad : Set (ℝ × ℝ × ℝ) := (interior L)ᶜ ∪ ⋃ ρ, P.diagram.strand ρ '' N ρ
  have hBad : IsClosed Bad := isOpen_interior.isClosed_compl.union
    (isCompact_iUnion fun ρ => (hN ρ).image (P.diagram.strand_contDiff ρ).continuous).isClosed
  have hdis : Disjoint Bad K := disjoint_left.2 fun p hp hpK => by
    rcases hp with hp | hp
    · exact hp (hKL hpK)
    · obtain ⟨ρ, s, ⟨⟨hs, -⟩, hd⟩, rfl⟩ := mem_iUnion.1 hp |>.imp fun _ => id
      obtain ⟨ρ', s', ⟨hs', hB'⟩, he⟩ := mem_iUnion.1 hpK |>.imp fun _ => id
      obtain ⟨z, -, -, -, hpos⟩ := hin ρ s hs
        (show P.chart (P.diagram.strand ρ s) ∈ B from he ▸ hB')
      exact absurd hpos (not_lt.2 hd)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ × ℝ × ℝ)
    (n := ⊤) hBad hK.isClosed hdis
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hF : ContDiff ℝ ∞ fun p => χ p • flatVector P Φ p := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ L
    · exact hχs.contDiffAt.smul (contDiffOn_flatVector.contDiffAt (hW.mem_nhds (hLW hp).1))
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hp] with q hq
      rw [hχ0 (Or.inl fun h => hq (interior_subset h))]
      simp
  let side' : Fin P.diagram.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun ρ s =>
    (1 - χ (P.diagram.strand ρ s)) • R.side ρ s +
      χ (P.diagram.strand ρ s) • flatVector P Φ (P.diagram.strand ρ s)
  refine ⟨{ g := R.g
            side := side'
            isSquareShear := R.isSquareShear
            side_contDiff := fun ρ => ((contDiff_const.sub
              (hχs.comp (P.diagram.strand_contDiff ρ))).smul (R.side_contDiff ρ)).add
                (hF.comp (P.diagram.strand_contDiff ρ))
            side_periodic := fun ρ hρ s => ?_
            side_pos := fun ρ s hs => ?_
            side_leg := fun ℓ => ?_ }, fun ρ s hs hsB => ?_⟩
  · show side' ρ (s + 1) = side' ρ s
    simp only [side', R.side_periodic ρ hρ s, (P.diagram.annular_periodic ρ hρ).1 s]
  · simp only [side', det3_combination_middle]
    set p := P.diagram.strand ρ s with hp
    rcases (hχ p).1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using R.side_pos ρ s hs
    · have hpL : p ∈ interior L := by
        by_contra h
        exact h0.ne' (hχ0 (Or.inl h))
      have hd : 0 < det3 (P.diagram.dirVel ρ s) (flatVector P Φ p) (P.diagram.framing ρ s) := by
        by_contra h
        exact h0.ne' (hχ0 (Or.inr (mem_iUnion.2
          ⟨ρ, s, ⟨⟨hs, (interior_subset hpL : p ∈ L)⟩, not_lt.1 h⟩, rfl⟩)))
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [(hχ p).2]) (R.side_pos ρ s hs).le) (mul_pos h0 hd)
  · obtain ⟨c, hc, h⟩ := R.side_leg ℓ
    refine ⟨c, hc, ?_⟩
    set p := P.diagram.strand (P.diagram.graph.legEnd ℓ).1
      (RibbonGraphB.level (P.diagram.graph.legEnd ℓ).2)
    have hχp : χ p = 0 := hχ0 (Or.inl fun hp => (hLW (interior_subset hp)).2
      (mem_iUnion.2 ⟨ℓ.coupon, P.diagram.legBase ℓ, P.diagram.legBase_mem_unitSquare ℓ,
        (P.diagram.strand_legEnd ℓ).symm⟩))
    rw [← h]
    show (1 - χ p) • _ + χ p • _ = _
    rw [hχp]
    simp
  · show side' ρ s = _
    simp only [side']
    rw [hχ1 (show P.diagram.strand ρ s ∈ K from mem_iUnion.2 ⟨ρ, s, ⟨hs, hsB⟩, rfl⟩)]
    simp

omit [T2Space M] in
/-- **In the box the embedded graph covers what the straight strand covers.** -/
theorem strandsAlong_embedded (hΦ : Φ.nhd = univ) {R : P.diagram.Realisation}
    (hin : MeetsStraight P Φ) (hflat : IsFlatIn P Φ R)
    (hcover : ∀ z ∈ Icc (0 : ℝ) 2, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1,
      P.chart (P.diagram.strand ρ s) = spaceMap Φ !₂[1, 0, z])
    {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}
    (Λ : P.diagram.graph.Labelling κ Coupon) {P₀ : κ}
    (hcol : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1,
      P.chart (P.diagram.strand ρ s) ∈ spaceMap Φ '' ColouredTriple.modificationBox →
        Λ.col ρ = P₀)
    (hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3) P.chart P.nhd) :
    (R.embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty).1.strandsAlong (𝓡 3) id
        (spaceMap Φ '' ColouredTriple.modificationBox) =
      placeStrand (spaceMap Φ) ''
        {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P₀, !₂[1, 0, z], !₂[0, 0, 1])} := by
  set B := spaceMap Φ '' ColouredTriple.modificationBox
  let T := (R.embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty).1
  have hC : ∀ e t, T.curve e t = _ :=
    R.curve_embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty
  have key : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∈ B → ∃ z ∈ Icc (0 : ℝ) 2,
      T.curve e t = spaceMap Φ !₂[1, 0, z] ∧
      ((T.strandColour e, ⟨id (T.curve e t),
          differential (𝓡 3) (𝓡 3) id (T.curve e t) (T.band e t).2⟩,
        (fun a : ℝ ↦ a • differential (𝓡 3) (𝓡 3) id (T.curve e t) (T.velocity e t)) '' Ioi 0) :
          κ × TangentBundle (𝓡 3) M × Set E3) =
        placeStrand (spaceMap Φ) (P₀, !₂[1, 0, z], !₂[0, 0, 1]) := by
    intro e t ht hB
    set ρ := R.strandRibbon Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty e
    set σ := RibbonGraphB.dirParam (P.diagram.graph.dir ρ) t
    obtain ⟨s, hs, hper⟩ := P.diagram.exists_param (r := ρ) (s := σ)
      (R.isParam_embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty ht)
    have e1 := hper (P.diagram.strand ρ) fun h => (P.diagram.annular_periodic ρ h).1
    have e2 := hper (P.diagram.dirVel ρ) fun h => P.diagram.periodic_dirVel h
    have e3 := hper (R.side ρ) fun h => R.side_periodic ρ h
    rw [hC, ← e1] at hB
    obtain ⟨z, hz, hpz, ⟨a, ha, hav⟩, -⟩ := hin ρ s hs hB
    have hside := hflat ρ s hs hB
    have hcurve : T.curve e t = spaceMap Φ !₂[1, 0, z] := by
      rw [hC, ← e1, hpz]
    refine ⟨z, hz, hcurve, ?_⟩
    have hid : ∀ (x : M) (v : E3), (differential (𝓡 3) (𝓡 3) id x v : E3) = v := fun x v => by
      rw [differential, mfderiv_id]
      rfl
    have hp : P.diagram.strand ρ s ∈ P.nhd :=
      P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ hs⟩))
    have hband : ((T.band e t).2 : E3) = Φ.push (1, 0, z) (-1, 0, 0) := by
      refine (congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : E3))
        (R.band_embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty e t)).trans ?_
      show (chartOfDrawing P).push (P.diagram.strand ρ σ) (R.side ρ σ) = _
      rw [← e1, ← e3, hside, push_flatVector hΦ hp hpz]
    have hvel : (T.velocity e t : E3) = a • Φ.push (1, 0, z) (0, 0, 1) := by
      refine (R.velocity_embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty ht).trans ?_
      show (chartOfDrawing P).push (P.diagram.strand ρ σ) (P.diagram.dirVel ρ σ) = _
      rw [← e1, ← e2, hav]
    refine Prod.ext ?_ (Prod.ext (Bundle.TotalSpace.ext hcurve (heq_of_eq ?_)) ?_)
    · exact (R.strandColour_embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty e).trans
        (hcol ρ s hs hB)
    · refine ((hid _ _).trans hband).trans ?_
      show _ = mfderiv (𝓡 3) (𝓡 3) (spaceMap Φ) !₂[1, 0, z] (planeFraming !₂[0, 0, 1])
      rw [mfderiv_spaceMap hΦ]
      simp [coords_symm_apply, planeFraming]
      rfl
    · show _ = (fun c : ℝ => c •
        (mfderiv (𝓡 3) (𝓡 3) (spaceMap Φ) !₂[1, 0, z] (!₂[0, 0, 1] : E3) : E3)) '' Ioi 0
      rw [mfderiv_spaceMap hΦ]
      refine (congrArg (fun v : E3 => (fun c : ℝ => c • v) '' Ioi 0)
        ((hid _ _).trans hvel)).trans ((image_smul_smul_Ioi _ ha).trans ?_)
      simp [coords_symm_apply]
      rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨e, t, ht, hB, rfl⟩
    obtain ⟨z, hz, -, h⟩ := key e t ht hB
    exact ⟨_, ⟨z, hz, rfl⟩, h.symm⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨ρ, s, hs, he⟩ := hcover z hz
    obtain ⟨e, t, ht, hρ, hts⟩ :=
      R.exists_strand_embedded Λ hψ P.support_subset_nhd P.diagram.not_isFree_empty ρ hs
    have hc : T.curve e t = spaceMap Φ !₂[1, 0, z] := by
      rw [hC, hρ, hts, he]
    have hB : T.curve e t ∈ B :=
      hc ▸ ⟨_, ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa using hz⟩, rfl⟩
    obtain ⟨z', hz', hc', h⟩ := key e t ht hB
    have hzz : z' = z := by
      simpa using congrArg (fun x : E3 => x 2) (injective_spaceMap hΦ (hc'.symm.trans hc))
    subst hzz
    exact ⟨e, t, ht, hB, h.symm⟩

end CGP.ModelBox

end

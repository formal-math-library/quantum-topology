/-
The Y-graph with twisted leaves in the open box of the cube.
-/
import Canon.Lemmas.Clasper.TwistedY
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.SphereEdge
import Canon.Lemmas.Clasper.TorusY.Footprint
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph

/-!
# The twisted Y-graph in the open box

The Y-clasper with twisted leaves of the model space is bounded, so a dilation carries it into the
open box under the patch of the cube.

## Main definitions and results

* `FiniteTypeFoundations.twistedYModel`: the clasper in the model space.
* `FiniteTypeFoundations.boxScale`: the dilation into three-space.
* `FiniteTypeFoundations.exists_clasper_openBox`: a bounded clasper of the model space, dilated
  into the open box.
* `FiniteTypeFoundations.exists_twisted_yGraph_openBox`: its Y-graph in the open box, whose solid
  tori are the dilated ones.
-/

open Clasper Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The Y-clasper with twisted leaves in the model space `ℝ × ℂ`. -/
def twistedYModel : GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex) (∅ : Set (ℝ × ℂ)) where
  numLeaves := 3
  numDiskLeaves := 0
  numNodes := 1
  numEdges := 3
  leaf := fun k => flatYChart (Sum.inl k) '' (leafTwist '' stdAnnulus)
  diskLeaf := fun d => d.elim0
  node := fun _ => stdDisc
  edge := fun k => slotRot k '' stdBand
  exists_atlas' := ⟨flatYEnds, fun _ => false, twistedYChart, isAtlas_twistedYChart⟩

/-- The solid tori of the twisted Y-clasper of the model space. -/
def twistedYTube (y : Fin 3 × Bool) : ℝ × ℂ → ℝ × ℂ :=
  placeTube twistedYChart discCompress (flatYEnds.symm y)

/-- The surface of the clasper in the model space is connected. -/
theorem isConnected_twistedYModel_carrier : IsConnected twistedYModel.carrier := by
  have h := isConnected_twistedY_carrier
  have e : twistedY.carrier = modelToSphere '' twistedYModel.carrier := by
    rw [twistedY, GraphClasper.carrier_map]
    rfl
  rw [e] at h
  exact ⟨h.nonempty.of_image,
    (isEmbedding_modelToSphere.isInducing.isPreconnected_image).1 h.isPreconnected⟩

/-- The charts of the clasper stay in a bounded region of the model space. -/
theorem abs_twistedYChart_le (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    |(twistedYChart c p).1| ≤ 1 ∧ ‖(twistedYChart c p).2‖ ≤ 20 := by
  have hdisk : ∀ q ∈ diskLeafDomain, |q.1| ≤ 1 ∧ ‖q.2‖ ≤ 7 := by
    rintro q (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1.le, by linarith⟩
    · refine ⟨h1.le, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
      rw [abs_of_pos h2]
      linarith
  rcases c with k | d | v
  · have hq := hdisk _ (leafTwist_mem (show p ∈ leafDomain from hp)).1.1
    show |(slotRot k (stdFlip false (leafTwist p))).1| ≤ 1 ∧
      ‖(slotRot k (stdFlip false (leafTwist p))).2‖ ≤ 20
    refine ⟨by simpa [slotRot, stdFlip] using hq.1, ?_⟩
    simp only [slotRot, stdFlip, Bool.false_eq_true, if_false, norm_mul,
      TorusY.norm_slotDir_eq_one, one_mul]
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith [hq.2]
  · exact d.elim0
  · show |p.1| ≤ 1 ∧ ‖p.2‖ ≤ 20
    rcases (show p ∈ nodeDomain from hp) with ⟨h1, h2⟩ | h
    · exact ⟨h1.le, by linarith⟩
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
      have hq' := hdisk q (Or.inr hq)
      refine ⟨hq'.1, ?_⟩
      simp only [slotRot, norm_mul, TorusY.norm_slotDir_eq_one, one_mul]
      linarith [hq'.2]

/-- The centre of the open box. -/
def boxCentre : Space := !₂[0, 3 / 4, 1 / 2]

/-- The dilation of the model space into three-space, about the centre of the open box. -/
def boxScale (p : ℝ × ℂ) : Space := (100⁻¹ : ℝ) • modelToEuclidean p + boxCentre

/-- The dilation is smooth. -/
theorem contDiff_boxScale : ContDiff ℝ ∞ boxScale :=
  ((modelToEuclidean.contDiff (n := ∞)).const_smul (100⁻¹ : ℝ)).add contDiff_const

/-- The dilation is injective. -/
theorem injective_boxScale : Function.Injective boxScale := fun p q h =>
  modelToEuclidean.injective (smul_right_injective Space (by norm_num : (100⁻¹ : ℝ) ≠ 0)
    (add_right_cancel h))

/-- The dilation preserves the orientations. -/
theorem preserves_boxScale :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.euclidean 3) boxScale := by
  intro p
  let F : Space → Space := fun q => (100⁻¹ : ℝ) • q + boxCentre
  have hd : ∀ z, HasFDerivAt F ((100⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Space) z := fun z =>
    ((hasFDerivAt_id z).const_smul (100⁻¹ : ℝ)).add_const boxCentre
  have hF : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) F
      (modelToEuclidean p) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(hd _).fderiv, ContinuousLinearMap.det]
    simp [LinearMap.det_smul]
  show Manifold.Orientation.PreservesAt _ _ (F ∘ modelToEuclidean) p
  exact Manifold.Orientation.PreservesAt.comp (g := F) (f := modelToEuclidean) hF
    (preserves_modelToEuclidean p)
    ((hd _).differentiableAt.mdifferentiableAt)
    ((modelToEuclidean.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

/-- The dilated clasper lies in the open box. -/
theorem boxScale_mem_openBox {p : ℝ × ℂ} (h1 : |p.1| ≤ 1) (h2 : ‖p.2‖ ≤ 20) :
    boxScale p ∈ openBox := by
  have e : modelToEuclidean p = !₂[p.1, p.2.re, p.2.im] := by
    conv_lhs => rw [show p = p.1 • Manifold3.realComplexBasis 0 +
      p.2.re • Manifold3.realComplexBasis 1 + p.2.im • Manifold3.realComplexBasis 2 by
        simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
          Manifold3.realComplexBasis_two, Prod.ext_iff]]
    simp only [map_add, map_smul, modelToEuclidean_basis]
    ext i
    fin_cases i <;> simp
  have hre := abs_le.1 ((Complex.abs_re_le_norm p.2).trans h2)
  have him := abs_le.1 ((Complex.abs_im_le_norm p.2).trans h2)
  have h := abs_le.1 h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [boxScale, boxCentre, e] <;> linarith

/-- A connected clasper of the model space with solid tori in the region `|h| ≤ 1`, `‖ζ‖ ≤ 20`
gives one in the open box with the same numbers of pieces, whose solid tori are the dilated
ones. -/
theorem exists_clasper_openBox
    (G₁ : GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex) (∅ : Set (ℝ × ℂ))) {U : Set (ℝ × ℂ)}
    {τ : Fin G₁.numEdges × Bool → ℝ × ℂ → ℝ × ℂ} (hcon : IsConnected G₁.carrier)
    (hT : G₁.IsSurgeryTube U τ) (hU : ∀ p ∈ U, |p.1| ≤ 1 ∧ ‖p.2‖ ≤ 20)
    (hτ : ∀ y q, τ y q ∈ U) :
    ∃ (G : GraphClasper boxOrientation (∅ : Set openBox)) (hG : G.numEdges = G₁.numEdges)
      (V : Set openBox) (κ : Fin G.numEdges × Bool → ℝ × ℂ → openBox),
      G.numLeaves = G₁.numLeaves ∧ G.numDiskLeaves = G₁.numDiskLeaves ∧
        G.numNodes = G₁.numNodes ∧ IsConnected G.carrier ∧ G.IsSurgeryTube V κ ∧
        ∀ y q, (κ y q : Space) = boxScale (τ (Fin.cast hG y.1, y.2) q) := by
  let G₀ := G₁.map (Manifold.Orientation.euclidean 3) (∅ : Set Space) boxScale
    contDiff_boxScale.contMDiff injective_boxScale preserves_boxScale
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)
  have hT₀ : G₀.IsSurgeryTube _ _ := hT.map (o' := Manifold.Orientation.euclidean 3)
    contDiff_boxScale.contMDiff injective_boxScale preserves_boxScale
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)
  have hsub : boxScale '' U ⊆ openBox := by
    rintro _ ⟨q, hq, rfl⟩
    exact boxScale_mem_openBox (hU q hq).1 (hU q hq).2
  refine ⟨G₀.restrictOpens openBox (hT₀.exists_isAtlas_of_subset hsub), rfl, _, _,
    rfl, rfl, rfl, ?_, hT₀.restrictOpens hsub, fun y q => ?_⟩
  · have hC : G₁.carrier ⊆ _ := hT.carrier_subset_tube
    have e : G₀.carrier = boxScale '' G₁.carrier := GraphClasper.carrier_map _ _ _ _ _ _
    have hpre : IsConnected (Subtype.val ⁻¹' G₀.carrier : Set openBox) := by
      rw [e]
      refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      · obtain ⟨z, hz⟩ := hcon.nonempty
        exact ⟨⟨boxScale z, hsub ⟨z, hC hz, rfl⟩⟩, z, hz, rfl⟩
      · have e' : (Subtype.val : openBox → Space) '' (Subtype.val ⁻¹'
            (boxScale '' G₁.carrier)) = boxScale '' G₁.carrier :=
          image_preimage_eq_of_subset fun q hq => ⟨⟨q, hsub (image_mono hC hq)⟩, rfl⟩
        exact Eq.subst (motive := IsPreconnected) e'.symm
          (hcon.isPreconnected.image _ contDiff_boxScale.continuous.continuousOn)
    exact Eq.subst (motive := IsConnected) (GraphClasper.carrier_restrictOpens G₀ _).symm hpre
  · exact coe_opensLift (hsub ⟨_, hτ _ q, rfl⟩)

/-- The open box holds a Y-graph whose solid tori are those of the twisted Y-clasper, dilated. -/
theorem exists_twisted_yGraph_openBox :
    ∃ (G : GraphClasper boxOrientation (∅ : Set openBox)) (hG : G.numEdges = 3) (U : Set openBox)
      (κ : Fin G.numEdges × Bool → ℝ × ℂ → openBox), G.IsYGraph ∧ G.IsSurgeryTube U κ ∧
        ∀ y q, (κ y q : Space) = boxScale (twistedYTube (Fin.cast hG y.1, y.2) q) := by
  have hT : twistedYModel.IsSurgeryTube (⋃ c, twistedYChart c '' chartDomain c) twistedYTube :=
    ⟨flatYEnds, fun _ => false, twistedYChart, isAtlas_twistedYChart, rfl, fun x t w hw =>
      (congrArg (fun z => placeTube twistedYChart discCompress z (t, w))
        (flatYEnds.symm_apply_apply x)).trans
          (placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw)⟩
  obtain ⟨G, hG, U, κ, hl, hd, hn, hc, hκ, hval⟩ := exists_clasper_openBox twistedYModel
    isConnected_twistedYModel_carrier hT
    (fun p hp => by
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact abs_twistedYChart_le c hq)
    fun y q => mem_iUnion.2 ⟨endConstituent (flatYEnds.symm (y : Fin 3 × Bool)), _,
      slotRot_stdTube_discMap_mem isDiscCompression_discCompress _ q, rfl⟩
  exact ⟨G, hG, U, κ, ⟨hn, hl, hd, hc⟩, hκ, hval⟩

end FiniteTypeFoundations

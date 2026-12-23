/-
Lemmas only: the signs of the discs of the model of a stabilised diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitSign
import Canon.Lemmas.FloerAnalysis.Stab.ModelRegular

/-!
# Signs of the discs of the model

The model of a stabilised diagram is the diagram together with two circles in a band that meet
at the centre of a coordinate, and a split path whose cut-off is one near their crossing is there
the path of the diagram times `i`.  Hence the systems along split paths give a regular disc of the
diagram and the disc with the crossing added one sign.

## Main results

* `FarFloer.Signs.exists_systems_hasDiskSign_model`: the signs.
-/

open Set Metric Topology Filter Function HeegaardFloer SymmetricProductSpace FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.Orientation
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A : AnalyticData D} {χ : ModelSurface c → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (hc hdis) in
/-- **The signs of the discs of the model.**  Some systems of orientations of the diagram and of
its model give a regular disc and the disc with the crossing added, for the split path, one
sign. -/
theorem exists_systems_hasDiskSign_model (hp : 2 < p) (hp' : p ≠ ⊤)
    (A' : AnalyticData (modelDiagram D c hc hdis))
    (hχ1 : ∀ᶠ e in 𝓝 (newMap c (AngleTorus.mk 1 1)), χ e = 1)
    (hsplit : ∀ J, A.IsPath J → A'.IsPath
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J)) :
    ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)))
      (o' : CoherentOrientation {K | A'.IsPath K}
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))),
      ∀ J, A.IsPath J → ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y)
        (φ' : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
          (modelGenerator hc hdis y).1)
        (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (ε : ℤ),
        (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ,
          TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) y u) →
        (∀ u ∈ O, ∀ q, ∀ a ∈ points (u q), a ∈ (oldPiece c).source) →
        glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O ∈
          unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ)
            (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J)
            (torus (range ∘ (modelDiagram D c hc hdis).lower))
            (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
            (modelGenerator hc hdis y).1 φ' →
        o.HasDiskSign J φ O ε →
          o'.HasDiskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y)
            (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) φ'
            (glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O) ε := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hband : ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
      range (newMap c ∘ δ) ⊆ torusBand c := fun hδ =>
    range_subset_iff.2 fun t => newMap_mem_torusBand c hc (hδ t)
  have hcirc : range (newMap c ∘ torusLower) ∩ range (newMap c ∘ torusUpper) =
      {newMap c (AngleTorus.mk 1 1)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩)
    rintro _ ⟨⟨t, rfl⟩, s, hs⟩
    have h := (newMap c).injOn (torusCircles_subset_source c hc (Or.inr ⟨s, rfl⟩))
      (torusCircles_subset_source c hc (Or.inl ⟨t, rfl⟩)) hs
    obtain rfl : (1 : Circle) = t := congrArg Prod.fst h
    exact rfl
  have hl :=
    ((modelDiagram D c hc hdis).lower_isSmoothEmbedding (Fin.last D.d)).isEmbedding.injective
  have hu :=
    ((modelDiagram D c hc hdis).upper_isSmoothEmbedding (Fin.last D.d)).isEmbedding.injective
  have hls' := (modelDiagram D c hc hdis).contMDiff_lower (Fin.last D.d)
  have hus' := (modelDiagram D c hc hdis).contMDiff_upper (Fin.last D.d)
  have hlv := (modelDiagram D c hc hdis).isCurveFamily_lower.velocity_ne_zero (Fin.last D.d)
  have huv := (modelDiagram D c hc hdis).isCurveFamily_upper.velocity_ne_zero (Fin.last D.d)
  simp only [modelDiagram, modelCircles, Fin.snoc_last] at hl hu hls' hus' hlv huv
  obtain ⟨φ, hφ, -⟩ := exists_crossingCoord_model (hc := hc) isOpen_univ (mem_univ _)
  obtain ⟨o, o', ho⟩ := exists_splitOrientations D.d_pos hp hp' (contMDiffOn_oldPiece c).1
    (contMDiffOn_oldPiece c).2 (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper
    hls hus hls' hus' hl
    hu hlv huv (hband fun t => (mk_notMem_torusCoord_source t).1)
    (hband fun t => (mk_notMem_torusCoord_source t).2) hcirc hφ
    (torus_modelCircles D.lower torusLower) (torus_modelCircles D.upper torusUpper)
    (𝒥 := {K | A.IsPath K}) (𝒥' := {K | A'.IsPath K})
    (fun _ h => isTamedPath_of_isPath h) fun _ h => isTamedPath_of_isPath h
  refine ⟨o, o', fun J hJ x y φ φ' O ε hreg hs hO' hO => ?_⟩
  obtain ⟨-, ⟨u₀, hu₀, rfl⟩, u, huO, -⟩ := id hO
  have hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ := by
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq huO
    exact translate_mem_moduliSpace hu₀ τ
  obtain ⟨w₀, hw₀, hwO⟩ := id hO'
  have hwmem := mem_image_of_mem (glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1))) huO
  obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (hwO.le hwmem)
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J, hJ⟩ u
    ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1
  refine ho J _ (fun s q z => Scaling.scaledPath (fun _ _ => χ q) J s z) 0 0 {q | χ q = 1}
    (hsplit J hJ) (isStraightJoining_const A.toNearlySymmetricData hJ 0)
    (isStraightJoining_const A'.toNearlySymmetricData (hsplit J hJ) 0) ?_ hχ1 ?_ x y φ _ _ φ' u _ _
    ε hu hsm hends (hreg u hu) (hs u huO) (coe_modelGenerator x) (coe_modelGenerator y)
    (hτ ▸ translate_mem_moduliSpace hw₀ τ) hO huO hO' hwmem
  · intro s _ q hq v τ
    exact splitPath_apply (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
      (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2 (χ := χ) (J := J) s (x := q.1)
      (e := q.2) ((mem_splitChart_source _ _ _).2 hq) v τ
  · intro s hs q hq z
    have hT := isTamedPath_of_isPath hJ
    show Scaling.scaleToI (χ q) (GLUB.flatPath J s z) = J s z
    rw [show χ q = 1 from hq]
    exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hT.1.1 s hs z v)
      (hT.isUnit_flatPath hs (t := 1) (right_mem_Icc.2 zero_le_one) z).1

end FarFloer.Signs

end

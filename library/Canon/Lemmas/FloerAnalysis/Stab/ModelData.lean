/-
Analytic data of the model of a stabilised diagram, with split paths.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.Stab.ModelMarked
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces
import Canon.Lemmas.FloerAnalysis.Stab.SplitData
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric

/-!
# Analytic data of the model

Analytic data of a diagram whose open set contains every tuple with a point in the unit disc about
the point of the connected sum give analytic data of the model for which the split paths of its
paths are paths.

## Main definitions

* `FloerAnalysis.Stab.modelNearDiagonal`: the open set of the model.

## Main results

* `FloerAnalysis.Stab.exists_modelData`: the data and the cut-off.
-/

open Set Metric Topology SymmetricProductSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

section Pieces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The open set of the split paths in the model. -/
def modelNearDiagonal {d : ℕ} (V : Set (SymmetricProductSpace X d)) :
    Set (SymmetricProductSpace (ModelSurface c) (d + 1)) :=
  splitNearDiagonal (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) (oldCore c)
    (torusCore c) V

/-- The old core lies in the old piece. -/
theorem oldCore_subset_source : oldCore c ⊆ (oldPiece c).source := by
  rw [oldPiece_source]
  exact compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num)))

omit [RiemannSurface X] in
/-- The torus core lies in the band. -/
theorem torusCore_subset_band (hc : (c.coord 0).target = ball 0 4) :
    torusCore c ⊆ torusBand c := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, ⟨?_, fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)⟩, rfl⟩
  rw [newMap_source c hc]
  exact fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)

end Pieces

variable (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

/-- The sets of the circles of a family of the model. -/
theorem range_comp_modelCircles (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus) :
    (range ∘ modelCircles D c γ δ : Fin (D.d + 1) → Set (ModelSurface c)) =
      Fin.snoc (fun i => oldPiece c '' range (γ i)) (newMap c '' range δ) := by
  funext i
  refine i.lastCases ?_ fun k => ?_ <;> simp [modelCircles, range_comp, coe_oldPiece]

/-- The union of all circles of the model. -/
theorem iUnion_circles_model :
    ⋃ k, (range ∘ modelCircles D c D.lower torusLower) k ∪
        (range ∘ modelCircles D c D.upper torusUpper) k =
      oldMap c '' (⋃ k, range (D.lower k) ∪ range (D.upper k)) ∪
        newMap c '' (range torusLower ∪ range torusUpper) := by
  rw [iUnion_union_distrib]
  show (⋃ k, range (modelCircles D c D.lower torusLower k)) ∪
      (⋃ k, range (modelCircles D c D.upper torusUpper k)) = _
  rw [iUnion_range_modelCircles, iUnion_range_modelCircles, iUnion_union_distrib, image_union,
    image_union, union_union_union_comm]

include hc hdis in
/-- **Analytic data of the model.**  Data of `D` whose open set contains every tuple with a point
off the old core give data of the model with the split open set, and a cut-off that is one near
the new circles, for which the split path of every path is a path. -/
theorem exists_modelData (A : AnalyticData D)
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) :
    ∃ (A' : AnalyticData (modelDiagram D c hc hdis)) (χ : ModelSurface c → ℝ),
      A'.marked = modelMarked c A.marked ∧
      A'.nearDiagonal = modelNearDiagonal c A.nearDiagonal ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∉ torusCore c, χ e = 0) ∧
      (∀ᶠ e in 𝓝ˢ (newMap c '' (range torusLower ∪ range torusUpper)), χ e = 1) ∧
      ∀ J, A.IsPath J → A'.IsPath
        (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) := by
  obtain ⟨J₀, ⟨hBf, hBoff, hVo, hVd, hVB, -, hg⟩, hJ₀⟩ := A.exists_isNearlySymmetric
  have hdis₀ : Disjoint (c.coord 0).source (⋃ k, range (D.lower k) ∪ range (D.upper k)) := by
    rw [iUnion_union_distrib]
    exact hdis.mono_right fun x hx => Or.inl hx
  obtain ⟨hfh, hfh'⟩ := contMDiffOn_oldPiece c
  have hK₀ := isCompact_oldCore c hc
  have hK₁ := isCompact_torusCore c hc
  have hK₀f := oldCore_subset_source c
  have hK₁W := torusCore_subset_band c hc
  have : CompactSpace (ModelSurface c) := (isOfType_modelSurface c D.isOfType).compactSpace
  obtain ⟨g', hg', hgf⟩ :=
    exists_hermitianMetric_agreeing (oldPiece c) hfh hfh' A.metric hg hK₀ hK₀f
  have hTl : newMap c '' range torusLower ⊆ interior (torusCore c) :=
    image_subset_interior_torusCore c hc disjoint_torusCoord_source.1
  have hTu : newMap c '' range torusUpper ⊆ interior (torusCore c) :=
    image_subset_interior_torusCore c hc disjoint_torusCoord_source.2
  have hTs : Disjoint (torusCoordinates.coord 0).source (range torusLower ∪ range torusUpper) :=
    disjoint_union_right.2 disjoint_torusCoord_source
  have hTsrc : range torusLower ∪ range torusUpper ⊆ (newMap c).source :=
    torusCircles_subset_source c hc
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_cutoff (S' := ModelSurface c) (K := torusCore c)
    ((isClosed_torusCircles.1.union isClosed_torusCircles.2).isCompact.image_of_continuousOn
      ((newMap c).continuousOn.mono hTsrc)).isClosed
    (by rw [image_union]; exact union_subset hTl hTu)
  have hfinite : (modelMarked c A.marked).Finite := ((hBf.sdiff).image _).insert _
  have hoff : Disjoint (modelMarked c A.marked)
      (⋃ k, (range ∘ modelCircles D c D.lower torusLower) k ∪
        (range ∘ modelCircles D c D.upper torusUpper) k) := by
    rw [iUnion_circles_model]
    exact disjoint_modelMarked c hc hdis₀ hBoff hTs
  have hB₀ : ∀ x : SymmetricProductSpace D.Surface D.d, (∀ p ∈ points x, p ∈ oldCore c) →
      (∃ p ∈ points x, oldPiece c p ∈ modelMarked c A.marked) → x ∈ A.nearDiagonal := by
    rintro x hx ⟨p, hp, h | ⟨b, hb, hbp⟩⟩
    · obtain ⟨⟨hos, hcs⟩, hval⟩ := neck_coord c hc
      have := (oldMap c).injOn (oldPiece_source_subset c (hK₀f (hx p hp))) hos h
      exact absurd (hx p hp) ((notMem_oldCore_iff c hc).2 ⟨this ▸ hcs, by rw [this, hval]; norm_num⟩)
    · have hbs : b ∈ (oldMap c).source := by rw [oldMap_source]; exact notMem_small_disc c hb.2
      have := (oldMap c).injOn hbs (oldPiece_source_subset c (hK₀f (hx p hp))) hbp
      subst this
      obtain ⟨q, rfl⟩ := mk_surjective x
      obtain ⟨k, hk⟩ := mem_points_mk.1 hp
      exact hVB ⟨q, ⟨k, by rw [hk]; exact hb.1⟩, rfl⟩
  have hmain := fun (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric J) =>
    isNearlySymmetric_splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
      hK₀f hK₁W hVd hAV hfh hfh' hK₀ hK₁ hVo hg hg' hgf hJ hχ hχI hχ0
      (a := fun i => range (D.lower i)) (b := fun i => range (D.upper i)) hTl hTu
      A.disjoint_closure hfinite
      (by rw [← range_comp_modelCircles, ← range_comp_modelCircles]; exact hoff)
      (disjoint_modelMarked_torusCore c hc A.marked) hB₀ (s := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨hns, hcl⟩ := hmain (fun _ => J₀) hJ₀
  rw [← range_comp_modelCircles, ← range_comp_modelCircles] at hns hcl
  have hmeet : MeetsEveryRegion (range ∘ modelCircles D c D.lower torusLower)
      (range ∘ modelCircles D c D.upper torusUpper) (modelMarked c A.marked) := by
    intro p hp
    rw [iUnion_circles_model] at hp ⊢
    exact exists_modelMarked_mem_component c hc
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1.union (D.isClosed_circles i).2)
      hdis₀ (isClosed_torusCircles.1.union isClosed_torusCircles.2) hTs
      isPreconnected_compl_torusCircles A.meetsEveryRegion hp
  refine ⟨{ marked := modelMarked c A.marked
            nearDiagonal := modelNearDiagonal c A.nearDiagonal
            metric := g'
            isData := hns.1
            meetsEveryRegion := hmeet
            disjoint_closure := hcl
            w_mem := fun m => Or.inr ⟨D.w m, ⟨A.w_mem m, (notMem_coord_source D c hdis).2.2 m⟩,
              rfl⟩ },
    χ, rfl, rfl, hχ, hχI, hχ0, hχ1, fun J hJ => ?_⟩
  exact isNearlySymmetricPathFor_splitPath (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hfh hfh' hK₀ hK₀f hK₁ hK₁W hVd hAV hg hJ hχ hχI hχ0 hg' hgf

end FloerAnalysis.Stab

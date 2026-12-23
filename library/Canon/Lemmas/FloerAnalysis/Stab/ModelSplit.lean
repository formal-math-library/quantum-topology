/-
The model of a stabilised diagram and a split path form a split pair.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.AppendIndex
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces
import Canon.Lemmas.FloerAnalysis.Stab.SplitPathDiscs
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit.Basic
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs.Basic

/-!
# The split pair of the model

When the point of the connected sum lies in the region of a basepoint, the points of the model
off its two product pieces lie in the region of that basepoint.  So a split path makes the
diagram and its model a split pair, and the two hat differentials have the same coefficients at
corresponding generators.

## Main results

* `FloerAnalysis.Stab.exists_mem_component_neck`: the regions at the neck.
* `FloerAnalysis.Stab.isSplitPair_model`: the split pair.
* `FloerAnalysis.Stab.hatDifferential_model_apply`: equal coefficients.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- The circles of a family of the model, numbered from the new one. -/
theorem range_modelCircles (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus)
    (i : Fin (D.d + 1)) :
    range (modelCircles D c γ δ i) = (Fin.cons (range (newMap c ∘ δ))
      (fun j => oldPiece c '' range (γ j)) : _ → Set (ModelSurface c)) (finRotate (D.d + 1) i) := by
  refine i.lastCases ?_ fun j => ?_
  · simp [modelCircles]
  · simp [modelCircles, Fin.coeSucc_eq_succ, range_comp, coe_oldPiece]

omit hdis in
include hc in
/-- For closed sets of the old surface and of the torus the neck lies in the component of every
point that shares one with the point of the connected sum, when a connected open set of the torus
off the new set contains the coordinate disc at the puncture. -/
theorem mem_component_neck {Cv : Set D.Surface} (hCvc : IsClosed Cv)
    (hCvd : Disjoint (c.coord 0).source Cv) {x₀ : D.Surface} (hx₀ : x₀ ∉ (c.coord 0).source)
    (hx₀c : c.point 0 ∈ connectedComponentIn Cvᶜ x₀) {T P : Set AngleTorus}
    (hPo : IsOpen P) (hPc : IsPreconnected P) (hPs : (torusCoordinates.coord 0).source ⊆ P)
    (hP : Disjoint P T) {p : ModelSurface c} (hp : p ∉ (oldPiece c).target ∪ torusBand c) :
    p ∈ connectedComponentIn (oldMap c '' Cv ∪ newMap c '' T)ᶜ (oldMap c x₀) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set R := connectedComponentIn Cvᶜ x₀ with hR
  have hcR : (c.coord 0).source ⊆ R := by
    rw [hR, connectedComponentIn_eq hx₀c]
    refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0) fun x hx hU =>
      Set.disjoint_left.1 hCvd hx hU
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  have hwR : x₀ ∈ R :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hx₀c⟩)
  have hCvs : ∀ x ∈ Cv, x ∈ (oldMap c).source ∧ x ∉ (c.coord 0).source := fun x hx => by
    have h := Set.disjoint_right.1 hCvd hx
    rw [oldMap_source]
    exact ⟨notMem_small_disc c h, h⟩
  set P₁ := oldMap c '' (R \ (c.coord 0).symm '' closedBall 0 (1 / 4)) with hP₁
  set P₂ := newMap c '' (P \
    (torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4)) with hP₂
  have hP₁c : IsPreconnected P₁ :=
    (isPreconnected_sdiff_disc (c.coord 0) hc (by norm_num) (by norm_num)
      hCvc.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn hcR).image _
      ((oldMap c).continuousOn.mono fun x hx => by rw [oldMap_source]; exact hx.2)
  have hTd : Disjoint (torusCoordinates.coord 0).source T := hP.mono_left hPs
  have hP₂c : IsPreconnected P₂ :=
    (isPreconnected_sdiff_disc (torusCoordinates.coord 0) torusCoordinates_target
      (by norm_num) (by norm_num) hPo hPc hPs).image _
      ((newMap c).continuousOn.mono fun y hy => by rw [newMap_source c hc]; exact hy.2)
  have hP₁U : P₁ ⊆ (oldMap c '' Cv ∪ newMap c '' T)ᶜ := by
    rintro _ ⟨x, ⟨hxR, hxd⟩, rfl⟩ h
    have hxs : x ∈ (oldMap c).source := by rw [oldMap_source]; exact hxd
    rcases h with ⟨x', hx', he⟩ | h
    · exact connectedComponentIn_subset _ _ hxR ((oldMap c).injOn (hCvs x' hx').1 hxs he ▸ hx')
    · exact oldMap_notMem_newMap_image c hxs hTd hc h
  have hP₂U : P₂ ⊆ (oldMap c '' Cv ∪ newMap c '' T)ᶜ := by
    rintro _ ⟨y, ⟨hyC, hyd⟩, rfl⟩ h
    have hys : y ∈ (newMap c).source := by rw [newMap_source c hc]; exact hyd
    rcases h with ⟨x, hx, he⟩ | ⟨y', hy', he⟩
    · exact (hCvs x hx).2 (coord_of_oldMap_eq_newMap c (hCvs x hx).1 hys he).1
    · refine Set.disjoint_left.1 hP hyC ((newMap c).injOn ?_ hys he ▸ hy')
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (Set.disjoint_right.1 hTd hy')
  -- a point of the neck in both
  have h1 : (1 : ℂ) ∈ (c.coord 0).target := by rw [hc]; simp
  have hns : (c.coord 0).symm 1 ∈ (c.coord 0).source := (c.coord 0).map_target h1
  have hnd : (c.coord 0).symm 1 ∉ (c.coord 0).symm '' closedBall 0 (1 / 4) := by
    rintro ⟨v, hv, he⟩
    rw [(c.coord 0).symm.injOn
      (show v ∈ (c.coord 0).target by rw [hc]; exact closedBall_subset_ball (by norm_num) hv) h1 he,
      mem_closedBall_zero_iff, norm_one] at hv
    norm_num at hv
  have hno : (c.coord 0).symm 1 ∈ (oldMap c).source := by rw [oldMap_source]; exact hnd
  have hn₁ : oldMap c ((c.coord 0).symm 1) ∈ P₁ := ⟨_, ⟨hcR hns, hnd⟩, rfl⟩
  have hn₂ : oldMap c ((c.coord 0).symm 1) ∈ P₂ := by
    have hnt := oldMap_mem_newMap_target c hno hns
    obtain ⟨-, -, hys, -⟩ := coord_of_oldMap_eq_newMap c hno ((newMap c).map_target hnt)
      ((newMap c).right_inv hnt).symm
    exact ⟨_, ⟨hPs hys, by simpa [newMap_source c hc] using (newMap c).map_target hnt⟩,
      (newMap c).right_inv hnt⟩
  obtain ⟨y, hy, hyc, rfl⟩ := exists_newMap_eq c hc hp
  refine (IsPreconnected.union _ hn₁ hn₂ hP₁c hP₂c).subset_connectedComponentIn
    (Or.inl ⟨x₀, ⟨hwR, notMem_small_disc c hx₀⟩, rfl⟩) (union_subset hP₁U hP₂U)
    (Or.inr ⟨y, ⟨hPs hyc, by rw [newMap_source c hc] at hy; exact hy⟩, rfl⟩)

variable (hreg : ∃ m, c.point 0 ∈
  connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))

include hc hdis hreg

/-- The points off the old piece lie in the region of a basepoint. -/
theorem exists_mem_component_old {p : D.Surface} (hp : p ∉ (oldPiece c).source) :
    ∃ m, p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) := by
  obtain ⟨m, hm⟩ := hreg
  refine ⟨m, connectedComponentIn_eq hm ▸ coord_source_subset_component (hc := hc) (hdis := hdis) ?_⟩
  exact not_not.1 fun h => hp (mem_oldPiece_source c hc h)

/-- The points of the model off both pieces lie in the region of a basepoint, when a connected
open set of the torus off the two new circles contains the coordinate disc at the puncture. -/
theorem exists_mem_component_neck {δ δ' : Circle → AngleTorus} {P : Set AngleTorus}
    (hPo : IsOpen P) (hPc : IsPreconnected P) (hPs : (torusCoordinates.coord 0).source ⊆ P)
    (hP : Disjoint P (range δ ∪ range δ')) {p : ModelSurface c}
    (hp : p ∉ (oldPiece c).target ∪ torusBand c) :
    ∃ m, p ∈ connectedComponentIn (⋃ j, range (modelCircles D c D.lower δ j) ∪
      range (modelCircles D c D.upper δ' j))ᶜ (oldMap c (D.w m)) := by
  obtain ⟨m, hm⟩ := hreg
  obtain ⟨hl, hu, hw⟩ := notMem_coord_source D c hdis
  refine ⟨m, ?_⟩
  have hd : Disjoint (c.coord 0).source (⋃ j, range (D.lower j) ∪ range (D.upper j)) := by
    refine Set.disjoint_right.2 fun x hx => ?_
    obtain ⟨j, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩ := mem_iUnion.1 hx
    exacts [hl j t, hu j t]
  have h := mem_component_neck (hc := hc) (isClosed_iUnion_of_finite fun j =>
    (D.isClosed_circles j).1.union (D.isClosed_circles j).2) hd (hw m) hm hPo hPc hPs hP hp
  convert h using 3
  rw [iUnion_union_distrib, iUnion_range_modelCircles, iUnion_range_modelCircles, image_union,
    iUnion_union_distrib, image_union, union_union_union_comm]

/-- The points of the stabilised model off both pieces lie in the region of a basepoint. -/
theorem exists_mem_component_model {p : ModelSurface c}
    (hp : p ∉ (oldPiece c).target ∪ torusBand c) :
    ∃ m, p ∈ connectedComponentIn (⋃ j, range (modelCircles D c D.lower torusLower j) ∪
      range (modelCircles D c D.upper torusUpper j))ᶜ (oldMap c (D.w m)) :=
  exists_mem_component_neck (hc := hc) (hdis := hdis) hreg
    (isClosed_torusCircles.1.union isClosed_torusCircles.2).isOpen_compl
    isPreconnected_compl_torusCircles
    (fun _ hy h => h.elim (Set.disjoint_left.1 disjoint_torusCoord_source.1 hy)
      (Set.disjoint_left.1 disjoint_torusCoord_source.2 hy))
    disjoint_compl_left hp

variable {K₀ : Set D.Surface} {K₁ : Set (ModelSurface c)}
  {V : Set (SymmetricProductSpace D.Surface D.d)} {χ : ModelSurface c → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **A split path makes a diagram and its model a split pair**, when the point of the connected
sum is in the region of a basepoint. -/
theorem isSplitPair_model
    (hK₀ : IsCompact K₀) (hK₀f : K₀ ⊆ (oldPiece c).source) (hK₁ : IsCompact K₁)
    (hK₁W : K₁ ⊆ torusBand c)
    (hV : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Function.Injective p} ⊆ V)
    (hVo : IsOpen V) (hVK : ∀ x, (∃ p ∈ points x, p ∉ K₀) → x ∈ V)
    (hVw : ∀ m x, D.w m ∈ points x → x ∈ V)
    (hg : ∀ (p : D.Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ p ∉ K₁, χ p = 0) (hχc : χ (newMap c (AngleTorus.mk 1 1)) = 1) :
    IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) D.w J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (modelDiagram D c hc hdis).w
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) := by
  obtain ⟨hls, hus, hws⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hAB : range (newMap c ∘ torusLower) ∩ range (newMap c ∘ torusUpper) =
      {newMap c (AngleTorus.mk 1 1)} := by
    rw [range_comp (newMap c) torusLower, range_comp (newMap c) torusUpper,
      ← ((newMap c).injOn.mono (torusCircles_subset_source c hc)).image_inter subset_union_left
        subset_union_right, range_torusLower_inter_range_torusUpper, image_singleton]
  exact isSplitPair_splitPath (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2 hK₀ hK₀f hK₁
    hK₁W hV hVo hVK hVw hg hJ hχ hχI hχ0 hχc (newMap_range_subset_torusBand c hc).1
    (newMap_range_subset_torusBand c hc).2 hAB (interior_newCircles c hc)
    (isPreconnected_torusBand_sdiff c hc)
    (fun C hC hCc => not_subset_compact_torusBand c hc hC hCc) hls hus
    (torus_modelCircles D.lower torusLower) (torus_modelCircles D.upper torusUpper)
    (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).1)
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).2)
    (fun m j => D.w_notMem_circle m j)
    (fun m j => (modelDiagram D c hc hdis).w_notMem_circle m j) hws (fun m => rfl)
    (fun p hp => exists_mem_component_old (hc := hc) (hdis := hdis) hreg hp)
    (fun p hp => exists_mem_component_model (hc := hc) (hdis := hdis) hreg hp)

omit hreg

/-- **The hat differential of the model has the coefficients of the old one**, at generators
whose counted discs are finite in number. -/
theorem hatDifferential_model_apply {J' : ℝ → ∀ x : SymmetricProductSpace (ModelSurface c) (D.d + 1),
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x}
    (h : IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) D.w J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (modelDiagram D c hc hdis).w J')
    (x y : D.Generator)
    (hfin : Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y //
          IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ},
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ.1)) :
    (modelDiagram D c hc hdis).hatDifferential J' (Finsupp.single (modelGenerator hc hdis x) 1)
        (modelGenerator hc hdis y) =
      D.hatDifferential J (Finsupp.single x 1) y := by
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  have : Finite ↥((torus (range ∘ (modelDiagram D c hc hdis).lower :
        Fin (D.d + 1) → Set (ModelSurface c)) ∩
      torus (range ∘ (modelDiagram D c hc hdis).upper :
        Fin (D.d + 1) → Set (ModelSurface c))) :
      Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))) :=
    (modelDiagram D c hc hdis).finite_generator
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hnew : newMap c (AngleTorus.mk 1 1) ∈ range (newMap c ∘ torusLower) ∧
      newMap c (AngleTorus.mk 1 1) ∈ range (newMap c ∘ torusUpper) := by
    rw [← mem_inter_iff, h.inter_eq]
    exact mem_singleton _
  exact h.isSplitAlong.single_apply_eq hnew (fun u hu hu' hs μ =>
    hasClassMaslovIndex_glueDisk_iff h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
      (modelDiagram D c hc hdis).crosses (finRotate (D.d + 1)) h.lower_new hnew.1
      hnew.2 (range_modelCircles D.lower torusLower) (range_modelCircles D.upper torusUpper)
      hls hus hs hu hu' μ)
    x.2 y.2 (modelGenerator hc hdis x).2 (modelGenerator hc hdis y).2 hfin

end FloerAnalysis.Stab

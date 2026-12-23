/-
Stated tangles whose smoothings in one column have different profiles.
-/
import Canon.Bridge.Proofs.Skein.Marked.SmoothingProfiles
import Canon.Bridge.Proofs.Skein.Marked.TangleMove
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column

/-!
# Smoothings of one crossing with different profiles are isotopic

Two stated tangles which agree outside a column and are there the vertically framed pictures of
two profiles of one smoothing are isotopic: the displacement of the cube, carried into the column
and extended by the identity, moves one onto the other and rests near the ends.

## Main results

* `Skein.MarkedBridge.isIsotopic_of_profiles`: the isotopy.
* `Skein.MarkedBridge.exists_smoothingMove`: the moved tangle, one pinned step away.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open Skein.OtherBridge (displacementBox displacementBox_subset isCompact_displacementBox)
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

/-- A column is a smooth map of space. -/
theorem contMDiff_columnChart (hψ : IsPlaneChartMap ψ) (c r : ℝ) :
    ContMDiff (𝓡 3) thickeningModel ∞ (column (ψ ∘ planePoint) c r) :=
  (hψ.smooth.comp planeProj.contDiff.contMDiff).prodMk
    (contDiff_const.add (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contMDiff

/-- The derivative of a column. -/
theorem mfderiv_columnChart (hψ : IsPlaneChartMap ψ) (c r : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) thickeningModel (column (ψ ∘ planePoint) c r) p v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡 2) (𝓡∂ 2) ψ (planePoint p) (planePoint v) : EuclideanSpace ℝ (Fin 2)),
        r * v 2) := by
  have hh : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => c + r * q 2)
      (r • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul r).const_add c
  have h1 : HasMFDerivAt (𝓡 3) (𝓡∂ 2) (ψ ∘ planeProj) p
      ((mfderiv (𝓡 2) (𝓡∂ 2) ψ (planePoint p)).comp planeProj) :=
    ((hψ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp p
      planeProj.hasFDerivAt.hasMFDerivAt
  exact DFunLike.congr_fun (h1.prodMk hh.hasMFDerivAt).mfderiv v

/-- A column is an open embedding with bijective differentials. -/
theorem isOpenEmbedding_columnChart (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) :
    Topology.IsOpenEmbedding (column (ψ ∘ planePoint) c r) ∧
      ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel (column (ψ ∘ planePoint) c r) p) := by
  have hs := contMDiff_columnChart hψ c r
  have hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel (column (ψ ∘ planePoint) c r) p) := by
    intro p
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv (𝓡 3) thickeningModel (column (ψ ∘ planePoint) c r) p
    have hi : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' := (mfderiv_columnChart hψ c r p v).symm.trans hv
      have e1 : planePoint v = 0 :=
        (hψ.bijective (planePoint p)).1 ((congrArg Prod.fst hv').trans (map_zero _).symm)
      have e2 : r * v 2 = 0 := congrArg Prod.snd hv'
      ext i
      fin_cases i
      · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e1
      · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) e1
      · exact (mul_eq_zero.1 e2).resolve_left hr
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp)).1 hi⟩
  exact ⟨.of_continuous_injective_isOpenMap hs.continuous (column_injective hψ hr)
    (isOpenMap_of_bijective_mfderiv (hs.of_le (by simp)) hbij), hbij⟩

/-- A column carries the vertical vector to the vertical framing of its points. -/
theorem tangentMap_columnChart (hψ : IsPlaneChartMap ψ) (c r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) thickeningModel (column (ψ ∘ planePoint) c r) ⟨p, vertical⟩ =
      columnPoint ψ c r p := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h0 : planePoint vertical = 0 := by
    ext i
    fin_cases i <;> simp [Canon.Skein.planePoint, vertical]
  refine (mfderiv_columnChart hψ c r p vertical).trans (Prod.ext ?_ ?_)
  · rw [h0]
    exact map_zero (mfderiv (𝓡 2) (𝓡∂ 2) ψ (planePoint p))
  · simp [vertical, columnPoint, vertPoint]

/-- The displacement of a profile onto another, at the strength of the time. -/
def profileFlow (κ : ℝ) (P Q : ℝ → ℝ) (f g : ℝ × ℝ → ℝ) (s : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q + Real.smoothTransition s • profileDisplacement κ P Q f g q

variable {κ : ℝ} {P Q : ℝ → ℝ} {f g : ℝ × ℝ → ℝ}

/-- The flow rests outside the support of the displacement. -/
theorem profileFlow_of_notMem (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∉ displacementBox) :
    profileFlow κ P Q f g s q = q := by
  simp [profileFlow, profileDisplacement_of_notMem hq]

/-- The flow starts at the identity. -/
theorem profileFlow_zero (q : EuclideanSpace ℝ (Fin 3)) : profileFlow κ P Q f g 0 q = q := by
  simp [profileFlow, Real.smoothTransition.zero]

/-- The flow ends at the displacement. -/
theorem profileFlow_one (q : EuclideanSpace ℝ (Fin 3)) :
    profileFlow κ P Q f g 1 q = q + profileDisplacement κ P Q f g q := by
  simp [profileFlow, Real.smoothTransition.one]

/-- The flow is smooth. -/
theorem IsProfile.contDiff_flow (hP : IsProfile P f) (hQ : IsProfile Q g) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => profileFlow κ P Q f g p.1 p.2 :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
    ((hP.contDiff_displacement hQ κ).comp contDiff_snd))

/-- The time is a strength. -/
theorem strength_mem (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {α β : StatedTangle F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The flow in the column moves the framed points of the picture along it. -/
theorem IsProfile.tangentMap_flow_columnPoint (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hκ : κ = 1 ∨ κ = -1) (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) (s : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ profileModel κ P f ∩ modelBox) :
    tangentMap thickeningModel thickeningModel
        (extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g s))
        (columnPoint ψ c r q) = columnPoint ψ c r (profileFlow κ P Q f g s q) := by
  obtain ⟨hemb, hbij⟩ := isOpenEmbedding_columnChart (c := c) hψ hr
  rw [← tangentMap_columnChart hψ c r q,
    ← tangentMap_columnChart hψ c r (profileFlow κ P Q f g s q)]
  refine (tangentMap_extendById (contMDiff_columnChart hψ c r) hemb hbij (hP.contDiff_flow hQ)
    isCompact_displacementBox profileFlow_of_notMem s _).trans
    (congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
  show mfderiv (𝓡 3) (𝓡 3) (profileFlow κ P Q f g s) q vertical = vertical
  rw [mfderiv_eq_fderiv]
  exact hP.fderiv_moved_vertical hQ hκ hq _

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The flow in the column is immersive at the picture. -/
theorem IsProfile.injective_mfderiv_flow (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hκ : κ = 1 ∨ κ = -1) (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) (s : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ profileModel κ P f ∩ modelBox) :
    Injective (mfderiv thickeningModel thickeningModel
      (extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g s))
      (column (ψ ∘ planePoint) c r q)) := by
  obtain ⟨hemb, hbij⟩ := isOpenEmbedding_columnChart (c := c) hψ hr
  intro a b hab
  obtain ⟨a, rfl⟩ := (hbij q).2 a
  obtain ⟨b, rfl⟩ := (hbij q).2 b
  have h : ∀ v, tangentMap thickeningModel thickeningModel
      (extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g s))
      (tangentMap (𝓡 3) thickeningModel (column (ψ ∘ planePoint) c r) ⟨q, v⟩) =
      tangentMap (𝓡 3) thickeningModel (column (ψ ∘ planePoint) c r)
        (tangentMap (𝓡 3) (𝓡 3) (profileFlow κ P Q f g s) ⟨q, v⟩) := fun v =>
    tangentMap_extendById (contMDiff_columnChart hψ c r) hemb hbij (hP.contDiff_flow hQ)
      isCompact_displacementBox profileFlow_of_notMem s ⟨q, v⟩
  have e := ((h a).symm.trans
    (congrArg (fun v => (⟨_, v⟩ : FramedPoint F)) hab)).trans (h b)
  have e' := (hbij _).1 (eq_of_heq (Bundle.TotalSpace.mk.inj e).2)
  have e'' : fderiv ℝ (profileFlow κ P Q f g s) q a = fderiv ℝ (profileFlow κ P Q f g s) q b := by
    rw [← mfderiv_eq_fderiv]
    exact e'
  rw [hP.injective_fderiv_moved hQ hκ hq (strength_mem s) e'']

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The flow in the column is a smooth family. -/
theorem IsProfile.contMDiff_flow (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) :
    ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ fun p : ℝ × (F × ℝ) =>
      extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g p.1) p.2 :=
  contMDiff_extendById (g := profileFlow κ P Q f g) (C := displacementBox)
    (contMDiff_columnChart hψ c r) (isOpenEmbedding_columnChart hψ hr).1
    (isOpenEmbedding_columnChart hψ hr).2 (hP.contDiff_flow hQ) isCompact_displacementBox
    profileFlow_of_notMem

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The flow in the column is smooth at every time. -/
theorem IsProfile.contMDiff_flow_at (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) (s : ℝ) :
    ContMDiff thickeningModel thickeningModel ∞
      (extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g s)) := by
  have h : ContMDiff thickeningModel (𝓘(ℝ).prod thickeningModel) ∞
      fun z : F × ℝ => ((s, z) : ℝ × (F × ℝ)) := contMDiff_const.prodMk contMDiff_id
  have h2 := ContMDiff.comp (f := fun z : F × ℝ => ((s, z) : ℝ × (F × ℝ)))
    (hP.contMDiff_flow (c := c) (κ := κ) hQ hψ hr) h
  simpa only [Function.comp_def] using h2

/-- The flow in the column is a move of a tangle with the picture there. -/
theorem IsProfile.isMove_flow (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hκ : κ = 1 ∨ κ = -1) (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ P f) ∅ α) (s : ℝ) :
    IsMove α.toTangle
      (extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g s)) := by
  obtain ⟨hemb, hbij⟩ := isOpenEmbedding_columnChart (c := c) hψ hK.1.ne'
  set φ : EuclideanSpace ℝ (Fin 3) → F × ℝ := column (ψ ∘ planePoint) c r
  have hcl : IsClosed (φ '' displacementBox) :=
    (isCompact_displacementBox.image hemb.continuous).isClosed
  have hnear : ∀ z ∉ φ '' displacementBox,
      extendById φ (profileFlow κ P Q f g s) =ᶠ[𝓝 z] id := fun z hz => by
    filter_upwards [hcl.isOpen_compl.mem_nhds hz] with x hx
    exact extendById_of_notMem hemb profileFlow_of_notMem hx
  have hfix : ∀ z ∉ φ '' modelBox, extendById φ (profileFlow κ P Q f g s) z = z := fun z hz =>
    (hnear z fun h => hz (image_mono displacementBox_subset h)).self_of_nhds
  have hval : ∀ q, extendById φ (profileFlow κ P Q f g s) (φ q) =
      φ (profileFlow κ P Q f g s q) := fun q => extendById_apply hemb.injective _ q
  have hbox : ∀ q ∈ profileModel κ P f ∩ modelBox, profileFlow κ P Q f g s q ∈ modelBox :=
    fun q hq => hP.moved_mem_modelBox hQ hκ hq (strength_mem s)
  -- a point of the tangle is away from the column or on the picture in it
  have himage : ∀ z ∈ α.toTangle.image,
      z ∉ φ '' modelBox ∨ ∃ q ∈ profileModel κ P f ∩ modelBox, φ q = z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hα.1, columnPiece_eq] at hw
    rcases hw with hk | ⟨q, hq, rfl⟩
    · exact .inl (hK.2.2.2.notMem_of_mem_left (mem_image_of_mem _ hk))
    · exact .inr ⟨q, hq, (proj_columnPoint q).symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hP.contMDiff_flow_at hQ hψ hK.1.ne' s
  · intro z hz z' hz' h
    rcases himage z hz with hn | ⟨q, hq, rfl⟩ <;> rcases himage z' hz' with hn' | ⟨q', hq', rfl⟩
    · rwa [hfix _ hn, hfix _ hn'] at h
    · rw [hfix _ hn, hval] at h
      exact absurd ⟨_, hbox q' hq', h.symm⟩ hn
    · rw [hfix _ hn', hval] at h
      exact absurd ⟨_, hbox q hq, h⟩ hn'
    · rw [hval, hval] at h
      exact congrArg φ (hP.injOn_moved hQ hκ (strength_mem s) hq hq' (hemb.injective h))
  · intro z hz
    rcases himage z hz with hn | ⟨q, hq, rfl⟩
    · rw [(hnear z fun h => hn (image_mono displacementBox_subset h)).mfderiv_eq, mfderiv_id]
      exact injective_id
    · exact hP.injective_mfderiv_flow hQ hκ hψ hK.1.ne' s hq
  · intro z hz hi
    rcases himage z hz with hn | ⟨q, hq, rfl⟩
    · rwa [hfix _ hn]
    · rw [hval]
      exact hψ.isInteriorPoint _
  · intro z hz
    rcases himage z hz with hn | ⟨q, hq, rfl⟩
    · rw [hfix _ hn]
      obtain ⟨w, hw, rfl⟩ := hz
      exact Tangle.height_mem_of_mem_support _ hw
    · rw [hval]
      exact height_columnPoint_mem hK (hbox q hq)
  · refine fun p => hnear _ fun h => ?_
    obtain ⟨q, -, hq⟩ := h
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hψ.isInteriorPoint _)
      ((congrArg Prod.fst hq).symm ▸ α.isTangleBand.end_boundary p.1 p.2)

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The flow in the column starts at the identity. -/
theorem extendById_flow_zero (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) (z : F × ℝ) :
    extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g 0) z = z := by
  have hemb := (isOpenEmbedding_columnChart (c := c) hψ hr).1
  by_cases h : z ∈ range (column (ψ ∘ planePoint) c r)
  · obtain ⟨q, rfl⟩ := h
    rw [extendById_apply hemb.injective, profileFlow_zero]
  · exact extend_apply' _ _ _ h

/-- The framed points moved by the flow at time one. -/
theorem IsProfile.image_flow_support (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hκ : κ = 1 ∨ κ = -1) (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ P f) ∅ α) :
    tangentMap thickeningModel thickeningModel
        (extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g 1)) '' α.support =
      K ∪ columnPiece (ψ ∘ planePoint) c r (profileModel κ Q g ∩ modelBox) := by
  obtain ⟨hemb, hbij⟩ := isOpenEmbedding_columnChart (c := c) hψ hK.1.ne'
  rw [hα.1, columnPiece_eq, columnPiece_eq, image_union]
  congr 1
  · refine (image_congr fun w hw => ?_).trans (image_id' K)
    exact tangentMap_extendById_of_notMem hemb isCompact_displacementBox profileFlow_of_notMem
      fun h => hK.2.2.2.notMem_of_mem_left (mem_image_of_mem _ hw)
        (image_mono displacementBox_subset h)
  · rw [← hP.image_profileDisplacement hQ hκ, image_image, image_image]
    refine image_congr fun q hq => ?_
    rw [hP.tangentMap_flow_columnPoint hQ hκ hψ hK.1.ne' 1 hq, profileFlow_one]

/-- **Two profiles of one smoothing** give isotopic tangles. -/
theorem isIsotopic_of_profiles (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K) (hκ : κ = 1 ∨ κ = -1)
    (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ P f) ∅ α)
    (hβ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ Q g) ∅ β) :
    α.IsIsotopic β :=
  isIsotopic_of_move
    (G := fun s => extendById (column (ψ ∘ planePoint) c r) (profileFlow κ P Q f g s))
    (hP.contMDiff_flow hQ hψ hK.1.ne') (extendById_flow_zero hψ hK.1.ne')
    (hP.isMove_flow hQ hκ hψ hK hα)
    (hβ.1.trans (hP.image_flow_support hQ hκ hψ hK hα).symm) (hβ.2.trans hα.2.symm)

/-- **The smoothing move**: a tangle with one profile of a smoothing in a column is one pinned
step from a tangle which agrees with it outside and has any other profile there. -/
theorem exists_smoothingMove {S : Canon.MarkedSurface} [T2Space S.punctured]
    {B : Set S.carrier} {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPlaneChartMap ψ) {K : Set (FramedPoint S.punctured)}
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K) (hκ : κ = 1 ∨ κ = -1)
    (hP : IsProfile P f) (hQ : IsProfile Q g) {E : Set ((S.punctured × ℝ) × ℤˣ)}
    {α : StatedTangle S.punctured}
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ P f) ∅ α)
    (hB : EndsOver S B α) :
    ∃ β, AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (profileModel κ Q g) ∅ β ∧
      EndsOver S B β ∧ IsPinnedStep S B α β := by
  have hm := hP.isMove_flow hQ hκ hψ hK hα
  obtain ⟨h1, h2⟩ := isPinnedStep_tangle_of_move (hP.contMDiff_flow hQ hψ hK.1.ne')
    (extendById_flow_zero hψ hK.1.ne') hm hB
  exact ⟨(hm 1).tangle, ⟨(hm 1).support_tangle.trans (hP.image_flow_support hQ hκ hψ hK hα),
    (hm 1).statedEnds_tangle.trans hα.2⟩, h1, h2⟩

end Skein.MarkedBridge

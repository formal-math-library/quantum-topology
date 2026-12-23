/-
Framed curves of `(F, B)` as stated tangles of the punctured surface, and back.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Bridge.Proofs.Skein.Marked.Setting
import Canon.Other.Proofs.Lemmas.Manifold.TangentLift
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Framed curves as stated tangles

The change of height `h ↦ sigmoid h` carries the framed curves of `(F, B)` onto the tangles of the
punctured surface whose ends lie over `B`.

## Main definitions and results

* `Skein.MarkedBridge.MarkedCurves.toTangle`, `Skein.MarkedBridge.curvesOf`.
* `Skein.MarkedBridge.MarkedCurves.IsStep.toTangle`, `Skein.MarkedBridge.IsPinnedStep.curvesOf`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

section Height

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The change of height. -/
def squashMap (y : F × ℝ) : F × ℝ := (y.1, Real.sigmoid y.2)

/-- The speed of the change of height. -/
def squashSpeed (h : ℝ) : ℝ := Real.sigmoid h * (1 - Real.sigmoid h)

theorem squashSpeed_pos (h : ℝ) : 0 < squashSpeed h :=
  mul_pos (Real.sigmoid_pos h) (sub_pos.2 (Real.sigmoid_lt_one h))

theorem hasMFDerivAt_squashMap (y : F × ℝ) :
    HasMFDerivAt thickeningModel thickeningModel squashMap y
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
        (squashSpeed y.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) := by
  have h : HasFDerivAt Real.sigmoid (squashSpeed y.2 • ContinuousLinearMap.id ℝ ℝ) y.2 :=
    (Real.hasDerivAt_sigmoid y.2).hasFDerivAt.congr_fderiv (by ext; simp [squashSpeed])
  exact (hasMFDerivAt_fst y).prodMk
    (HasMFDerivAt.comp y h.hasMFDerivAt (hasMFDerivAt_snd y))

theorem contMDiff_squashMap :
    ContMDiff thickeningModel thickeningModel ∞ (squashMap : F × ℝ → F × ℝ) :=
  contMDiff_fst.prodMk ((contDiff_sigmoid.of_le le_top).contMDiff.comp contMDiff_snd)

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
theorem injective_squashMap : Injective (squashMap : F × ℝ → F × ℝ) := fun a b h => by
  simp only [squashMap, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Real.sigmoid_injective h.2)

theorem bijective_mfderiv_squashMap (y : F × ℝ) :
    Bijective (mfderiv thickeningModel thickeningModel squashMap y) := by
  rw [(hasMFDerivAt_squashMap y).mfderiv]
  refine ⟨fun v w h => ?_, fun v => ⟨(v.1, (squashSpeed y.2)⁻¹ * v.2), ?_⟩⟩
  · have h' : ((v.1, squashSpeed y.2 * v.2) : Vec3) = (w.1, squashSpeed y.2 * w.2) := h
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, (squashSpeed_pos y.2).ne', or_false] at h'
    exact Prod.ext h'.1 h'.2
  · show ((v.1, squashSpeed y.2 * ((squashSpeed y.2)⁻¹ * v.2)) : Vec3) = v
    rw [mul_inv_cancel_left₀ (squashSpeed_pos y.2).ne']
    rfl

/-- The change of height on framed points. -/
def squashPoint (p : FramedPoint F) : FramedPoint F :=
  ⟨(p.proj.1, Real.sigmoid p.proj.2), (p.vector.1, squashSpeed p.proj.2 * p.vector.2)⟩

theorem tangentMap_squashMap (p : FramedPoint F) :
    tangentMap thickeningModel thickeningModel squashMap p = squashPoint p := by
  simp only [tangentMap, (hasMFDerivAt_squashMap p.proj).mfderiv]
  rfl

theorem arcVelocity_squashMap {γ : ℝ → F × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t) :
    arcVelocity (fun u => squashMap (γ u)) t =
      ((arcVelocity γ t).1, squashSpeed (γ t).2 * (arcVelocity γ t).2) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have h := ((hasMFDerivAt_squashMap (γ t)).comp_hasMFDerivWithinAt t
    hγ.hasMFDerivWithinAt).mfderivWithin hu
  simp only [arcVelocity]
  rw [show (fun u => squashMap (γ u)) = squashMap ∘ γ from rfl, h]
  rfl

variable [IsManifold (𝓡∂ 2) ∞ F]

theorem contMDiff_squashPoint :
    ContMDiff thickeningModel.tangent thickeningModel.tangent ∞
      (squashPoint : FramedPoint F → FramedPoint F) := by
  have h := contMDiff_squashMap (F := F).contMDiff_tangentMap (m := ∞) le_rfl
  rwa [show tangentMap thickeningModel thickeningModel (squashMap : F × ℝ → F × ℝ) = squashPoint
    from funext tangentMap_squashMap] at h

end Height

section Opens

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U : TopologicalSpace.Opens F}

/-- The inclusion of the thickening of an open subset. -/
def inclMap (U : TopologicalSpace.Opens F) (y : U × ℝ) : F × ℝ := ((y.1 : F), y.2)

/-- A framed point over an open subset, regarded in the surface. -/
def inclPoint (q : FramedPoint U) : FramedPoint F := ⟨inclMap U q.proj, q.vector⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem contMDiff_inclMap : ContMDiff thickeningModel thickeningModel ∞ (inclMap U) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem mfderiv_inclMap (y : U × ℝ) :
    mfderiv thickeningModel thickeningModel (inclMap U) y = ContinuousLinearMap.id ℝ Vec3 := by
  have h : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → F) y.1
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have := ((contMDiff_subtype_val (U := U) (I := 𝓡∂ 2) (n := ∞)) y.1).mdifferentiableAt
      (by simp)
    have h' := this.hasMFDerivAt
    rwa [mfderiv_subtypeVal_opens] at h'
  refine HasMFDerivAt.mfderiv ?_
  exact (h.comp y (hasMFDerivAt_fst y)).prodMk (hasMFDerivAt_snd y)

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem tangentMap_inclMap (q : FramedPoint U) :
    tangentMap thickeningModel thickeningModel (inclMap U) q = inclPoint q := by
  simp only [tangentMap, mfderiv_inclMap]
  rfl

/-- Framed points over an open subset vary smoothly when they do in the surface. -/
theorem contMDiffOn_of_inclPoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → FramedPoint U} {D : Set P}
    (h : ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ (fun t => inclPoint (G t)) D) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ G D := by
  refine contMDiffOn_tangent_of_tangentMap contMDiff_inclMap
    (fun y => by rw [mfderiv_inclMap]; exact bijective_id) ?_
    (h.congr fun t _ => tangentMap_inclMap _)
  have hp := (Bundle.contMDiff_proj (IB := thickeningModel)
    (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn h
  exact fun t ht => ((ContMDiffWithinAt.subtypeVal_comp_iff _ _ D t).1
    (contMDiff_fst.comp_contMDiffOn hp t ht)).prodMk (contMDiff_snd.comp_contMDiffOn hp t ht)

theorem contMDiff_inclPoint :
    ContMDiff thickeningModel.tangent thickeningModel.tangent ∞
      (inclPoint : FramedPoint U → FramedPoint F) := by
  have h := contMDiff_inclMap (U := U).contMDiff_tangentMap (m := ∞) le_rfl
  rwa [show tangentMap thickeningModel thickeningModel (inclMap U) = inclPoint
    from funext tangentMap_inclMap] at h

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem arcVelocity_inclMap {γ : ℝ → U × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t) :
    arcVelocity (fun u => inclMap U (γ u)) t = arcVelocity γ t := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have h := (((contMDiff_inclMap (U := U)) (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [mfderiv_inclMap] at h
  simp only [arcVelocity]
  rw [show (fun u => inclMap U (γ u)) = inclMap U ∘ γ from rfl,
    (h.comp_hasMFDerivWithinAt t hγ.hasMFDerivWithinAt).mfderivWithin hu]
  rfl

end Opens

section Raise

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The inverse change of height, with the value of the logarithm outside `(0, 1)`. -/
def raisePoint (p : FramedPoint F) : FramedPoint F :=
  ⟨(p.proj.1, Real.log (p.proj.2 / (1 - p.proj.2))),
    (p.vector.1, p.vector.2 / squashSpeed (Real.log (p.proj.2 / (1 - p.proj.2))))⟩

theorem sigmoid_log_div {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    Real.sigmoid (Real.log (h / (1 - h))) = h := by
  have h2 : 0 < 1 - h := sub_pos.2 hh.2
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hh.1 h2), inv_div,
    one_add_div hh.1.ne', add_sub_cancel, inv_div, div_one]

theorem squashPoint_raisePoint {p : FramedPoint F} (hp : p.proj.2 ∈ Ioo (0 : ℝ) 1) :
    squashPoint (raisePoint p) = p :=
  framedPoint_ext (Prod.ext rfl (sigmoid_log_div hp))
    (Prod.ext rfl (mul_div_cancel₀ _ (squashSpeed_pos _).ne'))

theorem squashPoint_raisePoint_inclPoint {U : TopologicalSpace.Opens F} {q : FramedPoint U}
    (hq : q.height ∈ Ioo (0 : ℝ) 1) : squashPoint (raisePoint (inclPoint q)) = inclPoint q :=
  squashPoint_raisePoint (p := inclPoint q) hq

theorem injective_squashPoint : Injective (squashPoint : FramedPoint F → FramedPoint F) := by
  intro p q h
  have h₁ : p.proj = q.proj := injective_squashMap (congrArg Bundle.TotalSpace.proj h)
  have h₂ : ((p.vector.1, squashSpeed p.proj.2 * p.vector.2) : Vec3) =
      (q.vector.1, squashSpeed q.proj.2 * q.vector.2) := congrArg FramedPoint.vector h
  simp only [Prod.mk.injEq, h₁, mul_eq_mul_left_iff, (squashSpeed_pos q.proj.2).ne', or_false]
    at h₂
  exact framedPoint_ext h₁ (Prod.ext h₂.1 h₂.2)

theorem injective_inclPoint {U : TopologicalSpace.Opens F} :
    Injective (inclPoint : FramedPoint U → FramedPoint F) := by
  intro p q h
  have h₀ : inclMap U p.proj = inclMap U q.proj := congrArg Bundle.TotalSpace.proj h
  simp only [inclMap, Prod.mk.injEq] at h₀
  have h₁ : (inclPoint p).vector = (inclPoint q).vector := congrArg FramedPoint.vector h
  exact framedPoint_ext (Prod.ext (Subtype.ext h₀.1) h₀.2) h₁

end Raise

section Bands

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U : TopologicalSpace.Opens F}

/-- The linear change of vectors under the change of height at height `h`. -/
def squashLinear (h : ℝ) : Vec3 →ₗ[ℝ] Vec3 :=
  LinearMap.prod (LinearMap.fst ℝ _ _) (squashSpeed h • LinearMap.snd ℝ _ _)

theorem ker_squashLinear (h : ℝ) : LinearMap.ker (squashLinear h) = ⊥ :=
  LinearMap.ker_eq_bot.2 fun v w hvw => by
    have h' : ((v.1, squashSpeed h * v.2) : Vec3) = (w.1, squashSpeed h * w.2) := hvw
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, (squashSpeed_pos h).ne', or_false] at h'
    exact Prod.ext h'.1 h'.2

theorem linearIndependent_squashLinear_iff (h : ℝ) (v w : Vec3) :
    LinearIndependent ℝ ![squashLinear h v, squashLinear h w] ↔ LinearIndependent ℝ ![v, w] := by
  rw [← LinearMap.linearIndependent_iff (v := ![v, w]) (squashLinear h) (ker_squashLinear h)]
  congr! 1
  funext i
  fin_cases i <;> rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem arcVelocity_eq_of_incl_eq {γ : ℝ → F × ℝ} {γ' : ℝ → U × ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t)
    (hγ' : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ' (Icc 0 1) t)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, squashMap (γ u) = inclMap U (γ' u)) :
    arcVelocity γ' t = squashLinear (γ t).2 (arcVelocity γ t) := by
  have e : arcVelocity (fun u => inclMap U (γ' u)) t =
      arcVelocity (fun u => squashMap (γ u)) t := by
    unfold arcVelocity
    rw [mfderivWithin_congr (fun u hu => (h u hu).symm) (h t ht).symm]
    rfl
  rw [arcVelocity_inclMap ht hγ', arcVelocity_squashMap ht hγ] at e
  exact e

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem curveVelocity_eq_of_incl_eq {γ : ℝ → F × ℝ} {γ' : ℝ → U × ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) thickeningModel γ t)
    (hγ' : MDifferentiableAt 𝓘(ℝ) thickeningModel γ' t)
    (h : ∀ u, squashMap (γ u) = inclMap U (γ' u)) :
    (curveVelocity thickeningModel γ' t : Vec3) =
      squashLinear (γ t).2 (curveVelocity thickeningModel γ t) := by
  have h₁ := (hasMFDerivAt_squashMap (γ t)).comp t hγ.hasMFDerivAt
  have h₂ := (((contMDiff_inclMap (U := U)) (γ' t)).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [mfderiv_inclMap] at h₂
  have h₃ := h₂.comp t hγ'.hasMFDerivAt
  rw [show inclMap U ∘ γ' = squashMap ∘ γ from funext fun u => (h u).symm] at h₃
  exact DFunLike.congr_fun (hasMFDerivAt_unique h₃ h₁) (1 : ℝ)

end Bands

section Smooth

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U : TopologicalSpace.Opens F}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contMDiffOn_logHeight :
    ContDiffOn ℝ ∞ (fun h : ℝ => Real.log (h / (1 - h))) (Ioo 0 1) :=
  have h : ContDiffOn ℝ ∞ (fun h : ℝ => h / (1 - h)) (Ioo 0 1) :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun _ hh => (sub_pos.2 hh.2).ne'
  ContDiffOn.log h fun _ hh => (div_pos hh.1 (sub_pos.2 hh.2)).ne'

/-- Framed points and their changes of height over an open subset are smooth together. -/
theorem contMDiffOn_iff_of_squash_eq {D : Set P} {G : P → FramedPoint F} {G' : P → FramedPoint U}
    (h : ∀ t ∈ D, squashPoint (G t) = inclPoint (G' t)) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ G D ↔
      ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ G' D := by
  refine ⟨fun hG => contMDiffOn_of_inclPoint
    ((contMDiff_squashPoint.comp_contMDiffOn hG).congr fun t ht => (h t ht).symm), fun hG => ?_⟩
  have hI : ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ (fun t => inclPoint (G' t)) D :=
    contMDiff_inclPoint.comp_contMDiffOn hG
  have hp := (Bundle.contMDiff_proj (IB := thickeningModel)
    (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn hI
  have hh : ∀ t ∈ D, (inclPoint (G' t)).proj.2 = Real.sigmoid (G t).proj.2 := fun t ht => by
    rw [← h t ht]
    rfl
  have hproj : ContMDiffOn 𝓘(ℝ, P) thickeningModel ∞ (fun t => (G t).proj) D := by
    have hlog : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ) ∞ (fun t =>
        Real.log ((inclPoint (G' t)).proj.2 / (1 - (inclPoint (G' t)).proj.2))) D :=
      contMDiffOn_logHeight.contMDiffOn.comp (contMDiff_snd.comp_contMDiffOn hp) fun t ht => by
        show (inclPoint (G' t)).proj.2 ∈ Ioo (0 : ℝ) 1
        rw [hh t ht]
        exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    refine ((contMDiff_fst.comp_contMDiffOn hp).prodMk hlog).congr fun t ht => ?_
    refine Prod.ext ?_ ?_
    · show (G t).proj.1 = (inclPoint (G' t)).proj.1
      rw [← h t ht]
      rfl
    · apply Real.sigmoid_injective
      show Real.sigmoid (G t).proj.2 =
        Real.sigmoid (Real.log ((inclPoint (G' t)).proj.2 / (1 - (inclPoint (G' t)).proj.2)))
      rw [sigmoid_log_div (hh t ht ▸ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩), hh t ht]
  exact contMDiffOn_tangent_of_tangentMap contMDiff_squashMap bijective_mfderiv_squashMap hproj
    (hI.congr fun t ht => (tangentMap_squashMap _).trans (h t ht))

end Smooth

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

theorem endTime_mem_Icc (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

variable {n m : ℕ} {loop : Fin n → ℝ → FramedPoint S.carrier}
  {arc : Fin m → ℝ → FramedPoint S.carrier} {loop' : Fin n → ℝ → FramedPoint S.punctured}
  {arc' : Fin m → ℝ → FramedPoint S.punctured}

/-- **Framed curves of `(F, B)` are the tangles with ends over `B`**, by the change of height. -/
theorem isMarkedCurves_iff (hB : IsDual S B)
    (hl : ∀ i t, squashPoint (loop i t) = inclPoint (loop' i t))
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, squashPoint (arc i t) = inclPoint (arc' i t)) :
    IsMarkedCurves B loop arc ↔
      IsTangleBand loop' arc' ∧ ∀ i b, ((arc' i (endTime b)).proj.1 : S.carrier) ∈ B := by
  have hpl : ∀ i t, squashMap (loop i t).proj = inclMap S.punctured (loop' i t).proj := fun i t =>
    congrArg Bundle.TotalSpace.proj (hl i t)
  have hpa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      squashMap (arc i t).proj = inclMap S.punctured (arc' i t).proj := fun i t ht =>
    congrArg Bundle.TotalSpace.proj (ha i t ht)
  have h1l : ∀ i t, ((loop' i t).proj.1 : S.carrier) = (loop i t).proj.1 := fun i t =>
    (congrArg Prod.fst (hpl i t)).symm
  have h1a : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((arc' i t).proj.1 : S.carrier) = (arc i t).proj.1 :=
    fun i t ht => (congrArg Prod.fst (hpa i t ht)).symm
  have h2l : ∀ i t, (loop' i t).proj.2 = Real.sigmoid (loop i t).proj.2 := fun i t =>
    (congrArg Prod.snd (hpl i t)).symm
  have h2a : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' i t).proj.2 = Real.sigmoid (arc i t).proj.2 :=
    fun i t ht => (congrArg Prod.snd (hpa i t ht)).symm
  have hvl : ∀ i t, (loop' i t).vector =
      squashLinear (loop i t).proj.2 (loop i t).vector := fun i t =>
    (congrArg FramedPoint.vector (hl i t)).symm
  have hva : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' i t).vector =
      squashLinear (arc i t).proj.2 (arc i t).vector := fun i t ht =>
    (congrArg FramedPoint.vector (ha i t ht)).symm
  -- equal points
  have heq : ∀ {p q : S.carrier × ℝ} {p' q' : S.punctured × ℝ},
      squashMap p = inclMap S.punctured p' → squashMap q = inclMap S.punctured q' →
        (p = q ↔ p' = q') := by
    intro p q p' q' hp hq
    constructor
    · rintro rfl
      have := hp.symm.trans hq
      simp only [inclMap, Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) this.2
    · rintro rfl
      exact injective_squashMap (hp.trans hq.symm)
  -- smoothness
  have hsl : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i) ↔
      ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop' i) := fun i => by
    rw [← contMDiffOn_univ, ← contMDiffOn_univ]
    exact contMDiffOn_iff_of_squash_eq fun t _ => hl i t
  have hsa : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1) ↔
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc' i) (Icc 0 1) := fun i =>
    contMDiffOn_iff_of_squash_eq (ha i)
  -- independence
  have hil : ∀ i t, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i) →
      (LinearIndependent ℝ
          ![curveVelocity thickeningModel (fun u => (loop i u).proj) t, (loop i t).2] ↔
        LinearIndependent ℝ
          ![curveVelocity thickeningModel (fun u => (loop' i u).proj) t, (loop' i t).2]) := by
    intro i t hs
    have d : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (loop i u).proj) t :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.carrier × ℝ → Type _)).comp hs) t).mdifferentiableAt
        (by simp)
    have d' : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (loop' i u).proj) t :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp
          ((hsl i).1 hs)) t).mdifferentiableAt (by simp)
    show LinearIndependent ℝ ![(curveVelocity thickeningModel (fun u => (loop i u).proj) t : Vec3),
        (loop i t).vector] ↔ LinearIndependent ℝ
      ![(curveVelocity thickeningModel (fun u => (loop' i u).proj) t : Vec3), (loop' i t).vector]
    rw [curveVelocity_eq_of_incl_eq d d' (hpl i), hvl i t]
    exact (linearIndependent_squashLinear_iff _ _ _).symm
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1) →
      arcVelocity (fun u => (arc' i u).proj) t =
        squashLinear (arc i t).proj.2 (arcVelocity (fun u => (arc i u).proj) t) := by
    intro i t ht hs
    exact arcVelocity_eq_of_incl_eq (γ := fun u => (arc i u).proj) ht
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.carrier × ℝ → Type _)).comp_contMDiffOn
          hs) t ht |>.mdifferentiableWithinAt (by simp))
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn
          ((hsa i).1 hs)) t ht |>.mdifferentiableWithinAt (by simp)) (hpa i)
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun h => Ioo_subset_Icc_self h
  constructor
  · intro h
    refine ⟨⟨⟨fun i => (hsl i).1 (h.loops.smooth i), fun i t => ?_, fun i j s t e =>
        h.loops.injective i j s t ((heq (hpl i s) (hpl j t)).2 e),
        fun i t => (hil i t (h.loops.smooth i)).1 (h.loops.independent i t)⟩,
      fun i => (hsa i).1 (h.smooth i),
      fun i j s hs t ht e => h.injective i j s hs t ht ((heq (hpa i s hs) (hpa j t ht)).2 e),
      fun i j s t ht e => h.disjoint i j s t ht ((heq (hpl i s) (hpa j t ht)).2 e),
      fun i t => ?_, fun i t ht => ?_, fun i t => ?_, fun i t ht => ?_, fun i b => ?_,
      fun i b => ?_, fun i t ht => ?_, fun i b => ?_, fun p q hpq he e => ?_⟩,
      fun i b => h1a i _ (endTime_mem_Icc b) ▸ h.end_mem i b⟩
    · exact injective_inclPoint ((hl i _).symm.trans
        ((congrArg squashPoint (h.loops.periodic i t)).trans (hl i t)))
    · rw [FramedPoint.height, h2l]
      exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    · rw [FramedPoint.height, h2a i t ht]
      exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
    · exact (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 (h1l i t ▸ h.loop_interior i t)
    · exact (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2
        (h1a i t (hIoo ht) ▸ h.arc_interior i t ht)
    · exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        (h1a i _ (endTime_mem_Icc b) ▸ h.end_boundary i b)
    · rw [hvel i _ (endTime_mem_Icc b) (h.smooth i)]
      exact h.transverse i b
    · rw [hvel i t ht (h.smooth i), hva i t ht, linearIndependent_squashLinear_iff]
      exact h.independent i t ht
    · obtain ⟨c, hc, e⟩ := h.vertical i b
      exact ⟨_, mul_pos (squashSpeed_pos _) hc, by rw [hva i _ (endTime_mem_Icc b), e]; rfl⟩
    · have hx := fun p : Fin m × Bool => h1a p.1 _ (endTime_mem_Icc p.2)
      have hxy := hB.eq_of_edge (hx p ▸ h.end_mem p.1 p.2)
        (hx q ▸ h.end_mem q.1 q.2) he
      have := h.injective p.1 q.1 _ (endTime_mem_Icc p.2) _ (endTime_mem_Icc q.2)
        ((heq (hpa _ _ (endTime_mem_Icc p.2)) (hpa _ _ (endTime_mem_Icc q.2))).2
          (Prod.ext hxy e))
      refine hpq (Prod.ext this.1 ?_)
      revert this
      rcases p with ⟨i, _ | _⟩ <;> rcases q with ⟨j, _ | _⟩ <;> simp [endTime]
  · rintro ⟨h, hend⟩
    refine ⟨⟨fun i => (hsl i).2 (h.loops.smooth i), fun i t => ?_, fun i j s t e =>
        h.loops.injective i j s t ((heq (hpl i s) (hpl j t)).1 e),
        fun i t => (hil i t ((hsl i).2 (h.loops.smooth i))).2 (h.loops.independent i t)⟩,
      fun i => (hsa i).2 (h.smooth i),
      fun i j s hs t ht e => h.injective i j s hs t ht ((heq (hpa i s hs) (hpa j t ht)).1 e),
      fun i j s t ht e => h.disjoint i j s t ht ((heq (hpl i s) (hpa j t ht)).1 e),
      fun i t => ?_, fun i t ht => ?_, fun i b => ?_, fun i b => ?_, fun i b => ?_,
      fun i t ht => ?_, fun i b => ?_⟩
    · exact injective_squashPoint ((hl i _).trans
        ((congrArg inclPoint (h.loops.periodic i t)).trans (hl i t).symm))
    · exact h1l i t ▸ (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (h.loop_interior i t)
    · exact h1a i t (hIoo ht) ▸
        (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (h.arc_interior i t ht)
    · exact h1a i _ (endTime_mem_Icc b) ▸
        (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (h.end_boundary i b)
    · exact h1a i _ (endTime_mem_Icc b) ▸ hend i b
    · have := h.transverse i b
      rw [hvel i _ (endTime_mem_Icc b) ((hsa i).2 (h.smooth i))] at this
      exact this
    · have := h.independent i t ht
      rwa [hvel i t ht ((hsa i).2 (h.smooth i)), hva i t ht,
        linearIndependent_squashLinear_iff] at this
    · obtain ⟨c, hc, e⟩ := h.vertical i b
      refine ⟨c / squashSpeed (arc i (endTime b)).proj.2, div_pos hc (squashSpeed_pos _), ?_⟩
      rw [hva i _ (endTime_mem_Icc b)] at e
      have e' : (((arc i (endTime b)).vector.1,
          squashSpeed (arc i (endTime b)).proj.2 * (arc i (endTime b)).vector.2) : Vec3) =
          (0, c) := e
      simp only [Prod.mk.injEq] at e'
      exact Prod.ext e'.1 (by rw [← e'.2, mul_div_cancel_left₀ _ (squashSpeed_pos _).ne'])

/-- A framed point over the punctured surface, from one of the surface off the marked points. -/
def openPoint (q : FramedPoint S.carrier) (h : q.proj.1 ∉ (S.marked : Set S.carrier)) :
    FramedPoint S.punctured :=
  ⟨((⟨q.proj.1, h⟩ : S.punctured), q.proj.2), q.vector⟩

theorem inclPoint_openPoint (q : FramedPoint S.carrier)
    (h : q.proj.1 ∉ (S.marked : Set S.carrier)) : inclPoint (openPoint q h) = q :=
  framedPoint_ext rfl rfl

theorem IsDual.notMem_marked_of_isInteriorPoint (hB : IsDual S B) {x : S.carrier}
    (hx : (𝓡∂ 2).IsInteriorPoint x) : x ∉ (S.marked : Set S.carrier) := fun h =>
  ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hB.boundaryMarked h) hx

theorem IsMarkedCurves.arc_notMem_marked (h : IsMarkedCurves B loop arc) (hB : IsDual S B)
    (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arc i t).proj.1 ∉ (S.marked : Set S.carrier) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact (hB.subset (h.end_mem i false)).2
  rcases ht.2.eq_or_lt with rfl | h1
  · exact (hB.subset (h.end_mem i true)).2
  exact hB.notMem_marked_of_isInteriorPoint (h.arc_interior i t ⟨h0, h1⟩)

namespace MarkedCurves

/-- A loop of framed curves, over the punctured surface with heights in `(0, 1)`. -/
def lowerLoop (hB : IsDual S B) (T : MarkedCurves S.carrier B) (i : Fin T.numLoops) (t : ℝ) :
    FramedPoint S.punctured :=
  openPoint (squashPoint (T.loop i t))
    (hB.notMem_marked_of_isInteriorPoint (T.isMarkedCurves.loop_interior i t))

/-- An arc of framed curves, over the punctured surface with heights in `(0, 1)`. -/
def lowerArc (hB : IsDual S B) (T : MarkedCurves S.carrier B) (i : Fin T.numArcs) (t : ℝ) :
    FramedPoint S.punctured :=
  openPoint (squashPoint (T.arc i (projIcc 0 1 zero_le_one t)))
    (T.isMarkedCurves.arc_notMem_marked hB i (projIcc 0 1 zero_le_one t).2)

theorem inclPoint_lowerLoop (hB : IsDual S B) (T : MarkedCurves S.carrier B) (i t) :
    inclPoint (lowerLoop hB T i t) = squashPoint (T.loop i t) :=
  inclPoint_openPoint _ _

theorem inclPoint_lowerArc (hB : IsDual S B) (T : MarkedCurves S.carrier B) (i : Fin T.numArcs)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    inclPoint (lowerArc hB T i t) = squashPoint (T.arc i t) := by
  exact (inclPoint_openPoint _ _).trans (by rw [projIcc_of_mem _ ht])

/-- The stated tangle of framed curves, all signs being `+`. -/
def toTangle (hB : IsDual S B) (T : MarkedCurves S.carrier B) :
    Canon.Skein.StatedTangle S.punctured where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop := lowerLoop hB T
  arc := lowerArc hB T
  isTangleBand := ((isMarkedCurves_iff hB (fun i t => (inclPoint_lowerLoop hB T i t).symm)
    fun i _ ht => (inclPoint_lowerArc hB T i ht).symm).1 T.isMarkedCurves).1
  state _ := 1

theorem endsOver_toTangle (hB : IsDual S B) (T : MarkedCurves S.carrier B) :
    EndsOver S B (T.toTangle hB) := fun p =>
  ((isMarkedCurves_iff hB (fun i t => (inclPoint_lowerLoop hB T i t).symm)
    fun i _ ht => (inclPoint_lowerArc hB T i ht).symm).1 T.isMarkedCurves).2 p.1 p.2

theorem isLink_toTangle (hB : IsDual S B) (T : MarkedCurves S.carrier B) :
    S.IsLink (T.toTangle hB) :=
  ⟨fun _ => rfl, fun p => by
    obtain ⟨q, hq, hmem⟩ := hB.exists_marked _ (endsOver_toTangle hB T p)
    exact ⟨q, hq, hmem⟩⟩

/-- Isotopic framed curves give isotopic tangles. -/
theorem IsStep.toTangle (hB : IsDual S B) {T T' : MarkedCurves S.carrier B} (h : T.IsStep T') :
    (T.toTangle hB).IsotopyStep (T'.toTangle hB) := by
  obtain ⟨e, r, e', r', Φ, Ψ, hΦ, hΨ, hb, hΦ0, hΨ0, hΦ1, hΨ1⟩ := h
  have hm : ∀ i (p : ℝ × ℝ), (Φ i p).proj.1 ∉ (S.marked : Set S.carrier) := fun i p =>
    hB.notMem_marked_of_isInteriorPoint ((hb p.1).loop_interior i p.2)
  have hm' : ∀ i (p : ℝ × ℝ),
      (Ψ i (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2)).proj.1 ∉ (S.marked : Set S.carrier) :=
    fun i p => (hb p.1).arc_notMem_marked hB i (projIcc (0 : ℝ) 1 zero_le_one p.2).2
  refine ⟨e, r, ⟨e', r', fun i p => openPoint (squashPoint (Φ i p)) (hm i p),
    fun i p => openPoint (squashPoint (Ψ i (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2))) (hm' i p),
    fun i => ?_, fun i => ?_, fun s => ?_, fun i t => ?_, fun i t ht => ?_, fun i t => ?_,
    fun i t ht => ?_⟩, fun i b => rfl⟩
  · rw [← contMDiffOn_univ]
    exact (contMDiffOn_iff_of_squash_eq fun p _ => (inclPoint_openPoint _ _).symm).1
      (hΦ i).contMDiffOn
  · refine (contMDiffOn_iff_of_squash_eq fun p hp => ?_).1 (hΨ i)
    refine Eq.trans ?_ (inclPoint_openPoint _ _).symm
    rw [projIcc_of_mem _ hp.2]
  · exact ((isMarkedCurves_iff hB (fun i t => (inclPoint_openPoint _ _).symm) fun i t ht =>
      (Eq.trans (by rw [projIcc_of_mem _ ht]) (inclPoint_openPoint _ _).symm)).1 (hb s)).1
  · exact injective_inclPoint ((inclPoint_openPoint _ _).trans
      ((congrArg squashPoint (hΦ0 i t)).trans (inclPoint_lowerLoop hB T i t).symm))
  · refine injective_inclPoint ((inclPoint_openPoint _ _).trans
      (Eq.trans ?_ (inclPoint_lowerArc hB T i ht).symm))
    rw [projIcc_of_mem _ ht, hΨ0 i t ht]
  · exact injective_inclPoint ((inclPoint_openPoint _ _).trans
      ((congrArg squashPoint (hΦ1 i t)).trans (inclPoint_lowerLoop hB T' _ _).symm))
  · refine injective_inclPoint ((inclPoint_openPoint _ _).trans
      (Eq.trans ?_ (inclPoint_lowerArc hB T' _ ?_).symm))
    · rw [projIcc_of_mem _ ht, hΨ1 i t ht]
      rfl
    split
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    · exact ht

end MarkedCurves

/-- The framed curves of a tangle with ends over `B`. -/
def curvesOf (hB : IsDual S B) (α : Canon.Skein.StatedTangle S.punctured)
    (h : EndsOver S B α) : MarkedCurves S.carrier B where
  numLoops := α.numLoops
  numArcs := α.numArcs
  loop i t := raisePoint (inclPoint (α.loop i t))
  arc i t := raisePoint (inclPoint (α.arc i t))
  isMarkedCurves := (isMarkedCurves_iff hB
    (fun i t => squashPoint_raisePoint_inclPoint (α.isTangleBand.loop_height i t))
    fun i t ht => squashPoint_raisePoint_inclPoint (α.isTangleBand.arc_height i t ht)).2
    ⟨α.isTangleBand, fun i b => h (i, b)⟩

/-- Pinned isotopies of tangles give isotopies of framed curves. -/
theorem IsPinnedStep.curvesOf (hB : IsDual S B) {α β : Canon.Skein.StatedTangle S.punctured}
    (hα : EndsOver S B α) (hβ : EndsOver S B β) (h : IsPinnedStep S B α β) :
    (MarkedBridge.curvesOf hB α hα).IsStep (MarkedBridge.curvesOf hB β hβ) := by
  obtain ⟨e, r, e', r', Φ, Ψ, hΦ, hΨ, hb, hend, hΦ0, hΨ0, hΦ1, hΨ1, -⟩ := h
  refine ⟨e, r, e', r', fun i p => raisePoint (inclPoint (Φ i p)),
    fun i p => raisePoint (inclPoint (Ψ i p)), fun i => ?_, fun i => ?_, fun s => ?_,
    fun i t => ?_, fun i t ht => ?_, fun i t => ?_, fun i t ht => ?_⟩
  · rw [← contMDiffOn_univ]
    exact (contMDiffOn_iff_of_squash_eq fun p _ =>
      squashPoint_raisePoint_inclPoint ((hb p.1).loop_height i p.2)).2 (hΦ i).contMDiffOn
  · exact (contMDiffOn_iff_of_squash_eq fun p hp =>
      squashPoint_raisePoint_inclPoint ((hb p.1).arc_height i p.2 hp.2)).2 (hΨ i)
  · exact (isMarkedCurves_iff hB (fun i t => squashPoint_raisePoint_inclPoint ((hb s).loop_height i
      t))
      fun i t ht => squashPoint_raisePoint_inclPoint ((hb s).arc_height i t ht)).2 ⟨hb s, hend s⟩
  · exact congrArg (fun z => raisePoint (inclPoint z)) (hΦ0 i t)
  · exact congrArg (fun z => raisePoint (inclPoint z)) (hΨ0 i t ht)
  · exact congrArg (fun z => raisePoint (inclPoint z)) (hΦ1 i t)
  · exact congrArg (fun z => raisePoint (inclPoint z)) (hΨ1 i t ht)

/-- Lowering and raising does nothing to the curves. -/
theorem isStep_curvesOf_toTangle (hB : IsDual S B) (T : MarkedCurves S.carrier B) :
    (curvesOf hB (T.toTangle hB) (T.endsOver_toTangle hB)).IsStep T := by
  refine ⟨Equiv.refl _, fun _ => false, Equiv.refl _, fun _ => false, fun i p => T.loop i p.2,
    fun i p => T.arc i p.2, fun i => (T.isMarkedCurves.loops.smooth i).comp
      contDiff_snd.contMDiff, fun i => (T.isMarkedCurves.smooth i).comp
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2, fun _ => T.isMarkedCurves,
    fun i t => ?_, fun i t ht => ?_, fun i t => rfl, fun i t _ => rfl⟩
  · exact injective_squashPoint ((inclPoint_openPoint _ _).symm.trans
      (squashPoint_raisePoint_inclPoint ((T.toTangle hB).isTangleBand.loop_height i t)).symm)
  · exact injective_squashPoint ((T.inclPoint_lowerArc hB i ht).symm.trans
      (squashPoint_raisePoint_inclPoint ((T.toTangle hB).isTangleBand.arc_height i t ht)).symm)

/-- Raising and lowering does nothing to a tangle with signs `+`. -/
theorem isotopyStep_toTangle_curvesOf (hB : IsDual S B)
    (α : Canon.Skein.StatedTangle S.punctured) (h : EndsOver S B α) (hp : α.IsPlus) :
    ((curvesOf hB α h).toTangle hB).IsotopyStep α := by
  refine ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false, fun i p => α.loop i p.2,
    fun i p => α.arc i p.2, fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff,
    fun i => (α.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2,
    fun _ => α.isTangleBand, fun i t => ?_, fun i t ht => ?_, fun i t => rfl, fun i t _ => rfl⟩,
    fun i b => ?_⟩
  · refine injective_inclPoint (Eq.trans ?_ (inclPoint_openPoint _ _).symm)
    exact (squashPoint_raisePoint_inclPoint (α.isTangleBand.loop_height i t)).symm
  · refine injective_inclPoint (Eq.trans ?_
      ((curvesOf hB α h).inclPoint_lowerArc hB i ht).symm)
    exact (squashPoint_raisePoint_inclPoint (α.isTangleBand.arc_height i t ht)).symm
  · exact hp _

end Skein.MarkedBridge

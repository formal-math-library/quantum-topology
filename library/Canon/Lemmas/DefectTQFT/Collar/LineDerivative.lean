/-
Differentials of collars and of self-maps of collars along and across a half line.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar

/-!
# Differentials along and across the lines of a collar

The vectors along and across a line of a collar `c` are the images under the differential of `c`
of the unit vector of the half line and of the vectors of the face.  For a diffeomorphism of
`[0, ∞) × N` which is the identity on the end and keeps a half line over a point of `N`, the
restriction to that half line increases.

## Main definitions

* `DefectTQFT.halfAxis`: the unit vector of the half line.

## Main results

* `DefectTQFT.mfderiv_collarLine`: the vector along a line of a collar.
* `DefectTQFT.mfderiv_face_slice`: the vectors across it.
* `DefectTQFT.exists_deriv_along_line`: the differential along a half line which is kept.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
open BordismB DGGPR RibbonGraphB

noncomputable section

namespace DefectTQFT

/-- The unit vector of the half line. -/
def halfAxis : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- A vector of the line is its coordinate times the unit vector. -/
theorem eq_smul_halfAxis (w : EuclideanSpace ℝ (Fin 1)) : w = w 0 • halfAxis := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [halfAxis]

section Slices

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {f : EuclideanHalfSpace 1 × N → X}

/-- The differential of a half line of a product. -/
theorem hasMFDerivAt_halfLine_slice {u : ℝ} (hu : 0 < u) (x : N) :
    HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod J) (fun t => (halfLineMk t, x)) u
      (((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (0 : ℝ →L[ℝ] F)) :=
  (hasMFDerivAt_halfLineMk hu).prodMk (hasMFDerivAt_const x u)

/-- The velocity of the image of a half line. -/
theorem mfderiv_halfLine_slice {u : ℝ} (hu : 0 < u) {x : N}
    (hf : MDifferentiableAt ((𝓡∂ 1).prod J) I' f (halfLineMk u, x)) :
    (mfderiv 𝓘(ℝ, ℝ) I' (fun t => f (halfLineMk t, x)) u 1 : E') =
      mfderiv ((𝓡∂ 1).prod J) I' f (halfLineMk u, x) (halfAxis, 0) := by
  have h := HasMFDerivAt.comp (g := f) u hf.hasMFDerivAt (hasMFDerivAt_halfLine_slice (J := J) hu x)
  refine (congrArg (fun L : ℝ →L[ℝ] E' => L 1) h.mfderiv).trans ?_
  show mfderiv ((𝓡∂ 1).prod J) I' f (halfLineMk u, x)
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm (1 : ℝ), (0 : F)) = _
  rw [equivOfUnique_symm_eq_single]
  rfl

/-- The differential of a map restricted to a slice parallel to the face. -/
theorem mfderiv_face_slice {a : EuclideanHalfSpace 1} {x : N}
    (hf : MDifferentiableAt ((𝓡∂ 1).prod J) I' f (a, x)) (w : F) :
    (mfderiv J I' (fun y => f (a, y)) x w : E') =
      mfderiv ((𝓡∂ 1).prod J) I' f (a, x) ((0 : EuclideanSpace ℝ (Fin 1)), w) := by
  have h := HasMFDerivAt.comp (g := f) x hf.hasMFDerivAt
    ((hasMFDerivAt_const a x).prodMk (hasMFDerivAt_id x))
  exact congrArg (fun L : F →L[ℝ] E' => L w) h.mfderiv

end Slices

section Line

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The component in the face of the differential across a line of a self-map of a collar. -/
theorem snd_mfderiv_face {f : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {a : EuclideanHalfSpace 1} {x : N}
    (hf : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) f (a, x)) (w : F) :
    (mfderiv J J (fun y => (f (a, y)).2) x w : F) =
      (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) f (a, x)
        ((0 : EuclideanSpace ℝ (Fin 1)), w) : EuclideanSpace ℝ (Fin 1) × F).2 := by
  rw [mfderiv_face_slice (f := fun q => (f q).2) (hf.snd) w]
  have h : mfderiv ((𝓡∂ 1).prod J) J (fun q => (f q).2) (a, x) =
      (mfderiv ((𝓡∂ 1).prod J) J Prod.snd (f (a, x))).comp
        (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) f (a, x)) :=
    mfderiv_comp (a, x) mdifferentiableAt_snd hf
  rw [h, mfderiv_snd]
  rfl

/-- A diffeomorphism of a collar which fixes the end and keeps the half line over `x` maps it
increasingly: its differential sends the unit vector to a positive multiple of it. -/
theorem exists_deriv_along_line
    (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)) {x : N} (h0 : Γ (halfLineMk 0, x) = (halfLineMk 0, x))
    (hline : ∀ t, 0 ≤ t → (Γ (halfLineMk t, x)).2 = x) {u : ℝ} (hu : 0 < u) :
    ∃ d > (0 : ℝ), HasDerivAt (fun t => halfLineCoord (Γ (halfLineMk t, x)).1) d u ∧
      (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Γ (halfLineMk u, x) (halfAxis, (0 : F)) :
        EuclideanSpace ℝ (Fin 1) × F) = (d • halfAxis, 0) := by
  set α : ℝ → ℝ := fun t => halfLineCoord (Γ (halfLineMk t, x)).1 with hα
  have key : ∀ s, 0 < s → ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt α d s ∧
      (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Γ (halfLineMk s, x) (halfAxis, (0 : F)) :
        EuclideanSpace ℝ (Fin 1) × F) = (d • halfAxis, 0) := by
    intro s hs
    set D : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F :=
      mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Γ (halfLineMk s, x) with hD
    have hDd : HasMFDerivAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Γ (halfLineMk s, x) D :=
      (Γ.mdifferentiable (by simp) _).hasMFDerivAt
    have hγ := hasMFDerivAt_halfLine_slice (J := J) hs x
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
    have hL1 : L 1 = halfAxis := equivOfUnique_symm_eq_single 1
    have hfd : HasFDerivAt α
        ((((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ _ F)).comp D).comp (L.prod (0 : ℝ →L[ℝ] F))) s :=
      (HasMFDerivAt.comp (g := fun q : EuclideanHalfSpace 1 × N => halfLineCoord (Γ q).1) s
        (((hasMFDerivAt_halfLineCoord (Γ (halfLineMk s, x)).1).comp _
          (hasMFDerivAt_fst (Γ (halfLineMk s, x)))).comp _ hDd) hγ).hasFDerivAt
    have hfst : HasDerivAt α ((D (L 1, 0)).1 0) s := hfd.hasDerivAt
    have h1 := HasMFDerivAt.comp (g := fun q : EuclideanHalfSpace 1 × N => (Γ q).2) s
      ((hasMFDerivAt_snd (Γ (halfLineMk s, x))).comp _ hDd) hγ
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t => (Γ (halfLineMk t, x)).2) s (0 : ℝ →L[ℝ] F) := by
      refine (hasMFDerivAt_const x s).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs] with t ht using hline t ht.le
    have hsnd : (D (L 1, 0)).2 = 0 :=
      congrArg (fun M : ℝ →L[ℝ] F => M 1) (hasMFDerivAt_unique h1 h2)
    have hval : D (halfAxis, 0) = ((D (L 1, 0)).1 0 • halfAxis, 0) := by
      rw [← hL1]
      refine Prod.ext ?_ hsnd
      rw [hL1]
      exact eq_smul_halfAxis _
    refine ⟨_, fun hd => ?_, hfst, hval⟩
    have hinj : Injective D :=
      ((Γ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
    have h3 : ((halfAxis, 0) : EuclideanSpace ℝ (Fin 1) × F) = 0 :=
      (injective_iff_map_eq_zero D).1 hinj _ (by rw [hval, hd, zero_smul]; rfl)
    have h4 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) × F => w.1 0) h3
    simp [halfAxis] at h4
  obtain ⟨d, hd, hder, hval⟩ := key u hu
  have hpos : 0 < deriv α u := by
    refine deriv_pos_of_deriv_ne_zero_of_nonneg (δ := u + 1) ?_ ?_
      (fun _ => halfLineCoord_nonneg _) (fun s hs => ?_) ⟨hu, lt_add_one u⟩
    · exact (continuous_halfLineCoord.comp (continuous_fst.comp (Γ.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)))).continuousOn
    · show halfLineCoord (Γ (halfLineMk 0, x)).1 = 0
      rw [h0]
      exact halfLineCoord_mk_of_nonneg le_rfl
    · obtain ⟨d', hd', hder', -⟩ := key s hs.1
      rwa [hder'.deriv]
  exact ⟨d, hder.deriv ▸ hpos, hder, hval⟩

end Line

section Collar

variable {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {c : EuclideanHalfSpace 1 × F.carrier → X}

/-- The vector along a line of a collar. -/
theorem mfderiv_collarLine {top : Bool} {v : ℝ} (hv : 0 < -outward top * v) {x : F.carrier}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c
      (halfLineMk (-outward top * v), x)) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => collarLine c top (t, x)) v 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      (-outward top) • (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c
        (halfLineMk (-outward top * v), x) (halfAxis, 0) : EuclideanSpace ℝ (Fin (2 + 1))) := by
  rw [← mfderiv_halfLine_slice hv hc]
  have hm : HasDerivAt (fun t => -outward top * t) (-outward top) v := by
    simpa using (hasDerivAt_id v).const_mul (-outward top)
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => c (halfLineMk t, x))
      (-outward top * v) :=
    MDifferentiableAt.comp (g := c) (f := fun t => (halfLineMk t, x)) (-outward top * v) hc
      (hasMFDerivAt_halfLine_slice (J := 𝓡 2) hv x).mdifferentiableAt
  have h := mfderiv_comp v hline hm.differentiableAt.mdifferentiableAt
  set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => c (halfLineMk t, x)) (-outward top * v)
  rw [mfderiv_eq_fderiv, hm.hasFDerivAt.fderiv] at h
  refine (congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M 1) h).trans ?_
  show A (ContinuousLinearMap.toSpanSingleton ℝ (-outward top) 1) = (-outward top) • A 1
  rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]

end Collar

end DefectTQFT

end

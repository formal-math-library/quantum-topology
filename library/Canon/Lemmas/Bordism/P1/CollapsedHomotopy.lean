/-
Homotopic p₁-structures have the same collapsed complexified tangent bundle.
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Bordism.P1.CollarFrames
import Canon.Lemmas.Bordism.P1.RelativeClassUnique
import Canon.Lemmas.Manifold.CollarTwist

/-!
# The collapsed complexified tangent bundle under homotopies

Let `α` and `β` be homotopic p₁-structures on the boundary `M` of a compact four-manifold `W`.  The
homotopy, run along the collar of `M`, is an automorphism of the complexified tangent bundle of `W`
that takes the trivialisation along `M` given by `β` to the one given by `α`.  So `TW ⊗ ℂ` descends
by both to the same bundle over `W/M`.

## Main result

* `BordismB.CollapsedComplexTangentBundle.exists_of_homotopic`.
-/

open Bundle Manifold Set Topology
open ComparisonTheorems.FramingNumber (Complexified collapse continuous_realVector realVector)
open scoped ContDiff

noncomputable section

namespace BordismB

attribute [local instance] ComparisonTheorems.FramingNumber.ringHomIsometric_algebraMap

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (W : Bounding (𝓡 3) M o)
  (F : unitInterval → P1Lift o 0)

/-- The parameter of a homotopy at a point of the collar: `1` at height `0`, and `0` from height `1`
on. -/
def collarParameter (p : EuclideanHalfSpace 1 × M) : unitInterval :=
  projIcc 0 1 zero_le_one (1 - halfLineCoord p.1)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The parameter is continuous. -/
theorem continuous_collarParameter : Continuous (collarParameter (M := M)) :=
  continuous_projIcc.comp (continuous_const.sub (continuous_halfLineCoord.comp continuous_fst))

open Classical in
/-- The automorphism of the complexified tangent spaces that runs through a family of p₁-structures
along the collar; off the collar it is the identity. -/
def collarAutomorphism (x : W.carrier) :
    Complexified (TangentSpace boundingCorners x) ≃ₗ[ℂ]
      Complexified (TangentSpace boundingCorners x) :=
  if h : x ∈ range W.collar then
    (collarInverse W (F (collarParameter h.choose)) h.choose).symm.trans
      (collarInverse W (F 0) h.choose)
  else LinearEquiv.refl ℂ _

/-- The automorphism at a point of the collar. -/
theorem collarAutomorphism_collar (p : EuclideanHalfSpace 1 × M) :
    collarAutomorphism W F (W.collar p) =
      (collarInverse W (F (collarParameter p)) p).symm.trans (collarInverse W (F 0) p) := by
  have h : W.collar p ∈ range W.collar := mem_range_self p
  have hp : h.choose = p := W.injective_collar h.choose_spec
  refine (dif_pos h).trans ?_
  rw [hp]

/-- The automorphism at a point of the collar, on the tangent vectors. -/
theorem mk_collarAutomorphism {p : EuclideanHalfSpace 1 × M} {x : W.carrier} (hx : W.collar p = x)
    (w : TangentSpace boundingCorners x) :
    (TotalSpace.mk' (Complexified BoundingModel) (W.collar p) (collarInverse W (F 0) p
        (collarValue W (F (collarParameter p)) p w)) : TotalSpace (Complexified BoundingModel)
        fun x : W.carrier => Complexified (TangentSpace boundingCorners x)) =
      TotalSpace.mk' (Complexified BoundingModel) x (collarAutomorphism W F x (realVector w)) := by
  subst hx
  refine congrArg (TotalSpace.mk _) ?_
  rw [collarAutomorphism_collar, ← collarInverse_collarValue W (F (collarParameter p)) p w]
  exact congrArg (collarInverse W (F 0) p)
    ((collarInverse W (F (collarParameter p)) p).symm_apply_apply _).symm

/-- The automorphism is the identity off the part of the collar of height at most `1`. -/
theorem collarAutomorphism_of_notMem {x : W.carrier}
    (hx : x ∉ W.collar '' {p | halfLineCoord p.1 ≤ 1}) :
    collarAutomorphism W F x = LinearEquiv.refl ℂ _ := by
  by_cases h : x ∈ range W.collar
  · obtain ⟨p, rfl⟩ := h
    have hp : collarParameter p = 0 := projIcc_of_le_left _
      (sub_nonpos.2 (not_le.1 fun hp => hx (mem_image_of_mem _ hp)).le)
    rw [collarAutomorphism_collar, hp, LinearEquiv.symm_trans_self]
  · exact dif_neg h

variable {F}

/-- The automorphism is continuous on the tangent vectors. -/
theorem continuous_collarAutomorphism
    (hF : Continuous fun q : unitInterval × TangentBundle (𝓡 3) M =>
      (F q.1).toFun q.2.proj (0, q.2.2)) :
    Continuous fun v : TangentBundle boundingCorners W.carrier =>
      (TotalSpace.mk' (Complexified BoundingModel) v.proj
        (collarAutomorphism W F v.proj (realVector v.2)) : TotalSpace (Complexified BoundingModel)
        fun x : W.carrier => Complexified (TangentSpace boundingCorners x)) := by
  have hproj : Continuous fun v : TangentBundle boundingCorners W.carrier => v.proj :=
    FiberBundle.continuous_proj BoundingModel _
  have := W.compactSpace_boundary
  have hK : IsClosed (W.collar '' {p | halfLineCoord p.1 ≤ 1}) :=
    isClosed_image_halfLineCoord_le W.isOpenEmbedding_collar.continuous 1
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  by_cases h₀ : v₀.proj ∈ range W.collar
  · have hopen : IsOpen (range W.collar) := W.isOpenEmbedding_collar.isOpen_range
    refine ContinuousOn.continuousAt (s := (fun v => v.proj) ⁻¹' range W.collar) ?_
      ((hopen.preimage hproj).mem_nhds h₀)
    rw [continuousOn_iff_continuous_domRestrict]
    let e := W.isOpenEmbedding_collar.toIsEmbedding.toHomeomorph
    let p : (fun v : TangentBundle boundingCorners W.carrier => v.proj) ⁻¹' range W.collar →
        EuclideanHalfSpace 1 × M := fun y => e.symm ⟨y.1.proj, y.2⟩
    have hp : Continuous p :=
      e.symm.continuous.comp ((hproj.comp continuous_subtype_val).subtype_mk _)
    have hpy (y) : W.collar (p y) = y.1.proj := congrArg Subtype.val (e.apply_symm_apply _)
    refine (continuous_iff_continuousAt.2 fun y => continuousAt_collarInverse W
      (β := fun _ : Unit => F 0) (s := fun _ => ())
      (hF.comp (continuous_const (y := 0) |>.prodMk continuous_snd))
      continuousAt_const hp.continuousAt (continuousAt_collarValue W hF
        (continuous_collarParameter.comp hp).continuousAt hp.continuousAt (w := fun y => y.1.2)
        ?_)).congr fun y => mk_collarAutomorphism W F (hpy y) y.1.2
    refine (continuous_subtype_val.congr fun y => ?_).continuousAt
    exact congrArg (fun x => (TotalSpace.mk' BoundingModel x y.1.2 :
      TangentBundle boundingCorners W.carrier)) (hpy y).symm
  · have h₁ : v₀.proj ∉ W.collar '' {p | halfLineCoord p.1 ≤ 1} := fun h =>
      h₀ (image_subset_range _ _ h)
    have h := (continuous_realVector (F := BoundingModel)
      (E := (TangentSpace boundingCorners : W.carrier → Type)) (v := fun v => v.2)
      continuous_id).continuousAt (x := v₀)
    refine h.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage hproj).mem_nhds h₁] with v hv
    rw [collarAutomorphism_of_notMem W F hv]
    rfl

variable {W} {α β : P1Lift o 0}

/-- At the boundary, the map to the collapsed bundle takes a complexified tangent vector to the
vector of the fibre over the base point with the same coordinates. -/
theorem CollapsedComplexTangentBundle.fiberEquiv_collarInverse
    (X : CollapsedComplexTangentBundle W α) (p : M) (c : Fin 4 → ℂ) :
    TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _
        (X.fiberEquiv _ (collarInverse W α (halfLineMk 0, p) c)) =
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _ (X.framePoint c) := by
  have hp : collapse W (W.collar (halfLineMk 0, p)) = KTheory.collapsePoint _ :=
    KTheory.collapseIncl_of_mem ((W.collar_mem_boundary_iff (halfLineMk 0) p).2
      (halfLineCoord_mk_of_nonneg le_rfl))
  have h : (X.fiberAt hp).toLinearMap =
      ((collarInverse W α (halfLineMk 0, p)).symm.trans X.framePoint).toLinearMap :=
    CollapsedComplexTangentBundle.hom_ext_tangent fun w => by
      refine (X.fiberAt_realVector_collar p hp w).trans (congrArg X.framePoint ?_)
      rw [← collarInverse_collarValue W α (halfLineMk 0, p) w]
      exact ((collarInverse W α (halfLineMk 0, p)).symm_apply_apply _).symm
  refine (X.mk_fiberAt hp _).symm.trans (congrArg (TotalSpace.mk _)
    ((DFunLike.congr_fun h _).trans (congrArg X.framePoint ?_)))
  exact (collarInverse W α (halfLineMk 0, p)).symm_apply_apply c

/-- **Homotopic p₁-structures have the same collapsed bundle.** -/
theorem CollapsedComplexTangentBundle.exists_of_homotopic (X : CollapsedComplexTangentBundle W α)
    (h : α.Homotopic β) : ∃ Y : CollapsedComplexTangentBundle W β,
      Y.toVectorBundleOfRank = X.toVectorBundleOfRank := by
  obtain ⟨F, rfl, rfl, hF, -⟩ := h
  have hF' : Continuous fun q : unitInterval × TangentBundle (𝓡 3) M =>
      (F q.1).toFun q.2.proj (0, q.2.2) :=
    hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  refine ⟨⟨X.toVectorBundleOfRank, fun x => (collarAutomorphism W F x).trans (X.fiberEquiv x),
    X.bundleMap.continuous_toFun.comp (continuous_collarAutomorphism W hF'), X.framePoint,
    fun p w => ?_⟩, rfl⟩
  have hp : collarParameter (halfLineMk 0, p) = 1 := by
    refine projIcc_of_right_le _ ?_
    rw [halfLineCoord_mk_of_nonneg le_rfl, sub_zero]
  refine Eq.trans ?_ (X.fiberEquiv_collarInverse p _)
  refine congrArg (fun c => TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _ (X.fiberEquiv _ c)) ?_
  rw [← collarInverse_collarValue W (F 1) (halfLineMk 0, p) w, collarAutomorphism_collar, hp]
  exact congrArg (collarInverse W (F 0) (halfLineMk 0, p))
    ((collarInverse W (F 1) (halfLineMk 0, p)).symm_apply_apply _)

end BordismB

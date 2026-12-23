import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.FramedFamily

/-!
# The frames of framed families

The frame of a framed family at a point consists of the vertical vectors that the framing sends
to the standard basis.  It is continuous in the point, and the graph of the family consists of
the combinations of the frames with the coordinates of their images.  Conversely a continuous
field of independent vertical vectors of the right number is the frame of a framing.

## Main definitions

* `CobordismProgram.Fold.frame`: the frame at a point.

## Main results

* `CobordismProgram.Fold.mem_graphInf_iff`: the graph in terms of the frame.
* `CobordismProgram.Fold.exists_strSimplex_frame`: the framing of a field of frames.
-/

open Bundle HigherBord

namespace CobordismProgram.Fold

noncomputable section

variable {r n d l : ℕ} {k : Fin d → ℕ}

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n d k l)

/-- The vertical vector that the framing sends to a vector of `ℝ^n`. -/
def frameVec (x : σ.M) (a : EuclideanSpace ℝ (Fin n)) : (Fin r → ℝ) × (Fin d → ℝ) :=
  ((σ.triv x).symm a).1

/-- The frame of a framed family at a point: the vectors with the standard basis as images. -/
def frame (x : σ.M) (i : Fin n) : (Fin r → ℝ) × (Fin d → ℝ) :=
  frameVec σ x (EuclideanSpace.single i 1)

/-- The frame consists of vertical vectors. -/
theorem frame_mem (x : σ.M) (i : Fin n) : frame σ x i ∈ verticalSpace σ.M x :=
  ((σ.triv x).symm _).2

/-- A vertical vector is the combination of the frame with the coordinates of its image. -/
theorem frameVec_eq_sum (x : σ.M) (a : EuclideanSpace ℝ (Fin n)) :
    frameVec σ x a = ∑ i, a i • frame σ x i := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
    (verticalSpace σ.M x.1).subtype ∘ₗ
      ((σ.triv x).symm.toLinearMap : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] verticalSpace σ.M x.1)
  show L a = ∑ i, a i • L (EuclideanSpace.single i 1)
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr a]
  simp [map_sum]

/-- The frame is independent. -/
theorem linearIndependent_frame (x : σ.M) : LinearIndependent ℝ (frame σ x) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map' _
    ((σ.triv x).symm.ker)).map' (verticalSpace σ.M x.1).subtype (Submodule.ker_subtype _) |>
    (Eq.subst (motive := fun f => LinearIndependent ℝ f) (funext fun i => by
      simp [frame, frameVec]))

/-- The frame depends continuously on the point. -/
theorem continuous_frame : Continuous (frame σ) := by
  refine continuous_pi fun i => ?_
  let e := σ.isHomeomorph_triv.homeomorph _
  let s : σ.M → TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Pullback σ.base (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :=
    fun x => TotalSpace.mk' _ x (EuclideanSpace.single i 1)
  have hs : Continuous s := by
    refine (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) σ.base).continuous_iff.2 ?_
    refine continuous_id.prodMk ?_
    refine (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin n))).continuous_iff.2 ?_
    exact σ.continuous_base.prodMk continuous_const
  refine ((continuous_snd.comp continuous_subtype_val).comp
    (e.symm.continuous.comp hs)).congr fun x => ?_
  have h : e ⟨(x.1, frame σ x i), x.2, frame_mem σ x i⟩ = s x :=
    congrArg (TotalSpace.mk' _ x) ((σ.triv x).apply_symm_apply _)
  simp [← h]

/-- The graph of a framed family consists of the combinations of its frames with the coordinates
of their images. -/
theorem mem_graphInf_iff
    (z : GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l) :
    z ∈ σ.graphInf ↔ ∃ x : σ.M, z.1.1 = x.1.toInf ∧
      z.1.2 = extendZeroProd r d
        (∑ i, (show EuclideanSpace ℝ (Fin n) from z.2.2) i • frame σ x i) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨q.1.1, q.2.1⟩, rfl, ?_⟩
    rw [← frameVec_eq_sum]
    exact congrArg (fun u : verticalSpace σ.M q.1.1 => extendZeroProd r d u.1)
      ((σ.triv ⟨q.1.1, q.2.1⟩).symm_apply_apply ⟨q.1.2, q.2.2⟩).symm
  · rintro ⟨x, h1, h2⟩
    rw [← frameVec_eq_sum] at h2
    refine ⟨⟨(x.1, frameVec σ x z.2.2), x.2, ((σ.triv x).symm _).2⟩,
      Prod.ext (Prod.ext h1.symm h2.symm) ?_⟩
    exact TotalSpace.ext rfl (heq_of_eq ((σ.triv x).apply_symm_apply _))

/-- A continuous field of independent vertical vectors, as many as the dimension, is the frame of
a framing of a family; the graph consists of their combinations. -/
theorem exists_strSimplex_frame (τ : PBordSimplex r n d k l)
    (L : τ.M → Fin n → (Fin r → ℝ) × (Fin d → ℝ)) (hL : Continuous L)
    (hmem : ∀ (x : τ.M) i, L x i ∈ verticalSpace τ.M x) (hli : ∀ x, LinearIndependent ℝ (L x)) :
    ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n d k l,
      ρ.toPBordSimplex = τ ∧ ρ.graphInf = {z | ∃ x : τ.M, z.1.1 = x.1.toInf ∧
        z.1.2 = extendZeroProd r d
          (∑ i, (show EuclideanSpace ℝ (Fin n) from z.2.2) i • L x i)} := by
  let A : τ.M → EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) := fun x =>
    ∑ i, ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) _
      (EuclideanSpace.proj i) (L x i)
  have hA : Continuous A := continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) _
      (EuclideanSpace.proj i)).continuous.comp ((continuous_apply i).comp hL)
  have hA' : ∀ x a, A x a = ∑ i, a i • L x i := fun x a => by simp [A]
  have hmemA : ∀ (x : τ.M) a, A x a ∈ verticalSpace τ.M x := fun x a =>
    hA' x a ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem x i)
  have hinj : ∀ x, Function.Injective (A x) := fun x =>
    (injective_iff_map_eq_zero _).2 fun a ha =>
      PiLp.ext (Fintype.linearIndependent_iff.1 (hli x) a (hA' x a ▸ ha))
  have hbij : ∀ x : τ.M, Function.Bijective
      ((A x).toLinearMap.codRestrict (verticalSpace τ.M x.1) (hmemA x)) := fun x => by
    have hin : Function.Injective
        ((A x).toLinearMap.codRestrict (verticalSpace τ.M x.1) (hmemA x)) :=
      fun a b h => hinj x (congrArg Subtype.val h)
    refine ⟨hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hin⟩
    rw [τ.finrank_verticalSpace x.2, finrank_euclideanSpace, Fintype.card_fin]
  let triv := fun x : τ.M => (LinearEquiv.ofBijective _ (hbij x)).symm
  have htriv : ∀ x u, A x (triv x u) = (u : verticalSpace τ.M x.1).1 := fun x u =>
    congrArg Subtype.val ((triv x).symm_apply_apply u)
  refine ⟨StrSimplex.ofContinuous τ (fun _ => PUnit.unit) continuous_const triv ?_, rfl, ?_⟩
  · refine (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin n))).continuous_iff.2
      (continuous_const.prodMk ?_)
    exact EmbeddedFamily.continuous_of_injective_apply
      (A := fun q : verticalBundle τ.M => A ⟨q.1.1, q.2.1⟩) (u := fun q => q.1.2)
      (hA.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
      (continuous_snd.comp continuous_subtype_val) (fun q => hinj _) fun q => htriv _ _
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨q.1.1, q.2.1⟩, rfl, ?_⟩
      rw [← hA']
      exact congrArg (extendZeroProd r d) (htriv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).symm
    · rintro ⟨x, h1, h2⟩
      rw [← hA'] at h2
      refine ⟨⟨(x.1, A x z.2.2), x.2, hmemA x _⟩, Prod.ext (Prod.ext h1.symm h2.symm) ?_⟩
      exact TotalSpace.ext rfl (heq_of_eq ((triv x).apply_symm_apply _))

end

end CobordismProgram.Fold

/-
The 3-ball as a bounding 3-manifold of the sphere.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SpaceBall
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.ProdHalfSpace

/-!
# The 3-ball with boundary the sphere, as a bordism with corners

A 3-dimensional bordism of the bordism bicategory is charted over `[0, ∞) × ([0, ∞) × ℝ)`, a
manifold with boundary over the half-space of dimension 3.  This file moves the second to the
first model by `(x₀, x₁, x₂) ↦ (x₀, (exp x₁, x₂))`, so that a bordism from the empty surface to a
closed surface becomes a bordism with corners from the empty surface to it, with the same
points.  For the closed unit ball of `ℝ³` this gives the ball as a bounding 3-manifold of the
sphere `BordismB.sphere 1`.

## Main definitions

* `BordismB.SignatureBall.modelMap`: the change of models.
* `BordismB.SignatureBall.toTwoBordism`: a bordism from the empty surface to a closed surface, as
  a bordism with corners.

## Main results

* `BordismB.SignatureBall.exists_twoBordism_sphere`: a bordism with corners from the empty
  surface to the sphere whose manifold is homeomorphic to the closed unit ball.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

namespace SignatureBall

open ClosedOrientedManifold (empty)

/-- The change of models `(x₀, x₁, x₂) ↦ (x₀, (exp x₁, x₂))` from the half-space of dimension
three to the product of the half-line and the half-plane, defined everywhere. -/
def modelMap : OpenPartialHomeomorph (EuclideanHalfSpace (2 + 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
  (halfSpaceProdHomeomorph 2).symm.toOpenPartialHomeomorph ≫ₕ
    (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod (EuclideanHalfSpace.expChart 2)

/-- The change of models is defined at every point. -/
theorem mem_source (x : EuclideanHalfSpace (2 + 1)) : x ∈ modelMap.source :=
  ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- The change of models is smooth. -/
theorem contMDiffOn_modelMap (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) k modelMap modelMap.source := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin (2 + 1)) =>
      ((WithLp.toLp 2 fun _ => y.ofLp 0 : EuclideanSpace ℝ (Fin 1)),
        (WithLp.toLp 2 (Function.update (Fin.tail y.ofLp) 0 (Real.exp (y.ofLp 1))) :
          EuclideanSpace ℝ (Fin (1 + 1)))))
    modelMap.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk (contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2)
    (contDiff_piLp' 2 fun i => ?_))
  by_cases h : i = 0
  · subst h
    simpa using (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (1 : Fin (2 + 1)))).exp
  · simpa [Function.update_of_ne h, Fin.tail] using contDiff_piLp_apply (𝕜 := ℝ) 2 (i := i.succ)

/-- The inverse change of models is smooth. -/
theorem contMDiffOn_modelMap_symm (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (2 + 1)) k modelMap.symm modelMap.target := by
  refine contMDiffOn_of_model_eq
    (U := {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1)) | 0 < p.2 0})
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1)) =>
      (WithLp.toLp 2 (Fin.cons (p.1.ofLp 0)
        (Function.update p.2.ofLp 0 (Real.log (p.2.ofLp 0)))) : EuclideanSpace ℝ (Fin (2 + 1))))
    modelMap.symm.continuousOn ?_ ?_ fun x _ => rfl
  · refine (contDiffOn_piLp' 2) fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact ((contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst).contDiffOn
    · simp only [Fin.cons_succ]
      by_cases h : j = 0
      · subst h
        simp only [Function.update_self]
        exact ((contDiff_piLp_apply 2 (i := (0 : Fin 2))).comp contDiff_snd).contDiffOn.log
          fun p hp => ne_of_gt hp
      · simp only [Function.update_of_ne h]
        exact ((contDiff_piLp_apply 2 (i := j)).comp contDiff_snd).contDiffOn
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2

variable {M : ClosedOrientedManifold 2}

/-- The points of a 3-dimensional bordism, charted over `[0, ∞) × ([0, ∞) × ℝ)`. -/
abbrev Carrier (W : BordismB (empty 2) M) : Type :=
  ModelChange modelMap W.carrier fun _ => mem_source _

variable (W : BordismB (empty 2) M)

instance : IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (Carrier W) :=
  ModelChange.isManifold _ _ (contMDiffOn_modelMap ∞) (contMDiffOn_modelMap_symm ∞) _ _

/-- The identity of the points of the bordism, as a diffeomorphism between the two models. -/
def carrierDiffeomorph :
    W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ Carrier W :=
  ModelChange.diffeomorph _ _ (contMDiffOn_modelMap ∞) (contMDiffOn_modelMap_symm ∞) _ _

/-- The orientation of the bordism in the second model. -/
def carrierOrientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (Carrier W) :=
  ModelChange.orientation (contMDiffOn_modelMap 1) (contMDiffOn_modelMap_symm 1) W.orientation

/-- The identity of the half-line times the identity of the outgoing surface between its charts
over the half-plane and over the plane. -/
def sideDiffeomorph (M : ClosedOrientedManifold 2) :
    (EuclideanHalfSpace 1 × OverHalfSpace 2 M.carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡 2)⟯ (EuclideanHalfSpace 1 × M.carrier) :=
  prodCongrDiffeomorph (Diffeomorph.refl _ _ _) (OverHalfSpace.diffeomorph 2 M.carrier ∞).symm

/-- The collar of the outgoing surface in the second model. -/
def collar (p : EuclideanHalfSpace 1 × OverHalfSpace 2 M.carrier) : Carrier W :=
  carrierDiffeomorph W (W.outCollar (sideDiffeomorph M p))

/-- The collar of the outgoing surface in the second model is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (collar W) :=
  (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff (carrierDiffeomorph W)).2
    ((Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff (sideDiffeomorph M)).2
      W.isLocalDiffeomorph_outCollar)

/-- The collar of the outgoing surface in the second model is injective. -/
theorem injective_collar : Injective (collar W) :=
  (carrierDiffeomorph W).injective.comp
    (W.injective_outCollar.comp (sideDiffeomorph M).injective)

/-- The collar of the outgoing surface in the second model reverses orientation. -/
theorem reverses_collar :
    (BordismB.halfLine.prod (OverHalfSpace.orientation 2 M.orientation)).Reverses
      (carrierOrientation W) (collar W) := by
  have h1 : (BordismB.halfLine.prod (OverHalfSpace.orientation 2 M.orientation)).Preserves
      (BordismB.halfLine.prod M.orientation) (sideDiffeomorph M) :=
    Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl _)
      (ModelChange.preserves_equiv_symm _ _ _)
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).mdifferentiable (by simp))
      ((OverHalfSpace.diffeomorph 2 M.carrier ∞).symm.mdifferentiable (by simp))
  have h2 : (BordismB.halfLine.prod M.orientation).Reverses (carrierOrientation W)
      fun p => carrierDiffeomorph W (W.outCollar p) :=
    (ModelChange.reverses_equiv_comp_iff _ _
      (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp))).2 W.reverses_outCollar
  intro p
  exact Manifold.Orientation.PreservesAt.comp
    (g := fun q => carrierDiffeomorph W (W.outCollar q)) (f := sideDiffeomorph M) (h2 _) (h1 p)
    (((carrierDiffeomorph W).contMDiff.comp
      W.isLocalDiffeomorph_outCollar.contMDiff).mdifferentiable (by simp) _)
    ((sideDiffeomorph M).mdifferentiable (by simp) _)

/-- The boundary in the second model is the collar at half-line coordinate `0`. -/
theorem boundary_carrier :
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Carrier W) = collar W '' {p | p.1.1 0 = 0} := by
  rw [ModelChange.boundary_eq (contMDiffOn_modelMap ∞) (contMDiffOn_modelMap_symm ∞) (by simp)
    W.carrier fun _ => mem_source _, W.boundary_eq]
  have h0 : W.inCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  rw [h0, empty_union, image_image]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(sideDiffeomorph M).symm p, hp, by
      rw [collar, (sideDiffeomorph M).apply_symm_apply]
      rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨sideDiffeomorph M p, hp, rfl⟩

variable [CompactSpace M.carrier] [T2Space M.carrier]

/-- A bordism from the empty surface to the closed surface `M`, as a bordism with corners from
the empty surface to `M` charted over the half-plane: the points are the same. -/
def toTwoBordism :
    TwoBordism (emptyBordism (empty 1) (empty 1))
      (BordismB.ofClosed (M := empty 1) (N := empty 1) (OverHalfSpace 2 M.carrier)
        (OverHalfSpace.orientation 2 M.orientation)) :=
  haveI := isEmpty_cylinder_empty 1
  { carrier := Carrier W
    orientation := carrierOrientation W
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := collar W
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_collar W
    injective_targetCollar := injective_collar W
    reverses_targetCollar := reverses_collar W
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [boundary_carrier]
      have h1 : (fun p : EuclideanHalfSpace 1 × (emptyBordism (empty 1) (empty 1)).carrier =>
          (isEmptyElim p.2 : Carrier W)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      have h2 : (fun p : EuclideanHalfSpace 1 × (cylinder (empty 1)).carrier =>
          (isEmptyElim p.2 : Carrier W)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      rw [h1, h2, empty_union, union_empty, union_empty]
      rfl }

/-- **The ball bounds the sphere.**  There is a bordism with corners from the empty surface to
the sphere whose manifold is homeomorphic to the closed unit ball of `ℝ³`. -/
theorem exists_twoBordism_sphere :
    ∃ V : TwoBordism (emptyBordism (empty 1) (empty 1)) (BordismB.sphere 1),
      Nonempty (V.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨W, ι, hsm, -, hrange, -⟩ := exists_spaceBall
  exact ⟨toTwoBordism W, ⟨(ModelChange.homeomorph modelMap W.carrier fun _ => mem_source
      _).symm.trans
    ((hsm.contMDiff.continuous.isClosedEmbedding hsm.injective).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange))⟩⟩

end SignatureBall

end BordismB

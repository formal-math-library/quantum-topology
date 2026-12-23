/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces

/-!
# The elbows of a theory with gluing anomaly

The elbows over an extended surface, weighted in every way, pair its space with that of the
reversed surface without degeneracy.  The weights are chosen so that the Maslov correction of
cutting a cylinder into two elbows cancels.

## Main definitions

* `ShortProofs.SurgeryHQFT.revSurface`: the reversed extended surface.
* `ShortProofs.SurgeryHQFT.capW`, `ShortProofs.SurgeryHQFT.cupW`: the weighted elbows.

## Main results

* `ShortProofs.SurgeryHQFT.exists_weight_lid_eq`: the two elbows are in duality.
* `ShortProofs.SurgeryHQFT.eq_zero_of_capPairing`: non-degeneracy.
-/

open Set Topology AlgebraicTopology HQFT DefectTQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe v w

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The opposite orientation keeps a subspace Lagrangian. -/
theorem isLagrangian_reverseManifold (M : ExtendedXSurface X x) :
    (toClosedSurface (reverseManifold M.toXManifold)).IsLagrangianB M.lagrangian := by
  show BordismB.ClosedOrientedManifold.IsLagrangianB (BordismB.ClosedOrientedManifold.mk
    M.toXManifold.M M.toXManifold.orientation.reverse.toOrientation) M.lagrangian
  rw [ManifoldOrientation.toOrientation_reverse]
  exact M.isLagrangian.reverse

/-- An extended surface with the opposite orientation. -/
@[reducible] def revSurface (M : ExtendedXSurface X x) : ExtendedXSurface X x :=
  ⟨reverseManifold M.toXManifold, M.lagrangian, isLagrangian_reverseManifold M⟩

variable (X x) in
/-- The empty extended surface. -/
@[reducible] def emptySurface : ExtendedXSurface X x where
  toXManifold := HQFT.Model.emptyX X x 2
  lagrangian := ⊥
  isLagrangian :=
    have : IsEmpty (toClosedSurface (HQFT.Model.emptyX X x 2)).carrier :=
      inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _

variable (M : ExtendedXSurface X x)

/-- The weighted cylinder. -/
@[reducible] def cylW (n : ℤ) : WeightedXCobordism X x where
  toXCobordism := M.toXManifold.cylinderCobordism
  lagrangian₀ := M.lagrangian
  isLagrangian₀ := M.isLagrangian
  lagrangian₁ := M.lagrangian
  isLagrangian₁ := M.isLagrangian
  weight := n

/-- The weighted elbow with both ends incoming. -/
@[reducible] def capW (n : ℤ) : WeightedXCobordism X x where
  toXCobordism := cap M.toXManifold.cylinderCobordism
  lagrangian₀ := (unionSurface M (revSurface M) (capUnion M.toXManifold)).lagrangian
  isLagrangian₀ := (unionSurface M (revSurface M) (capUnion M.toXManifold)).isLagrangian
  lagrangian₁ := (emptySurface X x).lagrangian
  isLagrangian₁ := (emptySurface X x).isLagrangian
  weight := n

/-- The weighted elbow with both ends outgoing. -/
@[reducible] def cupW (n : ℤ) : WeightedXCobordism X x where
  toXCobordism := cup M.toXManifold.cylinderCobordism
  lagrangian₀ := (emptySurface X x).lagrangian
  isLagrangian₀ := (emptySurface X x).isLagrangian
  lagrangian₁ := (unionSurface (revSurface M) M (cupUnion M.toXManifold)).lagrangian
  isLagrangian₁ := (unionSurface (revSurface M) M (cupUnion M.toXManifold)).isLagrangian
  weight := n

/-- The disjoint union of two weighted cobordisms. -/
@[reducible] def sumW (W V : WeightedXCobordism X x) : WeightedXCobordism X x where
  toXCobordism := sumCobordism W.toXCobordism V.toXCobordism
  lagrangian₀ := (unionSurface W.base₀ V.base₀
    (sumCobordismUnion W.toXCobordism V.toXCobordism).base₀).lagrangian
  isLagrangian₀ :=
    isLagrangianB_union W.base₀ V.base₀ _
      (sumCobordismUnion W.toXCobordism V.toXCobordism).base₀
  lagrangian₁ := (unionSurface W.base₁ V.base₁
    (sumCobordismUnion W.toXCobordism V.toXCobordism).base₁).lagrangian
  isLagrangian₁ :=
    isLagrangianB_union W.base₁ V.base₁ _
      (sumCobordismUnion W.toXCobordism V.toXCobordism).base₁
  weight := W.weight + V.weight

/-- The incoming surface of a disjoint union. -/
def sumW₀ (W V : WeightedXCobordism X x) : W.base₀.DisjointUnion V.base₀ (sumW W V).base₀ :=
  ⟨(sumCobordismUnion W.toXCobordism V.toXCobordism).base₀, rfl⟩

/-- The outgoing surface of a disjoint union. -/
def sumW₁ (W V : WeightedXCobordism X x) : W.base₁.DisjointUnion V.base₁ (sumW W V).base₁ :=
  ⟨(sumCobordismUnion W.toXCobordism V.toXCobordism).base₁, rfl⟩

/-- The regrouping in the middle respects the subspaces. -/
def middleIso (a b : ℤ) : (sumW (cylW M 0) (cupW M a)).base₁.Iso
    (sumW (capW M b) (cylW M 0)).base₀ where
  toXHomeomorph := zigzagMiddle M.toXManifold
  map_lagrangian := by
    let A := M.toXManifold.M
    let i₁ : C(A, A ⊕ (A ⊕ A)) := ⟨Sum.inl, continuous_inl⟩
    let i₂ : C(A, A ⊕ (A ⊕ A)) := ⟨Sum.inr ∘ Sum.inl, continuous_inr.comp continuous_inl⟩
    let i₃ : C(A, A ⊕ (A ⊕ A)) := ⟨Sum.inr ∘ Sum.inr, continuous_inr.comp continuous_inr⟩
    let T : Submodule ℝ (singularCohomologyB ℝ (A ⊕ (A ⊕ A)) ℝ 1) :=
      M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 i₁) ⊓
        (M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 i₂) ⊓
          M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 i₃))
    refine Eq.trans (b := T) ?_ ?_
    · refine (map_diffeomorph_eq_comap _ _).trans ?_
      refine (Submodule.comap_inf _ _ _).trans ?_
      refine Eq.trans (congrArg₂ (· ⊓ ·) ?_ ?_) (inf_assoc _ _ _)
      · refine (congrArg (Submodule.comap _) (Submodule.comap_inf _ _ _)).trans ?_
        refine (Submodule.comap_inf _ _ _).trans (congrArg₂ (· ⊓ ·) ?_ ?_) <;>
          exact (congrArg (Submodule.comap _) (comap_comap_comp _ _ _)).trans
            (comap_comap_map _ _ _ (fun _ => rfl) _)
      · exact comap_comap_map _ _ _ (fun _ => rfl) _
    · refine (congrArg₂ (· ⊓ ·) rfl ?_).symm
      refine (Submodule.comap_inf _ _ _).trans (congrArg₂ (· ⊓ ·) ?_ ?_) <;>
        exact comap_comap_map _ _ _ (fun _ => rfl) _

/-- The incoming surface of a cylinder beside the outgoing elbow is the surface. -/
def botIso (a : ℤ) : (sumW (cylW M 0) (cupW M a)).base₀.Iso M where
  toXHomeomorph := zigzagBot M.toXManifold
  map_lagrangian := by
    have : IsEmpty (emptySurface X x).toXManifold.M :=
      inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
    have := subsingleton_singularCohomology_of_subsingleton ℝ (emptySurface X x).toXManifold.M ℝ
      one_ne_zero
    refine (map_diffeomorph_eq_comap _ _).trans (le_antisymm (le_inf ?_ ?_) ?_)
    · exact le_rfl
    · intro c _
      exact (congrArg (· ∈ (⊥ : Submodule ℝ _)) (Subsingleton.elim _ 0)).mpr (zero_mem _)
    · exact inf_le_left

/-- The outgoing surface of the incoming elbow beside a cylinder is the surface. -/
def topIso (b : ℤ) : (sumW (capW M b) (cylW M 0)).base₁.Iso M where
  toXHomeomorph := zigzagTop M.toXManifold
  map_lagrangian := by
    have : IsEmpty (emptySurface X x).toXManifold.M :=
      inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
    have := subsingleton_singularCohomology_of_subsingleton ℝ (emptySurface X x).toXManifold.M ℝ
      one_ne_zero
    refine (map_diffeomorph_eq_comap _ _).trans (le_antisymm (le_inf ?_ ?_) ?_)
    · intro c _
      exact (congrArg (· ∈ (⊥ : Submodule ℝ _)) (Subsingleton.elim _ 0)).mpr (zero_mem _)
    · exact le_rfl
    · exact inf_le_right

variable {k : Type w} [CommRing k] (E : ExtendedHQFT X x k)

/-- A cylinder of weight zero acts as the identity. -/
theorem τ_cylW (a : E.space M) : E.τ (cylW M 0) a = a := by
  have h := LinearMap.congr_fun (E.τ_cylinder (W := cylW M 0) M.toXManifold.cylinderData
    (isoRefl M) (isoRefl M) rfl rfl rfl) a
  refine Eq.trans ?_ (h.trans (act_eq_refl E (isoRefl M) (fun _ => rfl) a))
  exact congrArg (E.τ (cylW M 0)) (act_eq_refl E (isoRefl M) (fun _ => rfl) a).symm

/-- The law of disjoint unions for `ShortProofs.SurgeryHQFT.sumW`. -/
theorem τ_sumW (W V : WeightedXCobordism X x) (u : E.space (sumW W V).base₀) :
    E.tensorIso (sumW₁ W V) (E.τ (sumW W V) u) =
      TensorProduct.map (E.τ W) (E.τ V) (E.tensorIso (sumW₀ W V) u) :=
  LinearMap.congr_fun (E.τ_disjointUnion (sumCobordismUnion W.toXCobordism V.toXCobordism)
    (sumW₀ W V) (sumW₁ W V) rfl rfl rfl) u

/-- A cylinder is glued from the two weighted pieces, for a suitable weight of the outgoing
elbow, whatever the weight of the incoming one. -/
theorem exists_weight_isGluing (b : ℤ) : ∃ c : ℤ, WeightedXCobordism.IsGluing (W := cylW M 0)
    (sumW (cylW M 0) (cupW M c)) (sumW (capW M b) (cylW M 0)) (middleIso M c b)
    (zigzag M.toXManifold) := by
  obtain ⟨β, hβ, -⟩ := (sumW (cylW M 0) (cupW M 0)).isLagrangian₁
  let m := β.maslovIndexB (sumW (cylW M 0) (cupW M 0)).pushLagrangian
    (sumW (cylW M 0) (cupW M 0)).lagrangian₁
    ((sumW (capW M b) (cylW M 0)).pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨(middleIso M 0 b).toXHomeomorph.toDiffeomorph,
        (middleIso M 0 b).toXHomeomorph.toDiffeomorph.continuous⟩))
  refine ⟨m - b, (botIso M _).map_lagrangian, (topIso M b).map_lagrangian, β, hβ, ?_⟩
  show (0 : ℤ) = (0 + (m - b)) + (b + 0) - m
  omega

/-- The middle surface cut after its first piece. -/
def cutUnion (b : ℤ) :
    M.DisjointUnion (cupW M 0).base₁ (sumW (capW M b) (cylW M 0)).base₀ where
  toDisjointUnion := transportUnion
    (sumCobordismUnion M.toXManifold.cylinderCobordism
      (cup M.toXManifold.cylinderCobordism)).base₁ (zigzagMiddle M.toXManifold)
  lagrangian_eq := by
    let e := (zigzagMiddle M.toXManifold).toDiffeomorph
    have h := (middleIso M 0 b).map_lagrangian
    rw [map_diffeomorph_eq_comap] at h
    have h' := congrArg
      (Submodule.comap (singularCohomologyB.map ℝ ℝ 1 ⟨e, e.continuous⟩)) h
    refine Eq.trans ?_ (h'.trans ((Submodule.comap_inf _ _ _).trans
      (congrArg₂ (· ⊓ ·) (comap_comap_map _ _ _ (fun _ => rfl) _)
        (comap_comap_map _ _ _ (fun _ => rfl) _))))
    exact ((comap_comap_map _ _ (ContinuousMap.id _) (fun m => e.apply_symm_apply m) _).trans
      ((congrArg (fun f => Submodule.comap f _) (singularCohomologyB.map_id ℝ ℝ 1)).trans
        (Submodule.comap_id _))).symm

/-- A vector beside the unit on the incoming surface of the first piece is the vector. -/
theorem act_botIso (c : ℤ) (hE : IsEmpty (cupW M c).base₀.toXManifold.M) (a : E.space M) :
    E.act (botIso M c) ((E.tensorIso (sumW₀ (cylW M 0) (cupW M c))).symm
      (a ⊗ₜ (E.unitIso (cupW M c).base₀ hE).symm 1)) = a := by
  let u := (E.tensorIso (sumW₀ (cylW M 0) (cupW M c))).symm
    (a ⊗ₜ (E.unitIso (cupW M c).base₀ hE).symm 1)
  have h := LinearMap.congr_fun (E.tensorIso_unit_right (sumW₀ (cylW M 0) (cupW M c)) hE
    (isoSymm (botIso M c)) fun m => rfl) u
  have h' : E.act (isoSymm (botIso M c)) a = u := by
    refine ((E.act (isoSymm (botIso M c))).eq_symm_apply).1 ?_
    refine Eq.trans ?_ h
    exact (rid_map_unit (E.tensorIso (sumW₀ (cylW M 0) (cupW M c)))
      (E.unitIso (cupW M c).base₀ hE) a).symm
  show E.act (botIso M c) u = a
  rw [← h']
  exact (congrArg (E.act (botIso M c)) (act_symm_apply E (botIso M c) a)).trans
    ((E.act (botIso M c)).apply_symm_apply a)

/-- The outgoing surface of the incoming elbow is empty. -/
theorem isEmpty_capW₁ (μ : ℤ) : IsEmpty (capW M μ).base₁.toXManifold.M :=
  inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)

/-- The incoming surface of the outgoing elbow is empty. -/
theorem isEmpty_cupW₀ (ν : ℤ) : IsEmpty (cupW M ν).base₀.toXManifold.M :=
  inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)

/-- **The two weighted elbows over an extended surface are in duality**, for suitable weights: a
vector is the combination of the second factors of the tensor of the outgoing elbow with the
numbers that the incoming elbow gives for the first ones. -/
theorem exists_weight_lid_eq (μ : ℤ) : ∃ ν : ℤ, ∀ {k : Type w} [CommRing k]
    (E : ExtendedHQFT X x k) (a : E.space M), TensorProduct.lid k (E.space M)
      (TensorProduct.map ((E.unitIso _ (isEmpty_capW₁ M μ)).toLinearMap ∘ₗ E.τ (capW M μ) ∘ₗ
        (E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))).symm.toLinearMap ∘ₗ
          TensorProduct.mk k _ _ a) LinearMap.id
        (E.tensorIso (unionData (revSurface M) M (cupUnion M.toXManifold))
          (E.τ (cupW M ν) ((E.unitIso _ (isEmpty_cupW₀ M ν)).symm 1)))) = a := by
  obtain ⟨ν, hg⟩ := exists_weight_isGluing M μ
  refine ⟨ν, fun {k} _ E a => ?_⟩
  let W₀ := sumW (cylW M 0) (cupW M ν)
  let W₁ := sumW (capW M μ) (cylW M 0)
  let o := (E.unitIso _ (isEmpty_cupW₀ M ν)).symm 1
  let u := (E.tensorIso (sumW₀ (cylW M 0) (cupW M ν))).symm (a ⊗ₜ o)
  -- the image in the middle
  have hmid : E.tensorIso (sumW₁ (cylW M 0) (cupW M ν)) (E.τ W₀ u) =
      a ⊗ₜ E.τ (cupW M ν) o := by
    refine (τ_sumW E _ _ u).trans ?_
    show TensorProduct.map (E.τ (cylW M 0)) (E.τ (cupW M ν))
      (E.tensorIso (sumW₀ (cylW M 0) (cupW M ν))
        ((E.tensorIso (sumW₀ (cylW M 0) (cupW M ν))).symm (a ⊗ₜ o))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (· ⊗ₜ[k] E.τ (cupW M ν) o) (τ_cylW M E a)
  -- the regrouping
  let cut := cutUnion M μ
  let w := E.act (middleIso M ν μ) (E.τ W₀ u)
  let c := E.tensorIso (unionData (revSurface M) M (cupUnion M.toXManifold)) (E.τ (cupW M ν) o)
  have hnat : E.tensorIso cut w = a ⊗ₜ E.τ (cupW M ν) o := by
    refine (LinearMap.congr_fun (E.tensorIso_natural (sumW₁ (cylW M 0) (cupW M ν)) cut
      (isoRefl _) (isoRefl _) (middleIso M ν μ) (fun _ => rfl) fun _ => rfl) (E.τ W₀ u)).trans ?_
    show TensorProduct.map _ _ (E.tensorIso (sumW₁ (cylW M 0) (cupW M ν)) (E.τ W₀ u)) = _
    rw [hmid]
    exact (TensorProduct.map_tmul _ _ _ _).trans
      (congrArg₂ (· ⊗ₜ[k] ·) (act_eq_refl E _ (fun _ => rfl) _)
        (act_eq_refl E _ (fun _ => rfl) _))
  let L : E.space (revSurface M) →ₗ[k] E.space (capW M μ).base₀ :=
    (E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))).symm.toLinearMap ∘ₗ
      TensorProduct.mk k _ _ a
  have hassoc : E.tensorIso (sumW₀ (capW M μ) (cylW M 0)) w =
      TensorProduct.map L LinearMap.id c := by
    apply ((E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))).rTensor
      (E.space M)).injective
    apply (TensorProduct.assoc k (E.space M) (E.space (revSurface M)) (E.space M)).injective
    have h := LinearMap.congr_fun (E.tensorIso_assoc
      (unionData M (revSurface M) (capUnion M.toXManifold)) (sumW₀ (capW M μ) (cylW M 0))
      (unionData (revSurface M) M (cupUnion M.toXManifold)) cut
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl) w
    refine h.trans ?_
    show TensorProduct.map LinearMap.id
      (E.tensorIso (unionData (revSurface M) M (cupUnion M.toXManifold))).toLinearMap
      (E.tensorIso cut w) = _
    rw [hnat]
    exact (assoc_rTensor_map
      (E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))) a c).symm
  -- the gluing
  have hglue := LinearMap.congr_fun (E.τ_gluing (W := cylW M 0) (middleIso M ν μ)
    (zigzag M.toXManifold) (botIso M ν) (topIso M μ) rfl rfl hg) u
  have ha : E.act (topIso M μ) (E.τ W₁ w) = a :=
    (hglue.symm.trans (congrArg (E.τ (cylW M 0)) (act_botIso M E ν (isEmpty_cupW₀ M ν) a))).trans
      (τ_cylW M E a)
  -- the outgoing surface of the second piece
  have htop := LinearMap.congr_fun (E.tensorIso_unit_left (sumW₁ (capW M μ) (cylW M 0))
    (isEmpty_capW₁ M μ) (isoSymm (topIso M μ)) fun _ => rfl) (E.τ W₁ w)
  have hsymm : (E.act (isoSymm (topIso M μ))).symm (E.τ W₁ w) = a :=
    (LinearEquiv.symm_apply_eq _).2 ((((act_symm_apply E (topIso M μ) a).trans
      ((LinearEquiv.symm_apply_eq _).2 ha.symm))).symm)
  have hmap : TensorProduct.map ((E.unitIso _ (isEmpty_capW₁ M μ)).toLinearMap ∘ₗ
      E.τ (capW M μ) ∘ₗ L) LinearMap.id =
      (TensorProduct.map (E.unitIso _ (isEmpty_capW₁ M μ)).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map (E.τ (capW M μ)) (E.τ (cylW M 0))) ∘ₗ TensorProduct.map L LinearMap.id :=
    TensorProduct.ext' fun z m => congrArg (_ ⊗ₜ[k] ·) (τ_cylW M E m).symm
  refine Eq.trans (congrArg (TensorProduct.lid k (E.space M))
    ((LinearMap.congr_fun hmap c).trans ?_)) (htop.trans hsymm)
  exact congrArg (TensorProduct.map (E.unitIso _ (isEmpty_capW₁ M μ)).toLinearMap LinearMap.id)
    ((τ_sumW E _ _ w).trans (congrArg (TensorProduct.map _ _) hassoc)).symm

/-- **A weighted elbow pairs the spaces of an extended surface and of its reverse without
degeneracy, whatever its weight.** -/
theorem eq_zero_of_capPairing_weight (μ : ℤ) (a : E.space M)
    (ha : ∀ z : E.space (revSurface M), E.τ (capW M μ)
      ((E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))).symm (a ⊗ₜ z)) = 0) :
    a = 0 := by
  obtain ⟨ν, h⟩ := exists_weight_lid_eq M μ
  refine (h E a).symm.trans ((congrArg (TensorProduct.lid k (E.space M)) ?_).trans (map_zero _))
  refine (LinearMap.congr_fun (congrArg (TensorProduct.map · LinearMap.id) (a₂ := 0)
    (LinearMap.ext fun z => ?_)) _).trans (LinearMap.congr_fun (TensorProduct.map_zero_left _) _)
  exact (congrArg (E.unitIso _ (isEmpty_capW₁ M μ)) (ha z)).trans (map_zero _)

/-- **The weighted elbows pair the spaces of an extended surface and of its reverse without
degeneracy.** -/
theorem eq_zero_of_capPairing (a : E.space M)
    (ha : ∀ (n : ℤ) (z : E.space (revSurface M)), E.τ (capW M n)
      ((E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))).symm (a ⊗ₜ z)) = 0) :
    a = 0 :=
  eq_zero_of_capPairing_weight M E 0 a (ha 0)

end ShortProofs.SurgeryHQFT

end

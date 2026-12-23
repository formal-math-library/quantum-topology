/-
The field on a cylinder that a path of connections gives.
-/
import Canon.Lemmas.Bordism.CircleProductCut
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ChernSimons.Prequantum.Families
import Canon.Lemmas.FurtherTheory.ChernSimons.BundleSum

/-!
# The connection of a path of connections on the cylinder

A smooth path `γ` of connections on a bundle `P` over a closed oriented surface `Σ` is a connection
on the bundle `[0, 1] × P` over the cylinder `[0, 1] × Σ`.  Its restriction to the boundary is
`γ 1` on the end at `1` and `γ 0` on the end at `0`, whose orientation is the opposite one.

## Main definitions and results

* `ChernSimons.SurfaceBundle.cylinderField`: the field on the cylinder.
* `ChernSimons.SurfaceBundle.topEnd`, `ChernSimons.SurfaceBundle.bottomEnd`: its ends.
* `ChernSimons.SurfaceBundle.isUnion_ends`: they make up the boundary field.
-/

open Bundle MulOpposite Set Manifold
open BordismB.CircleProduct (cylinderBend)
open FurtherTheory (sumBundle)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] (P : SurfaceBundle I G)

/-- The bundle `[0, 1] × P` over the cylinder `[0, 1] × Σ`. -/
def cylinderBundle : PrincipalBundle.{0} G (cylinderBend P.surface).carrier :=
  P.bundle.prod (Icc (0 : ℝ) 1) (BordismB.cylinderDiffeomorph P.surface).symm.toHomeomorph

instance : ChartedSpace (ModelProd (EuclideanHalfSpace 1) P.HQ) P.cylinderBundle.E :=
  inferInstanceAs (ChartedSpace _ (Icc (0 : ℝ) 1 × P.bundle.E))

instance : IsManifold ((𝓡∂ 1).prod P.IQ) ∞ P.cylinderBundle.E :=
  inferInstanceAs (IsManifold ((𝓡∂ 1).prod P.IQ) ∞ (Icc (0 : ℝ) 1 × P.bundle.E))

/-- It is a smooth bundle. -/
theorem isSmooth_cylinderBundle : P.cylinderBundle.IsSmooth (𝓡∂ 3) I ((𝓡∂ 1).prod P.IQ) := by
  let Q := P.bundle.prod (Icc (0 : ℝ) 1) (Homeomorph.refl (Icc (0 : ℝ) 1 × P.surface.carrier))
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) P.HQ) Q.E :=
    P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := EuclideanHalfSpace 1) (Icc (0 : ℝ) 1)
  have : IsManifold ((𝓡∂ 1).prod P.IQ) ∞ Q.E :=
    P.bundle.isManifold_prodTotal P.IQ (𝓡∂ 1) (Icc (0 : ℝ) 1)
  have h : Q.IsSmooth ((𝓡∂ 1).prod (𝓡 2)) I ((𝓡∂ 1).prod P.IQ) :=
    P.isSmooth.prod (𝓡∂ 1) (Icc (0 : ℝ) 1)
  let f : Q.E → P.cylinderBundle.E := fun z => z
  have hf : IsLocalDiffeomorph ((𝓡∂ 1).prod P.IQ) ((𝓡∂ 1).prod P.IQ) ∞ f :=
    (Diffeomorph.refl ((𝓡∂ 1).prod P.IQ) (Icc (0 : ℝ) 1 × P.bundle.E) ∞).isLocalDiffeomorph
  have hs := FurtherTheory.isSmooth_at hf (fun _ _ => rfl)
    (BordismB.cylinderDiffeomorph P.surface).symm.isLocalDiffeomorph h
    Function.injective_id (BordismB.cylinderDiffeomorph P.surface).symm.injective (fun _ => rfl)
    fun p _ _ => ⟨p, rfl⟩
  refine ⟨fun q => (hs q).1, fun b => ?_, h.contMDiff_smul⟩
  obtain ⟨q, rfl⟩ := P.cylinderBundle.surjective_proj b
  exact (hs q).2

/-- The copy of the bundle `P` over the slice at `t`. -/
def slice (t : Icc (0 : ℝ) 1) (q : P.bundle.E) : P.cylinderBundle.E := (t, q)

/-- It is smooth. -/
theorem contMDiff_slice (t : Icc (0 : ℝ) 1) :
    ContMDiff P.IQ ((𝓡∂ 1).prod P.IQ) ∞ (P.slice t) :=
  contMDiff_const.prodMk contMDiff_id

/-- The bundle maps of the two ends, at `1` and at `0`. -/
abbrev ends : (sumBundle P.bundle P.bundle).E → P.cylinderBundle.E :=
  Sum.elim (P.slice 1) (P.slice 0)

/-- They are smooth. -/
theorem contMDiff_ends : ContMDiff P.IQ ((𝓡∂ 1).prod P.IQ) ∞ P.ends :=
  (P.contMDiff_slice 1).sumElim (P.contMDiff_slice 0)

variable {P} [LieGroup I ∞ G] {γ : ℝ → P.Connection}

/-- The connection of a path `γ` of connections on the bundle over the cylinder: it is `γ t` on the
slice at `t` and has no component along the parameter. -/
def cylinderConnection (γ : ℝ → P.Connection) (z : P.cylinderBundle.E) :
    TangentSpace ((𝓡∂ 1).prod P.IQ) z →L[ℝ] GroupLieAlgebra I G :=
  (γ (show Icc (0 : ℝ) 1 × P.bundle.E from z).1).1 (show Icc (0 : ℝ) 1 × P.bundle.E from z).2 ∘L
    mfderiv ((𝓡∂ 1).prod P.IQ) P.IQ
      (fun w : P.cylinderBundle.E => (show Icc (0 : ℝ) 1 × P.bundle.E from w).2) z

/-- For a smooth path it is a connection. -/
theorem isConnection_cylinderConnection (hγ : P.IsSmoothFamily γ) :
    P.cylinderBundle.IsConnection I ((𝓡∂ 1).prod P.IQ) P.isSmooth_cylinderBundle
      (cylinderConnection γ) := by
  let _ := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := EuclideanHalfSpace 1) (Icc (0 : ℝ) 1)
  have := P.bundle.isManifold_prodTotal P.IQ (𝓡∂ 1) (Icc (0 : ℝ) 1)
  have h := isConnection_familyConnection (IX := 𝓡∂ 1) (γ := fun t : Icc (0 : ℝ) 1 => γ t)
    (ContMDiff.comp hγ ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd))
  exact ⟨h.contMDiff, h.equivariant, h.vertical⟩

/-- The disjoint union of two copies of the bundle is smooth. -/
theorem isSmooth_sumBundle (A : P.Connection) :
    (sumBundle P.bundle P.bundle).IsSmooth (𝓡 2) I P.IQ :=
  (FurtherTheory.exists_sumConnection (J := 𝓡 2) (K := P.IQ) P.isSmooth P.isSmooth contMDiff_id
    contMDiff_id contMDiff_id contMDiff_id contMDiff_id contMDiff_id contMDiff_id contMDiff_id
    A.2 A.2).choose

/-- **The field on the cylinder** `[0, 1] × Σ` of a smooth path of connections. -/
@[reducible] def cylinderField (hγ : P.IsSmoothFamily γ) : ThreeManifoldField I G where
  carrier := (cylinderBend P.surface).carrier
  orientation := (cylinderBend P.surface).orientation
  EP := EuclideanSpace ℝ (Fin 1) × P.EQ
  HP := ModelProd (EuclideanHalfSpace 1) P.HQ
  IP := (𝓡∂ 1).prod P.IQ
  bundle := P.cylinderBundle
  isSmooth := P.isSmooth_cylinderBundle
  connection := cylinderConnection γ
  isConnection := isConnection_cylinderConnection hγ
  boundary :=
    { surface := P.surface.sum P.surface.reverse
      EQ := P.EQ
      HQ := P.HQ
      IQ := P.IQ
      bundle := sumBundle P.bundle P.bundle
      isSmooth := isSmooth_sumBundle (γ 0)
      connection := fun q => cylinderConnection γ (P.ends q) ∘L
        mfderiv P.IQ ((𝓡∂ 1).prod P.IQ) P.ends q
      isConnection := PrincipalBundle.isConnection_comp_mfderiv (isSmooth_sumBundle (γ 0))
        P.contMDiff_ends (by rintro g (q | q) <;> rfl) (isConnection_cylinderConnection hγ) }
  incl := (cylinderBend P.surface).outEnd
  contMDiff_incl := (cylinderBend P.surface).contMDiff_outEnd
  isBoundary := (cylinderBend P.surface).isBoundary_outEnd_of_empty
  restriction := P.ends
  mem_connectionMaps := ⟨P.contMDiff_ends, by rintro g (q | q) <;> rfl, fun _ => rfl⟩
  proj_restriction := by
    rintro (q | q)
    · exact (Equiv.symm_apply_eq _).2
        (BordismB.CircleProduct.cylinder_ends P.surface (P.bundle.proj q)).1.symm
    · exact (Equiv.symm_apply_eq _).2
        (BordismB.CircleProduct.cylinder_ends P.surface (P.bundle.proj q)).2.symm

/-- The slice of the cylinder at `t` restricts the connection of the path to `γ t`. -/
theorem cylinderConnection_slice (t : Icc (0 : ℝ) 1) (q : P.bundle.E) :
    cylinderConnection γ (P.slice t q) ∘L mfderiv P.IQ ((𝓡∂ 1).prod P.IQ) (P.slice t) q =
      (γ t).1 q := by
  have h := comp_mfderiv_comp (IM := P.IQ) (IN := (𝓡∂ 1).prod P.IQ) (IK := P.IQ)
    (g := fun w : Icc (0 : ℝ) 1 × P.bundle.E => w.2) mdifferentiable_snd
    (f := fun q : P.bundle.E => ((t, q) : Icc (0 : ℝ) 1 × P.bundle.E))
    (mdifferentiable_const.prodMk mdifferentiable_id) (γ t).1 q
  exact h.symm.trans ((congrArg (fun L : P.EQ →L[ℝ] P.EQ => ((γ t).1 q : P.EQ →L[ℝ] E) ∘L L)
    mfderiv_id).trans (ContinuousLinearMap.comp_id _))

/-- The end of the cylinder at `1`. -/
@[reducible] def topEnd (hγ : P.IsSmoothFamily γ) :
    SurfaceField.Hom (P.field (γ 1)) (cylinderField hγ).boundary where
  base := Sum.inl
  contMDiff_base := ContMDiff.inl
  injective_base := Sum.inl_injective
  preserves := Manifold.Orientation.preserves_inl _ _
  map := Sum.inl
  mem_connectionMaps := ⟨ContMDiff.inl, fun _ _ => rfl, fun q =>
    (comp_mfderiv_comp (P.contMDiff_ends.mdifferentiable (by simp))
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)) (cylinderConnection γ) q).symm.trans
      (cylinderConnection_slice 1 q)⟩
  proj_map _ := rfl

/-- The end of the cylinder at `0`, with the opposite orientation. -/
@[reducible] def bottomEnd (hγ : P.IsSmoothFamily γ) :
    SurfaceField.Hom (P.field (γ 0)).reverse (cylinderField hγ).boundary where
  base := Sum.inr
  contMDiff_base := ContMDiff.inr
  injective_base := Sum.inr_injective
  preserves := Manifold.Orientation.preserves_inr _ _
  map := Sum.inr
  mem_connectionMaps := ⟨ContMDiff.inr, fun _ _ => rfl, fun q =>
    (comp_mfderiv_comp (P.contMDiff_ends.mdifferentiable (by simp))
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)) (cylinderConnection γ) q).symm.trans
      (cylinderConnection_slice 0 q)⟩
  proj_map _ := rfl

/-- The boundary field is the disjoint union of the two ends. -/
theorem isUnion_ends (hγ : P.IsSmoothFamily γ) :
    SurfaceField.IsUnion (topEnd hγ) (bottomEnd hγ) :=
  isCompl_range_inl_range_inr

end ChernSimons.SurfaceBundle

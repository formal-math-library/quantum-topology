/-
A closed model with two tubes as a solid tube glued to a reversed one.
-/
import Canon.Bordism.Dual
import Canon.Bordism.ProjectivePlaneStable.Proofs.TwoTubeCut
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubeModels
import Canon.Lemmas.Bordism.GluckTwistDiffeomorph

/-!
# Two solid tubes

A closed four-manifold glued from two tubes of two-spheres by `G` is the composite of `S² × D²`,
as a bordism from the empty manifold to `S² × S¹`, with the reverse of `S² × D²` relabelled by
`(s, θ) ↦ (G (s, θ), θ)`.

## Main results

* `BordismB.HandleCalculus.SquareFree.exists_solidTubes`: the factorisation.
* `BordismB.HandleCalculus.SquareFree.exists_solidTubePair`: models of `S² × S²` and of the sum of
  the two
  projective planes are composites of one solid tube with two reversed ones.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.HandleCalculus.SquareFree

open Manifold.CircleSurgery SphereDiscModel

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The model of a tube about a sphere. -/
private abbrev Tube : Type := S2 × EuclideanSpace ℝ (Fin 2)

/-- The empty three-manifold. -/
private abbrev O : ClosedOrientedManifold 3 := ClosedOrientedManifold.empty 3

/-- The bordism `V` is realised by `κ` as `S² × D²`, its outgoing end read through `g`. -/
def IsSolidTube (V : BordismB O SphereCircle.manifold) (κ : V.carrier → Tube)
    (g : SphereCircle.manifold.carrier → S2) : Prop :=
  IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) V κ ∧
    range κ = {q | ‖q.2‖ ≤ 1} ∧
    ∀ y, κ (V.outEnd y) = (g y, circleVector (SphereCircle.prod y).2)

/-- Solid tubes with the same reading of the end have one class. -/
theorem IsSolidTube.mk_eq {V V' : BordismB O SphereCircle.manifold} {κ : V.carrier → Tube}
    {κ' : V'.carrier → Tube} {g : SphereCircle.manifold.carrier → S2} (h : IsSolidTube V κ g)
    (h' : IsSolidTube V' κ' g) : Hom.mk V = Hom.mk V' :=
  Hom.mk_eq_mk (h.1.equiv h'.1 (h.2.1.trans h'.2.1.symm) (fun x => isEmptyElim x)
    fun y => (h.2.2 y).trans (h'.2.2 y).symm)

/-- The fibre coordinate of the reading of a point of the collar. -/
theorem collar_zero (y : SphereCircle.manifold.carrier) :
    collar (0, y) = ((SphereCircle.prod y).1, circleVector (SphereCircle.prod y).2) := by
  rw [collar_eq (by norm_num)]
  simp

/-- **A two-tube model is a solid tube followed by a reversed one.** -/
theorem exists_solidTubes {X : BordismB O O} {G : S2 × Circle → S2} {F₁ F₂ : Tube → X.carrier}
    (hm : Manifold.IsTwoTubeModel G X.orientation F₁ F₂) :
    ∃ (V R : BordismB O SphereCircle.manifold) (κ : V.carrier → Tube) (ρ : R.carrier → Tube),
      IsSolidTube V κ (fun y => (SphereCircle.prod y).1) ∧
      IsSolidTube R ρ (fun y => G (SphereCircle.prod y)) ∧
      Hom.mk X = (Hom.mk V).comp (Hom.reverse (Hom.mk R)) := by
  have : Nonempty Tube := nonempty_sphereDisc
  obtain ⟨W₁, W₂, κ, ι, hcomp, h₁, h₂, hr₁, hr₂, ho₁, hi₂, -, -⟩ :=
    (isDomain_self X).exists_cut_tube (F := F₁) isRadialCollar_discCollar hm.smooth₁
      hm.injective₁ hm.preserves₁
      (fun a _ _ => by rw [range_id]; exact univ_mem)
      (fun x => isEmptyElim x) (fun b => isEmptyElim b)
  let F : Tube → X.carrier := F₂ ∘ Prod.map id planeConj
  have hC : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (Prod.map id planeConj : Tube → Tube) := fun q =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1)
      (planeConj.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph q.2)
  have hCC : ∀ q : Tube, Prod.map id planeConj (Prod.map id planeConj q) = q := fun q =>
    Prod.ext rfl (by
      show planeConj (planeConj q.2) = q.2
      ext i
      fin_cases i <;> simp [planeConj_apply])
  have hCi : Injective (Prod.map id planeConj : Tube → Tube) :=
    injective_id.prodMap planeConj.injective
  have hFi : Injective F := hm.injective₂.comp hCi
  have hFd : ∀ q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F q := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (hC q) (hm.smooth₂ _)
  have hFo : ∀ q, ((Manifold.sphereOrientation 2).prod
      (Manifold.Orientation.euclidean 2)).PreservesAt (-X.orientation) F q := fun q =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hm.preserves₂ _))
      (preservesAt_neg_prodMap_planeConj q)
      ((hm.smooth₂ _).contMDiffAt.mdifferentiableAt (by simp))
      ((hC q).contMDiffAt.mdifferentiableAt (by simp))
  have hrange : range ι = F '' {q | ‖q.2‖ ≤ 1} := by
    rw [hr₂, range_id, ← compl_eq_univ_sdiff, compl_image_tube_of_isTwoTubeModel hm]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨Prod.map id planeConj q, by
        show ‖planeConj q.2‖ ≤ 1
        rw [LinearIsometryEquiv.norm_map]
        exact hq, congrArg F₂ (hCC q)⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨Prod.map id planeConj q, ?_, rfl⟩
      show ‖planeConj q.2‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map]
      exact hq
  have hneg : IsDomain (-X.orientation) W₂.reverse ι :=
    ⟨h₂.1, h₂.2.1, h₂.2.2.1, Manifold.Orientation.preserves_neg_neg_iff.2 h₂.2.2.2⟩
  let ρ : W₂.reverse.carrier → Tube := invFunOn F univ ∘ ι
  have hρ : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      W₂.reverse ρ :=
    hneg.pull isOpen_univ hFi.injOn (fun q _ => ⟨hFd q, hFo q⟩)
      (hrange.subset.trans (image_mono (subset_univ _)))
  have hinv : ∀ q, invFunOn F univ (F q) = q := fun q => hFi.injOn.leftInvOn_invFunOn (mem_univ q)
  refine ⟨W₁, W₂.reverse, κ, ρ, ⟨h₁, ?_, fun y => (ho₁ y).trans (collar_zero y)⟩, ⟨hρ, ?_,
    fun y => ?_⟩, ?_⟩
  · rw [hr₁, range_id, preimage_univ, inter_univ]
  · show range (invFunOn F univ ∘ ι) = _
    rw [range_comp, hrange, image_image]
    simp [hinv]
  · show invFunOn F univ (ι (W₂.inEnd y)) = _
    rw [hi₂ y, collar_zero, ← hinv (G (SphereCircle.prod y), circleVector (SphereCircle.prod y).2)]
    congr 1
    show F₁ _ = F₂ (G _, planeConj (circleVector _))
    have hpc := planeConj_circleVector (SphereCircle.prod y).2⁻¹
    rw [inv_inv] at hpc
    rw [hpc]
    simpa using (hm.glue (SphereCircle.prod y).1 (SphereCircle.prod y).2 1 one_pos).symm
  · rw [← hcomp]
    show (Hom.mk W₁).comp (Hom.mk W₂) = (Hom.mk W₁).comp (Hom.mk W₂.reverse.reverse)
    rw [reverse_reverse]

/-- **The product and the twisted model share a solid tube.**  The second tube of the twisted one
is the first, relabelled by the Gluck twist. -/
theorem exists_solidTubePair {X X' : BordismB O O} {F₁ F₂ : Tube → X.carrier}
    {G₁ G₂ : Tube → X'.carrier} (hm : Manifold.IsTwoTubeModel Prod.fst X.orientation F₁ F₂)
    (hm' : Manifold.IsTwoTubeModel (fun p => (gluckTwist p).1) X'.orientation G₁ G₂) :
    ∃ (τ : SphereCircle.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.manifold.carrier)
      (hτ : SphereCircle.manifold.orientation.Preserves SphereCircle.manifold.orientation τ)
      (V R : BordismB O SphereCircle.manifold) (κ : V.carrier → Tube) (ρ : R.carrier → Tube),
      IsSolidTube V κ (fun y => (SphereCircle.prod y).1) ∧
      IsSolidTube R ρ (fun y => (gluckTwist (SphereCircle.prod y)).1) ∧
      Hom.mk R = (Hom.mk V).comp (Hom.ofDiffeo τ hτ) ∧
      Hom.mk X = (Hom.mk V).comp (Hom.reverse (Hom.mk V)) ∧
      Hom.mk X' = (Hom.mk V).comp (Hom.reverse (Hom.mk R)) := by
  obtain ⟨V, R₀, κ, ρ₀, hV, hR₀, hX⟩ := exists_solidTubes hm
  obtain ⟨V', R, κ', ρ, hV', hR, hX'⟩ := exists_solidTubes hm'
  obtain ⟨g, hg, hge⟩ := exists_gluckTwistDiffeo
  have hτ : SphereCircle.manifold.orientation.Preserves SphereCircle.manifold.orientation g.symm :=
    hg.diffeomorph_symm
  refine ⟨g.symm, hτ, V, R, κ, ρ, hV, hR, ?_, by rw [hX, hR₀.mk_eq hV],
    by rw [hX', hV'.mk_eq hV]⟩
  have h : IsSolidTube (V.relabelOut g.symm hτ) κ
      (fun y => (gluckTwist (SphereCircle.prod y)).1) := by
    refine ⟨⟨hV.1.1, hV.1.2.1, hV.1.2.2.1, hV.1.2.2.2⟩, hV.2.1, fun y => ?_⟩
    refine (hV.2.2 (g y)).trans ?_
    simp only [hge]
    rfl
  rw [Hom.mk_comp_ofDiffeo]
  exact hR.mk_eq h

end BordismB.HandleCalculus.SquareFree

/-
The translated pants as recoloured reflected pants.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.NetTarget
import Canon.Bridge.Proofs.CGP.State.Pants.ReflectRecognition
import Canon.Bridge.Proofs.CGP.State.Pants.Scalars
import Canon.Bridge.Proofs.CGP.State.Pants.SourceGraph
import Canon.Bridge.Proofs.CGP.State.Pants.SourceMap
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsVector

/-!
# The image of the pants

The move of the pants takes a reading of the pants of the first construction to the turned
recoloured net of the pants of the second construction, with a class that vanishes on low paths.
So the reading, relabelled between grading spheres, is the recoloured reflection of pants.

## Main results

* `CGP.PantsMoves.isDiffeomorphic_relabel_image`: a reading of pants as reflected recoloured
  pants.
* `CGP.isDiffeomorphic_toOther_sphereImage`: the same for the translation into the second
  construction.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (collarModel EmbeddedRibbonGraph IsOrientationPreserving)
open Canon.RoundPants (domain bordism)

namespace CGP.PantsMoves

open Canon.DecoratedSurface (Relabelling gradingSphere)
open Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- Relabellings of the two surfaces keep the values of the class on paths. -/
theorem pathValue_relabel_relabelIn {R S T U : Canon.DecoratedSurface r}
    (M : Canon.DecoratedCobordism S T) (K : Relabelling R S) (L : Relabelling T U)
    {a b : M.Complement} (γ : Path a b) (ha : a.1 ∈ M.basePoints) (hb : b.1 ∈ M.basePoints)
    (ha' : a.1 ∈ ((M.relabelIn K).relabel L).basePoints)
    (hb' : b.1 ∈ ((M.relabelIn K).relabel L).basePoints) :
    Canon.RelativeCohomologyOne.pathValue (X := M.Complement)
        (s := Subtype.val ⁻¹' ((M.relabelIn K).relabel L).basePoints)
        γ ha' hb' ((M.relabelIn K).relabel L).omega =
      Canon.RelativeCohomologyOne.pathValue γ ha hb M.omega := by
  obtain ⟨f, hf⟩ := Canon.RelativeCohomologyOne.mk_surjective M.omega
  show Canon.RelativeCohomologyOne.pathValue (X := M.Complement)
    (s := Subtype.val ⁻¹' ((M.relabelIn K).relabel L).basePoints) γ ha' hb'
    (Canon.RelativeCohomologyOne.map (X := M.Complement)
      (s := Subtype.val ⁻¹' ((M.relabelIn K).relabel L).basePoints)
      (t := Subtype.val ⁻¹' (M.relabelIn K).basePoints) _ _
      (Canon.RelativeCohomologyOne.map (X := M.Complement)
        (s := Subtype.val ⁻¹' (M.relabelIn K).basePoints) _ _ M.omega)) = _
  rw [← hf]
  rfl

variable [NeZero r]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther}

/-- A reading of pants, read between reflected recoloured grading spheres, is the recoloured
reflection of pants. -/
theorem isDiffeomorphic_relabel_image {k l j : ℤ} (h : j = k + l)
    {p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)} (hp : p.IsPants k l j h)
    {J} (hJ : p.IsReading (F p) J)
    {Q : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r j)} (hQ : Q.IsPants k l) :
    (((F p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm).relabel
      (sphereImage r j)).IsDiffeomorphic
      ((((Canon.CobordismTransport.reflectRecolour (sigmaRecolouring r)).map Q).relabelIn
        ((Canon.CobordismTransport.reflectRecolour (sigmaRecolouring r)).pair (gradingSphere r k)
          (gradingSphere r l))).relabelIn ((sphereImage r k).sum (sphereImage r l))) := by
  subst h
  obtain ⟨ι, hι, hcol, hfig, hzero, hweight⟩ := id hp
  obtain ⟨G, hG⟩ := exists_pantsMove
  obtain ⟨ιN, φA, hplanar, hl', hr', ho', hlowA, oA, hinA, houtA, hcA⟩ :=
    hG.exists_carried_netGraph (r := r) hQ
  obtain ⟨φ, hφι, oφ, hinφ, houtφ, hlow⟩ := hG.exists_sourceMap hJ hι hcol hfig hzero
  have hc := hG.isCarriedBy_netGraph hJ hι hfig oA hinA houtA hcA hφι hinφ houtφ
  let θ := sigmaRecolouring r
  let t := (sphere r k).toOtherSum (sphere r l)
  let E := ((sphereImage r k).sum (sphereImage r l)).trans
    ((Canon.CobordismTransport.reflectRecolour θ).pair (gradingSphere r k) (gradingSphere r l))
  let L := sphereImage r (k + l)
  let W := ((F p).relabelIn (E.symm.trans t.symm)).relabel L
  let ψ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ Q.Carrier := φ.trans φA.symm
  have oψ : IsOrientationPreserving W.bordism.orientation (-Q.bordism.orientation) ψ :=
    ((Canon.isOrientationPreserving_neg_neg_iff).2 oA.symm_diffeomorph).comp oφ
      (φA.symm.mdifferentiable (by simp)) (φ.mdifferentiable (by simp))
  have hin : ∀ x, ψ (W.bordism.inFace x) = Q.bordism.inFace x := fun x ↦ by
    refine φA.symm_apply_eq.2 ((hinφ _).trans ((hinA x).trans ?_).symm)
    refine congrArg bordism.inFace ?_
    rcases x with x | x
    exacts [congrArg Sum.inl (rowTurn.apply_symm_apply x).symm,
      congrArg Sum.inr (rowTurn.apply_symm_apply x).symm]
  have hout : ∀ y, ψ (W.bordism.outFace y) = Q.bordism.outFace y := fun y ↦
    φA.symm_apply_eq.2 ((houtφ _).trans
      ((congrArg bordism.outFace (rowTurn.apply_symm_apply y)).trans (houtA y).symm))
  have hcarried : EmbeddedRibbonGraph.IsCarriedBy ψ W.graph
      (Q.graph.turnAround.recolourAlong θ) :=
    EmbeddedRibbonGraph.IsCarriedBy.trans (g := φA.symm) φ.contMDiff φA.symm.contMDiff
      (fun y ↦ (φA.symm.mfderivToContinuousLinearEquiv (by simp) y).injective)
      hc ((hcA.symm.turnAround).recolourAlong θ)
  have hw : W.weight = -Q.weight := by
    show (F p).weight = -Q.weight
    rw [hJ.weight, hweight, hQ.2.1, neg_zero]
  have hb : W.basePoints ⊆ (F p).basePoints :=
    ((postcomp_basePoints ((F p).relabelIn (E.symm.trans t.symm)).bordism L).trans
      (precomp_basePoints (F p).bordism (E.symm.trans t.symm))).subset
  have hlow' : ∀ (a b : W.Complement) (ha : a.1 ∈ W.basePoints) (hb' : b.1 ∈ W.basePoints),
      ∃ γ : Path a b, (∀ s, ιN (ψ (γ s).1) 2 ≤ 0) ∧
        Canon.RelativeCohomologyOne.pathValue γ ha hb' W.omega = 0 := fun a b ha hb' ↦ by
    obtain ⟨γ, hγ, hv⟩ := hlow a b (hb ha) (hb hb')
    exact ⟨γ, fun s ↦ hlowA _ (le_of_eq_of_le
        (congrArg (fun z ↦ domain.val z 2) (φA.apply_symm_apply _)) (hγ s)),
      (pathValue_relabel_relabelIn (F p) (E.symm.trans t.symm) L γ (hb ha) (hb hb') ha hb').trans
        hv⟩
  have key : W.IsDiffeomorphic (Q.reflect.recolour θ) :=
    hQ.isDiffeomorphic_reflect_recolour hplanar hl' hr' ho' θ hw ψ oψ hin hout hcarried hlow'
  refine IsDiffeomorphic.trans ?_ (isDiffeomorphic_relabelIn_relabelIn _ _ _).symm
  refine IsDiffeomorphic.trans ?_ (key.relabelIn E)
  refine IsDiffeomorphic.trans ?_ (isDiffeomorphic_relabelIn_relabel _ _ L)
    |>.trans (isDiffeomorphic_relabelIn_congr _ fun _ ↦ rfl)
  refine IsDiffeomorphic.relabel ?_ L
  refine IsDiffeomorphic.trans (isDiffeomorphic_relabelIn_congr _ fun x ↦ ?_)
    (isDiffeomorphic_relabelIn_relabelIn _ _ _).symm
  exact congrArg t.toDiffeomorph.symm (E.toDiffeomorph.symm_apply_apply x).symm

end CGP.PantsMoves

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- The translated pants, relabelled between grading spheres, are reflected recoloured pants. -/
theorem isDiffeomorphic_toOther_sphereImage (k l j : ℤ) (h : j = k + l)
    (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)) (hp : p.IsPants k l j h)
    (Q : Canon.DecoratedCobordism ((Canon.DecoratedSurface.gradingSphere r k).disjointUnion
      (Canon.DecoratedSurface.gradingSphere r l)) (Canon.DecoratedSurface.gradingSphere r j))
    (hQ : Q.IsPants k l) :
    (((toOtherTranslation r p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm).relabel
      (sphereImage r j)).IsDiffeomorphic
      ((((Canon.CobordismTransport.reflectRecolour (sigmaRecolouring r)).map Q).relabelIn
        ((Canon.CobordismTransport.reflectRecolour (sigmaRecolouring r)).pair
          (Canon.DecoratedSurface.gradingSphere r k)
          (Canon.DecoratedSurface.gradingSphere r l))).relabelIn
        ((sphereImage r k).sum (sphereImage r l))) :=
  PantsMoves.isDiffeomorphic_relabel_image (F := toOtherTranslation r) h hp p.isReading_toOther hQ

end CGP

end

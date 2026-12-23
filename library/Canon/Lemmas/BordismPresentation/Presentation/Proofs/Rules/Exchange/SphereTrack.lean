/-
The tracks of a birth over the components which it keeps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cover
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Birth
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Opposite

/-!
# What a standard birth carries

A cell glued with the identity of a bordism has a track from every point of that bordism in the
source to the same point in the target.  So the standard birth carries every circle to the circle
beside the new sphere, and the standard death is the same class read backwards.

## Main results

* `BordismPresentation.Generation.exists_track_hglue_id`: the tracks.
* `BordismPresentation.StandardPiece.carried_birth`: the circles carried by a standard birth.
* `BordismPresentation.StandardPiece.reverse_cls_birth`: the standard death.
-/

open Set Function Topology BordismB BordismB.TwoBordism CategoryTheory
open scoped unitInterval Manifold
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation

namespace Generation

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

private theorem coord_zero_lt {r : ℝ} (hr : 0 < r) : (halfLineMk 0).1 0 < r := by
  show Manifold.halfLineCoord (halfLineMk 0) < r
  rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl]

/-- **The tracks of a cell beside an identity.** -/
theorem exists_track_hglue_id {S T : BordismB M N} (a : Class S T) {U : BordismB N P}
    {R Q : BordismB M P} (p : CollarDiffeo R (glue S U)) (q : CollarDiffeo (glue T U) Q)
    {V : TwoBordism R Q} (hV : Class.mk V = Class.vcomp (Class.ofDiffeo p)
      (Class.vcomp (Class.hglue a (Class.id U)) (Class.ofDiffeo q))) :
    ∃ F : C(U.carrier × I, V.carrier),
      (∀ u, F (u, 0) = V.sourceCollar (halfLineMk 0, p.symm (glueR S U u))) ∧
        ∀ u, F (u, 1) = V.targetCollar (halfLineMk 0, q (glueR T U u)) := by
  obtain ⟨W, W', X, j, j', -, hW', hX', hX⟩ := Class.isHComp_hglue a (Class.id U)
  obtain ⟨-, -, ⟨⟨-, hjc⟩, -⟩, -, -, ⟨ε₁, hε₁, hsrc⟩, ε₂, hε₂, htar⟩ := hX
  obtain ⟨ψ, -, ε₃, hε₃, hψs, hψt, -⟩ := Class.mk_eq_mk_iff.1 hW'.symm
  rw [← hX', ← Class.mk_relabelTarget, ← Class.mk_relabelSource] at hV
  obtain ⟨Θ, -, ε₄, hε₄, hΘs, hΘt, -⟩ := Class.mk_eq_mk_iff.1 hV.symm
  have h0 : ∀ u : U.carrier,
      (TwoBordism.cylinder U).sourceCollar (halfLineMk 0, u) = ((0 : I), u) := fun u => by
    refine Prod.ext (Subtype.ext ?_) rfl
    show ((cylinderInCollar U.carrier (halfLineMk 0, u)).1 : ℝ) = 0
    rw [cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [collarProfile]
  have h1 : ∀ u : U.carrier,
      (TwoBordism.cylinder U).targetCollar (halfLineMk 0, u) = ((1 : I), u) := fun u => by
    refine Prod.ext (Subtype.ext ?_) rfl
    show ((cylinderOutCollar U.carrier (halfLineMk 0, u)).1 : ℝ) = 1
    rw [cylinderOutCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [collarProfile]
  have hc : Continuous fun y : U.carrier × I => Θ (j' (ψ (y.2, y.1))) :=
    Θ.continuous.comp (hjc.comp (ψ.continuous.comp (continuous_snd.prodMk continuous_fst)))
  refine ⟨⟨_, hc⟩, fun u => ?_, fun u => ?_⟩
  · show Θ (j' (ψ ((0 : I), u))) = _
    rw [← h0, hψs _ (coord_zero_lt hε₃), (hsrc _ (coord_zero_lt hε₁)).2]
    refine Eq.trans ?_ (hΘs (_, _) (coord_zero_lt hε₄))
    refine congrArg Θ ?_
    show _ = X.sourceCollar (halfLineMk 0, p (p.symm (glueR S U u)))
    rw [p.apply_symm_apply]
  · show Θ (j' (ψ ((1 : I), u))) = _
    rw [← h1, hψt _ (coord_zero_lt hε₃), (htar _ (coord_zero_lt hε₂)).2]
    refine Eq.trans ?_ (hΘt (_, _) (coord_zero_lt hε₄))
    refine congrArg Θ ?_
    show _ = X.targetCollar (halfLineMk 0, q.symm (q (glueR T U u)))
    rw [q.symm_apply_apply]

/-- The left unit of a bordism without boundary fixes its points. -/
theorem leftUnitDiffeo_glueR_of_isEmpty [IsEmpty M.carrier] (W : BordismB M N) {δ : ℝ}
    (hδ : 0 < δ) (w : W.carrier) :
    leftUnitDiffeo W δ hδ (glueR (BordismB.cylinder M) W w) = w := by
  rw [leftUnitDiffeo_glueR]
  exact Manifold.collarTwist_of_notMem_range (fun ⟨y, _⟩ => IsEmpty.false y.2) _

end Generation

namespace StandardPiece

open Generation Surgery Model
open TwoBordism (Class)

variable {J : BuildInput} (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree)

/-- A standard surface beside a new sphere. -/
def keep (hs : List ℕ) :
    C((standardSurface (builtModel hA) hs).carrier,
      (standardSurface (builtModel hA) (0 :: hs)).carrier) :=
  ⟨fun z => surfaceEquiv (closedValue (builtModel hA) (0 :: hs))
      (glueR (componentValue (builtModel hA) 0) (closedValue (builtModel hA) hs)
        ((surfaceEquiv (closedValue (builtModel hA) hs)).symm z)),
    (surfaceEquiv (closedValue (builtModel hA) (0 :: hs))).continuous.comp
      ((isGluing_glueL_glueR (componentValue (builtModel hA) 0)
        (closedValue (builtModel hA) hs)).continuous_right.comp
        (surfaceEquiv (closedValue (builtModel hA) hs)).symm.continuous)⟩

/-- A standard surface is kept as the other components. -/
theorem keep_surfaceEquiv (hs : List ℕ) (v : (closedValue (builtModel hA) hs).carrier) :
    keep hA hs (surfaceEquiv (closedValue (builtModel hA) hs) v) =
      surfaceEquiv _ (glueR (componentValue (builtModel hA) 0) _ v) := by
  show surfaceEquiv _ (glueR _ _ ((surfaceEquiv _).symm (surfaceEquiv _ v))) = _
  rw [Diffeomorph.symm_apply_apply]

/-- **A standard birth carries every circle beside the new sphere.** -/
theorem carried_birth (hs : List ℕ)
    (a : C(Circle, (standardSurface (builtModel hA) hs).carrier)) :
    Carried (Cell.cls (builtModel hA) (.birth hs)) (some a) (some ((keep hA hs).comp a)) := by
  let C := value J.data (closedStandard.{0} hs)
  obtain ⟨hv, -⟩ := dataValue_birthPara J.data hs C rfl
  have hp := (isCylinderOf_leftUnitor C).symm
  have hq := (((isCylinderOf_leftUnitor J.data.counit).symm.whiskerLeft
    J.data.unit).whiskerRight C)
  obtain ⟨W, hW⟩ := (Cell.cls (builtModel hA) (.birth hs)).exists_rep
  have e : toClass (Hom.mk W) = (builtModel hA).paragraph (birthPara hs) :=
    (congrArg toClass hW).trans (Cell.toClass_cls _ (.birth hs))
  have e' := eq_of_heq ((heq_of_eq e).trans (hv.trans
    (heq_of_eq (congrArg₂ Class.vcomp hp (congrArg (Class.vcomp _) hq)))))
  rw [toClass_mk] at e'
  obtain ⟨F, hF0, hF1⟩ := exists_track_hglue_id (U := closedValue (builtModel hA) hs) _ _ _ e'
  let T := twoCarrierEquiv W
  let G : C(I × Circle, W.carrier) :=
    ⟨fun r => T.symm (F ((surfaceEquiv (closedValue (builtModel hA) hs)).symm (a r.2), r.1)),
      T.symm.continuous.comp (F.continuous.comp
        (((surfaceEquiv (closedValue (builtModel hA) hs)).symm.continuous.comp
          (a.continuous.comp continuous_snd)).prodMk continuous_fst))⟩
  refine .some ⟨W, hW.symm, .inl ⟨⟨G, fun u => ?_, fun u => ?_⟩⟩⟩
  · show (twoCarrierEquiv W).symm (F (_, 0)) = W.inEnd (a u)
    rw [hF0]
    show (twoCarrierEquiv W).symm (twoCarrierEquiv W (W.inCollar (collarEquiv _ (halfLineMk 0,
      _)))) = _
    rw [Diffeomorph.symm_apply_apply]
    refine congrArg (fun z => W.inCollar (halfLineMk 0, z)) ?_
    show surfaceEquiv _ (leftUnitDiffeo _ 1 one_pos (glueR _ _ _)) = a u
    erw [leftUnitDiffeo_glueR_of_isEmpty]
    exact (surfaceEquiv (closedValue (builtModel hA) hs)).apply_symm_apply _
  · show (twoCarrierEquiv W).symm (F (_, 1)) = W.outEnd (keep hA hs (a u))
    rw [hF1]
    show (twoCarrierEquiv W).symm (twoCarrierEquiv W (W.outCollar (collarEquiv _ (halfLineMk 0,
      _)))) = _
    rw [Diffeomorph.symm_apply_apply]
    refine congrArg (fun z => W.outCollar (halfLineMk 0, z)) ?_
    show surfaceEquiv _ (glueDiffeo _ (CollarDiffeo.refl _) (glueR _ _ _)) = keep hA hs (a u)
    erw [glueDiffeo_glueR]
    rfl

include hI in
/-- **The standard death is the standard birth read backwards.** -/
theorem reverse_cls_birth (hs : List ℕ) :
    (Hom.reverse (Cell.cls (builtModel hA) (.birth hs)) :
        standardSurface (builtModel hA) (0 :: hs) ⟶ standardSurface (builtModel hA) hs) =
      Cell.cls (builtModel hA) (.death hs) := by
  obtain ⟨x, hx, hx', -⟩ := exists_birthHandle hI hA hs
  rw [show Cell.cls (builtModel hA) (.birth hs) = x from
    toClass_injective ((Cell.toClass_cls _ (.birth hs)).trans hx.symm)]
  exact toClass_injective (hx'.trans (Cell.toClass_cls _ (.death hs)).symm)

end StandardPiece

end BordismPresentation

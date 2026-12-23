/-
Automorphisms of values supported in a piece, and the handedness of collar turns.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.TwistInterchange
import Canon.Lemmas.BordismPresentation.Generation.Proofs.CollarTurnTwist
import Canon.Lemmas.BordismPresentation.Generation.Twists.SeamCollar
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Cells supported in pieces

An automorphism of a 1-cell of the bordism bicategory is supported in a piece when it is the
mapping cylinder of an isomorphism which moves only points of the piece, by a given map of it.
Whiskering and transport along mapping cylinders keep this.  A turn of a seam collar in a piece of
a closed surface gives, for one handedness which is the same for all of them, a Dehn twist.

## Main definitions

* `BordismPresentation.Action.IsOrientedPiece`: orientation preserving pieces.
* `BordismPresentation.Action.IsPieceAut x F L`: the cell `x` is `L` in the piece `F`.
* `BordismPresentation.Action.twistSign`, `IsTwistCell x c`: the handedness and twist cells.

## Main results

* `BordismPresentation.Action.IsPieceAut.before`, `after`, `carry`, `comp`: stability.
* `BordismPresentation.Action.isTwistCell_of_seamTurn`: turns of seam collars.
-/

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord lineOrientation)

noncomputable section

namespace BordismPresentation.Action

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Generation (IsInteriorPiece isInteriorPiece_glueL isInteriorPiece_glueR
  isInteriorPiece_collarDiffeo preservesAt_glueL_comp preservesAt_glueR_comp
  glueDiffeo_refl_extends_left glueDiffeo_refl_extends_right isInteriorPoint_iff_notMem)
open BordismPresentation.MappingClass

variable {M N P M' N' M'' N'' : ClosedOrientedManifold 1}

/-- A piece which preserves orientation inside. -/
structure IsOrientedPiece (S : BordismB M N) (T : BordismB M' N') (F : S.carrier → T.carrier) :
    Prop where
  /-- It is a piece. -/
  piece : IsInteriorPiece S T F
  /-- It preserves orientation at interior points. -/
  preserves : ∀ w, (𝓡∂ 2).IsInteriorPoint w → S.orientation.PreservesAt T.orientation F w

variable {S : BordismB M N} {T : BordismB M' N'} {F : S.carrier → T.carrier}

/-- The identity is an oriented piece. -/
theorem isOrientedPiece_id : IsOrientedPiece S S (fun w => w) :=
  ⟨⟨continuous_id, Function.injective_id,
      fun w _ => (Diffeomorph.refl (𝓡∂ 2) S.carrier ∞).isLocalDiffeomorph w⟩,
    fun w _ => Manifold.Orientation.preservesAt_id _ w⟩

/-- Oriented pieces compose. -/
theorem IsOrientedPiece.comp {U : BordismB M'' N''} {G : T.carrier → U.carrier}
    (hG : IsOrientedPiece T U G) (hF : IsOrientedPiece S T F) : IsOrientedPiece S U (G ∘ F) :=
  ⟨hG.piece.comp hF.piece, fun w hw => (hG.preserves _ (hF.piece.isInteriorPoint hw)).comp
    (hF.preserves w hw)
    ((hG.piece.isLocalDiffeomorphAt _ (hF.piece.isInteriorPoint hw)).mdifferentiableAt (by simp))
    ((hF.piece.isLocalDiffeomorphAt w hw).mdifferentiableAt (by simp))⟩

/-- An oriented piece followed by the inclusion of a first part. -/
theorem IsOrientedPiece.left (hF : IsOrientedPiece S T F) (T' : BordismB N' P) :
    IsOrientedPiece S (glue T T') (glueL T T' ∘ F) :=
  ⟨(isInteriorPiece_glueL T T').comp hF.piece, preservesAt_glueL_comp T' hF.piece hF.preserves⟩

/-- An oriented piece followed by the inclusion of a second part. -/
theorem IsOrientedPiece.right (hF : IsOrientedPiece S T F) (T' : BordismB P M') :
    IsOrientedPiece S (glue T' T) (glueR T' T ∘ F) :=
  ⟨(isInteriorPiece_glueR T' T).comp hF.piece, preservesAt_glueR_comp T' hF.piece hF.preserves⟩

/-- An isomorphism is an oriented piece. -/
theorem isOrientedPiece_collarDiffeo {T T' : BordismB M' N'} (p : CollarDiffeo T T') :
    IsOrientedPiece T T' p :=
  ⟨isInteriorPiece_collarDiffeo p, fun w _ => p.preserves w⟩

variable {X Y Z : CobBicat 1} {f : X ⟶ Y} {x : Aut f} {L : S.carrier → S.carrier}

/-- The automorphism `x` moves only the piece `F`, by `L`. -/
def IsPieceAut (x : Aut f) (F : S.carrier → BordismB.carrier f) (L : S.carrier → S.carrier) :
    Prop :=
  ∃ a : CollarDiffeo f f, x = mapCyl a ∧ (∀ w, a (F w) = F (L w)) ∧ ∀ z, z ∉ range F → a z = z

/-- A mapping cylinder moves the whole. -/
theorem isPieceAut_mapCyl (a : CollarDiffeo f f) : IsPieceAut (mapCyl a) (fun w => w) a :=
  ⟨a, rfl, fun _ => rfl, fun z hz => absurd ⟨z, rfl⟩ hz⟩

variable {F : S.carrier → BordismB.carrier f}

/-- A supported automorphism whiskered by a 1-cell before it. -/
theorem IsPieceAut.before {W : CobBicat 1} (h : IsPieceAut x F L) (g : W ⟶ X) :
    IsPieceAut (beforeHom g f x) (glueR g f ∘ F) L := by
  obtain ⟨a, rfl, hF, hout⟩ := h
  have he := glueDiffeo_refl_extends_right g hF hout
  exact ⟨_, Iso.ext (mapCyl_whiskerLeft g a), he⟩

/-- A supported automorphism whiskered by a 1-cell after it. -/
theorem IsPieceAut.after (h : IsPieceAut x F L) (g : Y ⟶ Z) :
    IsPieceAut (afterHom f g x) (glueL f g ∘ F) L := by
  obtain ⟨a, rfl, hF, hout⟩ := h
  have he := glueDiffeo_refl_extends_left g hF hout
  exact ⟨_, Iso.ext (mapCyl_whiskerRight a g), he⟩

/-- A supported automorphism carried along a mapping cylinder. -/
theorem IsPieceAut.carry (h : IsPieceAut x F L) {g : X ⟶ Y} (e : CollarDiffeo f g) :
    IsPieceAut (carryHom (mapCyl e) x) (e ∘ F) L := by
  obtain ⟨a, rfl, hF, hout⟩ := h
  refine ⟨e.symm.trans (a.trans e), Iso.ext ?_, fun w => ?_, fun z hz => ?_⟩
  · show (mapCyl e).inv ≫ (mapCyl a).hom ≫ (mapCyl e).hom = _
    exact (congrArg ((mapCyl e.symm).hom ≫ ·) (mapCyl_trans_hom a e)).trans
      (mapCyl_trans_hom e.symm (a.trans e))
  · show e (a (e.symm (e (F w)))) = e (F (L w))
    rw [e.symm_apply_apply, hF]
  · show e (a (e.symm z)) = z
    rw [hout _ fun ⟨w, hw⟩ => hz ⟨w, (congrArg e hw).trans (e.apply_symm_apply z)⟩,
      e.apply_symm_apply]

/-- A map supported in a smaller piece. -/
theorem IsPieceAut.comp (h : IsPieceAut x F L) {R : BordismB M' N'} {G : R.carrier → S.carrier}
    {K : R.carrier → R.carrier} (hL : ∀ w, L (G w) = G (K w)) (hfix : ∀ z, z ∉ range G → L z = z) :
    IsPieceAut x (F ∘ G) K := by
  obtain ⟨a, rfl, hF, hout⟩ := h
  refine ⟨a, rfl, fun w => (hF _).trans (congrArg F (hL w)), fun z hz => ?_⟩
  by_cases hz' : z ∈ range F
  · obtain ⟨w, rfl⟩ := hz'
    rw [hF, hfix w fun ⟨v, hv⟩ => hz ⟨v, congrArg F hv⟩]
  · exact hout z hz'

/-- The handedness of turns of collars: whether the turn itself is the Dehn twist. -/
def twistSign : Bool :=
  @decide ((Surface.circleOrientation.prod lineOrientation).PreservesAt
    (-(halfLine.prod circle.orientation)) collarBand (1, 0)) (Classical.propDecidable _)

/-- The cell `x` of a closed surface is a Dehn twist about `c` of the common handedness. -/
def IsTwistCell [IsEmpty X.as.carrier] [IsEmpty Y.as.carrier] (x : Aut f)
    (c : Set (BordismB.carrier f)) : Prop :=
  ∃ q : CollarDiffeo f f, x = mapCyl q ∧ Surface.IsDehnTwist f.orientation ∅ c
    (QuotientGroup.mk (toMember (if twistSign then q else q.symm)))

/-- An outgoing collar read along a map which preserves orientation reverses it. -/
theorem preservesAt_outCollar_lift {K K₀ : ClosedOrientedManifold 1} (A : BordismB M K₀)
    {j : K.carrier → K₀.carrier} (hjl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j)
    (hjo : K.orientation.Preserves K₀.orientation j) (q : EuclideanHalfSpace 1 × K.carrier) :
    (-(halfLine.prod K.orientation)).PreservesAt A.orientation
      (fun q : EuclideanHalfSpace 1 × K.carrier => A.outCollar (q.1, j q.2)) q :=
  Manifold.Orientation.PreservesAt.comp (g := A.outCollar) (f := Prod.map id j)
    (Manifold.Orientation.PreservesAt.of_neg_right (A.reverses_outCollar _))
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_id _ _) (hjo q.2) mdifferentiableAt_id
      ((hjl q.2).mdifferentiableAt (by simp))))
    ((A.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap' ((hjl q.2).mdifferentiableAt (by simp)))

/-- **A turn of a seam collar in a piece of a closed surface** is a Dehn twist of the common
handedness, when the circle runs in the direction of the orientation. -/
theorem isTwistCell_of_seamTurn [IsEmpty X.as.carrier] [IsEmpty Y.as.carrier]
    {M₀ K₀ N₀ : ClosedOrientedManifold 1} {A : BordismB M₀ K₀} {B : BordismB K₀ N₀}
    {F : (glue A B).carrier → BordismB.carrier f} {L : (glue A B).carrier → (glue A B).carrier}
    (h : IsPieceAut x F L) (hF : IsOrientedPiece (glue A B) f F) {j : Circle → K₀.carrier}
    (hj : Function.Injective j) (hjl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j)
    (hjo : circle.orientation.Preserves K₀.orientation j)
    (hL : IsCollarTurn (glueL A B ∘ fun q => A.outCollar (q.1, j q.2)) twistCollarProfile L) :
    IsTwistCell x
      (range fun z => F (glueL A B (A.outCollar (halfLineMk (collarWidth / 2), j z)))) := by
  obtain ⟨a, rfl, hFa, hout⟩ := h
  let c : EuclideanHalfSpace 1 × Circle → BordismB.carrier f :=
    F ∘ glueL A B ∘ fun q => A.outCollar (q.1, j q.2)
  have hdb : ∀ q : EuclideanHalfSpace 1 × Circle, 0 < halfLineCoord q.1 →
      A.outCollar (q.1, j q.2) ∉ A.outCollar '' {p | p.1.1 0 = 0} := fun q hq ⟨p, hp, hpq⟩ => by
    rw [A.injective_outCollar hpq] at hp
    exact hq.ne' hp
  have hin : ∀ q : EuclideanHalfSpace 1 × Circle, 0 < halfLineCoord q.1 →
      (𝓡∂ 2).IsInteriorPoint (glueL A B (A.outCollar (q.1, j q.2))) := fun q hq => by
    refine (isInteriorPiece_glueL A B).isInteriorPoint ((isInteriorPoint_iff_notMem A _).2
      ⟨fun y e => Set.disjoint_left.1 A.disjoint_range ⟨_, e.symm⟩ ⟨_, rfl⟩, fun y e =>
        hdb q hq ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, e.symm⟩⟩)
  have hloc : ∀ q : EuclideanHalfSpace 1 × Circle, 0 < halfLineCoord q.1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c q := fun q hq =>
    (isLocalDiffeomorphAt_seamCollar A B hjl hq).comp _ _
      (hF.piece.isLocalDiffeomorphAt _ (hin q hq))
  have hrev : ∀ q : EuclideanHalfSpace 1 × Circle, 0 < halfLineCoord q.1 →
      (-(halfLine.prod circle.orientation)).PreservesAt f.orientation c q := fun q hq => by
    exact Manifold.Orientation.PreservesAt.comp (g := F ∘ glueL A B)
      ((hF.preserves _ (hin q hq)).comp (preservesAt_glueInl A B _ (hdb q hq))
        ((hF.piece.isLocalDiffeomorphAt _ (hin q hq)).mdifferentiableAt (by simp))
        (((isGluing_glueL_glueR A B).isLocalDiffeomorphAt_left _ (hdb q hq)).mdifferentiableAt
          (by simp)))
      (preservesAt_outCollar_lift A hjl hjo q)
      (((hF.piece.isLocalDiffeomorphAt _ (hin q hq)).mdifferentiableAt (by simp)).comp _
        (((isGluing_glueL_glueR A B).isLocalDiffeomorphAt_left _ (hdb q hq)).mdifferentiableAt
          (by simp)))
      (((A.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)).comp q
        (mdifferentiableAt_id.prodMap' ((hjl q.2).mdifferentiableAt (by simp))))
  obtain ⟨hband, hpos⟩ := isLocalDiffeomorphAt_collarBand (x := ((1 : Circle), (0 : ℝ)))
    (by norm_num)
  have hcd := (hloc _ hpos).mdifferentiableAt (by simp)
  have hbd := hband.mdifferentiableAt (by simp)
  obtain ⟨q, hq, ht⟩ := exists_isDehnTwist_of_collarTurn_signed (c := c)
    (hF.piece.injective.comp (injective_seamCollar A B hj)) hloc (p := a) (hL.map hFa hout)
  refine ⟨a, rfl, ?_⟩
  suffices hqs : (if twistSign then a else a.symm) = q from hqs ▸ ht
  rcases hq with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · -- the band reverses, for otherwise the collar band would reverse
    refine if_pos (@decide_eq_true _ (Classical.propDecidable _) ?_)
    refine (Manifold.Orientation.preservesAt_or_neg (Surface.circleOrientation.prod lineOrientation)
      (-(halfLine.prod circle.orientation))
      ((hband.mfderivToContinuousLinearEquiv (by simp)).bijective)).resolve_right fun hb => ?_
    exact hs.not_neg ((hrev _ hpos).neg_neg.comp hb hcd hbd)
  · refine if_neg fun hb => ?_
    have hb' := @of_decide_eq_true _ (Classical.propDecidable _) hb
    exact ((hrev _ hpos).comp hb' hcd hbd).not_neg hs

end BordismPresentation.Action

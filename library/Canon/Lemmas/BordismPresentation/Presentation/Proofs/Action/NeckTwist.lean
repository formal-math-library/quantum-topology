/-
The twist of a circle between two tori of the standard model is a Dehn twist about the neck.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.JoinBelt
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Placement
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Twists
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Neck

/-!
# The twist at a neck

A loop on the circle between two tori, placed in the closed row, has for value the automorphism
of the neck between them.  For an input of the circle the value of the twist there is the mapping
cylinder of a Dehn twist about this neck of the standard component, of the handedness of the
twists of the tubes.

## Main definitions

* `BordismPresentation.MappingClass.neckPara`: a loop on the circle between two tori.

## Main results

* `BordismPresentation.MappingClass.dataValue_neckAtPara_heq`: its value in the closed row.
* `BordismPresentation.Action.exists_isDehnTwist_neckPara`: the Dehn twist about the neck.
-/

open CategoryTheory Bicategory

noncomputable section

universe w v u₁ u

namespace BordismPresentation.MappingClass

open Generation RibbonGen₁ RibbonGen₂ ParagraphCalculus

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The paragraph of a loop on the circle between two tori. -/
def neckPara (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u}
      ((RibbonGen₁.m.comp RibbonGen₁.Δ).comp (RibbonGen₁.m.comp RibbonGen₁.Δ))
      ((RibbonGen₁.m.comp RibbonGen₁.Δ).comp (RibbonGen₁.m.comp RibbonGen₁.Δ)) :=
  Paragraph.whiskerRight
    (seq (.ofSymInv (.rightUnitComp (RibbonGen₁.m.comp RibbonGen₁.Δ)))
      (seq (Paragraph.whiskerLeft (RibbonGen₁.m.comp RibbonGen₁.Δ) x)
        (.ofSym (.rightUnitComp (RibbonGen₁.m.comp RibbonGen₁.Δ)))))
    (RibbonGen₁.m.comp RibbonGen₁.Δ)

/-- The paragraph of a loop between two tori has for value its insertion between them. -/
theorem dataValue_neckPara {x : Paragraph RibbonGen₂.{u} (one A) (one A)} {a : Aut (𝟙 D.obj)}
    (ha : dataValue D x = a.hom) :
    dataValue D (neckPara x) = (insertHom (torus D) (torus D) a).hom :=
  (dataValue_whiskerRight D _ _).trans <| congrArg (fun z => torus D ◁ z) <|
    (dataValue_seq D _ _).trans <| congrArg₂ (· ≫ ·) rfl <| (dataValue_seq D _ _).trans <|
      congrArg₂ (· ≫ ·) ((dataValue_whiskerLeft D _ _).trans
        (congrArg (fun z => z ▷ torus D) ha)) rfl

/-- **The paragraph of the twist at an inner neck** of the closed row has its value there. -/
theorem dataValue_neckAtPara_heq {g k : ℕ} (hk : k + 1 < g) :
    HEq (dataValue D (surfacePara (joinAtPara (neckPara.{u} (.ofGen .theta)) g (k + 1))))
      (surfaceHom D g (neckAt D g (k + 1) D.twist)).hom := by
  rw [← joinAt_insertHom D D.twist g k hk]
  exact dataValue_surfacePara_heq D
    (dataValue_joinAtPara_heq D (dataValue_neckPara D rfl) g (k + 1))

end BordismPresentation.MappingClass

namespace BordismPresentation.Action

open Set BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open scoped Manifold ContDiff
open Manifold (halfLineMk lineOrientation)
open CategoryTheory.Bicategory.RibbonGen₁ (A one)
open BordismPresentation.Model BordismPresentation.MappingClass
open BordismPresentation.Generation (componentHandle closedComponentSentence dataBordism
  exists_isDehnTwist_of_injective eq_of_isDehnTwist_of_isotopic isotopicWithCompactSupport_levels
  isOfType_closedComponentValue)
open BordismPresentation.StandardPiece (componentNeck componentNeck_eq)

variable {I : BuildInput}

/-- **The twist between two tori** in the closed row twists about a level of the collar between
them. -/
theorem isTwistCell_neck (hI : I.IsCircleInput) (g i : ℕ) (hi : i + 1 < g) :
    IsTwistCell (surfaceHom I.data g (neckAt I.data g (i + 1) I.data.twist))
      (range fun z : Circle => surfacePair I.data g i hi
        (glueL (torusValue I.data) (torusValue I.data)
          ((torusValue I.data).outCollar (halfLineMk (collarWidth / 2), z)))) := by
  obtain ⟨D, hx, hD⟩ := exists_turn_twist hI
  obtain ⟨L, hL, hp⟩ := exists_isPieceAut_insertHom (torus I.data) (torus I.data) hD
    (x := I.data.twist) hx
  rw [← joinAt_insertHom I.data I.data.twist g i hi]
  exact isTwistCell_of_seamTurn (A := torusValue I.data) (B := torusValue I.data)
    (F := surfacePair I.data g i hi) (isPieceAut_surfaceHom (isPieceAut_joinAt hp g i hi))
    ((isOrientedPiece_rowPiece I.data g).comp (isOrientedPiece_towerPair I.data g i hi))
    (j := fun z => z) Function.injective_id (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
    (fun z => Manifold.Orientation.preservesAt_id _ z) hL

/-- The copies of two neighbouring handles in the standard component. -/
theorem exists_componentPair {g i : ℕ} (hi : i + 1 < g) :
    ∃ F : (glue (torusValue I.data) (torusValue I.data)).carrier →
        (dataBordism I (closedComponentSentence.{0} g)).carrier,
      Generation.IsInteriorPiece (glue (torusValue I.data) (torusValue I.data))
        (dataBordism I (closedComponentSentence g)) F ∧
      (∀ w, F (glueR (torusValue I.data) (torusValue I.data) w) =
        componentHandle I g ⟨i + 1, hi⟩ w) ∧
      HEq (surfacePair I.data g i hi) F := by
  have key : ∀ {Q : BordismB _ _} (e : surfaceValue I.data g = Q)
      (G : Fin g → (torusValue I.data).carrier → Q.carrier), HEq (surfaceHandle I.data g) G →
      ∃ F : (glue (torusValue I.data) (torusValue I.data)).carrier → Q.carrier,
        Generation.IsInteriorPiece (glue (torusValue I.data) (torusValue I.data)) Q F ∧
        (∀ w, F (glueR (torusValue I.data) (torusValue I.data) w) = G ⟨i + 1, hi⟩ w) ∧
        HEq (surfacePair I.data g i hi) F := by
    intro Q e G h
    subst e
    obtain rfl := eq_of_heq h
    exact ⟨_, ((isOrientedPiece_rowPiece I.data g).comp
      (isOrientedPiece_towerPair I.data g i hi)).piece,
      fun w => congrArg (rowPiece I.data g) (towerPair_apply I.data g i hi w).2, HEq.rfl⟩
  exact key (surface_eq I g).1 _ (surface_eq I g).2

/-- **The twist at the neck** of the standard component is a Dehn twist about it, of the
handedness of the twists of the tubes. -/
theorem exists_isDehnTwist_neckPara (hI : I.IsCircleInput) (a b : ℕ) :
    ∃ q, dataValue I.data (surfacePara (joinAtPara
        (neckPara.{0} (.ofGen .theta)) (b + 1 + (a + 1)) (a + 1))) = Class.ofDiffeo q ∧
      Surface.IsDehnTwist (dataBordism I (closedComponentSentence (b + 1 + (a + 1)))).orientation
        ∅ (componentNeck I (a + 1) (b + 1))
        (QuotientGroup.mk (toMember (if twistSign then q else q.symm))) := by
  have hi : a + 1 < b + 1 + (a + 1) := by omega
  set T := torusValue I.data
  obtain ⟨F, hF, hFr, hFe⟩ := exists_componentPair (I := I) hi
  obtain ⟨q, hq, hqt⟩ := exists_isDehnTwist_of_isTwistCell
    (sentence_closedComponent.{1, 1, 1, 0} I.data _).symm (isTwistCell_neck hI _ a hi)
    (dataValue_neckAtPara_heq I.data hi)
    (c' := F '' range fun z : Circle => glueL T T (T.outCollar (halfLineMk (collarWidth / 2), z)))
    (by
      rw [show (range fun z : Circle => surfacePair I.data (b + 1 + (a + 1)) a hi
          (glueL T T (T.outCollar (halfLineMk (collarWidth / 2), z)))) =
        surfacePair I.data (b + 1 + (a + 1)) a hi '' range fun z : Circle =>
          glueL T T (T.outCollar (halfLineMk (collarWidth / 2), z))
        from (congrArg range rfl).trans (range_comp (surfacePair I.data _ a hi) _)]
      exact heq_image_surface (sentence_closedComponent.{1, 1, 1, 0} I.data _).symm hFe _)
  -- the collar of the seam in the component
  have hX := isGluing_glueL_glueR T T
  have hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
      (F ∘ bicollar T T (glueL T T) (glueR T T)) := fun p =>
    (hX.isLocalDiffeomorph_bicollar p).comp _ _ (hF.isLocalDiffeomorphAt _
      (((hX.isLocalDiffeomorph_bicollar p).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint))
  have hinj : Function.Injective (F ∘ bicollar T T (glueL T T) (glueR T T)) :=
    hF.injective.comp hX.injective_bicollar
  have hβ : Topology.IsOpenEmbedding (F ∘ bicollar T T (glueL T T) (glueR T T)) :=
    .of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj hloc.isOpenMap
  have hlev : ∀ r : ℝ, 0 ≤ r →
      (F ∘ bicollar T T (glueL T T) (glueR T T)) '' {p | p.1 = -r} =
        F '' range fun z : Circle => glueL T T (T.outCollar (halfLineMk r, z)) := fun r hr => by
    have hr' : ∀ z : Circle, bicollar T T (glueL T T) (glueR T T) (-r, z) =
        glueL T T (T.outCollar (halfLineMk r, z)) := fun z =>
      (bicollar_of_nonpos (W₁ := T) (W₂ := T) (j₁ := glueL T T) (j₂ := glueR T T)
        (neg_nonpos.2 hr) z).trans
          (congrArg (fun r' => glueL T T (T.outCollar (halfLineMk r', z))) (neg_neg r))
    rw [← range_comp]
    ext v
    constructor
    · rintro ⟨⟨r', z⟩, rfl, rfl⟩
      exact ⟨z, congrArg F (hr' z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(-r, z), rfl, congrArg F (hr' z)⟩
  -- a twist about the seam itself
  let σ : Circle × Icc (0 : ℝ) 1 → ℝ × Circle := fun p => ((p.2 : ℝ) - 1 / 2, p.1)
  have hσ : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ σ :=
    ((contDiff_id.sub contDiff_const).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).prodMk contMDiff_fst
  have hσb : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) σ p) := by
    have hv : (Manifold.Orientation.icc (0 : ℝ) 1).Preserves lineOrientation
        fun t : Icc (0 : ℝ) 1 => (t : ℝ) - 1 / 2 := fun t =>
      Manifold.Orientation.PreservesAt.comp (g := fun u : ℝ => u - 1 / 2)
        (Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl (by simp))
        (Manifold.Orientation.preserves_subtypeVal_Icc t)
        ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        (contMDiff_subtypeVal_Icc.mdifferentiable (n := ∞) (by simp) t)
    have hm : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : Icc (0 : ℝ) 1 => (t : ℝ) - 1 / 2 :=
      (contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_subtypeVal_Icc
    intro p
    have hP := (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id
      Surface.circleOrientation) hv mdifferentiable_id (hm.mdifferentiable (by simp)) p)
    rw [show σ = Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℝ) Circle ℝ ∞ ∘
        Prod.map id fun t : Icc (0 : ℝ) 1 => (t : ℝ) - 1 / 2 from rfl,
      mfderiv_comp p ((Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℝ) Circle ℝ ∞).mdifferentiable
        (by simp) _) (mdifferentiableAt_id.prodMap (hm.mdifferentiable (by simp) _))]
    exact ((Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℝ) Circle ℝ ∞).mfderivToContinuousLinearEquiv
      (by simp) _).bijective.comp hP.bijective_mfderiv
  obtain ⟨τ, hτ⟩ := exists_isDehnTwist_of_injective
    (S := dataBordism I (closedComponentSentence (b + 1 + (a + 1))))
    (e := (F ∘ bicollar T T (glueL T T) (glueR T T)) ∘ σ)
    (hinj.comp fun p p' h => Prod.ext (congrArg Prod.snd h)
      (Subtype.ext (sub_left_injective (congrArg Prod.fst h))))
    (hloc.contMDiff.comp hσ) fun p => by
      rw [mfderiv_comp p ((hloc.contMDiff.mdifferentiable (by simp)) _)
        (hσ.mdifferentiableAt (by simp))]
      exact ((hloc _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp (hσb p)
  have hseam : (F ∘ bicollar T T (glueL T T) (glueR T T)) '' {p | p.1 = 0} =
      componentNeck I (a + 1) (b + 1) := by
    refine Eq.trans ?_ (componentNeck_eq (J := I) (a + 1) b).symm
    ext v
    have hz : ∀ z : Circle, (F ∘ bicollar T T (glueL T T) (glueR T T)) (0, z) =
        componentHandle I _ ⟨a + 1, hi⟩ (T.inCollar (halfLineMk 0, z)) := fun z =>
      (congrArg F ((hX.bicollar_zero z).trans (hX.seam z))).trans (hFr _)
    constructor
    · rintro ⟨⟨r, z⟩, rfl, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, (hz z).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨(0, z), rfl, hz z⟩
  have hmid : σ '' {p | (p.2 : ℝ) = 1 / 2} = {p | p.1 = 0} := by
    refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨⟨z, t⟩, ht, rfl⟩
      simp [σ, show (t : ℝ) = 1 / 2 from ht]
    · exact ⟨(r.2, ⟨1 / 2, by norm_num, by norm_num⟩), rfl,
        Prod.ext (by simp [σ, show r.1 = 0 from hr]) rfl⟩
  have hneck : ((F ∘ bicollar T T (glueL T T) (glueR T T)) ∘ σ) '' {p | (p.2 : ℝ) = 1 / 2} =
      componentNeck I (a + 1) (b + 1) :=
    (image_comp _ _ _).trans ((congrArg _ hmid).trans hseam)
  rw [hneck] at hτ
  have hiso : Surface.IsotopicWithCompactSupport
      (F '' range fun z : Circle => glueL T T (T.outCollar (halfLineMk (collarWidth / 2), z)))
      (componentNeck I (a + 1) (b + 1)) := by
    rw [← hlev _ (half_pos collarWidth_mem.1).le, ← hseam]
    exact isotopicWithCompactSupport_levels hβ _ 0
  have := eq_of_isDehnTwist_of_isotopic (isOfType_closedComponentValue hI _) (by omega) hqt hτ
    hiso
  exact ⟨q, hq, this ▸ hτ⟩

end BordismPresentation.Action

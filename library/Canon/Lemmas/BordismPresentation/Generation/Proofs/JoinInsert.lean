/-
The join of two halves along the curve in a junction, and its absorbed twist.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.SeamJoinBelt
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SeamTwistsRealised
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandlePairTwist

/-!
# The join along a curve in a junction

Let a realised isomorphism from a composite over three circles onto `Δ ∘ m` carry the middle
circle of the seam to a curve `s` of a standard component.  The counit of the disc on that circle,
whiskered into the component, is a paragraph value `k` whose bordisms are handles of index one
with belt isotopic to `s`, and it absorbs a realised Dehn twist about `s`.

## Main results

* `BordismPresentation.Generation.exists_joinInsert`: the class, the twist and the belt.
-/

open Set CategoryTheory Bicategory BordismB
open Manifold (halfLineMk)
open CategoryTheory.Bicategory.RibbonGen₁ (A)
open BordismPresentation.Model
open BordismB.TwoBordism (Class)
open Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Generation

/-- A cell onto an identity which absorbs `x`, whiskered into a seam, absorbs the seam cell
of `x`. -/
theorem whisker_comp_seamCell {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {h : b ⟶ b} {k : h ⟶ 𝟙 b} {x : 𝟙 b ⟶ 𝟙 b} (hk : k ≫ x = k) :
    ((f ◁ k) ▷ g ≫ (ρ_ f).hom ▷ g) ≫ seamCell f x g = (f ◁ k) ▷ g ≫ (ρ_ f).hom ▷ g := by
  simp only [seamCell, comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp, hk]

/-- Turns of one circle with one profile are equal. -/
theorem IsCylinderTurn.eq {N : ClosedOrientedManifold 1} {j : Circle → N.carrier} {G : ℝ → ℝ}
    {D D' : CollarDiffeo (BordismB.cylinder N) (BordismB.cylinder N)} (h : IsCylinderTurn j G D)
    (h' : IsCylinderTurn j G D') : D = D' := by
  refine CollarDiffeo.ext fun x => ?_
  obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective x
  by_cases hy : y ∈ range j
  · obtain ⟨w, rfl⟩ := hy
    exact (h.1 u w).trans (h'.1 u w).symm
  · exact (h.2 u y hy).trans (h'.2 u y hy).symm

variable {I : BuildInput} (hI : I.IsCircleInput)

include hI in
/-- The counit of the disc between two identities, into the identity of three circles, absorbs
the turn of the middle circle. -/
theorem three_mu_comp_turn
    {D : CollarDiffeo (BordismB.cylinder (circle.sum (circle.sum circle)))
      (BordismB.cylinder (circle.sum (circle.sum circle)))}
    (hD : IsCylinderTurn (N := circle.sum (circle.sum circle))
      (fun z => Sum.inr (Sum.inl z)) twistCollarProfile D) :
    Class.vcomp (Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
        (Class.sum I.mu (Class.id (BordismB.cylinder circle))))
        (Class.ofDiffeo threeCylindersDiffeo)) (Class.ofDiffeo D) =
      Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
        (Class.sum I.mu (Class.id (BordismB.cylinder circle))))
        (Class.ofDiffeo threeCylindersDiffeo) := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  obtain ⟨D₀, hD₀, hD₀t⟩ := exists_cylinderTurn isCollarProfile_twistCollarProfile
  have hθD : I.data.twist.hom = Class.ofDiffeo D₀ := hθ.unique hD₀t
  have hμ : Class.vcomp I.mu (Class.ofDiffeo D₀) = I.mu :=
    (congrArg (Class.vcomp I.mu) hθD.symm).trans hI.mu_comp_twist
  have e := IsCylinderTurn.eq hD ((hD₀.sumLeft circle).sumRight circle)
  have hc : threeCylindersDiffeo.trans D = ((CollarDiffeo.refl (BordismB.cylinder circle)).sum
      (D₀.sum (CollarDiffeo.refl (BordismB.cylinder circle)))).trans threeCylindersDiffeo := by
    rw [e]
    refine CollarDiffeo.ext fun x => ?_
    simp only [threeCylindersDiffeo, CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply]
    rcases x with x | x
    · rfl
    · exact congrArg (fun z => cylinderSumIso circle (circle.sum circle) (Sum.inr
        (cylinderSumIso circle circle
          (D₀.sum (CollarDiffeo.refl (BordismB.cylinder circle)) z))))
        ((cylinderSumIso circle circle).symm_apply_apply x)
  refine (Class.vcomp_assoc _ _ _).trans
    ((congrArg (Class.vcomp _) ((Class.vcomp_ofDiffeo _ _).trans
    ((congrArg Class.ofDiffeo hc).trans (Class.vcomp_ofDiffeo _ _).symm))).trans ?_)
  refine (Class.vcomp_assoc _ _ _).symm.trans (congrArg (fun z => Class.vcomp z _) ?_)
  refine (congrArg (Class.vcomp _) ((Class.sum_ofDiffeo _ _).symm.trans
    (congrArg₂ Class.sum (Class.ofDiffeo_refl _) ((Class.sum_ofDiffeo _ _).symm.trans
      (congrArg (Class.sum _) (Class.ofDiffeo_refl _)))))).trans ?_
  exact (Class.sum_vcomp _ _ _ _).symm.trans (congrArg₂ Class.sum (Class.id_vcomp _)
    ((Class.sum_vcomp _ _ _ _).symm.trans (congrArg₂ Class.sum hμ (Class.id_vcomp _))))

include hI in
/-- **The join along a curve in a junction**: a paragraph value which adds a handle of index one
with belt isotopic to the curve, and absorbs a realised Dehn twist about it. -/
theorem exists_joinInsert
    {Z : BinarySentence RibbonGen₁.{0} (A.tensor A) (A.tensor (A.tensor A))}
    {Y : BinarySentence RibbonGen₁.{0} (A.tensor (A.tensor A)) (A.tensor A)}
    {ψ : CollarDiffeo (dataBordism I (Y.comp Z)) (dataBordism I (RibbonGen₁.Δ.comp RibbonGen₁.m))}
    (hψ : IsRealised (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data) (Y.comp Z)
      (RibbonGen₁.Δ.comp RibbonGen₁.m) ψ)
    {v : Set (glue I.mul (BordismB.reverse I.mul)).carrier}
    (hv : ψ '' range (fun z => glueL (dataBordism I Z) (dataBordism I Y)
      ((dataBordism I Z).outCollar (halfLineMk (collarWidth / 2), middleSeamCircle z))) = v)
    {g : ℕ} (i j : Fin g) (hij : (i : ℕ) + 1 = j)
    (f : (glue I.mul (BordismB.reverse I.mul)).carrier →
      (dataBordism I (closedComponentSentence g)).carrier)
    (hl : ∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
      componentHandle I g i (glueR (BordismB.reverse I.mul) I.mul p))
    (hr : ∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
      componentHandle I g j (glueL (BordismB.reverse I.mul) I.mul q)) :
    ∃ (fK : BinarySentence RibbonGen₁.{0} .unit .unit)
      (k : Class (dataBordism I fK) (dataBordism I (closedComponentSentence g)))
      (q : CollarDiffeo (dataBordism I (closedComponentSentence g))
        (dataBordism I (closedComponentSentence g))),
      IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
        fK (closedComponentSentence g) k ∧
      IsRealised (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
        (closedComponentSentence g) (closedComponentSentence g) q ∧
      Surface.IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅ (f '' v)
        (QuotientGroup.mk (toMember q)) ∧
      Class.vcomp k (Class.ofDiffeo q) = k ∧
      ∀ W : BordismB (toSurface (dataBordism I fK))
          (toSurface (dataBordism I (closedComponentSentence g))),
        toClass (Hom.mk W) = k → ∃ c, Handle.HasBelt W c ∧
          Surface.IsotopicWithCompactSupport c
            (surfaceEquiv (dataBordism I (closedComponentSentence g)) '' (f '' v)) := by
  obtain ⟨j₁, hj₁, hji₁, hjl₁, h₁⟩ := exists_turn_tensor_right
    (o := fun _ => I.data.obj) (m := dataHom I.data) (t := dataHom₂ I.data) (a := A)
    (j := fun z => z) (fun _ _ h => h)
    (fun z => (Diffeomorph.refl _ Circle _).isLocalDiffeomorph z) (exists_turn_theta hI) A
  obtain ⟨j₂, hj₂, hji₂, hjl₂, x, D, hx, hxD, hD⟩ := exists_turn_tensor_left hji₁ hjl₁ h₁ A
  obtain rfl : j₂ = middleSeamCircle := funext fun z => (hj₂ z).trans (congrArg Sum.inr (hj₁ z))
  obtain ⟨S₁, S₂, E, hE, hEz⟩ := exists_isRealised_openJunction hψ i j hij f hl hr
  have : IsEmpty ((BordismBicat 1).evalWord (fun _ => I.data.obj)
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  -- the twist
  obtain ⟨L, q₀, hLc, hq₀, hd⟩ := exists_isDehnTwist_seamTwist
    ((BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) S₁)
    ((BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) S₂) hji₂ hjl₂ hD hxD
  have hL := isRealised_seamTwist S₁ S₂ hx hLc
  obtain ⟨q, hq, hqc⟩ := exists_isDehnTwist_conj E hd
  have hv' : E.symm '' range (fun z => glueL (dataBordism I S₁) (dataBordism I S₂)
      ((dataBordism I S₁).outCollar (halfLineMk (collarWidth / 2), middleSeamCircle z))) =
      f '' v := by
    subst hv
    refine (range_comp _ _).symm.trans (Eq.trans ?_ ((range_comp f _).trans
      (congrArg (f '' ·) (range_comp ψ _))))
    exact congrArg range (funext fun z =>
      (congrArg E.symm (hEz _ z).symm).trans (E.symm_apply_apply _))
  -- the class
  let k₃ : Class (glue (glue (dataBordism I S₁) ((BordismB.cylinder circle).sum
      ((glue (BordismB.reverse I.unit) I.unit : BordismB circle circle).sum
        (BordismB.cylinder circle)))) (dataBordism I S₂))
      (glue (dataBordism I S₁) (dataBordism I S₂)) :=
    Class.vcomp
      (Class.hglue (Class.hglue (Class.id (dataBordism I S₁)) (Class.vcomp
        (Class.sum (Class.id (BordismB.cylinder circle))
          (Class.sum I.mu (Class.id (BordismB.cylinder circle))))
            (Class.ofDiffeo threeCylindersDiffeo)))
        (Class.id (dataBordism I S₂)))
      (Class.ofDiffeo (glueDiffeo (rightUnitDiffeo (dataBordism I S₁) 1 one_pos)
        (CollarDiffeo.refl (dataBordism I S₂))))
  have hk : IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data)
      (dataHom₂ I.data)
      (S₂.comp (((BinarySentence.id A).tensor
        ((RibbonGen₁.u.comp RibbonGen₁.e).tensor (.id A))).comp S₁)) (S₂.comp S₁) k₃ := by
    have h := ((((IsParagraphValue.gen (t := dataHom₂ I.data) RibbonGen₂.mu).tensor_right
      (.id A)).tensor_left (.id A)).comp
        ((((IsParagraphIso.refl (.id A)).tensor (IsParagraphIso.tensorIdIso A A)).trans
          (IsParagraphIso.tensorIdIso A (A.tensor A))).1)).whiskerLeft S₁
    refine (congrArg (IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data)
      (dataHom₂ I.data) _ _) ?_).mp
        ((h.whiskerRight S₂).comp ((IsParagraphIso.rightUnitor S₁).whiskerRight S₂).1)
    refine congrArg₂ Class.vcomp (congrArg (fun z => Class.hglue
      (Class.hglue (Class.id (dataBordism I S₁)) z) (Class.id (dataBordism I S₂)))
        (tensorIdIso_three I.mu)) ?_
    exact (congrArg (Class.hglue _) (Class.ofDiffeo_refl _).symm).trans (Class.hglue_ofDiffeo _ _)
  have hk₀ : Class.vcomp k₃ (Class.ofDiffeo L) = k₃ := by
    have h := whisker_comp_seamCell (B := CobBicat 1)
      (f := ((BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) S₁))
      (g := ((BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) S₂))
      ((congrArg (fun z => Class.vcomp _ z) hxD).trans (three_mu_comp_turn hI hD))
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg₂ Class.vcomp (congrArg (Class.vcomp _)
        ((congrArg (Class.hglue _) (Class.ofDiffeo_refl _).symm).trans
          (Class.hglue_ofDiffeo _ _)).symm) hLc.symm
    · exact congrArg (Class.vcomp _)
        ((congrArg (Class.hglue _) (Class.ofDiffeo_refl _).symm).trans
          (Class.hglue_ofDiffeo _ _))
  have hk₁ : Class.vcomp k₃ (Class.ofDiffeo q₀) = k₃ := by
    rcases hq₀ with rfl | rfl
    exacts [hk₀, vcomp_ofDiffeo_symm_eq_self hk₀]
  refine ⟨S₂.comp (((BinarySentence.id A).tensor
      ((RibbonGen₁.u.comp RibbonGen₁.e).tensor (.id A))).comp S₁),
    Class.vcomp k₃ (Class.ofDiffeo E.symm), q, hk.comp hE.2, ?_, hv' ▸ hq, ?_, ?_⟩
  · refine IsRealised.of_class_eq (hE.trans (IsRealised.trans ?_ hE.symm)) hqc
    rcases hq₀ with rfl | rfl
    exacts [hL, hL.symm]
  · refine (congrArg (Class.vcomp _) hqc).trans ((Class.vcomp_assoc _ _ _).trans ?_)
    refine (congrArg (Class.vcomp k₃) ((Class.vcomp_ofDiffeo _ _).trans
      ((congrArg Class.ofDiffeo
        (show E.symm.trans (E.trans (q₀.trans E.symm)) = q₀.trans E.symm from
        CollarDiffeo.ext fun x =>
          congrArg (fun y => E.symm (q₀ y)) (E.apply_symm_apply x))).trans
        (Class.vcomp_ofDiffeo _ _).symm))).trans ?_
    exact (Class.vcomp_assoc _ _ _).symm.trans (congrArg (fun z => Class.vcomp z _) hk₁)
  · intro W hW
    obtain ⟨c, hc, hci⟩ := exists_hasBelt_seamMu hI (dataBordism I S₁) (dataBordism I S₂) E.symm hW
    refine ⟨c, hc, (congrArg (Surface.IsotopicWithCompactSupport c ·) ?_).mp
      (hci (collarWidth / 2) (div_nonneg collarWidth_mem.1.le zero_le_two))⟩
    rw [← hv']
    exact congrArg (_ '' ·) (range_comp E.symm _)

end BordismPresentation.Generation

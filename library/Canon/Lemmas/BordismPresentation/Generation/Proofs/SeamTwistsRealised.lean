/-
The twists of the seams of sentences are realised Dehn twists.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Joints
import Canon.Lemmas.BordismPresentation.Generation.ParagraphIso
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SeamDehnTwist
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistAbsorb
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistSystem
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.BordismPresentation.Model.StructureDiffeos
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Realised twists about seams

A paragraph value which is the twist of a circle of the word between two sentences gives, whiskered
by the two sentences, a realised Dehn twist about that circle of the seam of their composite, and
realised isomorphisms carry realised Dehn twists to realised Dehn twists.  Applied to the seams of
a standard component of a built input, this realises the twists about the meridians of the handles
and, given a realised isomorphism which opens the junction of two handles at a seam, about the
curves in the junctions.

## Main results

* `BordismPresentation.Generation.exists_isDehnTwist_conj`, `exists_twist_conj`: transport of
  twists and of realised twists.
* `BordismPresentation.Generation.exists_isRealised_openJunction`: the junction opened at a seam.
* `BordismPresentation.Generation.exists_twist_seam`: the realised twist of a seam.
* `BordismPresentation.Generation.exists_turn_theta`, `exists_turn_tensor_right`,
  `exists_turn_tensor_left`: paragraph values which are twists of circles.
* `BordismPresentation.Generation.hasRealisedTwist_componentMeridian`: the meridians.
-/

open Set CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff
open Manifold (halfLineMk)
open CategoryTheory.Bicategory.RibbonGen₁ (A)
open BordismPresentation.Model
open BordismB.TwoBordism (Class)
open Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Generation

section Seams

universe u

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {a b c : FreeMonoidalCategory G₀}
  [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
  [IsEmpty ((BordismBicat 1).evalWord o c).as.carrier]

omit [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
  [IsEmpty ((BordismBicat 1).evalWord o c).as.carrier] in
/-- An isomorphism pulls a Dehn twist back to one, with the class of the conjugate. -/
theorem exists_isDehnTwist_conj {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty N.carrier] {X Y : BordismB M N} (e : CollarDiffeo X Y) {s : Set Y.carrier}
    {q : CollarDiffeo Y Y}
    (h : Surface.IsDehnTwist Y.orientation ∅ s (QuotientGroup.mk (toMember q))) :
    ∃ q', Surface.IsDehnTwist X.orientation ∅ (e.symm '' s) (QuotientGroup.mk (toMember q')) ∧
      Class.ofDiffeo q' = Class.ofDiffeo (e.trans (q.trans e.symm)) := by
  obtain ⟨E, F, hE, hEs, hEo, hEP, hEc, hFE, hF, hFq⟩ := h
  have hF' : Class.ofDiffeo (ofMember F) = Class.ofDiffeo q :=
    ofDiffeo_eq_of_mk_eq ((congrArg _ (toMember_ofMember F)).trans hFq)
  let q' := e.trans ((ofMember F).trans e.symm)
  have hsm : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e.symm x := fun x =>
    e.symm.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  refine ⟨q', ⟨e.symm ∘ E, toMember q', e.symm.toDiffeomorph.toHomeomorph.isEmbedding.comp hE,
    e.symm.toDiffeomorph.contMDiff.comp hEs, fun p => ?_, disjoint_empty _,
    (image_comp _ E _).trans (congrArg (e.symm '' ·) hEc), fun p => ?_, fun x hx => ?_, rfl⟩, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (e.symm.preserves (E p)) (hEo p) (hsm _)
      (hEs.mdifferentiableAt (by simp))
  · show e.symm (ofMember F (e (e.symm (E p)))) = e.symm (E (Surface.AnnulusTwist.twist 1 p))
    rw [e.apply_symm_apply]
    exact congrArg e.symm (hFE p)
  · show e.symm (ofMember F (e x)) = x
    refine (congrArg e.symm (hF (e x) ?_)).trans (e.symm_apply_apply x)
    rintro ⟨p, hp⟩
    exact hx ⟨p, (congrArg e.symm hp).trans (e.symm_apply_apply x)⟩
  · simp only [q', ← Class.vcomp_ofDiffeo, hF']

/-- **Transport of realised twists**: a realised isomorphism pulls a curve with a realised twist
back to one. -/
theorem exists_twist_conj {f g : BinarySentence G₁ a c}
    {e : CollarDiffeo (valueBordism o m f) (valueBordism o m g)} (he : IsRealised o m t f g e)
    {s : Set (valueBordism o m g).carrier}
    (h : ∃ q, Surface.IsDehnTwist (valueBordism o m g).orientation ∅ s
      (QuotientGroup.mk (toMember q)) ∧ IsRealised o m t g g q) :
    ∃ q, Surface.IsDehnTwist (valueBordism o m f).orientation ∅ (e.symm '' s)
      (QuotientGroup.mk (toMember q)) ∧ IsRealised o m t f f q :=
  let ⟨_, hd, hq⟩ := h
  let ⟨q', hd', e'⟩ := exists_isDehnTwist_conj e hd
  ⟨q', hd', (he.trans (hq.trans he.symm)).of_class_eq e'⟩

omit [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
  [IsEmpty ((BordismBicat 1).evalWord o c).as.carrier] in
/-- A paragraph value on the identity of the word between two sentences, whiskered by them,
realises the isomorphism of which it is the mapping cylinder. -/
theorem isRealised_seamTwist (S₁ : BinarySentence G₁ a b) (S₂ : BinarySentence G₁ b c)
    {x : (BordismBicat 1).evalSentence o m (BinarySentence.id b) ≅
      (BordismBicat 1).evalSentence o m (BinarySentence.id b)}
    (hx : IsParagraphIso (BordismBicat 1) o m t (.id b) (.id b) x)
    {L : CollarDiffeo (valueBordism o m (S₂.comp S₁)) (valueBordism o m (S₂.comp S₁))}
    (e : seamCell ((BordismBicat 1).evalSentence o m S₁) x.hom
      ((BordismBicat 1).evalSentence o m S₂) = Class.ofDiffeo L) :
    IsRealised o m t (S₂.comp S₁) (S₂.comp S₁) L := by
  have hp := ((IsParagraphIso.rightUnitor S₁).symm.trans
    ((hx.whiskerLeft S₁).trans (IsParagraphIso.rightUnitor S₁))).whiskerRight S₂
  have hi := congrArg Iso.inv (Iso.ext e :
    whiskerRightIso ((ρ_ ((BordismBicat 1).evalSentence o m S₁)).symm ≪≫
      whiskerLeftIso _ x ≪≫ ρ_ _) ((BordismBicat 1).evalSentence o m S₂) =
        mapCyl (X := ((BordismBicat 1).evalWord o a : CobBicat 1))
          (Y := ((BordismBicat 1).evalWord o c : CobBicat 1)) L)
  exact ⟨(congrArg (IsParagraphValue (BordismBicat 1) o m t _ _) e).mp hp.1,
    (congrArg (IsParagraphValue (BordismBicat 1) o m t _ _) hi).mp hp.2⟩

/-- **The twist of a seam is realised.**  A paragraph value on the identity of the word between
two sentences which turns a circle gives a realised Dehn twist about this circle at half the width
of the collar on the side of the part applied first. -/
theorem exists_twist_seam (S₁ : BinarySentence G₁ a b) (S₂ : BinarySentence G₁ b c)
    {j : Circle → ((BordismBicat 1).evalWord o b).as.carrier} (hj : Function.Injective j)
    (hjl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j)
    {D : CollarDiffeo (cylinder ((BordismBicat 1).evalWord o b).as)
      (cylinder ((BordismBicat 1).evalWord o b).as)}
    (hD : IsCylinderTurn j twistCollarProfile D)
    {x : (BordismBicat 1).evalSentence o m (BinarySentence.id b) ≅
      (BordismBicat 1).evalSentence o m (BinarySentence.id b)}
    (hx : IsParagraphIso (BordismBicat 1) o m t (.id b) (.id b) x)
    (hxD : x.hom = Class.ofDiffeo D) :
    ∃ q, Surface.IsDehnTwist (valueBordism o m (S₂.comp S₁)).orientation ∅
        (range fun z => glueL (valueBordism o m S₁) (valueBordism o m S₂)
          ((valueBordism o m S₁).outCollar (halfLineMk (collarWidth / 2), j z)))
        (QuotientGroup.mk (toMember q)) ∧
      IsRealised o m t (S₂.comp S₁) (S₂.comp S₁) q := by
  obtain ⟨L, q, e, hq, hd⟩ := exists_isDehnTwist_seamTwist
    ((BordismBicat 1).evalSentence o m S₁) ((BordismBicat 1).evalSentence o m S₂) hj hjl hD hxD
  have hL := isRealised_seamTwist S₁ S₂ hx e
  rcases hq with rfl | rfl
  exacts [⟨_, hd, hL⟩, ⟨_, hd, hL.symm⟩]

end Seams

section Turns

universe u

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {a : FreeMonoidalCategory G₀}

/-- A turn of a circle of the first factor of a tensor product. -/
theorem exists_turn_tensor_right {j : Circle → ((BordismBicat 1).evalWord o a).as.carrier}
    (hj : Function.Injective j) (hjl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j)
    (h : ∃ x D, IsParagraphIso (BordismBicat 1) o m t (.id a) (.id a) x ∧
      x.hom = Class.ofDiffeo D ∧ IsCylinderTurn j twistCollarProfile D)
    (b : FreeMonoidalCategory G₀) :
    ∃ j' : Circle → ((BordismBicat 1).evalWord o (a.tensor b)).as.carrier,
      (∀ z, j' z = Sum.inl (j z)) ∧ Function.Injective j' ∧
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j' ∧
      ∃ x D, IsParagraphIso (BordismBicat 1) o m t (.id (a.tensor b)) (.id (a.tensor b)) x ∧
        x.hom = Class.ofDiffeo D ∧ IsCylinderTurn j' twistCollarProfile D := by
  obtain ⟨x, D, hx, hxD, hD⟩ := h
  let X : CobBicat 1 := (BordismBicat 1).evalWord o a
  let Y : CobBicat 1 := (BordismBicat 1).evalWord o b
  refine ⟨Sum.inl ∘ j, fun _ => rfl, Sum.inl_injective.comp hj, ?_, _, _,
    (IsParagraphIso.tensorIdIso a b).symm.trans
      ((hx.tensor (IsParagraphIso.refl (.id b))).trans (IsParagraphIso.tensorIdIso a b)), ?_,
    hD.sumLeft Y.as⟩
  · exact fun z => IsLocalDiffeomorphAt.comp
      (hg := isLocalDiffeomorphAt_inl (M := X.as.carrier) (M' := Y.as.carrier) _)
      (hf := hjl z)
  · let E := cylinderSumIso X.as Y.as
    have hE : (BordismBicat 1).monoidal.tensorIdIso X Y = mapCyl E := tensorIdIso_eq X Y
    change ((BordismBicat 1).monoidal.tensorIdIso X Y).inv ≫ (Class.sum x.hom
      (Class.id (cylinder Y.as)) ≫ ((BordismBicat 1).monoidal.tensorIdIso X Y).hom) = _
    have hs : Class.sum x.hom (Class.id (cylinder Y.as)) =
        Class.ofDiffeo (D.sum (CollarDiffeo.refl (cylinder Y.as))) :=
      ((congrArg (fun z => Class.sum z (Class.id (cylinder Y.as))) hxD).trans
        (congrArg (Class.sum _) (Class.ofDiffeo_refl _).symm)).trans (Class.sum_ofDiffeo _ _)
    refine (congrArg₂ (fun p q => Class.vcomp p (Class.vcomp (Class.sum x.hom
      (Class.id (cylinder Y.as))) q)) (congrArg Iso.inv hE) (congrArg Iso.hom hE)).trans ?_
    refine (congrArg (fun z => Class.vcomp (Class.ofDiffeo E.symm)
      (Class.vcomp z (Class.ofDiffeo E))) hs).trans ?_
    exact (congrArg (fun z => Class.vcomp (Class.ofDiffeo E.symm) z)
      (Class.vcomp_ofDiffeo _ _)).trans (Class.vcomp_ofDiffeo _ _)

/-- A turn of a circle of the second factor of a tensor product. -/
theorem exists_turn_tensor_left {j : Circle → ((BordismBicat 1).evalWord o a).as.carrier}
    (hj : Function.Injective j) (hjl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j)
    (h : ∃ x D, IsParagraphIso (BordismBicat 1) o m t (.id a) (.id a) x ∧
      x.hom = Class.ofDiffeo D ∧ IsCylinderTurn j twistCollarProfile D)
    (b : FreeMonoidalCategory G₀) :
    ∃ j' : Circle → ((BordismBicat 1).evalWord o (b.tensor a)).as.carrier,
      (∀ z, j' z = Sum.inr (j z)) ∧ Function.Injective j' ∧
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j' ∧
      ∃ x D, IsParagraphIso (BordismBicat 1) o m t (.id (b.tensor a)) (.id (b.tensor a)) x ∧
        x.hom = Class.ofDiffeo D ∧ IsCylinderTurn j' twistCollarProfile D := by
  obtain ⟨x, D, hx, hxD, hD⟩ := h
  let X : CobBicat 1 := (BordismBicat 1).evalWord o a
  let Y : CobBicat 1 := (BordismBicat 1).evalWord o b
  refine ⟨Sum.inr ∘ j, fun _ => rfl, Sum.inr_injective.comp hj, ?_, _, _,
    (IsParagraphIso.tensorIdIso b a).symm.trans
      (((IsParagraphIso.refl (.id b)).tensor hx).trans (IsParagraphIso.tensorIdIso b a)), ?_,
    hD.sumRight Y.as⟩
  · exact fun z => IsLocalDiffeomorphAt.comp
      (hg := isLocalDiffeomorphAt_inr (M := Y.as.carrier) (M' := X.as.carrier) _)
      (hf := hjl z)
  · let E := cylinderSumIso Y.as X.as
    have hE : (BordismBicat 1).monoidal.tensorIdIso Y X = mapCyl E := tensorIdIso_eq Y X
    change ((BordismBicat 1).monoidal.tensorIdIso Y X).inv ≫ (Class.sum
      (Class.id (cylinder Y.as)) x.hom ≫ ((BordismBicat 1).monoidal.tensorIdIso Y X).hom) = _
    have hs : Class.sum (Class.id (cylinder Y.as)) x.hom =
        Class.ofDiffeo ((CollarDiffeo.refl (cylinder Y.as)).sum D) :=
      ((congrArg (Class.sum _) hxD).trans
        (congrArg (fun z => Class.sum z _) (Class.ofDiffeo_refl _).symm)).trans
          (Class.sum_ofDiffeo _ _)
    refine (congrArg₂ (fun p q => Class.vcomp p (Class.vcomp (Class.sum
      (Class.id (cylinder Y.as)) x.hom) q)) (congrArg Iso.inv hE) (congrArg Iso.hom hE)).trans ?_
    refine (congrArg (fun z => Class.vcomp (Class.ofDiffeo E.symm)
      (Class.vcomp z (Class.ofDiffeo E))) hs).trans ?_
    exact (congrArg (fun z => Class.vcomp (Class.ofDiffeo E.symm) z)
      (Class.vcomp_ofDiffeo _ _)).trans (Class.vcomp_ofDiffeo _ _)

end Turns

section BuiltInput

variable {I : BuildInput} (hI : I.IsCircleInput) (hA : I.data.IsAnomalyFree)

include hI in
/-- The twist of the built data turns the circle. -/
theorem exists_turn_theta : ∃ x D,
    IsParagraphIso (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
      (.id A) (.id A) x ∧ x.hom = Class.ofDiffeo D ∧
      IsCylinderTurn (N := circle) (fun z => z) twistCollarProfile D := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  obtain ⟨D, hD, hDt⟩ := exists_cylinderTurn isCollarProfile_twistCollarProfile
  exact ⟨I.data.twist, D, ⟨IsParagraphValue.gen RibbonGen₂.theta,
    IsParagraphValue.gen RibbonGen₂.thetaInv⟩, hθ.unique hDt, hD⟩

include hI in
/-- **The twists about the meridians are realised.** -/
theorem hasRealisedTwist_componentMeridian (g i : ℕ) (hi : i < g) :
    HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g
      (componentMeridian (I := I) (collarWidth / 2) g i) := by
  obtain ⟨j, hj, hji, hjl, x, D, hx, hxD, hD⟩ := exists_turn_tensor_right
    (o := fun _ => I.data.obj) (m := dataHom I.data) (t := dataHom₂ I.data) (a := A)
    (j := fun z => z) (fun _ _ h => h)
    (fun z => (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z)
    (exists_turn_theta hI) A
  obtain ⟨e, he, hep, -, -⟩ := exists_isRealised_legSeam (I := I) (t := dataHom₂ I.data)
    i (g - (i + 1)) g (by omega)
  have : IsEmpty ((BordismBicat 1).evalWord (fun _ => I.data.obj)
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  obtain ⟨q, hq, hq'⟩ := exists_twist_conj he
    (exists_twist_seam (RibbonGen₁.Δ.comp (beforeSeam i))
      ((afterJoin (g - (i + 1))).comp RibbonGen₁.m) hji hjl hD hx hxD)
  refine ⟨q, ?_, hq'⟩
  refine Eq.mp (congrArg (fun c => Surface.IsDehnTwist _ ∅ c _) ?_) hq
  refine Eq.trans ?_ (iSup_pos hi).symm
  refine (range_comp _ _).symm.trans ?_
  refine Eq.trans ?_ ((range_comp (componentHandle I g ⟨i, hi⟩) _).trans
    (congrArg (componentHandle I g ⟨i, hi⟩ '' ·)
      (range_comp (glueL (BordismB.reverse I.mul) I.mul) _)))
  refine congrArg range (funext fun z => ?_)
  refine (congrArg e.symm ?_).trans (e.symm_apply_apply _)
  refine Eq.trans ?_ (hep (I.mul.reverse.outCollar (halfLineMk (collarWidth / 2), Sum.inl z))).symm
  exact congrArg (fun y => glueL _ _ (glueR _ _ (I.mul.reverse.outCollar
    (halfLineMk (collarWidth / 2), y)))) (hj z)

/-- The middle circle of the word of three circles between the two sides of a Frobeniusator. -/
def middleSeamCircle (z : Circle) :
    ((BordismBicat 1).evalWord (fun _ => I.data.obj) (A.tensor (A.tensor A))).as.carrier :=
  Sum.inr (Sum.inl z)

/-- **The junction opened at a seam**: a realised isomorphism from a composite over three
circles onto `Δ ∘ m` shows the component as a composite over three circles, with the collar of
the middle circle where it was. -/
theorem exists_isRealised_openJunction
    {Z : BinarySentence RibbonGen₁.{0} (A.tensor A) (A.tensor (A.tensor A))}
    {Y : BinarySentence RibbonGen₁.{0} (A.tensor (A.tensor A)) (A.tensor A)}
    {ψ : CollarDiffeo (dataBordism I (Y.comp Z)) (dataBordism I (RibbonGen₁.Δ.comp RibbonGen₁.m))}
    (hψ : IsRealised (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data) (Y.comp Z)
      (RibbonGen₁.Δ.comp RibbonGen₁.m) ψ)
    {g : ℕ} (i j : Fin g) (hij : (i : ℕ) + 1 = j)
    (f : (glue I.mul (BordismB.reverse I.mul)).carrier →
      (dataBordism I (closedComponentSentence g)).carrier)
    (hl : ∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
      componentHandle I g i (glueR (BordismB.reverse I.mul) I.mul p))
    (hr : ∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
      componentHandle I g j (glueL (BordismB.reverse I.mul) I.mul q)) :
    ∃ (S₁ : BinarySentence RibbonGen₁.{0} .unit (A.tensor (A.tensor A)))
      (S₂ : BinarySentence RibbonGen₁.{0} (A.tensor (A.tensor A)) .unit)
      (E : CollarDiffeo (dataBordism I (closedComponentSentence g)) (dataBordism I (S₂.comp S₁))),
      IsRealised (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
        (closedComponentSentence g) (S₂.comp S₁) E ∧
      ∀ (h : EuclideanHalfSpace 1) z,
        E (f (ψ (glueL (dataBordism I Z) (dataBordism I Y)
            ((dataBordism I Z).outCollar (h, middleSeamCircle z))))) =
          glueL (dataBordism I S₁) (dataBordism I S₂)
            ((dataBordism I S₁).outCollar (h, middleSeamCircle z)) := by
  obtain ⟨j, hjg⟩ := j
  subst hij
  obtain ⟨e, he, hem, heΔ⟩ := exists_isRealised_junction (I := I) (t := dataHom₂ I.data)
    i.1 (g - (i.1 + 2)) g (by omega)
  obtain ⟨e', he', hZ, -, -⟩ := exists_isRealised_openComposite (t := dataHom₂ I.data)
    (RibbonGen₁.Δ.comp (beforeSeam i.1)) ((afterJoin (g - (i.1 + 2))).comp RibbonGen₁.m) hψ
  refine ⟨_, _, e.trans e', he.trans he', fun h z => ?_⟩
  have hf : ∀ y, e (f y) = glueL (dataBordism I ((RibbonGen₁.Δ.comp RibbonGen₁.m).comp
      (RibbonGen₁.Δ.comp (beforeSeam i.1))))
      (dataBordism I ((afterJoin (g - (i.1 + 2))).comp RibbonGen₁.m))
      (glueR (dataBordism I (RibbonGen₁.Δ.comp (beforeSeam i.1)))
        (dataBordism I (RibbonGen₁.Δ.comp RibbonGen₁.m)) y) :=
    fun y => by
      rcases glue_cases I.mul (BordismB.reverse I.mul) y with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact (congrArg e (hl w)).trans (hem w)
      · exact (congrArg e (hr w)).trans (heΔ w)
  exact (congrArg e' (hf _)).trans (hZ _)

end BuiltInput

end BordismPresentation.Generation

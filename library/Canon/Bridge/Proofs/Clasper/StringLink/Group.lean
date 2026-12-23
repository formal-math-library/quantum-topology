/-
The groups of string links up to `A_k`-equivalence and up to simple `A_k`-moves, from box moves and
the two models of claspers.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.AComposition
import Canon.Bridge.Proofs.Clasper.StringLink.BoxGroup
import Canon.Bridge.Proofs.Clasper.StringLink.InsertionMove
import Canon.Other.Proofs.FiniteType.SurfaceStringLink.Proofs

/-!
# Groups of string links up to moves along claspers

String links in a thickened surface are, up to isotopy, images of tangles in a slab.  Box moves of
high weight act on the images as simple moves along claspers, and composition respects such moves,
so the levels of box moves make the classes a finitely generated nilpotent group.

## Main results

* `Clasper.CylinderLink.isClassGroup_of_models`: over surfaces modelled on the plane.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **String links up to moves along claspers form a finitely generated nilpotent group** under
composition, over a surface modelled on the plane and given maps of the models, if the moves contain
the simple `A_l`-moves for all large `l`, up to the relation that they generate. -/
theorem CylinderLink.isClassGroup_of_models (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (fm : ForthModel) [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) {oS : Manifold.Orientation I S}
    {o : Manifold.Orientation (Canon.surfaceCylinderModel (I.transContinuousLinearEquiv e))
      (S × unitInterval)}
    (hor : (oS.prod (Manifold.Orientation.icc 0 1)).Preserves o (cylinderDiffeomorph I e))
    {n : ℕ} {x : Fin n → S}
    (hx : ∀ i, (I.transContinuousLinearEquiv e).IsInteriorPoint (x i)) (hxi : Injective x)
    {R : CylinderLink (I.transContinuousLinearEquiv e) x →
      CylinderLink (I.transContinuousLinearEquiv e) x → Prop} (hR : Link.IsSurgeryMove o R) (k : ℕ)
    (hmove : ∀ l γ γ', k ≤ l → γ.IsSimpleAMove o l γ' → Link.MoveEquivalent R γ γ') :
    IsClassGroup (Link.MoveEquivalent R) IsStack := by
  have heq := Link.equivalence_moveEquivalent R
  let r (L L' : Canon.SurfaceStringLink (I.transContinuousLinearEquiv e) x) : Prop :=
    Link.MoveEquivalent R (ofSurface hx L) (ofSurface hx L')
  have hr' : Equivalence r := ⟨fun _ => heq.refl _, heq.symm, heq.trans⟩
  have hiso {a b : Canon.SurfaceStringLink (I.transContinuousLinearEquiv e) x}
      (hab : a.IsIsotopic b) : r a b :=
    .rel _ _ (.inr (equivalent_of_isIsotopic hx hxi ((isIsotopic_toSurface_ofSurface hx a).trans
      _ _ _ (hab.trans _ _ _ ((isIsotopic_toSurface_ofSurface hx b).symm _ _)))))
  obtain ⟨h, F, hsurj, top, bot, ht, hb⟩ := Canon.exists_slabModel o.toOther x hx hxi
  obtain ⟨G, hcomp, hnil, hfg⟩ := Canon.SurfaceStringLink.exists_group_of_slabMap_rel hx hxi F
    hr'.refl hiso
    (fun a a' b b' c c' hc hc' ha hb => moveEquivalent_of_isComposite e hor hR hx hxi hc hc' ha hb)
    F.exists_isImage hsurj
    (fun w hw γ γ' L L' hL hL' hc => F.rel_of_isCongruent_two_mul (k := k) hr' hiso hw
      (fun N hN b hb => relatesInsertions_of_isSimpleAMove hx hxi m hm haxis fm F
        (fun l γ γ' hl => hmove l γ γ' (hN.trans hl)) hb) hc hL hL')
    (fun w _ _ hm => hm.symm) Canon.SlabTangle.isCongruent_one
    (fun N d γ γ' δ δ' hi hγ hδ => hγ.isCongruent hδ hi)
    (fun _ _ _ _ hm δ => hm.transfer δ)
    (fun N d => ht.exists_composite F.exists_isImage N d)
    fun N d => hb.exists_composite F.exists_isImage N d
  let q : Quot (Link.MoveEquivalent R) ≃ Quot r :=
    { toFun := Quot.map toSurface fun γ γ' hγ =>
        .trans _ _ _ (.rel _ _ (.inr (equivalent_ofSurface_toSurface hx γ).symm))
          (.trans _ _ _ hγ (.rel _ _ (.inr (equivalent_ofSurface_toSurface hx γ'))))
      invFun := Quot.map (ofSurface hx) fun _ _ h => h
      left_inv := by
        rintro ⟨γ⟩
        exact Quot.sound (.rel _ _ (.inr (equivalent_ofSurface_toSurface hx γ).symm))
      right_inv := by
        rintro ⟨L⟩
        exact Quot.sound (hiso (isIsotopic_toSurface_ofSurface hx L)) }
  let := q.group
  have m : Quot r ≃* _ := (Equiv.mulEquiv q).symm
  refine ⟨q.group, fun γ γ' γ'' hs => q.injective ?_, fun a b => ?_,
    Group.nilpotent_of_mulEquiv m, Group.fg_of_surjective (f := m.toMonoidHom) m.surjective⟩
  · rw [Equiv.mul_def, Equiv.apply_symm_apply]
    exact hcomp _ _ _ (isComposite_toSurface hx hxi hs)
  · obtain ⟨γ⟩ := a
    obtain ⟨γ'⟩ := b
    obtain ⟨γ₁, γ₁', γ₁'', h₁, h₁', hu⟩ := exists_composable hx hxi γ γ'
    exact ⟨γ₁, γ₁', γ₁'', Quot.sound (.rel _ _ (.inr h₁.symm)),
      Quot.sound (.rel _ _ (.inr h₁'.symm)), hu⟩

end Clasper

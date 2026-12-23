/-
The lantern at the neck between two tori.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.ChainAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LanternNeck
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopBraid

/-!
# The lantern at a neck

Between two tori the lantern of `m ≫ Δ` relates the neck, the joining tube and the joining tube
moved by the braiding of the two inputs to the four tubes.  The moved tube braids with the second
loop, being moved on the side of the first torus only, so it is the joining tube moved by the
product there and back of the second tubes and loop.  It therefore braids with the first loop as
well, and the same argument at the first torus makes it the joining tube moved by the half twist.

## Main results

* `BordismPresentation.MappingClass.lantern_move`: the group algebra.
* `BordismPresentation.MappingClass.join_lantern`: the lantern at the neck of two tori.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Algebra

variable {G : Type*} [Group G] {z a S b₁ b₂ W₁ W₂ : G}

/-- The product there and back of commuting tubes keeps what both of them keep. -/
theorem commute_thereBack {b W x : G} (hb : Commute b x) (hW : Commute W x) :
    Commute (b * W * b) x :=
  (hb.mul_left hW).mul_left hb

/-- **A lantern moved by a half twist.**  In a lantern `z S a = W₁ W₂` in which `S` braids with
`b₂`, and `a` with `b₁` and `b₂`, the element `a` is `S` moved by `b₁ W₁ b₁`. -/
theorem lantern_move (hl : z * S * a = W₁ * W₂) (ha₁ : a * b₁ * a = b₁ * a * b₁)
    (ha₂ : a * b₂ * a = b₂ * a * b₂) (hS₂ : S * b₂ * S = b₂ * S * b₂)
    (hz₁ : Commute z b₁) (hz₂ : Commute z b₂) (hb : Commute b₁ b₂) (h12 : Commute W₁ b₂)
    (h21 : Commute W₂ b₁) (hW : ∀ x, x = z ∨ x = a ∨ x = S ∨ x = W₁ ∨ x = W₂ →
      Commute W₁ x ∧ Commute W₂ x) (hT : Commute (b₁ * W₁ * b₁) W₁) :
    z * a * (b₁ * W₁ * b₁ * a * (b₁ * W₁ * b₁)⁻¹) = W₁ * W₂ := by
  obtain ⟨⟨hWz₁, hWz₂⟩, ⟨hWS₁, hWS₂⟩, ⟨hWW, -⟩⟩ :=
    And.intro (hW z (by simp)) (And.intro (hW S (by simp)) (hW W₂ (by simp)))
  have hc : S * a * z = W₁ * W₂ :=
    calc S * a * z = z⁻¹ * (z * S * a) * z := by group
      _ = z⁻¹ * (W₁ * W₂) * z := by rw [hl]
      _ = _ := by rw [mul_assoc, (hWz₁.mul_left hWz₂).eq, inv_mul_cancel_left]
  have h₂ : a = b₂ * W₂ * b₂ * S * (b₂ * W₂ * b₂)⁻¹ :=
    flip_eq_move hS₂ ha₂ hWS₂ hz₂ h12 hWW hc
  have hS₁ : S * b₁ * S = b₁ * S * b₁ := by
    have hY : Commute (b₂ * W₂ * b₂) b₁ := commute_thereBack hb.symm h21
    generalize b₂ * W₂ * b₂ = Y at h₂ hY
    subst h₂
    refine (MulAut.conj Y).injective ?_
    simp only [map_mul, MulAut.conj_apply]
    rw [show Y * b₁ * Y⁻¹ = b₁ by rw [hY.eq, mul_inv_cancel_right]]
    exact ha₁
  have h₁ : a = b₁ * W₁ * b₁ * S * (b₁ * W₁ * b₁)⁻¹ :=
    flip_eq_move hS₁ ha₁ hWS₁ hz₁ h21 hWW.symm (hc.trans hWW.eq)
  have hYz : Commute (b₁ * W₁ * b₁) z := commute_thereBack hz₁.symm hWz₁
  have hYW : Commute (b₁ * W₁ * b₁) W₂ := commute_thereBack h21.symm hWW
  generalize b₁ * W₁ * b₁ = Y at *
  calc _ = (Y * z * Y⁻¹) * (Y * S * Y⁻¹) * (Y * a * Y⁻¹) := by
        rw [← h₁, hYz.eq, mul_inv_cancel_right]
    _ = Y * (z * S * a) * Y⁻¹ := by group
    _ = _ := by rw [hl, (hT.mul_right hYW).eq, mul_inv_cancel_right]

end Algebra

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- A twist of the circle between the pants and the copants is the neck between the tori. -/
theorem joinHom_neck (x : Aut (𝟙 D.obj)) :
    joinHom D (afterHom D.mul D.comul (targetHom D.mul x)) = insertHom (torus D) (torus D) x :=
  Iso.ext (by
    simp only [joinHom, betweenHom_hom, afterHom_hom, targetHom_hom, insertHom_hom, outLoop]
    generalize x.hom = x'
    bicategory)

/-- Twists at the source of `m ≫ Δ` are twists of the tubes of the first torus. -/
theorem joinHom_sourceHom (x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) :
    joinHom D (sourceHom (D.mul ≫ D.comul) x) =
      afterHom (torus D) (torus D) (insertHom D.comul D.mul x) :=
  Iso.ext (by
    simp only [joinHom, betweenHom_hom, afterHom_hom, sourceHom_hom, insertHom_hom, inLoop]
    generalize x.hom = x'
    bicategory)

/-- Twists at the target of `m ≫ Δ` are twists of the tubes of the second torus. -/
theorem joinHom_targetHom (x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) :
    joinHom D (targetHom (D.mul ≫ D.comul) x) =
      beforeHom (torus D) (torus D) (insertHom D.comul D.mul x) :=
  Iso.ext (by
    simp only [joinHom, betweenHom_hom, beforeHom_hom, targetHom_hom, insertHom_hom, outLoop]
    generalize x.hom = x'
    bicategory)

/-- II read past the braiding of the inputs braids with the loop of the second torus. -/
theorem moved_segment_braid (h : D.IsRibbon) {b : Aut (torus D)} (hb : b ∈ carriedRight h)
    (he : leftTube D * b * leftTube D = b * leftTube D * b) :
    let S := joinHom D (braidedSegment D h)
    S * beforeHom (torus D) (torus D) b * S =
      beforeHom (torus D) (torus D) b * S * beforeHom (torus D) (torus D) b := by
  intro S
  let σ := N.symmetric.braiding.bApp D.obj D.obj
  let X := carryHom (α_ D.mul D.comul D.mul)
    (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))
  let J : Aut (D.mul ≫ torus D) →* Aut (torus D ≫ torus D) :=
    segmentPart.comp ((carryHom (whiskerRightIso D.braid (torus D) ≪≫
      α_ σ D.mul (torus D)).symm).comp (beforeHom σ _))
  have hS : S = J X := Iso.ext (by
    simp [S, J, X, σ, segmentPart, joinHom, braidedSegment, braidConj])
  have hB : beforeHom (torus D) (torus D) b = J (beforeHom D.mul (torus D) b) := by
    rw [← segmentPart_beforeHom]
    refine congrArg segmentPart (Iso.ext ?_)
    simp only [MonoidHom.coe_comp, Function.comp_apply, carryHom_hom, beforeHom_hom,
      Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc]
    rw [← associator_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange,
      hom_inv_whiskerRight_assoc]
  rw [hS, hB, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg J (segment_braid h hb he)

/-- **The lantern at the neck of two tori.** -/
theorem join_lantern (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA) :
    insertHom (torus D) (torus D) D.twist * joinTube D hD.1.1 *
        (afterHom (torus D) (torus D)
            (b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D)) *
          joinTube D hD.1.1 *
          (afterHom (torus D) (torus D)
            (b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D)))⁻¹) =
      afterHom (torus D) (torus D) (leftTube D * rightTube D) *
        beforeHom (torus D) (torus D) (rightTube D * leftTube D) := by
  have h := hD.1.1
  have he := leftTube_braid_loop hD hH hb
  have hd := rightTube_braid_loop hD hH hb
  have hR := loop_mem_carriedRight h hb (isLinearLeft_dehnTwistIIInv h)
  have hL := loop_mem_carriedLeft h hb (isLinearRight_dehnTwistIIInv h)
  have hde : Commute (rightTube D) (leftTube D) := (commute_leftTube_rightTube D).symm
  have l := congrArg (joinHom D) (neck_lantern D h hH)
  set σ := N.symmetric.braiding.bApp D.obj D.obj
  set Y := braidedSegment D h with hY
  set A := afterHom (torus D) (torus D)
  set B := beforeHom (torus D) (torus D)
  have hs : ∀ x (y : Aut (D.mul ≫ D.comul)), Commute
      (A (insertHom D.comul D.mul x)) (joinHom D y) := fun x y => by
    rw [← joinHom_sourceHom]
    refine Commute.map (show Commute _ y from Iso.ext ?_) (joinHom D)
    simp only [aut_mul_hom, sourceHom_hom]
    exact (inLoop_natural _ y.hom).symm
  have ht : ∀ x (y : Aut (D.mul ≫ D.comul)), Commute
      (B (insertHom D.comul D.mul x)) (joinHom D y) := fun x y => by
    rw [← joinHom_targetHom]
    refine Commute.map (show Commute _ y from Iso.ext ?_) (joinHom D)
    simp only [aut_mul_hom, targetHom_hom]
    exact (outLoop_natural y.hom _).symm
  have hAB : ∀ x y, Commute (A x) (B y) := fun x y => commute_afterHom_beforeHom _ _ x y
  set W₁ := A (leftTube D * rightTube D) with hW₁
  set W₂ := B (rightTube D * leftTube D) with hW₂
  have hzA : ∀ x, Commute (insertHom (torus D) (torus D) D.twist) (A x) := fun x =>
    (commute_afterHom_beforeHom _ _ x _).symm
  have hzB : ∀ x, Commute (insertHom (torus D) (torus D) D.twist) (B x) := fun x =>
    (commute_conj_leftUnitor (torus D) D.twist x).map B
  have l' : insertHom (torus D) (torus D) D.twist * joinHom D Y * joinTube D h = W₁ * W₂ := by
    rw [map_mul, map_mul, joinHom_neck D.twist] at l
    rw [show joinTube D h = joinHom D (segmentTwist D h) from rfl, l, map_mul, map_mul, map_mul,
      joinHom_targetHom, joinHom_targetHom, joinHom_sourceHom, joinHom_sourceHom]
    show B (leftTube D) * B (rightTube D) * A (rightTube D) * A (leftTube D) = _
    rw [mul_assoc (B (leftTube D) * B (rightTube D)), ← map_mul, ← map_mul, ← (hAB _ _).eq,
      hW₁, hW₂, hde.eq]
  have key := lantern_move l' (b₁ := A b) (b₂ := B b) (joinTube_braid h hL hd)
    (joinTube_braid' h hR he) (moved_segment_braid h hR he) (hzA b) (hzB b) (hAB b b) (hAB _ b)
    (hAB b _).symm ?_ ?_
  · have hH' : Commute W₁ (joinTube D h) := by
      rw [hW₁, map_mul]
      exact (hs _ _).mul_left (hs _ _)
    have hmove : A (b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D)) *
        joinTube D h *
          (A (b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D)))⁻¹ =
        A b * W₁ * A b * joinTube D h * (A b * W₁ * A b)⁻¹ := by
      rw [map_mul A (b * (rightTube D * leftTube D) * b), ← hW₁, map_mul, map_mul,
        show A (rightTube D * leftTube D) = W₁ by rw [hW₁, hde.eq]]
      calc _ = A b * W₁ * A b * (W₁ * joinTube D h * W₁⁻¹) * (A b * W₁ * A b)⁻¹ := by group
        _ = _ := by rw [hH'.eq, mul_inv_cancel_right]
    rw [hmove]
    exact key
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(hzA _).symm, (hzB _).symm⟩
    · rw [hW₁, hW₂, map_mul, map_mul]
      exact ⟨(hs _ _).mul_left (hs _ _), (ht _ _).mul_left (ht _ _)⟩
    · rw [hW₁, hW₂, map_mul, map_mul]
      exact ⟨(hs _ _).mul_left (hs _ _), (ht _ _).mul_left (ht _ _)⟩
    · exact ⟨Commute.refl _, (hAB _ _).symm⟩
    · exact ⟨hAB _ _, Commute.refl _⟩
  · rw [hW₁, ← map_mul, ← map_mul]
    refine Commute.map ?_ A
    rw [← hde.eq]
    obtain ⟨-, h1, h2⟩ := half_spec hd he hde
    show b * (rightTube D * leftTube D) * b * (rightTube D * leftTube D) =
      rightTube D * leftTube D * (b * (rightTube D * leftTube D) * b)
    rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc, hde.symm.eq]

end BordismPresentation.MappingClass

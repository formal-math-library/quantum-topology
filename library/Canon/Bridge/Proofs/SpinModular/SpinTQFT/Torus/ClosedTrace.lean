/-
The closed traces of the identity and of the flip of the torus.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.Value
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Dual
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.EmptyValue
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.FlippedCoevaluation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.LoopClass
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.LoopWeight
import Canon.Lemmas.Bordism.BentCylinderLoop
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Values

/-!
# The closed traces of the torus

The coevaluation of the torus, flipped or not, glued to the exchanged evaluation is the three torus
with a spin structure that is trivial along the torus and has along the line the transport of the
tracks.  So the traces of the identity and of the flip differ by `-2`.

## Main results

* `BordismB.ExtendedSpinSurface.tau_closedTrace_lieTorus_sub`
-/

noncomputable section

open Set Function Module Polynomial CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (SpinLinkedBordism LinkedBordism closedCurveClass signEquiv)
open Canon.SpinTQFT (lieTorus torusSurface closedTrace closedTrace_eq)
open Canon.ThreeTorus (loopBordism loopManifold loopMap loopFrame overLoop circles axisFrames)
open Canon.SpinModular (IsSpinRoot IsStructureClass IsSpinPairValue OffClass)

namespace BordismB.ExtendedSpinSurface

variable {r : ℕ} {a : ℂˣ}

/-- The adapted and the bent frames at the two times are end frames of both bent cylinders. -/
private theorem mem_endFrames_bent (M : ClosedOrientedManifold 2)
    (p : Manifold.OrientedFrameBundle M.reverse.orientation) :
    bentTimeFrame M ⟨0, by simp⟩ p ∈ (cylinder M).bendIn.endFrames ∧
      timeFrame M ⟨1, by simp⟩ (reverseFrame M p) ∈ (cylinder M).bendIn.endFrames ∧
      timeFrame M ⟨0, by simp⟩ (reverseFrame M p) ∈ ((cylinder M).bendOut.relabelIn
        (ClosedOrientedManifold.sumComm M M.reverse)
        (ClosedOrientedManifold.preserves_sumComm M M.reverse)).endFrames ∧
      bentTimeFrame M ⟨1, by simp⟩ p ∈ ((cylinder M).bendOut.relabelIn
        (ClosedOrientedManifold.sumComm M M.reverse)
        (ClosedOrientedManifold.preserves_sumComm M M.reverse)).endFrames := by
  let W₂ := (cylinder M).bendOut.relabelIn (ClosedOrientedManifold.sumComm M M.reverse)
    (ClosedOrientedManifold.preserves_sumComm M M.reverse)
  have hin : W₂.inCollar = Manifold.elimCollar (cylinder M).inCollar (cylinder M).outCollar :=
    funext (by rintro ⟨t, x | x⟩ <;> rfl)
  have hio : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1
      (Manifold.elimCollar (cylinder M).inCollar (cylinder M).outCollar) :=
    hin ▸ W₂.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)
  have hoo := (cylinder M).bendIn.isLocalDiffeomorph_outCollar.contMDiff.of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have h₀ := isEndFrame_cylinderFrame_zero (reverseFrame M p)
  have h₁ := isEndFrame_cylinderFrame_one (reverseFrame M p)
  let inl := Manifold.OrientedFrameBundle.push
    (Manifold.Orientation.preserves_inl M.orientation M.reverse.orientation) ContMDiff.inl
  let inr := Manifold.OrientedFrameBundle.push
    (Manifold.Orientation.preserves_inr M.orientation M.reverse.orientation) ContMDiff.inr
  have key : ∀ {c c' : EuclideanHalfSpace 1 × (M.sum M.reverse).carrier → (cylinder M).carrier},
      c = c' → ∀ u a, (cylinder M).IsEndFrame (P := M.sum M.reverse) c 1 u a →
        (cylinder M).IsEndFrame (P := M.sum M.reverse) c' 1 u a := by
    rintro c _ rfl u a h
    exact h
  refine ⟨Or.inr ⟨inr p, ?_⟩, Or.inr ⟨inl (reverseFrame M p), ?_⟩,
    Or.inl ⟨inl (reverseFrame M p), ?_⟩, Or.inl ⟨inr p, ?_⟩⟩
  · exact (isEndFrame_bentTimeFrame_zero p).elimCollar_inr hoo
  · exact h₁.elimCollar_inl hoo
  · exact key hin.symm _ _ (h₀.elimCollar_inl hio)
  · exact key hin.symm _ _ ((isEndFrame_bentTimeFrame_one p).elimCollar_inr hio)

/-- The link with no component. -/
private abbrev noLink : Canon.FramedLink (𝓡 3) loopManifold.carrier :=
  Canon.FramedLink.emptyLink (𝓡 3) loopManifold.carrier

private theorem not_mem_support_noLink (v : TangentBundle (𝓡 3) loopManifold.carrier) :
    v ∉ noLink.support := fun hv => let ⟨i, _⟩ := mem_iUnion.1 hv; i.elim0

/-- The identification of the three torus with the carrier of the loop. -/
private abbrev overModel :
    loopManifold.carrier ≃ₘ^∞⟮𝓡 3, Canon.collarModel 2⟯ loopBordism.toOther.carrier :=
  overLoop.trans loopBordism.toOtherDiffeomorph

private theorem preserves_overModel :
    (Manifold.Orientation.ofOther loopManifold.orientation).Preserves
      loopBordism.toOther.orientationB overModel := fun _ =>
  (show loopBordism.orientation.PreservesAt loopBordism.toOther.orientationB
    loopBordism.toOtherDiffeomorph _ from Manifold.ModelChange.preserves_equiv _ _ _ _).comp
      (Canon.ThreeTorus.preserves_overLoop _)
      (loopBordism.toOtherDiffeomorph.mdifferentiable (by simp) _)
      (overLoop.mdifferentiable (by simp) _)

/-- **The values of the three torus with a spin structure and weight zero.** -/
private theorem exists_loopBordism_value (ha : IsSpinRoot r a)
    (B : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty)
    {qX : Manifold.RigidSpinStructure loopBordism.orientation} {g₀ g₁}
    (hB : B = ⟨⟨loopBordism, 0⟩, qX, g₀, g₁⟩) :
    ∃ (s : OffClass loopManifold.orientation noLink.image) (v : ℂ),
      tau r a B.toHom = 2 * v ∧ _root_.SpinModular.HasTurnValue (1 : ZMod 2) s ∧
      (∀ γ : C(Circle, ↥(Canon.framesOver loopManifold.orientation noLink.imageᶜ)),
        s (closedCurveClass γ) = signEquiv (Additive.ofMul (qX.toFun
          (FundamentalGroup.circleLoop ((Manifold.OrientedFrameBundle.pushMap
            Canon.ThreeTorus.preserves_overLoop (overLoop.contMDiff.of_le (by simp)) rfl).comp
          (((Manifold.OrientedFrameBundle.otherHomeomorph (o := Canon.ThreeTorus.loopOrientation)
            finrank_euclideanSpace_fin).symm : C(_, _)).comp
            ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(Canon.framesOver loopManifold.orientation noLink.imageᶜ), _)).comp γ))))))) ∧
      IsSpinPairValue r a loopManifold.orientation noLink (fun _ => X) (fun _ => 1) s v ∧
      ∀ {θ : LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ},
        (∀ V, LinkedBordism.IsThetaValue (2 * r) a V (θ V)) →
        ∀ {Φ : Canon.SkeinModule loopManifold.orientation ℂ a →ₗ[ℂ] ℂ},
          (∀ K v, loopManifold.IsPairValue (2 * r) a K v →
            v = Φ (Canon.SkeinModule.mk loopManifold.orientation ℂ a K)) →
          θ B.toLinked.toLinkedBordism.withEmptySource.withEmptyTarget =
            Φ (Canon.SkeinModule.mk loopManifold.orientation ℂ a noLink) := by
  subst hB
  let B : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty := ⟨⟨loopBordism, 0⟩, qX, g₀, g₁⟩
  let W := B.toLinked
  have hsupp : ∀ v, v ∉ W.toLinkedBordism.link.support := by
    rintro v hv
    obtain ⟨i, -⟩ := mem_iUnion.1 hv
    exact i.elim0
  have hconn : ConnectedSpace W.bordism.carrier :=
    overModel.surjective.connectedSpace overModel.continuous
  let D : W.toLinkedBordism.ClosedPieces :=
    { n := 1
      piece := fun _ => loopManifold
      map := fun _ => overModel
      link := fun _ => noLink
      isEmbedding := fun _ => ⟨inferInstance, overModel.injective, overModel.isLocalDiffeomorph,
        (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 preserves_overModel⟩
      disjoint := fun i j h => absurd (Subsingleton.elim i j) h
      cover := eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, overModel.surjective x⟩
      support_link := fun _ => Set.ext fun v =>
        iff_of_false (not_mem_support_noLink v) (hsupp _) }
  obtain ⟨s, hs, -⟩ := Canon.SpinLinkedBordism.existsUnique_pieceClass D 0
  obtain ⟨hsturn, hstwisted⟩ := Canon.SpinLinkedBordism.pieceClass_properties D 0 hs
  obtain ⟨v, hv⟩ := Canon.SpinModular.exists_isSpinPairValue r a noLink (fun _ => X)
    hsturn hstwisted
  have hz : W.IsSpinThetaValue r a v := by
    refine ⟨D, fun _ => v, fun i => ?_, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨s, hs, hv⟩
    · show v = _ ^ (0 : ℤ) * ∏ _i : Fin 1, v
      rw [zpow_zero, one_mul, Fin.prod_univ_one]
  refine ⟨s, v, tau_homMk_of_connectedSpace ha hz, hsturn, fun γ => ?_, hv,
    fun {θ} hθ {Φ} hΦ => ?_⟩
  · exact B.apply_closedCurveClass_of_isStructureClass (f := overModel) (g := overLoop)
      (fun _ => loopBordism.toOtherDiffeomorph.symm_apply_apply _) preserves_overModel
      (overModel.contMDiff.of_le (by simp)) Canon.ThreeTorus.preserves_overLoop
      (overLoop.contMDiff.of_le (by simp)) hs γ
  · refine (LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ hΦ
      W.toLinkedBordism.withEmptySource.withEmptyTarget overModel.symm
      (((Manifold.Orientation.preserves_ofOther_iff _ _ _).1 preserves_overModel).symm_diffeomorph)
      noLink ?_).trans ?_
    · refine Set.ext fun u => iff_of_false ?_ (not_mem_support_noLink u)
      rintro ⟨x, hx, -⟩
      exact hsupp x hx
    · show _ ^ (0 : ℤ) * _ = _
      rw [zpow_zero, one_mul]

variable {q q₁ : Manifold.RigidSpinStructure (cylinder torusSurface).orientation}
  {qX : Manifold.RigidSpinStructure loopBordism.orientation} {β : ℝ → ℝ}

/-- The first half of the loop. -/
private abbrev leftHalf (β : ℝ → ℝ) (w : (cylinder torusSurface).carrier) : loopBordism.carrier :=
  overLoop (loopMap (β ((cylinderDiffeomorph torusSurface w).1 : ℝ),
    (cylinderDiffeomorph torusSurface w).2))

/-- The second half of the loop. -/
private abbrev rightHalf (β : ℝ → ℝ) (w : (cylinder torusSurface).carrier) : loopBordism.carrier :=
  overLoop (loopMap (1 + β ((cylinderDiffeomorph torusSurface w).1 : ℝ),
    (cylinderDiffeomorph torusSurface w).2))

private theorem isGluing_halves (hβ : IsCylinderReparam β) :
    BordismB.IsGluing (cylinder torusSurface).bendIn
      ((cylinder torusSurface).bendOut.relabelIn
        (ClosedOrientedManifold.sumComm torusSurface torusSurface.reverse)
        (ClosedOrientedManifold.preserves_sumComm torusSurface torusSurface.reverse))
      loopBordism (leftHalf β) (rightHalf β) :=
  isGluing_bentCylinder_loop (M := torusSurface) (X := loopBordism) (E := overLoop ∘ loopMap)
    Canon.ThreeTorus.isLocalDiffeomorph_overLoop_comp_loopMap
    Canon.ThreeTorus.preserves_overLoop_comp_loopMap
    (fun s s' x x' =>
      overLoop.injective.eq_iff.trans (Canon.ThreeTorus.loopMap_eq_iff s s' x x'))
    (overLoop.surjective.comp Canon.ThreeTorus.surjective_loopMap) hβ

/-- **The transports along the axes of two glued bent cylinders.** -/
private theorem toFun_loop_axisFrames (hβ : IsCylinderReparam β)
    {p : Manifold.OrientedFrameBundle torusSurface.reverse.orientation}
    (hp : (reverseFrame torusSurface p).1.1 = Manifold.FlatTorus.proj 0)
    {F : C(loopManifold.carrier, Canon.PositiveFrames loopManifold.orientation 3)}
    (hF : ∀ z, F (loopMap z) = Manifold.OrientedFrameBundle.otherHomeomorph
      (o := Canon.ThreeTorus.loopOrientation) finrank_euclideanSpace_fin
        (loopFrame (Real.log (deriv β 0)) (reverseFrame torusSurface p) z))
    {V : Set loopManifold.carrier} (hV : ∀ x, x ∈ V)
    (h₁ : q₁.IsPullback (leftHalf β) qX (cylinder torusSurface).bendIn.endFrames)
    (h₂ : q.IsPullback (rightHalf β) qX ((cylinder torusSurface).bendOut.relabelIn
      (ClosedOrientedManifold.sumComm torusSurface torusSurface.reverse)
      (ClosedOrientedManifold.preserves_sumComm torusSurface torusSurface.reverse)).endFrames)
    (hturn₂ : ∀ z, turnValue q z = 1) (htrack₂ : ∀ p, trackValue q p = 1)
    (hturn : ∀ z, turnValue q₁ z = 1) {κ : ℤˣ} (htrack : ∀ p, trackValue q₁ p = κ)
    (hslice : q₁.transport.comap (timeFrame torusSurface ⟨0, by simp⟩) =
      Manifold.FlatTorus.lieSpin.transport) (i : Fin 3) :
    qX.toFun (FundamentalGroup.circleLoop ((Manifold.OrientedFrameBundle.pushMap
        Canon.ThreeTorus.preserves_overLoop (overLoop.contMDiff.of_le (by simp)) rfl).comp
      (((Manifold.OrientedFrameBundle.otherHomeomorph (o := Canon.ThreeTorus.loopOrientation)
        finrank_euclideanSpace_fin).symm : C(_, _)).comp
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(Canon.framesOver loopManifold.orientation V), _)).comp
            (axisFrames (M := loopManifold) circles F hV i))))) = if i = 2 then κ else 1 := by
  have hor := Canon.ThreeTorus.preserves_overLoop_comp_loopMap
  have hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (overLoop ∘ loopMap) :=
    Canon.ThreeTorus.isLocalDiffeomorph_overLoop_comp_loopMap.contMDiff.of_le (by simp)
  have hglue := isGluing_halves hβ
  have hper : ∀ t x, (overLoop ∘ loopMap) (t + 2, x) = (overLoop ∘ loopMap) (t, x) := fun t x =>
    congrArg overLoop ((Canon.ThreeTorus.loopMap_eq_iff _ _ _ _).2 ⟨rfl, 1, by push_cast; ring⟩)
  have ⟨a₁, b₁, a₂, b₂⟩ := mem_endFrames_bent torusSurface p
  have hloop : ∀ θ : Path ((0 : ℝ), Real.log (deriv β 0)) ((2 : ℝ), Real.log (deriv β 0)),
      qX.transport.toFun (θ.map ((loopFrames (M := torusSurface) hor hE).comp
        ((ContinuousMap.id _).prodMk
          (ContinuousMap.const _ (reverseFrame torusSurface p)))).continuous) = κ := by
    intro θ
    refine (toFun_loopFrames_eq (M := torusSurface) (X := loopBordism) (E := overLoop ∘ loopMap)
      (j₁ := leftHalf β) (j₂ := rightHalf β) hor hE hβ hper (fun _ => rfl) (fun _ => rfl)
      hglue.preserves_left hglue.preserves_right (hglue.contMDiff_left.of_le (by simp))
      (hglue.contMDiff_right.of_le (by simp)) h₁ h₂ p a₁ b₁ a₂ b₂ θ).trans ?_
    rw [hturn, htrack, htrack₂, hturn₂, one_mul, one_mul, mul_one]
  refine Canon.ThreeTorus.toFun_axisFrames (q := qX) _ hp hloop (fun γ => ?_) hF hV i
  rw [← hslice]
  exact toFun_loopFrames_slice_eq (M := torusSurface) (X := loopBordism) (E := overLoop ∘ loopMap)
    (j₁ := leftHalf β) hor hE hβ (fun _ => rfl) hglue.preserves_left
    (hglue.contMDiff_left.of_le (by simp)) h₁ γ

/-- **The loop of two bent cylinders over the torus.** -/
private theorem exists_loop_value (ha : IsSpinRoot r a) (hβ : IsCylinderReparam β)
    {p : Manifold.OrientedFrameBundle torusSurface.reverse.orientation}
    (hp : (reverseFrame torusSurface p).1.1 = Manifold.FlatTorus.proj 0)
    {F : C(loopManifold.carrier, Canon.PositiveFrames loopManifold.orientation 3)}
    (hF : ∀ z, F (loopMap z) = Manifold.OrientedFrameBundle.otherHomeomorph
      (o := Canon.ThreeTorus.loopOrientation) finrank_euclideanSpace_fin
        (loopFrame (Real.log (deriv β 0)) (reverseFrame torusSurface p) z))
    (hV : ∀ x, x ∈ noLink.imageᶜ) (hb : IsBentProduct lieTorus.spin q)
    (W₁ : ExtendedSpinBordism ExtendedSpinSurface.empty (lieTorus.disjointUnion lieTorus.reverse)) {h₀ h₁}
    (hW₁ : W₁ = ⟨ExtendedBordismB.coevaluation lieTorus.toExtendedSurface, q₁, h₀, h₁⟩)
    (hturn : ∀ z, turnValue q₁ z = 1) {κ : ℤˣ} (htrack : ∀ p, trackValue q₁ p = κ)
    (hslice : q₁.transport.comap (timeFrame torusSurface ⟨0, by simp⟩) =
      Manifold.FlatTorus.lieSpin.transport) :
    ∃ (B : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty)
      (s : OffClass loopManifold.orientation noLink.image) (v : ℂ),
      B.toHom = W₁.toHom ≫ (β_ lieTorus lieTorus.reverse).hom ≫ (ExtendedSpinBordism.evaluation hb).toHom ∧
      tau r a B.toHom = 2 * v ∧ _root_.SpinModular.HasTurnValue (1 : ZMod 2) s ∧
      (∀ i, s (closedCurveClass (axisFrames circles F hV i)) =
        if i = 2 then signEquiv (Additive.ofMul κ) else 0) ∧
      IsSpinPairValue r a loopManifold.orientation noLink (fun _ => X) (fun _ => 1) s v ∧
      ∀ {θ : LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ},
        (∀ V, LinkedBordism.IsThetaValue (2 * r) a V (θ V)) →
        ∀ {Φ : Canon.SkeinModule loopManifold.orientation ℂ a →ₗ[ℂ] ℂ},
          (∀ K v, loopManifold.IsPairValue (2 * r) a K v →
            v = Φ (Canon.SkeinModule.mk loopManifold.orientation ℂ a K)) →
          θ B.toLinked.toLinkedBordism.withEmptySource.withEmptyTarget =
            Φ (Canon.SkeinModule.mk loopManifold.orientation ℂ a noLink) := by
  subst hW₁
  let W₁ : ExtendedSpinBordism ExtendedSpinSurface.empty (lieTorus.disjointUnion lieTorus.reverse) :=
    ⟨ExtendedBordismB.coevaluation lieTorus.toExtendedSurface, q₁, h₀, h₁⟩
  let W₂ := (ExtendedSpinBordism.evaluation hb).relabelIn (SpinIso.sumComm lieTorus lieTorus.reverse)
  have hglue : BordismB.IsGluing W₁.toExtendedBordismB.toBordismB W₂.toExtendedBordismB.toBordismB
      loopBordism (leftHalf β) (rightHalf β) := isGluing_halves hβ
  obtain ⟨n, qX, g₀, g₁, hG⟩ := ExtendedSpinBordism.exists_isGluing_of W₁ W₂ loopBordism hglue
  obtain rfl : n = 0 := by
    obtain ⟨-, β', hβ', hw⟩ := hG.1
    refine hw.trans ((congrArg (fun m : ℤ => (0 : ℤ) + 0 - m)
      (maslovIndexB_bentCylinder_loop lieTorus.toExtendedSurface hβ')).trans ?_)
    simp
  obtain ⟨s, v, htau, hs, hscurve, hv, hθ⟩ :=
    exists_loopBordism_value (r := r) (a := a) ha ⟨⟨loopBordism, 0⟩, qX, g₀, g₁⟩ (g₀ := g₀)
      (g₁ := g₁) rfl
  refine ⟨⟨⟨loopBordism, 0⟩, qX, g₀, g₁⟩, s, v, hG.toHom_eq.trans (congrArg (W₁.toHom ≫ ·)
    (ExtendedSpinBordism.toHom_relabelIn _ _)), htau, hs, fun i => ?_, hv, hθ⟩
  refine (hscurve _).trans ((congrArg (fun u : ℤˣ => signEquiv (Additive.ofMul u))
    (toFun_loop_axisFrames hβ hp hF hV hG.2.1 hG.2.2 hb.2 hb.trackValue_eq_one hturn htrack
      hslice i)).trans ?_)
  by_cases hi : i = 2
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi]
    exact map_zero _

/-- **The traces of the identity and of the flip of the torus differ by `-2`.** -/
theorem tau_closedTrace_lieTorus_sub [ExactPairing lieTorus lieTorus] (ha : IsSpinRoot r a) :
    tau r a (closedTrace lieTorus lieTorus (𝟙 lieTorus)) -
      tau r a (closedTrace lieTorus lieTorus (flips.app lieTorus)) = -2 := by
  have hr : 4 ≤ r := Nat.le_of_dvd ha.pos ha.four_dvd
  have hp3 : 3 ≤ 2 * r := by omega
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [← mul_assoc]
    exact ha.primitive
  obtain ⟨q, hb⟩ := exists_isBentProduct lieTorus.spin
  let : ExactPairing lieTorus lieTorus.reverse := ExtendedSpinBordism.exactPairing hb
  rw [closedTrace_eq lieTorus lieTorus lieTorus.reverse,
    closedTrace_eq lieTorus lieTorus lieTorus.reverse]
  -- the frames
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨p'⟩ := Manifold.FlatTorus.nonempty_frame
  let p₁ := Manifold.FlatTorus.frameField Manifold.FlatTorus.isConstantOrientation_orientation p'
    (Manifold.FlatTorus.proj 0)
  let p : Manifold.OrientedFrameBundle torusSurface.reverse.orientation :=
    Manifold.OrientedFrameBundle.negSingle (o := torusSurface.orientation)
      (o' := torusSurface.reverse.orientation) (fun _ => rfl)
      (Fin.cast finrank_euclideanSpace_fin.symm 0) p₁
  have hp : (reverseFrame torusSurface p).1.1 = Manifold.FlatTorus.proj 0 := rfl
  obtain ⟨w, F, hw, hFw, hF⟩ := Canon.ThreeTorus.exists_loopField (Real.log (deriv β 0))
    (reverseFrame torusSurface p)
  have hX : ∀ x, x ∈ noLink.imageᶜ := by
    rintro x ⟨u, hu, -⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hu
    exact i.elim0
  -- the two loops
  obtain ⟨q', W', h₀, h₁, hW', hflip, hturn, htrack, hslice⟩ := hb.exists_flippedCoevaluation
  obtain ⟨W, s, v, hWhom, hWtau, hs, haxes, hv, hθW⟩ :=
    exists_loop_value (r := r) (a := a) ha hβ hp hF hX hb (ExtendedSpinBordism.coevaluation hb)
      (h₀ := (ExtendedSpinBordism.coevaluation hb).restricts_in)
      (h₁ := (ExtendedSpinBordism.coevaluation hb).restricts_out) rfl hb.2
      hb.trackValue_eq_one (hb.1.comap_timeFrame _)
  obtain ⟨Wf, s', v', hWfhom, hWftau, hs', haxes', hv', -⟩ :=
    exists_loop_value (r := r) (a := a) ha hβ hp hF hX hb W' (h₀ := h₀) (h₁ := h₁) hW' hturn
      htrack hslice
  have e : closedTrace lieTorus lieTorus.reverse (𝟙 lieTorus) = W.toHom := by
    rw [hWhom, closedTrace, id_whiskerRight, Category.id_comp]
    rfl
  have e' : closedTrace lieTorus lieTorus.reverse (flips.app lieTorus) = Wf.toHom := by
    rw [hWfhom, hflip, closedTrace, Category.assoc]
    rfl
  rw [e, e', hWtau, hWftau]
  -- the values
  obtain ⟨Φ, hΦ, -⟩ := loopManifold.exists_pairFunctional hp3 hprim
  choose θ hθ using (Canon.exists_bhmv_tqft_proved (2 * r) hp3 a hprim).1
  have hempty : Φ (Canon.SkeinModule.mk loopManifold.orientation ℂ a
      noLink) = ((r - 1 : ℕ) : ℂ) :=
    (hθW (fun V => (hθ V).1) hΦ).symm.trans
      (Canon.SpinTQFT.thetaValue_closedTrace_lieTorus (W := W.toLinked) ha (fun V => (hθ V).1)
        e.symm)
  have h0 : ∀ i, s (closedCurveClass (axisFrames circles F hX i)) = 0 := fun i =>
    (haxes i).trans (by simp)
  have h1' : ∀ i, s' (closedCurveClass (axisFrames circles F hX i)) = if i = 2 then 1 else 0 :=
    fun i => (haxes' i).trans (by rw [Canon.signEquiv_neg_one])
  have key := Canon.ThreeTorus.sub_one_mul_spinValue_sub_of_axes (M := loopManifold) circles ha
    Φ hΦ noLink rfl (fun _ => X) (fun _ => 1) hX hw hFw (s := s) (s' := s') hs hs' h0 h1' hv hv'
  rw [hempty] at key
  have h1 : ((r - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : v - v' = -1 := mul_left_cancel₀ h1 (key.trans (by ring))
  linear_combination 2 * h2

end BordismB.ExtendedSpinSurface

end

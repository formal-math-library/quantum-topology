/-
The gluing of the two pieces of space cut at a depth, and the values of their tangles.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Bridge.Proofs.Bordism.GluedLinks
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Pieces
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPairPairing
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# The two pieces glue to the sphere

The two pieces of a collar cut at a depth glue to the three-sphere, each point going to itself.
So for tangles in the two pieces whose union in space is swept out by bands, the value of the
inner tangle on the outer one is `η κ ^ k` times the bracket in space of the link of the bands,
with one `k` for all tangles and colours.

## Main results

* `GilmerMasbaum.exists_gluing_sphere`: the gluing and its map to the sphere.
* `GilmerMasbaum.exists_testValue_eq_spaceBracket`: the values of the tangles.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation
  SphereThree toSphereThree)
open Canon.StandardPair (sphereShift)
open BordismB (ExtendedSurface ExtendedBordismB)
open Skein.OtherBridge (bandLink)

variable {g : ℕ} {S : ExtendedSurface}
  {c : S.surface.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.surface.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} (hp₀ : p₀ ∉ range c) (w : ℝ)

/-- **The two pieces glue to the sphere**, each point of space going to itself. -/
theorem exists_gluing_sphere :
    ∃ (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
      (j₁ : (outerPiece hc hp₀ w).toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : (innerPiece hc p₀ w).toBordismB.carrier → X.toBordismB.carrier)
      (Ψ : X.toBordismB.toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, 𝓡 3⟯ SphereThree),
      (outerPiece hc hp₀ w).IsGluing (innerPiece hc p₀ w) X j₁ j₂ ∧
      Canon.IsOrientationPreserving X.toBordismB.toOther.orientation
        (Canon.ManifoldOrientation.sphere 3) Ψ ∧
      (∀ z, outerMap hc hp₀ w z ≠ p₀ →
        Ψ (X.toBordismB.toOtherPoint (j₁ z)) = sphereShift p₀ (outerMap hc hp₀ w z)) ∧
      ∀ z, Ψ (X.toBordismB.toOtherPoint (j₂ z)) = sphereShift p₀ (innerMap hc w z) := by
  obtain ⟨Y, j₁, j₂, hg⟩ := BordismB.exists_isGluing (outerPiece hc hp₀ w).toBordismB
    (innerPiece hc p₀ w).toBordismB
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  let X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty :=
    ⟨Y, (outerPiece hc hp₀ w).weight + (innerPiece hc p₀ w).weight -
      β.maslovIndexB ((outerPiece hc hp₀ w).toBordismB.pushLagrangian
          ExtendedSurface.empty.lagrangian) S.lagrangian
        ((innerPiece hc p₀ w).toBordismB.pullLagrangian ExtendedSurface.empty.lagrangian)⟩
  obtain ⟨φ, hφo, -, -, hl, hr⟩ := hg.exists_toOtherDiffeomorph
  have hc' := isBoundaryCollar_depthCollar hc w
  have hp' := notMem_range_depthCollar hp₀ w
  set C := Canon.StandardPair.complement hc' hp' with hC
  set H := Canon.StandardPair.handlebodies (p₀ := p₀) hc' with hH
  let F₁ := BordismB.roundTrip (S := ExtendedSurface.empty.surface) (T := S.surface) C
  let F₂ := BordismB.roundTrip (S := S.surface) (T := ExtendedSurface.empty.surface) H
  have h₁ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), F₁ ((C.gluing H).collar₁ p) =
      ((outerPiece hc hp₀ w).toBordismB.toOther.gluing
        (innerPiece hc p₀ w).toBordismB.toOther).collar₁ p :=
    fun _ => Filter.Eventually.of_forall fun _ => rfl
  have h₂ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), F₂ ((C.gluing H).collar₂ p) =
      ((outerPiece hc hp₀ w).toBordismB.toOther.gluing
        (innerPiece hc p₀ w).toBordismB.toOther).collar₂ p :=
    fun _ => Filter.Eventually.of_forall fun _ => rfl
  let Γ := Canon.Manifold.CollarGluing.congr
    (G := C.gluing H)
    (G' := (outerPiece hc hp₀ w).toBordismB.toOther.gluing
      (innerPiece hc p₀ w).toBordismB.toOther) (φ := F₁) (ψ := F₂) h₁ h₂
  have hΓ : Canon.IsOrientationPreserving (C.compOrientation H)
      ((outerPiece hc hp₀ w).toBordismB.toOther.compOrientation
        (innerPiece hc p₀ w).toBordismB.toOther) Γ :=
    Canon.Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := C.isOrientationPreserving_gluing₁ H) (hc₂ := C.isOrientationReversing_gluing₂ H)
      (hc₁' := (outerPiece hc hp₀ w).toBordismB.toOther.isOrientationPreserving_gluing₁ _)
      (hc₂' := (outerPiece hc hp₀ w).toBordismB.toOther.isOrientationReversing_gluing₂ _)
      h₁ h₂
      (BordismB.isOrientationPreserving_roundTrip (S := ExtendedSurface.empty.surface)
        (T := S.surface) C)
      (BordismB.isOrientationPreserving_roundTrip (S := S.surface)
        (T := ExtendedSurface.empty.surface) H)
  obtain ⟨Ψ₀, hΨ₀, hΨo⟩ := Canon.StandardPair.exists_diffeomorph_sphere hc' hp'
  let Γ' : (C.comp H).carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
      ((outerPiece hc hp₀ w).toBordismB.toOther.comp
        (innerPiece hc p₀ w).toBordismB.toOther).carrier := Γ
  refine ⟨X, j₁, j₂, φ.symm.trans (Γ'.symm.trans Ψ₀), ⟨hg, β, hβ, rfl⟩, ?_, fun z hz => ?_,
    fun z => ?_⟩
  · exact (hΨo.comp (Canon.IsOrientationPreserving.symm_diffeomorph (φ := Γ') hΓ)
      (Ψ₀.mdifferentiable (by simp)) (Γ'.symm.mdifferentiable (by simp))).comp
      (Canon.IsOrientationPreserving.symm_diffeomorph (φ := φ) hφo)
      ((Γ'.symm.trans Ψ₀).mdifferentiable (by simp)) (φ.symm.mdifferentiable (by simp))
  · show Ψ₀ (Γ'.symm (φ.symm (Y.toOtherPoint (j₁ z)))) = _
    refine (congrArg (fun u => Ψ₀ (Γ'.symm u))
      ((congrArg φ.symm (hl z).symm).trans (φ.symm_apply_apply _))).trans ?_
    refine (congrArg Ψ₀ (Γ'.symm_apply_apply ((C.gluing H).inl z))).trans ?_
    rw [hΨ₀]
    show Canon.Tie.farPoint _ = toSphereThree (_ + _ - _)
    rw [add_sub_cancel_right]
    refine (Canon.Tie.toSphereThree_inversion fun h0 => hz ?_).symm
    show Canon.Tie.inversion _ + _ = _
    rw [h0]
    simp [Canon.Tie.inversion]
  · show Ψ₀ (Γ'.symm (φ.symm (Y.toOtherPoint (j₂ z)))) = _
    refine (congrArg (fun u => Ψ₀ (Γ'.symm u))
      ((congrArg φ.symm (hr z).symm).trans (φ.symm_apply_apply _))).trans ?_
    refine (congrArg Ψ₀ (Γ'.symm_apply_apply ((C.gluing H).inr z))).trans ?_
    rw [hΨ₀]
    show toSphereThree _ = toSphereThree (_ + _ - _)
    rw [add_sub_cancel_right]

/-- **The values of the two pieces.**  With one `k` for all colours and tangles, the value of a
test of the inner piece on a filling of the outer piece whose tangles make up in space the bands
`B` is `η κ ^ k` times the bracket of the link of `B`. -/
theorem exists_testValue_eq_spaceBracket [Nonempty S.surface.carrier] {p : ℕ} (hp : 3 ≤ p)
    {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ k : ℤ, ∀ (P : WRT.BandedPoints S) (K L : Set (EuclideanSpace ℝ (Fin 3)))
      (_ : K ⊆ collarCore c w) (_ : L ⊆ (openCore c w)ᶜ)
      (hK : P.IsTangle (innerPiece hc p₀ w).toBordismB.inCollar (innerMap hc w ⁻¹' K))
      (hL : P.IsTangle (outerPiece hc hp₀ w).toBordismB.outCollar (outerMap hc hp₀ w ⁻¹' L))
      {n : ℕ} (B : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (hB : Skein.IsBandFamily (𝓡 3) B) (_ : Skein.bandSet B = L ∪ K),
      WRT.PointFilling.testValue p A
          ⟨⟨ExtendedSurface.empty, inferInstance⟩, innerPiece hc p₀ w, ⟨_, hK⟩⟩
          ⟨⟨ExtendedSurface.empty, inferInstance⟩, outerPiece hc hp₀ w, ⟨_, hL⟩⟩ =
        WRT.eta p A * WRT.kappa p A ^ k *
          Canon.Skein.SpaceBracket.spaceBracket A
            (Canon.SkeinModule.mk (Canon.standardOrientation 3) ℂ A
              (bandLink hB.isBandGerm)) := by
  obtain ⟨X, j₁, j₂, Ψ, hg, hΨo, hΨ₁, hΨ₂⟩ := exists_gluing_sphere hc hp₀ w
  choose θ hθ using fun W => ((Canon.exists_bhmv_tqft_proved _ hp A hA).1 W).exists
  -- the functional of the sphere on links in space
  have : ConnectedSpace Canon.orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  obtain ⟨Φ, hΦ, -⟩ := Canon.orientedSphereThree.exists_pairFunctional hp hA
  have hσl := Canon.StandardPair.isLocalDiffeomorph_sphereShift (p₀ : EuclideanSpace ℝ (Fin 3))
  have hσi := Canon.StandardPair.injective_sphereShift (p₀ : EuclideanSpace ℝ (Fin 3))
  have hσo := Canon.StandardPair.isOrientationPreserving_sphereShift
    (p₀ : EuclideanSpace ℝ (Fin 3))
  let β := Φ.comp (Canon.SkeinModule.map ℂ A hσl.contMDiff hσi hσo)
  set e := Canon.SkeinModule.mk (Canon.standardOrientation 3) ℂ A
    (Canon.FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) with he
  have hβe : β = β e • Canon.Skein.SpaceBracket.spaceBracket A :=
    Canon.SkeinModule.hom_ext fun L => by
      obtain ⟨r, hr⟩ := Canon.BHMVPlanar.spanSpace ℂ A L
      rw [hr, LinearMap.smul_apply, map_smul, map_smul, ← he,
        Canon.Skein.SpaceBracket.spaceBracket_empty]
      simp only [smul_eq_mul, mul_one, mul_comm]
  have hη : β e = WRT.eta p A := by
    obtain ⟨L₀, hL₀, hv⟩ := Canon.orientedSphereThree_isPairValue_empty hp hA
    rw [WRT.eta_eq_so3Eta, hΦ L₀ _ hv, he]
    show Φ (Canon.SkeinModule.map ℂ A hσl.contMDiff hσi hσo _) = _
    rw [Canon.SkeinModule.map_mk]
    refine congrArg Φ (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
      (Canon.FramedLink.isIsotopic_of_support_eq ?_))
    refine Eq.trans ?_ hL₀.symm
    rw [Canon.FramedLink.support_map]
    exact image_eq_empty.2 (iUnion_eq_empty.2 fun i => Fin.elim0 i)
  refine ⟨X.weight, fun P K L hKs hLs hK hL {n} B hB hBs => ?_⟩
  -- the bands in the gluing
  let f : EuclideanSpace ℝ (Fin 3) → X.toBordismB.carrier := fun v =>
    X.toBordismB.toOtherDiffeomorph.symm (Ψ.symm (sphereShift p₀ v))
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ f := fun v =>
    ((hσl v).comp _ _ (Ψ.symm.isLocalDiffeomorph _)).comp _ _
      (X.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
  have hfi : Injective f :=
    X.toBordismB.toOtherDiffeomorph.symm.injective.comp (Ψ.symm.injective.comp hσi)
  have hb : Skein.IsBandFamily (𝓡∂ (2 + 1)) fun i q => f (B i q) := by
    refine hB.comp_of_injOn hf.contMDiff hfi.injOn (fun v _ => ?_) fun v hv => ?_
    · exact ((hf v).mfderivToContinuousLinearEquiv (by simp)).injective
    · obtain ⟨i, s, t, ht, rfl⟩ := hv
      exact ((hf _).isInteriorPoint_iff (by simp)).1 (hB.2.2.2.2 i s t ht)
  let LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier := ⟨_, _, _, hb, rfl⟩
  have hLX : (LX : Set X.toBordismB.carrier) =
      j₁ '' (outerMap hc hp₀ w ⁻¹' L) ∪ j₂ '' (innerMap hc w ⁻¹' K) := by
    have h₁ : ∀ z, outerMap hc hp₀ w z ∈ L → f (outerMap hc hp₀ w z) = j₁ z := fun z hz => by
      show X.toBordismB.toOtherDiffeomorph.symm (Ψ.symm _) = _
      rw [← hΨ₁ z fun h => hLs hz (h ▸ mem_openCore_of_notMem_range hp₀ w), Ψ.symm_apply_apply]
      exact X.toBordismB.toOtherDiffeomorph.symm_apply_apply _
    have h₂ : ∀ z, f (innerMap hc w z) = j₂ z := fun z => by
      show X.toBordismB.toOtherDiffeomorph.symm (Ψ.symm _) = _
      rw [← hΨ₂ z, Ψ.symm_apply_apply]
      exact X.toBordismB.toOtherDiffeomorph.symm_apply_apply _
    show Skein.bandSet (fun i q => f (B i q)) = _
    rw [Skein.bandSet_comp, hBs, image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨r, -, hr⟩ := exists_outerRetraction hc hp₀ w
        have hz : outerMap hc hp₀ w (r v) ∈ L := by rwa [hr v (hLs hv)]
        exact ⟨r v, hz, by rw [← h₁ _ hz, hr v (hLs hv)]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, h₁ z hz⟩
    · ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨z, rfl⟩ := (range_innerMap (p₀ := p₀) hc w).ge (hKs hv)
        exact ⟨z, hv, (h₂ z).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, h₂ z⟩
  obtain ⟨z, hz⟩ := WRT.exists_isExtendedValue p A X LX
  refine (WRT.PointFilling.testValue_eq hp hA
    (t := (⟨⟨ExtendedSurface.empty, inferInstance⟩, innerPiece hc p₀ w, ⟨_, hK⟩⟩ :
      WRT.PointFilling.Test P))
    (F := (⟨⟨ExtendedSurface.empty, inferInstance⟩, outerPiece hc hp₀ w, ⟨_, hL⟩⟩ :
      WRT.PointFilling P))
    ⟨X, LX, j₁, j₂, hg, hLX, hz⟩).trans ?_
  -- the same value in the other part of the library
  set W := (X.toLinkedBands hb).withEmptySource.withEmptyTarget
  have hW : W.IsThetaValue p A z := hz.isThetaValue hp hA rfl X.toBordismB.toOtherDiffeomorph
    ((X.toBordismB.orientation.preserves_toOther_iff
      (BordismB.OverCollarModel.orientation X.toBordismB.carrier X.toBordismB.orientation) _).2
      (Manifold.ModelChange.preserves_equiv _ _ _)) hb rfl (X.support_toLinkedBands hb)
  let Ψ' : W.bordism.carrier ≃ₘ^∞⟮Canon.collarModel 2, 𝓡 3⟯
      Canon.orientedSphereThree.carrier := Ψ
  let L' := (bandLink hB.isBandGerm).map hσl.contMDiff hσi hσo.injective_mfderiv
  have hsupp : tangentMap (Canon.collarModel 2) (𝓡 3) Ψ' '' W.link.support = L'.support := by
    rw [Canon.FramedLink.support_map]
    show tangentMap (Canon.collarModel 2) (𝓡 3) Ψ '' (X.toLinkedBands hb).link.support = _
    rw [X.support_toLinkedBands hb,
      BordismB.support_bandLink_comp hB.isBandGerm hb.isBandGerm
        fun i t => (hf _).mdifferentiableAt (by simp),
      Canon.image_image_tangentMap (fun v _ => (hf _).mdifferentiableAt (by simp))
        (fun v _ => X.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _),
      Canon.image_image_tangentMap
        (fun v _ => (X.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _).comp _
          ((hf _).mdifferentiableAt (by simp)))
        (fun v _ => Ψ.mdifferentiable (by simp) _)]
    refine congrArg (fun F => tangentMap (𝓡 3) (𝓡 3) F '' _) (funext fun v => ?_)
    show Ψ (X.toBordismB.toOtherDiffeomorph (X.toBordismB.toOtherDiffeomorph.symm _)) = _
    rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
  have hval := Canon.LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ hΦ W Ψ' hΨo L' hsupp
  rw [← ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).unique hW (hθ W)] at hval
  rw [hval, WRT.kappa_eq_bhmvKappa, ← hη, show W.weight = X.weight from rfl]
  have h' : β (Canon.SkeinModule.mk (Canon.standardOrientation 3) ℂ A (bandLink hB.isBandGerm)) =
      Φ (Canon.SkeinModule.mk Canon.orientedSphereThree.orientation ℂ A L') :=
    congrArg Φ (Canon.SkeinModule.map_mk ..)
  rw [← h', hβe]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [he, Canon.Skein.SpaceBracket.spaceBracket_empty]
  ring

end GilmerMasbaum

end

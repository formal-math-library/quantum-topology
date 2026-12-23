/-
The vertical fusion of the triangle identity.
-/
import Canon.Lemmas.ConformalNet.Dual.TriangleCorner
import Canon.Lemmas.ConformalNet.Dual.TriangleSector
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorCornerFusion
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable

/-!
# The vertical fusion of the triangle

The first sector of the triangle identity is the vacuum sector of the evaluation tensored with a
corner of the standard space of the algebra of the inner arcs, so fusing it with the second one
cuts out of that the same corner: the vacuum sector of the evaluation with both halves read
through collapses. Followed by the identity sector of the lower collapse this is that of the
upper one.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_triangleVertical`: the two vertical fusions.
-/

open Set VonNeumannAlgebra HilbertTensor
open scoped NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {F₁ : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
  (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard (TensorUnit.unitRight T) (TensorUnit.unitLeft T))

/-- **The two vertical fusions of the triangle.** With a sector `U₁` that is the vacuum sector
tensored with a unit whose space is the corner of `e` in a standard space of the inner algebra,
and with that corner a vacuum copy in the glued folded circles, the composite of `U₁` and `U₂` is
the vacuum sector read through both collapses. -/
theorem exists_triangleVertical (hC : C.IsVacuum) (hT : T.IsConformal) (hD : r.IsDefect)
    (hV : ∃ K : Sector r r, K.IsVacuum)
    (G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C))
    [TopologicalSpace.SeparableSpace G₀.space]
    {M : VonNeumannAlgebra G₀.space} {Gc : BicolouredNet trivial trivial}
    {θ : ∀ I, M.toStarSubalgebra →ₗ[ℂ] (Gc.alg I).Elements}
    {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
    (hθ : ∀ I, IsOrientedHom (M := ⟨G₀.space, M⟩) (I.positive = true) (θ I))
    (hθ' : ∀ I, IsOrientedHom (N := ⟨G₀.space, M⟩) (I.positive = true) (θ' I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hfirst : ∀ x, G₀.ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φG.left standard x)).1)
    (hsecond : ∀ y, G₀.ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φG.right standard y)).1)
    (hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
      Set.range fun y => (θ' _ (φG.right standard y)).1))
    {Q : BicolouredNet T trivial}
    (tpQ : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r Gc
        Q)
    (b : BicolouredNet.Fusion F₁ r Q)
    (hb₁ : ∀ z x, tp.iso standard.leftPart z = leftFactor _ x →
      tpQ.iso standard (b.left standard z) =
        leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hb₂ : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
      tpQ.iso standard (b.left standard z) = rightFactor _ (φG.left standard y))
    (hb₃ : ∀ y, tpQ.iso standard (b.right standard y) = rightFactor _ (φG.right standard y))
    {U₂ : Sector Q (r.padded unitGap 0)}
    (hU₂ : Sector.HasFusedHalves b (BicolouredNet.leftUnitFusion hT hD hV)
      (counitSector hr hs tp hA C hu) (hr.vacuumSector hA C) U₂)
    {η : Sector (BicolouredNet.identity trivial) Gc}
    {tpX : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r
      (BicolouredNet.identity trivial) (r.padded 0 unitGap)}
    (htpX : ∀ I x, tpX.iso I (r.map (I.blackPadIncl unitGap) x) = leftFactor _ x)
    {U₁ : Sector (r.padded 0 unitGap) Q}
    {U : U₁.space ≃ₗᵢ[ℂ] HilbertTensor (hr.vacuumSector hA C).space η.space}
    (hU₁ : Sector.IsTensor tpX tpQ (hr.vacuumSector hA C) η U₁ U)
    {c c' : ℝ → ℝ} (hc : IsPadCollapse unitGap 0 c)
    (hc' : IsPadCollapse 0 unitGap c') (hid' : ∀ x, x ≤ 0 → c' x = x)
    {e : M.toStarSubalgebra} (he : e * e = e) (Sₘ : StandardForm M)
    (W₀ : η.space →ₗᵢ[ℂ] Sₘ.space) (hW₀ : ∀ v, Sₘ.rep e v = v ↔ v ∈ Set.range W₀)
    (hW₀r : ∀ m w, W₀ ((η.toBimodule.right (θ standard m)).unop w) =
      (Sₘ.right m).unop (W₀ w))
    (Jc : C.space →ₗᵢ[ℂ] G₀.space)
    (hJc : ∀ v, (e.1 : G₀.space →L[ℂ] G₀.space) v = v ↔ v ∈ Set.range Jc)
    (hW₁ : ∀ g : Interval.Emb outerArc upperHalf, (∀ t, (g t : ℝ) = 3 * ((t : ℝ) - 2)) →
      ∀ y (S : G₀.space →L[ℂ] G₀.space),
        G₀.ActsOnFirst (C.act outerArc outerArc_length y) S →
          ∀ v, S (Jc v) = Jc (C.act upperHalf upperHalf_length (A.map g y) v))
    (hW₂ : ∀ g : Interval.Emb outerArc lowerHalf, (∀ t, (g t : ℝ) = 3 * (t : ℝ) - 4) →
      ∀ y (S : G₀.space →L[ℂ] G₀.space),
        G₀.ActsOnSecond (C.act outerArc outerArc_length y) S →
          ∀ v, S (Jc v) = Jc (C.act lowerHalf lowerHalf_length (A.map g y) v)) :
    ∃ (V : Sector (r.padded 0 unitGap) (r.padded unitGap 0))
      (S : StandardForm (r.alg standard).alg)
      (α : NormalStarAlgHom ((r.padded 0 unitGap).alg standard).alg (r.alg standard).alg)
      (β : NormalStarAlgHom ((r.padded unitGap 0).alg standard).alg (r.alg standard).alg),
      Sector.IsVerticalFusion U₁ U₂ V ∧
      Sector.IsVerticalFusion V ((hr.vacuumSector hA C).collapsed hc)
        ((hr.vacuumSector hA C).collapsed hc') ∧
      Function.Bijective α.toStarAlgHom ∧ Function.Bijective β.toStarAlgHom ∧
      ((hr.vacuumSector hA C).collapsed hc').toBimodule.IsTwistedStandard S α
        (NormalStarAlgHom.id _) ∧
      ((hr.vacuumSector hA C).collapsed hc).toBimodule.IsTwistedStandard S β
        (NormalStarAlgHom.id _) := by
  let H := hr.vacuumSector hA C
  have hH : H.IsVacuum := hr.isVacuum_vacuumSector hA C hC
  obtain ⟨V, U', S, α, β, hVl, hVr, hα, hβ, hTc', hTc, hVf⟩ :=
    Sector.exists_collapsed_both hH hc' hc
  obtain ⟨J, hJfix, hJup, hJlow⟩ := exists_triangleCorner hr hs tp hA C hu hT hD hV G₀ φG hθ h₁ h₂
    hfirst hsecond hgen tpQ b hb₁ hb₂ hb₃ hU₂ hc e Jc hJc hW₁ hW₂
  refine ⟨V, S, α, β, ?_, hVf, hα, hβ, hTc', hTc⟩
  -- the standard space of the middle algebra
  obtain ⟨S₁, u₀, hul, hur⟩ := hH
  let θh' : NormalStarAlgHom (Gc.alg standard).alg M := (hθ' standard).toNormalStarAlgHom rfl
  have hθb : Function.Bijective θh'.toStarAlgHom :=
    Function.bijective_iff_has_inverse.2 ⟨θ standard, h₂ standard, h₁ standard⟩
  obtain ⟨Φ, hΦb, hΦl, hΦr⟩ := (NormalStarAlgHom.id (r.alg standard).alg).exists_bijective_tensor
    Function.bijective_id θh' hθb
  let e' : NormalStarAlgHom (Q.alg standard).alg (spatialTensor (r.alg standard).alg M) :=
    Φ.comp (tpQ.iso standard)
  have he' : Function.Bijective e'.toStarAlgHom := hΦb.comp (tpQ.bijective standard)
  obtain ⟨ι, hι, hι'⟩ := e'.exists_inverse he'
  have hforth : ∀ w, e' (ι w) = w := fun w => congrArg (fun f => f w) hι'
  let j₁ : NormalStarAlgHom (r.alg standard).alg (Q.alg standard).alg :=
    ι.comp (leftFactorHom (r.alg standard).alg M)
  let j₂ : NormalStarAlgHom M (Q.alg standard).alg :=
    ι.comp (rightFactorHom (r.alg standard).alg M)
  have hj₁ : ∀ x, tpQ.iso standard (j₁ x) = leftFactor _ x := fun x =>
    hΦb.1 ((hforth (leftFactor M x)).trans (hΦl x).symm)
  have hj₂ : ∀ m, tpQ.iso standard (j₂ m) = rightFactor _ (θ standard m) := fun m =>
    hΦb.1 ((hforth (rightFactor (r.alg standard).alg m)).trans
      ((hΦr (θ standard m)).trans (congrArg (rightFactor _) (h₁ standard m))).symm)
  have := hA.separable standard.mirrorWhite.oriented
  obtain ⟨P, k, hk₁, hk₂, hk₁', hk₂'⟩ := S₁.exists_tensor_of_bijective Sₘ (hr.fold standard)
    (hr.fold_bijective standard) (NormalStarAlgHom.id M) Function.bijective_id
  let SQ : StandardForm (Q.alg standard).alg := P.pullback e' he'
  have hQ : (Q.alg standard).alg ≤
      generated ((Set.range fun x => (j₁ x).1) ∪ Set.range fun y => (j₂ y).1) := by
    intro z hz
    have h : (ι (e' ⟨z, hz⟩)).1 ∈
        generated ((Set.range fun x => (j₁ x).1) ∪ Set.range fun y => (j₂ y).1) :=
      IsNormalMap.apply_mem_of_generators (M := spatialTensor (r.alg standard).alg M) le_rfl
        ι.rep ι.isNormalMap_rep _ (by
          rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact ⟨leftFactor M ⟨x, hx⟩, rfl, subset_generated _ (Or.inl ⟨⟨x, hx⟩, rfl⟩)⟩
          · exact ⟨rightFactor _ ⟨y, hy⟩, rfl, subset_generated _ (Or.inr ⟨⟨y, hy⟩, rfl⟩)⟩)
        (e' ⟨z, hz⟩)
    rwa [show ι (e' ⟨z, hz⟩) = (⟨z, hz⟩ : (Q.alg standard).Elements) from
      congrArg (fun f => f ⟨z, hz⟩) hι] at h
  -- the first sector
  obtain ⟨m₀, hml, hmr⟩ := exists_tensorCongr u₀.symm (LinearIsometryEquiv.refl ℂ η.space)
  let X₀ : U₁.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space η.space := U.trans m₀
  have hul' : ∀ x v, u₀.symm (H.toBimodule.left x v) = S₁.rep x (u₀.symm v) := fun x v =>
    u₀.injective (by rw [u₀.apply_symm_apply]; exact ((hul x (u₀.symm v)).trans
      (congrArg (H.toBimodule.left x) (u₀.apply_symm_apply v))).symm)
  have hur' : ∀ x v, u₀.symm ((H.toBimodule.right x).unop v) =
      (S₁.right x).unop (u₀.symm v) := fun x v =>
    u₀.injective (by rw [u₀.apply_symm_apply]; exact ((hur x (u₀.symm v)).trans
      (congrArg (H.toBimodule.right x).unop (u₀.apply_symm_apply v))).symm)
  -- the corner as an isometry of the composite sector
  let J' : V.space →ₗᵢ[ℂ] U₂.space := J.comp U'.symm.toLinearIsometry
  have hJ' : ∀ v, J' (U' v) = J v := fun v => congrArg J (U'.symm_apply_apply v)
  refine (RelativeTensorProduct.exists_of_tensorCorner (X := U₁.toBimodule)
    (Y := U₂.toBimodule) (Z := V.toBimodule) SQ (S₁ := S₁) (S₂ := Sₘ) j₁ j₂ hQ k
    (fun x v => (congrArg (fun w => k (P.rep w v)) (hforth _)).trans (hk₁ x v))
    (fun x v => (congrArg (fun w => k ((P.right w).unop v)) (hforth _)).trans (hk₁' x v))
    (fun y v => (congrArg (fun w => k (P.rep w v)) (hforth _)).trans (hk₂ y v))
    (fun y v => (congrArg (fun w => k ((P.right w).unop v)) (hforth _)).trans (hk₂' y v))
    he W₀ hW₀ (fun m => (η.toBimodule.right (θ standard m)).unop) hW₀r X₀
    (fun x v => (congrArg m₀ (hU₁.right_leftFactor (hj₁ x) v)).trans
      (hml _ _ (hur' x) (U v)))
    (fun y v => (congrArg m₀ (hU₁.right_rightFactor (hj₂ y) v)).trans
      (hmr _ _ (fun _ => rfl) (U v)))
    (fun m => r.map hc'.standardEmb m) (fun m v => ?_) J' ?_ (fun z w => ?_)
    (fun m w => ?_)).elim fun R hR => ⟨SQ, R, ?_⟩
  · obtain ⟨x, rfl⟩ := hr.surjective_map_blackPadIncl standard unitGap m
    have hx : r.map hc'.standardEmb (r.map (standard.blackPadIncl unitGap) x) = x := by
      rw [← r.map_comp, hr.map_congr (g := BiInterval.Emb.id standard)
        (fun u hu => hid' _ hu)]
      exact r.map_id _ _
    refine (congrArg m₀ (hU₁.left_leftFactor (htpX standard x) v)).trans ?_
    rw [hx]
    exact hml _ _ (hul' x) (U v)
  · intro v
    refine (hJfix _ (hj₂ e) v).trans ⟨fun ⟨w, hw⟩ => ⟨U' w, (hJ' w).trans hw⟩, fun ⟨w, hw⟩ => ?_⟩
    exact ⟨U'.symm w, hw⟩
  · obtain ⟨v, rfl⟩ : ∃ v, U' v = w := ⟨U'.symm w, U'.apply_symm_apply w⟩
    refine (congrArg J' (hVr z v).symm).trans ((hJ' _).trans
      (Eq.trans ?_ (congrArg (U₂.toBimodule.right z).unop (hJ' v)).symm))
    let cr : BiInterval.Emb (standard.reverse.pad unitGap 0) standard.reverse :=
      ⟨⟨hc.standardEmb.toFun, hc.standardEmb.exists_extension⟩, hc.standardEmb.eq_self_near⟩
    have hflip : ∀ u, ((standard.flip.pad unitGap 0).toFun u : ℝ) = u := fun u => by
      show ite _ (BiInterval.unpad unitGap 0 u - _)
        (ite _ _ (BiInterval.unpad unitGap 0 u + _)) = _
      unfold BiInterval.unpad
      split_ifs <;> simp
    refine Eq.trans ?_
      (hJlow cr (fun _ => rfl) ((r.padded unitGap 0).map standard.flip z) v).symm
    refine congrArg (fun X : C.space →L[ℂ] C.space => J (X v))
      (congrArg (H.lower standard.reverse isLower_standard_reverse) ?_)
    exact ((r.map_comp standard.flip hc.standardEmb z).symm.trans
      (congrArg (fun g => r.map g z) (BiInterval.Emb.ext
        (y := cr.comp (standard.flip.pad unitGap 0)) (funext fun u =>
          Subtype.ext (congrArg c (hflip u).symm))))).trans
        (r.map_comp cr (standard.flip.pad unitGap 0) z)
  · obtain ⟨v, rfl⟩ : ∃ v, U' v = w := ⟨U'.symm w, U'.apply_symm_apply w⟩
    refine (congrArg J' (hVl m v).symm).trans ((hJ' _).trans
      (Eq.trans ?_ (congrArg (U₂.toBimodule.left (j₁ (r.map hc'.standardEmb m))) (hJ' v)).symm))
    exact (hJup _ _ (hj₁ _) v).symm
  · rw [hR]
    exact ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

end Net.IsEvaluation

end ConformalNet

/-
A horizontal fusion of two vacuum sectors is a vacuum sector.
-/
import Canon.Lemmas.ConformalNet.Dual.Turned
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalRealisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.FusionStandard
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace

/-!
# Horizontal fusions of vacuum sectors

Over a finite conformal middle net every horizontal fusion of two vacuum sectors is a vacuum
sector of the fused defect: the standard form carried by the fusion has the same two actions.

## Main results

* `FieldTheoryResults.ConformalNets.isVacuum_of_isHorizontalFusion`: the statement.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isUpper_leftPart isUpper_rightPart
  isLower_standard_reverse isLower_leftPart isLower_rightPart IsLeftContinuation
  IsRightContinuation)

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  {H : Sector D D} {K : Sector E E}

/-- A unitary from a standard form of the fused defect that respects the four actions of the parts
is a unitary of bimodules. -/
theorem isBimoduleUnitary_of_parts (φ : BicolouredNet.Fusion D E F) {L : Sector F F}
    (G : Sector.Gluing H K) {U : G.space ≃ₗᵢ[ℂ] L.space}
    (hU : IsRealisedBy φ φ G L U) (T : StandardForm (F.alg standard).alg)
    (W : T.space ≃ₗᵢ[ℂ] G.space)
    (h₁ : ∀ x, G.ActsOnFirst (H.upper _ isUpper_leftPart x)
      ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L T.rep (φ.left standard x) ∘L
        (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space)))
    (h₂ : ∀ y, G.ActsOnSecond (K.upper _ isUpper_rightPart y)
      ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L T.rep (φ.right standard y) ∘L
        (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space)))
    (h₃ : ∀ x, G.ActsOnFirst (H.lower _ isLower_leftPart (D.map standard.leftPart.flip x))
      ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L
        (T.right (φ.left standard x)).unop ∘L
          (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space)))
    (h₄ : ∀ y, G.ActsOnSecond (K.lower _ isLower_rightPart (E.map standard.rightPart.flip y))
      ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L
        (T.right (φ.right standard y)).unop ∘L
          (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space))) :
    IsBimoduleUnitary T.toBimodule L.toBimodule (W.trans U) := by
  let X : T.space ≃ₗᵢ[ℂ] L.space := W.trans U
  let Xc : T.space →L[ℂ] L.space := X.toContinuousLinearEquiv
  obtain ⟨u₁, u₂, u₃, u₄⟩ := hU
  have first : ∀ (a : H.space →L[ℂ] H.space) (s : T.space →L[ℂ] T.space)
      (t : L.space →L[ℂ] L.space),
      (∀ y, a ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L a) →
      G.ActsOnFirst a ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L s ∘L
        (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space)) →
      G.ActsOnFirst a ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L t ∘L
        (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      Xc ∘L s = t ∘L Xc := fun a s t ha hs ht => by
    have key : ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L s ∘L
        (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space)) =
        ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L t ∘L
        (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) :=
      G.product.ext_tmul fun ξ k =>
        (hs ξ ⟨_, comp_mem_boundedVectors G ha ξ⟩ k rfl).trans
          (ht ξ ⟨_, comp_mem_boundedVectors G ha ξ⟩ k rfl).symm
    refine ContinuousLinearMap.ext fun v => ?_
    have e := congrArg U (DFunLike.congr_fun key (W v))
    show U (W (s v)) = t (U (W v))
    refine Eq.trans ?_ (e.trans (U.apply_symm_apply _))
    show U (W (s v)) = U (W (s (W.symm (W v))))
    rw [W.symm_apply_apply]
  have second : ∀ (b : K.space →L[ℂ] K.space) (s : T.space →L[ℂ] T.space)
      (t : L.space →L[ℂ] L.space),
      G.ActsOnSecond b ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L s ∘L
        (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space)) →
      G.ActsOnSecond b ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L t ∘L
        (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      Xc ∘L s = t ∘L Xc := fun b s t hs ht => by
    have key : ((W.toContinuousLinearEquiv : T.space →L[ℂ] G.space) ∘L s ∘L
        (W.symm.toContinuousLinearEquiv : G.space →L[ℂ] T.space)) =
        ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L t ∘L
        (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) :=
      G.product.ext_tmul fun ξ k => (hs ξ k).trans (ht ξ k).symm
    refine ContinuousLinearMap.ext fun v => ?_
    have e := congrArg U (DFunLike.congr_fun key (W v))
    show U (W (s v)) = t (U (W v))
    refine Eq.trans ?_ (e.trans (U.apply_symm_apply _))
    show U (W (s v)) = U (W (s (W.symm (W v))))
    rw [W.symm_apply_apply]
  have hu : ∀ z, Xc ∘L T.rep z = L.upper _ isUpper_standard z ∘L Xc :=
    Sector.comp_eq_of_generated (f₁ := φ.left standard)
      (f₂ := φ.right standard) T.rep_normal
      (L.upper_normal _ _) (fun x => map_star (φ.left standard).toStarAlgHom x)
      (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard) Xc
      (fun x => first _ _ _ (upper_leftPart_comp_right H isUpper_standard x) (h₁ x) (u₁ x))
      fun y => second _ _ _ (h₂ y) (u₂ y)
  let π : (F.alg standard.reverse).Elements →⋆ₐ[ℂ] (T.space →L[ℂ] T.space) :=
    transposedHom T.J_J T.rep (F.map standard.reverse.flip) (F.map_oriented _)
      (BiInterval.not_isPreserving_flip _)
  have hπ : ∀ z, π z = (T.right (F.map standard.reverse.flip z)).unop := fun z =>
    ContinuousLinearMap.ext fun v =>
      (congrArg (fun w : T.space →L[ℂ] T.space => T.J (w (T.J v))) (map_star T.rep _).symm).trans
        (T.right_apply _ v).symm
  have hcl : IsLeftContinuation standard.reverse.flip
      (standard.reverse.leftPart.flip : BiInterval.Emb standard.reverse.leftPart
        standard.leftPart) := fun x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  have hcr : IsRightContinuation standard.reverse.flip
      (standard.reverse.rightPart.flip : BiInterval.Emb standard.reverse.rightPart
        standard.rightPart) := fun x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  have hl : ∀ z, Xc ∘L π z = L.lower _ isLower_standard_reverse z ∘L Xc :=
    Sector.comp_eq_of_generated
      (f₁ := φ.left standard.reverse)
      (f₂ := φ.right standard.reverse)
      (isNormalMap_transposedHom T.J_J T.rep _ _ _ T.rep_normal) (L.lower_normal _ _)
      (fun x => map_star (φ.left standard.reverse).toStarAlgHom x)
      (fun y => map_star (φ.right standard.reverse).toStarAlgHom y)
      (φ.generate standard.reverse) Xc
      (fun x => first _ _ _ (lower_leftPart_comp_right H x) (fun ξ ξ' k hξ =>
        (congrArg (fun p : T.space →L[ℂ] T.space => W (p (W.symm (G.product.tmul ξ k))))
          ((hπ _).trans (congrArg (fun w => (T.right w).unop)
            (φ.left_natural _ _ hcl x).symm))).trans
          (h₃ (D.map standard.reverse.leftPart.flip x) ξ ξ' k (hξ.trans
            (congrArg (fun w => H.lower _ isLower_leftPart w ∘L ξ.1)
              (map_flipBack_flip (D := D) (I := standard.reverse.leftPart) x).symm)))) (u₃ x))
      fun y => second _ _ _ (fun ξ k =>
        (congrArg (fun p : T.space →L[ℂ] T.space => W (p (W.symm (G.product.tmul ξ k))))
          ((hπ _).trans (congrArg (fun w => (T.right w).unop)
            (φ.right_natural _ _ hcr y).symm))).trans
          ((h₄ (E.map standard.reverse.rightPart.flip y) ξ k).trans
            (congrArg (fun w => G.product.tmul ξ (K.lower _ isLower_rightPart w k))
              (map_flipBack_flip (D := E) (I := standard.reverse.rightPart) y)))) (u₄ y)
  refine ⟨fun x v => DFunLike.congr_fun (hu x) v, fun y v => ?_⟩
  have e := DFunLike.congr_fun (hl (F.map standard.flip y)) v
  rw [hπ] at e
  refine Eq.trans ?_ e
  show X ((T.right y).unop v) = X _
  refine congrArg (fun w => X ((T.right w).unop v)) ?_
  exact (map_flipBack_flip (D := F) (I := standard) y).symm

/-- **A horizontal fusion of two vacuum sectors is a vacuum sector.** -/
theorem isVacuum_of_isHorizontalFusion (φ : BicolouredNet.Fusion D E F) (hB : B.IsConformal)
    (hfin : B.IsFinite) (hD : D.IsDefect) (hE : E.IsDefect)
    [SeparableSpace (D.alg standard).space] [SeparableSpace (E.alg standard).space]
    (hH : H.IsVacuum) (hK : K.IsVacuum) {L : Sector F F}
    (hL : Sector.IsHorizontalFusion φ φ H K L) : L.IsVacuum := by
  obtain ⟨⟨S, R⟩, U, hU⟩ := hL.hasFusedHalves
  obtain ⟨SD, uH, huH⟩ := id hH
  obtain ⟨SE, uK, huK⟩ := id hK
  have : SeparableSpace SD.toBimodule.space := SD.separableSpace
  have : SeparableSpace SE.toBimodule.space := SE.separableSpace
  have : SeparableSpace H.space := uH.surjective.denseRange.separableSpace uH.continuous
  have : SeparableSpace K.space := uK.surjective.denseRange.separableSpace uK.continuous
  have := hB.separable upperHalf
  obtain ⟨S'⟩ := nonempty_standardForm (B.alg upperHalf).alg
  obtain ⟨V, hV⟩ := hB.exists_vacuum S'
  let Gl : Interval := ⟨-1, 1, by norm_num⟩
  let Gr : Interval := ⟨1, 3, by norm_num⟩
  let Uo : Interval := ⟨0, 2, by norm_num⟩
  have hl : Gl.hi - Gl.lo < 4 := by norm_num [Gl]
  have hr : Gr.hi - Gr.lo < 4 := by norm_num [Gr]
  have hUo : Uo.hi - Uo.lo < 4 := by norm_num [Uo]
  obtain ⟨u, β, ρ, hβ, hρ, hul, hur⟩ := exists_middleCircleUnitary hB hV S hl hr rfl rfl rfl rfl
  obtain ⟨η, hη, hηr⟩ := exists_cyclicSeparating_arc hB hV hUo rfl rfl
  obtain ⟨ζ, hζ, -, -, hW⟩ := exists_cyclicSeparating_vacuum uH huH
  obtain ⟨ζ', hζ', -, -, hW'⟩ := exists_cyclicSeparating_vacuum uK huK
  obtain ⟨T, W, h₁, h₂, h₃, h₄, -⟩ := exists_fusion_standardForm φ hB hfin hV hD hE hH hK hζ hW
    hζ' hW' hUo rfl rfl hη hηr u hl hr rfl rfl rfl rfl β ρ hβ hρ hul hur R
  exact ⟨T, W.trans U, isBimoduleUnitary_of_parts φ ⟨S, R⟩ hU T W h₁ h₂ h₃ h₄⟩

end FieldTheoryResults.ConformalNets

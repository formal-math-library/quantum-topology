/-
The standard form of a fused defect on a fusion of two vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusedFaithful
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalUpper
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.FusionCone
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# A fusion of two vacuum sectors as a standard form of the fused defect

The natural cone of a fusion of two vacuum sectors makes it a standard form of the fused defect on
the upper half, represented through the two factors. The right action of the two parts is then
that of the lower parts of the two factors.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusion_standardForm`: the standard form and its properties.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isUpper_leftPart isUpper_rightPart
  isLower_standard_reverse isLower_leftPart isLower_rightPart IsLeftContinuation
  IsRightContinuation)

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  {H : Sector D D} {K : Sector E E} {V : B.CircleRep}

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The fusion of two vacuum sectors is a standard form of the fused defect.** -/
theorem exists_fusion_standardForm (φ : BicolouredNet.Fusion D E F) (hB : B.IsConformal)
    (hfin : B.IsFinite) (hV : V.IsVacuum) (hD : D.IsDefect) (hE : E.IsDefect)
    (hH : H.IsVacuum) (hK : K.IsVacuum) [SeparableSpace H.space] [SeparableSpace K.space]
    {ζ : H.space} (hζ : IsCyclicSeparating
      (IsNormalMap.range (H.upper _ isUpper_standard) (H.upper_normal _ isUpper_standard)) ζ)
    (hW : ∀ y, hζ.subspace.conjOp (H.upper _ isUpper_standard y) =
      H.lower _ isLower_standard_reverse (D.map standard.flip (star y)))
    {ζ' : K.space} (hζ' : IsCyclicSeparating
      (IsNormalMap.range (K.upper _ isUpper_standard) (K.upper_normal _ isUpper_standard)) ζ')
    (hW' : ∀ y, hζ'.subspace.conjOp (K.upper _ isUpper_standard y) =
      K.lower _ isLower_standard_reverse (E.map standard.flip (star y)))
    {U : Interval} (hU : U.hi - U.lo < 4) (hU₀ : U.lo = 0) (hU₂ : U.hi = 2) {η : V.space}
    (hη : IsCyclicSeparating (V.algebra U hU) η)
    (hηr : ∀ {I J : Interval} (hI : I.hi - I.lo < 4) (hJ : J.hi - J.lo < 4), 0 ≤ I.lo →
      I.hi ≤ 2 → ∀ (k : ℤ) (r : Interval.Emb I J), (∀ t, (r t : ℝ) = 4 * k - t) →
        ∀ x, hη.subspace.conjOp (V.act I hI x) = V.act J hJ (B.map r (star x)))
    {S : StandardForm (B.alg gluingInterval).alg} (u : S.space ≃ₗᵢ[ℂ] V.space)
    {Gl Gr : Interval} (hl : Gl.hi - Gl.lo < 4) (hr : Gr.hi - Gr.lo < 4) (hl₀ : Gl.lo = -1)
    (hl₁ : Gl.hi = 1) (hr₀ : Gr.lo = 1) (hr₁ : Gr.hi = 3)
    (β : Interval.Emb gluingInterval Gl) (ρ : Interval.Emb gluingInterval Gr)
    (hβ : ∀ t, (β t : ℝ) = 3 / 2 * t) (hρ : ∀ t, (ρ t : ℝ) = 2 - 3 / 2 * t)
    (hul : ∀ n v, u (S.rep n v) = V.act Gl hl (B.map β n) (u v))
    (hur : ∀ n v, u ((S.right n).unop v) = V.act Gr hr (B.map ρ n) (u v))
    (R : RelativeTensorProduct S H.firstBimodule K.secondBimodule) :
    ∃ (T : StandardForm (F.alg standard).alg) (W : T.space ≃ₗᵢ[ℂ] R.toBimodule.space),
      (∀ x, (⟨S, R⟩ : Sector.Gluing H K).ActsOnFirst (H.upper _ isUpper_leftPart x)
        ((W.toContinuousLinearEquiv : T.space →L[ℂ] R.toBimodule.space) ∘L
          T.rep (φ.left standard x) ∘L
            (W.symm.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] T.space))) ∧
      (∀ y, (⟨S, R⟩ : Sector.Gluing H K).ActsOnSecond (K.upper _ isUpper_rightPart y)
        ((W.toContinuousLinearEquiv : T.space →L[ℂ] R.toBimodule.space) ∘L
          T.rep (φ.right standard y) ∘L
            (W.symm.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] T.space))) ∧
      (∀ x, (⟨S, R⟩ : Sector.Gluing H K).ActsOnFirst
        (H.lower _ isLower_leftPart (D.map standard.leftPart.flip x))
        ((W.toContinuousLinearEquiv : T.space →L[ℂ] R.toBimodule.space) ∘L
          (T.right (φ.left standard x)).unop ∘L
            (W.symm.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] T.space))) ∧
      (∀ y, (⟨S, R⟩ : Sector.Gluing H K).ActsOnSecond
        (K.lower _ isLower_rightPart (E.map standard.rightPart.flip y))
        ((W.toContinuousLinearEquiv : T.space →L[ℂ] R.toBimodule.space) ∘L
          (T.right (φ.right standard y)).unop ∘L
            (W.symm.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] T.space))) ∧
      (∀ (ξ : S.boundedVectors H.firstBimodule) k,
        IsPositiveMap hη hζ (ξ.1 ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) →
          k ∈ hζ'.naturalCone → W.symm (R.tmul ξ k) ∈ T.cone) ∧
      (∀ ξ : S.boundedVectors H.firstBimodule, ∃ ξ' : S.boundedVectors H.firstBimodule,
        (∀ v, ξ'.1 (u.symm (hη.subspace.J (u v))) = hζ.subspace.J (ξ.1 v)) ∧
          ∀ k, T.J (W.symm (R.tmul ξ k)) = W.symm (R.tmul ξ' (hζ'.subspace.J k))) ∧
      Dense (Submodule.span ℂ {z | ∃ (ξ : S.boundedVectors H.firstBimodule) (k : K.space),
        IsPositiveMap hη hζ (ξ.1 ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) ∧
          k ∈ hζ'.naturalCone ∧ R.tmul ξ k = z} : Set R.toBimodule.space) ∧
      ∀ (ξ : S.boundedVectors H.firstBimodule) (L : K.space →L[ℂ] T.space),
        IsPositiveMap hη hζ (ξ.1 ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) →
          (∀ k, W (L k) = R.tmul ξ k) →
          ∀ {P : Type} [Fintype P] (y : P → (E.alg standard).Elements)
            (z : P → (F.alg standard).Elements), ∀ k ∈ hζ'.naturalCone, ∀ t ∈ T.cone,
              0 ≤ ∑ p, ∑ q, ⟪T.rep (z p) (T.J (T.rep (z q) t)), L (K.upper _ isUpper_standard (y p)
                (hζ'.subspace.J (K.upper _ isUpper_standard (y q) k)))⟫_ℂ := by
  let G : Sector.Gluing H K := ⟨S, R⟩
  obtain ⟨Φ₀, h, hpos, hJ, hdense, hcp⟩ := exists_fusion_cone hB hfin hV hD hE hH hK hζ hW hζ' hW' hU
    hU₀ hU₂ hη hηr u hl hr hl₀ hl₁ hr₀ hr₁ β ρ hβ hρ hul hur R
  obtain ⟨π, hπ, hπ₁, hπ₂⟩ := exists_fused_upper φ G hB hD hE isUpper_standard
  have hinj : Function.Injective π := injective_fused_standard φ hB hH hK G hπ hπ₁ hπ₂
  have hcL : ∀ x y, H.upper _ isUpper_leftPart x ∘L (H.firstBimodule.right y).unop =
      (H.firstBimodule.right y).unop ∘L H.upper _ isUpper_leftPart x :=
    fun x y => upper_leftPart_comp_right H isUpper_standard x y
  have hcR : ∀ x n, K.upper _ isUpper_rightPart x ∘L K.secondBimodule.left n =
      K.secondBimodule.left n ∘L K.upper _ isUpper_rightPart x :=
    fun x n => upper_rightPart_comp_left K isUpper_standard x n
  have hl' : ∀ x, π (φ.left standard x) = R.mapFirst R (H.upper _ isUpper_leftPart x) (hcL x) :=
    fun x => eq_mapFirst_of_actsOnFirst G (hcL x) (hπ₁ x)
  have hr' : ∀ y, π (φ.right standard y) =
      R.mapSecond R (K.upper _ isUpper_rightPart y) (hcR y) :=
    fun y => G.actsOnSecond_unique (hπ₂ y) fun ξ η => R.mapSecond_tmul R _ _ ξ η
  have hrange : ∀ z, π z ∈ generated (upperGenerators G) := by
    refine IsNormalMap.apply_mem_of_generators ((φ.generate standard).2 (subset_generated _)) π hπ
      _ ?_
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨φ.left standard x, rfl, hl' x ▸ subset_generated _ (Or.inl ⟨x, hcL x, rfl⟩)⟩
    · exact ⟨φ.right standard y, rfl, hr' y ▸ subset_generated _ (Or.inr ⟨y, hcR y, rfl⟩)⟩
  let ρ₀ : NormalStarAlgHom (F.alg standard).alg (generated (upperGenerators G)) :=
    NormalStarAlgHom.ofRep π hπ hrange
  have hbij : Function.Bijective ρ₀ := by
    refine ⟨fun a b e => hinj (congrArg Subtype.val e), fun z => ?_⟩
    obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (show (z : G.space →L[ℂ] G.space) ∈
        IsNormalMap.range π hπ from generated_le (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact IsNormalMap.mem_range.2 ⟨φ.left standard x, hl' x⟩
      · exact IsNormalMap.mem_range.2 ⟨φ.right standard y, hr' y⟩) z.2)
    exact ⟨x, Subtype.ext hx⟩
  let T : StandardForm (F.alg standard).alg := h.standardForm.pullback ρ₀ hbij
  let W : T.space ≃ₗᵢ[ℂ] R.toBimodule.space := LinearIsometryEquiv.refl ℂ R.toBimodule.space
  -- the conjugated operators of the two factors
  have hfirst : ∀ x (ξ ξ' : S.boundedVectors H.firstBimodule) (k : K.space),
      ξ'.1 = H.lower _ isLower_leftPart (D.map standard.leftPart.flip x) ∘L ξ.1 →
      h.subspace.J (π (star (φ.left standard x)) (h.subspace.J (R.tmul ξ k))) =
        R.tmul ξ' k := fun x ξ ξ' k hξ' => by
    obtain ⟨ξ₁, hξ₁, hJ₁⟩ := hJ ξ
    rw [show star (φ.left standard x) = φ.left standard (star x) from
      (map_star (φ.left standard).toStarAlgHom x).symm, hl']
    refine (congrArg (fun w => h.subspace.J (R.mapFirst R _ (hcL (star x)) w)) (hJ₁ k)).trans ?_
    refine (congrArg h.subspace.J (R.mapFirst_tmul R _ _ ξ₁ _)).trans ?_
    obtain ⟨ξ₂, hξ₂, hJ₂⟩ := hJ (S.boundedVectorsComp (H.upper _ isUpper_leftPart (star x))
      (hcL (star x)) ξ₁)
    refine (hJ₂ _).trans (congrArg₂ R.tmul (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
      (hζ'.subspace.J_J k))
    have e := hξ₂ (u.symm (hη.subspace.J (u v)))
    rw [u.apply_symm_apply, StandardSubspace.J_J, u.symm_apply_apply] at e
    rw [hξ']
    refine e.trans ?_
    show hζ.subspace.J (H.upper _ isUpper_leftPart (star x) (ξ₁.1 _)) =
      H.lower _ isLower_leftPart (D.map standard.leftPart.flip x) (ξ.1 v)
    refine (congrArg (fun w => hζ.subspace.J (H.upper _ isUpper_leftPart (star x) w))
      (hξ₁ v)).trans ((StandardSubspace.conjOp_apply _ _ _).symm.trans ?_)
    rw [conjOp_upper hW isUpper_leftPart isLower_leftPart le_rfl
      (show (1 / 3 : ℝ) ≤ 1 by norm_num) le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
      standard.leftPart.flip (fun _ => rfl), star_star]
    rfl
  have hsecond : ∀ y (ξ : S.boundedVectors H.firstBimodule) (k : K.space),
      h.subspace.J (π (star (φ.right standard y)) (h.subspace.J (R.tmul ξ k))) =
        R.tmul ξ (K.lower _ isLower_rightPart (E.map standard.rightPart.flip y) k) :=
      fun y ξ k => by
    obtain ⟨ξ₁, hξ₁, hJ₁⟩ := hJ ξ
    rw [show star (φ.right standard y) = φ.right standard (star y) from
      (map_star (φ.right standard).toStarAlgHom y).symm, hr']
    refine (congrArg (fun w => h.subspace.J (R.mapSecond R _ (hcR (star y)) w)) (hJ₁ k)).trans ?_
    refine (congrArg h.subspace.J (R.mapSecond_tmul R _ _ ξ₁ _)).trans ?_
    obtain ⟨ξ₂, hξ₂, hJ₂⟩ := hJ ξ₁
    refine (hJ₂ _).trans (congrArg₂ R.tmul (Subtype.ext (ContinuousLinearMap.ext fun v => ?_)) ?_)
    · have e := hξ₂ (u.symm (hη.subspace.J (u v)))
      rw [u.apply_symm_apply, StandardSubspace.J_J, u.symm_apply_apply] at e
      exact e.trans ((congrArg hζ.subspace.J (hξ₁ v)).trans (StandardSubspace.J_J _ _))
    · refine (StandardSubspace.conjOp_apply hζ'.subspace _ (k : K.space)).symm.trans ?_
      rw [conjOp_upper hW' isUpper_rightPart isLower_rightPart
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
        standard.rightPart.flip (fun _ => rfl), star_star]
      rfl
  refine ⟨T, W, fun x => ?_, fun y => ?_, fun x ξ ξ' k hξ' => ?_, fun y ξ k => ?_, hpos,
    fun ξ => hJ ξ, hdense, fun ξ L hξ hL P _ y z k hk t ht => ?_⟩
  · exact hπ₁ x
  · exact hπ₂ y
  · refine Eq.trans ?_ (hfirst x ξ ξ' k hξ')
    refine (T.right_apply _ _).trans ?_
    rfl
  · refine Eq.trans ?_ (hsecond y ξ k)
    refine (T.right_apply _ _).trans ?_
    rfl
  · have hL' : IsPositiveMap hζ' h L := hcp ξ L @hξ hL
    exact IsPositiveMap.nonneg @hL' (fun p => IsNormalMap.mem_range.2 ⟨y p, rfl⟩)
      (fun p => hrange (z p)) hk ht

end FieldTheoryResults.ConformalNets

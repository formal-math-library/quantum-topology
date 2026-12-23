/-
Slices as maps of sectors that commute with the continued upper halves.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Associator
import Canon.Lemmas.VonNeumann.AdjunctionTransport

/-!
# Slices between vertical fusions

A slice commutes with the upper half continued over the gluing interval when its map does, so it
can itself be fused into a further vertical fusion. There, behind the associator, it is the slice
of the composite of three by the same map.

## Main results

* `FieldTheoryResults.ConformalNets.IsSlice.comp_toBlackEnd`,
  `FieldTheoryResults.ConformalNets.IsSlice.comp_toWhiteEnd`: slices commute with the continued halves.
* `FieldTheoryResults.ConformalNets.exists_fusedSecond`: a map of second factors between vertical fusions.
* `FieldTheoryResults.ConformalNets.IsSlice.comp_associator`: the slice behind an associator.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet Set

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D E G N : BicolouredNet A B}

/-- A map that commutes with the upper half and the gluing interval on the black side commutes
with the continued upper half. -/
theorem comp_toBlackEnd {H : Sector D E} {K : Sector D G} {T : H.space →L[ℂ] K.space}
    (hD : D.IsDefect)
    (hu : ∀ x, T ∘L H.upper _ isUpper_standard x = K.upper _ isUpper_standard x ∘L T)
    (hb : ∀ z, T ∘L H.black _ isBlack_gluingBlack z = K.black _ isBlack_gluingBlack z ∘L T)
    (z : (D.alg (toBlackEnd standard)).Elements) :
    T ∘L H.upper _ isUpper_toBlackEnd_standard z =
      K.upper _ isUpper_toBlackEnd_standard z ∘L T := by
  let P : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hP : P.IsBlack := ⟨show (0 : ℝ) < 1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  have h₁ : gluingBlack.lo ≤ P.lo := by norm_num [P, gluingBlack]
  have h₂ : P.hi ≤ gluingBlack.hi := le_refl _
  have hI : standard.hi ≤ (toBlackEnd standard).hi := by norm_num [standard, toBlackEnd]
  refine Sector.comp_eq_of_generated (H.upper_normal _ _) (K.upper_normal _ _)
    (D.map_oriented _).map_star (D.black_oriented _).map_star (hD.additivity_black
      (BiInterval.Emb.incl (I := standard) (J := toBlackEnd standard) (le_refl _) hI)
      (BiInterval.BlackEmb.incl (J := P) (I := toBlackEnd standard) hP.1 (le_refl _)) ?_) T
    (fun w => ?_) (fun w => ?_) z
  · refine Eq.trans (congrArg₂ (· ∪ ·)
      (Interval.Emb.range_incl (I := standard.toInterval) (J := (toBlackEnd standard).toInterval)
        (le_refl _) hI)
      (Interval.Emb.range_incl (I := P) (J := (toBlackEnd standard).toInterval)
        (show (-1 : ℝ) ≤ 1 by norm_num) (le_refl _))) ?_
    exact Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 5 / 3 by norm_num)
  · exact (congrArg (fun a => T ∘L a) (H.upper_incl isUpper_standard _ _ _ w)).trans <|
      (hu w).trans (congrArg (fun a => a ∘L T) (K.upper_incl isUpper_standard _ _ _ w).symm)
  · exact (congrArg (fun a => T ∘L a) ((H.upper_black hP _ _ w).trans
        (H.black_incl hP isBlack_gluingBlack h₁ h₂ w).symm)).trans <| (hb _).trans
      (congrArg (fun a => a ∘L T) ((K.upper_black hP _ _ w).trans
        (K.black_incl hP isBlack_gluingBlack h₁ h₂ w).symm).symm)

/-- A map that commutes with the upper half and the gluing interval on the white side commutes
with the continued upper half. -/
theorem comp_toWhiteEnd {H : Sector D E} {K : Sector D G} {T : H.space →L[ℂ] K.space}
    (hD : D.IsDefect)
    (hu : ∀ x, T ∘L H.upper _ isUpper_standard x = K.upper _ isUpper_standard x ∘L T)
    (hw : ∀ z, T ∘L H.white _ isWhite_gluingWhite z = K.white _ isWhite_gluingWhite z ∘L T)
    (z : (D.alg (toWhiteEnd standard)).Elements) :
    T ∘L H.upper _ isUpper_toWhiteEnd_standard z =
      K.upper _ isUpper_toWhiteEnd_standard z ∘L T := by
  let P : Interval := ⟨-(5 / 3), -1, by norm_num⟩
  have hP : P.IsWhite := ⟨show (-2 : ℝ) < -(5 / 3) by norm_num, show (-1 : ℝ) < 0 by norm_num⟩
  have h₁ : gluingWhite.lo ≤ P.lo := by norm_num [P, gluingWhite]
  have h₂ : P.hi ≤ gluingWhite.hi := by norm_num [P, gluingWhite]
  have hI : (toWhiteEnd standard).lo ≤ standard.lo := by norm_num [standard, toWhiteEnd]
  refine Sector.comp_eq_of_generated (H.upper_normal _ _) (K.upper_normal _ _)
    (D.map_oriented _).map_star (D.white_oriented _).map_star (hD.additivity_white
      (BiInterval.Emb.incl (I := standard) (J := toWhiteEnd standard) hI (le_refl _))
      (BiInterval.WhiteEmb.incl (J := P) (I := toWhiteEnd standard) (le_refl _) hP.2) ?_) T
    (fun w => ?_) (fun w => ?_) z
  · refine Eq.trans (congrArg₂ (· ∪ ·)
      (Interval.Emb.range_incl (I := standard.toInterval) (J := (toWhiteEnd standard).toInterval)
        hI (le_refl _))
      (Interval.Emb.range_incl (I := P) (J := (toWhiteEnd standard).toInterval)
        (le_refl _) (show (-1 : ℝ) ≤ 1 by norm_num))) ((union_comm _ _).trans ?_)
    exact Icc_union_Icc_eq_Icc (show (-(5 / 3) : ℝ) ≤ -1 by norm_num)
      (show (-1 : ℝ) ≤ 1 by norm_num)
  · exact (congrArg (fun a => T ∘L a) (H.upper_incl isUpper_standard _ _ _ w)).trans <|
      (hu w).trans (congrArg (fun a => a ∘L T) (K.upper_incl isUpper_standard _ _ _ w).symm)
  · exact (congrArg (fun a => T ∘L a) ((H.upper_white hP _ _ w).trans
        (H.white_incl hP isWhite_gluingWhite h₁ h₂ w).symm)).trans <| (hw _).trans
      (congrArg (fun a => a ∘L T) ((K.upper_white hP _ _ w).trans
        (K.white_incl hP isWhite_gluingWhite h₁ h₂ w).symm).symm)

section

variable {S : StandardForm (E.alg standard).alg} {H : Sector D E} {K : Sector E G}
  {L : Sector D G} {H₀ : Sector E E} {c : VerticalFusion S H K L}
  {u : S.space ≃ₗᵢ[ℂ] H₀.space} {T : K.space →L[ℂ] H₀.space} {W : L.space →L[ℂ] H.space}

/-- **A slice by a map that commutes with `[-1, 5/3]` commutes with `[-1, 5/3]`.** -/
theorem IsSlice.comp_toBlackEnd (hB : B.IsConformal) (hD : D.IsDefect)
    (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u) (hT : IsBlackEndMap K H₀ T)
    (h : IsSlice c u T W) (z : (D.alg (toBlackEnd standard)).Elements) :
    W ∘L L.upper _ isUpper_toBlackEnd_standard z =
      H.upper _ isUpper_toBlackEnd_standard z ∘L W :=
  FieldTheoryResults.ConformalNets.comp_toBlackEnd hD h.comp_upper
    (h.comp_blackEnd hB hu isUpper_toBlackEnd_standard hT) z

/-- **A slice by a map that commutes with `[-5/3, 1]` commutes with `[-5/3, 1]`.** -/
theorem IsSlice.comp_toWhiteEnd (hA : A.IsConformal) (hD : D.IsDefect)
    (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u) (hT : IsWhiteEndMap K H₀ T)
    (h : IsSlice c u T W) (z : (D.alg (toWhiteEnd standard)).Elements) :
    W ∘L L.upper _ isUpper_toWhiteEnd_standard z =
      H.upper _ isUpper_toWhiteEnd_standard z ∘L W :=
  FieldTheoryResults.ConformalNets.comp_toWhiteEnd hD h.comp_upper
    (h.comp_whiteEnd hA hu isUpper_toWhiteEnd_standard hT) z

variable {K' : Sector E N} {L' : Sector D N}

/-- A map of the second factors that commutes with the upper half gives one of the fusions. -/
theorem exists_fusedSecond (c : VerticalFusion S H K L) (c' : VerticalFusion S H K' L')
    {g : K.space →L[ℂ] K'.space}
    (hg : ∀ x, g ∘L K.upper standard isUpper_standard x =
      K'.upper standard isUpper_standard x ∘L g) :
    ∃ P : L.space →L[ℂ] L'.space,
      ∀ ξ η, P (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ (g η)) := by
  refine ⟨(c'.iso : c'.product.toBimodule.space →L[ℂ] L'.space) ∘L
    c.product.mapSecond c'.product g hg ∘L
      (c.iso.symm : L.space →L[ℂ] c.product.toBimodule.space), fun ξ η => ?_⟩
  show c'.iso (c.product.mapSecond c'.product g hg (c.iso.symm (c.iso (c.product.tmul ξ η)))) = _
  rw [c.iso.symm_apply_apply]
  exact congrArg c'.iso (c.product.mapSecond_tmul c'.product g hg ξ η)

/-- A map given on elementary tensors by a map of the second factors is fused from it. -/
theorem isFusedOperator_of_tmul (c : VerticalFusion S H K L) (c' : VerticalFusion S H K' L')
    {g : K.space →L[ℂ] K'.space} {P : L.space →L[ℂ] L'.space}
    (hg : ∀ x, g ∘L K.upper standard isUpper_standard x =
      K'.upper standard isUpper_standard x ∘L g)
    (h : ∀ ξ η, P (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ (g η))) :
    IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product
      (LinearIsometryEquiv.refl ℂ S.space) (ContinuousLinearMap.id ℂ H.space) g
      ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L P ∘L
        (c.iso : c.product.toBimodule.space →L[ℂ] L.space)) :=
  isFusedOperator_of_linear (fun _ => rfl) hg fun ξ ξ' η e => by
    rw [show ξ' = ξ from Subtype.ext (ContinuousLinearMap.ext e)]
    exact c'.iso.symm_apply_eq.2 (h ξ η)

end

variable {S : StandardForm (E.alg standard).alg}
  {S' : StandardForm (G.alg standard).alg} {H : Sector D E} {H' : Sector E G} {H'' : Sector G N}
  {V₁₂ : Sector D G} {V₂₃ : Sector E N} {V V' : Sector D N} {G₀ : Sector G G}
  {c₁₂ : VerticalFusion S H H' V₁₂} {c₂₃ : VerticalFusion S' H' H'' V₂₃}
  {c : VerticalFusion S' V₁₂ H'' V} {c' : VerticalFusion S H V₂₃ V'}
  {u : S'.space ≃ₗᵢ[ℂ] G₀.space} {T : H''.space →L[ℂ] G₀.space}
  {W : V.space →L[ℂ] V₁₂.space} {W' : V₂₃.space →L[ℂ] H'.space}

/-- Maps out of a composite of three that agree on elementary triples are equal. -/
theorem VerticalFusion.ext_triple {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (c₁₂ : VerticalFusion S H H' V₁₂) (c : VerticalFusion S' V₁₂ H'' V)
    {P Q : V.space →L[ℂ] X}
    (h : ∀ (ξ : S.boundedVectors H.toBimodule) (η : S'.boundedVectors H'.toBimodule)
      (θ : S'.boundedVectors V₁₂.toBimodule) ζ,
        (∀ v, θ.1 v = c₁₂.iso (c₁₂.product.tmul ξ (η.1 v))) →
      P (c.iso (c.product.tmul θ ζ)) = Q (c.iso (c.product.tmul θ ζ))) : P = Q := by
  obtain ⟨hl, hr⟩ := c₁₂.isBimoduleUnitary
  let R := c.product.congrFirst (X' := c₁₂.product.toBimodule) c₁₂.iso.symm
    (fun m v => c₁₂.iso.injective <| (c₁₂.iso.apply_symm_apply _).trans <|
      ((congrArg (V₁₂.toBimodule.left m) (c₁₂.iso.apply_symm_apply v).symm).trans (hl m _).symm))
    fun y v => c₁₂.iso.injective <| (c₁₂.iso.apply_symm_apply _).trans <|
      ((congrArg (V₁₂.toBimodule.right y).unop (c₁₂.iso.apply_symm_apply v).symm).trans
        (hr y _).symm)
  have key : P ∘L (c.iso : c.product.toBimodule.space →L[ℂ] V.space) =
      Q ∘L (c.iso : c.product.toBimodule.space →L[ℂ] V.space) :=
    FieldTheoryResults.ConnesFusion.ext_triple (XY := c₁₂.product) R fun ξ η ζ => by
      exact h ξ η _ ζ fun v => rfl
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := c.iso.surjective v
  exact DFunLike.congr_fun key w

/-- **The slice behind an associator** is the slice of the composite of three. -/
theorem IsSlice.comp_associator (h : IsSlice c u T W) (h' : IsSlice c₂₃ u T W')
    {α : V.space →L[ℂ] V'.space}
    (hα : IsVerticalAssociator (V := V₁₂.toBimodule) (V' := V₂₃.toBimodule) c₁₂.product c₁₂.iso
      c₂₃.product c₂₃.iso c.product c'.product
      ((c'.iso.symm : V'.space →L[ℂ] c'.product.toBimodule.space) ∘L α ∘L
        (c.iso : c.product.toBimodule.space →L[ℂ] V.space)))
    {R : V'.space →L[ℂ] V₁₂.space}
    (hR : ∀ ξ η, R (c'.iso (c'.product.tmul ξ η)) = c₁₂.iso (c₁₂.product.tmul ξ (W' η))) :
    R ∘L α = W :=
  VerticalFusion.ext_triple c₁₂ c fun ξ η θ ζ e => by
    refine (congrArg R (c'.iso.symm_apply_eq.1 (hα.map_tmul ξ η θ ζ e))).trans ((hR _ _).trans ?_)
    refine Eq.trans ?_ ((h θ ζ).trans (e _)).symm
    exact congrArg (fun w => c₁₂.iso (c₁₂.product.tmul ξ w)) (h' η ζ)

end FieldTheoryResults.ConformalNets

end

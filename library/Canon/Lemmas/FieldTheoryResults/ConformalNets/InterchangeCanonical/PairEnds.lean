/-
Fused maps and the continued upper halves.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalRealisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Relaxed
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator

/-!
# Fused maps and the continued upper halves

A fused map commutes with the upper half continued to one side when its two maps do and the outer
one commutes with the gluing interval on that side. The associator of horizontal fusions commutes
with fused maps, and a sector is resolved into a vacuum sector by maps that commute with both
continuations at once.

## Main results

* `FieldTheoryResults.ConformalNets.IsPairMap.comp_toBlackEnd`,
  `FieldTheoryResults.ConformalNets.IsPairMap.comp_toWhiteEnd`: fused maps and the continued halves.
* `FieldTheoryResults.ConformalNets.IsTripleAssociator.natural_pairMap`: the associator and fused maps.
* `FieldTheoryResults.ConformalNets.exists_resolution_bothEnds`: maps commuting with both continuations
  resolve a sector.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

section

variable {A B C : Net} {D₁ E₁ E₁' : BicolouredNet A B} {D₂ E₂ E₂' : BicolouredNet B C}
  {F₁ F₂ F₂' : BicolouredNet A C} {S : StandardForm (B.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
  {H' : Sector D₁ E₁'} {K' : Sector D₂ E₂'} {L' : Sector F₁ F₂'}
  {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ ψ' H' K' L'}
  {a : H'.space →L[ℂ] H.space} {b : K'.space →L[ℂ] K.space} {M : L'.space →L[ℂ] L.space}

/-- **A fused map commutes with the upper half continued to the black end** when the second map
commutes with the gluing interval there. -/
theorem IsPairMap.comp_toBlackEnd (hC : C.IsConformal) (hF : F₁.IsDefect)
    (h : IsPairMap c' c a b M) (ha : CommutesFirst H' H a)
    (hau : ∀ x, a ∘L H'.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L a)
    (hbu : ∀ y, b ∘L K'.upper _ isUpper_rightPart y = K.upper _ isUpper_rightPart y ∘L b)
    (hbb : ∀ z, b ∘L K'.black _ isBlack_gluingBlack z =
      K.black _ isBlack_gluingBlack z ∘L b)
    (z : (F₁.alg (toBlackEnd standard)).Elements) :
    M ∘L L'.upper _ isUpper_toBlackEnd_standard z =
      L.upper _ isUpper_toBlackEnd_standard z ∘L M := by
  have hr : IsRealisedBy φ ψ ⟨S, c.product⟩ L c.iso := c.isHorizontalFusionUnitary.halves
  have hr' : IsRealisedBy φ ψ' ⟨S, c'.product⟩ L' c'.iso := c'.isHorizontalFusionUnitary.halves
  exact FieldTheoryResults.ConformalNets.comp_toBlackEnd hF (h.comp_upper ha hau hbu)
    (fun w => h.read ha (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
      (isFusedPair_of_actsOnSecond (hr'.black hC gluingBlack isBlack_gluingBlack w))
      (isFusedPair_of_actsOnSecond (hr.black hC gluingBlack isBlack_gluingBlack w))
      ((comp_one_eq a).trans (one_comp_eq a).symm) (hbb w)) z

/-- **A fused map commutes with the upper half continued to the white end** when the first map
commutes with the gluing interval there. -/
theorem IsPairMap.comp_toWhiteEnd (hA : A.IsConformal) (hF : F₁.IsDefect)
    (h : IsPairMap c' c a b M) (ha : CommutesFirst H' H a)
    (hau : ∀ x, a ∘L H'.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L a)
    (hbu : ∀ y, b ∘L K'.upper _ isUpper_rightPart y = K.upper _ isUpper_rightPart y ∘L b)
    (haw : ∀ z, a ∘L H'.white _ isWhite_gluingWhite z =
      H.white _ isWhite_gluingWhite z ∘L a)
    (z : (F₁.alg (toWhiteEnd standard)).Elements) :
    M ∘L L'.upper _ isUpper_toWhiteEnd_standard z =
      L.upper _ isUpper_toWhiteEnd_standard z ∘L M := by
  have hr : IsRealisedBy φ ψ ⟨S, c.product⟩ L c.iso := c.isHorizontalFusionUnitary.halves
  have hr' : IsRealisedBy φ ψ' ⟨S, c'.product⟩ L' c'.iso := c'.isHorizontalFusionUnitary.halves
  exact FieldTheoryResults.ConformalNets.comp_toWhiteEnd hF (h.comp_upper ha hau hbu)
    (fun w => h.read ha
      (fun y => H'.white_black_comm isWhite_gluingWhite isBlack_gluingBlack w _)
      (fun y => H.white_black_comm isWhite_gluingWhite isBlack_gluingBlack w _)
      (isFusedPair_of_actsOnFirst (hr'.white hA gluingWhite isWhite_gluingWhite w))
      (isFusedPair_of_actsOnFirst (hr.white hA gluingWhite isWhite_gluingWhite w))
      (haw w) ((comp_one_eq b).trans (one_comp_eq b).symm)) z

/-- A fused map commutes with the gluing interval seen from a first sector when the second map
commutes with it. -/
theorem IsPairMap.commutesFirst (hC : C.IsConformal) (hF : F₁.IsDefect)
    (h : IsPairMap c' c a b M) (ha : CommutesFirst H' H a)
    (hau : ∀ x, a ∘L H'.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L a)
    (hbu : ∀ y, b ∘L K'.upper _ isUpper_rightPart y = K.upper _ isUpper_rightPart y ∘L b)
    (hbb : ∀ z, b ∘L K'.black _ isBlack_gluingBlack z =
      K.black _ isBlack_gluingBlack z ∘L b) : CommutesFirst L' L M := fun y =>
  comp_black_of_upper _ (h.comp_toBlackEnd hC hF ha hau hbu hbb) isBlack_gluingBlack le_rfl
    (C.map toGluingBlack y)

/-- A fused map commutes with the gluing interval seen from a second sector when the first map
commutes with it. -/
theorem IsPairMap.commutesSecond (hA : A.IsConformal) (hF : F₁.IsDefect)
    (h : IsPairMap c' c a b M) (ha : CommutesFirst H' H a)
    (hau : ∀ x, a ∘L H'.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L a)
    (hbu : ∀ y, b ∘L K'.upper _ isUpper_rightPart y = K.upper _ isUpper_rightPart y ∘L b)
    (haw : ∀ z, a ∘L H'.white _ isWhite_gluingWhite z =
      H.white _ isWhite_gluingWhite z ∘L a) : CommutesSecond L' L M := fun n =>
  comp_white_of_upper _ (h.comp_toWhiteEnd hA hF ha hau hbu haw) isWhite_gluingWhite
    (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (A.map toGluingWhite n)

end

section

variable {A B : Net} {E F : BicolouredNet A B} {K : Sector E F} {H₀ : Sector E E}
  {T : K.space →L[ℂ] H₀.space}

/-- A map that commutes with the upper half continued to the black end commutes with the gluing
interval seen from a first sector. -/
theorem IsBlackEndMap.commutesFirst (h : IsBlackEndMap K H₀ T) : CommutesFirst K H₀ T := fun y =>
  comp_black_of_upper _ h isBlack_gluingBlack le_rfl (B.map toGluingBlack y)

/-- A map that commutes with the upper half continued to the white end commutes with the gluing
interval seen from a second sector. -/
theorem IsWhiteEndMap.commutesSecond (h : IsWhiteEndMap K H₀ T) : CommutesSecond K H₀ T :=
  fun n => comp_white_of_upper _ h isWhite_gluingWhite
    (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (A.map toGluingWhite n)

end

section

variable {A B : Net} {D E G : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E G} {L : Sector D G} {H₀ : Sector E E}
  {c : VerticalFusion S H K L} {u : S.space ≃ₗᵢ[ℂ] H₀.space}
  {T : K.space →L[ℂ] H₀.space} {W : L.space →L[ℂ] H.space}

/-- A slice commutes with the upper left part. -/
theorem IsSlice.comp_leftPart (h : IsSlice c u T W) (x : (D.alg standard.leftPart).Elements) :
    W ∘L L.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L W :=
  comp_upper_incl isUpper_standard h.comp_upper isUpper_leftPart (le_refl _)
    (by norm_num [standard, BiInterval.leftPart]) x

/-- A slice commutes with the upper right part. -/
theorem IsSlice.comp_rightPart (h : IsSlice c u T W) (x : (D.alg standard.rightPart).Elements) :
    W ∘L L.upper _ isUpper_rightPart x = H.upper _ isUpper_rightPart x ∘L W :=
  comp_upper_incl isUpper_standard h.comp_upper isUpper_rightPart
    (by norm_num [standard, BiInterval.rightPart]) (le_refl _) x

end

section

variable {A B : Net} {E F : BicolouredNet A B}

/-- **A sector is resolved into a vacuum sector by maps that commute with the upper half
continued to both ends.** -/
theorem exists_resolution_bothEnds (K : Sector E F) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hA : A.IsConformal) (hB : B.IsConformal) (hE : E.IsDefect) :
    ∃ (ι : Type) (T : ι → (K.space →L[ℂ] H₀.space)), IsResolution T ∧
      ∀ i, IsBlackEndMap K H₀ (T i) ∧ IsWhiteEndMap K H₀ (T i) := by
  let I := toBlackEnd (toWhiteEnd standard)
  have hI : I.IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  obtain ⟨ι, T, hT, hTπ⟩ := exists_resolution (K.upper I hI) (K.upper_normal I hI)
    (H₀.upper I hI) (H₀.upper_normal I hI) (injective_upper_of_both hH₀ hA hB hE hI)
  exact ⟨ι, T, hT, fun i =>
    ⟨comp_upper_incl hI (hTπ i) isUpper_toBlackEnd_standard
      (show -(5 / 3 : ℝ) ≤ -1 by norm_num) (le_refl _),
    comp_upper_incl hI (hTπ i) isUpper_toWhiteEnd_standard (le_refl _)
      (show (1 : ℝ) ≤ 5 / 3 by norm_num)⟩⟩

end

section

variable {A B C N : FiniteNet}
  {D₁ D₁' E₁ E₁' : Defect A B} {D₂ D₂' E₂ E₂' : Defect B C} {D₃ D₃' E₃ E₃' : Defect C N}
  {D₁₂ D₁₂' E₁₂ E₁₂' : Defect A C} {D₂₃ D₂₃' E₂₃ E₂₃' : Defect B N}
  {P P' P₂ P₂' Q Q' Q₂ Q₂' : Defect A N}
  {φ : BicolouredNet.Fusion D₁.net D₂.net D₁₂.net}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net D₁₂'.net}
  {φ₂ : BicolouredNet.Fusion E₁.net E₂.net E₁₂.net}
  {φ₂' : BicolouredNet.Fusion E₁'.net E₂'.net E₁₂'.net}
  {ψ : BicolouredNet.Fusion D₂.net D₃.net D₂₃.net}
  {ψ' : BicolouredNet.Fusion D₂'.net D₃'.net D₂₃'.net}
  {ψ₂ : BicolouredNet.Fusion E₂.net E₃.net E₂₃.net}
  {ψ₂' : BicolouredNet.Fusion E₂'.net E₃'.net E₂₃'.net}
  {α : BicolouredNet.Fusion D₁₂.net D₃.net P.net}
  {α' : BicolouredNet.Fusion D₁₂'.net D₃'.net P'.net}
  {α₂ : BicolouredNet.Fusion E₁₂.net E₃.net P₂.net}
  {α₂' : BicolouredNet.Fusion E₁₂'.net E₃'.net P₂'.net}
  {β : BicolouredNet.Fusion D₁.net D₂₃.net Q.net}
  {β' : BicolouredNet.Fusion D₁'.net D₂₃'.net Q'.net}
  {β₂ : BicolouredNet.Fusion E₁.net E₂₃.net Q₂.net}
  {β₂' : BicolouredNet.Fusion E₁'.net E₂₃'.net Q₂'.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {T : StandardForm (C.net.alg gluingInterval).alg}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector D₃ E₃}
  {M₁ : DefectSector D₁₂ E₁₂} {M₂ : DefectSector D₂₃ E₂₃} {X : DefectSector P P₂}
  {Y : DefectSector Q Q₂}
  {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' : DefectSector D₃' E₃'}
  {M₁' : DefectSector D₁₂' E₁₂'} {M₂' : DefectSector D₂₃' E₂₃'} {X' : DefectSector P' P₂'}
  {Y' : DefectSector Q' Q₂'}
  {c₁ : HorizontalFusion S φ φ₂ H.sector K.sector M₁.sector}
  {c₃ : HorizontalFusion T α α₂ M₁.sector L.sector X.sector}
  {c₂ : HorizontalFusion T ψ ψ₂ K.sector L.sector M₂.sector}
  {c₄ : HorizontalFusion S β β₂ H.sector M₂.sector Y.sector}
  {c₁' : HorizontalFusion S φ' φ₂' H'.sector K'.sector M₁'.sector}
  {c₃' : HorizontalFusion T α' α₂' M₁'.sector L'.sector X'.sector}
  {c₂' : HorizontalFusion T ψ' ψ₂' K'.sector L'.sector M₂'.sector}
  {c₄' : HorizontalFusion S β' β₂' H'.sector M₂'.sector Y'.sector}

/-- **The associator commutes with fused maps.** -/
theorem IsTripleAssociator.natural_pairMap {W : X.sector.space →L[ℂ] Y.sector.space}
    (hW : IsTripleAssociator c₁ c₃ c₂ c₄ W) {W' : X'.sector.space →L[ℂ] Y'.sector.space}
    (hW' : IsTripleAssociator c₁' c₃' c₂' c₄' W')
    {a : H.sector.space →L[ℂ] H'.sector.space} {b : K.sector.space →L[ℂ] K'.sector.space}
    {g : L.sector.space →L[ℂ] L'.sector.space} {m₁ : M₁.sector.space →L[ℂ] M₁'.sector.space}
    {m₂ : M₂.sector.space →L[ℂ] M₂'.sector.space} (ha : CommutesFirst H.sector H'.sector a)
    (hb : CommutesFirst K.sector K'.sector b) (hm₁ : CommutesFirst M₁.sector M₁'.sector m₁)
    {T₁ : X.sector.space →L[ℂ] X'.sector.space} {T₂ : Y.sector.space →L[ℂ] Y'.sector.space}
    (v₁ : IsPairMap c₁ c₁' a b m₁) (v₂ : IsPairMap c₂ c₂' b g m₂)
    (v₃ : IsPairMap c₃ c₃' m₁ g T₁) (v₄ : IsPairMap c₄ c₄' a m₂ T₂) :
    W' ∘L T₁ = T₂ ∘L W :=
  ext_of_triples c₁ c₃ fun ξ η θ ζ hθ => by
    let ξ' := S.boundedVectorsComp (X := H.sector.firstBimodule) (X' := H'.sector.firstBimodule)
      a ha ξ
    let η' := T.boundedVectorsComp (X := K.sector.firstBimodule) (X' := K'.sector.firstBimodule)
      b hb η
    let θ' := T.boundedVectorsComp (X := M₁.sector.firstBimodule) (X' := M₁'.sector.firstBimodule)
      m₁ hm₁ θ
    have e : ∀ v, θ'.1 v = c₁'.iso (c₁'.product.tmul ξ' (η'.1 v)) := fun v =>
      (congrArg m₁ (hθ v)).trans (v₁.apply ξ ξ' (η.1 v) rfl)
    show W' (T₁ (c₃.iso (c₃.product.tmul θ ζ))) = T₂ (W (c₃.iso (c₃.product.tmul θ ζ)))
    rw [v₃.apply θ θ' ζ rfl, hW' ξ' η' θ' (g ζ) e, hW ξ η θ ζ hθ, v₄.apply ξ ξ' _ rfl,
      v₂.apply η η' ζ rfl]

end

end FieldTheoryResults.ConformalNets

end

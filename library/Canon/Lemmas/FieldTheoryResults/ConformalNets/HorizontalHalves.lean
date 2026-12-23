/-
Identifications with a horizontal fusion and the two halves of the circle.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalRealisation
import Canon.FieldTheoryResults.ConformalNets.Composition

/-!
# The halves of a horizontal fusion

An identification with a horizontal fusion prescribes the actions of all intervals of the circle.
On the two halves this is the realisation of `IsRealisedBy`. Between conformal nets and for defects
the halves determine the rest, by strong additivity.

## Main results

* `FieldTheoryResults.ConformalNets.IsHorizontalFusionUnitary.halves`: the actions of the two halves.
* `FieldTheoryResults.ConformalNets.isHorizontalFusionUnitary_of_halves`: **the halves are enough**.
* `ConformalNet.Sector.HasFusedHalves.isHorizontalFusion`: the same for sectors.
* `FieldTheoryResults.ConformalNets.exists_horizontalFusion`: the horizontal fusion of two sectors.
-/

open VonNeumannAlgebra ConformalNet Set

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂}

section Generated

variable {M M₁ M₂ : VonNeumannAlgCat.{0}} {f₁ : M₁.Elements →ₗ[ℂ] M.Elements}
  {f₂ : M₂.Elements →ₗ[ℂ] M.Elements} (hs₁ : ∀ x, f₁ (star x) = star (f₁ x))
  (hs₂ : ∀ x, f₂ (star x) = star (f₂ x))
  (hgen : M.alg.IsGeneratedBy (range (fun x => (f₁ x).1) ∪ range fun y => (f₂ y).1))
  (G : Sector.Gluing H K) {ρ : M.Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)}
  (hρ : IsNormalMap fun x => ρ x)

include hs₁ hs₂ hgen hρ

/-- An algebra acts on a fusion through the first sector if two generating parts do. -/
theorem actsOnFirst_of_generated {π : M.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space)}
    (hπ : IsNormalMap fun x => π x)
    (hc : ∀ x y, π x ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L π x)
    (h₁ : ∀ x, G.ActsOnFirst (π (f₁ x)) (ρ (f₁ x)))
    (h₂ : ∀ x, G.ActsOnFirst (π (f₂ x)) (ρ (f₂ x))) (z : M.Elements) :
    G.ActsOnFirst (π z) (ρ z) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := G.product.exists_rep_first π hπ hc
  have key : ∀ w, G.ActsOnFirst (π w) (ρ w) → Φ w = ρ w := fun w hw =>
    G.actsOnFirst_unique (comp_mem_boundedVectors G (hc w)) (fun ξ ξ' η he => hΦ' w ξ ξ' η he) hw
  have e := Sector.comp_eq_of_generated hΦ hρ hs₁ hs₂ hgen (1 : G.space →L[ℂ] G.space)
    (fun x => (one_mul _).trans ((key _ (h₁ x)).trans (mul_one _).symm))
    (fun x => (one_mul _).trans ((key _ (h₂ x)).trans (mul_one _).symm)) z
  rw [← (one_mul (Φ z)).symm.trans (e.trans (mul_one (ρ z)))]
  exact fun ξ ξ' η he => hΦ' z ξ ξ' η he

/-- An algebra acts on a fusion through the second sector if two generating parts do. -/
theorem actsOnSecond_of_generated {π : M.Elements →⋆ₐ[ℂ] (K.space →L[ℂ] K.space)}
    (hπ : IsNormalMap fun x => π x)
    (hc : ∀ x y, π x ∘L K.secondBimodule.left y = K.secondBimodule.left y ∘L π x)
    (h₁ : ∀ x, G.ActsOnSecond (π (f₁ x)) (ρ (f₁ x)))
    (h₂ : ∀ x, G.ActsOnSecond (π (f₂ x)) (ρ (f₂ x))) (z : M.Elements) :
    G.ActsOnSecond (π z) (ρ z) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := G.product.exists_rep_second π hπ hc
  have key : ∀ w, G.ActsOnSecond (π w) (ρ w) → Φ w = ρ w := fun w hw =>
    G.actsOnSecond_unique (fun ξ η => hΦ' w ξ η) hw
  have e := Sector.comp_eq_of_generated hΦ hρ hs₁ hs₂ hgen (1 : G.space →L[ℂ] G.space)
    (fun x => (one_mul _).trans ((key _ (h₁ x)).trans (mul_one _).symm))
    (fun x => (one_mul _).trans ((key _ (h₂ x)).trans (mul_one _).symm)) z
  rw [← (one_mul (Φ z)).symm.trans (e.trans (mul_one (ρ z)))]
  exact fun ξ η => hΦ' z ξ η

end Generated

/-- The part of an interval around a defect point that lies in its half of the circle. -/
theorem exists_part_in_half (I : BiInterval) : ∃ P : BiInterval, P.positive = I.positive ∧
    I.lo ≤ P.lo ∧ P.hi ≤ I.hi ∧ -1 ≤ P.lo ∧ P.hi ≤ 1 := by
  have h₁ : max I.lo (-1) < 0 := max_lt I.lo_neg (by norm_num)
  have h₂ : 0 < min I.hi 1 := lt_min I.hi_pos one_pos
  exact ⟨⟨⟨max I.lo (-1), min I.hi 1, h₁.trans h₂⟩, h₁, h₂, I.positive⟩, rfl, le_max_left _ _,
    min_le_left _ _, le_max_right _ _, min_le_right _ _⟩

/-- The range of an embedding that keeps the coordinate. -/
theorem range_of_eq {I J : Interval} {f : Interval.Emb I J} (hf : ∀ x, (f x : ℝ) = x) :
    f.range = Icc I.lo I.hi :=
  (congrArg range (funext hf)).trans Subtype.range_coe

/-- The range of an embedding that reflects the coordinate. -/
theorem range_of_eq_sub {I J : Interval} {f : Interval.Emb I J} {c : ℝ}
    (hf : ∀ x, (f x : ℝ) = c - x) : f.range = Icc (c - I.hi) (c - I.lo) :=
  (congrArg range (funext hf)).trans
    ((image_eq_range (fun x => c - x) I.carrier).symm.trans (image_const_sub_Icc c I.lo I.hi))

/-- Two overlapping segments. -/
theorem Icc_union_Icc_of_le {a b c d : ℝ} (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    Icc a c ∪ Icc b d = Icc a d := by
  rw [Icc_union_Icc' h₂ (h₁.trans (h₂.trans h₃)), min_eq_left h₁, max_eq_right h₃]

variable {F₁ F₂ : BicolouredNet A C} {L : Sector F₁ F₂} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {G : Sector.Gluing H K} {U : G.space ≃ₗᵢ[ℂ] L.space}
  {I : BiInterval}

/-- An interval around the upper defect point acts on the first sector through its continued white
part. -/
theorem IsRealisedBy.upper_first (h : IsRealisedBy φ ψ G L U) (hA : A.IsConformal)
    (hD : D₁.IsDefect) (hI : I.IsUpper) (x : (D₁.alg I.leftPart).Elements) :
    G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) x)
      (U.symm.conjStarAlgEquiv (L.upper I hI (φ.left I x))) := by
  obtain ⟨P, hp, h₁, h₂, h₃, h₄⟩ := exists_part_in_half I
  have hP : P.IsUpper := ⟨hp.trans hI.1, hI.2.1.trans_le h₁, h₂.trans_lt hI.2.2⟩
  have hneg := P.lo_neg
  let J : Interval := ⟨I.lo, P.lo / 2, by linarith⟩
  have hJ : J.IsWhite := ⟨hI.2.1, show P.lo / 2 < 0 by linarith⟩
  let f : Emb P.leftPart I.leftPart := Emb.incl h₁ le_rfl
  let g : WhiteEmb J I.leftPart := WhiteEmb.incl (le_refl I.lo) hJ.2
  have hfg : f.toEmb.range ∪ g.toEmb.range = I.leftPart.toInterval.carrier := by
    rw [range_of_eq (f := f.toEmb) fun _ => rfl, range_of_eq (f := g.toEmb) fun _ => rfl,
      union_comm]
    exact Icc_union_Icc_of_le h₁ (show P.lo ≤ P.lo / 2 by linarith)
      (show P.lo / 2 ≤ 1 / 3 by linarith)
  let ρ : (D₁.alg I.leftPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp ((L.upper I hI).comp (φ.left I).toStarAlgHom)
  have hρ : IsNormalMap fun x => ρ x :=
    isNormalMap_pulled U ((L.upper I hI).comp (φ.left I).toStarAlgHom)
      (isNormalMap_comp (φ := fun x => (φ.left I).toStarAlgHom x) (φ.left I).isNormal
        (L.upper_normal I hI))
  have hf : ∀ w, G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) (D₁.map f w)) (ρ (D₁.map f w)) := by
    intro w
    show G.ActsOnFirst _ (U.symm.conjStarAlgEquiv (L.upper I hI (φ.left I (D₁.map f w))))
    rw [φ.left_natural (Emb.incl h₁ h₂) f fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩,
      L.upper_incl hP hI h₁ h₂, H.upper_incl (IsUpper.leftPart hP) (IsUpper.leftPart hI) h₁ le_rfl]
    exact h.upper_left hP h₃ h₄ w
  have hg : ∀ w, G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) (D₁.white g w))
      (ρ (D₁.white g w)) := by
    intro w
    show G.ActsOnFirst _ (U.symm.conjStarAlgEquiv (L.upper I hI (φ.left I (D₁.white g w))))
    rw [φ.left_white (WhiteEmb.incl (J := J) (le_refl I.lo) hJ.2) g fun _ => rfl,
      L.upper_white hJ hI (le_refl I.lo), H.upper_white hJ (IsUpper.leftPart hI) (le_refl I.lo)]
    exact h.white hA J hJ w
  exact actsOnFirst_of_generated (D₁.map_oriented f).map_star (D₁.white_oriented g).map_star
    (hD.additivity_white f g hfg) G hρ (H.upper_normal _ (IsUpper.leftPart hI))
    (upper_leftPart_comp_right H hI) hf hg x

/-- An interval around the upper defect point acts on the second sector through its continued black
part. -/
theorem IsRealisedBy.upper_second (h : IsRealisedBy φ ψ G L U) (hC : C.IsConformal)
    (hD : D₂.IsDefect) (hI : I.IsUpper) (y : (D₂.alg I.rightPart).Elements) :
    G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) y)
      (U.symm.conjStarAlgEquiv (L.upper I hI (φ.right I y))) := by
  obtain ⟨P, hp, h₁, h₂, h₃, h₄⟩ := exists_part_in_half I
  have hP : P.IsUpper := ⟨hp.trans hI.1, hI.2.1.trans_le h₁, h₂.trans_lt hI.2.2⟩
  have hpos := P.hi_pos
  let J : Interval := ⟨P.hi / 2, I.hi, by linarith⟩
  have hJ : J.IsBlack := ⟨half_pos hpos, hI.2.2⟩
  let f : Emb P.rightPart I.rightPart := Emb.incl le_rfl h₂
  let g : BlackEmb J I.rightPart := BlackEmb.incl hJ.1 (le_refl I.hi)
  have hfg : f.toEmb.range ∪ g.toEmb.range = I.rightPart.toInterval.carrier := by
    rw [range_of_eq (f := f.toEmb) fun _ => rfl, range_of_eq (f := g.toEmb) fun _ => rfl]
    exact Icc_union_Icc_of_le (show -(1 / 3) ≤ P.hi / 2 by linarith)
      (show P.hi / 2 ≤ P.hi by linarith) h₂
  let ρ : (D₂.alg I.rightPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp ((L.upper I hI).comp (φ.right I).toStarAlgHom)
  have hρ : IsNormalMap fun x => ρ x :=
    isNormalMap_pulled U ((L.upper I hI).comp (φ.right I).toStarAlgHom)
      (isNormalMap_comp (φ := fun x => (φ.right I).toStarAlgHom x) (φ.right I).isNormal
        (L.upper_normal I hI))
  have hf : ∀ w, G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) (D₂.map f w))
      (ρ (D₂.map f w)) := by
    intro w
    show G.ActsOnSecond _ (U.symm.conjStarAlgEquiv (L.upper I hI (φ.right I (D₂.map f w))))
    rw [φ.right_natural (Emb.incl h₁ h₂) f fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩,
      L.upper_incl hP hI h₁ h₂,
      K.upper_incl (IsUpper.rightPart hP) (IsUpper.rightPart hI) le_rfl h₂]
    exact h.upper_right hP h₃ h₄ w
  have hg : ∀ w, G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) (D₂.black g w))
      (ρ (D₂.black g w)) := by
    intro w
    show G.ActsOnSecond _ (U.symm.conjStarAlgEquiv (L.upper I hI (φ.right I (D₂.black g w))))
    rw [φ.right_black (BlackEmb.incl (J := J) hJ.1 (le_refl I.hi)) g fun _ => rfl,
      L.upper_black hJ hI (le_refl I.hi), K.upper_black hJ (IsUpper.rightPart hI) (le_refl I.hi)]
    exact h.black hC J hJ w
  exact actsOnSecond_of_generated (D₂.map_oriented f).map_star (D₂.black_oriented g).map_star
    (hD.additivity_black f g hfg) G hρ (K.upper_normal _ (IsUpper.rightPart hI))
    (upper_rightPart_comp_left K hI) hf hg y

/-- An interval around the lower defect point acts on the first sector through its continued white
part. -/
theorem IsRealisedBy.lower_first (h : IsRealisedBy φ ψ G L U) (hA : A.IsConformal)
    (hE : E₁.IsDefect) (hI : I.IsLower) (x : (E₁.alg I.leftPart).Elements) :
    G.ActsOnFirst (H.lower _ (IsLower.leftPart hI) x)
      (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.left I x))) := by
  obtain ⟨P, hp, h₁, h₂, h₃, h₄⟩ := exists_part_in_half I
  have hP : P.IsLower := ⟨hp.trans hI.1, hI.2.1.trans_le h₁, h₂.trans_lt hI.2.2⟩
  have hneg := P.lo_neg
  have hlo := hI.2.1
  let J : Interval := ⟨-2 - P.lo / 2, -2 - I.lo, by linarith⟩
  have hJ : J.IsWhite := ⟨show -2 < -2 - P.lo / 2 by linarith, show -2 - I.lo < 0 by linarith⟩
  have hJI : I.lo ≤ -2 - J.hi := (sub_sub_cancel (-2) I.lo).ge
  let f : Emb P.leftPart I.leftPart := Emb.incl h₁ le_rfl
  let g : WhiteEmb J I.leftPart := WhiteEmb.below hJ.1 hJI
  have hfg : f.toEmb.range ∪ g.toEmb.range = I.leftPart.toInterval.carrier := by
    rw [range_of_eq (f := f.toEmb) fun _ => rfl, range_of_eq_sub (f := g.toEmb) fun _ => rfl,
      union_comm, sub_sub_cancel, sub_sub_cancel]
    exact Icc_union_Icc_of_le h₁ (show P.lo ≤ P.lo / 2 by linarith)
      (show P.lo / 2 ≤ 1 / 3 by linarith)
  let ρ : (E₁.alg I.leftPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp ((L.lower I hI).comp (ψ.left I).toStarAlgHom)
  have hρ : IsNormalMap fun x => ρ x :=
    isNormalMap_pulled U ((L.lower I hI).comp (ψ.left I).toStarAlgHom)
      (isNormalMap_comp (φ := fun x => (ψ.left I).toStarAlgHom x) (ψ.left I).isNormal
        (L.lower_normal I hI))
  have hf : ∀ w, G.ActsOnFirst (H.lower _ (IsLower.leftPart hI) (E₁.map f w))
      (ρ (E₁.map f w)) := by
    intro w
    show G.ActsOnFirst _ (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.left I (E₁.map f w))))
    rw [ψ.left_natural (Emb.incl h₁ h₂) f fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩,
      L.lower_incl hP hI h₁ h₂, H.lower_incl (IsLower.leftPart hP) (IsLower.leftPart hI) h₁ le_rfl]
    exact h.lower_left hP h₃ h₄ w
  have hg : ∀ w, G.ActsOnFirst (H.lower _ (IsLower.leftPart hI) (E₁.white g w))
      (ρ (E₁.white g w)) := by
    intro w
    show G.ActsOnFirst _ (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.left I (E₁.white g w))))
    rw [ψ.left_white (WhiteEmb.below (J := J) hJ.1 hJI) g fun _ => rfl, L.lower_white hJ hI hJI,
      H.lower_white hJ (IsLower.leftPart hI) hJI]
    exact h.white hA J hJ w
  exact actsOnFirst_of_generated (E₁.map_oriented f).map_star (E₁.white_oriented g).map_star
    (hE.additivity_white f g hfg) G hρ (H.lower_normal _ (IsLower.leftPart hI))
    (fun w z => (H.black_lower_comm isBlack_gluingBlack (IsLower.leftPart hI)
      (show (1 / 3 : ℝ) ≤ 2 - 5 / 3 by norm_num) (B.map toGluingBlack z) w).symm) hf hg x

/-- An interval around the lower defect point acts on the second sector through its continued black
part. -/
theorem IsRealisedBy.lower_second (h : IsRealisedBy φ ψ G L U) (hC : C.IsConformal)
    (hE : E₂.IsDefect) (hI : I.IsLower) (y : (E₂.alg I.rightPart).Elements) :
    G.ActsOnSecond (K.lower _ (IsLower.rightPart hI) y)
      (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.right I y))) := by
  obtain ⟨P, hp, h₁, h₂, h₃, h₄⟩ := exists_part_in_half I
  have hP : P.IsLower := ⟨hp.trans hI.1, hI.2.1.trans_le h₁, h₂.trans_lt hI.2.2⟩
  have hpos := P.hi_pos
  have hhi := hI.2.2
  let J : Interval := ⟨2 - I.hi, 2 - P.hi / 2, by linarith⟩
  have hJ : J.IsBlack := ⟨show 0 < 2 - I.hi by linarith, show 2 - P.hi / 2 < 2 by linarith⟩
  have hJI : 2 - J.lo ≤ I.hi := (sub_sub_cancel 2 I.hi).le
  let f : Emb P.rightPart I.rightPart := Emb.incl le_rfl h₂
  let g : BlackEmb J I.rightPart := BlackEmb.below hJ.2 hJI
  have hfg : f.toEmb.range ∪ g.toEmb.range = I.rightPart.toInterval.carrier := by
    rw [range_of_eq (f := f.toEmb) fun _ => rfl, range_of_eq_sub (f := g.toEmb) fun _ => rfl,
      sub_sub_cancel, sub_sub_cancel]
    exact Icc_union_Icc_of_le (show -(1 / 3) ≤ P.hi / 2 by linarith)
      (show P.hi / 2 ≤ P.hi by linarith) h₂
  let ρ : (E₂.alg I.rightPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp ((L.lower I hI).comp (ψ.right I).toStarAlgHom)
  have hρ : IsNormalMap fun x => ρ x :=
    isNormalMap_pulled U ((L.lower I hI).comp (ψ.right I).toStarAlgHom)
      (isNormalMap_comp (φ := fun x => (ψ.right I).toStarAlgHom x) (ψ.right I).isNormal
        (L.lower_normal I hI))
  have hf : ∀ w, G.ActsOnSecond (K.lower _ (IsLower.rightPart hI) (E₂.map f w))
      (ρ (E₂.map f w)) := by
    intro w
    show G.ActsOnSecond _ (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.right I (E₂.map f w))))
    rw [ψ.right_natural (Emb.incl h₁ h₂) f fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩,
      L.lower_incl hP hI h₁ h₂,
      K.lower_incl (IsLower.rightPart hP) (IsLower.rightPart hI) le_rfl h₂]
    exact h.lower_right hP h₃ h₄ w
  have hg : ∀ w, G.ActsOnSecond (K.lower _ (IsLower.rightPart hI) (E₂.black g w))
      (ρ (E₂.black g w)) := by
    intro w
    show G.ActsOnSecond _ (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.right I (E₂.black g w))))
    rw [ψ.right_black (BlackEmb.below (J := J) hJ.2 hJI) g fun _ => rfl, L.lower_black hJ hI hJI,
      K.lower_black hJ (IsLower.rightPart hI) hJI]
    exact h.black hC J hJ w
  exact actsOnSecond_of_generated (E₂.map_oriented f).map_star (E₂.black_oriented g).map_star
    (hE.additivity_black f g hfg) G hρ (K.lower_normal _ (IsLower.rightPart hI))
    (fun w z => (K.white_lower_comm isWhite_gluingWhite (IsLower.rightPart hI)
      (show -2 - (-5 / 3 : ℝ) ≤ -(1 / 3) by norm_num) (B.map toGluingWhite z) w).symm) hf hg y

/-- The actions of the two halves on a horizontal fusion. -/
theorem IsHorizontalFusionUnitary.halves (h : IsHorizontalFusionUnitary φ ψ L G U) :
    IsRealisedBy φ ψ G L U :=
  ⟨h.upper_first _ isUpper_standard, h.upper_second _ isUpper_standard,
    h.lower_first _ isLower_standard_reverse, h.lower_second _ isLower_standard_reverse⟩

/-- **The actions of the two halves are enough**, between conformal nets and for defects. -/
theorem isHorizontalFusionUnitary_of_halves (h : IsRealisedBy φ ψ G L U) (hA : A.IsConformal)
    (hC : C.IsConformal) (hD₁ : D₁.IsDefect) (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect)
    (hE₂ : E₂.IsDefect) : IsHorizontalFusionUnitary φ ψ L G U where
  white := h.white hA
  black := h.black hC
  upper_first _ hI := h.upper_first hA hD₁ hI
  upper_second _ hI := h.upper_second hC hD₂ hI
  lower_first _ hI := h.lower_first hA hE₁ hI
  lower_second _ hI := h.lower_second hC hE₂ hI

/-- A space with such an identification is a horizontal fusion. -/
theorem IsHorizontalFusionUnitary.isHorizontalFusion (h : IsHorizontalFusionUnitary φ ψ L G U) :
    Sector.IsHorizontalFusion φ ψ H K L :=
  ⟨G, U, h.white, h.black, h.upper_first, h.upper_second, h.lower_first, h.lower_second⟩

/-- **A Connes fusion with fused halves is a horizontal fusion**, between conformal nets and for
defects. -/
theorem _root_.ConformalNet.Sector.HasFusedHalves.isHorizontalFusion
    (h : Sector.HasFusedHalves φ ψ H K L) (hA : A.IsConformal) (hC : C.IsConformal)
    (hD₁ : D₁.IsDefect) (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) :
    Sector.IsHorizontalFusion φ ψ H K L := by
  obtain ⟨G, U, hU⟩ := h
  exact (isHorizontalFusionUnitary_of_halves hU hA hC hD₁ hD₂ hE₁ hE₂).isHorizontalFusion

/-- **The horizontal fusion of two sectors** between defects exists. -/
theorem exists_horizontalFusion (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂) (hD₁ : D₁.IsDefect)
    (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) (hF₁ : F₁.IsDefect)
    (hF₂ : F₂.IsDefect) (H : Sector D₁ E₁) (K : Sector D₂ E₂) :
    ∃ L : Sector F₁ F₂, Sector.IsHorizontalFusion φ ψ H K L :=
  (exists_hasFusedHalves hA hB hC φ ψ hD₁ hD₂ hE₁ hE₂ hF₁ hF₂ H K).imp fun _ h =>
    h.isHorizontalFusion hA hC hD₁ hD₂ hE₁ hE₂

end FieldTheoryResults.ConformalNets

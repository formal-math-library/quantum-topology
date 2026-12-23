/-
Realisations of horizontal fusions of sectors.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFusion

/-!
# Realisations of horizontal fusions

A horizontal fusion is realised on every gluing of the two sectors. In a realisation white
intervals act on the first and black intervals on the second factor, and every interval around a
defect point inside a half acts through its two continued parts.

## Main results

* `FieldTheoryResults.ConformalNets.IsRealisedBy.exists_transport`: realisations on any gluing.
* `FieldTheoryResults.ConformalNets.IsRealisedBy.white`, `FieldTheoryResults.ConformalNets.IsRealisedBy.black`: the
  monochrome intervals.
-/

open VonNeumannAlgebra ConformalNet Set

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval FusionAxioms

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ : BicolouredNet A C} {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {G : Sector.Gluing H K} {U : G.space ≃ₗᵢ[ℂ] L.space}

/-- **A horizontal fusion is realised on every gluing.** -/
theorem IsRealisedBy.exists_transport (h : IsRealisedBy φ ψ G L U) (G' : Sector.Gluing H K) :
    ∃ U', IsRealisedBy φ ψ G' L U' := by
  obtain ⟨e, he₁, he₂⟩ := G.exists_transport_both G' (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
  exact ⟨e.symm.trans U, fun x => he₁ _ _ _ (fun _ => rfl) (h.1 x),
    fun y => he₂ _ _ _ (fun _ => rfl) (h.2.1 y), fun x => he₁ _ _ _ (fun _ => rfl) (h.2.2.1 x),
    fun y => he₂ _ _ _ (fun _ => rfl) (h.2.2.2 y)⟩

/-- A horizontal fusion has a realisation on every gluing. -/
theorem exists_isRealisedBy (h : Sector.IsHorizontalFusion φ ψ H K L) (G' : Sector.Gluing H K) :
    ∃ U', IsRealisedBy φ ψ G' L U' := by
  obtain ⟨G, U, hU⟩ := h.hasFusedHalves
  exact hU.exists_transport G'

/-- A representation of the sector pulled back to the gluing is normal. -/
theorem isNormalMap_pulled {M : VonNeumannAlgCat.{0}} (U : G.space ≃ₗᵢ[ℂ] L.space)
    (π : M.Elements →⋆ₐ[ℂ] (L.space →L[ℂ] L.space)) (hπ : IsNormalMap fun x => π x) :
    IsNormalMap fun x => U.symm.conjStarAlgEquiv (π x) := by
  have h := hπ.compress (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)
    U.toLinearIsometry.norm_toContinuousLinearMap_le
  rwa [U.adjoint_eq_symm] at h

/-- A part of the upper half acts on the first factor through its continuation. -/
theorem IsRealisedBy.upper_left (h : IsRealisedBy φ ψ G L U) {I : BiInterval} (hI : I.IsUpper)
    (h₁ : -1 ≤ I.lo) (h₂ : I.hi ≤ 1) (x : (D₁.alg I.leftPart).Elements) :
    G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) x)
      (U.symm.conjStarAlgEquiv (L.upper I hI (φ.left I x))) := by
  let f : Emb I standard := Emb.incl h₁ h₂
  let f' : Emb I.leftPart standard.leftPart := Emb.incl h₁ le_rfl
  have hf : IsLeftContinuation f f' := fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
  have hx := h.1 (D₁.map f' x)
  rw [φ.left_natural f f' hf] at hx
  rw [← L.upper_incl hI isUpper_standard h₁ h₂,
    ← H.upper_incl (IsUpper.leftPart hI) BiInterval.isUpper_leftPart h₁ le_rfl]
  exact hx

/-- A part of the upper half acts on the second factor through its continuation. -/
theorem IsRealisedBy.upper_right (h : IsRealisedBy φ ψ G L U) {I : BiInterval} (hI : I.IsUpper)
    (h₁ : -1 ≤ I.lo) (h₂ : I.hi ≤ 1) (y : (D₂.alg I.rightPart).Elements) :
    G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) y)
      (U.symm.conjStarAlgEquiv (L.upper I hI (φ.right I y))) := by
  let f : Emb I standard := Emb.incl h₁ h₂
  let f' : Emb I.rightPart standard.rightPart := Emb.incl le_rfl h₂
  have hf : IsRightContinuation f f' := fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
  have hy := h.2.1 (D₂.map f' y)
  rw [φ.right_natural f f' hf] at hy
  rw [← L.upper_incl hI isUpper_standard h₁ h₂,
    ← K.upper_incl (IsUpper.rightPart hI) BiInterval.isUpper_rightPart le_rfl h₂]
  exact hy

/-- A part of the lower half acts on the first factor through its continuation. -/
theorem IsRealisedBy.lower_left (h : IsRealisedBy φ ψ G L U) {I : BiInterval} (hI : I.IsLower)
    (h₁ : -1 ≤ I.lo) (h₂ : I.hi ≤ 1) (x : (E₁.alg I.leftPart).Elements) :
    G.ActsOnFirst (H.lower _ (IsLower.leftPart hI) x)
      (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.left I x))) := by
  let f : Emb I standard.reverse := Emb.incl h₁ h₂
  let f' : Emb I.leftPart standard.reverse.leftPart := Emb.incl h₁ le_rfl
  have hf : IsLeftContinuation f f' := fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
  have hx := h.2.2.1 (E₁.map f' x)
  rw [ψ.left_natural f f' hf] at hx
  rw [← L.lower_incl hI isLower_standard_reverse h₁ h₂,
    ← H.lower_incl (IsLower.leftPart hI) isLower_leftPart h₁ le_rfl]
  exact hx

/-- A part of the lower half acts on the second factor through its continuation. -/
theorem IsRealisedBy.lower_right (h : IsRealisedBy φ ψ G L U) {I : BiInterval} (hI : I.IsLower)
    (h₁ : -1 ≤ I.lo) (h₂ : I.hi ≤ 1) (y : (E₂.alg I.rightPart).Elements) :
    G.ActsOnSecond (K.lower _ (IsLower.rightPart hI) y)
      (U.symm.conjStarAlgEquiv (L.lower I hI (ψ.right I y))) := by
  let f : Emb I standard.reverse := Emb.incl h₁ h₂
  let f' : Emb I.rightPart standard.reverse.rightPart := Emb.incl le_rfl h₂
  have hf : IsRightContinuation f f' := fun x' => ⟨fun _ => rfl, fun y hy _ => hy.symm⟩
  have hy := h.2.2.2 (E₂.map f' y)
  rw [ψ.right_natural f f' hf] at hy
  rw [← L.lower_incl hI isLower_standard_reverse h₁ h₂,
    ← K.lower_incl (IsLower.rightPart hI) isLower_rightPart le_rfl h₂]
  exact hy

/-- **White intervals act on the first factor.** -/
theorem IsRealisedBy.white (h : IsRealisedBy φ ψ G L U) (hA : A.IsConformal) (J : Interval)
    (hJ : J.IsWhite) (z : (A.alg J).Elements) :
    G.ActsOnFirst (H.white J hJ z) (U.symm.conjStarAlgEquiv (L.white J hJ z)) := by
  have hc : ∀ (P : Interval) (hP : P.IsWhite) w y,
      H.white P hP w ∘L (H.firstBimodule.right y).unop =
        (H.firstBimodule.right y).unop ∘L H.white P hP w :=
    fun P hP w y => H.white_black_comm hP isBlack_gluingBlack w _
  obtain ⟨π, hπ, hπ'⟩ := G.product.exists_rep_first (H.white J hJ) (H.white_normal J hJ) (hc J hJ)
  let ρ : (A.alg J).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp (L.white J hJ)
  have hρ : IsNormalMap fun x => ρ x := isNormalMap_pulled U _ (L.white_normal J hJ)
  -- pieces inside the halves
  have piece : ∀ (P : Interval) (hP : P.IsWhite), -1 ≤ P.lo ∨ P.hi ≤ -1 → ∀ w,
      G.ActsOnFirst (H.white P hP w) (U.symm.conjStarAlgEquiv (L.white P hP w)) := by
    intro P hP hh w
    rcases hh with hlo | hhi
    · have hw := h.1 (D₁.white (WhiteEmb.incl (I := standard.leftPart) hlo hP.2) w)
      rw [H.upper_white hP BiInterval.isUpper_leftPart hlo,
        show WhiteEmb.incl (I := standard.leftPart) hlo hP.2 =
          inLeftPart (WhiteEmb.incl (I := standard) hlo hP.2) from rfl,
        ← white_eq φ, L.upper_white hP isUpper_standard hlo] at hw
      exact hw
    · have hlo : (-1 : ℝ) ≤ -2 - P.hi := by linarith
      have hw := h.2.2.1 (E₁.white (WhiteEmb.below (I := standard.reverse.leftPart) hP.1 hlo) w)
      rw [H.lower_white hP isLower_leftPart hlo,
        show WhiteEmb.below (I := standard.reverse.leftPart) hP.1 hlo =
          inLeftPart (WhiteEmb.below (I := standard.reverse) hP.1 hlo) from rfl,
        ← white_eq ψ, L.lower_white hP isLower_standard_reverse hlo] at hw
      exact hw
  have eq_piece : ∀ (P : Interval) (h₁ : J.lo ≤ P.lo) (h₂ : P.hi ≤ J.hi),
      -1 ≤ P.lo ∨ P.hi ≤ -1 → ∀ w,
        π (A.map (Interval.Emb.incl h₁ h₂) w) = ρ (A.map (Interval.Emb.incl h₁ h₂) w) := by
    intro P h₁ h₂ hh w
    have hP : P.IsWhite := ⟨hJ.1.trans_le h₁, h₂.trans_lt hJ.2⟩
    refine G.actsOnFirst_unique (a := H.white P hP w) (comp_mem_boundedVectors G (hc P hP w)) ?_ ?_
    · intro ξ ξ' η he
      exact hπ' _ ξ ξ' η (he.trans (congrArg
        (fun T : H.space →L[ℂ] H.space => T ∘L (ξ.1 : G.std.space →L[ℂ] H.space))
          (H.white_incl hP hJ h₁ h₂ w).symm))
    · show G.ActsOnFirst _ (U.symm.conjStarAlgEquiv (L.white J hJ _))
      rw [L.white_incl hP hJ h₁ h₂]
      exact piece P hP hh w
  have hall : π z = ρ z := by
    by_cases hlo : -1 ≤ J.lo
    · have e := eq_piece J le_rfl le_rfl (Or.inl hlo) z
      rwa [show Interval.Emb.incl (I := J) (J := J) le_rfl le_rfl = Interval.Emb.id J from rfl,
        A.map_id] at e
    by_cases hhi : J.hi ≤ -1
    · have e := eq_piece J le_rfl le_rfl (Or.inr hhi) z
      rwa [show Interval.Emb.incl (I := J) (J := J) le_rfl le_rfl = Interval.Emb.id J from rfl,
        A.map_id] at e
    push Not at hlo hhi
    let P : Interval := ⟨J.lo, -1, hlo⟩
    let Q : Interval := ⟨-1, J.hi, hhi⟩
    have e := Sector.comp_eq_of_generated (M := A.alg J) hπ hρ (A.map_star _) (A.map_star _)
      (hA.strongAdditivity (Interval.Emb.incl (I := P) (J := J) (le_refl J.lo) hhi.le)
        (Interval.Emb.incl (I := Q) (J := J) hlo.le (le_refl J.hi)) (by
          rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
          exact Icc_union_Icc_eq_Icc hlo.le hhi.le)) (1 : G.space →L[ℂ] G.space)
      (fun x => (one_mul _).trans ((eq_piece P le_rfl hhi.le (Or.inr le_rfl) x).trans
        (mul_one _).symm))
      (fun x => (one_mul _).trans ((eq_piece Q hlo.le le_rfl (Or.inl le_rfl) x).trans
        (mul_one _).symm)) z
    exact ((one_mul _).symm.trans (e.trans (mul_one _)))
  show G.ActsOnFirst _ (ρ z)
  rw [← hall]
  exact fun ξ ξ' η he => hπ' z ξ ξ' η he

/-- **Black intervals act on the second factor.** -/
theorem IsRealisedBy.black (h : IsRealisedBy φ ψ G L U) (hC : C.IsConformal) (J : Interval)
    (hJ : J.IsBlack) (z : (C.alg J).Elements) :
    G.ActsOnSecond (K.black J hJ z) (U.symm.conjStarAlgEquiv (L.black J hJ z)) := by
  obtain ⟨π, hπ, hπ'⟩ := G.product.exists_rep_second (K.black J hJ) (K.black_normal J hJ)
    fun w n => (K.white_black_comm isWhite_gluingWhite hJ _ w).symm
  let ρ : (C.alg J).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp (L.black J hJ)
  have hρ : IsNormalMap fun x => ρ x := isNormalMap_pulled U _ (L.black_normal J hJ)
  -- pieces inside the halves
  have piece : ∀ (P : Interval) (hP : P.IsBlack), P.hi ≤ 1 ∨ 1 ≤ P.lo → ∀ w,
      G.ActsOnSecond (K.black P hP w) (U.symm.conjStarAlgEquiv (L.black P hP w)) := by
    intro P hP hh w
    rcases hh with hhi | hlo
    · have hw := h.2.1 (D₂.black (BlackEmb.incl (I := standard.rightPart) hP.1 hhi) w)
      rw [K.upper_black hP BiInterval.isUpper_rightPart hhi,
        show BlackEmb.incl (I := standard.rightPart) hP.1 hhi =
          inRightPart (BlackEmb.incl (I := standard) hP.1 hhi) from rfl,
        ← black_eq φ, L.upper_black hP isUpper_standard hhi] at hw
      exact hw
    · have hhi : 2 - P.lo ≤ (1 : ℝ) := by linarith
      have hw := h.2.2.2 (E₂.black (BlackEmb.below (I := standard.reverse.rightPart) hP.2 hhi) w)
      rw [K.lower_black hP isLower_rightPart hhi,
        show BlackEmb.below (I := standard.reverse.rightPart) hP.2 hhi =
          inRightPart (BlackEmb.below (I := standard.reverse) hP.2 hhi) from rfl,
        ← black_eq ψ, L.lower_black hP isLower_standard_reverse hhi] at hw
      exact hw
  have eq_piece : ∀ (P : Interval) (h₁ : J.lo ≤ P.lo) (h₂ : P.hi ≤ J.hi),
      P.hi ≤ 1 ∨ 1 ≤ P.lo → ∀ w,
        π (C.map (Interval.Emb.incl h₁ h₂) w) = ρ (C.map (Interval.Emb.incl h₁ h₂) w) := by
    intro P h₁ h₂ hh w
    have hP : P.IsBlack := ⟨hJ.1.trans_le h₁, h₂.trans_lt hJ.2⟩
    refine G.actsOnSecond_unique (b := K.black P hP w) ?_ ?_
    · intro ξ η
      exact (hπ' _ ξ η).trans (congrArg
        (fun T : K.space →L[ℂ] K.space => G.product.tmul ξ (T η)) (K.black_incl hP hJ h₁ h₂ w))
    · show G.ActsOnSecond _ (U.symm.conjStarAlgEquiv (L.black J hJ _))
      rw [L.black_incl hP hJ h₁ h₂]
      exact piece P hP hh w
  have hall : π z = ρ z := by
    by_cases hhi : J.hi ≤ 1
    · have e := eq_piece J le_rfl le_rfl (Or.inl hhi) z
      rwa [show Interval.Emb.incl (I := J) (J := J) le_rfl le_rfl = Interval.Emb.id J from rfl,
        C.map_id] at e
    by_cases hlo : 1 ≤ J.lo
    · have e := eq_piece J le_rfl le_rfl (Or.inr hlo) z
      rwa [show Interval.Emb.incl (I := J) (J := J) le_rfl le_rfl = Interval.Emb.id J from rfl,
        C.map_id] at e
    push Not at hlo hhi
    let P : Interval := ⟨J.lo, 1, hlo⟩
    let Q : Interval := ⟨1, J.hi, hhi⟩
    have e := Sector.comp_eq_of_generated (M := C.alg J) hπ hρ (C.map_star _) (C.map_star _)
      (hC.strongAdditivity (Interval.Emb.incl (I := P) (J := J) (le_refl J.lo) hhi.le)
        (Interval.Emb.incl (I := Q) (J := J) hlo.le (le_refl J.hi)) (by
          rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
          exact Icc_union_Icc_eq_Icc hlo.le hhi.le)) (1 : G.space →L[ℂ] G.space)
      (fun x => (one_mul _).trans ((eq_piece P le_rfl hhi.le (Or.inl le_rfl) x).trans
        (mul_one _).symm))
      (fun x => (one_mul _).trans ((eq_piece Q hlo.le le_rfl (Or.inr le_rfl) x).trans
        (mul_one _).symm)) z
    exact ((one_mul _).symm.trans (e.trans (mul_one _)))
  show G.ActsOnSecond _ (ρ z)
  rw [← hall]
  exact fun ξ η => hπ' z ξ η

end FieldTheoryResults.ConformalNets

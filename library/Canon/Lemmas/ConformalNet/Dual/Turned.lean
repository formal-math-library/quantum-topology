/-
Sectors turned upside down.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic
import Canon.Lemmas.ConformalNet.ElementAlgebra
import Canon.Lemmas.ConformalNet.ActionCoe

/-!
# Sectors turned upside down

Exchanging the two defect points of the circle reverses its orientation, so a sector from `D` to
`E` gives one from `E` to `D` on the conjugate Hilbert space: an interval acts by the transpose of
the action of its reflection. The transpose is taken with respect to an antiunitary involution of
the space, which keeps the space and all its instances.

## Main definitions

* `ConformalNet.Sector.turned`: the sector upside down.

## Main results

* `ConformalNet.Sector.turned_upper`, `ConformalNet.Sector.turned_lower`: the two halves are
  exchanged.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instElementsSemiring instElementsAlgebra

attribute [local instance] ConformalNet.actionCoe

section TransposedHom

variable {M N : VonNeumannAlgCat.{0}} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {p : Prop} {j : K ≃ₗᵢ⋆[ℂ] K} (hj : ∀ v, j (j v) = v)

/-- A representation after an antihomomorphism, transposed: again a representation. -/
def transposedHom (π : N.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) (φ : M.Elements →ₗ[ℂ] N.Elements)
    (h : IsOrientedHom p φ) (hp : ¬ p) : M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun x := transpose j (π (φ x))
  map_one' := (congrArg (fun z => transpose j (π z)) h.map_one).trans
    ((congrArg (transpose j) π.map_one').trans (transpose_one hj))
  map_mul' x y := (congrArg (fun z => transpose j (π z)) (h.map_mul_rev hp x y)).trans
    ((congrArg (transpose j) (π.map_mul' _ _)).trans (transpose_mul hj _ _))
  map_zero' := (congrArg (fun z => transpose j (π z)) φ.map_zero).trans
    ((congrArg (transpose j) π.map_zero').trans (map_zero (transpose j)))
  map_add' x y := (congrArg (fun z => transpose j (π z)) (φ.map_add' x y)).trans
    ((congrArg (transpose j) (π.map_add' _ _)).trans (map_add (transpose j) _ _))
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h.map_one,
      map_smul, map_one, map_smul, transpose_one hj]
  map_star' x := (congrArg (fun z => transpose j (π z)) (h.map_star x)).trans
    ((congrArg (transpose j) (π.map_star' _)).trans (transpose_star hj _))

/-- A transposed representation is normal. -/
theorem isNormalMap_transposedHom (π : N.Elements →⋆ₐ[ℂ] (K →L[ℂ] K))
    (φ : M.Elements →ₗ[ℂ] N.Elements) (h : IsOrientedHom p φ) (hp : ¬ p)
    (hπ : IsNormalMap fun z => π z) : IsNormalMap fun x => transposedHom hj π φ h hp x :=
  IsNormalMap.transpose hj (isNormalMap_comp (φ := fun x => φ x) (π := fun z => π z) h.normal hπ)

end TransposedHom

namespace Interval

variable {J K : Interval}

/-- The mirror image of an interval of the white half about `-1`. -/
def mirrorAtWhite (J : Interval) : Interval := ⟨-2 - J.hi, -2 - J.lo, by linarith [J.lt]⟩

/-- The mirror image of an interval of the black half about `1`. -/
def mirrorAtBlack (J : Interval) : Interval := ⟨2 - J.hi, 2 - J.lo, by linarith [J.lt]⟩

/-- The mirror image of a white interval is white. -/
theorem IsWhite.mirrorAtWhite (h : J.IsWhite) : J.mirrorAtWhite.IsWhite :=
  ⟨by show (-2 : ℝ) < -2 - J.hi; linarith [h.2], by show -2 - J.lo < 0; linarith [h.1]⟩

/-- The mirror image of a black interval is black. -/
theorem IsBlack.mirrorAtBlack (h : J.IsBlack) : J.mirrorAtBlack.IsBlack :=
  ⟨by show 0 < 2 - J.hi; linarith [h.2], by show 2 - J.lo < 2; linarith [h.1]⟩

/-- An interval onto its mirror image about `-1`. -/
def toMirrorAtWhite (J : Interval) : Emb J J.mirrorAtWhite :=
  Emb.reflect (-2) le_rfl le_rfl

/-- An interval onto its mirror image about `1`. -/
def toMirrorAtBlack (J : Interval) : Emb J J.mirrorAtBlack :=
  Emb.reflect 2 le_rfl le_rfl

/-- The mirror at `-1` reverses the orientation. -/
theorem not_isPreserving_toMirrorAtWhite (J : Interval) : ¬ J.toMirrorAtWhite.IsPreserving :=
  Emb.not_isPreserving_reflect (-2 : ℝ) le_rfl le_rfl

/-- The mirror at `1` reverses the orientation. -/
theorem not_isPreserving_toMirrorAtBlack (J : Interval) : ¬ J.toMirrorAtBlack.IsPreserving :=
  Emb.not_isPreserving_reflect (2 : ℝ) le_rfl le_rfl

/-- The mirror at `-1` carries inclusions to inclusions. -/
theorem toMirrorAtWhite_comp_incl (h₁ : K.lo ≤ J.lo) (h₂ : J.hi ≤ K.hi) :
    K.toMirrorAtWhite.comp (Emb.incl h₁ h₂) =
      (Emb.incl (I := J.mirrorAtWhite) (J := K.mirrorAtWhite) (sub_le_sub_left h₂ _)
        (sub_le_sub_left h₁ _)).comp J.toMirrorAtWhite := rfl

/-- The mirror at `1` carries inclusions to inclusions. -/
theorem toMirrorAtBlack_comp_incl (h₁ : K.lo ≤ J.lo) (h₂ : J.hi ≤ K.hi) :
    K.toMirrorAtBlack.comp (Emb.incl h₁ h₂) =
      (Emb.incl (I := J.mirrorAtBlack) (J := K.mirrorAtBlack) (sub_le_sub_left h₂ _)
        (sub_le_sub_left h₁ _)).comp J.toMirrorAtBlack := rfl

end Interval

namespace BiInterval

variable {I : BiInterval} {J : Interval}

/-- An interval around the upper point, with the other orientation, is one around the lower. -/
theorem IsUpper.isLower_reverse (h : I.IsUpper) : I.reverse.IsLower :=
  ⟨by show (!I.positive) = false; simp [h.1], h.2.1, h.2.2⟩

/-- An interval around the lower point, with the other orientation, is one around the upper. -/
theorem IsLower.isUpper_reverse (h : I.IsLower) : I.reverse.IsUpper :=
  ⟨by show (!I.positive) = true; simp [h.1], h.2.1, h.2.2⟩

/-- A white interval seen from below, after exchanging the two defect points. -/
theorem flip_compWhite_incl (h₁ : -2 < J.mirrorAtWhite.lo) (h : I.lo ≤ J.lo) (h' : J.hi < 0)
    (h'' : I.reverse.lo ≤ -2 - J.mirrorAtWhite.hi) :
    I.flip.compWhite (WhiteEmb.incl h h') =
      (WhiteEmb.below (I := I.reverse) h₁ h'').comp J.toMirrorAtWhite :=
  WhiteEmb.ext (funext fun x => Subtype.ext (sub_sub_cancel (-2 : ℝ) (x : ℝ)).symm)

/-- A black interval seen from below, after exchanging the two defect points. -/
theorem flip_compBlack_incl (h₁ : J.mirrorAtBlack.hi < 2) (h : 0 < J.lo) (h' : J.hi ≤ I.hi)
    (h'' : 2 - J.mirrorAtBlack.lo ≤ I.reverse.hi) :
    I.flip.compBlack (BlackEmb.incl h h') =
      (BlackEmb.below (I := I.reverse) h₁ h'').comp J.toMirrorAtBlack :=
  BlackEmb.ext (funext fun x => Subtype.ext (sub_sub_cancel (2 : ℝ) (x : ℝ)).symm)

/-- A white interval seen from above, after exchanging the two defect points. -/
theorem flip_compWhite_below (h₁ : -2 < J.lo) (h : I.lo ≤ -2 - J.hi)
    (h' : J.mirrorAtWhite.hi < 0) (h'' : I.reverse.lo ≤ J.mirrorAtWhite.lo) :
    I.flip.compWhite (WhiteEmb.below h₁ h) =
      (WhiteEmb.incl (I := I.reverse) h'' h').comp J.toMirrorAtWhite :=
  WhiteEmb.ext (funext fun _ => Subtype.ext rfl)

/-- A black interval seen from above, after exchanging the two defect points. -/
theorem flip_compBlack_below (h₁ : J.hi < 2) (h : 2 - J.lo ≤ I.hi)
    (h' : 0 < J.mirrorAtBlack.lo) (h'' : J.mirrorAtBlack.hi ≤ I.reverse.hi) :
    I.flip.compBlack (BlackEmb.below h₁ h) =
      (BlackEmb.incl (I := I.reverse) h' h'').comp J.toMirrorAtBlack :=
  BlackEmb.ext (funext fun _ => Subtype.ext rfl)

/-- Exchanging orientations commutes with inclusions. -/
theorem flip_comp_incl {K : BiInterval} (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi) :
    K.flip.comp (Emb.incl h₁ h₂) =
      (Emb.incl (I := I.reverse) (J := K.reverse) h₁ h₂).comp I.flip := rfl

end BiInterval

namespace Sector

variable {A B : Net} {D E : BicolouredNet A B} (H : Sector D E) {j : H.space ≃ₗᵢ⋆[ℂ] H.space}
  (hj : ∀ v, j (j v) = v)

/-- The sector turned upside down, on the same space, an interval acting by the transpose of the
action of its mirror image. -/
def turned : Sector E D where
  space := H.space
  white J h := transposedHom hj (H.white _ h.mirrorAtWhite) (A.map J.toMirrorAtWhite)
    (A.isOrientedHom _) J.not_isPreserving_toMirrorAtWhite
  black J h := transposedHom hj (H.black _ h.mirrorAtBlack) (B.map J.toMirrorAtBlack)
    (B.isOrientedHom _) J.not_isPreserving_toMirrorAtBlack
  upper I h := transposedHom hj (H.lower _ h.isLower_reverse) (E.map I.flip) (E.map_oriented _)
    I.not_isPreserving_flip
  lower I h := transposedHom hj (H.upper _ h.isUpper_reverse) (D.map I.flip) (D.map_oriented _)
    I.not_isPreserving_flip
  white_normal _ _ := isNormalMap_transposedHom hj _ _ _ _ (H.white_normal _ _)
  black_normal _ _ := isNormalMap_transposedHom hj _ _ _ _ (H.black_normal _ _)
  upper_normal _ _ := isNormalMap_transposedHom hj _ _ _ _ (H.lower_normal _ _)
  lower_normal _ _ := isNormalMap_transposedHom hj _ _ _ _ (H.upper_normal _ _)
  white_incl {J K} hJ hK h₁ h₂ x := congrArg (transpose j) <| by
    show H.white _ _ (A.map _ (A.map _ x)) = H.white _ _ (A.map _ x)
    rw [← A.map_comp, Interval.toMirrorAtWhite_comp_incl, A.map_comp]
    exact H.white_incl _ _ _ _ _
  black_incl {J K} hJ hK h₁ h₂ x := congrArg (transpose j) <| by
    show H.black _ _ (B.map _ (B.map _ x)) = H.black _ _ (B.map _ x)
    rw [← B.map_comp, Interval.toMirrorAtBlack_comp_incl, B.map_comp]
    exact H.black_incl _ _ _ _ _
  upper_incl {I K} hI hK h₁ h₂ x := congrArg (transpose j) <| by
    show H.lower _ _ (E.map _ (E.map _ x)) = H.lower _ _ (E.map _ x)
    rw [← E.map_comp, BiInterval.flip_comp_incl, E.map_comp]
    exact H.lower_incl _ _ _ _ _
  lower_incl {I K} hI hK h₁ h₂ x := congrArg (transpose j) <| by
    show H.upper _ _ (D.map _ (D.map _ x)) = H.upper _ _ (D.map _ x)
    rw [← D.map_comp, BiInterval.flip_comp_incl, D.map_comp]
    exact H.upper_incl _ _ _ _ _
  upper_white {J I} hJ hI h x := congrArg (transpose j) <| by
    have h' : I.reverse.lo ≤ -2 - J.mirrorAtWhite.hi := h.trans (sub_sub_cancel _ _).ge
    show H.lower _ _ (E.map _ (E.white _ x)) = H.white _ _ (A.map _ x)
    rw [← E.map_white, BiInterval.flip_compWhite_incl hJ.mirrorAtWhite.1 h hJ.2 h', E.white_comp]
    exact H.lower_white _ _ _ _
  upper_black {J I} hJ hI h x := congrArg (transpose j) <| by
    have h' : 2 - J.mirrorAtBlack.lo ≤ I.reverse.hi := (sub_sub_cancel _ _).le.trans h
    show H.lower _ _ (E.map _ (E.black _ x)) = H.black _ _ (B.map _ x)
    rw [← E.map_black, BiInterval.flip_compBlack_incl hJ.mirrorAtBlack.2 hJ.1 h h', E.black_comp]
    exact H.lower_black _ _ _ _
  lower_white {J I} hJ hI h x := congrArg (transpose j) <| by
    show H.upper _ _ (D.map _ (D.white _ x)) = H.white _ _ (A.map _ x)
    rw [← D.map_white,
      BiInterval.flip_compWhite_below hJ.1 h hJ.mirrorAtWhite.2 h, D.white_comp]
    exact H.upper_white _ _ _ _
  lower_black {J I} hJ hI h x := congrArg (transpose j) <| by
    show H.upper _ _ (D.map _ (D.black _ x)) = H.black _ _ (B.map _ x)
    rw [← D.map_black,
      BiInterval.flip_compBlack_below hJ.2 h hJ.mirrorAtBlack.1 h, D.black_comp]
    exact H.upper_black _ _ _ _
  white_white_comm hJ hK h _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.white_white_comm hK.mirrorAtWhite hJ.mirrorAtWhite (sub_le_sub_left h _) _ _).symm
  black_black_comm hJ hK h _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.black_black_comm hK.mirrorAtBlack hJ.mirrorAtBlack (sub_le_sub_left h _) _ _).symm
  white_black_comm hJ hK _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.white_black_comm hJ.mirrorAtWhite hK.mirrorAtBlack _ _)
  white_upper_comm {J I} hJ hI h _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.white_lower_comm hJ.mirrorAtWhite hI.isLower_reverse
      ((sub_sub_cancel _ _).le.trans h) _ _)
  black_upper_comm {J I} hJ hI h _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.black_lower_comm hJ.mirrorAtBlack hI.isLower_reverse
      (h.trans (sub_sub_cancel _ _).ge) _ _)
  white_lower_comm {J I} hJ hI h _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.white_upper_comm hJ.mirrorAtWhite hI.isUpper_reverse h _ _)
  black_lower_comm {J I} hJ hI h _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.black_upper_comm hJ.mirrorAtBlack hI.isUpper_reverse h _ _)
  upper_lower_comm {I K} hI hK h₁ h₂ _ _ := VonNeumannAlgebra.transpose_comm hj
    (H.upper_lower_comm hK.isUpper_reverse hI.isLower_reverse
      ((add_comm K.hi I.hi).trans_le h₁) (h₂.trans_eq (add_comm I.lo K.lo)) _ _).symm

/-- The upper half of the turned sector is the lower half, transposed. -/
theorem turned_upper (I : BiInterval) (h : I.IsUpper) (x : (E.alg I).Elements) :
    (H.turned hj).upper I h x = transpose j (H.lower _ h.isLower_reverse (E.map I.flip x)) := rfl

/-- The lower half of the turned sector is the upper half, transposed. -/
theorem turned_lower (I : BiInterval) (h : I.IsLower) (x : (D.alg I).Elements) :
    (H.turned hj).lower I h x = transpose j (H.upper _ h.isUpper_reverse (D.map I.flip x)) := rfl

end Sector

end ConformalNet

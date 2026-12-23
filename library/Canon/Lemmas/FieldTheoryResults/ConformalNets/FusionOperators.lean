/-
The operators of two defects on a horizontal fusion, and the unitaries that move them.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.FirstFactorRep
import Canon.Lemmas.VonNeumann.ConnesFusion.SecondFactorRep
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperatorMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMoving

/-!
# Operators of two defects on a fusion of sectors

On the horizontal fusion of a sector over `D` and one over `E` the continued upper halves act
from the two factors.  Two pairs of embeddings of parts into them that differ only away from the
gluing are conjugate by a unitary made of a white interval of the first and a black interval of
the second sector.

## Main results

* `FieldTheoryResults.ConformalNets.leftOp`, `rightOp`: the two actions.
* `FieldTheoryResults.ConformalNets.exists_mover`: the unitary.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval (standard isUpper_leftPart isUpper_rightPart)

variable {A B C : Net} {D D₂ : BicolouredNet A B} {E E₂ : BicolouredNet B C}
  {H : Sector D D₂} {K : Sector E E₂} (G : Sector.Gluing H K)

/-- The continued upper half of the first defect on a fusion of sectors. -/
def leftOp : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
  G.product.toBimodule.left

/-- The first action is normal. -/
theorem isNormalMap_leftOp : IsNormalMap fun x => leftOp G x := G.product.toBimodule.left_normal

/-- The first action is `x ⊠ 1`. -/
theorem actsOnFirst_leftOp (x : (D.alg standard.leftPart).Elements) :
    G.ActsOnFirst (H.upper _ isUpper_leftPart x) (leftOp G x) :=
  fun ξ ξ' η h => G.product.left_tmul x ξ ξ' η h

/-- The continued upper half of the second sector commutes with the gluing interval. -/
theorem exists_rightOp :
    ∃ Φ : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space),
      IsNormalMap (fun y => Φ y) ∧ ∀ y, G.ActsOnSecond (K.upper _ isUpper_rightPart y) (Φ y) := by
  obtain ⟨Φ, hn, hΦ⟩ := G.product.exists_rep_second (K.upper _ isUpper_rightPart)
    (K.upper_normal _ _) fun y n =>
      (K.white_upper_comm isWhite_gluingWhite isUpper_rightPart
        (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) _ y).symm
  exact ⟨Φ, hn, fun y ξ η => hΦ y ξ η⟩

/-- The continued upper half of the second defect on a fusion of sectors. -/
def rightOp : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
  (exists_rightOp G).choose

/-- The second action is normal. -/
theorem isNormalMap_rightOp : IsNormalMap fun y => rightOp G y := (exists_rightOp G).choose_spec.1

/-- The second action is `1 ⊠ y`. -/
theorem actsOnSecond_rightOp (y : (E.alg standard.rightPart).Elements) :
    G.ActsOnSecond (K.upper _ isUpper_rightPart y) (rightOp G y) :=
  (exists_rightOp G).choose_spec.2 y

/-- An embedding into an interval, read from the interval with the same coordinate and the
orientation of the target. -/
theorem map_flipBack_flip {I : BiInterval} (x : (D.alg I).Elements) :
    D.map (BicolouredNet.flipBack I) (D.map I.flip x) = x :=
  (D.map_comp _ _ x).symm.trans (D.map_id _ x)

/-- Moving the white part, whatever the orientation of the interval. -/
theorem exists_move_white' (hA : A.IsConformal) (hD : D.IsDefect) (H : Sector D D₂)
    {I W : BiInterval} (hW : W.IsUpper) (g₁ g₂ : BiInterval.Emb I W)
    (heq : ∀ x : I.toInterval.carrier, 0 ≤ (x : ℝ) → (g₁.toFun x : ℝ) = g₂.toFun x) :
    ∃ (J : Interval) (hJ : J.IsWhite) (u : (A.alg J).Elements), u ∈ unitary (A.alg J).Elements ∧
      ∀ x, H.white J hJ u * H.upper W hW (D.map g₁ x) =
        H.upper W hW (D.map g₂ x) * H.white J hJ u := by
  cases hI : I.positive
  · obtain ⟨J, hJ, u, hu, h⟩ := exists_move_white hA hD H (I := I.reverse)
      (show (!I.positive) = true by rw [hI]; rfl) hW (g₁.comp (BicolouredNet.flipBack I))
      (g₂.comp (BicolouredNet.flipBack I)) fun x hx => heq x hx
    refine ⟨J, hJ, u, hu, fun x => ?_⟩
    have hx := h (D.map I.flip x)
    rwa [D.map_comp, D.map_comp, map_flipBack_flip] at hx
  · exact exists_move_white hA hD H hI hW g₁ g₂ heq

/-- Moving the black part, whatever the orientation of the interval. -/
theorem exists_move_black' (hC : C.IsConformal) (hE : E.IsDefect) (K : Sector E E₂)
    {I W : BiInterval} (hW : W.IsUpper) (g₁ g₂ : BiInterval.Emb I W)
    (heq : ∀ x : I.toInterval.carrier, (x : ℝ) ≤ 0 → (g₁.toFun x : ℝ) = g₂.toFun x) :
    ∃ (J : Interval) (hJ : J.IsBlack) (u : (C.alg J).Elements), u ∈ unitary (C.alg J).Elements ∧
      ∀ x, K.black J hJ u * K.upper W hW (E.map g₁ x) =
        K.upper W hW (E.map g₂ x) * K.black J hJ u := by
  cases hI : I.positive
  · obtain ⟨J, hJ, u, hu, h⟩ := exists_move_black hC hE K (I := I.reverse)
      (show (!I.positive) = true by rw [hI]; rfl) hW (g₁.comp (BicolouredNet.flipBack I))
      (g₂.comp (BicolouredNet.flipBack I)) fun x hx => heq x hx
    refine ⟨J, hJ, u, hu, fun x => ?_⟩
    have hx := h (E.map I.flip x)
    rwa [E.map_comp, E.map_comp, map_flipBack_flip] at hx
  · exact exists_move_black hC hE K hI hW g₁ g₂ heq

/-- A star homomorphism carries a unitary to a unitary. -/
theorem apply_mem_unitary {M : VonNeumannAlgCat.{0}} {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (π : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
    {u : M.Elements} (hu : u ∈ unitary M.Elements) : π u ∈ unitary (X →L[ℂ] X) :=
  Unitary.mem_iff.2 ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem hu, map_one],
    by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem hu, map_one]⟩

/-- **The moving unitary.** Two embeddings of a part into the continued upper half of `D` that
agree on the continuation, and two into that of `E`, are conjugate on the fusion by one unitary. -/
theorem exists_mover (hA : A.IsConformal) (hC : C.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) {P Q : BiInterval} (l₁ l₂ : BiInterval.Emb P standard.leftPart)
    (r₁ r₂ : BiInterval.Emb Q standard.rightPart)
    (hl : ∀ x : P.toInterval.carrier, 0 ≤ (x : ℝ) → (l₁.toFun x : ℝ) = l₂.toFun x)
    (hr : ∀ x : Q.toInterval.carrier, (x : ℝ) ≤ 0 → (r₁.toFun x : ℝ) = r₂.toFun x) :
    ∃ V ∈ unitary (G.space →L[ℂ] G.space),
      (∀ x, V * leftOp G (D.map l₁ x) * star V = leftOp G (D.map l₂ x)) ∧
        ∀ y, V * rightOp G (E.map r₁ y) * star V = rightOp G (E.map r₂ y) := by
  obtain ⟨J, hJ, u, hu, hux⟩ := exists_move_white' hA hD H isUpper_leftPart l₁ l₂ hl
  obtain ⟨J', hJ', w, hw, hwy⟩ := exists_move_black' hC hE K isUpper_rightPart r₁ r₂ hr
  obtain ⟨Φ, -, hΦ⟩ := G.product.exists_rep_first (Q := (A.alg J).alg) (H.white J hJ)
    (H.white_normal J hJ) fun a y => H.white_black_comm hJ isBlack_gluingBlack a _
  obtain ⟨Ψ, -, hΨ⟩ := G.product.exists_rep_second (Q := (C.alg J').alg) (K.black J' hJ')
    (K.black_normal J' hJ') fun a n => (K.white_black_comm isWhite_gluingWhite hJ' _ a).symm
  let bvU : G.std.boundedVectors H.firstBimodule → G.std.boundedVectors H.firstBimodule := fun ξ =>
    G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H.firstBimodule) (H.white J hJ u)
      (fun y => H.white_black_comm hJ isBlack_gluingBlack u _) ξ
  let bvL : (D.alg standard.leftPart).Elements → G.std.boundedVectors H.firstBimodule →
      G.std.boundedVectors H.firstBimodule := fun z ξ =>
    ⟨_, Sector.upper_comp_mem_boundedVectors G z ξ⟩
  have hU : ∀ ξ η, Φ u (G.product.tmul ξ η) = G.product.tmul (bvU ξ) η :=
    fun ξ η => hΦ u ξ _ η rfl
  have hL : ∀ z ξ η, leftOp G z (G.product.tmul ξ η) = G.product.tmul (bvL z ξ) η :=
    fun z ξ η => actsOnFirst_leftOp G z ξ _ η rfl
  have hR : ∀ z ξ η, rightOp G z (G.product.tmul ξ η) =
      G.product.tmul ξ (K.upper _ isUpper_rightPart z η) :=
    fun z ξ η => actsOnSecond_rightOp G z ξ η
  have hUL : ∀ x, Φ u * leftOp G (D.map l₁ x) = leftOp G (D.map l₂ x) * Φ u := fun x =>
    G.product.ext_tmul fun ξ η => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hL, hU, hU, hL]
      refine congrArg (G.product.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
      exact DFunLike.congr_fun (hux x) (ξ.1 v)
  have hWR : ∀ y, Ψ w * rightOp G (E.map r₁ y) = rightOp G (E.map r₂ y) * Ψ w := fun y =>
    G.product.ext_tmul fun ξ η => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hR]
      refine (hΨ w ξ _).trans ((congrArg (G.product.tmul ξ) ?_).trans
        ((hR _ ξ _).symm.trans (congrArg (rightOp G (E.map r₂ y)) (hΨ w ξ η).symm)))
      exact DFunLike.congr_fun (hwy y) η
  have hUR : ∀ z, Φ u * rightOp G z = rightOp G z * Φ u := fun z =>
    G.product.ext_tmul fun ξ η => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hR, hU]
      exact (hU ξ _).trans (hR z _ η).symm
  have hWL : ∀ z, Ψ w * leftOp G z = leftOp G z * Ψ w := fun z =>
    G.product.ext_tmul fun ξ η => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hL, hΨ, hΨ, hL]
  have hu' : Φ u ∈ unitary (G.space →L[ℂ] G.space) := apply_mem_unitary Φ hu
  have hw' : Ψ w ∈ unitary (G.space →L[ℂ] G.space) := apply_mem_unitary Ψ hw
  refine ⟨Ψ w * Φ u, mul_mem hw' hu', fun x => ?_, fun y => ?_⟩
  · rw [mul_assoc (Ψ w), hUL, ← mul_assoc, hWL, mul_assoc (leftOp G _),
      mul_assoc (leftOp G _), Unitary.mul_star_self_of_mem (mul_mem hw' hu'), mul_one]
  · rw [mul_assoc (Ψ w), hUR, ← mul_assoc, hWR, mul_assoc (rightOp G _),
      mul_assoc (rightOp G _), Unitary.mul_star_self_of_mem (mul_mem hw' hu'), mul_one]

end FieldTheoryResults.ConformalNets

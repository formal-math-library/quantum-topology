/-
The two ribbon structures of the semion and their Gauss sums.
-/
import Canon.Lemmas.TensorCat.VecG.Conformed
import Canon.Lemmas.TensorCat.VecG.CharacterModular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SemionGaussSum
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# The two ribbon structures of the semion

The semion has the twist `i` on its generator; multiplied by the sign character it has the twist
`-i` and the dimension `-1` there.  Both are modular, with the Gauss sums `1 ± i` and `1 ∓ i`.
-/

noncomputable section

namespace DefectTQFT.SemionTwists

open CategoryTheory TensorCat
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

/-- The semion category. -/
abbrev Semion : Type 1 :=
  VecG ℂ (toCocycle VecG.semion)

/-- The sign character of the group with two elements. -/
def sign : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := VecG.zsign ℂ g.toAdd
  map_one' := VecG.zsign_zero ℂ
  map_mul' g h := by
    rw [toAdd_mul, VecG.zsign_add]

theorem sign_sq (g : Multiplicative (ZMod 2)) : sign g ^ 2 = 1 := by
  change VecG.zsign ℂ g.toAdd ^ 2 = 1
  rw [sq, ← VecG.zsign_add, CharTwo.add_self_eq_zero, VecG.zsign_zero]

/-- The twist of the unitary semion. -/
abbrev theta : 𝟭 Semion ≅ 𝟭 Semion :=
  VecG.twist VecG.semion

/-- The twist with the opposite sign on the generator. -/
abbrev flipped : 𝟭 Semion ≅ 𝟭 Semion :=
  VecG.twist VecG.semion ≪≫ VecG.charAut (toCocycle VecG.semion) sign

theorem isModular_theta : IsModular ℂ theta :=
  VecG.isModular_semion

theorem isModular_flipped : IsModular ℂ flipped := by
  refine (VecG.isModular_twist_trans_charAut_iff _ _ sign_sq).2 fun g hg => ?_
  rcases VecG.eq_one_or_eq_genTwo g with rfl | rfl
  · rfl
  · exfalso
    have h := congrArg Units.val (hg VecG.genTwo)
    rw [VecG.semion_braid, if_pos ⟨rfl, rfl⟩] at h
    simp [VecG.imagUnit] at h
    norm_num at h

theorem gaussSum_theta : gaussSum ℂ theta 1 = 1 + Complex.I ∧
    gaussSum ℂ theta (-1) = 1 - Complex.I := by
  rw [isModular_theta.1.gaussSum_eq, isModular_theta.1.gaussSum_eq, VecG.gaussSumAux_semion,
    VecG.gaussSumAux_semion]
  simp [sub_eq_add_neg]

theorem gaussSum_flipped : gaussSum ℂ flipped 1 = 1 - Complex.I ∧
    gaussSum ℂ flipped (-1) = 1 + Complex.I := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
  have hs : sign VecG.genTwo = -1 := VecG.zsign_one ℂ
  rw [isModular_flipped.1.gaussSum_eq, isModular_flipped.1.gaussSum_eq, gaussSumAux, gaussSumAux,
    VecG.finsum_simpleClass_twist_trans_charAut _ _ fun t d => t ^ ((1 : ℤˣ) : ℤ) * d ^ 2,
    VecG.finsum_simpleClass_twist_trans_charAut _ _ fun t d => t ^ ((-1 : ℤˣ) : ℤ) * d ^ 2,
    huniv, Finset.sum_pair VecG.one_ne_genTwo, Finset.sum_pair VecG.one_ne_genTwo, map_one, hs,
    VecG.semion_braid, VecG.semion_braid, if_neg (fun h => VecG.one_ne_genTwo h.1),
    if_pos ⟨rfl, rfl⟩]
  simp [VecG.imagUnit, sub_eq_add_neg]

theorem premodularDim_theta : premodularDim ℂ theta = 2 := by
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
  simp

theorem premodularDim_flipped : premodularDim ℂ flipped = 2 := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
  have hs : sign VecG.genTwo = -1 := VecG.zsign_one ℂ
  rw [isModular_flipped.1.premodularDim_eq, premodularDimAux,
    VecG.finsum_simpleClass_twist_trans_charAut _ _ fun _ d => d ^ 2, huniv,
    Finset.sum_pair VecG.one_ne_genTwo, map_one, hs]
  norm_num

/-- The twist with the opposite sign is the inverse of the twist. -/
theorem flipped_eq_symm : flipped = theta.symm := by
  have hg : ∀ g : Multiplicative (ZMod 2),
      ((VecG.semion.1.2 g g * sign g : ℂˣ) : ℂ) * (VecG.semion.1.2 g g : ℂˣ) = 1 := fun g => by
    rcases VecG.eq_one_or_eq_genTwo g with rfl | rfl
    · rw [map_one, VecG.semion_braid, if_neg (fun h => VecG.one_ne_genTwo h.1)]
      simp
    · rw [show sign VecG.genTwo = -1 from VecG.zsign_one ℂ, VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
      simp [VecG.imagUnit]
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  change (VecG.twist VecG.semion).hom.app X ≫ (VecG.charAut _ sign).hom.app X =
    (VecG.twist VecG.semion).inv.app X
  rw [← cancel_mono ((VecG.twist VecG.semion).hom.app X), Iso.inv_hom_id_app]
  rw [VecG.twist_hom_app, VecG.charAut_hom_app, VecG.mono_comp_mono, VecG.mono_comp_mono,
    VecG.id_eq_mono]
  refine congrArg _ (funext fun i => ?_)
  simpa [mul_comm, mul_left_comm, mul_assoc] using hg (X.deg i)

/-- The twists fail `τ⁺ τ⁻ = τ⁻ τ⁺`. -/
theorem gaussSum_mul_ne :
    gaussSum ℂ theta 1 * gaussSum ℂ flipped (-1) ≠
      gaussSum ℂ theta (-1) * gaussSum ℂ flipped 1 := by
  rw [gaussSum_theta.1, gaussSum_theta.2, gaussSum_flipped.1, gaussSum_flipped.2]
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

/-- The twists fail `τ⁻(C)² dim D = τ⁻(D)² dim C`. -/
theorem gaussSum_sq_mul_ne :
    gaussSum ℂ theta (-1) ^ 2 * premodularDim ℂ flipped ≠
      gaussSum ℂ flipped (-1) ^ 2 * premodularDim ℂ theta := by
  rw [gaussSum_theta.2, gaussSum_flipped.2, premodularDim_theta, premodularDim_flipped]
  intro h
  have := congrArg Complex.im h
  simp [sq] at this
  norm_num at this

end DefectTQFT.SemionTwists

end

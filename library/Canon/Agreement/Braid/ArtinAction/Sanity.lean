import Canon.Agreement.Braid.ArtinAction
import Canon.Braid.Perm
import Canon.Lemmas.Braid.ExponentSum

/-!
# Values and tests of the mirror automorphism

It inverts every generator, reverses the exponent sum, keeps the permutation, is its own inverse and is not the identity.
-/

noncomputable section

namespace RefAgreement.Braid.ArtinActionSanity

theorem mirrorAut_σ (n : ℕ) (i : Fin (n - 1)) :
    mirrorAut n (_root_.Braid.BraidGroup.σ i) = (_root_.Braid.BraidGroup.σ i)⁻¹ :=
  _root_.Braid.BraidGroup.mirror_σ i

theorem mirrorAut_apply (n : ℕ) (b : _root_.Braid.BraidGroup n) :
    mirrorAut n b = _root_.Braid.BraidGroup.mirror n b :=
  rfl

theorem mirrorAut_product :
    mirrorAut 3 (_root_.Braid.BraidGroup.σ 0 * _root_.Braid.BraidGroup.σ 1) =
      (_root_.Braid.BraidGroup.σ 0)⁻¹ * (_root_.Braid.BraidGroup.σ 1)⁻¹ := by
  rw [map_mul, mirrorAut_σ, mirrorAut_σ]

theorem mirrorAut_ne_one : mirrorAut 2 ≠ 1 := fun h => by
  have h1 := DFunLike.congr_fun h (_root_.Braid.BraidGroup.σ 0)
  rw [mirrorAut_σ, MulAut.one_apply] at h1
  have h2 : (_root_.Braid.BraidGroup.σ 0 : _root_.Braid.BraidGroup 2) ^ (-1 : ℤ) =
      _root_.Braid.BraidGroup.σ 0 ^ (1 : ℤ) := by
    rw [zpow_one, zpow_neg_one]
    exact h1
  exact absurd (_root_.Braid.BraidGroup.σ_zpow_injective 0 h2) (by norm_num)

theorem exponentSum_mirrorAut (n : ℕ) (b : _root_.Braid.BraidGroup n) :
    _root_.Braid.BraidGroup.exponentSum n (mirrorAut n b) =
      (_root_.Braid.BraidGroup.exponentSum n b)⁻¹ := by
  have h : (_root_.Braid.BraidGroup.exponentSum n).comp (mirrorAut n).toMonoidHom =
      (_root_.Braid.BraidGroup.exponentSum n)⁻¹ :=
    _root_.Braid.BraidGroup.hom_ext fun i => by simp [mirrorAut_σ]
  exact DFunLike.congr_fun h b

/-- A braid and its mirror image induce the same permutation of the strands. -/
theorem toPerm_mirrorAut (n : ℕ) (b : _root_.Braid.BraidGroup n) :
    _root_.Braid.BraidGroup.toPerm n (mirrorAut n b) = _root_.Braid.BraidGroup.toPerm n b := by
  have h : (_root_.Braid.BraidGroup.toPerm n).comp (mirrorAut n).toMonoidHom =
      _root_.Braid.BraidGroup.toPerm n :=
    _root_.Braid.BraidGroup.hom_ext fun i => by
      simp [mirrorAut_σ, _root_.Braid.BraidGroup.toPerm, _root_.Braid.BraidGroup.lift_σ,
        _root_.Braid.BraidGroup.adjSwap]
  exact DFunLike.congr_fun h b

theorem mirrorAut_mul_self (n : ℕ) : mirrorAut n * mirrorAut n = 1 :=
  MulEquiv.ext fun b => _root_.Braid.BraidGroup.mirror_mirror b

theorem mirrorAut_symm (n : ℕ) (b : _root_.Braid.BraidGroup n) :
    (mirrorAut n).symm b = mirrorAut n b :=
  rfl

end RefAgreement.Braid.ArtinActionSanity

end

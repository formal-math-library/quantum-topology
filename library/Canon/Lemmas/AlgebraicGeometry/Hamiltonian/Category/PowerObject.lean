/-
Powers of a group in the category of affine Hamiltonian schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Monoidal
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.PowerMaps
import Canon.Lemmas.Bordism.PowerFunctor

/-!
# Powers of a group in the category of affine Hamiltonian schemes

## Main definitions

* `HamiltonianCat.powers G`: the powers of a group, as a symmetric monoidal functor of the finite
  set of factors.
* `HamiltonianCat.powUnique`: the power with one factor.
-/

noncomputable section

open CategoryTheory MonoidalCategory FurtherTheorems.MooreTachikawa

namespace HamiltonianCat

variable {reduced : Prop} (G : HamiltonianCat reduced)

/-- The powers of a group in the category of affine Hamiltonian schemes. -/
def powers : PowerFunctor (HamiltonianCat reduced) where
  obj ι := ⟨power G.group ι, isReductive_power G.isReductive⟩
  congr σ := ofIso (powerCongr G.group σ)
  sum e := ofIso (powerSum G.group e)
  empty ι := ofIso (powerEmpty G.group ι)
  congr_refl := (congrArg ofHom powerCongr_refl).trans (ofHom_id _)
  congr_comp σ σ' := (ofHom_comp _ _).trans (congrArg ofHom (powerCongr_comp σ σ'))
  sum_comp_congr e σ := (ofHom_comp _ _).trans (congrArg ofHom (powerCongr_comp_powerSum e σ))
  tensorHom_comp_sum σ σ' e := (congrArg (· ≫ _) (ofHom_tensorHom _ _)).trans
    ((ofHom_comp _ _).trans (congrArg ofHom (powerSum_comp_prodMap σ σ' e)))
  sum_assoc e₁ e₂ e₃ e₄ h := by
    rw [← tensorHom_id, ← id_tensorHom, ← ofHom_id, ← ofHom_id]
    refine (congrArg (· ≫ _) (ofHom_tensorHom _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ · ≫ _) (ofHom_tensorHom _ _)).symm
    exact (ofHom_comp _ _).trans ((congrArg ofHom (powerSum_assoc e₁ e₂ e₃ e₄ h)).trans
      ((congrArg _ (ofHom_comp _ _)).trans (ofHom_comp _ _)).symm)
  braiding_comp_sum e := (ofHom_comp _ _).trans (congrArg ofHom (powerSum_comp_prodComm e))
  whiskerLeft_empty_comp_sum e := by
    rw [← id_tensorHom, ← ofHom_id]
    exact (congrArg (· ≫ _) (ofHom_tensorHom _ _)).trans
      ((ofHom_comp _ _).trans ((congrArg ofHom (powerSum_comp_powerEmpty e)).trans
        (ofHom_comp _ _).symm))

/-- The power with one factor. -/
def powUnique {ι : Type} [Finite ι] (i : ι) (h : ∀ j, j = i) : G ≅ G.powers.obj ι :=
  ofIso (powerUnique G.group i h)

end HamiltonianCat

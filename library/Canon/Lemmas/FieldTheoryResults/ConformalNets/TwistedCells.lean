/-
Cells of nets whose white nets are twisted on isomorphisms.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellFibrations
import Canon.FieldTheoryResults.Dicategory.Data
import Mathlib.CategoryTheory.EqToHom

/-!
# Twisted cells of nets

Conjugation with an automorphism of each finite conformal net is a functor that fixes all nets. With
it on the white side, nets, defects and sectors form objects of cells with the same 1-morphisms,
2-morphisms and 3-morphisms, but with other isomorphisms under those of defects.

## Main definitions

* `FieldTheoryResults.ConformalNets.netTwist`: the functor.
* `FieldTheoryResults.ConformalNets.twistedCells`: the objects of cells.

## Main results

* `FieldTheoryResults.ConformalNets.exists_netTwist_ne`: for some automorphisms the functor is not the
  identity.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable (θ : ∀ A : FiniteNet, A ≅ A)

/-- Conjugation of isomorphisms with the automorphisms of their ends. -/
def netTwist : FiniteNet ⥤ FiniteNet := (𝟭 FiniteNet).copyObj id θ

/-- It is faithful. -/
instance : (netTwist θ).Faithful := .of_iso ((𝟭 FiniteNet).isoCopyObj id θ)

variable {θ} in
/-- It reflects equality up to equalities of the ends. -/
theorem isEqUpTo_of_netTwist {A B A' B' : FiniteNet} {f : A ⟶ B} {g : A' ⟶ B'}
    (h : IsEqUpTo ((netTwist θ).map f) ((netTwist θ).map g)) : IsEqUpTo f g := by
  obtain ⟨e₀, e, w⟩ := h
  change A = A' at e₀
  change B' = B at e
  subst e₀ e
  exact ⟨rfl, rfl, (netTwist θ).map_injective
    (w.trans ((Category.id_comp _).trans (Category.comp_id _)))⟩

/-- The cells of nets with twisted white nets. -/
def twistedCells : Dicategory.Cells ConcreteTwoCategory.cat.{1, 0} where
  C₀ := ⟨FiniteNet, PUnit.unit⟩
  C₁ := ⟨DefectObj, PUnit.unit⟩
  C₂ := ⟨SectorObj, PUnit.unit⟩
  s₀ := ⟨DefectObj.srcFunctor ⋙ netTwist θ, PUnit.unit⟩
  t₀ := ⟨DefectObj.tgtFunctor, PUnit.unit⟩
  s₁ := ⟨SectorObj.upperFunctor, PUnit.unit⟩
  t₁ := ⟨SectorObj.lowerFunctor, PUnit.unit⟩
  target_source := rfl
  target_target := rfl
  isIso₀ := fun f => IsGroupoid.all_isIso f
  isIso₁ := fun f => IsGroupoid.all_isIso f
  fibration₁ := fun D {a b} φ ψ => by
    let φ' : DefectObj.srcFunctor.obj D ≅ a := θ _ ≪≫ φ ≪≫ (θ a).symm
    obtain ⟨Y, e, ha, hb, h₁, h₂⟩ := exists_lift_defect D φ' ψ
    refine ⟨Y, e, ha, hb, ?_, h₂⟩
    have h : (netTwist θ).map (DefectObj.srcFunctor.map e.hom ≫ eqToHom ha) = φ.hom := by
      rw [h₁]
      show (θ _).inv ≫ ((θ _).hom ≫ φ.hom ≫ (θ a).inv) ≫ (θ a).hom = φ.hom
      simp
    rw [Functor.map_comp, eqToHom_map] at h
    exact h
  fibration₂ := fun h {D E} φ ψ hs ht => exists_lift_sector h φ ψ
    (by obtain ⟨e₀, e, w⟩ := isEqUpTo_of_netTwist hs
        exact ⟨e.symm, (congrArg (· ≫ eqToHom e.symm) w).trans (by simp; rfl)⟩)
    (by obtain ⟨e₀, e, w⟩ := ht
        exact ⟨e.symm, (congrArg (· ≫ eqToHom e.symm) w).trans (by simp; rfl)⟩)

section Points

open FurtherNotions.ConformalNets

/-- The functions on three points as a finite conformal net. -/
def threePoints : FiniteNet :=
  ⟨constantNet (Fin 3), isConformal_constantNet, isFinite_constantNet (Fin 3)⟩

/-- A permutation of the points, on functions. -/
def permuteHom (σ : Equiv.Perm (Fin 3)) :
    NormalStarAlgHom (SubsetNet.alg (Fin 3)).alg (SubsetNet.alg (Fin 3)).alg :=
  evaluate (fun k => SubsetNet.value (σ k)) fun k => isCoordinates_value.normal (σ k)

/-- Its values. -/
theorem value_permuteHom (σ : Equiv.Perm (Fin 3)) (x : (SubsetNet.alg (Fin 3)).Elements)
    (k : Fin 3) : SubsetNet.value k (permuteHom σ x) = SubsetNet.value (σ k) x :=
  value_evaluate _ _ x k

/-- A permutation of the points as an automorphism of the net. -/
def permute (σ : Equiv.Perm (Fin 3)) : threePoints ⟶ threePoints where
  hom _ := permuteHom σ
  bijective _ := Function.bijective_iff_has_inverse.2 ⟨permuteHom σ.symm,
    fun x => isCoordinates_value.ext fun k => by
      refine (value_permuteHom _ _ k).trans ((value_permuteHom _ _ _).trans ?_)
      rw [σ.apply_symm_apply],
    fun x => isCoordinates_value.ext fun k => by
      refine (value_permuteHom _ _ k).trans ((value_permuteHom _ _ _).trans ?_)
      rw [σ.symm_apply_apply]⟩
  natural _ _ := rfl

/-- Two permutations of three points need not commute. -/
theorem permute_comp_ne :
    permute (Equiv.swap 1 2) ≫ permute (Equiv.swap 0 1) ≠
      permute (Equiv.swap 0 1) ≫ permute (Equiv.swap 1 2) := fun h => by
  obtain ⟨x, hx⟩ := (isCoordinates_value (R := Fin 3)).exists_eq
    (fun k => if k = 2 then 1 else 0) 1 fun k => by split <;> simp
  have h₁ : permuteHom (Equiv.swap 0 1) (permuteHom (Equiv.swap 1 2) x) =
      permuteHom (Equiv.swap 1 2) (permuteHom (Equiv.swap 0 1) x) :=
    congrArg (fun f : NetIso threePoints.net threePoints.net => f.hom ⟨0, 1, one_pos⟩ x) h
  have h₂ := congrArg (SubsetNet.value 0) h₁
  rw [value_permuteHom, value_permuteHom, value_permuteHom, value_permuteHom, hx, hx] at h₂
  revert h₂
  simp [Equiv.swap_apply_def]

/-- **For some automorphisms the functor is not the identity.** -/
theorem exists_netTwist_ne : ∃ θ : ∀ A : FiniteNet, A ≅ A, netTwist θ ≠ 𝟭 FiniteNet := by
  classical
  have := IsGroupoid.all_isIso (permute (Equiv.swap 0 1))
  let θ : ∀ A : FiniteNet, A ≅ A :=
    Function.update (fun A => Iso.refl A) threePoints (asIso (permute (Equiv.swap 0 1)))
  have hθ : θ threePoints = asIso (permute (Equiv.swap 0 1)) := Function.update_self ..
  refine ⟨θ, fun h => permute_comp_ne ?_⟩
  have h' : (θ threePoints).inv ≫ permute (Equiv.swap 1 2) ≫ (θ threePoints).hom =
      permute (Equiv.swap 1 2) :=
    (Functor.congr_hom h _).trans ((Category.id_comp _).trans (Category.comp_id _))
  rwa [Iso.inv_comp_eq, hθ, asIso_hom] at h'

end Points

end FieldTheoryResults.ConformalNets

end

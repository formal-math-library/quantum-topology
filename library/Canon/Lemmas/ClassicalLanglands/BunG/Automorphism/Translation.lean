/-
Maps of a torsor over its base as translations by points of the group.
-/
import Canon.ClassicalLanglands.Torsor

/-!
# Translations of a torsor by points of the group

A map of the total space of a torsor over its base is `p ↦ p γ(p)` for a unique point `γ` of the
group.  It commutes with the action exactly when `γ(p) = g γ(p g) g⁻¹`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.translate`: the map of a point.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_translate`: every map over the base is one.
* `AlgebraicGeometry.SchemeTorsor.act_translate_iff`: the equivariant ones.
* `AlgebraicGeometry.SchemeTorsor.translate_comp_translate`: their composition.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y : Over B} (P : SchemeTorsor G Y)
  {T : Over B}

/-- Points over one point differ by at most one element of the group. -/
theorem eq_of_lift_act_eq {a : T ⟶ P.tot} {g g' : T ⟶ G}
    (h : lift a g ≫ P.act = lift a g' ≫ P.act) : g = g' := by
  have e : lift a g = lift a g' := P.isPullback.hom_ext h (by simp)
  simpa using congrArg (· ≫ snd P.tot G) e

/-- The map `p ↦ p γ(p)`. -/
def translate (γ : P.tot ⟶ G) : P.tot ⟶ P.tot :=
  lift (𝟙 P.tot) γ ≫ P.act

/-- A translation is over the base. -/
@[reassoc (attr := simp)]
theorem translate_proj (γ : P.tot ⟶ G) : P.translate γ ≫ P.proj = P.proj := by
  simp [translate, P.act_proj]

/-- Every map over the base is the translation by exactly one point. -/
theorem existsUnique_translate (σ : P.tot ⟶ P.tot) (hσ : σ ≫ P.proj = P.proj) :
    ∃! γ, P.translate γ = σ := by
  let l := P.isPullback.lift σ (𝟙 P.tot) (by simp [hσ])
  have hl : lift (𝟙 P.tot) (l ≫ snd P.tot G) = l := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l]
    · simp
  have h : P.translate (l ≫ snd P.tot G) = σ := by
    rw [translate, hl]
    exact P.isPullback.lift_fst _ _ _
  exact ⟨_, h, fun γ hγ ↦ P.eq_of_lift_act_eq (hγ.trans h.symm)⟩

/-- The translation by the unit is the identity. -/
@[simp]
theorem translate_one : P.translate 1 = 𝟙 P.tot :=
  P.action.act_one_point _

/-- A translation fixes a point exactly when its point of the group is the unit there. -/
theorem comp_translate_eq_iff (i : T ⟶ P.tot) (γ : P.tot ⟶ G) :
    i ≫ P.translate γ = i ↔ i ≫ γ = 1 := by
  rw [translate, comp_lift_assoc, Category.comp_id]
  refine ⟨fun h ↦ P.eq_of_lift_act_eq (h.trans (P.action.act_one_point i).symm), fun h ↦ ?_⟩
  rw [h]
  exact P.action.act_one_point i

/-- A translation is equivariant exactly when its point is covariant for conjugation. -/
theorem act_translate_iff (γ : P.tot ⟶ G) :
    P.act ≫ P.translate γ = lift (fst _ _ ≫ P.translate γ) (snd _ _) ≫ P.act ↔
      fst P.tot G ≫ γ = snd P.tot G * (P.act ≫ γ) * (snd P.tot G)⁻¹ := by
  have h₁ : P.act ≫ P.translate γ =
      lift (fst P.tot G) (snd P.tot G * (P.act ≫ γ)) ≫ P.act := by
    rw [P.action.act_mul, lift_fst_snd, Category.id_comp, translate, comp_lift_assoc,
      Category.comp_id]
  have h₂ : lift (fst _ _ ≫ P.translate γ) (snd _ _) ≫ P.act =
      lift (fst P.tot G) ((fst P.tot G ≫ γ) * snd P.tot G) ≫ P.act := by
    rw [P.action.act_mul, translate, comp_lift_assoc, Category.comp_id]
  rw [h₁, h₂]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [P.eq_of_lift_act_eq h, mul_inv_cancel_right]
  · rw [h, inv_mul_cancel_right]

/-- The composite of two translations. -/
theorem translate_comp_translate (γ γ' : P.tot ⟶ G) :
    P.translate γ ≫ P.translate γ' = P.translate (γ * (P.translate γ ≫ γ')) := by
  conv_rhs => rw [translate, P.action.act_mul]
  simp [translate, comp_lift_assoc]

end AlgebraicGeometry.SchemeTorsor

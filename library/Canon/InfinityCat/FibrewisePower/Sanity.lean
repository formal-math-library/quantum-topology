import Canon.InfinityCat.FibrewisePower.Maps
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Tests of fibrewise powers

The maps into a power are the families of maps into the fibres, by an evaluation with the
universal property of a power, and the fibre of a power is the simplicial set of maps into the
fibre.  So the power by the empty simplicial set is the base, the power by a point is the
simplicial set itself, and the power of a simplicial set with an empty fibre has no point over it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite

namespace InfinityCat.FibrewisePowerSanity

variable {B : SSet.{u}}

/-- The maps into a power are the families, parametrised by `K`, of maps over the base. -/
theorem nonempty_homEquiv (K : SSet.{u}) (X T : Over B) :
    Nonempty ((T ⟶ fibrewisePower K X) ≃
      {Φ : K ⊗ T.left ⟶ X.left // Φ ≫ X.hom = snd _ _ ≫ T.hom}) :=
  ⟨{ toFun f := ⟨K ◁ f.left ≫ fibrewisePower.ev K X, by
        rw [Category.assoc, fibrewisePower.ev_hom, whiskerLeft_snd_assoc, Over.w f]⟩
     invFun Φ := fibrewisePower.lift Φ.1 Φ.2
     left_inv f := fibrewisePower.hom_ext (fibrewisePower.lift_ev _ _)
     right_inv Φ := Subtype.ext (fibrewisePower.lift_ev _ _) }⟩

/-- The universal property: a power has an evaluation, over the base, through which every family
of maps over the base factors in exactly one way. -/
theorem exists_evaluation (K : SSet.{u}) (X : Over B) :
    ∃ ev : K ⊗ (fibrewisePower K X).left ⟶ X.left,
      ev ≫ X.hom = snd _ _ ≫ (fibrewisePower K X).hom ∧
        ∀ (T : Over B) (Φ : K ⊗ T.left ⟶ X.left), Φ ≫ X.hom = snd _ _ ≫ T.hom →
          ∃! f : T ⟶ fibrewisePower K X, K ◁ f.left ≫ ev = Φ :=
  ⟨fibrewisePower.ev K X, fibrewisePower.ev_hom K X, fun _ Φ h =>
    ⟨fibrewisePower.lift Φ h, fibrewisePower.lift_ev Φ h, fun _ hf =>
      fibrewisePower.hom_ext (hf.trans (fibrewisePower.lift_ev Φ h).symm)⟩⟩

/-- The power by the empty simplicial set receives exactly one map from every object over the
base: it is the base. -/
theorem unique_map_of_empty {K : SSet.{u}} (hK : IsInitial K) (X T : Over B) :
    Nonempty (Unique (T ⟶ fibrewisePower K X)) := by
  obtain ⟨e⟩ := nonempty_homEquiv K X T
  let h : IsInitial (K ⊗ T.left) := hK.isInitialObj (tensorRight T.left) K
  let _ : Unique {Φ : K ⊗ T.left ⟶ X.left // Φ ≫ X.hom = snd _ _ ≫ T.hom} :=
    ⟨⟨⟨h.to _, h.hom_ext _ _⟩⟩, fun Φ => Subtype.ext (h.hom_ext _ _)⟩
  exact ⟨e.unique⟩

/-- The power by a point is the simplicial set itself. -/
theorem nonempty_iso_of_point (X : Over B) :
    Nonempty (fibrewisePower (𝟙_ SSet.{u}) X ≅ X) :=
  ⟨{ hom := Over.homMk ((λ_ _).inv ≫ fibrewisePower.ev _ X) (by
        rw [Category.assoc, fibrewisePower.ev_hom, ← leftUnitor_hom, Iso.inv_hom_id_assoc])
     inv := fibrewisePower.lift (λ_ X.left).hom (by rw [leftUnitor_hom])
     hom_inv_id := by
       refine fibrewisePower.hom_ext ?_
       rw [Over.comp_left, MonoidalCategory.whiskerLeft_comp_assoc, fibrewisePower.lift_ev,
         leftUnitor_naturality]
       simp
     inv_hom_id := by
       ext1
       change (fibrewisePower.lift _ _).left ≫ (λ_ _).inv ≫ fibrewisePower.ev _ X = 𝟙 X.left
       rw [leftUnitor_inv_naturality_assoc, fibrewisePower.lift_ev]
       simp }⟩

/-- The fibre of a power over a point of the base is the simplicial set of maps from `K` to the
fibre. -/
theorem nonempty_iso_fibre (K : SSet.{u}) (X : Over B) (b : 𝟙_ SSet.{u} ⟶ B) :
    Nonempty (pullback (fibrewisePower K X).hom b ≅ (ihom K).obj (pullback X.hom b)) := by
  have hT := isTerminalTensorUnit.isTerminalObj (ihom K) (𝟙_ SSet.{u})
  have hb : hT.from (𝟙_ SSet.{u}) ≫ (ihom K).map b = b ≫ MonoidalClosed.curry (snd K B) :=
    MonoidalClosed.uncurry_injective <| by
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, whiskerLeft_snd]
      exact congrArg (· ≫ b) (toUnit_unique _ _)
  have h₁ := (IsPullback.of_hasPullback (fibrewisePower K X).hom b).flip.paste_vert
    (fibrewisePower.isPullback K X).flip
  rw [← hb] at h₁
  have h₂ : IsPullback (toUnit _) ((ihom K).map (pullback.fst X.hom b))
      (hT.from (𝟙_ SSet.{u}) ≫ (ihom K).map b) ((ihom K).map X.hom) :=
    ((IsPullback.of_hasPullback X.hom b).map (ihom K)).flip.of_iso (Iso.refl _)
      (hT.uniqueUpToIso isTerminalTensorUnit) (Iso.refl _) (Iso.refl _) (toUnit_unique _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans
        ((hT.uniqueUpToIso isTerminalTensorUnit).hom_inv_id_assoc _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨h₁.isoIsPullback _ _ h₂⟩

/-- A point over one vertex of the interval. -/
def endPoint (i : Fin 2) : Over (Δ[1] : SSet.{u}) :=
  Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

/-- Over a vertex with empty fibre the power by a point has no point: the family of maps stays in
one fibre. -/
theorem isEmpty_map_to_other_fibre :
    IsEmpty (endPoint.{u} 1 ⟶ fibrewisePower (Δ[0] : SSet.{u}) (endPoint.{u} 0)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨e⟩ := nonempty_homEquiv (Δ[0] : SSet.{u}) (endPoint.{u} 0) (endPoint.{u} 1)
  have h := congrArg (fun t : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ Δ[1] => t.app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) (e f).2
  have h' : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      stdSimplex.obj₀Equiv.symm 1 := by
    simp [endPoint] at h
    exact h
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

end InfinityCat.FibrewisePowerSanity

end

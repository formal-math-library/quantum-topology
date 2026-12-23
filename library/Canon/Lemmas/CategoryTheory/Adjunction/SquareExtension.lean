import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Yoneda

/-!
# Extension of functors along adjunctions in a square

Consider a square of functors whose horizontal functors `a` and `a'` have right adjoints `v` and
`v'`. Let `W` and `U` be presheaves on the source of `a` and on the target of `a'` with the same
restriction to the remaining corner. If the right adjoints form a square, too, then the presheaf
`v.op ⋙ W` restricts to `U`, and `W` is its restriction along `a`.

## Main results

* `CategoryTheory.isIso_mateEquiv_app`: a condition for the right adjoints to form a square.
* `CategoryTheory.isIso_map_unit`: the presheaf `W` inverts the unit of the adjunction.
* `CategoryTheory.isoOfMate`: the restriction of `v.op ⋙ W`.
-/

open CategoryTheory Functor

namespace CategoryTheory

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {a : A ⥤ B} {v : B ⥤ A} {a' : A' ⥤ B'} {v' : B' ⥤ A'} {r' : A' ⥤ A} {r : B' ⥤ B}
  (adj : a ⊣ v) (adj' : a' ⊣ v')

/-- A map from the image of an object under a left adjoint corresponds to an isomorphism, if it
classifies the maps from all images. -/
theorem Adjunction.isIso_homEquiv {x : A} {y : B} {f : a.obj x ⟶ y}
    (h : ∀ z, Function.Bijective fun g : z ⟶ x ↦ a.map g ≫ f) : IsIso (adj.homEquiv x y f) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun z ↦ ?_
  have e : (· ≫ adj.homEquiv x y f) = adj.homEquiv z y ∘ fun g ↦ a.map g ≫ f :=
    funext fun g ↦ (adj.homEquiv_naturality_left g f).symm
  exact e ▸ (adj.homEquiv z y).bijective.comp (h z)

variable (γ : TwoSquare r' a' a r)

/-- The mate of a square is an isomorphism at an object, if the square takes a map that classifies
the maps from all images to such a map. -/
theorem isIso_mateEquiv_app {y : B'} {c : A'} {ε : a'.obj c ⟶ y}
    (h' : ∀ z, Function.Bijective fun f : z ⟶ c ↦ a'.map f ≫ ε)
    (h : ∀ z, Function.Bijective fun f : z ⟶ r'.obj c ↦ a.map f ≫ γ.app c ≫ r.map ε) :
    IsIso ((mateEquiv adj' adj γ).app y) := by
  have h₁ := adj'.isIso_homEquiv h'
  have h₂ := adj.isIso_homEquiv h
  refine IsIso.of_isIso_fac_left (f := r'.map (adj'.homEquiv c y ε))
    (h := adj.homEquiv _ _ (γ.app c ≫ r.map ε)) ?_
  have h₃ := (mateEquiv adj' adj γ).naturality ε
  dsimp at h₃
  rw [adj'.homEquiv_unit, adj.homEquiv_unit, r'.map_comp, Category.assoc, h₃, ← Category.assoc,
    unit_mateEquiv, Category.assoc, v.map_comp]
  rfl

variable {M : Type*} [Category* M] {W : Aᵒᵖ ⥤ M} {U : B'ᵒᵖ ⥤ M} (e : r'.op ⋙ W ≅ a'.op ⋙ U)
  (hU : ∀ y, IsIso (U.map (adj'.counit.app y).op))
  (hγ : ∀ y, IsIso ((mateEquiv adj' adj γ).app y))

include e hU hγ

/-- The presheaf on the source of `a` inverts the unit at the retracts of the objects from `r'`. -/
theorem isIso_map_unit [∀ x, IsIso (γ.app x)] {p : A} {x : A'} (h : Retract p (r'.obj x)) :
    IsIso (W.map (adj.unit.app p).op) := by
  let τ := whiskerRight (NatTrans.op adj.unit) W
  suffices h₀ : IsIso (W.map (adj.unit.app (r'.obj x)).op) from
    (MorphismProperty.isomorphisms M).of_retract (NatTrans.retractArrowApp τ h.op) h₀
  have h₁ : IsIso (U.map (a'.map (adj'.unit.app x)).op) :=
    IsIso.of_isIso_fac_left (f := U.map (adj'.counit.app (a'.obj x)).op) (h := 𝟙 _)
      ((U.map_comp _ _).symm.trans ((congrArg (fun f ↦ U.map (Quiver.Hom.op f))
        (adj'.left_triangle_components x)).trans (U.map_id _)))
  have h₂ : IsIso (W.map (r'.map (adj'.unit.app x)).op) :=
    (NatIso.isIso_map_iff e (adj'.unit.app x).op).2 h₁
  have h₃ : W.map ((mateEquiv adj' adj γ).app (a'.obj x)).op ≫ W.map (r'.map (adj'.unit.app x)).op =
      W.map (v.map (γ.app x)).op ≫ W.map (adj.unit.app (r'.obj x)).op :=
    (W.map_comp _ _).symm.trans ((congrArg (fun f ↦ W.map (Quiver.Hom.op f))
      (unit_mateEquiv adj' adj γ x)).trans (W.map_comp _ _))
  exact IsIso.of_isIso_fac_left h₃.symm

/-- The presheaf `v.op ⋙ W` on the target of `a` restricts to the given presheaf on the target of
`a'`. -/
theorem nonempty_iso_of_mate : Nonempty (r.op ⋙ v.op ⋙ W ≅ U) := by
  have : IsIso (mateEquiv adj' adj γ).natTrans := NatIso.isIso_of_isIso_app _
  have : IsIso (whiskerRight (NatTrans.op adj'.counit) U) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun y ↦ hU y.unop
  exact ⟨isoWhiskerRight (NatIso.op (asIso (mateEquiv adj' adj γ).natTrans)) W ≪≫
    isoWhiskerLeft v'.op e ≪≫ (asIso (whiskerRight (NatTrans.op adj'.counit) U)).symm⟩

end CategoryTheory

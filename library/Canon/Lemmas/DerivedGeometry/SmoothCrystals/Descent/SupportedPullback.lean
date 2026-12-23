import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SupportedBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.SectionsCriterion

/-!
# Inverse images of modules supported in an affine open

On a separated scheme a quasi-coherent module whose sections do not change by intersection with an
affine open `W` is its extension from `W`, so its inverse image along a map `g` does not change by
intersection with `g ⁻¹ W`. For an affine source this says that the crystal of a D-module
extended from `W` has the same value at a point and at its restriction to the points in `W`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.isIso_extendUnit`;
* `AlgebraicGeometry.IsAffineOpen.bijective_res_pullback`;
* `AlgebraicGeometry.IsAffineOpen.bijective_sectionsRestrict_pullback`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.IsAffineOpen

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {X S : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)

/-- A supported module is its extension from the open. -/
theorem isIso_extendUnit (N : X.Modules) (hN : IsSupported W N) : IsIso (extendUnit W N) := by
  refine isIso_of_bijective_app_affine _ IsAffineOpen
    (fun x U hx ↦ exists_isAffineOpen_mem_and_subset hx |>.imp fun V ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩)
    fun V hV ↦ ?_
  refine (Function.Bijective.of_comp_iff' (extendEquiv W N V).bijective _).1 ?_
  exact (funext fun z ↦ extendEquiv_unit z : (extendEquiv W N V) ∘ (extendUnit W N).app V = _) ▸
    hN V hV

variable [X.IsSeparated]

include hW in
/-- The sections of the inverse image of a supported quasi-coherent module do not change by
intersection with the inverse image of the open. -/
theorem bijective_res_pullback (g : S ⟶ X) (N : X.Modules) [N.IsQuasicoherent]
    (hN : IsSupported W N) (V : S.Opens) :
    Function.Bijective (((pullback g).obj N).res (inf_le_left : V ⊓ g ⁻¹ᵁ W ≤ V)) := by
  have : IsAffine W := hW
  have : IsAffineHom W.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) W.ι (Limits.terminal.from X) inferInstance inferInstance
  have := isIso_extendUnit N hN
  let e := (pullback g).map (extendUnit W N)
  have hsq : e.app (V ⊓ g ⁻¹ᵁ W) ∘ ((pullback g).obj N).res (inf_le_left : V ⊓ g ⁻¹ᵁ W ≤ V) =
      ((pullback g).obj (extendOpen W N)).res (inf_le_left : V ⊓ g ⁻¹ᵁ W ≤ V) ∘ e.app V :=
    funext fun x ↦ (res_app e inf_le_left x).symm
  have h := (bijective_res_pullback_extendOpen g W N V).comp
    (ConcreteCategory.bijective_of_isIso (e.app V))
  rw [← hsq] at h
  exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (e.app (V ⊓ g ⁻¹ᵁ W))) _).1 h

include hW in
/-- The sections of the inverse image of a complex of supported quasi-coherent modules over an open
and over its intersection with the inverse image of the open are the same. -/
theorem bijective_sectionsRestrict_pullback (g : S ⟶ X) (K : CochainComplex X.Modules ℤ)
    [∀ n, (K.X n).IsQuasicoherent] (hK : ∀ n, IsSupported W (K.X n)) (V : S.Opens) (n : ℤ) :
    Function.Bijective (sectionsRestrict
      (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (inf_le_left : V ⊓ g ⁻¹ᵁ W ≤ V) n) :=
  hW.bijective_res_pullback g (K.X n) (hK n) V

end AlgebraicGeometry.IsAffineOpen

end

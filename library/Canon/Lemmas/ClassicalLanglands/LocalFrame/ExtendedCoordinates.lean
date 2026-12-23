/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.RelativeCoordinates
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Coordinates extended along a smooth morphism

Let `f : X → Y` be smooth and `V` an affine open of `Y` with given coordinates.  Near each point
over `V` there is an affine open of `X` over `V` on which the pullbacks of these coordinates are
part of a coordinate system; its derivations in these directions restrict to those of `V` and the
others kill the pullbacks of functions.

## Main results

* `ClassicalLanglands.exists_extendedCoordinates`.
* `ClassicalLanglands.deriv_castAdd_pullbackSections`,
  `ClassicalLanglands.deriv_natAdd_pullbackSections`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- **Coordinates extend along a smooth morphism**, near each point over their open. -/
theorem exists_extendedCoordinates [Smooth f.left] {V : Y.left.Opens} (hV : IsAffineOpen V)
    {n : ℕ} (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {W₀ : X.left.Opens} {x : X.left}
    (hx₀ : x ∈ W₀) (hxV : f.left x ∈ V) :
    ∃ (W : X.left.Opens) (_ : IsAffineOpen W) (hWV : W ≤ f.left ⁻¹ᵁ V) (d : ℕ)
      (e : CoordinateSystem k Γ(X.left, W) (Fin (n + d))),
      x ∈ W ∧ W ≤ W₀ ∧ ∀ i, e.coord (Fin.castAdd d i) = pullbackSections f hWV (c.coord i) := by
  obtain ⟨U, hU, V', hV', hxV', le', hstd⟩ := Smooth.exists_isStandardSmooth f.left x
  obtain ⟨g, h, hgh, hxg⟩ := exists_basicOpen_le_affine_inter hV hU (f.left x) ⟨hxV, le' hxV'⟩
  let T := Y.left.basicOpen g
  have hTU : T ≤ U := hgh.trans_le (Y.left.basicOpen_le h)
  let s : Γ(X.left, V') := (f.left.appLE U V' le').hom h
  let V₁ := X.left.basicOpen s
  have hV₁ : V₁ = V' ⊓ f.left ⁻¹ᵁ T := by
    change X.left.basicOpen s = V' ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g
    rw [Scheme.basicOpen_appLE, hgh]
  have hle₁ : V₁ ≤ f.left ⁻¹ᵁ T := hV₁.trans_le inf_le_right
  obtain ⟨t, ht, hxt⟩ := (hV'.basicOpen s).exists_basicOpen_le ⟨x, hx₀⟩
    (hV₁ ▸ ⟨hxV', hxg⟩ : x ∈ V₁)
  let W := X.left.basicOpen t
  -- on the part over `T` the map is standard smooth
  let := (Y.left.presheaf.map (homOfLE hTU).op).hom.toAlgebra
  have : IsLocalization.Away h Γ(Y.left, T) :=
    hU.isLocalization_of_eq_basicOpen h (homOfLE hTU) hgh
  let := (X.left.presheaf.map (homOfLE (X.left.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s Γ(X.left, V₁) := hV'.isLocalization_basicOpen s
  have h₁ : RingHom.IsStandardSmooth (f.left.appLE T V₁ hle₁).hom := by
    convert RingHom.isStandardSmooth_localizationPreserves.away
      (f.left.appLE U V' le').hom h Γ(Y.left, T) Γ(X.left, V₁) hstd
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun a => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.map, IsLocalization.map_eq]
    exact congr($((f.left.map_appLE hle₁ (homOfLE hTU).op).trans
      (f.left.appLE_map le' (homOfLE (X.left.basicOpen_le s)).op).symm).hom a)
  -- enlarge the target to `V` and shrink the source
  let := (Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le g)).op).hom.toAlgebra
  have : IsLocalization.Away g Γ(Y.left, T) := hV.isLocalization_basicOpen g
  let := (X.left.presheaf.map (homOfLE (X.left.basicOpen_le t)).op).hom.toAlgebra
  have : IsLocalization.Away t Γ(X.left, W) := (hV'.basicOpen s).isLocalization_basicOpen t
  have hWV : W ≤ f.left ⁻¹ᵁ V :=
    ((X.left.basicOpen_le t).trans hle₁).trans fun _ hy => Y.left.basicOpen_le g hy
  have h₂ : RingHom.IsStandardSmooth (f.left.appLE V W hWV).hom := by
    have hc := RingHom.isStandardSmooth_stableUnderCompositionWithLocalizationAway
    have h := hc.right Γ(X.left, W) t _ (hc.left Γ(Y.left, T) g _ h₁)
    convert h
    refine congrArg CommRingCat.Hom.hom ((f.left.map_appLE
      ((X.left.basicOpen_le t).trans hle₁) (homOfLE (Y.left.basicOpen_le g)).op).symm.trans ?_)
    rw [← f.left.appLE_map hle₁ (homOfLE (X.left.basicOpen_le t)).op]
    rfl
  let := pullAlgebra f hWV
  have := pullAlgebra_isScalarTower f hWV
  have : Algebra.IsStandardSmooth Γ(Y.left, V) Γ(X.left, W) := h₂
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := Γ(Y.left, V)) (S := Γ(X.left, W))
  have := P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨e, he⟩ := c.exists_extend (B := Γ(X.left, W)) P.dimension
  exact ⟨W, (hV'.basicOpen s).basicOpen t, hWV, P.dimension, e, hxt, ht, he⟩

variable {V : Y.left.Opens} {n d : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {W : X.left.Opens} (hWV : W ≤ f.left ⁻¹ᵁ V)
  (e : CoordinateSystem k Γ(X.left, W) (Fin (n + d)))
  (he : ∀ i, e.coord (Fin.castAdd d i) = pullbackSections f hWV (c.coord i))

include he

/-- The extended derivations restrict to those of the target. -/
theorem deriv_castAdd_pullbackSections (i : Fin n) (a : Γ(Y.left, V)) :
    e.deriv (Fin.castAdd d i) (pullbackSections f hWV a) =
      pullbackSections f hWV (c.deriv i a) := by
  let := pullAlgebra f hWV
  have := pullAlgebra_isScalarTower f hWV
  refine Derivation.congr_fun (c.derivation_ext
    (d := (e.deriv (Fin.castAdd d i)).compAlgebraMap Γ(Y.left, V))
    (e := (Algebra.linearMap Γ(Y.left, V) Γ(X.left, W)).compDer (c.deriv i)) fun j => ?_) a
  change e.deriv (Fin.castAdd d i) (pullbackSections f hWV (c.coord j)) =
    pullbackSections f hWV (c.deriv i (c.coord j))
  rw [← he, CoordinateSystem.deriv_coord, CoordinateSystem.deriv_coord,
    apply_ite (pullbackSections f hWV), map_one, map_zero]
  simp

/-- The other derivations kill the pullbacks. -/
theorem deriv_natAdd_pullbackSections (j : Fin d) (a : Γ(Y.left, V)) :
    e.deriv (Fin.natAdd n j) (pullbackSections f hWV a) = 0 := by
  let := pullAlgebra f hWV
  have := pullAlgebra_isScalarTower f hWV
  refine Derivation.congr_fun (c.derivation_ext
    (d := (e.deriv (Fin.natAdd n j)).compAlgebraMap Γ(Y.left, V)) (e := 0) fun i => ?_) a
  change e.deriv (Fin.natAdd n j) (pullbackSections f hWV (c.coord i)) = 0
  rw [← he, CoordinateSystem.deriv_coord, if_neg]
  exact fun h => absurd (congrArg Fin.val h) (by simp; omega)

end ClassicalLanglands

end

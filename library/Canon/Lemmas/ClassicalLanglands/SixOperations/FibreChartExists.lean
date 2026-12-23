import Canon.Lemmas.ClassicalLanglands.LocalFrame.RelativeCoordinates
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChart
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Existence of charts adapted to a smooth morphism

Near every point a morphism that is smooth of relative dimension `d` is, on affine opens, standard
smooth of that dimension. Shrunk to a part of the target with coordinates, it has a chart whose
first coordinates are pulled back from the target.

## Main results

* `ClassicalLanglands.SixOperations.exists_fibreChart`.
* `ClassicalLanglands.SixOperations.exists_fibreChart_subset`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.SixOperations

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (d : ℕ)
  [Smooth Y.hom] [SmoothOfRelativeDimension d f.left]

/-- Near every point there is a chart adapted to the morphism, with source and target inside
given opens. -/
theorem exists_fibreChart_subset {W : X.left.Opens} {W' : Y.left.Opens} {x : X.left} (hx : x ∈ W)
    (hy : f.left x ∈ W') :
    ∃ c : FibreChart f d, x ∈ c.source ∧ c.source ≤ W ∧ c.target ≤ W' := by
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f.left) x
  obtain ⟨U₀, hyU₀, hU₀, m, ⟨c₀⟩⟩ := exists_isAffineOpen_coordinateSystem Y (f.left x)
  obtain ⟨g₁, hg₁, hyg₁⟩ := hU₀.exists_basicOpen_le ⟨f.left x, hy⟩ hyU₀
  obtain ⟨g, h, hgh, hyg⟩ := exists_basicOpen_le_affine_inter (hU₀.basicOpen g₁) hU (f.left x)
    ⟨hyg₁, e hxV⟩
  let T := Y.left.basicOpen g
  have hTU : T ≤ U := hgh.trans_le (Y.left.basicOpen_le h)
  let s : Γ(X.left, V) := (f.left.appLE U V e).hom h
  let V₁ := X.left.basicOpen s
  have hV₁ : V₁ = V ⊓ f.left ⁻¹ᵁ T := by
    change X.left.basicOpen s = V ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g
    rw [Scheme.basicOpen_appLE, hgh]
  have hxV₁ : x ∈ V₁ := hV₁ ▸ ⟨hxV, hyg⟩
  have hle₁ : V₁ ≤ f.left ⁻¹ᵁ T := hV₁.trans_le inf_le_right
  -- on the part over `T` the map is standard smooth
  let := (Y.left.presheaf.map (homOfLE hTU).op).hom.toAlgebra
  have : IsLocalization.Away h Γ(Y.left, T) :=
    hU.isLocalization_of_eq_basicOpen h (homOfLE hTU) hgh
  let := (X.left.presheaf.map (homOfLE (X.left.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s Γ(X.left, V₁) := hV.isLocalization_basicOpen s
  have h₁ : RingHom.IsStandardSmoothOfRelativeDimension d (f.left.appLE T V₁ hle₁).hom := by
    convert (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves d).away
      (f.left.appLE U V e).hom h Γ(Y.left, T) Γ(X.left, V₁) hstd
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun a => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.map, IsLocalization.map_eq]
    exact congr($((f.left.map_appLE hle₁ (homOfLE hTU).op).trans
      (f.left.appLE_map e (homOfLE (X.left.basicOpen_le s)).op).symm).hom a)
  -- shrink the source
  obtain ⟨t, ht, hxt⟩ := (hV.basicOpen s).exists_basicOpen_le ⟨x, hx⟩ hxV₁
  let V₂ := X.left.basicOpen t
  let := (X.left.presheaf.map (homOfLE (X.left.basicOpen_le t)).op).hom.toAlgebra
  have : IsLocalization.Away t Γ(X.left, V₂) := (hV.basicOpen s).isLocalization_basicOpen t
  have hle₂ : V₂ ≤ f.left ⁻¹ᵁ T := (X.left.basicOpen_le t).trans hle₁
  have h₂ : RingHom.IsStandardSmoothOfRelativeDimension d (f.left.appLE T V₂ hle₂).hom := by
    convert zero_add d ▸
      (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
        (Rᵣ := Γ(X.left, V₂)) t).comp h₁
    exact congrArg CommRingCat.Hom.hom
      (f.left.appLE_map hle₁ (homOfLE (X.left.basicOpen_le t)).op).symm
  -- coordinates
  let c₁ : CoordinateSystem k Γ(Y.left, T) (Fin m) :=
    basicOpenCoordinates Y (hU₀.basicOpen g₁) g (basicOpenCoordinates Y hU₀ g₁ c₀)
  let : Algebra Γ(Y.left, T) Γ(X.left, V₂) := (f.left.appLE T V₂ hle₂).hom.toAlgebra
  have : IsScalarTower k Γ(Y.left, T) Γ(X.left, V₂) := by
    refine .of_algebraMap_eq' ?_
    exact (pullbackSections f hle₂).comp_algebraMap.symm
  have : Algebra.IsStandardSmoothOfRelativeDimension d Γ(Y.left, T) Γ(X.left, V₂) := h₂
  obtain ⟨c', hc'⟩ := c₁.exists_extend (B := Γ(X.left, V₂)) d
  exact ⟨⟨V₂, T, (hV.basicOpen s).basicOpen t, (hU₀.basicOpen g₁).basicOpen g, hle₂, m, c₁, c', hc'⟩,
    hxt, ht, (Y.left.basicOpen_le g).trans hg₁⟩

/-- The sources of the charts adapted to the morphism cover. -/
theorem exists_fibreChart (x : X.left) : ∃ c : FibreChart f d, x ∈ c.source := by
  obtain ⟨c, hc, -, -⟩ := exists_fibreChart_subset f d (W := ⊤) (W' := ⊤) (x := x) trivial trivial
  exact ⟨c, hc⟩

end ClassicalLanglands.SixOperations

end

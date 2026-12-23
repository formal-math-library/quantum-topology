import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The rigidity lemma over an algebraically closed field

A morphism `X ⊗ T ⟶ Z` of `K`-schemes, with `X` proper and integral and `Z` separated, which
contracts one slice `X × {t₀}` to a point, factors through the projection to `T`. For the dual of
an abelian variety this makes the classifying morphism `A ⊗ A^∨ ⟶ A^∨` of the bundle
`m^*P ⊗ p^*P⁻¹ ⊗ q^*P⁻¹` constant, so that the Poincaré bundle is a biextension.

## Main results

* `AlgebraicGeometry.eq_snd_comp_of_slice_eq`: the rigidity lemma.
* `AlgebraicGeometry.eq_const_of_slices_eq`: a morphism constant on both slices is constant.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry

variable {K : Type u} [Field K]

/-- A morphism from an integral scheme proper over a field to an affine scheme is constant on
points. -/
theorem apply_eq_of_isAffine_of_universallyClosed {X U : Scheme.{u}} (s : X ⟶ Spec (.of K))
    [UniversallyClosed s] [IsIntegral X] [IsAffine U] (g : X ⟶ U) (x y : X) : g x = g y := by
  let _ := (isField_of_universallyClosed K s).toField
  have : Subsingleton (Spec Γ(X, ⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(X, ⊤)))
  have h := congrArg (fun q => q ≫ U.isoSpec.inv) (Scheme.toSpecΓ_naturality g)
  simp only [Category.assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id] at h
  rw [h]
  simp only [Scheme.Hom.comp_apply, Subsingleton.elim (X.toSpecΓ x) (X.toSpecΓ y)]

variable [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
/-- **Rigidity lemma**: if `X` is proper and integral and a morphism `f : X ⊗ T ⟶ Z` sends one
slice `X × {t₀}` to a point, then `f` is the projection to `T` followed by a slice of `f`. -/
theorem eq_snd_comp_of_slice_eq {X T Z : Over (Spec (.of K))} [IsProper X.hom] [IsIntegral X.left]
    [LocallyOfFiniteType T.hom] [IsIntegral (X ⊗ T).left] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] (x₀ : 𝟙_ _ ⟶ X) (t₀ : 𝟙_ _ ⟶ T) (z₀ : 𝟙_ _ ⟶ Z)
    (f : X ⊗ T ⟶ Z) (h : lift (𝟙 X) (toUnit X ≫ t₀) ≫ f = toUnit X ≫ z₀) :
    f = lift (toUnit _ ≫ x₀) (snd X T) ≫ f := by
  let S := Spec (.of K)
  let point : S := IsLocalRing.closedPoint K
  have : IsProper (snd X T).left := by dsimp; infer_instance
  have : LocallyOfFiniteType (X ⊗ T).hom := by dsimp; infer_instance
  have : JacobsonSpace (X ⊗ T).left :=
    LocallyOfFiniteType.jacobsonSpace (Y := Spec _) (X ⊗ T).hom
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) T.hom
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show z₀.left point ∈ (⊤ : Z.left.Opens) from trivial)
  let W : Set (X ⊗ T).left := (f.left ⁻¹ᵁ U : (X ⊗ T).left.Opens)ᶜ
  have hW : IsClosed W := (f.left ⁻¹ᵁ U).isOpen.isClosed_compl
  have hC : IsClosed ((snd X T).left '' W) := (snd X T).left.isClosedMap _ hW
  -- closed points of `X ⊗ T` are pairs of rational points
  have hpoints : ∀ w : (X ⊗ T).left, IsClosed {w} →
      ∃ c : 𝟙_ (Over S) ⟶ X ⊗ T, c.left point = w := fun w hw =>
    ⟨Over.homMk (pointOfClosedPoint (X ⊗ T).hom w hw) (pointOfClosedPoint_comp _ _ _),
      pointOfClosedPoint_apply (X ⊗ T).hom w hw point⟩
  have hext : ∀ {V : Over S} [LocallyOfFiniteType V.hom] (a b : 𝟙_ (Over S) ⟶ V),
      a.left point = b.left point → a = b := fun a b hab =>
    Over.OverMorphism.ext (ext_of_apply_closedPoint_eq _ (Over.w a) (Over.w b) hab)
  -- the contracted slice avoids the image of `W`
  have ht₀ : IsClosed ({t₀.left point} : Set T.left) := by
    have := isClosedImmersion_of_comp_eq_id (Y := S) T.hom t₀.left (Over.w t₀)
    have := t₀.left.isClosedEmbedding.isClosed_range
    have hr : Set.range t₀.left = {t₀.left point} := Set.eq_singleton_iff_unique_mem.2
      ⟨⟨point, rfl⟩, by
        rintro _ ⟨a, rfl⟩
        exact congrArg t₀.left (Subsingleton.elim (α := S) a point)⟩
    rwa [hr] at this
  have hmem : t₀.left point ∉ (snd X T).left '' W := by
    rintro ⟨w, hwW, hw⟩
    obtain ⟨v, ⟨hvW, hv⟩, hvc⟩ := nonempty_inter_closedPoints
      (Z := W ∩ (snd X T).left ⁻¹' {t₀.left point}) ⟨w, hwW, hw⟩
      (hW.inter (ht₀.preimage (snd X T).left.continuous)).isLocallyClosed
    obtain ⟨c, hc⟩ := hpoints v hvc
    have ht : c ≫ snd X T = t₀ := hext _ _ (by
      rw [Over.comp_left, Scheme.Hom.comp_apply, hc]; exact hv)
    have hfc : c ≫ f = z₀ := by
      have : c = (c ≫ fst X T) ≫ lift (𝟙 X) (toUnit X ≫ t₀) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [ht]
      rw [this, Category.assoc, h, ← Category.assoc, Subsingleton.elim (_ ≫ toUnit X) (𝟙 _),
        Category.id_comp]
    refine hvW ?_
    change f.left v ∈ U
    rwa [← hc, ← Scheme.Hom.comp_apply, ← Over.comp_left, hfc]
  -- the slices over the other points are proper and map into the affine open
  have hconst : ∀ τ : 𝟙_ (Over S) ⟶ T, τ.left point ∉ (snd X T).left '' W → ∀ a b : X.left,
      (lift (𝟙 X) (toUnit X ≫ τ) ≫ f).left a = (lift (𝟙 X) (toUnit X ≫ τ) ≫ f).left b := by
    intro τ hτ a b
    have hrange : Set.range (lift (𝟙 X) (toUnit X ≫ τ) ≫ f).left ⊆ Set.range U.ι := by
      rintro _ ⟨a, rfl⟩
      rw [Scheme.Opens.range_ι]
      by_contra ha
      refine hτ ⟨(lift (𝟙 X) (toUnit X ≫ τ)).left a, ha, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, Over.comp_left,
        Scheme.Hom.comp_apply]
      exact congrArg τ.left (Subsingleton.elim (α := S) _ point)
    have : IsAffine U := hU
    have := apply_eq_of_isAffine_of_universallyClosed X.hom (IsOpenImmersion.lift U.ι _ hrange) a b
    rw [← IsOpenImmersion.lift_fac U.ι _ hrange, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      this]
  ext1
  have hdense : Dense ((snd X T).left ⁻¹' ((snd X T).left '' W)ᶜ) :=
    (hC.isOpen_compl.preimage (snd X T).left.continuous).dense
      ⟨(lift x₀ t₀).left point, by
        change (snd X T).left ((lift x₀ t₀).left point) ∉ _
        rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]⟩
  have : LocallyOfFiniteType (f.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  refine ext_of_apply_eq Z.hom _
    (hC.isOpen_compl.preimage (snd X T).left.continuous).isLocallyClosed hdense
    (fun w hwV hw => ?_) (by simp)
  obtain ⟨c, rfl⟩ := hpoints w hw
  have hτ : (c ≫ snd X T).left point ∉ (snd X T).left '' W := by
    rw [Over.comp_left, Scheme.Hom.comp_apply]; exact hwV
  have hc : c = (c ≫ fst X T) ≫ lift (𝟙 X) (toUnit X ≫ c ≫ snd X T) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hc₀ : c ≫ lift (toUnit _ ≫ x₀) (snd X T) =
      x₀ ≫ lift (𝟙 X) (toUnit X ≫ c ≫ snd X T) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc f.left (c.left point) = (c ≫ f).left point := rfl
    _ = (lift (𝟙 X) (toUnit X ≫ c ≫ snd X T) ≫ f).left ((c ≫ fst X T).left point) := by
      nth_rw 1 [hc]
      rfl
    _ = (lift (𝟙 X) (toUnit X ≫ c ≫ snd X T) ≫ f).left (x₀.left point) := hconst _ hτ _ _
    _ = ((c ≫ lift (toUnit _ ≫ x₀) (snd X T)) ≫ f).left point := by
      rw [hc₀]
      rfl
    _ = _ := rfl

/-- A morphism from a product to a separated scheme which is the same point on a slice of each
kind is constant. -/
theorem eq_const_of_slices_eq {X T Z : Over (Spec (.of K))} [IsProper X.hom] [IsIntegral X.left]
    [LocallyOfFiniteType T.hom] [IsIntegral (X ⊗ T).left] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] (x₀ : 𝟙_ _ ⟶ X) (t₀ : 𝟙_ _ ⟶ T) (z₀ : 𝟙_ _ ⟶ Z)
    (f : X ⊗ T ⟶ Z) (hX : lift (𝟙 X) (toUnit X ≫ t₀) ≫ f = toUnit X ≫ z₀)
    (hT : lift (toUnit T ≫ x₀) (𝟙 T) ≫ f = toUnit T ≫ z₀) :
    f = toUnit _ ≫ z₀ := by
  have : lift (toUnit (X ⊗ T) ≫ x₀) (snd X T) = snd X T ≫ lift (toUnit T ≫ x₀) (𝟙 T) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [eq_snd_comp_of_slice_eq x₀ t₀ z₀ f hX, this, Category.assoc, hT, ← Category.assoc,
    comp_toUnit]

end AlgebraicGeometry

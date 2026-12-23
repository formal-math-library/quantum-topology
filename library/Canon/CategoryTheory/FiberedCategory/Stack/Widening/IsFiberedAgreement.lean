import Canon.CategoryTheory.FiberedCategory.Stack
import Canon.Models.PrefiberedNotFibered

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace CategoryTheory.Functor.StackAgreement

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮)

/-- Mathlib's strongly cartesian arrows over `f` are the source's cartesian arrows lying over `f`:
`φ : ξ ⟶ η` lies over `f` and, for any `ψ : ζ ⟶ η` and any `h : p ζ ⟶ p ξ` with
`p φ ∘ h = p ψ`, there is a unique `θ : ζ ⟶ ξ` with `p θ = h` and `φ ∘ θ = ψ`.
See more: Schommer-Pries, Classification of 2d extended TFTs, §B.2, Definition B.4,
pp. 267-268, pdf pp. 293-294.
Catalogue: qt-def-fibered-category. -/
theorem isStronglyCartesian_iff_cartesian {U V : 𝒮} {ξ η : 𝒳} (f : U ⟶ V) (φ : ξ ⟶ η) :
    p.IsStronglyCartesian f φ ↔ p.IsHomLift f φ ∧
      ∀ {ζ : 𝒳} (ψ : ζ ⟶ η) (h : p.obj ζ ⟶ p.obj ξ), h ≫ p.map φ = p.map ψ →
        ∃! θ : ζ ⟶ ξ, p.map θ = h ∧ θ ≫ φ = ψ := by
  constructor
  · intro H
    subst_hom_lift p f φ
    refine ⟨inferInstance, fun {ζ} ψ h hh => ?_⟩
    have : p.IsHomLift (h ≫ p.map φ) ψ := by rw [hh]; infer_instance
    obtain ⟨θ, ⟨hθ, hθφ⟩, hu⟩ := H.universal_property' h ψ
    refine ⟨θ, ⟨(IsHomLift.eq_of_isHomLift p h θ).symm, hθφ⟩, fun θ' ⟨h₁, h₂⟩ => hu θ' ⟨?_, h₂⟩⟩
    subst h₁
    infer_instance
  · rintro ⟨hf, H⟩
    subst_hom_lift p f φ
    exact
      { universal_property' := by
          intro ζ g ψ _
          obtain ⟨θ, ⟨h₁, h₂⟩, hu⟩ := H ψ g (IsHomLift.eq_of_isHomLift p _ ψ)
          refine ⟨θ, ⟨?_, h₂⟩, fun θ' ⟨_, h₂'⟩ =>
            hu θ' ⟨(IsHomLift.eq_of_isHomLift p g θ').symm, h₂'⟩⟩
          subst h₁
          infer_instance }

/-- `φ` lies over `f` (Mathlib's `IsHomLift`) iff `p ξ = U` and `p φ` is `f`, transported along
`p ξ = U` and `p η = V`: this is how the source's notion of an arrow lying over `f` is read here.

See more: Schommer-Pries, Classification of 2d extended TFTs, §B.2, Definition B.5, p. 268,
pdf p. 294.
Catalogue: qt-def-fibered-category. -/
theorem isHomLift_iff_map_eq {U V : 𝒮} {ξ η : 𝒳} (f : U ⟶ V) (φ : ξ ⟶ η)
    (hη : p.obj η = V) :
    p.IsHomLift f φ ↔ ∃ hξ : p.obj ξ = U, p.map φ = eqToHom hξ ≫ f ≫ eqToHom hη.symm :=
  ⟨fun _ => ⟨IsHomLift.domain_eq p f φ, IsHomLift.fac' p f φ⟩,
    fun ⟨hξ, h⟩ => IsHomLift.of_fac' p f φ hξ hη h⟩

/-- Mathlib's fibered categories are the source's: `p` is fibered iff, given `f : U ⟶ V` and an
object `η` with `p η = V`, there is an arrow `φ : ξ ⟶ η` with `p φ = f` that is cartesian
(Definition B.4, written out). Mathlib's own definition (prefibered, weakly cartesian arrows
compose) and the source's agree only by this theorem.
See more: Schommer-Pries, Classification of 2d extended TFTs, §B.2, Definition B.5, p. 268,
pdf p. 294.
Catalogue: qt-def-fibered-category. -/
theorem isFibered_iff_cartesian_lifts :
    p.IsFibered ↔ ∀ {U V : 𝒮} (f : U ⟶ V) (η : 𝒳) (hη : p.obj η = V),
      ∃ (ξ : 𝒳) (φ : ξ ⟶ η) (hξ : p.obj ξ = U),
        p.map φ = eqToHom hξ ≫ f ≫ eqToHom hη.symm ∧
        ∀ {ζ : 𝒳} (ψ : ζ ⟶ η) (h : p.obj ζ ⟶ p.obj ξ), h ≫ p.map φ = p.map ψ →
          ∃! θ : ζ ⟶ ξ, p.map θ = h ∧ θ ≫ φ = ψ := by
  constructor
  · intro _ U V f η hη
    obtain ⟨ξ, φ, _⟩ := IsPreFibered.exists_isCartesian p hη f
    obtain ⟨hl, H⟩ := (isStronglyCartesian_iff_cartesian p f φ).1 inferInstance
    obtain ⟨hξ, hm⟩ := (isHomLift_iff_map_eq p f φ hη).1 hl
    exact ⟨ξ, φ, hξ, hm, H⟩
  · intro h
    refine IsFibered.of_exists_isStronglyCartesian fun η U f => ?_
    obtain ⟨ξ, φ, hξ, hm, H⟩ := h f η rfl
    exact ⟨ξ, φ, (isStronglyCartesian_iff_cartesian p f φ).2
      ⟨(isHomLift_iff_map_eq p f φ rfl).2 ⟨hξ, hm⟩, H⟩⟩

/-- The same agreement in Mathlib's vocabulary: `p` is fibered iff every base arrow
`f : R ⟶ p a` has a strongly cartesian lift `φ : b ⟶ a`. The backward direction is Mathlib's
`IsFibered.of_exists_isStronglyCartesian`; the forward one rests on Mathlib's fact that in a
fibered category cartesian arrows are strongly cartesian.
See more: Schommer-Pries, Classification of 2d extended TFTs, §B.2, Definition B.5, p. 268,
pdf p. 294.
Catalogue: qt-def-fibered-category. -/
theorem isFibered_iff_exists_isStronglyCartesian :
    p.IsFibered ↔ ∀ (a : 𝒳) (R : 𝒮) (f : R ⟶ p.obj a),
      ∃ (b : 𝒳) (φ : b ⟶ a), p.IsStronglyCartesian f φ := by
  constructor
  · intro _ a R f
    obtain ⟨b, φ, _⟩ := IsPreFibered.exists_isCartesian' (p := p) f
    exact ⟨b, φ, IsFibered.isStronglyCartesian_of_isCartesian p f φ⟩
  · exact IsFibered.of_exists_isStronglyCartesian

/-- The source's ⸤cartesian⸥ read as SGA 1's weak notion (Mathlib's `IsCartesian`) gives another
notion: the functor from the subsets of `Fin 2` to `Fin 3` with `∅, {1} ↦ 0`, `{0} ↦ 1`,
`{0, 1} ↦ 2` has weakly cartesian lifts of every base arrow (it is prefibered), yet fails
Definition B.5: the only lift of `1 ⟶ 2` at `{0, 1}` is `{0} ⟶ {0, 1}`, and `{1} ⟶ {0, 1}` over
`0 ≤ 2` does not factor through it.
See more: Schommer-Pries, Classification of 2d extended TFTs, §B.2, Definitions B.4, B.5,
pp. 267-268, pdf pp. 293-294.
Catalogue: qt-def-fibered-category. -/
theorem prefibered_not_fibered :
    PrefiberedNotFibered.projFunctor.IsPreFibered ∧
      ¬ PrefiberedNotFibered.projFunctor.IsFibered := by
  refine ⟨PrefiberedNotFibered.isPreFibered, fun h => ?_⟩
  obtain ⟨ξ, φ, hξ, -, H⟩ := (isFibered_iff_cartesian_lifts _).1 h
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) ({0, 1} : Finset (Fin 2)) (by decide)
  have hξ' : PrefiberedNotFibered.proj ξ = 1 := hξ
  obtain ⟨θ, -, -⟩ := H (ζ := {1}) (homOfLE (by decide))
    (homOfLE (show PrefiberedNotFibered.proj {1} ≤ PrefiberedNotFibered.proj ξ by
      rw [hξ']; decide)) (Subsingleton.elim _ _)
  exact PrefiberedNotFibered.not_le_of_proj_eq_one ξ hξ' (leOfHom θ)

end CategoryTheory.Functor.StackAgreement

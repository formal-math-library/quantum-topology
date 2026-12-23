import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy

/-!
# Arrows over maps of ordinals

For a functor to the opposite of the simplex category, arrows that lie over a given map of ordinals,
the map being written as a function; its composites can then be compared value by value.

## Main definitions

* `ComplementaryLemmas.CoherentModules.IsOver`: an arrow lies over a map.
* `ComplementaryLemmas.CoherentModules.IsCoOver`: it is moreover strongly cocartesian.
-/

universe v w u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat InfinityCat.HomotopyAction

namespace ComplementaryLemmas

namespace CoherentModules

/-- The arrow from `[b]` to `[a]` given by a monotone map. -/
abbrev ordHom {a b : ℕ} (θ : Fin (a + 1) →o Fin (b + 1)) : ordinal.{u} b ⟶ ordinal a :=
  Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋a⦌) ⟶ DeltaN.of fun _ => ⦋b⦌ from
    fun _ => SimplexCategory.mkHom θ)

variable {𝒵 : Type w} [Category.{v} 𝒵] (Q : 𝒵 ⥤ (DeltaN.{u} 1)ᵒᵖ) {a b c : ℕ} {x y z : 𝒵}

/-- An arrow lies over the map `θ` of ordinals. -/
def IsOver (θ : Fin (a + 1) → Fin (b + 1)) (φ : x ⟶ y) : Prop :=
  ∃ h : Monotone θ, Q.IsHomLift (ordHom ⟨θ, h⟩) φ

/-- An arrow is strongly cocartesian over the map `θ` of ordinals. -/
def IsCoOver (θ : Fin (a + 1) → Fin (b + 1)) (φ : x ⟶ y) : Prop :=
  ∃ h : Monotone θ, Q.IsStronglyCocartesian (ordHom ⟨θ, h⟩) φ

variable {Q} {θ : Fin (a + 1) → Fin (b + 1)} {θ' : Fin (b + 1) → Fin (c + 1)}
  {θ'' : Fin (a + 1) → Fin (c + 1)} {φ : x ⟶ y} {ψ ψ' : y ⟶ z} {χ : x ⟶ z}

/-- A cocartesian arrow over a map lies over it. -/
theorem IsCoOver.isOver (h : IsCoOver Q θ φ) : IsOver Q θ φ :=
  ⟨h.1, h.2.toIsHomLift⟩

/-- Composites lie over composites. -/
theorem IsOver.comp (h : IsOver Q θ' φ) (h' : IsOver Q θ ψ) (e : ∀ i, θ' (θ i) = θ'' i) :
    IsOver Q θ'' (φ ≫ ψ) := by
  obtain rfl : θ' ∘ θ = θ'' := funext e
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨m.comp m', inferInstanceAs (Q.IsHomLift (ordHom ⟨θ', m⟩ ≫ ordHom ⟨θ, m'⟩) (φ ≫ ψ))⟩

/-- Composites of cocartesian arrows are cocartesian. -/
theorem IsCoOver.comp (h : IsCoOver Q θ' φ) (h' : IsCoOver Q θ ψ) (e : ∀ i, θ' (θ i) = θ'' i) :
    IsCoOver Q θ'' (φ ≫ ψ) := by
  obtain rfl : θ' ∘ θ = θ'' := funext e
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨m.comp m',
    inferInstanceAs (Q.IsStronglyCocartesian (ordHom ⟨θ', m⟩ ≫ ordHom ⟨θ, m'⟩) (φ ≫ ψ))⟩

/-- The second factor of a cocartesian arrow is cocartesian if the first one is. -/
theorem IsCoOver.of_comp (h : IsCoOver Q θ' φ) (h'' : IsCoOver Q θ'' (φ ≫ ψ)) (h' : IsOver Q θ ψ)
    (e : ∀ i, θ' (θ i) = θ'' i) : IsCoOver Q θ ψ := by
  obtain rfl : θ' ∘ θ = θ'' := funext e
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  obtain ⟨m'', h''⟩ := h''
  have : Q.IsStronglyCocartesian (ordHom ⟨θ', m⟩ ≫ ordHom ⟨θ, m'⟩) (φ ≫ ψ) := h''
  exact ⟨m', Functor.IsStronglyCocartesian.of_comp (p := Q) (f := ordHom ⟨θ', m⟩) (φ := φ)⟩

/-- Arrows out of the target of a cocartesian arrow are determined by their composites with it. -/
theorem IsCoOver.hom_ext (h : IsCoOver Q θ' φ) (h₁ : IsOver Q θ ψ) (h₂ : IsOver Q θ ψ')
    (e : φ ≫ ψ = φ ≫ ψ') : ψ = ψ' := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  exact Functor.IsStronglyCocartesian.ext Q (ordHom ⟨θ', m⟩) φ (ordHom ⟨θ, m'⟩) e

/-- Arrows factor through cocartesian arrows. -/
theorem IsCoOver.exists_fac (h : IsCoOver Q θ' φ) (h' : IsOver Q θ'' χ) (m : Monotone θ)
    (e : ∀ i, θ' (θ i) = θ'' i) : ∃ ψ : y ⟶ z, IsOver Q θ ψ ∧ φ ≫ ψ = χ := by
  obtain rfl : θ' ∘ θ = θ'' := funext e
  obtain ⟨m', h⟩ := h
  obtain ⟨m'', h'⟩ := h'
  have e' : ordHom.{u} ⟨θ' ∘ θ, m''⟩ = ordHom ⟨θ', m'⟩ ≫ ordHom ⟨θ, m⟩ := rfl
  exact ⟨Functor.IsStronglyCocartesian.map Q (ordHom ⟨θ', m'⟩) φ e' χ,
    ⟨m, Functor.IsStronglyCocartesian.map_isHomLift Q (ordHom ⟨θ', m'⟩) φ e' χ⟩,
    Functor.IsStronglyCocartesian.fac Q (ordHom ⟨θ', m'⟩) φ e' χ⟩

/-- The source of an arrow over a map of ordinals. -/
theorem IsOver.source (h : IsOver Q θ φ) : Q.obj x = ordinal b :=
  haveI := h.2
  IsHomLift.domain_eq Q (ordHom ⟨θ, h.1⟩) φ

/-- The target of an arrow over a map of ordinals. -/
theorem IsOver.target (h : IsOver Q θ φ) : Q.obj y = ordinal a :=
  haveI := h.2
  IsHomLift.codomain_eq Q (ordHom ⟨θ, h.1⟩) φ

/-- Maps of ordinals with the same values. -/
theorem IsOver.congr {θ₁ : Fin (a + 1) → Fin (b + 1)} (h : IsOver Q θ φ) (e : ∀ i, θ i = θ₁ i) :
    IsOver Q θ₁ φ :=
  (funext e : θ = θ₁) ▸ h

/-- Maps of ordinals with the same values. -/
theorem IsCoOver.congr {θ₁ : Fin (a + 1) → Fin (b + 1)} (h : IsCoOver Q θ φ)
    (e : ∀ i, θ i = θ₁ i) : IsCoOver Q θ₁ φ :=
  (funext e : θ = θ₁) ▸ h

/-- A cocartesian arrow over an identity is an isomorphism. -/
theorem IsCoOver.isIso (h : IsCoOver Q (id : Fin (a + 1) → Fin (a + 1)) φ) : IsIso φ :=
  haveI : Q.IsStronglyCocartesian (𝟙 (ordinal a)) φ := h.2
  Functor.IsStronglyCocartesian.isIso_of_base_isIso Q (𝟙 (ordinal.{u} a)) φ

/-- An isomorphism over an identity is cocartesian. -/
theorem IsOver.isCoOver [IsIso φ] (h : IsOver Q (id : Fin (a + 1) → Fin (a + 1)) φ) :
    IsCoOver Q (id : Fin (a + 1) → Fin (a + 1)) φ :=
  haveI : Q.IsHomLift (𝟙 (ordinal a)) φ := h.2
  ⟨monotone_id, (inferInstance : Q.IsStronglyCocartesian (𝟙 (ordinal.{u} a)) φ)⟩

/-- An identity lies over an identity. -/
theorem isOver_id (h : Q.obj x = ordinal a) :
    IsOver Q (id : Fin (a + 1) → Fin (a + 1)) (𝟙 x) :=
  ⟨monotone_id, (IsHomLift.id h : Q.IsHomLift (𝟙 (ordinal.{u} a)) (𝟙 x))⟩

/-- An identity of objects over an ordinal is cocartesian over the identity. -/
theorem isCoOver_eqToHom (h : x = y) (hy : Q.obj y = ordinal a) :
    IsCoOver Q (id : Fin (a + 1) → Fin (a + 1)) (eqToHom h) := by
  subst h
  exact (isOver_id hy).isCoOver

end CoherentModules

end ComplementaryLemmas

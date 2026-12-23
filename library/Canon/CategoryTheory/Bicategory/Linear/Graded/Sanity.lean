/-
Tests for graded additive 2-categories given by graded additive categories of 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.Graded
import Canon.Bicategory.GradedAdditive.Sanity
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Tests for `CategoryTheory.Bicategory.IsGradedAdditive`

The notion is that of an additive grading of a bicategory (`Bicategory.Grading.IsAdditive`), in
both directions. So `B(ℤ-Mod)` with every 2-morphism of degree `0`, and its translation closure,
are examples. The translation closure with a 2-morphism from `M{t}` to `N{t'}` placed in degree
`t' * t' - t * t` is not: its categories of 1-morphisms are graded additive and its constraints
have degree `0`, but whiskering changes degrees.
-/

namespace CategoryTheory.Bicategory.LinearGradedSanity

universe w v u

open Bicategory Limits GradedPreadditive

attribute [local instance] singleObjHomPreadditive

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- Link, one way: the graded additive categories of 1-morphisms of a graded additive 2-category
are those of an additive grading of the bicategory. -/
theorem exists_isAdditive_grading [∀ a b : B, GradedAdditive (a ⟶ b)] [IsGradedAdditive B] :
    ∃ G : Grading B, G.IsAdditive ∧
      ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), G.deg f g n = homDeg f g n :=
  ⟨{ whiskerLeft_add := IsLocallyAdditive.whiskerLeft_add
     add_whiskerRight := IsLocallyAdditive.add_whiskerRight
     deg := fun f g n => homDeg f g n
     isInternal := fun f g => isInternal f g
     id_mem := fun f => id_mem f
     comp_mem := fun hη hθ => comp_mem hη hθ
     whiskerLeft_mem := fun f => IsGradedAdditive.whiskerLeft_mem f
     whiskerRight_mem := fun h => IsGradedAdditive.whiskerRight_mem h
     associator_hom_mem := IsGradedAdditive.associator_mem
     leftUnitor_hom_mem := IsGradedAdditive.leftUnitor_mem
     rightUnitor_hom_mem := IsGradedAdditive.rightUnitor_mem },
    { hasZeroObject := fun _ _ => GradedAdditive.hasZeroObject
      exists_bicone := fun f g => by
        obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := GradedAdditive.exists_bicone f g
        exact ⟨c, hc, h₃, h₄, h₁, h₂⟩ },
    fun _ _ _ => rfl⟩

/-- Link, the other way: an additive grading of a bicategory makes its categories of
1-morphisms graded additive and the bicategory a graded additive 2-category. -/
theorem exists_isGradedAdditive (G : Grading B) (h : G.IsAdditive) :
    ∃ A : ∀ a b : B, GradedAdditive (a ⟶ b),
      (∀ (a b : B) (f g : a ⟶ b) (n : ℤ), (A a b).homDeg f g n = G.deg f g n) ∧
        @IsGradedAdditive B _ _ A := by
  let A : ∀ a b : B, GradedAdditive (a ⟶ b) := fun a b =>
    { homDeg := fun f g n => G.deg f g n
      isInternal := fun f g => G.isInternal f g
      id_mem := fun f => G.id_mem f
      comp_mem := fun hη hθ => G.comp_mem hη hθ
      hasZeroObject := h.hasZeroObject a b
      exists_bicone := fun f g => by
        obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := h.exists_bicone f g
        exact ⟨c, hc, h₃, h₄, h₁, h₂⟩ }
  refine ⟨A, fun _ _ _ _ _ => rfl, @IsGradedAdditive.mk B _ _ A ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine ⟨fun a b => ?_, G.whiskerLeft_add, G.add_whiskerRight⟩
    have := h.hasZeroObject a b
    have := h.hasBinaryBiproducts a b
    have : HasFiniteProducts (a ⟶ b) := hasFiniteProducts_of_has_binary_and_terminal
    exact HasFiniteBiproducts.of_hasFiniteProducts
  · exact fun f => G.whiskerLeft_mem f
  · exact fun h => G.whiskerRight_mem h
  · exact fun f g h => G.associator_hom_mem f g h
  · exact fun f => G.leftUnitor_hom_mem f
  · exact fun f => G.rightUnitor_hom_mem f

/-- Example: `B(ℤ-Mod)` with every 2-morphism of degree `0` is a graded additive 2-category, and
one with a nonzero 1-morphism: the group `ℤ` has a nonzero identity. -/
theorem exists_isGradedAdditive_id_ne_zero :
    ∃ (B : Type) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (_ : ∀ a b : B, GradedAdditive (a ⟶ b)),
      IsGradedAdditive B ∧ ∃ (a b : B) (f : a ⟶ b), 𝟙 f ≠ 0 := by
  obtain ⟨A, -, hA⟩ := exists_isGradedAdditive intModGrading intModGrading_isAdditive
  exact ⟨IntMod, inferInstance, _, A, hA, _, _, intModZ, id_intModZ_ne_zero⟩

/-- The identity of the abelian group `ℤ ⊗ ℤ` is not zero. -/
theorem id_intModZ_comp_ne_zero : 𝟙 (intModZ ≫ intModZ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ : intModZ ≫ intModZ ⟶ intModZ ≫ intModZ =>
    (TensorProduct.lid ℤ ℤ) ((ModuleCat.Hom.hom φ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))) h
  simp at h1

/-- Example: in the translation closure of `B(ℤ-Mod)` whiskering on either side carries a
nonzero 2-morphism of degree `1`, the identity of `ℤ` from `ℤ{0}` to `ℤ{1}`, to nonzero
2-morphisms of degree `1`. -/
theorem exists_isGradedAdditive_whisker_degree_one :
    ∃ (B : Type) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (_ : ∀ a b : B, GradedAdditive (a ⟶ b)),
      IsGradedAdditive B ∧ ∃ (a : B) (f g h : a ⟶ a) (η : g ⟶ h), η ∈ homDeg g h 1 ∧
        (f ◁ η ∈ homDeg (f ≫ g) (f ≫ h) 1 ∧ f ◁ η ≠ 0) ∧
          η ▷ f ∈ homDeg (g ≫ f) (h ≫ f) 1 ∧ η ▷ f ≠ 0 := by
  obtain ⟨A, hA, hG⟩ := exists_isGradedAdditive (Translated.grading (G := intModGrading))
    (Translated.isAdditive (G := intModGrading) intModGrading_isAdditive)
  let star : Translated IntMod := ⟨MonoidalSingleObj.star _⟩
  let F : ℤ → (star ⟶ star) := fun t => Translated.shift intModZ t
  let η : F 0 ⟶ F 1 := (𝟙 intModZ : intModZ ⟶ intModZ)
  have hη : η ∈ (A star star).homDeg (F 0) (F 1) 1 := by
    rw [hA]
    exact (translated_intMod_deg 0 1 1 η).2 (Or.inl (by norm_num))
  refine ⟨Translated IntMod, inferInstance, _, A, hG, star, F 0, F 0, F 1, η, hη,
    ⟨@IsGradedAdditive.whiskerLeft_mem _ _ _ A hG _ _ _ (F 0) _ _ η 1 hη, ?_⟩,
    @IsGradedAdditive.whiskerRight_mem _ _ _ A hG _ _ _ _ _ η (F 0) 1 hη, ?_⟩
  · intro h
    exact id_intModZ_comp_ne_zero
      ((Bicategory.whiskerLeft_id intModZ intModZ).symm.trans h)
  · intro h
    exact id_intModZ_comp_ne_zero
      ((Bicategory.id_whiskerRight intModZ intModZ).symm.trans h)

/-- Non-example (whiskering must preserve degrees): in the translation closure of `B(ℤ-Mod)`,
place a 2-morphism from `M{t}` to `N{t'}` in degree `t' * t' - t * t`. The categories of
1-morphisms are graded additive, composition is additive and the constraints have degree `0`,
yet this is not a graded additive 2-category. -/
theorem exists_not_isGradedAdditive :
    ∃ (B : Type) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (_ : ∀ a b : B, GradedAdditive (a ⟶ b)), IsLocallyAdditive B ∧
      (∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
        (α_ f g h).hom ∈ homDeg ((f ≫ g) ≫ h) (f ≫ g ≫ h) 0) ∧
      (∀ {a b : B} (f : a ⟶ b), (λ_ f).hom ∈ homDeg (𝟙 a ≫ f) f 0 ∧
        (ρ_ f).hom ∈ homDeg (f ≫ 𝟙 b) f 0) ∧
      ¬ IsGradedAdditive B := by
  obtain ⟨A₀, -, h₀⟩ := exists_isGradedAdditive (Translated.grading (G := intModGrading))
    (Translated.isAdditive (G := intModGrading) intModGrading_isAdditive)
  let D := fun {a b : Translated IntMod} (f g : a ⟶ b) (n : ℤ) =>
    intModGrading.deg f.1 g.1 (n + f.2 * f.2 - g.2 * g.2)
  have hD : ∀ {a b : Translated IntMod} (f g : a ⟶ b) (η : f ⟶ g) (n : ℤ),
      η ∈ D f g n ↔ n = g.2 * g.2 - f.2 * f.2 ∨ η = 0 := fun f g η n =>
    (intModGrading_deg f.1 g.1 _ η).trans (or_congr_left (by omega))
  let A : ∀ a b : Translated IntMod, GradedAdditive (a ⟶ b) := fun a b =>
    { homDeg := fun f g n => D f g n
      isInternal := fun f g => GradedModule.isInternal_comp_equiv
        ((Equiv.addRight (f.2 * f.2)).trans (Equiv.subRight (g.2 * g.2)))
        (intModGrading.isInternal f.1 g.1)
      id_mem := fun f => (hD f f _ 0).2 (Or.inl (sub_self _).symm)
      comp_mem := fun {f g h s t η θ} hη hθ =>
        @Grading.mem_of_eq _ _ _ intModGrading _ _ f.1 h.1
          (s + f.2 * f.2 - g.2 * g.2 + (t + g.2 * g.2 - h.2 * h.2))
          (s + t + f.2 * f.2 - h.2 * h.2) (by ring) _ (intModGrading.comp_mem hη hθ)
      hasZeroObject := (A₀ a b).hasZeroObject
      exists_bicone := fun f g => by
        obtain ⟨c, hc, -⟩ := (A₀ a b).exists_bicone f g
        exact ⟨c, hc, ⟨_, (hD _ _ _ _).2 (Or.inl rfl)⟩, ⟨_, (hD _ _ _ _).2 (Or.inl rfl)⟩,
          ⟨_, (hD _ _ _ _).2 (Or.inl rfl)⟩, ⟨_, (hD _ _ _ _).2 (Or.inl rfl)⟩⟩ }
  refine ⟨Translated IntMod, inferInstance, _, A,
    @IsGradedAdditive.toIsLocallyAdditive _ _ _ A₀ h₀,
    fun f g h => (hD _ _ _ _).2 (Or.inl ?_), fun f => ⟨(hD _ _ _ _).2 (Or.inl ?_),
      (hD _ _ _ _).2 (Or.inl ?_)⟩, fun hA => ?_⟩
  · show (0 : ℤ) = (f.2 + (g.2 + h.2)) * (f.2 + (g.2 + h.2)) -
      (f.2 + g.2 + h.2) * (f.2 + g.2 + h.2)
    ring
  · show (0 : ℤ) = f.2 * f.2 - (0 + f.2) * (0 + f.2)
    ring
  · show (0 : ℤ) = f.2 * f.2 - (f.2 + 0) * (f.2 + 0)
    ring
  · let star : Translated IntMod := ⟨MonoidalSingleObj.star _⟩
    let F : ℤ → (star ⟶ star) := fun t => Translated.shift intModZ t
    let η : F 0 ⟶ F 1 := (𝟙 intModZ : intModZ ⟶ intModZ)
    have hη : η ∈ (A star star).homDeg (F 0) (F 1) 1 := (hD _ _ η 1).2 (Or.inl (by rfl))
    have h1 := (hD _ _ _ 1).1 (@IsGradedAdditive.whiskerLeft_mem _ _ _ A hA _ _ _ (F 1) _ _ η 1 hη)
    rcases h1 with h1 | h1
    · change (1 : ℤ) = (1 + 1) * (1 + 1) - (1 + 0) * (1 + 0) at h1
      omega
    · exact id_intModZ_comp_ne_zero
        ((Bicategory.whiskerLeft_id intModZ intModZ).symm.trans h1)

section Strict

variable [∀ a b : B, GradedAdditive (a ⟶ b)]

/-- The equalities of 1-morphisms have degree `0`. -/
theorem eqToHom_mem_homDeg_zero {a b : B} {f g : a ⟶ b} (e : f = g) :
    eqToHom e ∈ homDeg f g 0 := by
  subst e
  exact id_mem f

/-- The notion of a strict 2-category: there the clauses on the associativity and unit
constraints hold by themselves, and a graded additive 2-category is one with additive composition
in which whiskering preserves degrees. -/
theorem isGradedAdditive_iff_of_strict [Bicategory.Strict B] :
    IsGradedAdditive B ↔ IsLocallyAdditive B ∧
      (∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h} {s : ℤ},
        η ∈ homDeg g h s → f ◁ η ∈ homDeg (f ≫ g) (f ≫ h) s) ∧
      ∀ {a b c : B} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c) {s : ℤ},
        η ∈ homDeg f g s → η ▷ h ∈ homDeg (f ≫ h) (g ≫ h) s := by
  refine ⟨fun hB => ⟨hB.toIsLocallyAdditive, hB.whiskerLeft_mem, hB.whiskerRight_mem⟩,
    fun ⟨h₁, h₂, h₃⟩ => @IsGradedAdditive.mk B _ _ _ h₁ h₂ h₃ (fun f g h => ?_) (fun f => ?_)
      fun f => ?_⟩
  · rw [Strict.associator_eqToIso]
    exact eqToHom_mem_homDeg_zero (Strict.assoc f g h)
  · rw [Strict.leftUnitor_eqToIso]
    exact eqToHom_mem_homDeg_zero (Strict.id_comp f)
  · rw [Strict.rightUnitor_eqToIso]
    exact eqToHom_mem_homDeg_zero (Strict.comp_id f)

/-- Horizontal composition in a graded additive 2-category is a graded additive functor of two
variables: it is biadditive and the composite of 2-morphisms of degrees `s` and `t` has degree
`s + t`. -/
theorem horizontalComp_mem_homDeg [IsGradedAdditive B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {η η' : f ⟶ f'} {θ θ' : g ⟶ g'} {s t : ℤ} (hη : η ∈ homDeg f f' s) (hθ : θ ∈ homDeg g g' t) :
    η ▷ g ≫ f' ◁ θ ∈ homDeg (f ≫ g) (f' ≫ g') (s + t) ∧
      (η + η') ▷ g ≫ f' ◁ θ = η ▷ g ≫ f' ◁ θ + η' ▷ g ≫ f' ◁ θ ∧
      η ▷ g ≫ f' ◁ (θ + θ') = η ▷ g ≫ f' ◁ θ + η ▷ g ≫ f' ◁ θ' := by
  refine ⟨comp_mem (IsGradedAdditive.whiskerRight_mem g hη)
    (IsGradedAdditive.whiskerLeft_mem f' hθ), ?_, ?_⟩
  · rw [IsLocallyAdditive.add_whiskerRight, Preadditive.add_comp]
  · rw [IsLocallyAdditive.whiskerLeft_add, Preadditive.comp_add]

/-- The notion of an enrichment in graded additive categories: in a strict 2-category with
additive composition, the 2-category is graded additive exactly when horizontal composition
carries 2-morphisms of degrees `s` and `t` to a 2-morphism of degree `s + t`. -/
theorem isGradedAdditive_iff_horizontalComp [Bicategory.Strict B] [IsLocallyAdditive B] :
    IsGradedAdditive B ↔
      ∀ {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {η : f ⟶ f'} {θ : g ⟶ g'} {s t : ℤ},
        η ∈ homDeg f f' s → θ ∈ homDeg g g' t →
          η ▷ g ≫ f' ◁ θ ∈ homDeg (f ≫ g) (f' ≫ g') (s + t) := by
  refine ⟨fun hB {a b c f f' g g' η θ s t} hη hθ => ?_, fun h => ?_⟩
  · exact comp_mem (hB.whiskerRight_mem g hη) (hB.whiskerLeft_mem f' hθ)
  refine isGradedAdditive_iff_of_strict.2 ⟨inferInstance, fun {a b c} f {g g' θ s} hθ => ?_,
    fun {a b c f f' η} g {s} hη => ?_⟩
  · simpa using h (id_mem f) hθ
  · simpa using h hη (id_mem g)

end Strict

/-- Example, with the bicategory named: `IntMod`, the delooping of the monoidal category of
abelian groups, with every 2-morphism of degree `0` is a graded additive 2-category. -/
theorem exists_isGradedAdditive_intMod :
    ∃ A : ∀ a b : IntMod, GradedAdditive (a ⟶ b),
      (∀ (a b : IntMod) (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g),
        η ∈ (A a b).homDeg f g n ↔ n = 0 ∨ η = 0) ∧
        @IsGradedAdditive IntMod _ _ A := by
  obtain ⟨A, hA, hG⟩ := exists_isGradedAdditive intModGrading intModGrading_isAdditive
  exact ⟨A, fun a b f g n η => by rw [hA]; exact intModGrading_deg f g n η, hG⟩

end CategoryTheory.Bicategory.LinearGradedSanity

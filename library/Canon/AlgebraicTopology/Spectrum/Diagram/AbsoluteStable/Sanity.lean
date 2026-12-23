import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable

section

open CategoryTheory Limits HomotopicalAlgebra OnePoint unitInterval PointedTop MatrixGroupSpectrum

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace WSpace.AbsoluteStableSanity

/-- An absolute level equivalence is a weak homotopy equivalence at every `A ∈ W`, not only at the
spheres. Catches the classes relative to `N` (levels `Sⁿ` only).
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
theorem absoluteLevelEquivalences_iff {X Y : WT} (f : X ⟶ Y) :
    absoluteLevelEquivalences f ↔ ∀ A : FiniteCW.{0}, (f.hom.app A).1.IsWeakHomotopyEquiv :=
  ⟨fun h A => h ⟨A, Set.mem_univ A⟩, fun h A => h A.1⟩

/-- An absolute level fibration is a Serre fibration at every `A ∈ W`.
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
theorem absoluteLevelFibrations_iff {X Y : WT} (f : X ⟶ Y) :
    absoluteLevelFibrations f ↔ ∀ A : FiniteCW.{0}, TopCat.IsSerreFibration ((eval A).map f) :=
  ⟨fun h A => h ⟨A, Set.mem_univ A⟩, fun h A => h A.1⟩

/-- The absolute q-cofibrations are, by definition, the maps with the left lifting property
against the absolute level acyclic fibrations (absolute level fibrations that are also absolute
level equivalences).
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
theorem absoluteQCofibrations_eq :
    absoluteQCofibrations = (absoluteLevelFibrations ⊓ absoluteLevelEquivalences).llp :=
  rfl

variable (hS : ∀ n, IsFiniteCW ((sphere ℝ).level n))

/-- Test, inclusion half: an absolute level equivalence is a level equivalence relative to `N`
(a weak homotopy equivalence at every sphere `Sⁿ`).
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
theorem absoluteLevelEquivalences_sphere {X Y : WT} (f : X ⟶ Y) (hf : absoluteLevelEquivalences f)
    (n : ℕ) : (f.hom.app ⟨_, hS n⟩).1.IsWeakHomotopyEquiv :=
  hf ⟨⟨_, hS n⟩, Set.mem_univ _⟩

instance : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))

/-- `u ∧ a` in `Sⁿ ∧ S⁰ = Sⁿ`: `u ∧ 1 = u`, `u ∧ ∞ = ∞`. -/
noncomputable def smashZero (n : ℕ) (u : OnePoint (Fin n → ℝ)) (a : OnePoint (Fin 0 → ℝ)) :
    OnePoint (Fin n → ℝ) :=
  Option.elim a ∞ fun _ => u

/-- The pairing `Sⁿ ∧ S⁰ → Sⁿ`. -/
noncomputable def smashZeroPairing (n : ℕ) :
    Pairing ((sphere ℝ).level n) ((sphere ℝ).level 0) ((sphere ℝ).level n) where
  toFun := smashZero n
  continuous_toFun := by
    have : DiscreteTopology ((sphere ℝ).level 0) :=
      inferInstanceAs (DiscreteTopology (OnePoint (Fin 0 → ℝ)))
    refine continuous_prod_of_discrete_right.2 fun a => ?_
    cases a
    · exact continuous_const
    · exact continuous_id
  base_left a := by cases a <;> rfl
  base_right _ := rfl

theorem smashZeroPairing_isUniversal (n : ℕ) : (smashZeroPairing n).IsUniversal := by
  intro N ψ
  refine ⟨⟨⟨fun u => ψ.toFun u ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)),
    ψ.continuous_toFun.comp (continuous_id.prodMk continuous_const)⟩, ψ.base_left _⟩, ?_, ?_⟩
  · intro k l
    cases l with
    | none => exact (ψ.base_left _).trans (ψ.base_right k).symm
    | some x => exact congrArg (ψ.toFun k) (congrArg Option.some (Subsingleton.elim _ _))
  · intro g hg
    exact Subtype.ext (ContinuousMap.ext fun u => hg u ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))

/-- A localization functor `L : C → ho C` at the weak equivalences is a homotopy functor.
Catalogue: ht-def-homotopy-functor. -/
theorem localization_isHomotopyFunctor {C D : Type*} [Category C] [Category D]
    [CategoryWithWeakEquivalences C] (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)] :
    (weakEquivalences C).IsInvertedBy L :=
  Localization.inverts L (weakEquivalences C)

/-- Degenerate: when the weak equivalences are the isomorphisms, every functor is a homotopy
functor.
Catalogue: ht-def-homotopy-functor. -/
theorem isHomotopyFunctor_of_eq_isomorphisms {C D : Type*} [Category C] [Category D]
    [CategoryWithWeakEquivalences C] (h : weakEquivalences C = MorphismProperty.isomorphisms C)
    (F : C ⥤ D) : (weakEquivalences C).IsInvertedBy F := fun _ _ f hf => by
  rw [h] at hf
  have : IsIso f := hf
  infer_instance

/-- Non-instance: on the poset `0 < 1` with every map a weak equivalence, the identity functor is
not a homotopy functor (`0 ⟶ 1` has no inverse). This checks that being a homotopy functor
requires inverting every weak equivalence, which fails here.
Catalogue: ht-def-homotopy-functor. -/
theorem not_isHomotopyFunctor_id_fin_two :
    letI : CategoryWithWeakEquivalences (Fin 2) := ⟨⊤⟩
    ¬ (weakEquivalences (Fin 2)).IsInvertedBy (𝟭 (Fin 2)) := fun h => by
  have := h (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) trivial
  exact absurd (leOfHom (inv ((𝟭 (Fin 2)).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))))
    (by decide : ¬ (1 : Fin 2) ≤ 0)

end WSpace.AbsoluteStableSanity

end
end

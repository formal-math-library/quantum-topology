import Canon.AlgebraicTopology.AdamsSpectralSequence.Extension
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Suspensions of triangles, and maps trivial on homology

A distinguished triangle `A → B → E → ΣA` gives distinguished triangles on `ΣˢA → ΣˢB → ΣˢE`. The
maps that are zero on homology are closed under composition and suspension, and the maps
`Y_{s+1} → Y_s` of an Adams resolution are of this kind.
-/

universe v u

open CategoryTheory MonoidalCategory Limits Pretriangulated

namespace ComplementaryLemmas

section Homology

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] [MonoidalCategory C] {H : C}

/-- A map trivial on homology stays so when another map comes before it. -/
theorem trivialOnHomology_comp_left {A A' B : C} {f : A ⟶ B} (hf : TrivialOnHomology H f)
    (g : A' ⟶ A) : TrivialOnHomology H (g ≫ f) := fun n x => by
  rw [MonoidalCategory.whiskerLeft_comp, Functor.map_comp, ← Category.assoc, hf]

/-- A map trivial on homology stays so when another map follows. -/
theorem trivialOnHomology_comp_right {A B B' : C} {f : A ⟶ B} (hf : TrivialOnHomology H f)
    (g : B ⟶ B') : TrivialOnHomology H (f ≫ g) := fun n x => by
  rw [MonoidalCategory.whiskerLeft_comp, Functor.map_comp, reassoc_of% (hf n x), zero_comp]

/-- Suspensions of a map trivial on homology are trivial on homology. -/
theorem trivialOnHomology_shift [(tensorLeft H).CommShift ℤ] {A B : C} {f : A ⟶ B}
    (hf : TrivialOnHomology H f) (c : ℤ) :
    TrivialOnHomology H ((shiftFunctor C c).map f) := fun n x => by
  have e : (H ◁ (shiftFunctor C c).map f)⟦n⟧' = (((tensorLeft H).commShiftIso c).hom.app A)⟦n⟧' ≫
      ((shiftFunctor C c).map (H ◁ f))⟦n⟧' ≫ (((tensorLeft H).commShiftIso c).inv.app B)⟦n⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    have := ((tensorLeft H).commShiftIso c).hom.naturality f
    dsimp at this
    rw [← reassoc_of% this, ← NatTrans.comp_app, Iso.hom_inv_id]
    exact (Category.comp_id _).symm
  have h := hf (c + n) (x ≫ (((tensorLeft H).commShiftIso c).hom.app A)⟦n⟧' ≫
    (shiftFunctorAdd C c n).inv.app (H ⊗ A))
  have nat := (shiftFunctorAdd C c n).inv.naturality (H ◁ f)
  dsimp at nat
  rw [Category.assoc, Category.assoc, ← nat] at h
  have h' := congrArg (· ≫ (shiftFunctorAdd C c n).hom.app (H ⊗ B)) h
  simp only [Category.assoc, zero_comp, Iso.inv_hom_id_app, Functor.comp_obj,
    Category.comp_id] at h'
  rw [e, reassoc_of% h', zero_comp]

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- The maps `Y_{s+1} → Y_s`, `s ≥ 0`, of an Adams resolution are trivial on homology. -/
theorem trivialOnHomology_a [MonoidalPreadditive C] {X : C} {p : ℕ} [Fact p.Prime]
    (R : AdamsResolution p H X) {s₀ s₁ : ℤ} (h : s₀ + 1 = s₁) (hs : 0 ≤ s₀) :
    TrivialOnHomology H (R.a s₀ s₁ h) :=
  fun n x => R.monic s₀ hs n _ (by
    have : R.a s₀ s₁ h ≫ R.b s₀ = 0 := comp_distTriang_mor_zero₁₂ _ (R.distinguished s₀ s₁ h)
    rw [Category.assoc, ← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp, this,
      MonoidalPreadditive.whiskerLeft_zero, Functor.map_zero, comp_zero])

end Homology

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- A sign on the first two maps of a distinguished triangle may be dropped. -/
theorem distinguished_of_units_smul {A B E : C} (u : ℤˣ) {f : A ⟶ B} {g : B ⟶ E}
    {h : E ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk (u • f) (u • g) h ∈ distTriang C) :
    Triangle.mk f g h ∈ distTriang C := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · simpa using hT
  · refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl A)
      (⟨-𝟙 B, -𝟙 B, by simp, by simp⟩ : B ≅ B) (Iso.refl E) ?_ ?_ ?_)
    · change f ≫ (-𝟙 B) = 𝟙 A ≫ ((-1 : ℤˣ) • f)
      simp
    · change g ≫ 𝟙 E = (-𝟙 B) ≫ ((-1 : ℤˣ) • g)
      simp
    · change h ≫ (𝟙 A)⟦(1 : ℤ)⟧' = 𝟙 E ≫ h
      simp

/-- The third object of a distinguished triangle may be replaced along an isomorphism. -/
theorem distinguished_of_iso₃ {A B E E' : C} {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (e : E ≅ E') :
    Triangle.mk f (g ≫ e.hom) (e.inv ≫ h) ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl A) (Iso.refl B) e.symm
    ?_ ?_ ?_)
  · change f ≫ 𝟙 B = 𝟙 A ≫ f
    simp
  · change (g ≫ e.hom) ≫ e.inv = 𝟙 B ≫ g
    simp
  · change (e.inv ≫ h) ≫ (𝟙 A)⟦(1 : ℤ)⟧' = e.inv ≫ h
    simp

/-- The suspension of a distinguished triangle. Its last map is a suspension of the last map of the
triangle, up to isomorphisms. -/
theorem exists_shifted_triangle {A B E E' : C} {f : A ⟶ B} {g : B ⟶ E} {h : E ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (s : ℤ) (e : E⟦s⟧ ≅ E') :
    ∃ (i : (A⟦(1 : ℤ)⟧)⟦s⟧ ⟶ (A⟦s⟧)⟦(1 : ℤ)⟧),
      Triangle.mk ((shiftFunctor C s).map f) (g⟦s⟧' ≫ e.hom) (e.inv ≫ h⟦s⟧' ≫ i) ∈
        distTriang C := by
  refine ⟨s.negOnePow • (shiftFunctorComm C 1 s).hom.app A, ?_⟩
  have h₁ : Triangle.mk (s.negOnePow • (shiftFunctor C s).map f)
      (s.negOnePow • (shiftFunctor C s).map g)
      (s.negOnePow • h⟦s⟧' ≫ (shiftFunctorComm C 1 s).hom.app A) ∈ distTriang C :=
    Triangle.shift_distinguished _ hT s
  have h₂ := distinguished_of_iso₃ (distinguished_of_units_smul s.negOnePow h₁) e
  rwa [← Linear.comp_units_smul] at h₂

end ComplementaryLemmas

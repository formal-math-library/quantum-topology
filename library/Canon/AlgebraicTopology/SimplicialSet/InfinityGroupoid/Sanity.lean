import Canon.AlgebraicTopology.SimplicialSet.InfinityGroupoid
import Canon.Lemmas.FoundationalLemmas.InfinityGroupoid.HornFillers
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for infinity-groupoids

Infinity-groupoids are Mathlib's Kan complexes; there are examples and simplicial sets that fail.
-/

namespace SSet.InfinityGroupoidSanity

open CategoryTheory Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen Opposite
  ComposableArrows

universe v u

/-- The notion is Mathlib's notion of a Kan complex: a simplicial set fibrant for the Kan
fibrations. -/
theorem isInfinityGroupoid_iff_kanComplex (X : SSet.{u}) :
    X.IsInfinityGroupoid ↔ SSet.KanComplex X := by
  refine ⟨fun h => (isFibrant_iff _).2 ⟨?_⟩, fun _ n k σ₀ => SSet.KanComplex.hornFilling σ₀⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨σ, hσ⟩ := h n i t
  exact ⟨⟨{ l := σ, fac_left := hσ.symm, fac_right := by subsingleton }⟩⟩

/-- Example of the source's kind: the singular simplicial set of a topological space is an
∞-groupoid. -/
theorem isInfinityGroupoid_toSSet (T : TopCat.{u}) : (TopCat.toSSet.obj T).IsInfinityGroupoid :=
  (isInfinityGroupoid_iff_kanComplex _).2 inferInstance

/-- Example: the nerve of a groupoid is an ∞-groupoid. -/
theorem isInfinityGroupoid_nerve (G : Type u) [Groupoid.{v} G] : (nerve G).IsInfinityGroupoid :=
  (isInfinityGroupoid_iff_kanComplex _).2 (HigherCat.kanComplex_nerve_of_groupoid G)

/-- In an ∞-groupoid every edge can be reversed: for an edge `e` there is an edge from the target
of `e` to its source. -/
theorem exists_reverse_edge (X : SSet.{u}) (hX : X.IsInfinityGroupoid) (e : Δ[1] ⟶ X) :
    ∃ e' : Δ[1] ⟶ X, stdSimplex.δ 1 ≫ e' = stdSimplex.δ 0 ≫ e ∧
      stdSimplex.δ 0 ≫ e' = stdSimplex.δ 1 ≫ e :=
  have := (isInfinityGroupoid_iff_kanComplex X).1 hX
  HigherCat.exists_reverse_edge X e

/-- Non-example: the simplicial interval `Δ[1]` is not an ∞-groupoid, its edge from `0` to `1`
cannot be reversed; it does have fillers for all inner horns. -/
theorem not_isInfinityGroupoid_stdSimplex_one : ¬ (Δ[1] : SSet.{u}).IsInfinityGroupoid :=
  fun h => HigherCat.not_kanComplex_stdSimplex_one ((isInfinityGroupoid_iff_kanComplex _).1 h)

/-- An ∞-groupoid is a quasicategory: in particular its inner horns have fillers. -/
theorem quasicategory_of_isInfinityGroupoid (X : SSet.{u}) (hX : X.IsInfinityGroupoid) :
    SSet.Quasicategory X :=
  have := (isInfinityGroupoid_iff_kanComplex X).1 hX
  inferInstance

/-- In a category whose nerve is an ∞-groupoid every morphism has a right inverse. -/
theorem exists_comp_eq_id {C : Type u} [Category.{v} C] (hC : (nerve C).IsInfinityGroupoid)
    {x y : C} (f : x ⟶ y) : ∃ g : y ⟶ x, f ≫ g = 𝟙 x := by
  let a₀ : (nerve C) _⦋1⦌ := ComposableArrows.mk₁ f
  let a₁ : (nerve C) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 x)
  have hd : (nerve C).δ 1 a₀ = (nerve C).δ 1 a₁ := ComposableArrows.ext₀ rfl
  obtain ⟨σ, hσ⟩ := hC 1 0 (horn₂₀.isPushout.desc (yonedaEquiv.symm a₀) (yonedaEquiv.symm a₁)
    ((stdSimplex.δ_comp_yonedaEquiv_symm a₀ 1).trans ((congrArg yonedaEquiv.symm hd).trans
      (stdSimplex.δ_comp_yonedaEquiv_symm a₁ 1).symm)))
  have h₂ := congrArg (fun m => yonedaEquiv (horn₂₀.ι₀₁ ≫ m)) hσ
  have h₁ := congrArg (fun m => yonedaEquiv (horn₂₀.ι₀₂ ≫ m)) hσ
  simp only [IsPushout.inl_desc, IsPushout.inr_desc, horn.ι_ι_assoc,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h₁ h₂
  generalize yonedaEquiv σ = s at h₁ h₂
  obtain ⟨x₀, x₁, x₂, a, b, rfl⟩ := mk₂_surjective s
  have e₂ : mk₁ f = mk₁ a := h₂.trans (nerve.δ₂_mk₂_eq a b)
  have e₁ : mk₁ (𝟙 x) = mk₁ (a ≫ b) := h₁.trans (nerve.δ₁_mk₂_eq a b)
  have e₂' : Arrow.mk f = Arrow.mk a := congrArg arrowEquiv e₂
  have e₁' : Arrow.mk (𝟙 x) = Arrow.mk (a ≫ b) := congrArg arrowEquiv e₁
  obtain rfl : x = x₀ := congrArg Arrow.leftFunc.obj e₂'
  obtain rfl : y = x₁ := congrArg Arrow.rightFunc.obj e₂'
  obtain rfl : x = x₂ := congrArg Arrow.rightFunc.obj e₁'
  obtain rfl : f = a := by rwa [← Arrow.mk_inj]
  exact ⟨b, ((Arrow.mk_inj _ _).1 e₁').symm⟩

/-- The ∞-groupoids among nerves of categories are the nerves of the groupoids: the nerve of a
category is an ∞-groupoid exactly when each of its morphisms is invertible. -/
theorem isInfinityGroupoid_nerve_iff (C : Type u) [Category.{v} C] :
    (nerve C).IsInfinityGroupoid ↔ ∀ {x y : C} (f : x ⟶ y), IsIso f := by
  refine ⟨fun h x y f => ?_, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := exists_comp_eq_id h f
    obtain ⟨k, hk⟩ := exists_comp_eq_id h g
    have : f = k := by rw [← Category.comp_id f, ← hk, reassoc_of% hg]
    exact ⟨g, hg, this ▸ hk⟩
  · let := Groupoid.ofIsIso (C := C) @h
    exact isInfinityGroupoid_nerve C

/-- The point is an ∞-groupoid. -/
theorem isInfinityGroupoid_point : (Δ[0] : SSet.{u}).IsInfinityGroupoid := fun _ _ _ =>
  ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Fillers are not asked to be unique: the nerve of the groupoid with two isomorphic objects and
one morphism between any two of them is an ∞-groupoid in which a vertex is the source of two
different edges. -/
theorem not_unique_filler :
    (nerve (Codiscrete Bool)).IsInfinityGroupoid ∧ ∃ a b : (nerve (Codiscrete Bool)) _⦋1⦌,
      a ≠ b ∧ (nerve (Codiscrete Bool)).δ 1 a = (nerve (Codiscrete Bool)).δ 1 b := by
  refine ⟨(isInfinityGroupoid_nerve_iff _).2 fun {x y} f => ⟨⟨⟨⟩, rfl, rfl⟩⟩, mk₁ (𝟙 ⟨true⟩),
    @mk₁ (Codiscrete Bool) _ ⟨true⟩ ⟨false⟩ ⟨⟩, fun h => ?_, ext₀ rfl⟩
  exact absurd (congrArg (fun e : ComposableArrows (Codiscrete Bool) 1 => (e.obj 1).as) h)
    (by decide)

/-- Fillers of the horns of dimension at most two do not make an ∞-groupoid. -/
theorem exists_lowHornFillers_not_isInfinityGroupoid :
    ∃ X : SSet.{0}, (∀ (n : ℕ), n ≤ 1 → ∀ (k : Fin (n + 2))
      (σ₀ : (Λ[n + 1, k] : SSet.{0}) ⟶ X),
        ∃ σ : Δ[n + 1] ⟶ X, σ₀ = Λ[n + 1, k].ι ≫ σ) ∧ ¬ X.IsInfinityGroupoid :=
  FoundationalLemmas.InfinityGroupoid.exists_lowHornFillers_not_kanComplex.imp fun X h =>
    ⟨h.1, fun hX => h.2 ((isInfinityGroupoid_iff_kanComplex X).1 hX)⟩

/-- Unlike the nerves of groupoids, an ∞-groupoid may have several fillers of a horn in dimension
two: so it is in the singular simplicial set of the real line. -/
theorem not_unique_filler_dimension_two :
    (TopCat.toSSet.obj (TopCat.of ℝ)).IsInfinityGroupoid ∧
      ∃ a b : Δ[2] ⟶ TopCat.toSSet.obj (TopCat.of ℝ),
        a ≠ b ∧ Λ[2, (1 : Fin 3)].ι ≫ a = Λ[2, (1 : Fin 3)].ι ≫ b :=
  ⟨isInfinityGroupoid_toSSet _, FoundationalLemmas.InfinityGroupoid.exists_ne_triangles_eq_on_horn⟩

/-- The empty simplicial set, here the nerve of the empty groupoid, is an ∞-groupoid. -/
theorem isInfinityGroupoid_empty : (nerve (Discrete PEmpty.{u + 1})).IsInfinityGroupoid :=
  (isInfinityGroupoid_nerve_iff _).2 fun {x} _ _ => x.as.elim

end SSet.InfinityGroupoidSanity

/-
Tests of algebras over the nerve of the n-fold simplex category.
-/
import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.DeltaArrow
import Canon.InfinityCat.Models.MonoidBarAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Tests of algebras in `Δⁿ`-monoidal infinity-categories

An algebra is a map over the base that sends the coCartesian edges over inert edges to
coCartesian edges.  We check the notion on the identity of the base (the only algebra over a
map is that map), on the bar construction of a monoid (the only algebra over the base is the
unit), on the truth values with `n` compatible tensor products, all of them disjunction (every
truth value is an algebra in exactly one way, and every monotone predicate on the boxes of `I`
is an algebra over `Δⁿ_{/I}`), and on arrows lifted to the product of the opposite of `Δ` with
the interval, where the lift that is not coCartesian is an algebra exactly when the arrow is not
inert.
-/

namespace InfinityCat.DeltaAlgebraSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

section General

variable {n : ℕ} {O C D : SSet.{u}}

/-- For the identity of the base, the only algebra over a map `π` to the base is `π`. -/
theorem isDeltaAlg_id_iff (π A : O ⟶ NDelta.{u} n) :
    IsDeltaAlg π (𝟙 (NDelta.{u} n)) A ↔ A = π :=
  ⟨fun h => (Category.comp_id A).symm.trans h.1,
    fun h => ⟨(Category.comp_id A).trans h, fun _ _ _ => isCoCartesianEdge_id _⟩⟩

/-- The identity of `C` is an algebra over `p` in `p`. -/
theorem isDeltaAlg_self (p : C ⟶ NDelta.{u} n) : IsDeltaAlg p p (𝟙 C) :=
  ⟨Category.id_comp p, fun _ he _ => he⟩

/-- An algebra is compatible with the maps to the base. -/
theorem comp_eq_of_isDeltaAlg {π : O ⟶ NDelta.{u} n} {p : C ⟶ NDelta.{u} n} {A : O ⟶ C}
    (h : IsDeltaAlg π p A) : A ≫ p = π :=
  h.1

/-- Algebras compose: an algebra over `π` in `p` followed by an algebra over `p` in `q` is an
algebra over `π` in `q`.  In particular a map over the base that preserves the coCartesian
edges over inert edges carries algebras to algebras. -/
theorem isDeltaAlg_comp {π : O ⟶ NDelta.{u} n} {p : C ⟶ NDelta.{u} n} {q : D ⟶ NDelta.{u} n}
    {A : O ⟶ C} {F : C ⟶ D} (hA : IsDeltaAlg π p A) (hF : IsDeltaAlg p q F) :
    IsDeltaAlg π q (A ≫ F) := by
  refine ⟨by rw [Category.assoc, hF.1, hA.1], fun e he hi => ?_⟩
  refine hF.2 _ (hA.2 e he hi) ?_
  have h : p.app _ (A.app _ e) = π.app _ e := congrFun (congrArg (fun φ => φ.app (op ⦋1⦌)) hA.1) e
  exact h ▸ hi

/-- The vertices of the simplicial set of algebras are the algebras. -/
theorem homVertexEquiv_mem_deltaAlg_iff (π : O ⟶ NDelta.{u} n) (p : C ⟶ NDelta.{u} n)
    (A : O ⟶ C) : homVertexEquiv O C A ∈ (DeltaAlg π p).obj (op ⦋0⦌) ↔ IsDeltaAlg π p A := by
  constructor
  · rintro ⟨-, h⟩
    have h' : IsDeltaAlg π p ((homVertexEquiv O C).symm (homVertexEquiv O C A)) :=
      (vertex_mem_fullSubcomplex_iff _).1 h
    rwa [Equiv.symm_apply_apply] at h'
  · intro h
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact congrArg (homVertexEquiv O _) h.1
    · change IsDeltaAlg π p ((homVertexEquiv O C).symm (homVertexEquiv O C A))
      rwa [Equiv.symm_apply_apply]

/-- The simplicial set of algebras in the identity of the base has exactly one vertex. -/
theorem vertex_mem_deltaAlg_id_iff (π : O ⟶ NDelta.{u} n)
    (x : ((ihom O).obj (NDelta.{u} n)) _⦋0⦌) :
    x ∈ (DeltaAlg π (𝟙 (NDelta.{u} n))).obj (op ⦋0⦌) ↔ x = homVertexEquiv O _ π := by
  obtain ⟨A, rfl⟩ := (homVertexEquiv O (NDelta.{u} n)).surjective x
  rw [homVertexEquiv_mem_deltaAlg_iff, isDeltaAlg_id_iff, Equiv.apply_eq_iff_eq]

/-- The simplicial set of algebras in the identity of the base is a point: every simplex, in
every dimension, is the degenerate simplex at the only algebra. -/
theorem deltaAlg_id_eq_ofSimplex (π : O ⟶ NDelta.{u} n) :
    DeltaAlg π (𝟙 (NDelta.{u} n)) = Subcomplex.ofSimplex (homVertexEquiv O _ π) := by
  refine le_antisymm (fun m x hx => ?_)
    ((Subcomplex.ofSimplex_le_iff _ _).2 ((vertex_mem_deltaAlg_id_iff π _).2 rfl))
  simpa [fibre] using hx.1

end General

/-! ### The bar construction of a monoid -/

section Monoid

variable (M : Type u) [Monoid M]

/-- In the bar construction of a monoid `M`, the monoidal infinity-category of `M` with only
identity morphisms, the section at the units is an algebra over the base: the unit of `M` is
an algebra. -/
theorem isDeltaAlg_unitSection :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (nerveMap (CategoryOfElements.π (MonoidBar.barFunctor M)))
      (MonoidBar.unitSection M) :=
  MonoidBar.isDeltaAlg_unitSection M

/-- The object underlying the unit algebra, its value at `[1]`, is the unit of `M`. -/
theorem unitSection_app_corolla :
    ((MonoidBar.unitSection M).app (op ⦋0⦌) (NDelta.corolla.{u} 1)).obj 0 =
      ⟨op (DeltaN.corolla 1), fun _ => 1⟩ :=
  MonoidBar.unitSection_app_corolla M

/-- In the bar construction of a monoid the only algebra over the base is the unit: an algebra
in a monoid with only identity morphisms is an element `a` with `a * a = a` and `1 = a`. -/
theorem eq_unitSection_of_isDeltaAlg
    {A : NDelta.{u} 1 ⟶ nerve (MonoidBar.barFunctor M).Elements}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1))
      (nerveMap (CategoryOfElements.π (MonoidBar.barFunctor M))) A) :
    A = MonoidBar.unitSection M :=
  MonoidBar.eq_unitSection_of_isDeltaAlg hA

end Monoid

/-! ### Arrows over the base -/

section Arrow

open ProductInterval DeltaArrow

/-- Every edge of the nerve of `Fin 2` goes to a coCartesian edge under the flat lift of a
morphism: the flat lift is an algebra. -/
theorem isDeltaAlg_flat {a b : SimplexCategory} (f : a ⟶ b) :
    IsDeltaAlg (n := 1) (nerveMap (ComposableArrows.mk₁ (arrow f)))
      (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
      (nerveMap (flat (arrow f))) :=
  ⟨rfl, fun e _ _ => isCoCartesianEdge_app_flat _ e⟩

/-- The edge of the base under the non-degenerate edge of the nerve of `Fin 2` is inert exactly
when the map of the simplex category is. -/
theorem isInertEdge_app_step_iff {a b : SimplexCategory} (f : a ⟶ b) :
    NDelta.IsInertEdge (n := 1) ((nerveMap (ComposableArrows.mk₁ (arrow f))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ step)) ↔ IsInertMap f := by
  rw [show (nerveMap (ComposableArrows.mk₁ (arrow f))).app (op ⦋1⦌) (ComposableArrows.mk₁ step) =
    ComposableArrows.mk₁ (arrow f) from app_mk₁_step _]
  exact isInert_arrow_iff f

/-- The tilted lift of the inert map `δ 0 : [0] → [1]` is compatible with the maps to the base
but is not an algebra: its non-degenerate edge is coCartesian in the source and lies over an
inert edge, and its image is not coCartesian. -/
theorem not_isDeltaAlg_tilted_δ_zero :
    ¬ IsDeltaAlg (n := 1) (nerveMap (ComposableArrows.mk₁ (arrow (SimplexCategory.δ (0 : Fin 2)))))
      (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
      (nerveMap (tilted (arrow (SimplexCategory.δ (0 : Fin 2))))) := fun h =>
  not_isCoCartesianEdge_app_tilted _ (h.2 (ComposableArrows.mk₁ step)
    (isCoCartesianEdge_arrow _ (not_surjective_δ _))
    ((isInertEdge_app_step_iff _).2 isInertMap_δ_zero.1))

/-- The tilted lift of the active map `δ 1 : [1] → [2]`, which is not inert, is an algebra
although its non-degenerate edge does not go to a coCartesian edge: only the edges over inert
edges are constrained. -/
theorem isDeltaAlg_tilted_δ_one :
    IsDeltaAlg (n := 1) (nerveMap (ComposableArrows.mk₁ (arrow (SimplexCategory.δ (1 : Fin 3)))))
      (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
      (nerveMap (tilted (arrow (SimplexCategory.δ (1 : Fin 3))))) := by
  refine ⟨rfl, fun e _ hi => ?_⟩
  rcases edge_cases e with rfl | rfl | rfl
  · exact isCoCartesianEdge_app_mk₁_id _ _ _
  · exact isCoCartesianEdge_app_mk₁_id _ _ _
  · exact absurd ((isInertEdge_app_step_iff _).1 hi) isActiveMap_δ_one.2

/-- The identity of the product of the opposite of `Δ` with the interval is an algebra over the
projection to the base, although the product has edges over inert edges that are not
coCartesian: only the coCartesian edges of the source are constrained. -/
theorem isDeltaAlg_fst_id :
    IsDeltaAlg (n := 1) (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
      (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
      (𝟙 (nerve ((DeltaN.{0} 1)ᵒᵖ × Fin 2))) :=
  isDeltaAlg_self _

end Arrow

/-! ### Algebras in the truth values -/

section TruthValues

variable (n : ℕ)

/-- In the truth values with `n` compatible tensor products, all of them disjunction, the
algebras over the base, that is, the algebras with `n` compatible multiplications, are exactly
the constant sections: every truth value is an algebra in exactly one way. -/
theorem isDeltaAlg_truthValues_iff
    (A : NDelta.{u} n ⟶ Limits.pullback PropFam.proj.{u} (NDelta.cut.{u} n)) :
    IsDeltaAlg (𝟙 (NDelta.{u} n)) (PropFam.deltaProj.{u} n) A ↔
      ∃ P : Prop, A = PropFam.constAlg (PropFam.isPullback_deltaProj n) P :=
  PropFam.isDeltaAlg_id_iff (PropFam.isPullback_deltaProj n) A

/-- The truth values with `n` compatible tensor products have two different algebras over the
base, the constant sections at the two truth values, whereas the bar construction of a monoid
has one. -/
theorem exists_isDeltaAlg_truthValues_ne :
    ∃ A B : NDelta.{u} n ⟶ Limits.pullback PropFam.proj.{u} (NDelta.cut.{u} n),
      IsDeltaAlg (𝟙 (NDelta.{u} n)) (PropFam.deltaProj.{u} n) A ∧
        IsDeltaAlg (𝟙 (NDelta.{u} n)) (PropFam.deltaProj.{u} n) B ∧ A ≠ B :=
  ⟨_, _, (isDeltaAlg_truthValues_iff n _).2 ⟨True, rfl⟩,
    (isDeltaAlg_truthValues_iff n _).2 ⟨False, rfl⟩, fun h =>
      (iff_of_eq (PropFam.constAlg_injective (PropFam.isPullback_deltaProj n) h)).1 trivial⟩

/-- In the truth values with `n` compatible tensor products, every predicate on the morphisms
from the corolla to `I`, the boxes of `I`, that is monotone for the inclusion of boxes gives an
algebra over `Δⁿ_{/I}`: for `n = 1` and `I = [1]` this is a bimodule, a truth value implied by
the truth values of its two algebras. -/
theorem isDeltaAlg_truthValues_boxAlg {I : Fin n → SimplexCategory}
    (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    IsDeltaAlg (NDelta.overProj I) (PropFam.deltaProj.{u} n)
      (PropFam.boxAlg (PropFam.isPullback_deltaProj n) I Pval hmono) :=
  PropFam.isDeltaAlg_boxAlg (PropFam.isPullback_deltaProj n) hmono

end TruthValues

end InfinityCat.DeltaAlgebraSanity

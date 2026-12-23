import Canon.AlgebraicTopology.Reedy.EilenbergZilber
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

universe u v w

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.CosimplicialObject

/-- The constant cosimplicial set at a point (the terminal cosimplicial set). -/
abbrev pointCosimplicialSet : CosimplicialObject Type :=
  (Functor.const SimplexCategory).obj PUnit.{1}

/-- Dimension zero: every element of `X⁰` is non-degenerate, since no non-identity monomorphism
has target `[0]`. -/
theorem nonDegenerate_zero (X : CosimplicialObject (Type u)) : X.nonDegenerate 0 = Set.univ := by
  ext x
  simp only [nonDegenerate, degenerate, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  rintro ⟨m, hm, -⟩
  exact Nat.not_lt_zero m hm

/-- In the constant cosimplicial point, the point of degree `1` is degenerate: it is `d⁰(*)`. -/
theorem unit_not_mem_nonDegenerate_one :
    (PUnit.unit : pointCosimplicialSet.obj ⦋0 + 1⦌) ∉ pointCosimplicialSet.nonDegenerate (0 + 1) := by
  simp only [nonDegenerate, degenerate, Set.mem_compl_iff, Set.mem_range, not_not]
  exact ⟨0, Nat.zero_lt_one, SimplexCategory.δ 0, inferInstance, PUnit.unit, rfl⟩

/-- For a cosimplicial set `X` isomorphic to the representable `Δ(K, -)` (through `e`), an element
is non-degenerate iff the corresponding map out of `K` is an epimorphism. -/
theorem mem_nonDegenerate_iff_epi_of_represents {X : CosimplicialObject (Type u)}
    {K : SimplexCategory} (e : ∀ n : SimplexCategory, X.obj n ≃ (K ⟶ n))
    (he : ∀ {n n' : SimplexCategory} (f : n ⟶ n') (x : X.obj n), e n' (X.map f x) = e n x ≫ f)
    {n : ℕ} (x : X.obj ⦋n⦌) : x ∈ X.nonDegenerate n ↔ Epi (e _ x) := by
  simp only [nonDegenerate, degenerate, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_range,
    not_exists]
  constructor
  · intro hx
    obtain ⟨g, hg⟩ : ∃ g, e _ x = g := ⟨_, rfl⟩
    rw [hg]
    by_contra h
    have hlt : (image g).len < n := by
      refine lt_of_le_of_ne (SimplexCategory.len_le_of_mono (image.ι g)) fun heq ↦ h ?_
      have : IsIso (image.ι g) := (SimplexCategory.isIso_iff_of_mono _).2 heq
      rw [← image.fac g]
      infer_instance
    have hmono : Mono (image.ι g) := inferInstance
    refine hx (image g).len hlt (image.ι g) hmono ((e _).symm (factorThruImage g)) ?_
    apply (e _).injective
    rw [he, Equiv.apply_symm_apply]
    exact (image.fac g).trans hg.symm
  · intro hepi m hm f hf y hy
    subst hy
    have : Epi f := epi_of_epi_fac (he f y).symm
    have h2 := SimplexCategory.le_of_epi f
    omega

/-- A cosimplicial set isomorphic to a representable `Δ(K, -)` has the Eilenberg–Zilber property:
the unique factorisation is the epi–mono (image) factorisation in `Δ`. -/
theorem isEilenbergZilber_of_represents {X : CosimplicialObject (Type u)} {K : SimplexCategory}
    (e : ∀ n : SimplexCategory, X.obj n ≃ (K ⟶ n))
    (he : ∀ {n n' : SimplexCategory} (f : n ⟶ n') (x : X.obj n), e n' (X.map f x) = e n x ≫ f) :
    X.IsEilenbergZilber := by
  intro n x
  obtain ⟨g, hg⟩ : ∃ g, e _ x = g := ⟨_, rfl⟩
  have hmono : Mono (image.ι g) := inferInstance
  have hnd : (e ⦋(image g).len⦌).symm (factorThruImage g) ∈ X.nonDegenerate (image g).len := by
    rw [mem_nonDegenerate_iff_epi_of_represents e he, Equiv.apply_symm_apply]
    exact (inferInstance : Epi (factorThruImage g))
  refine ⟨⟨(image g).len, ⟨image.ι g, hmono⟩, ⟨_, hnd⟩⟩, ?_, ?_⟩
  · dsimp only
    apply (e _).injective
    rw [he, Equiv.apply_symm_apply]
    exact (image.fac g).trans hg.symm
  · rintro ⟨m, ⟨f, hf⟩, ⟨y, hy⟩⟩ hfy
    dsimp only at hfy
    have hepi : Epi (e _ y) := (mem_nonDegenerate_iff_epi_of_represents e he y).1 hy
    have fac : e _ y ≫ f = g := by rw [← hg, ← hfy, he]
    obtain rfl : (image g).len = m := congrArg SimplexCategory.len (SimplexCategory.image_eq fac)
    obtain rfl : image.ι g = f := SimplexCategory.image_ι_eq (φ := g) fac
    obtain rfl : (e _).symm (factorThruImage g) = y := by
      rw [SimplexCategory.factorThruImage_eq (φ := g) fac, Equiv.symm_apply_apply]
    rfl

/-- The constant cosimplicial point does not have the Eilenberg–Zilber property: the point of
degree `1` is both `d⁰(*)` and `d¹(*)` with `*` non-degenerate in degree `0`. -/
theorem pointCosimplicialSet_not_isEilenbergZilber :
    ¬ pointCosimplicialSet.IsEilenbergZilber := by
  intro h
  have h0 : (PUnit.unit : pointCosimplicialSet.obj ⦋0⦌) ∈ pointCosimplicialSet.nonDegenerate 0 := by
    rw [nonDegenerate_zero]
    exact Set.mem_univ _
  obtain ⟨p, -, hp⟩ := h (0 + 1) PUnit.unit
  have e0 := hp ⟨0, ⟨SimplexCategory.δ 0, inferInstance⟩, ⟨PUnit.unit, h0⟩⟩ rfl
  have e1 := hp ⟨0, ⟨SimplexCategory.δ 1, inferInstance⟩, ⟨PUnit.unit, h0⟩⟩ rfl
  have h01 := Sigma.mk.inj_iff.1 (e0.trans e1.symm)
  have hδ := congrArg Subtype.val (congrArg _root_.Prod.fst (eq_of_heq h01.2))
  exact absurd (SimplexCategory.δ_injective hδ) (by decide)

/-- The cosimplicial standard simplex `Δ^• : Δ ⥤ sSet`, `[n] ↦ Δⁿ`, has the Eilenberg–Zilber
property (each `(Δ^•)_k = Δ([k], -)` is representable). -/
theorem stdSimplex_isEilenbergZilberFunctor :
    IsEilenbergZilberFunctor (C := SimplexCategoryᵒᵖ) SSet.stdSimplex.{u} := fun c ↦
  isEilenbergZilber_of_represents (K := c.unop)
    (fun n ↦ SSet.stdSimplex.objEquiv (n := n) (m := c)) (fun _ _ ↦ rfl)

/-- Degenerate case: over an empty category every cosimplicial presheaf has the Eilenberg–Zilber
property (it has no elements). -/
theorem isEilenbergZilberFunctor_of_isEmpty {C : Type v} [Category.{w} C] [IsEmpty C]
    (X : CosimplicialObject (C ⥤ Type u)) : X.IsEilenbergZilberFunctor :=
  fun c ↦ isEmptyElim c

/-- Over a nonempty category, the constant cosimplicial object at the terminal presheaf does not
have the Eilenberg–Zilber property. -/
theorem const_not_isEilenbergZilberFunctor (C : Type v) [Category.{w} C] [Nonempty C] :
    ¬ IsEilenbergZilberFunctor ((Functor.const SimplexCategory).obj
      ((Functor.const C).obj PUnit.{1})) :=
  fun h ↦ pointCosimplicialSet_not_isEilenbergZilber (h (Classical.arbitrary C))

end CategoryTheory.CosimplicialObject

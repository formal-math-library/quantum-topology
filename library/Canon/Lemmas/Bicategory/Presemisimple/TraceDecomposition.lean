/-
Traces of operators on spaces of morphisms into or out of a decomposed object.
-/
import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Decompositions into given simple objects and traces

Let an object `u` of a linear category be a direct sum of simple objects, each isomorphic to a
member of a family of pairwise non-isomorphic simple objects with scalar endomorphisms.  The
projections onto the summands of one kind form a basis of the morphisms from `u` to that member,
so the trace of an operator on this space is read off on the summands, and likewise for the
inclusions and the morphisms into `u`.

## Main results

* `CategoryTheory.SimpleDecomposition`: a decomposition into members of a family.
* `CategoryTheory.SimpleDecomposition.nonempty`: such decompositions exist.
* `CategoryTheory.SimpleDecomposition.trace_smul_eq_sum_hom_to`,
  `CategoryTheory.SimpleDecomposition.trace_smul_eq_sum_hom_from`: the traces.
-/

namespace CategoryTheory

open Limits

universe w v u u₁

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A decomposition of the object `u` into finitely many summands, each a member of the family
`s`. -/
structure SimpleDecomposition {ι : Type u₁} (s : ι → C) (u : C) where
  /-- The number of summands. -/
  n : ℕ
  /-- The member of the family at each summand. -/
  kind : Fin n → ι
  /-- The projection onto each summand. -/
  π (j : Fin n) : u ⟶ s (kind j)
  /-- The inclusion of each summand. -/
  incl (j : Fin n) : s (kind j) ⟶ u
  incl_π (j : Fin n) : incl j ≫ π j = 𝟙 (s (kind j))
  incl_π_of_ne {j l : Fin n} (h : j ≠ l) : incl j ≫ π l = 0
  total : ∑ j, π j ≫ incl j = 𝟙 u

namespace SimpleDecomposition

variable {ι : Type u₁} {s : ι → C} {u : C}

/-- An object of a category whose objects are finite direct sums of simple objects decomposes
into members of a family that meets every class of simple objects. -/
protected theorem nonempty [IsPresemisimple C]
    (hsurj : ∀ g : C, Simple g → ∃ i, Nonempty (g ≅ s i)) (u : C) :
    Nonempty (SimpleDecomposition s u) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject u
  choose r φ using fun j => hsurj (S j) (hS j)
  refine ⟨{
    n := n
    kind := r
    π := fun j => e.inv ≫ b.π j ≫ (φ j).some.hom
    incl := fun j => (φ j).some.inv ≫ b.ι j ≫ e.hom
    incl_π := fun j => by simp
    incl_π_of_ne := fun {j l} h => by simp [← Category.assoc (b.ι j), b.ι_π, h]
    total := ?_ }⟩
  calc ∑ j, (e.inv ≫ b.π j ≫ (φ j).some.hom) ≫ (φ j).some.inv ≫ b.ι j ≫ e.hom
      = ∑ j, e.inv ≫ (b.π j ≫ b.ι j) ≫ e.hom := by simp
    _ = 𝟙 u := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb]
      simp

variable {k : Type w} [Field k] [Linear k C] [IsPresemisimple C]

/-- A morphism between members of different kinds is zero. -/
theorem eq_zero_of_ne (hs : ∀ i, Simple (s i)) (hinj : ∀ i l, Nonempty (s i ≅ s l) → i = l)
    {i l : ι} (h : i ≠ l) (f : s i ⟶ s l) : f = 0 := by
  have := hs i
  have := hs l
  by_contra hf
  have := IsPresemisimple.isIso_of_simple hf
  exact h (hinj i l ⟨asIso f⟩)

/-- The trace of an operator on the morphisms from `u` to a member is the sum over the summands
of that kind of the scalar of the inclusion followed by the image of the projection. -/
theorem trace_smul_eq_sum_hom_to (D : SimpleDecomposition s u) (hs : ∀ i, Simple (s i))
    (hinj : ∀ i l, Nonempty (s i ≅ s l) → i = l)
    (hsc : ∀ i (φ : s i ⟶ s i), ∃ c : k, φ = c • 𝟙 (s i))
    (T : ∀ i, (u ⟶ s i) →ₗ[k] (u ⟶ s i)) (i : ι) [DecidableEq ι] :
    LinearMap.trace k _ (T i) • 𝟙 (s i) = ∑ j : {j : Fin D.n // D.kind j = i},
      eqToHom (congrArg s j.2).symm ≫ D.incl j.1 ≫ T (D.kind j.1) (D.π j.1) ≫
        eqToHom (congrArg s j.2) := by
  have := hs i
  choose co hco using hsc i
  have hco_smul : ∀ (c : k) φ, co (c • φ) = c * co φ := fun c φ =>
    smul_left_injective k (id_nonzero (s i)) (by
      change co (c • φ) • 𝟙 (s i) = (c * co φ) • 𝟙 (s i)
      rw [← hco, mul_smul, ← hco])
  have hco_add : ∀ φ ψ, co (φ + ψ) = co φ + co ψ := fun φ ψ =>
    smul_left_injective k (id_nonzero (s i)) (by
      change co (φ + ψ) • 𝟙 (s i) = (co φ + co ψ) • 𝟙 (s i)
      rw [← hco, add_smul, ← hco, ← hco])
  let J := {j : Fin D.n // D.kind j = i}
  let p : J → (u ⟶ s i) := fun j => D.π j.1 ≫ eqToHom (congrArg s j.2)
  let q : J → (s i ⟶ u) := fun j => eqToHom (congrArg s j.2).symm ≫ D.incl j.1
  have hqp : ∀ j l : J, q j ≫ p l = if j = l then 𝟙 (s i) else 0 := fun j l => by
    by_cases h : j = l
    · subst h
      simp [p, q, reassoc_of% (D.incl_π j.1)]
    · rw [if_neg h]
      simp [p, q, reassoc_of% (D.incl_π_of_ne fun h' => h (Subtype.ext h'))]
  have hexp : ∀ φ : u ⟶ s i, φ = ∑ j : J, co (q j ≫ φ) • p j := fun φ => by
    have h0 : φ = ∑ l, D.π l ≫ D.incl l ≫ φ := by
      simp_rw [← Category.assoc]
      rw [← Preadditive.sum_comp, D.total, Category.id_comp]
    have h1 : ∀ l, D.kind l ≠ i → D.π l ≫ D.incl l ≫ φ = 0 := fun l hl => by
      rw [eq_zero_of_ne hs hinj hl (D.incl l ≫ φ), comp_zero]
    calc φ = ∑ l, D.π l ≫ D.incl l ≫ φ := h0
      _ = ∑ l ∈ Finset.univ.filter (fun l => D.kind l = i), D.π l ≫ D.incl l ≫ φ :=
        (Finset.sum_filter_of_ne fun l _ hl => by_contra fun h => hl (h1 l h)).symm
      _ = ∑ j : J, D.π j.1 ≫ D.incl j.1 ≫ φ := Finset.sum_subtype _ (by simp) _
      _ = _ := Finset.sum_congr rfl fun j _ => by
        have := congrArg (p j ≫ ·) (hco (q j ≫ φ))
        simpa [p, q] using this
  let e : (u ⟶ s i) ≃ₗ[k] (J → k) :=
    { toFun := fun φ j => co (q j ≫ φ)
      invFun := fun c => ∑ j, c j • p j
      map_add' := fun φ ψ => funext fun j => by simp [hco_add]
      map_smul' := fun c φ => funext fun j => by simp [hco_smul]
      left_inv := fun φ => (hexp φ).symm
      right_inv := fun c => funext fun j => smul_left_injective k (id_nonzero (s i)) (by
        change co (q j ≫ ∑ l, c l • p l) • 𝟙 (s i) = c j • 𝟙 (s i)
        rw [← hco, Preadditive.comp_sum]
        simp [hqp, smul_ite]) }
  let b := Module.Basis.ofEquivFun e
  have hb : ∀ j, b j = p j := fun j => by
    simp [b, Module.Basis.coe_ofEquivFun, e, Pi.single_apply, ite_smul]
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
  change co (q j ≫ T i (p j)) • 𝟙 (s i) = _
  rw [← hco]
  obtain ⟨l, rfl⟩ := j
  simp [p, q]

/-- The trace of an operator on the morphisms from a member to `u` is the sum over the summands
of that kind of the scalar of the image of the inclusion followed by the projection. -/
theorem trace_smul_eq_sum_hom_from (D : SimpleDecomposition s u) (hs : ∀ i, Simple (s i))
    (hinj : ∀ i l, Nonempty (s i ≅ s l) → i = l)
    (hsc : ∀ i (φ : s i ⟶ s i), ∃ c : k, φ = c • 𝟙 (s i))
    (T : ∀ i, (s i ⟶ u) →ₗ[k] (s i ⟶ u)) (i : ι) [DecidableEq ι] :
    LinearMap.trace k _ (T i) • 𝟙 (s i) = ∑ j : {j : Fin D.n // D.kind j = i},
      eqToHom (congrArg s j.2).symm ≫ T (D.kind j.1) (D.incl j.1) ≫ D.π j.1 ≫
        eqToHom (congrArg s j.2) := by
  have := hs i
  choose co hco using hsc i
  have hco_smul : ∀ (c : k) φ, co (c • φ) = c * co φ := fun c φ =>
    smul_left_injective k (id_nonzero (s i)) (by
      change co (c • φ) • 𝟙 (s i) = (c * co φ) • 𝟙 (s i)
      rw [← hco, mul_smul, ← hco])
  have hco_add : ∀ φ ψ, co (φ + ψ) = co φ + co ψ := fun φ ψ =>
    smul_left_injective k (id_nonzero (s i)) (by
      change co (φ + ψ) • 𝟙 (s i) = (co φ + co ψ) • 𝟙 (s i)
      rw [← hco, add_smul, ← hco, ← hco])
  let J := {j : Fin D.n // D.kind j = i}
  let p : J → (u ⟶ s i) := fun j => D.π j.1 ≫ eqToHom (congrArg s j.2)
  let q : J → (s i ⟶ u) := fun j => eqToHom (congrArg s j.2).symm ≫ D.incl j.1
  have hqp : ∀ j l : J, q j ≫ p l = if j = l then 𝟙 (s i) else 0 := fun j l => by
    by_cases h : j = l
    · subst h
      simp [p, q, reassoc_of% (D.incl_π j.1)]
    · rw [if_neg h]
      simp [p, q, reassoc_of% (D.incl_π_of_ne fun h' => h (Subtype.ext h'))]
  have hexp : ∀ φ : s i ⟶ u, φ = ∑ j : J, co (φ ≫ p j) • q j := fun φ => by
    have h0 : φ = ∑ l, (φ ≫ D.π l) ≫ D.incl l := by
      simp_rw [Category.assoc]
      rw [← Preadditive.comp_sum, D.total, Category.comp_id]
    have h1 : ∀ l, D.kind l ≠ i → (φ ≫ D.π l) ≫ D.incl l = 0 := fun l hl => by
      rw [eq_zero_of_ne hs hinj (Ne.symm hl) (φ ≫ D.π l), zero_comp]
    calc φ = ∑ l, (φ ≫ D.π l) ≫ D.incl l := h0
      _ = ∑ l ∈ Finset.univ.filter (fun l => D.kind l = i), (φ ≫ D.π l) ≫ D.incl l :=
        (Finset.sum_filter_of_ne fun l _ hl => by_contra fun h => hl (h1 l h)).symm
      _ = ∑ j : J, (φ ≫ D.π j.1) ≫ D.incl j.1 := Finset.sum_subtype _ (by simp) _
      _ = _ := Finset.sum_congr rfl fun j _ => by
        have := congrArg (· ≫ q j) (hco (φ ≫ p j))
        simpa [p, q] using this
  let e : (s i ⟶ u) ≃ₗ[k] (J → k) :=
    { toFun := fun φ j => co (φ ≫ p j)
      invFun := fun c => ∑ j, c j • q j
      map_add' := fun φ ψ => funext fun j => by simp [hco_add]
      map_smul' := fun c φ => funext fun j => by simp [hco_smul]
      left_inv := fun φ => (hexp φ).symm
      right_inv := fun c => funext fun j => smul_left_injective k (id_nonzero (s i)) (by
        change co ((∑ l, c l • q l) ≫ p j) • 𝟙 (s i) = c j • 𝟙 (s i)
        rw [← hco, Preadditive.sum_comp]
        simp [hqp, smul_ite]) }
  let b := Module.Basis.ofEquivFun e
  have hb : ∀ j, b j = q j := fun j => by
    simp [b, Module.Basis.coe_ofEquivFun, e, Pi.single_apply, ite_smul]
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
  change co (T i (q j) ≫ p j) • 𝟙 (s i) = _
  rw [← hco]
  obtain ⟨l, rfl⟩ := j
  simp [p, q]

end SimpleDecomposition

end CategoryTheory

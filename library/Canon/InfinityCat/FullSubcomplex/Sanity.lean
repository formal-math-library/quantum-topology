import Canon.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Tests for full simplicial subsets

The full simplicial subset spanned by a set of vertices is the largest simplicial subset whose
vertices lie in the set; in the nerve of a category it consists of the chains of arrows between
objects of the set, and in a quasicategory it is again a quasicategory.
-/

namespace InfinityCat

namespace FullSubcomplexSanity

universe u

open CategoryTheory Simplicial Opposite

variable {X : SSet.{u}} {P : Set (X _⦋0⦌)}

/-- The vertices of the full simplicial subset spanned by `P` are the elements of `P`. -/
theorem vertex_mem_iff (x : X _⦋0⦌) : x ∈ (fullSubcomplex X P).obj (op ⦋0⦌) ↔ x ∈ P := by
  constructor
  · intro h
    have := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · intro h v
    have hv : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [hv, op_id, Functor.map_id_apply]

/-- The full simplicial subset spanned by `P` is the largest simplicial subset all of whose
vertices lie in `P`. -/
theorem le_iff (A : X.Subcomplex) :
    A ≤ fullSubcomplex X P ↔ ∀ x ∈ A.obj (op ⦋0⦌), x ∈ P := by
  constructor
  · intro h x hx
    exact (vertex_mem_iff x).1 (h _ hx)
  · intro h Δ x hx v
    exact h _ (A.map v.op hx)

/-- An edge lies in the full simplicial subset spanned by `P` exactly when its source and its
target lie in `P`. -/
theorem edge_mem_iff (e : X _⦋1⦌) :
    e ∈ (fullSubcomplex X P).obj (op ⦋1⦌) ↔ X.δ 1 e ∈ P ∧ X.δ 0 e ∈ P := by
  constructor
  · intro h
    exact ⟨h (SimplexCategory.δ 1), h (SimplexCategory.δ 0)⟩
  · rintro ⟨h1, h0⟩ v
    have key : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      rcases Fin.exists_fin_two.1 ⟨v.toOrderHom 0, rfl⟩ with h | h
      · left
        ext j
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [h]
        rfl
      · right
        ext j
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [h]
        rfl
    rcases key with rfl | rfl
    · exact h1
    · exact h0

/-- The full simplicial subset spanned by all vertices is everything. -/
theorem univ_eq_top : fullSubcomplex X Set.univ = ⊤ :=
  top_unique ((le_iff ⊤).2 fun _ _ => trivial)

/-- The full simplicial subset spanned by no vertex is empty. -/
theorem empty_eq_bot : fullSubcomplex X ∅ = ⊥ := by
  refine bot_unique ?_
  intro Δ x hx
  exact (hx (SimplexCategory.const _ _ 0)).elim

/-- A larger set of vertices spans a larger full simplicial subset. -/
theorem mono {P Q : Set (X _⦋0⦌)} (h : P ⊆ Q) : fullSubcomplex X P ≤ fullSubcomplex X Q :=
  fun _ _ hx v => h (hx v)

/-- In the nerve of a category, a chain of composable arrows lies in the full simplicial subset
spanned by a set of objects exactly when every object of the chain lies in that set. -/
theorem mem_nerve_iff {C : Type u} [Category.{u} C] (S : Set C) (n : ℕ)
    (σ : (nerve C) _⦋n⦌) :
    σ ∈ (fullSubcomplex (nerve C) (nerveEquiv ⁻¹' S)).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), Functor.obj σ i ∈ S := by
  constructor
  · intro h i
    exact h (SimplexCategory.const _ _ i)
  · intro h v
    exact h (v.toOrderHom 0)

/-- In the nerve of the ordered set `{0 < 1 < 2}`, the full simplicial subset spanned by the
objects `0` and `2` contains the edge from `0` to `2`. -/
theorem edge_zero_two_mem :
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) : (nerve (Fin 3)) _⦋1⦌) ∈
      (fullSubcomplex (nerve (Fin 3)) (nerveEquiv ⁻¹' {0, 2})).obj (op ⦋1⦌) := by
  refine (mem_nerve_iff _ _ _).2 ?_
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In the nerve of the ordered set `{0 < 1 < 2}`, the full simplicial subset spanned by the
objects `0` and `2` does not contain the edge from `0` to `1`. -/
theorem edge_zero_one_not_mem :
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) : (nerve (Fin 3)) _⦋1⦌) ∉
      (fullSubcomplex (nerve (Fin 3)) (nerveEquiv ⁻¹' {0, 2})).obj (op ⦋1⦌) := by
  intro h
  have h1 := (mem_nerve_iff _ _ _).1 h 1
  revert h1
  change ¬ ((1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)))
  decide

/-- A map into `X` takes values in the full simplicial subset spanned by `P` as soon as it
sends every vertex into `P`. -/
theorem range_le {Y : SSet.{u}} (f : Y ⟶ X) (h : ∀ y : Y _⦋0⦌, f.app _ y ∈ P) :
    SSet.Subcomplex.range f ≤ fullSubcomplex X P := by
  refine (le_iff _).2 ?_
  rintro _ ⟨y, rfl⟩
  exact h y

/-- The inclusion of a full simplicial subset has the right lifting property against every
map `i : U ⟶ V` that is surjective on vertices: a map `g : V ⟶ X` whose restriction along `i`
takes values in the full simplicial subset takes values in it. -/
theorem range_le_of_surjective_on_vertices {U V : SSet.{u}} (i : U ⟶ V)
    (hi : Function.Surjective (i.app (op ⦋0⦌))) (g : V ⟶ X)
    (h : SSet.Subcomplex.range (i ≫ g) ≤ fullSubcomplex X P) :
    SSet.Subcomplex.range g ≤ fullSubcomplex X P := by
  refine range_le g ?_
  intro y
  obtain ⟨x, rfl⟩ := hi y
  exact (vertex_mem_iff _).1 (h _ ⟨x, rfl⟩)

/-- A full simplicial subset of a quasicategory is a quasicategory. -/
theorem quasicategory [SSet.Quasicategory X] :
    SSet.Quasicategory (fullSubcomplex X P : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ (fullSubcomplex X P).ι)
    have hrange : SSet.Subcomplex.range σ ≤ fullSubcomplex X P := by
      refine (le_iff _).2 ?_
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ (SSet.horn (n + 2) i).obj (op ⦋0⦌) := by
        rw [SSet.horn_obj_zero]; trivial
      have h1 : (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).1 = σ.app (op ⦋0⦌) y :=
        congr_arg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hσ
      have h2 := (vertex_mem_iff _).1 (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).2
      rwa [h1] at h2
    refine ⟨SSet.Subcomplex.lift σ hrange, ?_⟩
    rw [← cancel_mono (fullSubcomplex X P).ι]
    simpa using hσ

end FullSubcomplexSanity

end InfinityCat

import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedValues
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Edges and triangles of a simplex

The edges and triangles of a standard simplex as maps of standard simplices, with the faces that
they span.

## Main definitions

* `HigherFusion.cornerVertex`, `HigherFusion.edgeAt`, `HigherFusion.triangleAt`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite
open SSet.stdSimplex (face)
open SSet.Subcomplex (range)

namespace HigherFusion

variable {n : ℕ}

/-- The range of a map of simplices lies in a face containing its vertices. -/
theorem range_map_le_face {a : SimplexCategory} (θ : a ⟶ ⦋n⦌) {S : Finset (Fin (n + 1))}
    (h : ∀ i, θ.toOrderHom i ∈ S) : range (SSet.stdSimplex.{0}.map θ) ≤ face S := by
  rintro ⟨d⟩ _ ⟨y, rfl⟩
  induction d using SimplexCategory.rec with | _ d
  rw [SSet.stdSimplex.mem_face_iff]
  exact fun i ↦ h ((SSet.stdSimplex.objEquiv y).toOrderHom i)

/-- An injective map of simplices spans the face on its vertices. -/
theorem range_map_eq_face {a : SimplexCategory} (θ : a ⟶ ⦋n⦌)
    (hθ : Function.Injective θ.toOrderHom) {S : Finset (Fin (n + 1))}
    (h : Finset.univ.image θ.toOrderHom = S) : range (SSet.stdSimplex.{0}.map θ) = face S := by
  have : Mono θ := SimplexCategory.mono_iff_injective.2 hθ
  rw [range_stdSimplexMap, h]

/-- Maps of standard simplices compose as maps of ordinals do. -/
theorem stdSimplexMap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    SSet.stdSimplex.{0}.map f ≫ SSet.stdSimplex.map g = SSet.stdSimplex.map (f ≫ g) :=
  (SSet.stdSimplex.map_comp f g).symm

/-- A vertex of a simplex. -/
abbrev cornerVertex (a : Fin (n + 1)) : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.const ⦋0⦌ ⦋n⦌ a

/-- An edge of a simplex. -/
abbrev edgeAt {a b : Fin (n + 1)} (h : a ≤ b) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.mkOfLe a b h

/-- A triangle of a simplex. -/
abbrev triangleAt {a b c : Fin (n + 1)} (h : a ≤ b) (h' : b ≤ c) :
    (⦋2⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.mkOfLeComp a b c h h'

variable {a b c : Fin (n + 1)}

theorem δ_edgeAt (h : a ≤ b) :
    SimplexCategory.δ (1 : Fin 2) ≫ edgeAt h = cornerVertex a ∧
      SimplexCategory.δ (0 : Fin 2) ≫ edgeAt h = cornerVertex b := by
  constructor <;> ext i <;> fin_cases i <;> rfl

theorem δ_triangleAt (h : a ≤ b) (h' : b ≤ c) :
    SimplexCategory.δ (2 : Fin 3) ≫ triangleAt h h' = edgeAt h ∧
      SimplexCategory.δ (1 : Fin 3) ≫ triangleAt h h' = edgeAt (h.trans h') ∧
      SimplexCategory.δ (0 : Fin 3) ≫ triangleAt h h' = edgeAt h' := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl

theorem range_vertexAt (a : Fin (n + 1)) :
    range (SSet.stdSimplex.{0}.map (cornerVertex a)) = face {a} :=
  range_map_eq_face _ (fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j) (by
    ext x
    simp [eq_comm])

instance mono_vertexAt (a : Fin (n + 1)) : Mono (cornerVertex a) :=
  SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j

theorem mono_edgeAt (h : a < b) : Mono (edgeAt h.le) :=
  SimplexCategory.mono_iff_injective.2 fun i j e ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e h.ne | exact absurd e h.ne'

theorem mono_triangleAt (h : a < b) (h' : b < c) : Mono (triangleAt h.le h'.le) :=
  SimplexCategory.mono_iff_injective.2 fun i j e ↦ by
    have hac := h.trans h'
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd e h.ne | exact absurd e h.ne' | exact absurd e h'.ne |
        exact absurd e h'.ne' | exact absurd e hac.ne | exact absurd e hac.ne'

theorem range_edgeAt (h : a < b) :
    range (SSet.stdSimplex.{0}.map (edgeAt h.le)) = face {a, b} := by
  refine range_map_eq_face _ (SimplexCategory.mono_iff_injective.1 (mono_edgeAt h)) ?_
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩]

theorem range_triangleAt (h : a < b) (h' : b < c) :
    range (SSet.stdSimplex.{0}.map (triangleAt h.le h'.le)) = face {a, b, c} := by
  refine range_map_eq_face _ (SimplexCategory.mono_iff_injective.1 (mono_triangleAt h h')) ?_
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨(0 : Fin 3), rfl⟩, ⟨(1 : Fin 3), rfl⟩, ⟨(2 : Fin 3), rfl⟩]

end HigherFusion

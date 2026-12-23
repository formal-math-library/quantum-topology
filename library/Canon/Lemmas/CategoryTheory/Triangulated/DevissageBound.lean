import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionDevissage
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Bounds along finitely many localisations

In the setting of dévissage along finitely many localisations, let `P a` and `Q a`, `a : ℤ`, be two
families of bounds on objects such that `P a` passes to cones, `Q a` passes to fibres at the price
of one, and `R i (L i X)` satisfies both as soon as `X` satisfies `P a`.  Then `P a` implies
`Q (a + N)` for `N` the number of localisations.

The case to have in mind: pushforward along a map of quasi-compact schemes with affine diagonal
has finite cohomological amplitude, as pushforward from an affine open has none.

## Main results

* `CategoryTheory.Triangulated.exists_bound_of_jointly_zero_detecting`: the bound.
* `CategoryTheory.Triangulated.isLE_map_obj₁`, `CategoryTheory.Triangulated.isLE_map_obj₃`: bounds
  `≤ a` for a triangulated functor pass to fibres and cones in this way.
-/

universe v

namespace CategoryTheory.Triangulated

open Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} {D : ι → Type*} [∀ i, Category.{v} (D i)] [∀ i, HasZeroObject (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ i, Preadditive (D i)]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C} (adj : ∀ i, L i ⊣ R i)
  [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated]
  [∀ i, (R i).Full] [∀ i, (R i).Faithful]

include adj in
/-- **Bounds by dévissage**: `P a` implies `Q (a + N)` for some `N` independent of `a`. -/
theorem exists_bound_of_jointly_zero_detecting [Finite ι]
    (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))
    (hzero : ∀ X : C, (∀ i, IsZero ((L i).obj X)) → IsZero X)
    (P Q : ℤ → ObjectProperty C)
    (hcone : ∀ a, ∀ T ∈ distTriang C, P a T.obj₁ → P a T.obj₂ → P a T.obj₃)
    (hfib : ∀ a, ∀ T ∈ distTriang C, Q a T.obj₂ → Q a T.obj₃ → Q (a + 1) T.obj₁)
    (hR : ∀ i a X, P a X → P a ((R i).obj ((L i).obj X)) ∧ Q a ((R i).obj ((L i).obj X)))
    (hmono : ∀ a b, a ≤ b → Q a ≤ Q b) (hQ : ∀ a X, IsZero X → Q a X) :
    ∃ N : ℕ, ∀ a X, P a X → Q (a + N) X := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) (a : ℤ) (X : C), P a X → (∀ i, i ∉ s → IsZero ((L i).obj X)) →
      Q (a + s.card) X from
    ⟨Fintype.card ι, fun a X hX ↦ this Finset.univ a X hX (by simp)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact fun a X _ hX ↦ hQ _ X (hzero X fun i ↦ hX i (Finset.notMem_empty i))
  | insert i s hi ih =>
    intro a X hP hX
    obtain ⟨Z, g, h, hT, hzi, hother⟩ := exists_unit_triangle adj hker i X
    obtain ⟨hPB, hQB⟩ := hR i a X hP
    have hZ : Q (a + s.card) Z := ih a Z (hcone a _ hT hP hPB) fun j hj ↦ by
      by_cases hij : j = i
      · subst hij; exact hzi
      · exact hother j (hX j (by simp [hij, hj]))
    refine hmono _ _ ?_ _ (hfib _ _ hT (hmono a _ (by omega) _ hQB) hZ)
    rw [Finset.card_insert_of_notMem hi]
    omega

section

variable {A : Type*} [Category* A] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] (t : TStructure A)
  (F : C ⥤ A) [F.CommShift ℤ] [F.IsTriangulated] {T : Triangle C} (hT : T ∈ distTriang C) {a : ℤ}

include hT

/-- A cone of objects with values `≤ a` has value `≤ a`. -/
theorem isLE_map_obj₃ (h₁ : t.IsLE (F.obj T.obj₁) a) (h₂ : t.IsLE (F.obj T.obj₂) a) :
    t.IsLE (F.obj T.obj₃) a := by
  have := t.isLE_shift (F.obj T.obj₁) a 1 (a - 1)
  exact t.isLE₂ _ (rot_of_distTriang _ (F.map_distinguished _ hT)) a h₂
    (t.isLE_of_le ((F.obj T.obj₁)⟦(1 : ℤ)⟧) (a - 1) a)

/-- A fibre of objects with values `≤ a` has value `≤ a + 1`. -/
theorem isLE_map_obj₁ (h₂ : t.IsLE (F.obj T.obj₂) a) (h₃ : t.IsLE (F.obj T.obj₃) a) :
    t.IsLE (F.obj T.obj₁) (a + 1) :=
  t.isLE₂ _ (inv_rot_of_distTriang _ (F.map_distinguished _ hT)) (a + 1)
    (t.isLE_shift (F.obj T.obj₃) a (-1) (a + 1)) (t.isLE_of_le (F.obj T.obj₂) a (a + 1))

end

end CategoryTheory.Triangulated

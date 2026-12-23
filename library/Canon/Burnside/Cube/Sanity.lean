import Canon.Burnside.Cube
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the cube category

The number of vertices, the morphisms of `2^1`, the criterion for a morphism to exist, the
initial and the terminal vertex, two vertices of `2^2` without morphisms between them,
monotonicity of the number of ones along a morphism, the absence of isomorphisms other than
identities, the product decomposition `2^(n+1) = 2^1 × 2^n`, and the comparison with the
category that Mathlib gives to the dual of the coordinatewise order on `{0, 1}^n`.
-/

namespace Burnside

namespace CubeSanity

open CategoryTheory

variable {n : ℕ}

/-- The vertices of the cube are the functions `Fin n → Bool`. -/
def vertexEquiv (n : ℕ) : Cube n ≃ (Fin n → Bool) where
  toFun v := v.vertex
  invFun s := ⟨s⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Value. The cube `2^n` has `2^n` vertices. -/
theorem card_cube (n : ℕ) : Nat.card (Cube n) = 2 ^ n := by
  rw [Nat.card_congr (vertexEquiv n), Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

/-- Value. The cube `2^0` has exactly one vertex. -/
theorem card_cube_zero : Nat.card (Cube 0) = 1 := by
  rw [card_cube, pow_zero]

/-- Property. There is a morphism from `v` to `w` exactly when `w` is coordinatewise at most
`v`, for the order `false < true` of `Bool`. -/
theorem nonempty_hom_iff (v w : Cube n) : Nonempty (v ⟶ w) ↔ w.vertex ≤ v.vertex :=
  ⟨fun ⟨f⟩ => f.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- Property. There is at most one morphism between two vertices. -/
theorem subsingleton_hom (v w : Cube n) : Subsingleton (v ⟶ w) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- Example. In `2^1` there is a morphism from `1` to `0`. -/
theorem nonempty_hom_one_zero :
    Nonempty ((⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩) :=
  ⟨⟨⟨fun _ => Bool.false_le _⟩⟩⟩

/-- Non-example. In `2^1` there is no morphism from `0` to `1`. -/
theorem isEmpty_hom_zero_one :
    IsEmpty ((⟨fun _ => false⟩ : Cube 1) ⟶ ⟨fun _ => true⟩) :=
  ⟨fun f => absurd (f.down.down 0) (by decide)⟩

/-- Property. The vertex `(1, …, 1)` has a morphism to every vertex. -/
theorem nonempty_hom_of_top (v : Cube n) : Nonempty ((⟨fun _ => true⟩ : Cube n) ⟶ v) :=
  ⟨⟨⟨fun _ => Bool.le_true _⟩⟩⟩

/-- Property. Every vertex has a morphism to the vertex `(0, …, 0)`. -/
theorem nonempty_hom_to_bot (v : Cube n) : Nonempty (v ⟶ (⟨fun _ => false⟩ : Cube n)) :=
  ⟨⟨⟨fun _ => Bool.false_le _⟩⟩⟩

/-- Non-example. For `n ≥ 1` there is no morphism from `(0, …, 0)` to `(1, …, 1)`. -/
theorem isEmpty_hom_bot_top (n : ℕ) :
    IsEmpty ((⟨fun _ => false⟩ : Cube (n + 1)) ⟶ ⟨fun _ => true⟩) :=
  ⟨fun f => absurd (f.down.down 0) (show ¬(true ≤ false) by decide)⟩

/-- Non-example. In `2^2` there is no morphism between the vertices `(1, 0)` and `(0, 1)`, in
either direction. -/
theorem isEmpty_hom_incomparable :
    IsEmpty ((⟨![true, false]⟩ : Cube 2) ⟶ ⟨![false, true]⟩) ∧
      IsEmpty ((⟨![false, true]⟩ : Cube 2) ⟶ ⟨![true, false]⟩) :=
  ⟨⟨fun f => absurd (f.down.down 1) (by decide)⟩, ⟨fun f => absurd (f.down.down 0) (by decide)⟩⟩

/-- Property. Along a morphism the number of coordinates equal to `1` does not increase. -/
theorem card_ones_le_of_hom {v w : Cube n} (f : v ⟶ w) :
    (Finset.univ.filter fun i => w.vertex i = true).card ≤
      (Finset.univ.filter fun i => v.vertex i = true).card := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have h := f.down.down i
  rw [hi.2] at h
  exact le_antisymm (Bool.le_true _) h

/-- Property. The cube category has no isomorphisms other than identities: isomorphic
vertices are equal. -/
theorem eq_of_iso {v w : Cube n} (e : v ≅ w) : v = w := by
  obtain ⟨v⟩ := v
  obtain ⟨w⟩ := w
  exact congrArg Cube.mk (funext fun i => le_antisymm (e.inv.down.down i) (e.hom.down.down i))

/-- The splitting of a vertex of `2^(n+1)` into its first coordinate and the other ones. -/
def prodEquiv (n : ℕ) : Cube (n + 1) ≃ Cube 1 × Cube n where
  toFun v := (⟨fun _ => v.vertex 0⟩, ⟨fun i => v.vertex i.succ⟩)
  invFun p := ⟨Fin.cons (p.1.vertex 0) p.2.vertex⟩
  left_inv v := by
    obtain ⟨v⟩ := v
    exact congrArg Cube.mk (Fin.cons_self_tail v)
  right_inv p := by
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := p
    refine Prod.ext (congrArg Cube.mk ?_) (congrArg Cube.mk ?_)
    · funext i
      rw [Subsingleton.elim i 0]
      rfl
    · funext i
      rfl

/-- Property. The cube `2^(n+1)` is the product `2^1 × 2^n`: there is a bijection between the
vertices of `2^(n+1)` and the pairs of a vertex of `2^1` and a vertex of `2^n` under which the
pairs of vertices joined by a morphism of `2^(n+1)` are those joined by a morphism of the
product category. -/
theorem exists_equiv_prod (n : ℕ) :
    ∃ e : Cube (n + 1) ≃ Cube 1 × Cube n,
      ∀ v w : Cube (n + 1), Nonempty (v ⟶ w) ↔ Nonempty (e v ⟶ e w) := by
  refine ⟨prodEquiv n, fun v w => ⟨?_, ?_⟩⟩
  · rintro ⟨f⟩
    exact ⟨(⟨⟨fun _ => f.down.down 0⟩⟩, ⟨⟨fun j => f.down.down j.succ⟩⟩)⟩
  · rintro ⟨f₁, f₂⟩
    refine ⟨⟨⟨fun i => ?_⟩⟩⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact f₁.down.down 0
    · exact f₂.down.down j

/-- Property. The cube category is the category that Mathlib gives to the dual of the
coordinatewise order on `{0, 1}^n`: sending a vertex to its coordinates is an equivalence of
categories. -/
theorem exists_isEquivalence_toDual (n : ℕ) :
    ∃ F : Cube n ⥤ (Fin n → Bool)ᵒᵈ,
      F.IsEquivalence ∧ ∀ v : Cube n, F.obj v = OrderDual.toDual v.vertex := by
  let F : Cube n ⥤ (Fin n → Bool)ᵒᵈ :=
    { obj := fun v => OrderDual.toDual v.vertex
      map := fun {v w} f =>
        homOfLE (show OrderDual.toDual v.vertex ≤ OrderDual.toDual w.vertex from f.down.down) }
  have hfull : F.Full := ⟨fun {v w} g => ⟨⟨⟨leOfHom g⟩⟩, Subsingleton.elim _ _⟩⟩
  have hfaithful : F.Faithful := ⟨fun {v w} f g _ => (subsingleton_hom v w).elim f g⟩
  have hess : F.EssSurj := ⟨fun s => ⟨⟨OrderDual.ofDual s⟩, ⟨Iso.refl _⟩⟩⟩
  exact ⟨F, { }, fun _ => rfl⟩

end CubeSanity

end Burnside

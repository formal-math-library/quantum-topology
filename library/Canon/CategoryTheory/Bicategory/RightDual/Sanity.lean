import Canon.CategoryTheory.Bicategory.RightDual
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.PUnit

namespace RightDualSanity

open CategoryTheory Bicategory

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] {a a' a'' : B}

/-- Mathlib's left zigzag, with its associator written out. -/
theorem leftZigzag_eq {f : a ⟶ a'} {g : a' ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 a') :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  simp [leftZigzag, bicategoricalComp]

/-- Mathlib's right zigzag, with its associator written out. -/
theorem rightZigzag_eq {f : a ⟶ a'} {g : a' ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 a') :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  simp [rightZigzag, bicategoricalComp]

/-- The two conditions on a right dual in the source's form. With `η : 𝟙 a ⟶ b ≫ b'` the unit and
`ε : b' ≫ b ⟶ 𝟙 a'` the counit, the composite
`b → 𝟙 ≫ b → (b ≫ b') ≫ b → b ≫ (b' ≫ b) → b ≫ 𝟙 → b` is the identity of `b`, and the composite
`b' → b' ≫ 𝟙 → b' ≫ (b ≫ b') → (b' ≫ b) ≫ b' → 𝟙 ≫ b' → b'` is the identity of `b'`. -/
theorem triangles (b : a ⟶ a') (r : RightDual b) :
    (λ_ b).inv ≫ r.adj.unit ▷ b ≫ (α_ b r.right b).hom ≫ b ◁ r.adj.counit ≫ (ρ_ b).hom = 𝟙 b ∧
      (ρ_ r.right).inv ≫ r.right ◁ r.adj.unit ≫ (α_ r.right b r.right).inv ≫
        r.adj.counit ▷ r.right ≫ (λ_ r.right).hom = 𝟙 r.right := by
  constructor
  · have h := r.adj.left_triangle
    rw [leftZigzag_eq] at h
    calc _ = (λ_ b).inv ≫ (r.adj.unit ▷ b ≫ (α_ b r.right b).hom ≫ b ◁ r.adj.counit) ≫
          (ρ_ b).hom := by simp only [Category.assoc]
      _ = 𝟙 b := by rw [h]; simp
  · have h := r.adj.right_triangle
    rw [rightZigzag_eq] at h
    calc _ = (ρ_ r.right).inv ≫ (r.right ◁ r.adj.unit ≫ (α_ r.right b r.right).inv ≫
          r.adj.counit ▷ r.right) ≫ (λ_ r.right).hom := by simp only [Category.assoc]
      _ = 𝟙 r.right := by rw [h]; simp

/-- Conversely, a 1-arrow `b'` with a unit and a counit satisfying the two conditions in the
source's form is a right dual of `b`, with exactly these data. -/
theorem exists_of_triangles (b : a ⟶ a') (b' : a' ⟶ a) (η : 𝟙 a ⟶ b ≫ b') (ε : b' ≫ b ⟶ 𝟙 a')
    (h1 : (λ_ b).inv ≫ η ▷ b ≫ (α_ b b' b).hom ≫ b ◁ ε ≫ (ρ_ b).hom = 𝟙 b)
    (h2 : (ρ_ b').inv ≫ b' ◁ η ≫ (α_ b' b b').inv ≫ ε ▷ b' ≫ (λ_ b').hom = 𝟙 b') :
    ∃ r : RightDual b, r.right = b' ∧ r.adj.unit ≍ η ∧ r.adj.counit ≍ ε := by
  refine ⟨⟨b', ⟨η, ε, ?_, ?_⟩⟩, rfl, HEq.rfl, HEq.rfl⟩
  · rw [leftZigzag_eq]
    have h : (η ▷ b ≫ (α_ b b' b).hom ≫ b ◁ ε) ≫ (ρ_ b).hom = (λ_ b).hom := by
      rw [← cancel_epi (λ_ b).inv]
      simpa using h1
    rw [← h]
    simp
  · rw [rightZigzag_eq]
    have h : (b' ◁ η ≫ (α_ b' b b').inv ≫ ε ▷ b') ≫ (λ_ b').hom = (ρ_ b').hom := by
      rw [← cancel_epi (ρ_ b').inv]
      simpa using h2
    rw [← h]
    simp

/-- The terminology of left adjoints: the data of a right dual `b'` of `b` exhibit `b` as a left
adjoint of `b'`, in Mathlib's sense. -/
theorem exists_leftAdjoint (b : a ⟶ a') (r : RightDual b) :
    ∃ l : Bicategory.LeftAdjoint r.right, l.left = b :=
  ⟨⟨b, r.adj⟩, rfl⟩

/-- Example: an identity 1-arrow is a right dual of itself. -/
theorem exists_id (a : B) : ∃ r : RightDual (𝟙 a), r.right = 𝟙 a :=
  ⟨⟨𝟙 a, Adjunction.id a⟩, rfl⟩

/-- Right duals compose, in the opposite order: `c' ≫ b'` is a right dual of `b ≫ c`. -/
theorem exists_comp (b : a ⟶ a') (c : a' ⟶ a'') (r : RightDual b) (s : RightDual c) :
    ∃ t : RightDual (b ≫ c), t.right = s.right ≫ r.right :=
  ⟨⟨s.right ≫ r.right, r.adj.comp s.adj⟩, rfl⟩

/-- A right dual is unique up to an invertible 2-arrow. -/
theorem nonempty_iso (b : a ⟶ a') (r r' : RightDual b) : Nonempty (r.right ≅ r'.right) :=
  ⟨conjugateIsoEquiv r.adj r'.adj (Iso.refl b)⟩

end General

section Cat

/-- In the bicategory of categories, a functor has a right dual exactly when it has a right
adjoint functor in the usual sense. -/
theorem nonempty_toCatHom_iff {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    Nonempty (RightDual F.toCatHom) ↔ F.IsLeftAdjoint := by
  constructor
  · rintro ⟨r⟩
    exact ⟨⟨r.right.toFunctor, ⟨Adjunction.ofCat r.adj⟩⟩⟩
  · rintro ⟨G, ⟨adj⟩⟩
    exact ⟨⟨G.toCatHom, adj.toCat⟩⟩

/-- Example: in the bicategory of categories the forgetful functor from monoids to types is a
right dual of the free monoid functor. -/
theorem exists_free_monoid :
    ∃ r : RightDual (MonCat.free.{u}).toCatHom, r.right = (forget MonCat.{u}).toCatHom :=
  ⟨⟨(forget MonCat.{u}).toCatHom, MonCat.adj.toCat⟩, rfl⟩

/-- Example: the functor from the poset `ℕ` to the one-point category is a right dual of the
inclusion of the least element `0`. -/
theorem exists_fromPUnit_zero :
    ∃ r : RightDual (Functor.fromPUnit.{0} (0 : ℕ)).toCatHom,
      r.right = (Functor.star.{0} ℕ).toCatHom := by
  let adj : Functor.fromPUnit.{0} (0 : ℕ) ⊣ Functor.star.{0} ℕ :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun _ n =>
          { toFun := fun _ => eqToHom (Subsingleton.elim _ _)
            invFun := fun _ => homOfLE (Nat.zero_le n)
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
        homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
        homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  exact ⟨⟨(Functor.star.{0} ℕ).toCatHom, adj.toCat⟩, rfl⟩

/-- Non-example: the functor from the poset `ℕ` to the one-point category has no right dual,
since `ℕ` has no greatest element. (It has a left adjoint, the inclusion of `0`.) -/
theorem isEmpty_star_nat : IsEmpty (RightDual (Functor.star.{0} ℕ).toCatHom) := by
  refine ⟨fun r => ?_⟩
  have adj : Functor.star.{0} ℕ ⊣ r.right.toFunctor := Adjunction.ofCat r.adj
  let n : ℕ := r.right.toFunctor.obj ⟨PUnit.unit⟩
  have f : (n + 1 : ℕ) ⟶ n := adj.homEquiv (n + 1) ⟨PUnit.unit⟩ (eqToHom (Subsingleton.elim _ _))
  exact absurd (leOfHom f) (Nat.not_succ_le_self n)

end Cat

end RightDualSanity

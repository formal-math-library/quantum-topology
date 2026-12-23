import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

namespace Canon.AdjunctionMateChecks

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- An adjunction `f ⊣ g` (the base library's `Bicategory.Adjunction`) exists exactly when there
are a unit `η : 𝟙 a ⟶ f ≫ g` and a counit `ε : g ≫ f ⟶ 𝟙 b` satisfying both zig-zag
identities, in the base library's zig-zag form.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
theorem adjunction_iff_triangles {f : a ⟶ b} {g : b ⟶ a} :
    Nonempty (Bicategory.Adjunction f g) ↔ ∃ (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b),
      leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv ∧
        rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv :=
  ⟨fun ⟨adj⟩ => ⟨adj.unit, adj.counit, adj.left_triangle, adj.right_triangle⟩,
    fun ⟨η, ε, h₁, h₂⟩ => ⟨⟨η, ε, h₁, h₂⟩⟩⟩

/-- The source's form: `bv` is a right adjoint of `f : a ⟶ b` (Rouquier's `b : a → a'`, his
`b^∨` being `bv`; a `Bicategory.Adjunction f bv`) iff there are `η_b : I_a ⟶ b^∨b` and
`ε_b : bb^∨ ⟶ I_{a'}` whose two composites
`b → bI_a → b(b^∨b) → (bb^∨)b → I_{a'}b → b` and
`b^∨ → I_a b^∨ → (b^∨b)b^∨ → b^∨(bb^∨) → b^∨I_{a'} → b^∨` are identities (juxtaposition read
right to left, so `bI_a` is `𝟙 a ≫ b`, `can` the unitors and associators).
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
theorem adjunction_iff_source_composites (f : a ⟶ b) (bv : b ⟶ a) :
    Nonempty (Bicategory.Adjunction f bv) ↔ ∃ (η : 𝟙 a ⟶ f ≫ bv) (ε : bv ≫ f ⟶ 𝟙 b),
      (λ_ f).inv ≫ η ▷ f ≫ (α_ f bv f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f ∧
        (ρ_ bv).inv ≫ bv ◁ η ≫ (α_ bv f bv).inv ≫ ε ▷ bv ≫ (λ_ bv).hom = 𝟙 bv := by
  rw [adjunction_iff_triangles]
  refine exists_congr fun η => exists_congr fun ε => and_congr ?_ ?_
  · have e : leftZigzag η ε = η ▷ f ≫ (α_ f bv f).hom ≫ f ◁ ε := by bicategory
    rw [e]
    constructor
    · intro h
      calc
        _ = (λ_ f).inv ≫ (η ▷ f ≫ (α_ f bv f).hom ≫ f ◁ ε) ≫ (ρ_ f).hom := by
            simp only [Category.assoc]
        _ = 𝟙 f := by
            rw [h]
            simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    · intro h
      calc
        _ = (λ_ f).hom ≫ ((λ_ f).inv ≫ η ▷ f ≫ (α_ f bv f).hom ≫ f ◁ ε ≫ (ρ_ f).hom) ≫
            (ρ_ f).inv := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
        _ = _ := by rw [h, Category.id_comp]
  · have e : rightZigzag η ε = bv ◁ η ≫ (α_ bv f bv).inv ≫ ε ▷ bv := by bicategory
    rw [e]
    constructor
    · intro h
      calc
        _ = (ρ_ bv).inv ≫ (bv ◁ η ≫ (α_ bv f bv).inv ≫ ε ▷ bv) ≫ (λ_ bv).hom := by
            simp only [Category.assoc]
        _ = 𝟙 bv := by
            rw [h]
            simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    · intro h
      calc
        _ = (ρ_ bv).hom ≫ ((ρ_ bv).inv ≫ bv ◁ η ≫ (α_ bv f bv).inv ≫ ε ▷ bv ≫ (λ_ bv).hom) ≫
            (λ_ bv).inv := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
        _ = _ := by rw [h, Category.id_comp]

/-- A chosen right adjoint (right dual) of `f` (the base library's `Bicategory.RightAdjoint`) is
the same as a 1-arrow `g` together with adjunction data `f ⊣ g`: Rouquier's triple
`(b^∨, ε_b, η_b)`.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
def rightAdjointEquiv (f : a ⟶ b) :
    Bicategory.RightAdjoint f ≃ Σ g : b ⟶ a, Bicategory.Adjunction f g where
  toFun X := ⟨X.right, X.adj⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 1-arrow of `rightAdjointEquiv f X` is the chosen right adjoint `X.right`.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
theorem rightAdjointEquiv_fst (f : a ⟶ b) (X : Bicategory.RightAdjoint f) :
    (rightAdjointEquiv f X).1 = X.right :=
  rfl

/-- A chosen left adjoint (left dual) of `g` (the base library's `Bicategory.LeftAdjoint`) is the
same as a 1-arrow `f` together with adjunction data `f ⊣ g`: Rouquier's `(b, ε_b, η_b)` with
`b = ^∨b'`.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
def leftAdjointEquiv (g : b ⟶ a) :
    Bicategory.LeftAdjoint g ≃ Σ f : a ⟶ b, Bicategory.Adjunction f g where
  toFun X := ⟨X.left, X.adj⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 1-arrow of `leftAdjointEquiv g X` is the chosen left adjoint `X.left`.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
theorem leftAdjointEquiv_fst (g : b ⟶ a) (X : Bicategory.LeftAdjoint g) :
    (leftAdjointEquiv g X).1 = X.left :=
  rfl

/-- `f` is a left adjoint (the base library's `Bicategory.IsLeftAdjoint`) iff some adjunction
`f ⊣ g` exists: `f` is the first member of an adjoint pair.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
theorem isLeftAdjoint_iff (f : a ⟶ b) :
    Bicategory.IsLeftAdjoint f ↔ ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g) :=
  ⟨fun ⟨⟨X⟩⟩ => ⟨X.right, ⟨X.adj⟩⟩, fun ⟨_, ⟨adj⟩⟩ => Bicategory.IsLeftAdjoint.mk adj⟩

/-- `g` is a right adjoint (the base library's `Bicategory.IsRightAdjoint`) iff some adjunction
`f ⊣ g` exists: `g` is the second member of an adjoint pair.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
theorem isRightAdjoint_iff (g : b ⟶ a) :
    Bicategory.IsRightAdjoint g ↔ ∃ f : a ⟶ b, Nonempty (Bicategory.Adjunction f g) :=
  ⟨fun ⟨⟨X⟩⟩ => ⟨X.left, ⟨X.adj⟩⟩, fun ⟨_, ⟨adj⟩⟩ => Bicategory.IsRightAdjoint.mk adj⟩

/-- A value: the identity 1-arrow `𝟙 a` is its own right dual, with `η = ε` the unitor, built
through the source's composites; so `𝟙 a` is both a left and a right adjoint.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.2, p. 10.
Catalogue: qt-def-adjunction-in-a-bicategory-biadjoint-pair-dual-pair. -/
theorem id_isLeftAdjoint_and_isRightAdjoint (a : B) :
    Bicategory.IsLeftAdjoint (𝟙 a) ∧ Bicategory.IsRightAdjoint (𝟙 a) := by
  have h : Nonempty (Bicategory.Adjunction (𝟙 a) (𝟙 a)) :=
    (adjunction_iff_source_composites (𝟙 a) (𝟙 a)).2
      ⟨(ρ_ (𝟙 a)).inv, (ρ_ (𝟙 a)).hom, by bicategory, by bicategory⟩
  exact ⟨(isLeftAdjoint_iff (𝟙 a)).2 ⟨𝟙 a, h⟩, (isRightAdjoint_iff (𝟙 a)).2 ⟨𝟙 a, h⟩⟩

end Canon.AdjunctionMateChecks

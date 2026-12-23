/-
Adjoints of 1-morphisms in the Morita 3-category of finitely cocomplete categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.CompositeUnit

/-!
# Adjunctions in `Alg₁(Cat_k)`

* `HigherFusion.BimodCatC.Adjunction F G`: an adjunction `F ⊣ G` between 1-morphisms, a unit
  and a counit that satisfy the two zigzag equations up to isomorphism.
* `HigherFusion.BimodCatC.AdjunctionChain F`: an infinite chain of adjunctions through `F`.
* `HigherFusion.BimodCatC.IsTwoDualizable F`: `F` has a right and a left adjoint, with units and
  counits that have adjoints on both sides.
-/

namespace HigherFusion

open CategoryTheory TensorCat

universe w

variable {k : Type w} [Field k] {A B : TensorCatC k}

namespace BimodCatC

/-- An adjunction `F ⊣ G` between the 1-morphisms `F : A → B` and `G : B → A` of `Alg₁(Cat_k)`,
in the 2-category of tensor categories, bimodule categories and isomorphism classes of bimodule
functors. It consists of composites `GF` and `FG`, a unit from the identity of `A` to `GF` and
a counit from `FG` to the identity of `B`, whose two zigzags, formed with the unit laws and
associativity equivalences of composition, are isomorphic to identities.

Convention: the zigzags are required up to isomorphism, with no coherence between the isomorphisms, as adjunctions in a homotopy 2-category are.

See more: dsps-dualizable-tensor-categories p.21
See more: freed-teleman-gapped-boundary-3d p.4 -/
structure Adjunction (F : BimodCatC k A B) (G : BimodCatC k B A) where
  /-- The composite of `F` followed by `G`. -/
  GF : BimodCatC k A A
  /-- `GF` is the composite of `F` and `G`. -/
  compGF : Composite F G GF
  /-- The composite of `G` followed by `F`. -/
  FG : BimodCatC k B B
  /-- `FG` is the composite of `G` and `F`. -/
  compFG : Composite G F FG
  /-- The unit, from the identity of `A` to `GF`. -/
  unit : regular A ⟶ GF
  /-- The counit, from `FG` to the identity of `B`. -/
  counit : FG ⟶ regular B
  /-- The composite `F ⊠ A → F ⊠ (G ⊠ F) ≃ (F ⊠ G) ⊠ F → B ⊠ F` is isomorphic to the identity
  of `F`. -/
  left_zigzag : ∃ (X Y : BimodCatC k A B) (cX : Composite GF F X) (cY : Composite F FG Y)
      (h₁ : F ⟶ X) (a : Y ⟶ X) (a' : X ⟶ Y) (h₂ : Y ⟶ F),
    (Composite.rightUnit F).IsInduced cX unit (𝟙 F) h₁ ∧
      Composite.IsAssociator compFG cY compGF cX a ∧
        Nonempty (a' ≫ a ≅ 𝟙 X) ∧ Nonempty (a ≫ a' ≅ 𝟙 Y) ∧
          cY.IsInduced (Composite.leftUnit F) (𝟙 F) counit h₂ ∧
            Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 F)
  /-- The composite `A ⊠ G → (G ⊠ F) ⊠ G ≃ G ⊠ (F ⊠ G) → G ⊠ B` is isomorphic to the identity
  of `G`. -/
  right_zigzag : ∃ (X Y : BimodCatC k B A) (cX : Composite G GF X) (cY : Composite FG G Y)
      (h₁ : G ⟶ X) (a : X ⟶ Y) (h₂ : Y ⟶ G),
    (Composite.leftUnit G).IsInduced cX (𝟙 G) unit h₁ ∧
      Composite.IsAssociator compGF cX compFG cY a ∧
        cY.IsInduced (Composite.rightUnit G) counit (𝟙 G) h₂ ∧
          Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 G)

/-- An infinite chain of adjunctions `⋯ ⊣ Fᴸ ⊣ F ⊣ Fᴿ ⊣ ⋯` through a 1-morphism `F` of
`Alg₁(Cat_k)`: 1-morphisms `forward n : A → B` and `backward n : B → A` for all integers `n`,
with `forward 0 = F`, and adjunctions `forward n ⊣ backward n` and
`backward n ⊣ forward (n + 1)`.

See more: dsps-dualizable-tensor-categories p.21 -/
structure AdjunctionChain (F : BimodCatC k A B) where
  /-- The 1-morphisms of the chain parallel to `F`. -/
  forward : ℤ → BimodCatC k A B
  /-- The 1-morphisms of the chain in the opposite direction. -/
  backward : ℤ → BimodCatC k B A
  /-- The chain passes through `F`. -/
  forward_zero : forward 0 = F
  /-- The adjunction `forward n ⊣ backward n`. -/
  adjunction (n : ℤ) : Adjunction (forward n) (backward n)
  /-- The adjunction `backward n ⊣ forward (n + 1)`. -/
  adjunction' (n : ℤ) : Adjunction (backward n) (forward (n + 1))

/-- In a chain of adjunctions of 1-morphisms, the unit and the counit of every adjunction are
parts of infinite chains of adjunctions of 2-morphisms. -/
def AdjunctionChain.HasAdjointChains {F : BimodCatC k A B} (c : AdjunctionChain F) : Prop :=
  ∀ n : ℤ, HasAdjointChain (c.adjunction n).unit ∧ HasAdjointChain (c.adjunction n).counit ∧
    HasAdjointChain (c.adjunction' n).unit ∧ HasAdjointChain (c.adjunction' n).counit

/-- A 2-morphism of `Alg₁(Cat_k)` has a left adjoint and a right adjoint, in the bicategory of
bimodule categories, bimodule functors and bimodule transformations. -/
def HasBothAdjoints {M N : BimodCatC k A B} (f : M ⟶ N) : Prop :=
  (∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction g f)) ∧
    ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g)

/-- A 1-morphism `F : A → B` of `Alg₁(Cat_k)` is 2-dualizable when it has a right adjoint and a
left adjoint, and the units and the counits of these two adjunctions have left and right adjoints
as 2-morphisms. This is the meaning it has in Theorem B of Freed and Teleman, where the regular
module of a tensor category is asked to be 2-dualizable. It is the finite form of being twice
adjunctible in the sense of Johnson-Freyd and Scheimbauer, who show that nothing more has to be
asked of further adjoints.

Convention: one right and one left adjunction are given, adjoints being unique up to equivalence; the infinite chains that follow from them by the cited lemma are not part of the definition.

See more: freed-teleman-gapped-boundary-3d p.9
See more: dsps-dualizable-tensor-categories p.21
See more: johnson-freyd-scheimbauer-oplax-transformations p.63 -/
def IsTwoDualizable (F : BimodCatC k A B) : Prop :=
  (∃ (G : BimodCatC k B A) (a : Adjunction F G),
      HasBothAdjoints a.unit ∧ HasBothAdjoints a.counit) ∧
    ∃ (G : BimodCatC k B A) (a : Adjunction G F),
      HasBothAdjoints a.unit ∧ HasBothAdjoints a.counit

end BimodCatC

end HigherFusion

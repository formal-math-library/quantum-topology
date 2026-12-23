import Canon.Lemmas.Bimod.Underlying

/-!
# The splitting of the projection onto a tensor product of bimodules

Let `A` be an algebra of a monoidal category `C` and `b : 𝟙 ⟶ A ⊗ A` a copairing, written
`b = ∑ b' ⊗ b''`, that is central (`a b' ⊗ b'' = b' ⊗ b'' a`) and normalised (`b' b'' = 1`), as
is the copairing of a special Frobenius algebra. Then the projection of `M.X ⊗ N.X` onto the
tensor product over `A` of two `A`-`A`-bimodules has a section, `m ⊗_A n ↦ ∑ m b' ⊗ b'' n`.

* `BimodCatB.coactRight b M : M.X ⟶ M.X ⊗ A.X`: the morphism `m ↦ ∑ m b' ⊗ b''`.
* `BimodCatB.splitAux b M N`: the endomorphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` of `M.X ⊗ N.X`.
* `BimodCatB.splitting b hc M N`: the section of `BimodCatB.π M N` induced by it
  (`BimodCatB.π_splitting`, `BimodCatB.splitting_π`).
* `BimodCatB.splitting_whiskerLeft`, `BimodCatB.splitting_whiskerRight`: it is natural.
* `BimodCatB.π_associator_hom_splitting`, `BimodCatB.π_associator_inv_splitting`: it is
  compatible with the associator of bimodules.
* `BimodCatB.splitting_whiskerLeft_counit`, `BimodCatB.splitting_whiskerRight_counit`: with a
  counit `ε` such that `∑ b' ε(b'') = 1 = ∑ ε(b') b''`, applying `ε` to one factor of the section
  gives the unitors of bimodules.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C}
  (b : 𝟙_ C ⟶ A.X ⊗ A.X)

/-- The morphism `m ↦ ∑ m b' ⊗ b''` from a bimodule `M` to `M.X ⊗ A.X`, for a copairing
`b = ∑ b' ⊗ b''` of the algebra `A`. -/
def coactRight (M : BimodCatB A) : M.X ⟶ M.X ⊗ A.X :=
  (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X

/-- For a normalised copairing, `m ↦ ∑ m b' ⊗ b''` is a section of the right action:
`∑ (m b') b'' = m`. -/
theorem coactRight_actRight (hd : b ≫ μ[A.X] = η[A.X]) (M : BimodCatB A) :
    coactRight b M ≫ M.actRight = 𝟙 M.X := by
  have h := BimodCatB.right_assoc M
  calc coactRight b M ≫ M.actRight
      = (ρ_ M.X).inv ≫ M.X ◁ b ≫ ((α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X ≫ M.actRight) := by
        simp only [coactRight, Category.assoc]
    _ = (ρ_ M.X).inv ≫ M.X ◁ b ≫ M.X ◁ μ[A.X] ≫ M.actRight := by rw [← h]
    _ = (ρ_ M.X).inv ≫ M.X ◁ η[A.X] ≫ M.actRight := by
        rw [← whiskerLeft_comp_assoc, hd]
    _ = 𝟙 M.X := by rw [BimodCatB.actRight_one, Iso.inv_hom_id]

/-- For a central copairing, `m ↦ ∑ m b' ⊗ b''` respects the right actions of `A`:
`∑ (m a) b' ⊗ b'' = ∑ m b' ⊗ b'' a`. -/
theorem actRight_coactRight
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) (M : BimodCatB A) :
    M.actRight ≫ coactRight b M =
      coactRight b M ▷ A.X ≫ (α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X] := by
  have h := BimodCatB.right_assoc M
  calc M.actRight ≫ coactRight b M
      = M.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv) ≫ (α_ M.X (A.X ⊗ A.X) A.X).inv ≫
          ((α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X ≫ M.actRight) ▷ A.X := by
        simp only [coactRight]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
        monoidal
    _ = M.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
          (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X := by
        rw [← h]
        monoidal
    _ = M.X ◁ ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
          (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X := by rw [hc]
    _ = (M.X ◁ ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom) ≫
          (α_ M.X A.X (A.X ⊗ A.X)).inv) ≫ (M.X ⊗ A.X) ◁ μ[A.X] ≫ M.actRight ▷ A.X := by
        monoidal
    _ = (M.X ◁ ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom) ≫
          (α_ M.X A.X (A.X ⊗ A.X)).inv) ≫ M.actRight ▷ (A.X ⊗ A.X) ≫ M.X ◁ μ[A.X] := by
        rw [whisker_exchange]
    _ = coactRight b M ▷ A.X ≫ (α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X] := by
        simp only [coactRight]
        monoidal

/-- The morphism `m ↦ ∑ m b' ⊗ b''` is natural in the bimodule. -/
theorem coactRight_naturality {M M' : BimodCatB A} (f : M ⟶ M') :
    coactRight b M ≫ f.hom ▷ A.X = f.hom ≫ coactRight b M' := by
  calc coactRight b M ≫ f.hom ▷ A.X
      = (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫ (M.actRight ≫ f.hom) ▷ A.X := by
        simp only [coactRight]
        monoidal
    _ = (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫ (f.hom ▷ A.X ≫ M'.actRight) ▷ A.X := by
        rw [BimodCatB.right_act_hom]
    _ = (ρ_ M.X).inv ≫ (M.X ◁ b ≫ f.hom ▷ (A.X ⊗ A.X)) ≫ (α_ M'.X A.X A.X).inv ≫
          M'.actRight ▷ A.X := by
        monoidal
    _ = (ρ_ M.X).inv ≫ (f.hom ▷ 𝟙_ C ≫ M'.X ◁ b) ≫ (α_ M'.X A.X A.X).inv ≫
          M'.actRight ▷ A.X := by
        rw [whisker_exchange]
    _ = f.hom ≫ coactRight b M' := by
        simp only [coactRight]
        monoidal

/-- For a counit `ε` with `∑ b' ε(b'') = 1`, applying `ε` to the second factor of
`∑ m b' ⊗ b''` gives `m`. -/
theorem coactRight_whiskerLeft_counit {ε : A.X ⟶ 𝟙_ C}
    (ha : b ≫ A.X ◁ ε = η[A.X] ≫ (ρ_ A.X).inv) (M : BimodCatB A) :
    coactRight b M ≫ M.X ◁ ε = (ρ_ M.X).inv := by
  calc coactRight b M ≫ M.X ◁ ε
      = (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫ (M.actRight ▷ A.X ≫ M.X ◁ ε) := by
        simp only [coactRight, Category.assoc]
    _ = (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫
          ((M.X ⊗ A.X) ◁ ε ≫ M.actRight ▷ 𝟙_ C) := by
        rw [whisker_exchange]
    _ = (ρ_ M.X).inv ≫ M.X ◁ (b ≫ A.X ◁ ε) ≫ (α_ M.X A.X (𝟙_ C)).inv ≫
          M.actRight ▷ 𝟙_ C := by
        monoidal
    _ = (ρ_ M.X).inv ≫ M.X ◁ (η[A.X] ≫ (ρ_ A.X).inv) ≫ (α_ M.X A.X (𝟙_ C)).inv ≫
          M.actRight ▷ 𝟙_ C := by
        rw [ha]
    _ = (ρ_ M.X).inv ≫ (M.X ◁ η[A.X] ≫ M.actRight) ≫ (ρ_ M.X).inv := by
        monoidal
    _ = (ρ_ M.X).inv := by rw [BimodCatB.actRight_one, Iso.inv_hom_id_assoc]

/-- The endomorphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` of `M.X ⊗ N.X`, for a copairing
`b = ∑ b' ⊗ b''` of the algebra `A`. -/
def splitAux (M N : BimodCatB A) : M.X ⊗ N.X ⟶ M.X ⊗ N.X :=
  coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft

/-- For a central copairing, `m ⊗ n ↦ ∑ m b' ⊗ b'' n` identifies the two actions of `A` in
the middle: `∑ (m a) b' ⊗ b'' n = ∑ m b' ⊗ b'' (a n)`. -/
theorem actRight_whiskerRight_splitAux
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) (M N : BimodCatB A) :
    M.actRight ▷ N.X ≫ splitAux b M N =
      (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ splitAux b M N := by
  calc M.actRight ▷ N.X ≫ splitAux b M N
      = (M.actRight ≫ coactRight b M) ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        simp only [splitAux]
        monoidal
    _ = (coactRight b M ▷ A.X ≫ (α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]) ▷ N.X ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        rw [actRight_coactRight b hc]
    _ = (coactRight b M ▷ A.X) ▷ N.X ≫ (α_ M.X A.X A.X).hom ▷ N.X ≫
          (α_ M.X (A.X ⊗ A.X) N.X).hom ≫ M.X ◁ (μ[A.X] ▷ N.X ≫ N.actLeft) := by
        monoidal
    _ = (coactRight b M ▷ A.X) ▷ N.X ≫ (α_ M.X A.X A.X).hom ▷ N.X ≫
          (α_ M.X (A.X ⊗ A.X) N.X).hom ≫
          M.X ◁ ((α_ A.X A.X N.X).hom ≫ A.X ◁ N.actLeft ≫ N.actLeft) := by
        rw [BimodCatB.left_assoc]
    _ = (α_ M.X A.X N.X).hom ≫ (coactRight b M ▷ (A.X ⊗ N.X) ≫ (M.X ⊗ A.X) ◁ N.actLeft) ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        monoidal
    _ = (α_ M.X A.X N.X).hom ≫ (M.X ◁ N.actLeft ≫ coactRight b M ▷ N.X) ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        rw [whisker_exchange]
    _ = (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ splitAux b M N := by
        simp only [splitAux, Category.assoc]

/-- The endomorphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` is natural in the first bimodule. -/
theorem splitAux_whiskerRight {M M' : BimodCatB A} (f : M ⟶ M') (N : BimodCatB A) :
    splitAux b M N ≫ f.hom ▷ N.X = f.hom ▷ N.X ≫ splitAux b M' N := by
  calc splitAux b M N ≫ f.hom ▷ N.X
      = coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫ (M.X ◁ N.actLeft ≫ f.hom ▷ N.X) := by
        simp only [splitAux, Category.assoc]
    _ = coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫
          (f.hom ▷ (A.X ⊗ N.X) ≫ M'.X ◁ N.actLeft) := by
        rw [whisker_exchange]
    _ = (coactRight b M ≫ f.hom ▷ A.X) ▷ N.X ≫ (α_ M'.X A.X N.X).hom ≫ M'.X ◁ N.actLeft := by
        monoidal
    _ = (f.hom ≫ coactRight b M') ▷ N.X ≫ (α_ M'.X A.X N.X).hom ≫ M'.X ◁ N.actLeft := by
        rw [coactRight_naturality]
    _ = f.hom ▷ N.X ≫ splitAux b M' N := by
        simp only [splitAux, comp_whiskerRight, Category.assoc]

/-- The endomorphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` is natural in the second bimodule. -/
theorem splitAux_whiskerLeft (M : BimodCatB A) {N N' : BimodCatB A} (g : N ⟶ N') :
    splitAux b M N ≫ M.X ◁ g.hom = M.X ◁ g.hom ≫ splitAux b M N' := by
  calc splitAux b M N ≫ M.X ◁ g.hom
      = coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫ M.X ◁ (N.actLeft ≫ g.hom) := by
        simp only [splitAux]
        monoidal
    _ = coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫ M.X ◁ (A.X ◁ g.hom ≫ N'.actLeft) := by
        rw [BimodCatB.left_act_hom]
    _ = (coactRight b M ▷ N.X ≫ (M.X ⊗ A.X) ◁ g.hom) ≫ (α_ M.X A.X N'.X).hom ≫
          M.X ◁ N'.actLeft := by
        monoidal
    _ = (M.X ◁ g.hom ≫ coactRight b M ▷ N'.X) ≫ (α_ M.X A.X N'.X).hom ≫
          M.X ◁ N'.actLeft := by
        rw [whisker_exchange]
    _ = M.X ◁ g.hom ≫ splitAux b M N' := by
        simp only [splitAux, Category.assoc]

/-- For a central copairing and a counit `ε` with `∑ b' ε(b'') = 1`:
`∑ m b' ε(b'' a) = m a`. -/
theorem coactRight_whiskerRight_mul_counit
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) {ε : A.X ⟶ 𝟙_ C}
    (ha : b ≫ A.X ◁ ε = η[A.X] ≫ (ρ_ A.X).inv) (M : BimodCatB A) :
    (coactRight b M ▷ A.X ≫ (α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]) ≫ M.X ◁ ε =
      M.actRight ≫ (ρ_ M.X).inv := by
  rw [← actRight_coactRight b hc, Category.assoc, coactRight_whiskerLeft_counit b ha]

/-- For a central copairing and a counit `ε` with `∑ ε(b') b'' = 1`:
`∑ ε(a b') b'' m = a m`. -/
theorem regular_coactRight_whiskerRight_act_counit
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) {ε : A.X ⟶ 𝟙_ C}
    (hb : b ≫ ε ▷ A.X = η[A.X] ≫ (λ_ A.X).inv) (M : BimodCatB A) :
    (((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ▷ M.X ≫
      (α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft) ≫ ε ▷ M.X = M.actLeft ≫ (λ_ M.X).inv := by
  calc (((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ▷ M.X ≫
        (α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft) ≫ ε ▷ M.X
      = ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ▷ M.X ≫
          (α_ A.X A.X M.X).hom ≫ (A.X ◁ M.actLeft ≫ ε ▷ M.X) := by
        rw [hc]
        simp only [Category.assoc]
    _ = ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ▷ M.X ≫
          (α_ A.X A.X M.X).hom ≫ (ε ▷ (A.X ⊗ M.X) ≫ 𝟙_ C ◁ M.actLeft) := by
        rw [whisker_exchange]
    _ = ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
          (A.X ◁ μ[A.X] ≫ ε ▷ A.X)) ▷ M.X ≫ (α_ (𝟙_ C) A.X M.X).hom ≫
          𝟙_ C ◁ M.actLeft := by
        monoidal
    _ = ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
          (ε ▷ (A.X ⊗ A.X) ≫ 𝟙_ C ◁ μ[A.X])) ▷ M.X ≫ (α_ (𝟙_ C) A.X M.X).hom ≫
          𝟙_ C ◁ M.actLeft := by
        rw [whisker_exchange]
    _ = ((λ_ A.X).inv ≫ (b ≫ ε ▷ A.X) ▷ A.X ≫ (α_ (𝟙_ C) A.X A.X).hom ≫
          𝟙_ C ◁ μ[A.X]) ▷ M.X ≫ (α_ (𝟙_ C) A.X M.X).hom ≫ 𝟙_ C ◁ M.actLeft := by
        monoidal
    _ = ((λ_ A.X).inv ≫ (η[A.X] ≫ (λ_ A.X).inv) ▷ A.X ≫ (α_ (𝟙_ C) A.X A.X).hom ≫
          𝟙_ C ◁ μ[A.X]) ▷ M.X ≫ (α_ (𝟙_ C) A.X M.X).hom ≫ 𝟙_ C ◁ M.actLeft := by
        rw [hb]
    _ = (((λ_ A.X).inv ≫ η[A.X] ▷ A.X ≫ μ[A.X]) ▷ M.X ≫ M.actLeft) ≫ (λ_ M.X).inv := by
        monoidal
    _ = M.actLeft ≫ (λ_ M.X).inv := by
        rw [MonObj.one_mul, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The inverse of the right unitor of bimodules inserts the unit of the algebra. -/
theorem rightUnitor_inv_hom (M : BimodCatB A) :
    (ρ_ M).inv.hom = (ρ_ M.X).inv ≫ M.X ◁ η[A.X] ≫ πUnitRight M := by
  have h2 : (ρ_ M).hom.hom ≫ (ρ_ M).inv.hom = 𝟙 _ := congrArg Bimod.Hom.hom (ρ_ M).hom_inv_id
  calc (ρ_ M).inv.hom
      = ((ρ_ M.X).inv ≫ M.X ◁ η[A.X] ≫ M.actRight) ≫ (ρ_ M).inv.hom := by
        rw [BimodCatB.actRight_one, Iso.inv_hom_id, Category.id_comp]
    _ = (ρ_ M.X).inv ≫ M.X ◁ η[A.X] ≫ πUnitRight M ≫ (ρ_ M).hom.hom ≫ (ρ_ M).inv.hom := by
        rw [← πUnitRight_rightUnitor]
        simp only [Category.assoc]
    _ = (ρ_ M.X).inv ≫ M.X ◁ η[A.X] ≫ πUnitRight M := by
        rw [h2, Category.comp_id]

/-- The inverse of the left unitor of bimodules inserts the unit of the algebra. -/
theorem leftUnitor_inv_hom (M : BimodCatB A) :
    (λ_ M).inv.hom = (λ_ M.X).inv ≫ η[A.X] ▷ M.X ≫ πUnitLeft M := by
  have h2 : (λ_ M).hom.hom ≫ (λ_ M).inv.hom = 𝟙 _ := congrArg Bimod.Hom.hom (λ_ M).hom_inv_id
  calc (λ_ M).inv.hom
      = ((λ_ M.X).inv ≫ η[A.X] ▷ M.X ≫ M.actLeft) ≫ (λ_ M).inv.hom := by
        rw [BimodCatB.one_actLeft, Iso.inv_hom_id, Category.id_comp]
    _ = (λ_ M.X).inv ≫ η[A.X] ▷ M.X ≫ πUnitLeft M ≫ (λ_ M).hom.hom ≫ (λ_ M).inv.hom := by
        rw [← πUnitLeft_leftUnitor]
        simp only [Category.assoc]
    _ = (λ_ M.X).inv ≫ η[A.X] ▷ M.X ≫ πUnitLeft M := by
        rw [h2, Category.comp_id]

/-- On a tensor product over `A`, the morphism `x ↦ ∑ x b' ⊗ b''` is computed on the second
factor: `∑ (m ⊗_A n) b' ⊗ b'' = ∑ m ⊗_A n b' ⊗ b''`. -/
theorem π_coactRight (M N : BimodCatB A) :
    π M N ≫ coactRight b (M ⊗ N) =
      M.X ◁ coactRight b N ≫ (α_ M.X N.X A.X).inv ≫ π M N ▷ A.X := by
  calc π M N ≫ coactRight b (M ⊗ N)
      = (ρ_ (M.X ⊗ N.X)).inv ≫ (π M N ▷ 𝟙_ C ≫ (M ⊗ N : BimodCatB A).X ◁ b) ≫
          (α_ (M ⊗ N : BimodCatB A).X A.X A.X).inv ≫ (M ⊗ N : BimodCatB A).actRight ▷ A.X := by
        simp only [coactRight]
        monoidal
    _ = (ρ_ (M.X ⊗ N.X)).inv ≫ ((M.X ⊗ N.X) ◁ b ≫ π M N ▷ (A.X ⊗ A.X)) ≫
          (α_ (M ⊗ N : BimodCatB A).X A.X A.X).inv ≫ (M ⊗ N : BimodCatB A).actRight ▷ A.X := by
        rw [whisker_exchange]
    _ = (ρ_ (M.X ⊗ N.X)).inv ≫ (M.X ⊗ N.X) ◁ b ≫ (α_ (M.X ⊗ N.X) A.X A.X).inv ≫
          (π M N ▷ A.X ≫ (M ⊗ N : BimodCatB A).actRight) ▷ A.X := by
        monoidal
    _ = (ρ_ (M.X ⊗ N.X)).inv ≫ (M.X ⊗ N.X) ◁ b ≫ (α_ (M.X ⊗ N.X) A.X A.X).inv ≫
          ((α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ π M N) ▷ A.X := by
        rw [π_whiskerRight_actRight]
    _ = M.X ◁ coactRight b N ≫ (α_ M.X N.X A.X).inv ≫ π M N ▷ A.X := by
        simp only [coactRight]
        monoidal

/-- For a normalised copairing, `m ⊗ n ↦ ∑ m b' ⊗ b'' n` followed by the projection onto the
tensor product over `A` is the projection. -/
theorem splitAux_π (hd : b ≫ μ[A.X] = η[A.X]) (M N : BimodCatB A) :
    splitAux b M N ≫ π M N = π M N := by
  calc splitAux b M N ≫ π M N
      = coactRight b M ▷ N.X ≫ ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ π M N) := by
        simp only [splitAux, Category.assoc]
    _ = coactRight b M ▷ N.X ≫ M.actRight ▷ N.X ≫ π M N := by rw [← condition]
    _ = π M N := by
        rw [← comp_whiskerRight_assoc, coactRight_actRight b hd, id_whiskerRight,
          Category.id_comp]

/-- The endomorphisms `m ⊗ n ↦ ∑ m b' ⊗ b'' n` for `M`, `N` and for `M`, `N ⊗_A L` agree after
the projection onto `N ⊗_A L`. -/
theorem splitAux_whiskerRight_π (M N L : BimodCatB A) :
    splitAux b M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ π N L =
      (α_ M.X N.X L.X).hom ≫ M.X ◁ π N L ≫ splitAux b M (N ⊗ L) := by
  symm
  calc (α_ M.X N.X L.X).hom ≫ M.X ◁ π N L ≫ splitAux b M (N ⊗ L)
      = (α_ M.X N.X L.X).hom ≫ (M.X ◁ π N L ≫ coactRight b M ▷ (N ⊗ L : BimodCatB A).X) ≫
          (α_ M.X A.X (N ⊗ L : BimodCatB A).X).hom ≫ M.X ◁ (N ⊗ L : BimodCatB A).actLeft := by
        simp only [splitAux, Category.assoc]
    _ = (α_ M.X N.X L.X).hom ≫ (coactRight b M ▷ (N.X ⊗ L.X) ≫ (M.X ⊗ A.X) ◁ π N L) ≫
          (α_ M.X A.X (N ⊗ L : BimodCatB A).X).hom ≫ M.X ◁ (N ⊗ L : BimodCatB A).actLeft := by
        rw [whisker_exchange]
    _ = (coactRight b M ▷ N.X) ▷ L.X ≫ (α_ (M.X ⊗ A.X) N.X L.X).hom ≫
          (α_ M.X A.X (N.X ⊗ L.X)).hom ≫
          M.X ◁ (A.X ◁ π N L ≫ (N ⊗ L : BimodCatB A).actLeft) := by
        monoidal
    _ = (coactRight b M ▷ N.X) ▷ L.X ≫ (α_ (M.X ⊗ A.X) N.X L.X).hom ≫
          (α_ M.X A.X (N.X ⊗ L.X)).hom ≫
          M.X ◁ ((α_ A.X N.X L.X).inv ≫ N.actLeft ▷ L.X ≫ π N L) := by
        rw [whiskerLeft_π_actLeft]
    _ = splitAux b M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ π N L := by
        simp only [splitAux]
        monoidal

/-- The endomorphisms `m ⊗ n ↦ ∑ m b' ⊗ b'' n` for `N`, `L` and for `M ⊗_A N`, `L` agree after
the projection onto `M ⊗_A N`. -/
theorem whiskerLeft_splitAux_π (M N L : BimodCatB A) :
    M.X ◁ splitAux b N L ≫ (α_ M.X N.X L.X).inv ≫ π M N ▷ L.X =
      (α_ M.X N.X L.X).inv ≫ π M N ▷ L.X ≫ splitAux b (M ⊗ N) L := by
  symm
  calc (α_ M.X N.X L.X).inv ≫ π M N ▷ L.X ≫ splitAux b (M ⊗ N) L
      = (α_ M.X N.X L.X).inv ≫ (π M N ≫ coactRight b (M ⊗ N)) ▷ L.X ≫
          (α_ (M ⊗ N : BimodCatB A).X A.X L.X).hom ≫ (M ⊗ N : BimodCatB A).X ◁ L.actLeft := by
        simp only [splitAux]
        monoidal
    _ = (α_ M.X N.X L.X).inv ≫
          (M.X ◁ coactRight b N ≫ (α_ M.X N.X A.X).inv ≫ π M N ▷ A.X) ▷ L.X ≫
          (α_ (M ⊗ N : BimodCatB A).X A.X L.X).hom ≫ (M ⊗ N : BimodCatB A).X ◁ L.actLeft := by
        rw [π_coactRight]
    _ = ((α_ M.X N.X L.X).inv ≫ (M.X ◁ coactRight b N) ▷ L.X ≫ (α_ M.X N.X A.X).inv ▷ L.X ≫
          (α_ (M.X ⊗ N.X) A.X L.X).hom) ≫
          (π M N ▷ (A.X ⊗ L.X) ≫ (M ⊗ N : BimodCatB A).X ◁ L.actLeft) := by
        monoidal
    _ = ((α_ M.X N.X L.X).inv ≫ (M.X ◁ coactRight b N) ▷ L.X ≫ (α_ M.X N.X A.X).inv ▷ L.X ≫
          (α_ (M.X ⊗ N.X) A.X L.X).hom) ≫
          ((M.X ⊗ N.X) ◁ L.actLeft ≫ π M N ▷ L.X) := by
        rw [whisker_exchange]
    _ = M.X ◁ splitAux b N L ≫ (α_ M.X N.X L.X).inv ≫ π M N ▷ L.X := by
        simp only [splitAux]
        monoidal

section Splitting

variable (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
  (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)

/-- The section `m ⊗_A n ↦ ∑ m b' ⊗ b'' n` of the projection of `M.X ⊗ N.X` onto the tensor
product over `A`, for a central copairing `b = ∑ b' ⊗ b''` of the algebra `A`. -/
noncomputable def splitting (M N : BimodCatB A) : (M ⊗ N : BimodCatB A).X ⟶ M.X ⊗ N.X :=
  desc M N (splitAux b M N) (actRight_whiskerRight_splitAux b hc M N)

/-- The projection followed by the section is `m ⊗ n ↦ ∑ m b' ⊗ b'' n`. -/
@[reassoc (attr := simp)]
theorem π_splitting (M N : BimodCatB A) : π M N ≫ splitting b hc M N = splitAux b M N :=
  π_desc M N _ _

/-- For a central and normalised copairing, `BimodCatB.splitting` is a section of the
projection onto the tensor product over `A`. -/
@[reassoc]
theorem splitting_π (hd : b ≫ μ[A.X] = η[A.X]) (M N : BimodCatB A) :
    splitting b hc M N ≫ π M N = 𝟙 (M ⊗ N : BimodCatB A).X := by
  rw [← cancel_epi (π M N), π_splitting_assoc, splitAux_π b hd, Category.comp_id]

/-- The section of the projection is natural in the first bimodule. -/
theorem splitting_whiskerRight {M M' : BimodCatB A} (f : M ⟶ M') (N : BimodCatB A) :
    splitting b hc M N ≫ f.hom ▷ N.X = (f ▷ N).hom ≫ splitting b hc M' N := by
  rw [← cancel_epi (π M N), π_splitting_assoc, π_whiskerRight_assoc, π_splitting,
    splitAux_whiskerRight]

/-- The section of the projection is natural in the second bimodule. -/
theorem splitting_whiskerLeft (M : BimodCatB A) {N N' : BimodCatB A} (g : N ⟶ N') :
    splitting b hc M N ≫ M.X ◁ g.hom = (M ◁ g).hom ≫ splitting b hc M N' := by
  rw [← cancel_epi (π M N), π_splitting_assoc, π_whiskerLeft_assoc, π_splitting,
    splitAux_whiskerLeft]

/-- The section of the projection and the associator of bimodules: on
`(M ⊗_A N).X ⊗ L.X`, splitting `M ⊗_A (N ⊗_A L)` is splitting `M ⊗_A N` and projecting onto
`N ⊗_A L`. -/
@[reassoc]
theorem π_associator_hom_splitting (M N L : BimodCatB A) :
    π (M ⊗ N) L ≫ (α_ M N L).hom.hom ≫ splitting b hc M (N ⊗ L) =
      splitting b hc M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ π N L := by
  rw [← cancel_epi (π M N ▷ L.X), ← comp_whiskerRight_assoc, π_splitting,
    splitAux_whiskerRight_π, π_π_associator_assoc, π_splitting]

/-- The section of the projection and the inverse associator of bimodules: on
`M.X ⊗ (N ⊗_A L).X`, splitting `(M ⊗_A N) ⊗_A L` is splitting `N ⊗_A L` and projecting onto
`M ⊗_A N`. -/
@[reassoc]
theorem π_associator_inv_splitting (M N L : BimodCatB A) :
    π M (N ⊗ L) ≫ (α_ M N L).inv.hom ≫ splitting b hc (M ⊗ N) L =
      M.X ◁ splitting b hc N L ≫ (α_ M.X N.X L.X).inv ≫ π M N ▷ L.X := by
  rw [← cancel_epi (M.X ◁ π N L), ← whiskerLeft_comp_assoc, π_splitting,
    whiskerLeft_splitAux_π, π_π_associator_inv_assoc, π_splitting]

/-- For a counit `ε` with `∑ b' ε(b'') = 1` and a morphism of bimodules `f : N ⟶ A`, with
underlying morphism `e`: applying `e ≫ ε` to the second factor of the section of `M ⊗_A N` is
`m ⊗_A n ↦ m f(n)`. -/
theorem splitting_whiskerLeft_counit {ε : A.X ⟶ 𝟙_ C}
    (ha : b ≫ A.X ◁ ε = η[A.X] ≫ (ρ_ A.X).inv) (M : BimodCatB A) {N : BimodCatB A}
    (f : N ⟶ 𝟙_ (BimodCatB A)) (e : N.X ⟶ A.X) (he : e = f.hom) :
    splitting b hc M N ≫ M.X ◁ (e ≫ ε) = (M ◁ f).hom ≫ (ρ_ M).hom.hom ≫ (ρ_ M.X).inv := by
  have h1 : splitAux b M N ≫ M.X ◁ e =
      M.X ◁ e ≫ coactRight b M ▷ A.X ≫ (α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X] := by
    subst he
    exact splitAux_whiskerLeft b M f
  have h2 : π M N ≫ (M ◁ f).hom = M.X ◁ e ≫ πUnitRight M := by
    subst he
    exact π_whiskerLeft M f
  rw [← cancel_epi (π M N), π_splitting_assoc, whiskerLeft_comp, reassoc_of% h1,
    reassoc_of% h2, πUnitRight_rightUnitor_assoc,
    ← coactRight_whiskerRight_mul_counit b hc ha]
  simp only [Category.assoc]

/-- For a counit `ε` with `∑ ε(b') b'' = 1` and a morphism of bimodules `f : N ⟶ A`, with
underlying morphism `e`: applying `e ≫ ε` to the first factor of the section of `N ⊗_A M` is
`n ⊗_A m ↦ f(n) m`. -/
theorem splitting_whiskerRight_counit {ε : A.X ⟶ 𝟙_ C}
    (hb : b ≫ ε ▷ A.X = η[A.X] ≫ (λ_ A.X).inv) {N : BimodCatB A}
    (f : N ⟶ 𝟙_ (BimodCatB A)) (e : N.X ⟶ A.X) (he : e = f.hom) (M : BimodCatB A) :
    splitting b hc N M ≫ (e ≫ ε) ▷ M.X = (f ▷ M).hom ≫ (λ_ M).hom.hom ≫ (λ_ M.X).inv := by
  have h1 : splitAux b N M ≫ e ▷ M.X =
      e ▷ M.X ≫ ((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ▷ M.X ≫
        (α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft := by
    subst he
    exact splitAux_whiskerRight b f M
  have h2 : π N M ≫ (f ▷ M).hom = e ▷ M.X ≫ πUnitLeft M := by
    subst he
    exact π_whiskerRight f M
  rw [← cancel_epi (π N M), π_splitting_assoc, comp_whiskerRight, reassoc_of% h1,
    reassoc_of% h2, πUnitLeft_leftUnitor_assoc,
    ← regular_coactRight_whiskerRight_act_counit b hc hb]
  simp only [Category.assoc]

end Splitting

end BimodCatB

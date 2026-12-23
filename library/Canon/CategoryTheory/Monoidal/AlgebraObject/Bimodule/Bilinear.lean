import Mathlib.CategoryTheory.Monoidal.Bimod

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

namespace Bimod

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {A B D : Mon 𝒞}

/-- Let `A`, `B`, `D` be algebra objects of a monoidal category (the source's `A`, `B`, `C`),
`M` an `A`-`B`-bimodule, `N` a `B`-`D`-bimodule and `X` an `A`-`D`-bimodule. A bilinear map from
`M ⊗ N` to `X` is a map `F : M ⊗ N → X` such that three squares commute: the left square,
`m_{A,X} ∘ (id_A ⊗ F) = F ∘ (m_{A,M} ⊗ id_N)` on `A ⊗ M ⊗ N`; the middle square,
`F ∘ (m_{B,M} ⊗ id_N) = F ∘ (id_M ⊗ m_{B,N})` on `M ⊗ B ⊗ N`; the right square,
`m_{D,X} ∘ (F ⊗ id_D) = F ∘ (id_M ⊗ m_{D,N})` on `M ⊗ N ⊗ D`. Here `m_{A,M}` is the left action
of `A` on `M`, and so on. Associators are inserted where the bracketing changes.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.
Catalogue: ht-def-bilinear-map-2. -/
structure IsBilinearMap (M : Bimod A B) (N : Bimod B D) (X : Bimod A D)
    (F : M.X ⊗ N.X ⟶ X.X) : Prop where
  /-- The left square: `m_{A,X} ∘ (id_A ⊗ F) = F ∘ (m_{A,M} ⊗ id_N)`. -/
  left : A.X ◁ F ≫ X.actLeft = (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ F
  /-- The middle square: `F ∘ (m_{B,M} ⊗ id_N) = F ∘ (id_M ⊗ m_{B,N})`. -/
  middle : M.actRight ▷ N.X ≫ F = (α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft ≫ F
  /-- The right square: `m_{D,X} ∘ (F ⊗ id_D) = F ∘ (id_M ⊗ m_{D,N})`. -/
  right : F ▷ D.X ≫ X.actRight = (α_ M.X N.X D.X).hom ≫ M.X ◁ N.actRight ≫ F

namespace IsBilinearMap

variable {M : Bimod A B} {N : Bimod B D} {X Y : Bimod A D} {F : M.X ⊗ N.X ⟶ X.X}

/-- A bilinear map `M ⊗ N → X` followed by a map of bimodules `X → Y` is a bilinear map
`M ⊗ N → Y`.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.

Catalogue: ht-def-bilinear-map-2. -/
theorem comp_hom (hF : IsBilinearMap M N X F) (g : X ⟶ Y) :
    IsBilinearMap M N Y (F ≫ g.hom) where
  left := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← Hom.left_act_hom, reassoc_of% hF.left]
  middle := by rw [reassoc_of% hF.middle]
  right := by
    rw [MonoidalCategory.comp_whiskerRight_assoc, ← Hom.right_act_hom, reassoc_of% hF.right]

end IsBilinearMap

/-- The left action `A ⊗ M → M` of an `A`-`B`-bimodule is a bilinear map from `A ⊗ M`, with `A`
the regular `A`-`A`-bimodule, to `M`: the three squares are the associativity of the left
action and its commutation with the right action.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.

Catalogue: ht-def-bilinear-map-2. -/
theorem isBilinearMap_actLeft (M : Bimod A B) :
    IsBilinearMap (regular A) M M M.actLeft where
  left := by
    change A.X ◁ M.actLeft ≫ M.actLeft = (α_ A.X A.X M.X).inv ≫ μ ▷ M.X ≫ M.actLeft
    rw [M.left_assoc, Iso.inv_hom_id_assoc]
  middle := M.left_assoc
  right := M.middle_assoc

/-- The right action `M ⊗ B → M` of an `A`-`B`-bimodule is a bilinear map from `M ⊗ B`, with `B`
the regular `B`-`B`-bimodule, to `M`: the three squares are the commutation of the right action
with the left action and the associativity of the right action.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.

Catalogue: ht-def-bilinear-map-2. -/
theorem isBilinearMap_actRight (M : Bimod A B) :
    IsBilinearMap M (regular B) M M.actRight where
  left := by
    change A.X ◁ M.actRight ≫ M.actLeft = (α_ A.X M.X B.X).inv ≫ M.actLeft ▷ B.X ≫ M.actRight
    rw [M.middle_assoc, Iso.inv_hom_id_assoc]
  middle := by
    change M.actRight ▷ B.X ≫ M.actRight = (α_ M.X B.X B.X).hom ≫ M.X ◁ μ ≫ M.actRight
    rw [M.right_assoc, Iso.hom_inv_id_assoc]
  right := by
    change M.actRight ▷ B.X ≫ M.actRight = (α_ M.X B.X B.X).hom ≫ M.X ◁ μ ≫ M.actRight
    rw [M.right_assoc, Iso.hom_inv_id_assoc]

/-- The multiplication `A ⊗ A → A` of an algebra object is a bilinear map of regular
`A`-`A`-bimodules.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf pp. 556–557.

Catalogue: ht-def-bilinear-map-2. -/
theorem isBilinearMap_mul (A : Mon 𝒞) :
    IsBilinearMap (regular A) (regular A) (regular A) μ[A.X] :=
  isBilinearMap_actLeft (regular A)

section TensorBimod

variable [HasCoequalizers 𝒞]
variable [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable (M : Bimod A B) (N : Bimod B D)

/-- The quotient map `M ⊗ N → M ⊗_B N` onto the relative tensor product (Mathlib's
`tensorBimod`, the coequalizer of `M ⊗ B ⊗ N ⇉ M ⊗ N`) is a bilinear map.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf p. 557.

Catalogue: ht-def-bilinear-map-2. -/
theorem isBilinearMap_π :
    IsBilinearMap M N (M.tensorBimod N)
      (coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ (M.X ◁ N.actLeft))) where
  left := TensorBimod.whiskerLeft_π_actLeft M N
  middle := (coequalizer.condition _ _).trans (Category.assoc _ _ _)
  right := TensorBimod.π_tensor_id_actRight M N

variable {M N}

/-- The map of bimodules `M ⊗_B N → X` induced by a bilinear map `F : M ⊗ N → X`: the map out
of the coequalizer that `F` determines, since `F` equalizes `M ⊗ B ⊗ N ⇉ M ⊗ N`.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf p. 557.

Catalogue: ht-def-bilinear-map-2. -/
noncomputable def descOfBilinear {X : Bimod A D} {F : M.X ⊗ N.X ⟶ X.X}
    (hF : IsBilinearMap M N X F) : M.tensorBimod N ⟶ X where
  hom := coequalizer.desc F (by rw [hF.middle, Category.assoc])
  left_act_hom := by
    have hF' : M.actRight ▷ N.X ≫ F = ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft) ≫ F := by
      rw [hF.middle, Category.assoc]
    refine (cancel_epi ((tensorLeft A.X).map (coequalizer.π _ _))).1 ?_
    have h1 := eq_whisker (TensorBimod.whiskerLeft_π_actLeft M N) (coequalizer.desc F hF')
    have h2 : A.X ◁ coequalizer.π _ _ ≫ A.X ◁ coequalizer.desc F hF' ≫ X.actLeft =
        A.X ◁ F ≫ X.actLeft := by
      rw [← whiskerLeft_comp_assoc, coequalizer.π_desc]
    have h3 : ((α_ _ _ _).inv ≫ M.actLeft ▷ N.X ≫ coequalizer.π _ _) ≫
        coequalizer.desc F hF' = (α_ _ _ _).inv ≫ M.actLeft ▷ N.X ≫ F := by
      simp only [Category.assoc, coequalizer.π_desc]
    exact (Category.assoc _ _ _).symm.trans (h1.trans (h3.trans (hF.left.symm.trans h2.symm)))
  right_act_hom := by
    have hF' : M.actRight ▷ N.X ≫ F = ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft) ≫ F := by
      rw [hF.middle, Category.assoc]
    refine (cancel_epi ((tensorRight D.X).map (coequalizer.π _ _))).1 ?_
    have h1 := eq_whisker (TensorBimod.π_tensor_id_actRight M N) (coequalizer.desc F hF')
    have h2 : coequalizer.π _ _ ▷ D.X ≫ coequalizer.desc F hF' ▷ D.X ≫ X.actRight =
        F ▷ D.X ≫ X.actRight := by
      rw [← comp_whiskerRight_assoc, coequalizer.π_desc]
    have h3 : ((α_ _ _ _).hom ≫ M.X ◁ N.actRight ≫ coequalizer.π _ _) ≫
        coequalizer.desc F hF' = (α_ _ _ _).hom ≫ M.X ◁ N.actRight ≫ F := by
      simp only [Category.assoc, coequalizer.π_desc]
    exact (Category.assoc _ _ _).symm.trans (h1.trans (h3.trans (hF.right.symm.trans h2.symm)))

/-- The induced map `M ⊗_B N → X` composed with the quotient map `M ⊗ N → M ⊗_B N` is the
bilinear map that it was induced by.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf p. 557.

Catalogue: ht-def-bilinear-map-2. -/
theorem π_descOfBilinear {X : Bimod A D} {F : M.X ⊗ N.X ⟶ X.X} (hF : IsBilinearMap M N X F) :
    coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ (M.X ◁ N.actLeft)) ≫
      (descOfBilinear hF).hom = F :=
  coequalizer.π_desc _ _

variable (M N)

/-- The 1-categorical universal property of the relative tensor product: maps of bimodules
`M ⊗_B N → X` correspond to bilinear maps `M ⊗ N → X`, by composition with the quotient map.
See more: Lurie, Higher Algebra, §4.4, unnumbered, pdf p. 557.

Catalogue: ht-def-bilinear-map-2. -/
noncomputable def tensorBimodHomEquiv (X : Bimod A D) :
    (M.tensorBimod N ⟶ X) ≃ {F : M.X ⊗ N.X ⟶ X.X // IsBilinearMap M N X F} where
  toFun g := ⟨_ ≫ g.hom, (isBilinearMap_π M N).comp_hom g⟩
  invFun F := descOfBilinear F.2
  left_inv g := by
    ext
    exact coequalizer.hom_ext (π_descOfBilinear _)
  right_inv F := Subtype.ext (π_descOfBilinear F.2)

end TensorBimod

end Bimod

import Canon.CategoryTheory.Monoidal.DeEquivariantization

/-!
# De-equivariantization: the link with the construction by free modules

The library builds a tensor product on the modules over the image `A` of the regular algebra by
transport from the idempotent completion of the category of free `A`-modules, and records what
it has built in the structure `CategoryTheory.CentralCommAlgebra.TargetData`.  This file proves
that a monoidal structure on the `A`-modules has the tensor product over `A` as its product
exactly when it carries such a structure, and draws the consequences that rest on the
separability of `A`: the maps from `M₁ ⊗ M₂` to the products over `A` are split epimorphisms,
the products have the universal property of a tensor product over `A`, which determines them
up to a unique isomorphism, and the associator is the one induced from `D`.  It also proves that
the unit isomorphism from `A ⊗_A M` to `M` is the action of `A` on `M`.
-/

universe v₁ u₁ u

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.BraidedCategory.CentralFunctor

/-- A map from `A ⊗ X` to a module `X` over an algebra `A` that is a map of `A`-modules, when
`A` acts on `A ⊗ X` through `A`, and whose restriction along the unit of `A` is the left unitor,
is the action of `A` on `X`. -/
theorem smul_eq_of_whiskerLeft_comp_smul {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    {A X : D} [MonObj A] [ModObj A X] (f : A ⊗ X ⟶ X) (hη : η[A] ▷ X ≫ f = (λ_ X).hom)
    (hf : A ◁ f ≫ ModObj.smul (M := A) (X := X) = (α_ A A X).inv ≫ μ[A] ▷ X ≫ f) :
    f = ModObj.smul (M := A) (X := X) :=
  calc f = A ◁ (λ_ X).inv ≫ (α_ A (𝟙_ D) X).inv ≫ (A ◁ η[A] ≫ μ[A]) ▷ X ≫ f := by
        rw [MonObj.mul_one, ← Category.assoc (α_ A (𝟙_ D) X).inv, triangle_assoc_comp_right,
          ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = A ◁ (λ_ X).inv ≫ A ◁ (η[A] ▷ X) ≫ A ◁ f ≫ ModObj.smul (M := A) (X := X) := by
        rw [hf, MonoidalCategory.comp_whiskerRight, Category.assoc,
          ← associator_inv_naturality_middle_assoc]
    _ = ModObj.smul (M := A) (X := X) := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Category.assoc, hη, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The algebra of the library's construction is the image of the regular algebra. -/
theorem reverse_algebra : (CentralFunctor.𝔸 T.reverse).obj.1 = T.regularAlgebra :=
  rfl

variable {T}

/-- A lax monoidal structure and a unit isomorphism that exhibit the tensor product over the
regular algebra give the structure `TargetData` of the library's construction. -/
noncomputable def IsRelativeTensorData.targetData
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) : (CentralFunctor.𝔸 T.reverse).TargetData m where
  mu := fun M₁ M₂ => L.μ M₁ M₂
  eps := L.ε
  μ_natural_left := fun f P => L.μ_natural_left f P
  μ_natural_right := fun P f => L.μ_natural_right P f
  associativity := fun M₁ M₂ M₃ => L.associativity M₁ M₂ M₃
  left_unitality := fun M => L.left_unitality M
  right_unitality := fun M => L.right_unitality M
  unitIso := u
  one_unitIso := h.1
  condition := fun M₁ M₂ => (h.2 M₁ M₂).1.choose
  isColimit := fun M₁ M₂ => (h.2 M₁ M₂).1.choose_spec.some
  smul_μ := fun M₁ M₂ => (h.2 M₁ M₂).2

variable (T)

/-- A monoidal structure on the modules over the image of the regular algebra has the tensor
product over that algebra as its product exactly when it carries the structure `TargetData` of
the library's construction. -/
theorem isRelativeTensor_iff_nonempty_targetData
    (m : MonoidalCategory (Mod D T.regularAlgebra)) :
    T.IsRelativeTensor m ↔ Nonempty ((CentralFunctor.𝔸 T.reverse).TargetData m) :=
  ⟨fun ⟨_, _, h⟩ => ⟨h.targetData⟩, fun ⟨t⟩ =>
    ⟨t.laxMonoidal, t.unitIso, t.one_unitIso, fun M₁ M₂ =>
      ⟨⟨t.condition M₁ M₂, ⟨t.isColimit M₁ M₂⟩⟩, t.smul_μ M₁ M₂⟩⟩⟩

variable {T}

/-- The unit isomorphism of a structure whose product is the product over the regular algebra is
the action: the map from `A ⊗ M` to the product of `A` and `M`, followed by the isomorphism from
`A` to the unit object and the left unitor, is the action of `A` on `M`. -/
theorem IsRelativeTensorData.μ_regular_comp_leftUnitor
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) (M : Mod D T.regularAlgebra) :
    Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        (Mod.regular T.regularAlgebra) M ≫ (u.hom ▷ M ≫ (λ_ M).hom).hom =
      ModObj.smul (M := T.regularAlgebra) (X := M.X) := by
  have hnat : Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        (Mod.regular T.regularAlgebra) M ≫ (u.hom ▷ M).hom =
      u.hom.hom ▷ M.X ≫ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        (𝟙_ (Mod D T.regularAlgebra)) M :=
    (Functor.LaxMonoidal.μ_natural_left (Mod.forget (D := D) T.regularAlgebra) u.hom M).symm
  have h1 : (λ_ M.X).hom =
      Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra) ▷ M.X ≫
        Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
          (𝟙_ (Mod D T.regularAlgebra)) M ≫ (λ_ M).hom.hom :=
    Functor.LaxMonoidal.left_unitality (Mod.forget (D := D) T.regularAlgebra) M
  have h2 : T.regularAlgebra ◁ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        (Mod.regular T.regularAlgebra) M ≫
        ModObj.smul (M := T.regularAlgebra) (X := (Mod.regular T.regularAlgebra ⊗ M).X) =
      (α_ T.regularAlgebra T.regularAlgebra M.X).inv ≫ μ[T.regularAlgebra] ▷ M.X ≫
        Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
          (Mod.regular T.regularAlgebra) M :=
    (h.2 (Mod.regular T.regularAlgebra) M).2
  have h3 : ModObj.smul (M := T.regularAlgebra) (X := (Mod.regular T.regularAlgebra ⊗ M).X) ≫
        (u.hom ▷ M ≫ (λ_ M).hom).hom =
      T.regularAlgebra ◁ (u.hom ▷ M ≫ (λ_ M).hom).hom ≫
        ModObj.smul (M := T.regularAlgebra) (X := M.X) :=
    IsModHom.smul_hom
  refine smul_eq_of_whiskerLeft_comp_smul (A := T.regularAlgebra) (X := M.X) _ ?_ ?_
  · refine Eq.trans ?_ h1.symm
    refine Eq.trans ?_ (congrArg (fun x => x ▷ M.X ≫
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        (𝟙_ (Mod D T.regularAlgebra)) M ≫ (λ_ M).hom.hom) h.1)
    refine Eq.trans ?_ (congrArg (· ≫ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        (𝟙_ (Mod D T.regularAlgebra)) M ≫ (λ_ M).hom.hom)
      (MonoidalCategory.comp_whiskerRight η[T.regularAlgebra] u.hom.hom M.X).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (η[T.regularAlgebra] ▷ M.X ≫ ·) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (λ_ M).hom.hom) hnat)
  · refine Eq.trans (congrArg (· ≫ ModObj.smul (M := T.regularAlgebra) (X := M.X))
      (MonoidalCategory.whiskerLeft_comp _ _ _)) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (_ ≫ ·) h3.symm) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ (u.hom ▷ M ≫ (λ_ M).hom).hom) h2) ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The map from `M₁ ⊗ M₂` to the product of `M₁` and `M₂` over the regular algebra is a split
epimorphism: the pair of which it is a coequalizer has a split coequalizer, because the regular
algebra is separable and `D` is idempotent complete. -/
theorem IsRelativeTensorData.isSplitEpi_μ [IsIdempotentComplete D]
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) (M₁ M₂ : Mod D T.regularAlgebra) :
    IsSplitEpi (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂) := by
  obtain ⟨s, hs⟩ := Separable.sep_D T.reverse
  exact h.targetData.isSplitEpi_μ M₁ M₂ (T.reverse.hasSplitCoequalizer_pair_of_sep s hs M₁ M₂)

/-- The universal property of the product over the regular algebra: a map from `M₁ ⊗ M₂` to an
`A`-module `N` that takes the same value on the action of `A` on `M₁` from the right and on `M₂`
from the left, and is a map of `A`-modules when `A` acts through `M₁`, comes from exactly one
map of `A`-modules from the product of `M₁` and `M₂`. -/
theorem IsRelativeTensorData.existsUnique_hom [IsIdempotentComplete D]
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) (M₁ M₂ N : Mod D T.regularAlgebra)
    (f : M₁.X ⊗ M₂.X ⟶ N.X)
    (hf : (((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M₁.X).inv ≫
          ModObj.smul (M := T.regularAlgebra) (X := M₁.X)) ▷ M₂.X ≫ f =
        ((α_ M₁.X T.regularAlgebra M₂.X).hom ≫
          M₁.X ◁ ModObj.smul (M := T.regularAlgebra) (X := M₂.X)) ≫ f)
    (hA : T.regularAlgebra ◁ f ≫ ModObj.smul (M := T.regularAlgebra) (X := N.X) =
        (α_ T.regularAlgebra M₁.X M₂.X).inv ≫
          ModObj.smul (M := T.regularAlgebra) (X := M₁.X) ▷ M₂.X ≫ f) :
    ∃! g : M₁ ⊗ M₂ ⟶ N,
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ≫ g.hom = f := by
  have hs := h.isSplitEpi_μ M₁ M₂
  have hs' : IsSplitEpi (T.regularAlgebra ◁
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂) :=
    ⟨⟨⟨T.regularAlgebra ◁ section_ _, by
      rw [← MonoidalCategory.whiskerLeft_comp, IsSplitEpi.id, MonoidalCategory.whiskerLeft_id]⟩⟩⟩
  obtain ⟨w, ⟨c⟩⟩ := (h.2 M₁ M₂).1
  have hfac : Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ≫
      c.desc (Cofork.ofπ f hf) = f := c.fac (Cofork.ofπ f hf) WalkingParallelPair.one
  refine ⟨Mod.Hom.mk' (c.desc (Cofork.ofπ f hf)) ?_, hfac, fun g hg => Mod.hom_ext _ _ ?_⟩
  · refine (cancel_epi (T.regularAlgebra ◁
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂)).1 ?_
    have h1 : T.regularAlgebra ◁
          Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ≫
          ModObj.smul (M := T.regularAlgebra) (X := (M₁ ⊗ M₂).X) =
        (α_ T.regularAlgebra M₁.X M₂.X).inv ≫
          ModObj.smul (M := T.regularAlgebra) (X := M₁.X) ▷ M₂.X ≫
            Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ := (h.2 M₁ M₂).2
    change T.regularAlgebra ◁
          Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ≫
        ModObj.smul (M := T.regularAlgebra) (X := (M₁ ⊗ M₂).X) ≫ c.desc (Cofork.ofπ f hf) =
      T.regularAlgebra ◁ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ≫
        T.regularAlgebra ◁ c.desc (Cofork.ofπ f hf) ≫
          ModObj.smul (M := T.regularAlgebra) (X := N.X)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hfac]
    refine Eq.trans ?_ hA.symm
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    rw [h1]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfac)))
  · exact (cancel_epi (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂)).1
      (hg.trans hfac.symm)

/-- The product over the regular algebra, with its map from `M₁ ⊗ M₂`, is determined by the two
actions: an `A`-module `P` with a map `π` from `M₁ ⊗ M₂` that is a coequalizer of the two
actions, and a map of `A`-modules when `A` acts through `M₁`, is isomorphic to the product of
`M₁` and `M₂` by exactly one isomorphism of `A`-modules that carries the map from `M₁ ⊗ M₂` to
the product to `π`. -/
theorem IsRelativeTensorData.existsUnique_iso [IsIdempotentComplete D]
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) (M₁ M₂ P : Mod D T.regularAlgebra)
    (π : M₁.X ⊗ M₂.X ⟶ P.X)
    (w : (((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M₁.X).inv ≫
          ModObj.smul (M := T.regularAlgebra) (X := M₁.X)) ▷ M₂.X ≫ π =
        ((α_ M₁.X T.regularAlgebra M₂.X).hom ≫
          M₁.X ◁ ModObj.smul (M := T.regularAlgebra) (X := M₂.X)) ≫ π)
    (hπ : Nonempty (IsColimit (Cofork.ofπ π w)))
    (hA : T.regularAlgebra ◁ π ≫ ModObj.smul (M := T.regularAlgebra) (X := P.X) =
        (α_ T.regularAlgebra M₁.X M₂.X).inv ≫
          ModObj.smul (M := T.regularAlgebra) (X := M₁.X) ▷ M₂.X ≫ π) :
    ∃! e : M₁ ⊗ M₂ ≅ P,
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ≫ e.hom.hom = π := by
  obtain ⟨g, hg, hguniq⟩ := h.existsUnique_hom M₁ M₂ P π w hA
  obtain ⟨c⟩ := hπ
  have hμ : Epi (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂) :=
    @IsSplitEpi.epi _ _ _ _ _ (h.isSplitEpi_μ M₁ M₂)
  have hπ : Epi π := epi_of_isColimit_cofork c
  have hι : π ≫ c.desc (Cofork.ofπ
      (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂)
        (h.2 M₁ M₂).1.choose) =
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ :=
    c.fac _ WalkingParallelPair.one
  have h1 : g.hom ≫ c.desc (Cofork.ofπ
      (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂)
        (h.2 M₁ M₂).1.choose) = 𝟙 _ :=
    (cancel_epi (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂)).1
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hg).trans (hι.trans (Category.comp_id _).symm)))
  have h2 : c.desc (Cofork.ofπ
      (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂)
        (h.2 M₁ M₂).1.choose) ≫ g.hom = 𝟙 _ :=
    (cancel_epi π).1 ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.hom) hι).trans (hg.trans (Category.comp_id _).symm)))
  have hiso : IsIso g.hom := ⟨_, h1, h2⟩
  refine ⟨⟨g, Mod.Hom.mk' (inv g.hom) ?_, Mod.hom_ext _ _ (IsIso.hom_inv_id g.hom),
    Mod.hom_ext _ _ (IsIso.inv_hom_id g.hom)⟩, hg, fun e he => Iso.ext (hguniq e.hom he)⟩
  rw [IsIso.comp_inv_eq, Category.assoc, IsModHom.smul_hom]
  change _ = T.regularAlgebra ◁ inv g.hom ≫ T.regularAlgebra ◁ g.hom ≫ _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The associator of a structure whose product is the product over the regular algebra is the
only map of `A`-modules from `(M₁ ⊗ M₂) ⊗ M₃` to `M₁ ⊗ (M₂ ⊗ M₃)` that the maps from the tensor
products in `D` carry to the associator of `D`. -/
theorem IsRelativeTensorData.eq_associator_hom [IsIdempotentComplete D]
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) (M₁ M₂ M₃ : Mod D T.regularAlgebra)
    (g : (M₁ ⊗ M₂) ⊗ M₃ ⟶ M₁ ⊗ (M₂ ⊗ M₃))
    (hg : (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ▷ M₃.X ≫
          Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) (M₁ ⊗ M₂) M₃) ≫ g.hom =
        (α_ M₁.X M₂.X M₃.X).hom ≫
          M₁.X ◁ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₂ M₃ ≫
            Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ (M₂ ⊗ M₃)) :
    g = (α_ M₁ M₂ M₃).hom := by
  have e1 : IsSplitEpi
      (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ▷ M₃.X) :=
    have := h.isSplitEpi_μ M₁ M₂
    ⟨⟨⟨section_ _ ▷ M₃.X, by
      rw [← MonoidalCategory.comp_whiskerRight, IsSplitEpi.id, MonoidalCategory.id_whiskerRight]⟩⟩⟩
  have e2 : IsSplitEpi
      (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) (M₁ ⊗ M₂) M₃) :=
    h.isSplitEpi_μ (M₁ ⊗ M₂) M₃
  have e3 : Epi (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ▷ M₃.X ≫
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) (M₁ ⊗ M₂) M₃) :=
    epi_comp' (@IsSplitEpi.epi _ _ _ _ _ e1) (@IsSplitEpi.epi _ _ _ _ _ e2)
  refine Mod.hom_ext _ _ ((cancel_epi
    (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ ▷ M₃.X ≫
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) (M₁ ⊗ M₂) M₃)).1
    (hg.trans ?_))
  exact ((Category.assoc _ _ _).trans
    (Functor.LaxMonoidal.associativity (Mod.forget (D := D) T.regularAlgebra) M₁ M₂ M₃)).symm

/-- For the trivial group the two actions agree, so the map from `M₁ ⊗ M₂` to the product of
`M₁` and `M₂` over the regular algebra is an isomorphism. -/
theorem IsRelativeTensorData.isIso_μ_punit {k : Type u} [Field k]
    {T : CentralFunctor (Rep.FinDim k PUnit.{u + 1}) D}
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) (M₁ M₂ : Mod D T.regularAlgebra) :
    IsIso (Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂) :=
  Limits.isIso_colimit_cocone_parallelPair_of_eq (T.reverse.trivial_pair_eq M₁ M₂)
    (h.targetData.isColimit M₁ M₂)

end CategoryTheory.BraidedCategory.CentralFunctor

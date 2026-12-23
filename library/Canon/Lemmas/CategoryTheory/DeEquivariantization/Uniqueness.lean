import Canon.Lemmas.CategoryTheory.DeEquivariantization.Bridge

/-!
# De-equivariantization: the tensor product over the regular algebra is unique

Two monoidal structures on the modules over the image `A` of the regular algebra whose tensor
product is the tensor product over `A` (`IsRelativeTensor`) differ by the identity functor: it
is monoidal from one to the other, with structure maps compatible with the maps from the tensor
products of `D`.

The proof is a general fact about a functor `F` and a faithful lax monoidal functor `U` whose
structure maps are split epimorphisms (`Functor.exists_monoidal_of_laxMonoidal_comp`): `F` is
monoidal as soon as the lax structure of `F ⋙ U` factors through that of `U` by isomorphisms.
Here `F` is the identity, `U` forgets the action of `A`, and the isomorphisms come from the
universal property of the tensor product over `A`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]

open LaxMonoidal in
/-- A functor `F` is monoidal when, after a faithful lax monoidal functor `U` whose structure
maps are split epimorphisms, the lax structure of the composite `F ⋙ U` factors through that of
`U` by isomorphisms: there are isomorphisms `e X Y` from `F X ⊗ F Y` to `F (X ⊗ Y)` and `ε₀`
from the unit to `F 𝟙` such that the structure maps of `F ⋙ U` are those of `U` followed by
`U (e X Y)` and by `U ε₀`. They are then the structure maps of `F`. -/
theorem exists_monoidal_of_laxMonoidal_comp (F : C ⥤ C') (U : C' ⥤ D) [U.Faithful]
    [U.LaxMonoidal] [(F ⋙ U).LaxMonoidal]
    (hU : ∀ X Y : C', IsSplitEpi (μ U X Y))
    (e : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (he : ∀ X Y : C, μ U (F.obj X) (F.obj Y) ≫ U.map (e X Y).hom = μ (F ⋙ U) X Y)
    (ε₀ : 𝟙_ C' ≅ F.obj (𝟙_ C)) (hε : ε U ≫ U.map ε₀.hom = ε (F ⋙ U)) :
    ∃ _ : F.Monoidal, ε F = ε₀.hom ∧ ∀ X Y, μ F X Y = (e X Y).hom := by
  have hepi : ∀ X Y : C', Epi (μ U X Y) := fun X Y => @IsSplitEpi.epi _ _ _ _ _ (hU X Y)
  have hepi' : ∀ (X Y : C') (Z : D), Epi (μ U X Y ▷ Z) := fun X Y Z =>
    have := hU X Y
    @IsSplitEpi.epi _ _ _ _ _ ⟨⟨⟨section_ (μ U X Y) ▷ Z, by
      rw [← MonoidalCategory.comp_whiskerRight, IsSplitEpi.id,
        MonoidalCategory.id_whiskerRight]⟩⟩⟩
  refine ⟨CoreMonoidal.toMonoidal
    { εIso := ε₀
      μIso := e
      μIso_hom_natural_left := ?_
      μIso_hom_natural_right := ?_
      associativity := ?_
      left_unitality := ?_
      right_unitality := ?_ }, rfl, fun _ _ => rfl⟩
  · intro X Y f X'
    refine U.map_injective ((cancel_epi (μ U (F.obj X) (F.obj X'))).1 ?_)
    rw [U.map_comp, U.map_comp, ← μ_natural_left_assoc, he, reassoc_of% (he X X')]
    exact μ_natural_left (F ⋙ U) f X'
  · intro X Y X' f
    refine U.map_injective ((cancel_epi (μ U (F.obj X') (F.obj X))).1 ?_)
    rw [U.map_comp, U.map_comp, ← μ_natural_right_assoc, he, reassoc_of% (he X' X)]
    exact μ_natural_right (F ⋙ U) X' f
  · intro X Y Z
    have := hepi' (F.obj X) (F.obj Y) (U.obj (F.obj Z))
    have := hepi (F.obj X ⊗ F.obj Y) (F.obj Z)
    refine U.map_injective ((cancel_epi (μ U (F.obj X) (F.obj Y) ▷ U.obj (F.obj Z) ≫
      μ U (F.obj X ⊗ F.obj Y) (F.obj Z))).1 ?_)
    simp only [U.map_comp, Category.assoc]
    rw [← μ_natural_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, he,
      reassoc_of% (he (X ⊗ Y) Z), associativity_assoc, ← μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, he, he]
    exact associativity (F ⋙ U) X Y Z
  · intro X
    have hiso : IsIso (ε U ▷ U.obj (F.obj X) ≫ μ U (𝟙_ C') (F.obj X)) := by
      have h := left_unitality U (F.obj X)
      rw [← Category.assoc, ← IsIso.comp_inv_eq] at h
      rw [← h]
      infer_instance
    refine U.map_injective ((cancel_epi (ε U ▷ U.obj (F.obj X) ≫ μ U (𝟙_ C') (F.obj X))).1 ?_)
    simp only [U.map_comp, Category.assoc]
    rw [← left_unitality, ← μ_natural_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      hε, reassoc_of% (he (𝟙_ C) X)]
    exact left_unitality (F ⋙ U) X
  · intro X
    have hiso : IsIso (U.obj (F.obj X) ◁ ε U ≫ μ U (F.obj X) (𝟙_ C')) := by
      have h := right_unitality U (F.obj X)
      rw [← Category.assoc, ← IsIso.comp_inv_eq] at h
      rw [← h]
      infer_instance
    refine U.map_injective ((cancel_epi (U.obj (F.obj X) ◁ ε U ≫ μ U (F.obj X) (𝟙_ C'))).1 ?_)
    simp only [U.map_comp, Category.assoc]
    rw [← right_unitality, ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      hε, reassoc_of% (he X (𝟙_ C))]
    exact right_unitality (F ⋙ U) X

end CategoryTheory.Functor

open MonObj Limits

namespace CategoryTheory.BraidedCategory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {T : CentralFunctor (Rep.FinDim k G) D}

/-- Two monoidal structures on the `A`-modules whose product is the product over `A` agree up
to the identity functor: the identity functor from the first to the second is monoidal. -/
theorem IsRelativeTensor.nonempty_monoidal_id [IsIdempotentComplete D]
    {m m' : MonoidalCategory (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensor m) (h' : T.IsRelativeTensor m') :
    Nonempty (@Functor.Monoidal (Mod D T.regularAlgebra) _ m (Mod D T.regularAlgebra) _ m'
      (𝟭 (Mod D T.regularAlgebra))) := by
  obtain ⟨L, u, hd⟩ := h
  obtain ⟨L', u', hd'⟩ := h'
  have hfaith : (Mod.forget (D := D) T.regularAlgebra).Faithful :=
    ⟨fun h => Mod.hom_ext _ _ h⟩
  have key : ∀ X Y : Mod D T.regularAlgebra,
      ∃ e : @MonoidalCategoryStruct.tensorObj _ _ m'.toMonoidalCategoryStruct X Y ≅
          @MonoidalCategoryStruct.tensorObj _ _ m.toMonoidalCategoryStruct X Y,
        L'.μ X Y ≫ e.hom.hom = L.μ X Y := fun X Y => by
    obtain ⟨⟨w, hc⟩, lin⟩ := hd.2 X Y
    exact (hd'.existsUnique_iso X Y _ _ w hc lin).exists
  choose e he using key
  have h1 : η[T.regularAlgebra] ≫ u.hom.hom = L.ε := hd.1
  have h1' : η[T.regularAlgebra] ≫ u'.hom.hom = L'.ε := hd'.1
  have h2 : u'.hom.hom ≫ (u'.inv ≫ u.hom).hom = u.hom.hom := by
    rw [← Mod.comp_hom', Iso.hom_inv_id_assoc]
  obtain ⟨φ, -⟩ := @Functor.exists_monoidal_of_laxMonoidal_comp (Mod D T.regularAlgebra) _ m
    (Mod D T.regularAlgebra) _ m' D _ _ (𝟭 _) (Mod.forget (D := D) T.regularAlgebra) hfaith L' L
    (fun X Y => hd'.isSplitEpi_μ X Y) e he (u'.symm ≪≫ u)
    ((congrArg (· ≫ (u'.inv ≫ u.hom).hom) h1'.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (η[T.regularAlgebra] ≫ ·) h2).trans h1)))
  exact ⟨φ⟩

end CategoryTheory.BraidedCategory.CentralFunctor

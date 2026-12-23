import Canon.AlgebraicGeometry.Perfectoid.Diamond.Lisse

universe u v w u₂ v₂

open CategoryTheory Opposite Limits MonoidalCategory Topology

namespace AlgebraicGeometry.Perfectoid.PerfdData

namespace SheafTheory

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, MonoidalCategory (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X, Preadditive (D X)] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] (T : P.SheafTheory sm D) {X Y : Cᵒᵖ ⥤ Cat.{v, v}}

/-- `g_♮Λ ∈ D_lis(X, Λ)` for `g : V → X` from a set-valued source that is separated and
cohomologically smooth, whenever `g^*` has a left adjoint `g_♮`.
Catalogue: nt-def-the-lisse-tale-subcategory-dlis-x. -/
theorem lisse_leftAdjoint_obj_unit {V : Cᵒᵖ ⥤ Type v} (g : V ⋙ typeToCat ⟶ X)
    (hg : P.IsSeparatedSmooth sm (Functor.whiskerRight g Cat.objects))
    [(T.pullback g).IsRightAdjoint] : T.lisse X ((T.pullback g).leftAdjoint.obj (𝟙_ _)) :=
  fun _ _ hG => hG _ ⟨V, g, hg, inferInstance, rfl⟩

/-- `D_lis(X, Λ)` is closed under direct sums.
Catalogue: nt-def-the-lisse-tale-subcategory-dlis-x. -/
theorem lisse_isClosedUnderCoproducts (ι : Type v₂) :
    (T.lisse X).IsClosedUnderColimitsOfShape (Discrete ι) :=
  ⟨fun _ ⟨c⟩ Q hQ hG =>
    (hQ.isClosedUnderCoproducts ι).1 _
      ⟨⟨c.toColimitPresentation, fun j => c.prop_diag_obj j Q hQ hG⟩⟩⟩

/-- If no `g : V → X` from a set-valued source `V` is separated and cohomologically
smooth, `D_lis(X, Λ)` has only zero objects.
Catalogue: nt-def-the-lisse-tale-subcategory-dlis-x. -/
theorem isZero_of_lisse (h : ∀ (V : Cᵒᵖ ⥤ Type v) (g : V ⋙ typeToCat ⟶ X),
      ¬ P.IsSeparatedSmooth sm (Functor.whiskerRight g Cat.objects))
    {A : D X} (hA : T.lisse X A) : IsZero A := by
  refine hA (fun B => IsZero B)
    { exists_zero := ⟨_, isZero_zero (D X), isZero_zero (D X)⟩
      isStableUnderShiftBy := fun a => ⟨fun B hB => (shiftFunctor (D X) a).map_isZero hB⟩
      ext₂' := fun T' hT' h₁ h₃ => ObjectProperty.le_isoClosure _ _
        (Pretriangulated.Triangle.isZero₂_of_isZero₁₃ T' hT' h₁ h₃)
      of_iso := fun e hB => hB.of_iso e.symm
      isClosedUnderCoproducts := fun ι => ⟨fun B ⟨c⟩ => (IsZero.iff_id_eq_zero B).2
        (c.isColimit.hom_ext fun j => (c.prop_diag_obj j).eq_of_src _ _)⟩ } ?_
  rintro _ ⟨V, g, hg, -, -⟩
  exact absurd hg (h V g)

/-- `Hom(A, RHom_lis(B, C)) ≃ Hom(B ⊗ A, C)` for `A, B, C ∈ D_lis(X, Λ)`.
Catalogue: nt-con-internal-hom-and-pushforward-for-dlis. -/
theorem nonempty_lisseInternalHom_homEquiv [MonoidalClosed (D X)] [(T.lisse X).ι.IsLeftAdjoint]
    (A B C : T.LisseCategory X) :
    Nonempty ((A ⟶ T.lisseInternalHom B C) ≃ (B.obj ⊗ A.obj ⟶ C.obj)) :=
  ⟨((Adjunction.ofIsLeftAdjoint (T.lisse X).ι).homEquiv A _).symm.trans
    ((ihom.adjunction B.obj).homEquiv _ _).symm⟩

/-- `Hom(f^*A, B) ≃ Hom(A, Rf_{lis*}B)` for `A ∈ D_lis(X, Λ)`, `B ∈ D_lis(Y, Λ)`.
Catalogue: nt-con-internal-hom-and-pushforward-for-dlis. -/
theorem nonempty_lissePushforward_homEquiv (f : Y ⟶ X) [(T.lisse X).ι.IsLeftAdjoint]
    (A : T.LisseCategory X) (B : T.LisseCategory Y) :
    Nonempty (((T.pullback f).obj A.obj ⟶ B.obj) ≃ (A ⟶ (T.lissePushforward f).obj B)) :=
  ⟨((T.adj f).homEquiv _ _).trans ((Adjunction.ofIsLeftAdjoint (T.lisse X).ι).homEquiv A _)⟩

/-- `R(id)_{lis*} ≅ id` on `D_lis(X, Λ)`: the pushforward along the identity is the identity.
Catalogue: nt-con-internal-hom-and-pushforward-for-dlis. -/
theorem nonempty_lissePushforward_id_iso [(T.lisse X).ι.IsLeftAdjoint] :
    Nonempty (T.lissePushforward (𝟙 X) ≅ 𝟭 _) := by
  let e : T.pushforward (𝟙 X) ≅ 𝟭 _ :=
    ((T.adj (𝟙 X)).ofNatIsoLeft (T.pullbackId X)).rightAdjointUniq Adjunction.id
  let adj := Adjunction.ofIsLeftAdjoint (T.lisse X).ι
  exact ⟨Functor.isoWhiskerLeft (T.lisse X).ι (Functor.isoWhiskerRight e _) ≪≫
    (asIso adj.unit).symm⟩

/-- `RHom_lis(A, B) ≅ RHom(A, B)` when `RHom(A, B)` already lies in `D_lis(X, Λ)`.
Catalogue: nt-con-internal-hom-and-pushforward-for-dlis. -/
theorem nonempty_lisseInternalHom_iso_of_lisse [MonoidalClosed (D X)]
    [(T.lisse X).ι.IsLeftAdjoint] (A B : T.LisseCategory X)
    (h : T.lisse X ((ihom A.obj).obj B.obj)) :
    Nonempty ((T.lisseInternalHom A B).obj ≅ (ihom A.obj).obj B.obj) :=
  ⟨(T.lisse X).ι.mapIso
    (asIso ((Adjunction.ofIsLeftAdjoint (T.lisse X).ι).unit.app ⟨_, h⟩)).symm⟩

end SheafTheory

end AlgebraicGeometry.Perfectoid.PerfdData

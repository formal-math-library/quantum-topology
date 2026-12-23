import Canon.AlgebraicGeometry.IndCoh.EventuallyCoconnective
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian

universe w w' v u v₁ u₁ v₂ u₂ u₃

open CategoryTheory Limits Opposite Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {t : TStructure C}

/-- A right-complete t-structure is right-separated: an object in `C^{≥n}` for every `n ≥ 0` is
zero (its truncations `τ^{≤n}` vanish, so it is the homotopy colimit of zeros).
Catalogue: rt-def-right-complete-t-structure. -/
theorem IsRightComplete.isZero_of_forall_ge [HasCoproductsOfShape ℕ C] (ht : t.IsRightComplete)
    (X : C) (hX : ∀ n : ℕ, t.ge n X) : IsZero X := by
  obtain ⟨c, ι, hι, h, hT⟩ := ht.1 X
  have hc : ∀ n : ℕ, IsZero (c.obj n) := by
    intro n
    obtain ⟨hle, Z, g, h', hT', hZ⟩ := hι n
    have : t.IsLE (c.obj n) n := ⟨hle⟩
    have : t.IsGE Z ((n : ℤ) + 1) := ⟨hZ⟩
    have : t.IsGE X ((n : ℤ) + 1) :=
      ⟨by simpa only [ge_iff_isGE, Nat.cast_add, Nat.cast_one] using hX (n + 1)⟩
    have : t.IsGE (Z⟦(-1 : ℤ)⟧) ((n : ℤ) + 2) := t.isGE_shift Z ((n : ℤ) + 1) (-1) ((n : ℤ) + 2)
    have : t.IsGE (Z⟦(-1 : ℤ)⟧) ((n : ℤ) + 1) := t.isGE_of_ge _ _ ((n : ℤ) + 2)
    have : t.IsGE (c.obj n) ((n : ℤ) + 1) :=
      t.isGE₂ _ (inv_rot_of_distTriang _ hT') ((n : ℤ) + 1) (by assumption) (by assumption)
    exact t.isZero (c.obj n) n ((n : ℤ) + 1)
  have hSig : IsZero (∐ c.obj) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun n => (hc n).eq_of_src _ _
  have h₂ : Sigma.desc ι.app = 0 := Sigma.hom_ext _ _ fun n => (hc n).eq_of_src _ _
  have h₃ : h = 0 := ((shiftFunctor C (1 : ℤ)).map_isZero hSig).eq_of_tgt _ _
  exact (Triangle.isZero₃_iff _ hT).2 ⟨h₂, h₃⟩

/-- In a right-complete t-structure the homotopy colimit of a truncation tower `(cₙ)` is
coconnective as soon as `c₀` is (`τ^{≤0}` of the colimit is `c₀`).
Catalogue: rt-def-right-complete-t-structure. -/
theorem IsRightComplete.ge_zero_of_isTruncationTower [HasCoproductsOfShape ℕ C]
    (ht : t.IsRightComplete) {c : ℕ ⥤ C} {X : C} (ι : c ⟶ (Functor.const ℕ).obj X)
    (hc : t.IsTruncationTower c) (hι : IsSequentialHomotopyColimit ι) (h0 : t.ge 0 (c.obj 0)) :
    t.ge 0 X := by
  obtain ⟨_, Z, g, h, hT, hZ⟩ := ht.2 c X ι hc hι 0
  have : t.IsGE (c.obj 0) 0 := ⟨h0⟩
  have : t.IsGE Z 1 := ⟨by simpa only [ge_iff_isGE, CharP.cast_eq_zero, zero_add] using hZ⟩
  have : t.IsGE Z 0 := t.isGE_of_ge Z 0 1
  have : t.IsGE X 0 := t.isGE₂ _ hT 0 (by assumption) (by assumption)
  exact t.ge_of_isGE X 0

section Generated

variable {I : Type u₁} {D : I → Type u₂} [∀ i, Category.{v₂} (D i)]
  [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  {tD : ∀ i, TStructure (D i)} {ι : ∀ i, D i ⥤ C}

/-- The pushforward `IndCoh^*(S) → IndCoh^*(Y)` sends connective objects to connective objects
(right t-exactness of the pushforwards along the closed embeddings).
Catalogue: rt-con-t-structure-2. -/
theorem IsGeneratedByConnectiveImages.le_zero_obj
    (ht : t.IsGeneratedByConnectiveImages.{w} tD ι) (i : I) (Y : D i) (hY : (tD i).le 0 Y) :
    t.le 0 ((ι i).obj Y) :=
  (ht _).2 fun _ _ _ _ _ hG => hG _ ⟨i, Y, hY, ⟨Iso.refl _⟩⟩

/-- A coproduct (indexed by `Type w`) of pushforwards of connective objects is connective for the
generated t-structure.
Catalogue: rt-con-t-structure-2. -/
theorem IsGeneratedByConnectiveImages.le_zero_sigma
    (ht : t.IsGeneratedByConnectiveImages.{w} tD ι) {J : Type w} (i : J → I)
    (Y : ∀ j, D (i j)) (hY : ∀ j, (tD (i j)).le 0 (Y j))
    [HasCoproduct fun j => (ι (i j)).obj (Y j)] :
    t.le 0 (∐ fun j => (ι (i j)).obj (Y j)) :=
  (ht _).2 fun P _ _ _ hcop hG =>
    haveI := hcop J
    P.prop_colimit _ fun j => hG _ ⟨i j.as, Y j.as, hY j.as, ⟨Iso.refl _⟩⟩

end Generated

end CategoryTheory.Triangulated.TStructure

namespace AlgebraicGeometry.QuasiSmooth.CohomologicalOperators

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] (d : CohomologicalOperators f E)
  {Q : Type u₁} [Category.{v₁} Q] [Preadditive Q] [HasZeroObject Q] [HasShift Q ℤ]
  [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q]

/-- The connective part of `IndCoh_Y(Z)` is stable under `[1]` (an aisle, not a coaisle), for
`Ψ_Z` commuting with shifts.
Catalogue: rt-def-t-structure-indcoh-y. -/
theorem indCohWithSupportLE_shift_one (N : {N // IsConicalClosed f N}) (Ψ : E ⥤ Q)
    [Ψ.CommShift ℤ] (tQ : Triangulated.TStructure Q) {F : E}
    (hF : d.indCohWithSupportLE N Ψ tQ F) : d.indCohWithSupportLE N Ψ tQ (F⟦(1 : ℤ)⟧) := by
  refine ⟨fun P h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have := h₂
    exact P.le_shift (1 : ℤ) F (hF.1 P h₁ h₂ h₃ h₄)
  · have h : tQ.le (-1) ((Ψ.obj F)⟦(1 : ℤ)⟧) := tQ.le_shift 0 1 (-1) (by norm_num) _ hF.2
    exact (tQ.le 0).prop_of_iso ((Ψ.commShiftIso (1 : ℤ)).app F).symm
      (tQ.le_monotone (by norm_num) _ h)

/-- Non-instance: an object outside `IndCoh_Y(Z)` is never connective for the t-structure on
`IndCoh_Y(Z)`, even when `Ψ_Z` of it is connective in `QCoh(Z)`.
Catalogue: rt-def-t-structure-indcoh-y. -/
theorem not_indCohWithSupportLE_of_not (N : {N // IsConicalClosed f N}) (Ψ : E ⥤ Q)
    (tQ : Triangulated.TStructure Q) {F : E} (hF : ¬ d.indCohWithSupport N F) :
    ¬ d.indCohWithSupportLE N Ψ tQ F :=
  fun h => hF h.1

/-- Enlarging `Y ⊆ Y'` enlarges the connective part: `IndCoh_Y(Z)^{≤0} ⊆ IndCoh_{Y'}(Z)^{≤0}`.
Catalogue: rt-def-t-structure-indcoh-y. -/
theorem indCohWithSupportLE_mono {N N' : {N // IsConicalClosed f N}} (hN : N.1 ⊆ N'.1)
    (Ψ : E ⥤ Q) (tQ : Triangulated.TStructure Q) :
    d.indCohWithSupportLE N Ψ tQ ≤ d.indCohWithSupportLE N' Ψ tQ :=
  fun _ hF => ⟨fun P h₁ h₂ h₃ h₄ => hF.1 P h₁ h₂ h₃ fun M hM => h₄ M (hM.trans hN), hF.2⟩

end AlgebraicGeometry.QuasiSmooth.CohomologicalOperators

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k) {𝒟 : Type u₃} [Category.{v₁} 𝒟]

/-- `IndCoh^!(S) = IndCoh(S)` for `S` eventually coconnective of finite type (not only classical).
Catalogue: rt-con-indcoh. -/
theorem indCohShriek_obj_of_isFiniteType
    (IndCoh : (ObjectProperty.FullSubcategory M.finiteType)ᵒᵖ ⥤ 𝒟)
    [M.finiteType.ι.op.HasPointwiseLeftKanExtension IndCoh] (S : M.EventuallyCoconnectiveAffine)
    (hS : M.IsFiniteType S.obj) :
    Nonempty ((M.indCohShriek IndCoh).obj (op S) ≅ IndCoh.obj (op ⟨S, hS⟩)) := by
  have : IsIso (M.finiteType.ι.op.leftKanExtensionUnit IndCoh) :=
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
      (M.finiteType.ι.op.leftKanExtensionUnit IndCoh)).isIso_hom
  exact ⟨(asIso ((M.finiteType.ι.op.leftKanExtensionUnit IndCoh).app (op ⟨S, hS⟩))).symm⟩

/-- `IndCoh^!(S)` receives `f^! : IndCoh(S') → IndCoh^!(S)` for every `f : S → S'` to a
finite-type `S'` (the colimit legs; a limit would map the other way).
Catalogue: rt-con-indcoh. -/
theorem indCohShriek_leg (IndCoh : (ObjectProperty.FullSubcategory M.finiteType)ᵒᵖ ⥤ 𝒟)
    [M.finiteType.ι.op.HasLeftKanExtension IndCoh] {S : M.EventuallyCoconnectiveAffine}
    (S' : ObjectProperty.FullSubcategory M.finiteType) (g : S ⟶ S'.obj) :
    Nonempty (IndCoh.obj (op S') ⟶ (M.indCohShriek IndCoh).obj (op S)) :=
  ⟨(M.finiteType.ι.op.leftKanExtensionUnit IndCoh).app (op S') ≫
    (M.indCohShriek IndCoh).map g.op⟩

/-- `IndCoh^*(S) = IndCoh(S)` for `S` eventually coconnective of finite type.
Catalogue: rt-con-indcoh-4. -/
theorem indCohStar_obj_of_isFiniteType
    (IndCoh : ObjectProperty.FullSubcategory M.finiteType ⥤ 𝒟)
    [M.finiteType.ι.HasPointwiseRightKanExtension IndCoh] (S : M.EventuallyCoconnectiveAffine)
    (hS : M.IsFiniteType S.obj) :
    Nonempty ((M.indCohStar IndCoh).obj S ≅ IndCoh.obj ⟨S, hS⟩) := by
  have h : IsIso ((M.finiteType.ι.rightKanExtensionCounit IndCoh).app ⟨S, hS⟩) :=
    (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension _
      (M.finiteType.ι.rightKanExtensionCounit IndCoh) (M.finiteType.ι.obj ⟨S, hS⟩)).isIso_hom_app
  exact ⟨@asIso _ _ _ _ _ h⟩

/-- `IndCoh^*(S)` maps by `f_*` to `IndCoh(S')` for every `f : S → S'` to a finite-type `S'`
(the limit legs; a colimit would map the other way).
Catalogue: rt-con-indcoh-4. -/
theorem indCohStar_leg (IndCoh : ObjectProperty.FullSubcategory M.finiteType ⥤ 𝒟)
    [M.finiteType.ι.HasRightKanExtension IndCoh] {S : M.EventuallyCoconnectiveAffine}
    (S' : ObjectProperty.FullSubcategory M.finiteType) (g : S ⟶ S'.obj) :
    Nonempty ((M.indCohStar IndCoh).obj S ⟶ IndCoh.obj S') :=
  ⟨(M.indCohStar IndCoh).map g ≫ (M.finiteType.ι.rightKanExtensionCounit IndCoh).app S'⟩

/-- For the prestack represented by an eventually coconnective `S = Spec A`,
`IndCoh^*(Y) = IndCoh^*(S)`: `(S, id)` is terminal in `<∞Sch^aff/Y`.
Catalogue: rt-con-indcoh-5. -/
theorem indCohStarPrestack_coyoneda (G : M.EventuallyCoconnectiveAffine ⥤ 𝒟) (A : M.Alg)
    (hA : M.IsEventuallyCoconnective (M.spec A))
    [HasColimit (M.pointsForget (coyoneda.obj (op A)) ⋙ G)] :
    Nonempty (M.indCohStarPrestack G (coyoneda.obj (op A)) ≅ G.obj ⟨M.spec A, hA⟩) := by
  let x : ObjectProperty.FullSubcategory (M.eventuallyCoconnectivePoints (coyoneda.obj (op A))) :=
    ⟨⟨A, 𝟙 A⟩, hA⟩
  have hx : IsInitial x := IsInitial.ofUniqueHom
    (fun y => ObjectProperty.homMk ⟨y.obj.2, by
      simp only [Functor.flip_obj_obj, yoneda_obj_obj, Functor.flip_obj_map, yoneda_map_app,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Category.id_comp, x]⟩)
    (fun y m => by
      ext
      simpa only [Functor.flip_obj_obj, yoneda_obj_obj, Functor.flip_obj_map, yoneda_map_app,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, ObjectProperty.homMk_hom, Category.id_comp, x]
        using m.hom.2)
  exact ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal hx.op _⟩⟩

/-- Every point `y ∈ Y(S)`, `S` eventually coconnective, gives `IndCoh^*(S) → IndCoh^*(Y)` (the
pushforward along `y`; a limit would map the other way).
Catalogue: rt-con-indcoh-5. -/
theorem indCohStarPrestack_leg (G : M.EventuallyCoconnectiveAffine ⥤ 𝒟) (Y : M.Alg ⥤ Type u)
    [HasColimit (M.pointsForget Y ⋙ G)] (A : M.Alg) (y : Y.obj A)
    (hA : M.IsEventuallyCoconnective (M.spec A)) :
    Nonempty (G.obj ⟨M.spec A, hA⟩ ⟶ M.indCohStarPrestack G Y) :=
  ⟨colimit.ι (M.pointsForget Y ⋙ G) (op ⟨⟨A, y⟩, hA⟩)⟩

/-- The leg of `f_*^IndCoh` at a point `(S, y)` of `Y₁` is the leg of `IndCoh^*(Y₂)` at
`(S, f y)`: `colimit.ι _ (S, y) ≫ f_* = colimit.ι _ (S, f y)`.
Catalogue: rt-con-indcoh-5. -/
theorem ι_indCohStarPrestackMap (G : M.EventuallyCoconnectiveAffine ⥤ 𝒟)
    {Y₁ Y₂ : M.Alg ⥤ Type u} (f : Y₁ ⟶ Y₂) [HasColimit (M.pointsForget Y₁ ⋙ G)]
    [HasColimit (M.pointsForget Y₂ ⋙ G)] (A : M.Alg) (y : Y₁.obj A)
    (hA : M.IsEventuallyCoconnective (M.spec A)) :
    colimit.ι (M.pointsForget Y₁ ⋙ G) (op ⟨⟨A, y⟩, hA⟩) ≫ M.indCohStarPrestackMap G f =
      colimit.ι (M.pointsForget Y₂ ⋙ G) (op ⟨⟨A, f.app A y⟩, hA⟩) :=
  colimit.ι_desc _ _

/-- `(𝟙 Y)_*^IndCoh = 𝟙`.
Catalogue: rt-con-indcoh-5. -/
theorem indCohStarPrestackMap_id (G : M.EventuallyCoconnectiveAffine ⥤ 𝒟) (Y : M.Alg ⥤ Type u)
    [HasColimit (M.pointsForget Y ⋙ G)] : M.indCohStarPrestackMap G (𝟙 Y) = 𝟙 _ :=
  colimit.hom_ext fun j =>
    (M.ι_indCohStarPrestackMap G (𝟙 Y) _ j.unop.obj.2 j.unop.property).trans
      (Category.comp_id _).symm

/-- `(f ≫ g)_*^IndCoh = f_*^IndCoh ≫ g_*^IndCoh`.
Catalogue: rt-con-indcoh-5. -/
theorem indCohStarPrestackMap_comp (G : M.EventuallyCoconnectiveAffine ⥤ 𝒟)
    {Y₁ Y₂ Y₃ : M.Alg ⥤ Type u} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃)
    [HasColimit (M.pointsForget Y₁ ⋙ G)] [HasColimit (M.pointsForget Y₂ ⋙ G)]
    [HasColimit (M.pointsForget Y₃ ⋙ G)] :
    M.indCohStarPrestackMap G (f ≫ g) =
      M.indCohStarPrestackMap G f ≫ M.indCohStarPrestackMap G g := by
  refine colimit.hom_ext fun j => ?_
  refine (M.ι_indCohStarPrestackMap G (f ≫ g) _ j.unop.obj.2 j.unop.property).trans ?_
  refine ((M.ι_indCohStarPrestackMap G g _ _ j.unop.property).symm.trans ?_).trans
    (Category.assoc _ _ _)
  exact congrArg (· ≫ M.indCohStarPrestackMap G g)
    (M.ι_indCohStarPrestackMap G f _ j.unop.obj.2 j.unop.property).symm

end AlgebraicGeometry.ConnectiveCommAlgebraModel

namespace CategoryTheory.Triangulated.TStructure

/-- Test (not proved): `Vect = D(k)` with its canonical t-structure is right-complete. Stated
as a `Prop` under an explicit ℕ-coproducts hypothesis (Mathlib has no such instance for
`DerivedCategory`); proving it needs the Milnor telescope in `D(k)`.
Catalogue: rt-def-right-complete-t-structure. -/
def VectIsRightComplete (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} k)]
    [HasCoproductsOfShape ℕ (DerivedCategory (ModuleCat.{u} k))] : Prop :=
  (DerivedCategory.TStructure.t (C := ModuleCat.{u} k)).IsRightComplete

end CategoryTheory.Triangulated.TStructure

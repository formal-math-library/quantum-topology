import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Laft
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Ring.Basic

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
  Opposite Simplicial SSet Limits
open AlgebraicGeometry.AffineQCoh (simplex)

namespace SSet

variable {J : Type (u + 1)} [Category.{u} J]

/-- Characterisation: over an index with an initial object `j₀`, every simplex `σ` of `D(j₀)` is
the projection of a simplex of `lim_J D`, the cartesian family `j ↦ D(j₀ → j)(σ)`. -/
theorem markedLimit_exists_π_eq (D : J ⥤ SSet.{u + 1}) {j₀ : J} (h : IsInitial j₀)
    (n : SimplexCategoryᵒᵖ) (σ : (D.obj j₀).obj n) :
    ∃ F : (markedLimit D).obj n, (markedLimit.π D j₀).app n F = σ := by
  refine ⟨⟨{ app j := fst _ _ ≫ yonedaEquiv.symm σ ≫ D.map (h.to j)
             naturality j k u := by
                calc _ = fst _ _ ≫ yonedaEquiv.symm σ ≫ D.map (h.to k) :=
                      whiskerLeft_fst_assoc _ _ _
                  _ = fst _ _ ≫ yonedaEquiv.symm σ ≫ D.map (h.to j) ≫ D.map u := by
                    rw [← D.map_comp, h.hom_ext (h.to j ≫ u) (h.to k)]
                  _ = _ := by simp only [Category.assoc]; rfl },
    fun j x e => ?_⟩, ?_⟩
  · have hc : lift (const x) (𝟙 ((limitWeight J).obj j)) ≫ fst _ _ ≫
        yonedaEquiv.symm σ ≫ D.map (h.to j) =
        const ((yonedaEquiv.symm σ ≫ D.map (h.to j)).app _ x) := by
      rw [lift_fst_assoc, const_comp]
      rfl
    show Nonempty (Edge.mk' ((lift (const x) (𝟙 ((limitWeight J).obj j)) ≫ fst _ _ ≫
      yonedaEquiv.symm σ ≫ D.map (h.to j)).app _ e)).InvStruct
    rw [hc]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ =>
      (D.obj j).map f.op ((yonedaEquiv.symm σ ≫ D.map (h.to j)).app _ x)) (Subsingleton.elim _ _))⟩
  · show yonedaEquiv (lift (𝟙 _) (const _) ≫ fst _ _ ≫ yonedaEquiv.symm σ ≫
      D.map (h.to j₀)) = σ
    rw [lift_fst_assoc, Category.id_comp, h.hom_ext (h.to j₀) (𝟙 j₀), D.map_id,
      Category.comp_id, Equiv.apply_symm_apply]

variable {J' : Type (u + 1)} [Category.{u} J']

/-- Characterisation: restriction along `F : J' ⥤ J` commutes with the projections:
`π_{j'} ∘ restrict F = π_{F j'}`. -/
theorem markedLimit_restrict_π (F : J' ⥤ J) (D : J ⥤ SSet.{u + 1}) (j : J') :
    markedLimit.restrict F D ≫ markedLimit.π (F ⋙ D) j = markedLimit.π D (F.obj j) := by
  ext n α
  change yonedaEquiv (lift (𝟙 _) (const _) ≫ ((Functor.whiskerRight (limitWeightMap F)
      (tensorLeft _) ≫ Functor.whiskerLeft F α.1).app j)) =
    yonedaEquiv (lift (𝟙 _) (const _) ≫ α.1.app (F.obj j))
  have hv : ((limitWeightMap F).app j).app (op ⦋0⦌)
      (nerveEquiv.symm (Over.mk (𝟙 j)) : (limitWeight J').obj j _⦋0⦌) =
      (nerveEquiv.symm (Over.mk (𝟙 (F.obj j))) : (limitWeight J).obj (F.obj j) _⦋0⦌) :=
    (nerveMap_app_mk₀ (Over.post F) (Over.mk (𝟙 j))).trans
      (congrArg (fun g => ComposableArrows.mk₀ (Over.mk g)) (F.map_id j))
  have key : lift (𝟙 (simplex.obj n.unop)) (const
      (nerveEquiv.symm (Over.mk (𝟙 j)) : (limitWeight J').obj j _⦋0⦌)) ≫
      (tensorLeft (simplex.obj n.unop)).map ((limitWeightMap F).app j) =
      lift (𝟙 _) (const (nerveEquiv.symm (Over.mk (𝟙 (F.obj j))) :
        (limitWeight J).obj (F.obj j) _⦋0⦌)) :=
    (lift_whiskerLeft _ _ _).trans
      (congrArg (lift (𝟙 _)) ((const_comp _ _).trans (congrArg const hv)))
  exact congrArg yonedaEquiv
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ α.1.app (F.obj j)) key))

end SSet

namespace AlgebraicGeometry

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- `QCoh*_{PreStk}` at an affine `Spec S` recovers `QCoh(S)`: every simplex of `QCoh(S)`
is the pullback along `𝟙 : S → S` of a simplex of `QCoh(Spec S)` (`(S, 𝟙)` is initial in
`(Aff/Spec S)ᵒᵖ`); `QCoh(Y)` is the marked limit of `Q.diagram Y`. -/
theorem qcohFunctor_yoneda_restrict_surj (S : AffineScheme.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (Q.modules S).cat.carrier.obj n) :
    ∃ F : (Q.qcohFunctor.obj (op (yoneda.obj S))).obj n,
      (Q.restrict (yoneda.obj S) (Functor.Elements.initial S)).app n F = σ :=
  SSet.markedLimit_exists_π_eq (Q.diagram (yoneda.obj S)) (Functor.Elements.isInitial S) n σ

/-- Degenerate: if `Y` has no points over any affine (e.g. `Y = ∅`), `QCoh(Y)` is the point. -/
theorem qcoh_subsingleton (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) (hY : ∀ S, IsEmpty (Y.obj S))
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((Q.qcoh Y).obj n) :=
  ⟨fun _ _ => Subtype.ext (NatTrans.ext (funext fun i => ((hY _).false i.2).elim))⟩

variable {C : Type (u + 1)} [Category.{u} C] (ι : C ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- Agreement: for a fully faithful test category `ι` and `Y = ι X`, `QCoh~(ι X)` recovers
`QCoh(ι X)`: every simplex of `QCoh(ι X)` is the projection at `(X, 𝟙)` of one of `QCoh~(ι X)`. -/
theorem qcohRan_obj_surj [ι.Full] [ι.Faithful] (X : C) (n : SimplexCategoryᵒᵖ)
    (σ : (Q.qcoh (ι.obj X)).obj n) :
    ∃ F : (Q.qcohRan ι (ι.obj X)).obj n,
      (SSet.markedLimit.π (StructuredArrow.proj (op (ι.obj X)) ι.op ⋙ ι.op ⋙ Q.qcohFunctor)
        (StructuredArrow.mk (Y := op X) (T := ι.op) (𝟙 _))).app n F = σ :=
  SSet.markedLimit_exists_π_eq (StructuredArrow.proj (op (ι.obj X)) ι.op ⋙ ι.op ⋙ Q.qcohFunctor)
    (StructuredArrow.mkIdInitial (T := ι.op) (Y := op X)) n σ

/-- Degenerate: if no test scheme maps to `Y` (e.g. `Y = ∅`), `QCoh~(Y)` is the point. -/
theorem qcohRan_subsingleton (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) (hY : ∀ X, IsEmpty (ι.obj X ⟶ Y))
    (n : SimplexCategoryᵒᵖ) (α β : (Q.qcohRan ι Y).obj n) : α = β :=
  Subtype.ext (NatTrans.ext (funext fun i => ((hY i.right.unop).false i.hom.unop).elim))

/-- Characterisation: objects of `QCoh~(Y)` are cartesian families: every edge `{x} × e` of the
weight `N((C/Y)ᵒᵖ/j)` goes to an equivalence of `QCoh(X)`. -/
theorem qcohRan_edge_invStruct (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) (F : (Q.qcohRan ι Y) _⦋0⦌)
    (j : StructuredArrow (op Y) ι.op) (x : simplex.obj ⦋0⦌ _⦋0⦌)
    (e : (SSet.limitWeight (StructuredArrow (op Y) ι.op)).obj j _⦋1⦌) :
    Nonempty (Edge.mk' ((lift (const x) (𝟙 _) ≫ F.1.app j).app _ e)).InvStruct :=
  F.2 j x e

/-- Characterisation: the pullback `f^* : QCoh~(Y) → QCoh~(Y')` along `f : Y' → Y` is restriction:
its projection at `(X, x : ι X → Y')` is the projection of `QCoh~(Y)` at `(X, f ∘ x)`. -/
theorem qcohRanPullback_π {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y)
    (j : StructuredArrow (op Y') ι.op) :
    Q.qcohRanPullback ι f ≫
        SSet.markedLimit.π (StructuredArrow.proj (op Y') ι.op ⋙ ι.op ⋙ Q.qcohFunctor) j =
      SSet.markedLimit.π (StructuredArrow.proj (op Y) ι.op ⋙ ι.op ⋙ Q.qcohFunctor)
        ((StructuredArrow.map f.op).obj j) :=
  SSet.markedLimit_restrict_π (StructuredArrow.map f.op) _ j

section Over

variable {B : AffineScheme.{u}ᵒᵖ ⥤ Type u} (ι' : C ⥤ Over B)

/-- Agreement: for a fully faithful test category `ι' : C → PreStk_{/B}`, `QCoh~(ι' X)` relative
to `B` recovers `QCoh(ι' X)`: every simplex is the projection at `(X, 𝟙)` of one of `QCoh~`. -/
theorem qcohRanOver_obj_surj [ι'.Full] [ι'.Faithful] (X : C) (n : SimplexCategoryᵒᵖ)
    (σ : (Q.qcoh (ι'.obj X).left).obj n) :
    ∃ F : (Q.qcohRanOver ι' (ι'.obj X)).obj n,
      (SSet.markedLimit.π (StructuredArrow.proj (op (ι'.obj X)) ι'.op ⋙ ι'.op ⋙
        (Over.forget B).op ⋙ Q.qcohFunctor)
        (StructuredArrow.mk (Y := op X) (T := ι'.op) (𝟙 _))).app n F = σ :=
  SSet.markedLimit_exists_π_eq
    (StructuredArrow.proj (op (ι'.obj X)) ι'.op ⋙ ι'.op ⋙ (Over.forget B).op ⋙ Q.qcohFunctor)
    (StructuredArrow.mkIdInitial (T := ι'.op) (Y := op X)) n σ

/-- Degenerate: if no test object maps to `Y` over `B`, `QCoh~(Y)` relative to `B` is the point. -/
theorem qcohRanOver_subsingleton (Y : Over B) (hY : ∀ X, IsEmpty (ι'.obj X ⟶ Y))
    (n : SimplexCategoryᵒᵖ) (α β : (Q.qcohRanOver ι' Y).obj n) : α = β :=
  Subtype.ext (NatTrans.ext (funext fun i => ((hY i.right.unop).false i.hom.unop).elim))

/-- Characterisation: the pullback along `f : Y' → Y` over `B` is restriction: its projection at
`(X, x : ι' X → Y')` is the projection of `QCoh~(Y)` at `(X, f ∘ x)`. -/
theorem qcohRanOverPullback_π {Y Y' : Over B} (f : Y' ⟶ Y) (j : StructuredArrow (op Y') ι'.op) :
    Q.qcohRanOverPullback ι' f ≫ SSet.markedLimit.π
        (StructuredArrow.proj (op Y') ι'.op ⋙ ι'.op ⋙ (Over.forget B).op ⋙ Q.qcohFunctor) j =
      SSet.markedLimit.π (StructuredArrow.proj (op Y) ι'.op ⋙ ι'.op ⋙ (Over.forget B).op ⋙
        Q.qcohFunctor) ((StructuredArrow.map f.op).obj j) :=
  SSet.markedLimit_restrict_π (StructuredArrow.map f.op) _ j

end Over

section SchAft

variable (k : Type u) [Field k]

/-- Degenerate: if the prestack `Y` over `k` has no points over any affine (e.g. `Y = ∅`), then no
`X ∈ Sch^aft_k` maps to it (`X` has the point `∅ → X`), and `QCoh~(Y)` is the point. -/
theorem qcohRanSchAft_subsingleton (Y : Over (Scheme.toPrestack.obj (Spec (CommRingCat.of k))))
    (hY : ∀ S, IsEmpty (Y.left.obj S)) (n : SimplexCategoryᵒᵖ)
    (α β : (Q.qcohRanSchAft k Y).obj n) : α = β :=
  Subtype.ext (NatTrans.ext (funext fun i => ((hY (op (AffineScheme.of ∅))).false
    (i.hom.unop.left.app (op (AffineScheme.of ∅)) (Scheme.emptyTo i.right.unop.left))).elim))

/-- Characterisation: the pullback of `QCoh~` along a `k`-map `f : Y' → Y` is restriction: its
projection at `(X, x : X → Y')` is the projection of `QCoh~(Y)` at `(X, f ∘ x)`. -/
theorem qcohRanSchAftPullback_π {Y Y' : Over (Scheme.toPrestack.obj (Spec (CommRingCat.of k)))}
    (f : Y' ⟶ Y) (j : StructuredArrow (op Y') (schAftIncl k).op) :
    Q.qcohRanSchAftPullback k f ≫ SSet.markedLimit.π (StructuredArrow.proj (op Y')
        (schAftIncl k).op ⋙ (schAftIncl k).op ⋙ (Over.forget _).op ⋙ Q.qcohFunctor) j =
      SSet.markedLimit.π (StructuredArrow.proj (op Y) (schAftIncl k).op ⋙ (schAftIncl k).op ⋙
        (Over.forget _).op ⋙ Q.qcohFunctor) ((StructuredArrow.map f.op).obj j) :=
  SSet.markedLimit_restrict_π (StructuredArrow.map f.op) _ j

end SchAft

variable {Q} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- Agreement: the global sections over `f : Z → Y` of the unit `QCoh_{/Y}` are `QCoh(Z)`. -/
theorem globalSections_qcohOver (h : ∀ S : AffineScheme.{u},
    (Q.modules S).cat.IsBilinear (Q.modules S).cat (Q.monoidal S).tensor)
    {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Z ⟶ Y) :
    (Q.qcohOver Y h).globalSections f = Q.qcoh Z :=
  rfl

/-- On an affine `Spec S → Y`, `Γ(Spec S, C)` recovers `C_{S,y}`: every simplex of
`C_{S,y}` is the projection of a global section. -/
theorem globalSections_yoneda_surj (C : Q.PresheafOfCategories Y) (S : AffineScheme.{u})
    (f : yoneda.obj S ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (σ : (C.obj ((CategoryOfElements.map f).obj (Functor.Elements.initial S))).cat.carrier.obj n) :
    ∃ F : (C.globalSections f).obj n,
      (SSet.markedLimit.π (CategoryOfElements.map f ⋙ C.diagram)
        (Functor.Elements.initial S)).app n F = σ :=
  SSet.markedLimit_exists_π_eq (CategoryOfElements.map f ⋙ C.diagram) (Functor.Elements.isInitial S)
    n σ

/-- Degenerate: `Γ(∅, C)` is the point. -/
theorem globalSections_subsingleton (C : Q.PresheafOfCategories Y)
    {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Z ⟶ Y) (hZ : ∀ S, IsEmpty (Z.obj S))
    (n : SimplexCategoryᵒᵖ) (α β : (C.globalSections f).obj n) : α = β :=
  Subtype.ext (NatTrans.ext (funext fun i => ((hZ _).false i.2).elim))

/-- Characterisation: the restriction `Γ(Z, C) → Γ(Z', C)` along `g : Z' → Z` is restriction: its
projection at `(S, z')` is the projection of `Γ(Z, C)` at `(S, g z')`. -/
theorem globalSectionsRestrict_π (C : Q.PresheafOfCategories Y)
    {Z Z' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Z ⟶ Y) (g : Z' ⟶ Z) (i : Z'.Elements) :
    C.globalSectionsRestrict f g ≫
        SSet.markedLimit.π (CategoryOfElements.map (g ≫ f) ⋙ C.diagram) i =
      SSet.markedLimit.π (CategoryOfElements.map f ⋙ C.diagram)
        ((CategoryOfElements.map g).obj i) :=
  SSet.markedLimit_restrict_π (CategoryOfElements.map g) _ i

end AffineQCoh

section StarSheaves

variable (k : Type u) [Field k]

/-- The inclusion `Sch^ft_k → Sch_k`. -/
noncomputable abbrev ftIncl : SchFt k ⥤ Over (Spec (CommRingCat.of k)) :=
  MorphismProperty.Over.forget _ ⊤ _

/-- Agreement: for `X = U` of finite type, `SHV_*(U)` recovers `SHV(U)`: every simplex of `SHV(U)`
is the projection at `(U, 𝟙)` of a `*`-sheaf. -/
theorem starSheaves_obj_surj (Shv : SchFt k ⥤ SSet.{u + 1}) (U : SchFt k) (n : SimplexCategoryᵒᵖ)
    (σ : (Shv.obj U).obj n) :
    ∃ F : (starSheaves k Shv ((ftIncl k).obj U)).obj n,
      (SSet.markedLimit.π (StructuredArrow.proj ((ftIncl k).obj U) (ftIncl k) ⋙ Shv)
        (StructuredArrow.mk (Y := U) (T := ftIncl k) (𝟙 _))).app n F = σ :=
  SSet.markedLimit_exists_π_eq (StructuredArrow.proj ((ftIncl k).obj U) (ftIncl k) ⋙ Shv)
    (StructuredArrow.mkIdInitial (T := ftIncl k) (Y := U)) n σ

/-- Degenerate: if `SHV(U)` is empty for some finite type `U` under `X`, so is `SHV_*(X)`. -/
theorem starSheaves_isEmpty (Shv : SchFt k ⥤ SSet.{u + 1}) (X : Over (Spec (CommRingCat.of k)))
    (i : StructuredArrow X (ftIncl k)) (h : IsEmpty ((Shv.obj i.right) _⦋0⦌)) :
    IsEmpty ((starSheaves k Shv X) _⦋0⦌) :=
  ⟨fun F => h.false ((SSet.markedLimit.π (StructuredArrow.proj X (ftIncl k) ⋙ Shv) i).app _ F)⟩

end StarSheaves

end AlgebraicGeometry

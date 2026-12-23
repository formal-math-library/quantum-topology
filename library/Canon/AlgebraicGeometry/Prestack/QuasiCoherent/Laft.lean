import Canon.AlgebraicGeometry.Prestack.SheafOfCategories
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Functoriality
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.MorphismProperty.Comma

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet
open AlgebraicGeometry.AffineQCoh (simplex)

noncomputable section

namespace SSet

/-- The weight `j ↦ N(J/j)` of a limit over `J`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
abbrev limitWeight (J : Type (u + 1)) [Category.{u} J] : J ⥤ SSet.{u + 1} :=
  Over.mapFunctor J ⋙ nerveFunctor

variable {J : Type (u + 1)} [Category.{u} J]

/-- The limit `lim_J D` of a diagram of ∞-categories, by the marked Bousfield–Kan formula:
`n`-simplices are natural families `Δ[n] × N(J/j) → D(j)` sending every edge `{x} × e` to an
equivalence.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def markedLimit (D : J ⥤ SSet.{u + 1}) : SSet.{u + 1} where
  obj n := {α : limitWeight J ⋙ tensorLeft (simplex.obj n.unop) ⟶ D //
    ∀ j (x : simplex.obj n.unop _⦋0⦌) (e : (limitWeight J).obj j _⦋1⦌),
      Nonempty (Edge.mk' ((lift (const x) (𝟙 _) ≫ α.app j).app _ e)).InvStruct}
  map θ := ↾fun α => ⟨Functor.whiskerLeft _ ((tensoringLeft _).map (simplex.map θ.unop)) ≫ α.1,
    fun j x e => by
      have h : lift (const x) (𝟙 _) ≫ (Functor.whiskerLeft _ ((tensoringLeft _).map
          (simplex.map θ.unop)) ≫ α.1).app j =
          lift (const ((simplex.map θ.unop).app _ x)) (𝟙 _) ≫ α.1.app j := by
        simp only [Functor.comp_obj, Nat.reduceAdd, Fin.isValue, NatTrans.comp_app,
          Monoidal.tensorObj_obj, curriedTensor_obj_obj, Functor.whiskerLeft_app,
          curriedTensor_map_app, lift_whiskerRight_assoc, const_comp]
      rw [h]
      exact α.2 j _ e⟩
  map_id _ := ConcreteCategory.ext_apply fun α => Subtype.ext (by
    change Functor.whiskerLeft _ ((tensoringLeft _).map (simplex.map (𝟙 _))) ≫ α.1 = α.1
    simp only [CategoryTheory.Functor.map_id, Functor.whiskerLeft_id', Functor.comp_obj,
      Nat.reduceAdd, Fin.isValue, NatTrans.comp_app, Monoidal.tensorObj_obj, Category.id_comp])
  map_comp θ θ' := ConcreteCategory.ext_apply fun α => Subtype.ext (by
    change Functor.whiskerLeft _ ((tensoringLeft _).map
      (simplex.map (θ'.unop ≫ θ.unop))) ≫ α.1 = Functor.whiskerLeft _ ((tensoringLeft _).map
      (simplex.map θ'.unop)) ≫ Functor.whiskerLeft _ ((tensoringLeft _).map
      (simplex.map θ.unop)) ≫ α.1
    simp only [Functor.map_comp, Functor.whiskerLeft_comp, Functor.comp_obj, Nat.reduceAdd,
      Fin.isValue, NatTrans.comp_app, Monoidal.tensorObj_obj, Category.assoc])

/-- The projection `lim_J D → D(j)`: evaluation of the family at `j` and the vertex `id_j`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def markedLimit.π (D : J ⥤ SSet.{u + 1}) (j : J) : markedLimit D ⟶ D.obj j where
  app n := ↾fun α => yonedaEquiv (lift (𝟙 _) (const (nerveEquiv.symm (Over.mk (𝟙 j)))) ≫ α.1.app j)
  naturality n m θ := by
    ext α
    change yonedaEquiv _ = (D.obj j).map θ.unop.op (yonedaEquiv _)
    rw [yonedaEquiv_naturality]
    congr 1

variable {J' : Type (u + 1)} [Category.{u} J']

/-- The weight map `N(J'/j') → N(J/Fj')` of `F : J' ⥤ J`, the nerve of `Over.post F`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def limitWeightMap (F : J' ⥤ J) : limitWeight J' ⟶ F ⋙ limitWeight J where
  app j := nerveMap (Over.post (X := j) F)
  naturality a b g := by
    ext n x
    exact congrArg (x ⋙ ·) (Functor.ext_of_iso
      (NatIso.ofComponents (fun X => Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ F.map X.hom ≫ F.map g = F.map (X.hom ≫ g)
        rw [Category.id_comp, F.map_comp])) (fun f => by
          ext
          change F.map f.left ≫ 𝟙 _ = 𝟙 _ ≫ F.map f.left
          rw [Category.comp_id, Category.id_comp]))
      (fun X => by
        obtain ⟨l, ⟨⟨⟩⟩, h⟩ := X
        show Over.mk (F.map (h ≫ g)) = Over.mk (F.map h ≫ F.map g)
        rw [F.map_comp])
      (fun _ => by
        ext
        simp only [Over.eqToHom_left, NatIso.ofComponents_hom_app]
        exact (eqToHom_refl _ _).symm) :
      Over.map g ⋙ Over.post F = Over.post F ⋙ Over.map (F.map g))

/-- The restriction `lim_J D → lim_{J'} (F ⋙ D)` along `F : J' ⥤ J`: a cartesian family `α` goes to
`j' ↦ α(Fj')` precomposed with the weight map `N(J'/j') → N(J/Fj')`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def markedLimit.restrict (F : J' ⥤ J) (D : J ⥤ SSet.{u + 1}) :
    markedLimit D ⟶ markedLimit (F ⋙ D) where
  app n := ↾fun α => ⟨Functor.whiskerRight (limitWeightMap F) (tensorLeft (simplex.obj n.unop)) ≫
    Functor.whiskerLeft F α.1, fun j x e => α.2 (F.obj j) x (((limitWeightMap F).app j).app _ e)⟩
  naturality n m θ := by
    ext α
    refine Subtype.ext (NatTrans.ext (funext fun j => ?_))
    change (_ ◁ ((limitWeightMap F).app j)) ≫ ((simplex.map θ.unop) ▷ _) ≫ α.1.app (F.obj j) =
      ((simplex.map θ.unop) ▷ _) ≫ (_ ◁ ((limitWeightMap F).app j)) ≫ α.1.app (F.obj j)
    rw [whisker_exchange_assoc]

end SSet

namespace AlgebraicGeometry

/-- The test functor `Sch^aft_k → PreStk_{/Spec k}`, `X ↦ (X(-) → (Spec k)(-))`, into
prestacks over `k`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
abbrev schAftIncl (k : Type u) [Field k] :
    SchAft k ⥤ Over (Scheme.toPrestack.obj (Spec (CommRingCat.of k))) :=
  MorphismProperty.Over.forget _ ⊤ _ ⋙ Over.post Scheme.toPrestack

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- `QCoh~(Y) = lim_{X ∈ (C/Y)ᵒᵖ} QCoh(X)`: the right Kan extension of `QCoh*_C` (the restriction
of `QCoh*_{PreStk}` along `ι`) along `ιᵒᵖ : Cᵒᵖ → PreStkᵒᵖ`, at `Y`, for a test category
`ι : C → PreStk` (absolute; the source's `k`-relative instance is `qcohRanSchAft`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def qcohRan {C : Type (u + 1)} [Category.{u} C] (ι : C ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u)
    (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : SSet.{u + 1} :=
  SSet.markedLimit (StructuredArrow.proj (op Y) ι.op ⋙ ι.op ⋙ Q.qcohFunctor)

/-- The pullback `f^* : QCoh~(Y) → QCoh~(Y')` along `f : Y' → Y`: restriction of the limit along
`StructuredArrow.map`, `(X, x : ι X → Y') ↦ (X, f ∘ x)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def qcohRanPullback {C : Type (u + 1)} [Category.{u} C] (ι : C ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u)
    {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) : Q.qcohRan ι Y ⟶ Q.qcohRan ι Y' :=
  SSet.markedLimit.restrict (StructuredArrow.map f.op) _

/-- `QCoh~(Y) = lim_{X ∈ (C/Y)ᵒᵖ} QCoh(X)` relative to a base prestack `B`: for a test category
`ι : C → PreStk_{/B}` and `Y` over `B`, the right Kan extension of `QCoh*_C` along `ιᵒᵖ`, at `Y`,
the limit over the maps `ι X → Y` over `B`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def qcohRanOver {B : AffineScheme.{u}ᵒᵖ ⥤ Type u} {C : Type (u + 1)} [Category.{u} C]
    (ι : C ⥤ Over B) (Y : Over B) : SSet.{u + 1} :=
  SSet.markedLimit (StructuredArrow.proj (op Y) ι.op ⋙ ι.op ⋙ (Over.forget B).op ⋙ Q.qcohFunctor)

/-- The pullback `f^* : QCoh~(Y) → QCoh~(Y')` along `f : Y' → Y` over `B`: restriction of the limit
along `StructuredArrow.map`, `(X, x : ι X → Y') ↦ (X, f ∘ x)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def qcohRanOverPullback {B : AffineScheme.{u}ᵒᵖ ⥤ Type u} {C : Type (u + 1)} [Category.{u} C]
    (ι : C ⥤ Over B) {Y Y' : Over B} (f : Y' ⟶ Y) : Q.qcohRanOver ι Y ⟶ Q.qcohRanOver ι Y' :=
  SSet.markedLimit.restrict (StructuredArrow.map f.op) _

/-- `QCoh~(Y) = lim_{X ∈ (Sch^aft_k/Y)ᵒᵖ} QCoh(X)` for a prestack `Y` over `k`: the right Kan
extension of `QCoh*_{Sch^aft_k}` along the inclusion of schemes almost of finite type into
`PreStk_{/Spec k}`, evaluated at `Y`, i.e. the limit over the `k`-maps `X → Y` from schemes
almost of finite type.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def qcohRanSchAft (k : Type u) [Field k]
    (Y : Over (Scheme.toPrestack.obj (Spec (CommRingCat.of k)))) : SSet.{u + 1} :=
  Q.qcohRanOver (schAftIncl k) Y

/-- The pullback `f^* : QCoh~(Y) → QCoh~(Y')` along a `k`-map `f : Y' → Y` of prestacks over `k`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, unnumbered.
Catalogue: rt-def-right-kan-extension-prestacks. -/
def qcohRanSchAftPullback (k : Type u) [Field k]
    {Y Y' : Over (Scheme.toPrestack.obj (Spec (CommRingCat.of k)))} (f : Y' ⟶ Y) :
    Q.qcohRanSchAft k Y ⟶ Q.qcohRanSchAft k Y' :=
  Q.qcohRanOverPullback (schAftIncl k) f

variable {Q} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- The diagram `(S, y) ↦ Γ(S, C) = C_{S,y}`, `g ↦` the transition, on `(Aff/Y)ᵒᵖ`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §1.2.1, prose.
Catalogue: rt-con-global-sections-sheaf-categories-prestack. -/
def PresheafOfCategories.diagram (C : Q.PresheafOfCategories Y) : Y.Elements ⥤ SSet.{u + 1} where
  obj i := (C.obj i).cat.carrier
  map g := C.map g
  map_id := C.map_id
  map_comp := C.map_comp

/-- `Γ(Z, C) = lim_{S ∈ Aff/Z} Γ(S, C)`, the global sections over `f : Z → Y` of a presheaf of
categories `C` over `Y`: the right Kan extension of `S ↦ Γ(S, C) = C_{S, f z}` from affines.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §1.2.1, prose.
Catalogue: rt-con-global-sections-sheaf-categories-prestack. -/
def PresheafOfCategories.globalSections (C : Q.PresheafOfCategories Y)
    {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Z ⟶ Y) : SSet.{u + 1} :=
  SSet.markedLimit (CategoryOfElements.map f ⋙ C.diagram)

/-- The restriction `Γ(Z, C) → Γ(Z', C)` along `g : Z' → Z` over `Y`: restriction of the limit along
`CategoryOfElements.map g`, `(S, z') ↦ (S, g z')`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §1.2.1, prose.
Catalogue: rt-con-global-sections-sheaf-categories-prestack. -/
def PresheafOfCategories.globalSectionsRestrict (C : Q.PresheafOfCategories Y)
    {Z Z' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Z ⟶ Y) (g : Z' ⟶ Z) :
    C.globalSections f ⟶ C.globalSections (g ≫ f) :=
  SSet.markedLimit.restrict (CategoryOfElements.map g) _

end AffineQCoh

/-- Morphisms of finite type (locally of finite type and quasi-compact).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.7.1, unnumbered.
Catalogue: rt-def-sheaves-scheme-infinite-type-2. -/
def Scheme.finiteType : MorphismProperty Scheme.{u} :=
  fun _ _ f => LocallyOfFiniteType f ∧ QuasiCompact f

/-- `Sch^ft_k`, schemes of finite type over `k` with all `k`-morphisms.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.7.1, unnumbered.
Catalogue: rt-def-sheaves-scheme-infinite-type-2. -/
abbrev SchFt (k : Type u) [Field k] := Scheme.finiteType.{u}.Over ⊤ (Spec (CommRingCat.of k))

/-- `SHV_*(X) = lim_{X → U} SHV(U)` over finite type `U` under a `k`-scheme `X` (of infinite type),
transitions `f_*`: the right Kan extension of `Shv : U ↦ SHV(U)`, `f ↦ f_*`, along
`Sch^ft_k ⊆ Sch_k`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.7.1, unnumbered.
Catalogue: rt-def-sheaves-scheme-infinite-type-2. -/
def starSheaves (k : Type u) [Field k] (Shv : SchFt k ⥤ SSet.{u + 1})
    (X : Over (Spec (CommRingCat.of k))) : SSet.{u + 1} :=
  SSet.markedLimit (StructuredArrow.proj X (MorphismProperty.Over.forget _ ⊤ _) ⋙ Shv)

end AlgebraicGeometry

end

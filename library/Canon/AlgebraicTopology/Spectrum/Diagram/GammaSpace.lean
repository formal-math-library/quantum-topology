import Canon.AlgebraicTopology.ModelCategory.TopCat
import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Mathlib.CategoryTheory.Adjunction.Whiskering

universe u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  PointedTop

noncomputable section

namespace CategoryTheory

/-- Auxiliary: all functors `Y : D → S*` to pointed simplicial sets, with no condition at a base
object of `D`. These are the `D`-ssets when `D` is given as an unbased category (its base object
implicitly adjoined); for a based `D` the category is larger than `DS*` (for `D = F` it holds the
constant functor at `S⁰`), and the `D`-ssets are `BasedDiagramSSet`. Here `D` is a plain
category: no continuous or simplicial enrichment of `D` is asked.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose
(auxiliary; the printed notion is BasedDiagramSSet).
Catalogue: ht-def-d-ssets-and-d-spectra-over-s-d-of-simplicial-sets-and-of-spa. -/
abbrev DiagramSSet (D : Type u₁) [Category.{v₁} D] := D ⥤ PointedSSet.{u}

/-- A `D`-sset: a functor `Y : D → S*` to pointed simplicial sets that carries the base object of
`D` to the base object `∗` of `S*` (part of the word ⸤functor⸥ between based categories); these
form `DS*`, a full subcategory of `D ⥤ S*`. For `base = some b`, `D` is based at `b` and `Y(b)` is
a point in each degree; for `base = none`, `D` is given as an unbased category, its base object
implicitly adjoined, and no condition is imposed. Ours: the base object is a datum `b : D`; that it
is initial and terminal in `D` is not asked. For `D = F` based at `0₊` these are the F-ssets
`GammaSSet`: the two types are equal.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose;
§1, unnumbered, prose (based categories and functors).
Catalogue: ht-def-d-ssets-and-d-spectra-over-s-d-of-simplicial-sets-and-of-spa. -/
abbrev BasedDiagramSSet (D : Type u₁) [Category.{v₁} D] (base : Option D) :=
  ObjectProperty.FullSubcategory fun Y : DiagramSSet.{u} D =>
    ∀ b ∈ base, ∀ q, Subsingleton ((Y.obj b).right.obj q)

section Spectrum

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {V : Type u₂} [Category.{v₂} V] [CartesianMonoidalCategory V]

/-- A `D`-spectrum over a pointed lax monoidal `R : D ⥤ V` (`S_D`, `V = SSet`: `DS[S*]`;
`T S_D`, `V = TopCat`: `DS[T]`): a `D`-spectrum `σ : X(d) × R(e) → X(d ⊗ e)` over `R` with
natural basepoints `∗ → X(d)` such that `σ(∗, s) = ∗` and `σ(x, ∗) = ∗` (`r` the basepoints of
`R`), i.e. `σ` is a based map `X(d) ∧ R(e) → X(d ⊗ e)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-d-ssets-and-d-spectra-over-s-d-of-simplicial-sets-and-of-spa. -/
structure PointedDiagramSpectrum (R : D ⥤ V) [R.LaxMonoidal]
    (r : (Functor.const D).obj (𝟙_ V) ⟶ R) extends DiagramSpectrum R where
  /-- The basepoints `∗ → X(d)`, natural in `d`. -/
  pt : (Functor.const D).obj (𝟙_ V) ⟶ X
  /-- `σ(∗, s) = ∗`. -/
  σ_pt_left : ∀ d e : D, pt.app d ▷ R.obj e ≫ σ d e = toUnit _ ≫ pt.app (d ⊗ e)
  /-- `σ(x, ∗) = ∗`. -/
  σ_pt_right : ∀ d e : D, X.obj d ◁ r.app e ≫ σ d e = toUnit _ ≫ pt.app (d ⊗ e)

namespace PointedDiagramSpectrum

variable {R : D ⥤ V} [R.LaxMonoidal] {r : (Functor.const D).obj (𝟙_ V) ⟶ R}

/-- A map of `D`-spectra: a based map of `D`-objects commuting with the actions `σ`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-d-ssets-and-d-spectra-over-s-d-of-simplicial-sets-and-of-spa. -/
@[ext]
structure Hom (M N : PointedDiagramSpectrum R r) where
  /-- The underlying map of `D`-objects. -/
  hom : M.X ⟶ N.X
  /-- `hom` commutes with the actions. -/
  comm : ∀ d e : D, M.σ d e ≫ hom.app (d ⊗ e) = hom.app d ▷ R.obj e ≫ N.σ d e
  /-- `hom` preserves the basepoints. -/
  pt_comm : M.pt ≫ hom = N.pt

/-- The category `DS[V]` of `D`-spectra over `R`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-d-ssets-and-d-spectra-over-s-d-of-simplicial-sets-and-of-spa. -/
instance : Category (PointedDiagramSpectrum R r) where
  Hom := Hom
  id M := ⟨𝟙 M.X, fun d e => by
    simp only [NatTrans.id_app, id_whiskerRight, Category.id_comp, Category.comp_id],
    Category.comp_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, fun d e => by
    simp only [NatTrans.comp_app, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (f.comm d e), g.comm], by rw [← Category.assoc, f.pt_comm, g.pt_comm]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end PointedDiagramSpectrum

end Spectrum

/-- The levelwise adjunction `T ⊣ S` between `D`-ssets and based `D`-spaces: levelwise pointed
realization `|−|` and pointed singular complex, whiskered from `pointedSSetTopAdj`. Stated on all
functors `D → S*` (`DiagramSSet`): the `D`-ssets when `D` is given unbased; for a based `D` it is
not restricted to `BasedDiagramSSet` and to based `D`-spaces with a point at the base object.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-levelwise-s-and-t-functors-between-d-spectra-of-spaces-and-o. -/
def DiagramSSet.realizationAdj (D : Type u₁) [Category.{v₁} D] :
    (Functor.whiskeringRight D _ _).obj PointedSSet.toTop.{u} ⊣
      (Functor.whiskeringRight D _ _).obj TopCat.toPointedSSet.{u} :=
  Adjunction.whiskerRight D pointedSSetTopAdj

section Change

open Functor.LaxMonoidal

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {V : Type u₂} [Category.{v₂} V] [CartesianMonoidalCategory V]
  {V' : Type u₃} [Category.{v₃} V'] [CartesianMonoidalCategory V']

namespace PointedDiagramSpectrum

/-- The basepoints `∗ → G(∗) → G(R(d))` of `R ⋙ G`, for basepoints `r` of `R` and `G` lax monoidal.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-levelwise-s-and-t-functors-between-d-spectra-of-spaces-and-o. -/
def mapPt (G : V ⥤ V') [G.LaxMonoidal] {R : D ⥤ V} (r : (Functor.const D).obj (𝟙_ V) ⟶ R) :
    (Functor.const D).obj (𝟙_ V') ⟶ R ⋙ G where
  app d := ε G ≫ G.map (r.app d)
  naturality d d' f := by
    have h : r.app d' = r.app d ≫ R.map f := by simpa using r.naturality f
    simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map, h,
      Functor.map_comp, Category.id_comp, Functor.comp_map, Category.assoc]

/-- Levelwise application of a monoidal functor `G : V ⥤ V'` to `D`-spectra: `X ↦ G ∘ X` with
action `G(X(d)) × G(R(e)) ≅ G(X(d) × R(e)) → G(X(d ⊗ e))`, over `R ⋙ G`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-levelwise-s-and-t-functors-between-d-spectra-of-spaces-and-o. -/
def postcomp (G : V ⥤ V') [G.Monoidal] (R : D ⥤ V) [R.LaxMonoidal]
    (r : (Functor.const D).obj (𝟙_ V) ⟶ R) :
    PointedDiagramSpectrum R r ⥤ PointedDiagramSpectrum (R ⋙ G) (mapPt G r) where
  obj M :=
    have hG : ∀ {Z : V'} (f g : Z ⟶ G.obj (𝟙_ V)), f = g := fun f g => by
      simpa using congrArg (· ≫ ε G) (toUnit_unique (f ≫ Functor.OplaxMonoidal.η G)
        (g ≫ Functor.OplaxMonoidal.η G))
    { X := M.X ⋙ G
      σ d e := μ G _ _ ≫ G.map (M.σ d e)
      σ_naturality_left f e := by
        simp only [Functor.comp_obj, Functor.comp_map, μ_natural_left_assoc, ← G.map_comp,
          M.σ_naturality_left]
        simp only [G.map_comp, Category.assoc]
      σ_naturality_right d _ _ g := by
        simp only [Functor.comp_obj, Functor.comp_map, μ_natural_right_assoc, ← G.map_comp,
          M.σ_naturality_right]
        simp only [G.map_comp, Category.assoc]
      unit d := by
        simp only [Functor.comp_obj, comp_ε, Functor.comp_map, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, μ_natural_right_assoc, ← G.map_comp, M.unit,
          Functor.LaxMonoidal.right_unitality]
      assoc d e f := by
        have h := congrArg G.map (M.assoc d e f)
        simp only [G.map_comp] at h
        simp only [Functor.comp_obj, comp_μ, Functor.comp_map, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_left_assoc,
          μ_natural_right_assoc, h]
        rw [associativity_assoc]
      pt := mapPt G M.pt
      σ_pt_left d e := by
        have h := congrArg G.map (M.σ_pt_left d e)
        simp only [G.map_comp] at h
        simp only [mapPt, Functor.comp_obj, Functor.const_obj_obj, comp_whiskerRight,
          Category.assoc, μ_natural_left_assoc, h]
        simp only [← Category.assoc]
        exact congrArg (· ≫ G.map (M.pt.app (d ⊗ e))) (hG _ _)
      σ_pt_right d e := by
        have h := congrArg G.map (M.σ_pt_right d e)
        simp only [G.map_comp] at h
        simp only [mapPt, Functor.comp_obj, Functor.const_obj_obj,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, h]
        simp only [← Category.assoc]
        exact congrArg (· ≫ G.map (M.pt.app (d ⊗ e))) (hG _ _) }
  map φ :=
    { hom := Functor.whiskerRight φ.hom G
      comm d e := by
        simp only [Functor.comp_obj, Functor.whiskerRight_app, Category.assoc, ← G.map_comp,
          φ.comm, μ_natural_left_assoc]
      pt_comm := by
        ext d
        rw [NatTrans.comp_app, Functor.whiskerRight_app]
        simp only [mapPt, Category.assoc, ← G.map_comp, ← NatTrans.comp_app, φ.pt_comm] }
  map_id M := Hom.ext (by ext d; exact G.map_id _)
  map_comp φ ψ := Hom.ext (by ext d; exact G.map_comp _ _)

/-- Restriction of `D`-spectra along a monoidal map `ν : R' → R` of pointed lax monoidal functors
(`r' ≫ ν = r`): the action becomes `X(d) × R'(e) → X(d) × R(e) → X(d ⊗ e)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-levelwise-s-and-t-functors-between-d-spectra-of-spaces-and-o. -/
def restrict {R R' : D ⥤ V} [R.LaxMonoidal] [R'.LaxMonoidal]
    {r : (Functor.const D).obj (𝟙_ V) ⟶ R} {r' : (Functor.const D).obj (𝟙_ V) ⟶ R'}
    (ν : R' ⟶ R) [NatTrans.IsMonoidal ν] (hν : r' ≫ ν = r) :
    PointedDiagramSpectrum R r ⥤ PointedDiagramSpectrum R' r' where
  obj M :=
    { X := M.X
      σ d e := M.X.obj d ◁ ν.app e ≫ M.σ d e
      σ_naturality_left f e := by
        rw [← whisker_exchange_assoc, M.σ_naturality_left, Category.assoc]
      σ_naturality_right d _ _ g := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ν.naturality,
          MonoidalCategory.whiskerLeft_comp_assoc, M.σ_naturality_right, Category.assoc]
      unit d := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, NatTrans.IsMonoidal.unit,
          M.unit]
      assoc d e f := by
        have h := M.assoc d e f
        simp only [comp_whiskerRight, Category.assoc]
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, h,
          ← MonoidalCategory.whiskerLeft_comp_assoc,
          NatTrans.IsMonoidal.tensor]
        simp only [tensorHom_def, associator_naturality_middle_assoc,
          associator_naturality_right_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        congr 1
        simp only [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]
      pt := M.pt
      σ_pt_left d e := by
        rw [← whisker_exchange_assoc, M.σ_pt_left, ← Category.assoc, toUnit_unique (_ ≫ _)]
      σ_pt_right d e := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← NatTrans.comp_app, hν, M.σ_pt_right] }
  map φ :=
    { hom := φ.hom
      comm d e := by
        rw [Category.assoc, φ.comm, ← whisker_exchange_assoc]
      pt_comm := φ.pt_comm }

/-- The levelwise singular complex `S : DS[T] → DS[S*]` on `D`-spectra over `R : D ⥤ TopCat`
(pointed lax monoidal): `X ↦ Sing ∘ X` over `R ⋙ Sing`, `Sing` monoidal as it preserves products;
compose with `restrict ν` along a monoidal `ν : S_D → Sing ∘ R` (MMSS: `ν : S_D → S T S_D`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-levelwise-s-and-t-functors-between-d-spectra-of-spaces-and-o. -/
noncomputable abbrev singular (R : D ⥤ TopCat.{u}) [R.LaxMonoidal]
    (r : (Functor.const D).obj (𝟙_ TopCat.{u}) ⟶ R) :
    PointedDiagramSpectrum R r ⥤
      PointedDiagramSpectrum (R ⋙ TopCat.toSSet) (mapPt TopCat.toSSet r) :=
  postcomp TopCat.toSSet R r

end PointedDiagramSpectrum

end Change

end CategoryTheory

/-- A finite based set `A` as a discrete based space, an object of `W` (its points are 0-cells).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §18, unnumbered, prose.
Catalogue: ht-con-forgetful-functor-u-and-prolongation-functor-p-between-f-spa. -/
def FinBasedSet.toFiniteCW : FinBasedSet ⥤ FiniteCW.{0} where
  obj A := ⟨@PointedTop.mk A.obj.X ⊥ A.obj.point, by
    let _ : TopologicalSpace A.obj.X := ⊥
    have _ : DiscreteTopology A.obj.X := ⟨rfl⟩
    have _ : Finite A.obj.X := A.property
    refine ⟨inferInstance, Topology.CWComplex.ofDiscreteTopology, ?_⟩
    refine { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩,
             finite_cell := fun n => ?_ }
    · cases n with
      | zero => omega
      | succ m => exact (inferInstance : IsEmpty PEmpty.{1})
    · cases n with
      | zero => exact (inferInstance : Finite (Set.univ : Set A.obj.X))
      | succ m => exact (inferInstance : Finite PEmpty.{1})⟩
  map f := ObjectProperty.homMk ⟨@ContinuousMap.mk _ _ ⊥ ⊥ f.hom.toFun continuous_bot,
    f.hom.map_point⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The category `WT` of W-spaces: continuous functors `W → T`, natural transformations.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §18, unnumbered, prose.
Catalogue: ht-con-forgetful-functor-u-and-prolongation-functor-p-between-f-spa. -/
abbrev WSpace : Type 1 :=
  InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0}) (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))

/-- `U = U_F : WT → FT`, restriction of a W-space to the finite based sets: `(UX)(A) = X(A)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §18, unnumbered, prose.
Catalogue: ht-con-forgetful-functor-u-and-prolongation-functor-p-between-f-spa. -/
def WSpace.toGammaSpace : WSpace ⥤ GammaSpace.{0} where
  obj X := ⟨FinBasedSet.toFiniteCW ⋙ ContinuousFunctorOn.toFunctor X ⋙ toPointedTopCat ⋙
      Under.forget _, ⟨⟨⟨(ContinuousFunctorOn.toFunctor X).obj
        (FinBasedSet.toFiniteCW.obj (FinBasedSet.plus 0)) |>.base⟩, fun x => by
      have h := congrArg (fun φ => φ.1 x) (ContinuousFunctorOn.map_const X
        (FinBasedSet.toFiniteCW.obj (FinBasedSet.plus 0)) (FinBasedSet.toFiniteCW.obj
          (FinBasedSet.plus 0)))
      rw [show ObjectProperty.homMk (const _ _) = 𝟙 (FinBasedSet.toFiniteCW.obj
          (FinBasedSet.plus 0)) from ObjectProperty.hom_ext _ (Subtype.ext (ContinuousMap.ext
            fun a => Subsingleton.elim (α := Option (Fin 0)) _ _)),
        CategoryTheory.Functor.map_id] at h
      exact h⟩⟩⟩
  map α := ObjectProperty.homMk (Functor.whiskerLeft FinBasedSet.toFiniteCW
    (Functor.whiskerRight α.hom (toPointedTopCat ⋙ Under.forget _)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `U_P : WT → P`, the underlying prespectrum `{X(Sⁿ)}` of a W-space (assembly structure maps).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §18, unnumbered, prose.
Catalogue: ht-con-forgetful-functor-u-and-prolongation-functor-p-between-f-spa. -/
def WSpace.toPrespectrum (hS : ∀ n, IsFiniteCW ((MatrixGroupSpectrum.sphere ℝ).level n)) :
    WSpace ⥤ MatrixGroupSpectrum.{0} ℝ MatrixGroupSpectrum.natGroup where
  obj X := MatrixGroupSpectrum.toPrespectrum.obj (MatrixGroupSpectrum.evS X hS)
  map α := MatrixGroupSpectrum.toPrespectrum.map (MatrixGroupSpectrum.evSMap α.hom hS)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The based map `0₊ → A` (the only one: `0₊` is a zero object of `F`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-functorial-cofibrant-approximation-of-an-f-space-via-its-sin. -/
def FinBasedSet.fromZero (A : FinBasedSet) : FinBasedSet.plus 0 ⟶ A :=
  ObjectProperty.homMk ⟨fun _ => A.obj.point, rfl⟩

/-- An F-sset: a functor `Y : F → S*` with `Y(0₊) = ∗` (based functors, `0₊` a zero object).
It is `BasedDiagramSSet FinBasedSet (some 0₊)`, the `D`-ssets for `D = F` based at `0₊`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, (19.7).
Catalogue: ht-con-simplicial-prolongation-functor-p-s-and-its-comparison-with. -/
abbrev GammaSSet : Type 1 := ObjectProperty.FullSubcategory fun Y : FinBasedSet ⥤ PointedSSet.{0} =>
  ∀ q, Subsingleton ((Y.obj (FinBasedSet.plus 0)).right.obj q)

namespace GammaSpace

/-- The prolongation `P : FT → WT`, the left adjoint of `U` (assumed to exist).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §18, unnumbered, prose.
Catalogue: ht-con-forgetful-functor-u-and-prolongation-functor-p-between-f-spa. -/
def prolongationW [WSpace.toGammaSpace.IsRightAdjoint] : GammaSpace.{0} ⥤ WSpace :=
  WSpace.toGammaSpace.leftAdjoint

/-- An F-space as a based functor `F → Top*`: `X(A)` based at the image of the point `X(0₊)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-functorial-cofibrant-approximation-of-an-f-space-via-its-sin. -/
def toUnder : GammaSpace.{u} ⥤ FinBasedSet ⥤ Under (TopCat.of PUnit.{u + 1}) where
  obj X := X.obj.toUnder (TopCat.of PUnit)
    (fun A => TopCat.ofHom (ContinuousMap.const _
      (X.obj.map (FinBasedSet.fromZero A) X.property.some.default)))
    fun {A B} g => by
      ext
      refine (ConcreteCategory.congr_hom (X.obj.map_comp (FinBasedSet.fromZero A) g).symm
        _).trans (congrArg (fun f => X.obj.map f X.property.some.default) ?_)
      refine ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun a => ?_))
      obtain rfl : a = none := Subsingleton.elim (α := Option (Fin 0)) _ _
      exact g.hom.map_point
  map {X Y} φ :=
    { app A := Under.homMk (φ.hom.app A) (by
        ext
        change φ.hom.app A (X.obj.map (FinBasedSet.fromZero A) _) =
          Y.obj.map (FinBasedSet.fromZero A) _
        rw [← ConcreteCategory.comp_apply, φ.hom.naturality, ConcreteCategory.comp_apply]
        exact congrArg _ (@Subsingleton.elim _ Y.property.some.instSubsingleton _ _))
      naturality _ _ g := Under.UnderMorphism.ext (φ.hom.naturality g) }

end GammaSpace

/-- The levelwise realization `T : F-ssets → F-spaces`, `(TY)(A) = |Y(A)|` (basepoint forgotten;
`|Y(0₊)| = |∗|` is a point).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-functorial-cofibrant-approximation-of-an-f-space-via-its-sin. -/
def GammaSSet.realization : GammaSSet ⥤ GammaSpace.{0} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
      (Functor.whiskeringRight _ _ _).obj (Under.forget _ ⋙ SSet.toTop.{0})) fun Y => by
    have : ∀ q, IsIso ((Y.obj.obj (FinBasedSet.plus 0)).hom.app q) := fun q =>
      (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl,
        fun y => ⟨PUnit.unit, (Y.property q).elim _ _⟩⟩
    have : IsIso (Y.obj.obj (FinBasedSet.plus 0)).hom := NatIso.isIso_of_isIso_app _
    exact ⟨(TopCat.homeoOfIso ((SSet.toTop.mapIso
      (asIso (Y.obj.obj (FinBasedSet.plus 0)).hom)).symm ≪≫
        SSet.toTopTensorUnitIso)).toEquiv.unique⟩

/-- The levelwise singular complex `S : F-spaces → F-ssets`, `(SX)(A) = Sing X(A)` based at the
image of `X(0₊)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-functorial-cofibrant-approximation-of-an-f-space-via-its-sin. -/
def GammaSpace.singular : GammaSpace.{0} ⥤ GammaSSet :=
  ObjectProperty.lift _ (GammaSpace.toUnder ⋙
      (Functor.whiskeringRight _ _ _).obj TopCat.toPointedSSet.{0}) fun X q => by
    have := (X.property.some : Unique _)
    exact ⟨fun a b => (TopCat.toSSetObjEquiv (X.obj.obj (FinBasedSet.plus 0)) q).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- The counit `ρ : TSX → X`, `|Sing X(A)| → X(A)`, of the levelwise `T ⊣ S` on F-spaces.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-functorial-cofibrant-approximation-of-an-f-space-via-its-sin. -/
def GammaSSet.realizationCounit :
    GammaSpace.singular ⋙ GammaSSet.realization ⟶ 𝟭 GammaSpace.{0} where
  app X := ObjectProperty.homMk
    { app A := sSetTopAdj.counit.app (X.obj.obj A)
      naturality _ _ g := sSetTopAdj.counit.naturality (X.obj.map g) }
  naturality _ _ φ := ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun A => sSetTopAdj.counit.naturality (φ.hom.app A)))

namespace GammaSpace

/-- `Kⁿ = S*(n₊, K)` levelwise, `(Kⁿ)_q` the based maps `n₊ → K_q`; contravariant in `n₊`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, (19.7).
Catalogue: ht-con-simplicial-prolongation-functor-p-s-and-its-comparison-with. -/
def powersSSet : PointedSSet.{0} ⥤ FinBasedSet.Skelᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj m :=
        { obj q := {f : (FinBasedSet.plus m.unop).obj.X → K.right.obj q //
            f (FinBasedSet.plus m.unop).obj.point = K.hom.app q PUnit.unit}
          map g := ↾fun f => ⟨fun a => K.right.map g (f.1 a), (congrArg (K.right.map g) f.2).trans
            (ConcreteCategory.congr_hom (K.hom.naturality g) PUnit.unit).symm⟩
          map_id q := by ext f a; exact K.right.map_id_apply q (f.1 a)
          map_comp g h := by ext f a; exact K.right.map_comp_apply g h (f.1 a) }
      map α :=
        { app q := ↾fun f => ⟨fun a => f.1 (α.unop.hom.hom.toFun a),
            (congrArg f.1 α.unop.hom.hom.map_point).trans f.2⟩ } }
  map g :=
    { app m :=
        { app q := ↾fun f => ⟨fun a => g.right.app q (f.1 a), (congrArg (g.right.app q) f.2).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (Under.w g) q) PUnit.unit)⟩
          naturality q q' h := by ext f a; exact g.right.naturality_apply h (f.1 a) } }

/-- The simplicial prolongation `P^{S*} : F-ssets → (S* → S*)`,
`(P^{S*}Y)(K) = ∫^{n₊ ∈ F} Y(n₊) × Kⁿ` (a coend over the skeleton of `F`, formed in `SSet`),
functorial in `Y` and `K` and based at the class of the `n = 0` summand `Y(0₊) × K⁰ = ∗`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, (19.7).
Catalogue: ht-con-simplicial-prolongation-functor-p-s-and-its-comparison-with. -/
def simplicialProlongation : GammaSSet ⥤ PointedSSet.{0} ⥤ PointedSSet.{0} :=
  let Z : GammaSSet ⥤ FinBasedSet.Skel ⥤ SSet.{0} := ObjectProperty.ι _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (inducedFunctor FinBasedSet.plus) ⋙
    (Functor.whiskeringRight _ _ _).obj (Under.forget _)
  let B : (FinBasedSet.Skelᵒᵖ ⥤ SSet.{0}) ⥤ (FinBasedSet.Skel ⥤ SSet.{0}) ⥤
      FinBasedSet.Skelᵒᵖ ⥤ FinBasedSet.Skel ⥤ SSet.{0} :=
    Functor.whiskeringLeft₂ SSet.{0} ⋙ (Functor.whiskeringRight _ _ _).obj
      ((evaluation _ _).obj (curriedTensor SSet.{0}).flip)
  let F : GammaSSet ⥤ PointedSSet.{0} ⥤ SSet.{0} := (powersSSet ⋙ B ⋙
    (Functor.whiskeringLeft _ _ _).obj Z ⋙
      (Functor.whiskeringRight _ _ _).obj (coendFunctor FinBasedSet.Skel SSet.{0})).flip
  let pt0 (K : PointedSSet.{0}) : 𝟙_ SSet.{0} ⟶ (powersSSet.obj K).obj (Opposite.op (0 : ℕ)) :=
    { app q := ↾fun _ => ⟨fun _ => K.hom.app q PUnit.unit, rfl⟩
      naturality q q' g := by
        ext x
        exact Subtype.ext (funext fun _ =>
          (ConcreteCategory.congr_hom (K.hom.naturality g) PUnit.unit)) }
  Functor.curry.obj (Functor.toUnder (Functor.uncurry.obj F) (𝟙_ SSet.{0})
    (fun P => (lift (P.1.obj.obj (FinBasedSet.plus 0)).hom (pt0 P.2) :
      _ ⟶ (P.1.obj.obj (FinBasedSet.plus 0)).right ⊗ _) ≫
        coend.ι ((B.obj (powersSSet.obj P.2)).obj (Z.obj P.1)) (show FinBasedSet.Skel from (0 : ℕ)))
    fun {P P'} f => by
      dsimp only [F, Functor.uncurry_obj_map, Functor.flip_map_app, Functor.flip_obj_map,
        Functor.comp_map, Functor.comp_obj, Functor.whiskeringRight_obj_map,
        Functor.whiskeringLeft_obj_map, Functor.whiskeringRight_obj_obj,
        Functor.whiskeringLeft_obj_obj, coendFunctor_map, Functor.whiskerRight_app,
        Functor.whiskerLeft_app, coendFunctor_obj]
      erw [Category.assoc, coend.ι_map_assoc, coend.ι_map]
      erw [← Category.assoc, ← Category.assoc]
      congr 1
      ext q x
      have hK : ∀ u v : ((powersSSet.obj P'.2).obj (Opposite.op (0 : ℕ))).obj q, u = v :=
        fun u v => Subtype.ext (funext fun a => by
          obtain rfl : a = none := Subsingleton.elim (α := Option (Fin 0)) _ _
          exact u.2.trans v.2.symm)
      exact Prod.ext (@Subsingleton.elim _ (P'.1.property q) _ _) (hK _ _))

/-- `ξ = ρ ∘ Tγ : TCSX → X` for a functorial approximation `γ : C → Id` of F-ssets and an
F-space `X`, `ρ` the counit of the levelwise `T ⊣ S`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-con-functorial-cofibrant-approximation-of-an-f-space-via-its-sin. -/
def cofibrantApproxOfSingular (C : GammaSSet ⥤ GammaSSet) (γ : C ⟶ 𝟭 _) :
    singular ⋙ C ⋙ GammaSSet.realization ⟶ 𝟭 GammaSpace.{0} :=
  Functor.whiskerLeft _ (Functor.whiskerRight γ _) ≫ GammaSSet.realizationCounit

/-- The level equivalences of F-spaces: `f(A)` a weak homotopy equivalence for every `A` (the
level equivalences relative to all of `F`, for the weak homotopy equivalences of spaces).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.1.
Catalogue: ht-def-isomorphisms-stable-equivalences-and-the-stable-model-struct. -/
def levelEquivalences : MorphismProperty GammaSpace.{0} :=
  letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨TopCat.weakHomotopyEquivalences⟩
  levelEquivalencesOn
    (fun A : FinBasedSet => ObjectProperty.ι _ ⋙ (evaluation FinBasedSet TopCat.{0}).obj A) Set.univ

/-- The level fibrations of F-spaces: `f(A)` a Serre fibration for every `A` (relative to all of
`F`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.1.
Catalogue: ht-def-isomorphisms-stable-equivalences-and-the-stable-model-struct. -/
def levelFibrations : MorphismProperty GammaSpace.{0} :=
  letI : CategoryWithFibrations TopCat.{0} := ⟨fun _ _ f => TopCat.IsSerreFibration f⟩
  levelFibrationsOn
    (fun A : FinBasedSet => ObjectProperty.ι _ ⋙ (evaluation FinBasedSet TopCat.{0}).obj A) Set.univ

/-- The q-cofibrations: left lifting against the level acyclic fibrations (relative to all of
`F`, for weak homotopy equivalences and Serre fibrations of spaces).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.1.
Catalogue: ht-def-isomorphisms-stable-equivalences-and-the-stable-model-struct. -/
def qCofibrations : MorphismProperty GammaSpace.{0} :=
  letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨TopCat.weakHomotopyEquivalences⟩
  letI : CategoryWithFibrations TopCat.{0} := ⟨fun _ _ f => TopCat.IsSerreFibration f⟩
  qCofibrationsOn
    (fun A : FinBasedSet => ObjectProperty.ι _ ⋙ (evaluation FinBasedSet TopCat.{0}).obj A) Set.univ

end GammaSpace

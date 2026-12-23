import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Classes
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Products.Basic

universe v v' u u'

open CategoryTheory Limits Opposite CategoryTheory.Prod CategoryTheory.Bicategory

namespace CategoryTheory

section NotationPlumbing

/-- Objectwise classes of natural transformations contain identities and are closed under
composition.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
instance MorphismProperty.isMultiplicative_functorCategory {D : Type u'} [Category.{v'} D]
    (W : MorphismProperty D) [W.IsMultiplicative] (L : Type*) [Category L] :
    (W.functorCategory L).IsMultiplicative where
  id_mem _ _ := W.id_mem _
  comp_mem _ _ hf hg x := W.comp_mem _ _ (hf x) (hg x)

end NotationPlumbing

/-- The 1-full subcategory of `D` on the objects satisfying `P`, with the morphisms in `W`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
abbrev OneFullSubcategory {D : Type u'} [Category.{v'} D] (W : MorphismProperty D)
    [W.IsMultiplicative] (P : ObjectProperty D) :=
  ObjectProperty.FullSubcategory fun X : WideSubcategory W => P X.obj

/-- The half-grid shape `([n] × [n]ᵒᵖ)^{≥dgnl}`: the pairs `(i, j)` with `i ≤ j`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
abbrev HalfGridShape (n : ℕ) :=
  ObjectProperty.FullSubcategory fun x : Fin (n + 1) × (Fin (n + 1))ᵒᵖ => x.1 ≤ x.2.unop

namespace HalfGridShape

variable (n : ℕ)

/-- The box `[a 0, a 1] × [b 0, b 1]ᵒᵖ` inside the half grid, for `a k ≤ b l`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
def box (a b : Fin 2 →o Fin (n + 1)) (h : ∀ k l, a k ≤ b l) :
    Fin 2 × (Fin 2)ᵒᵖ ⥤ HalfGridShape n :=
  ObjectProperty.lift _ (a.monotone.functor.prod b.monotone.functor.op) fun x => h x.1 x.2.unop

/-- The horizontal morphisms `(i, j) → (i, j')` of the half grid.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
def horizontal : MorphismProperty (HalfGridShape n) := fun x y _ => x.obj.1 = y.obj.1

/-- The column projection `(i, j) ↦ j`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.3.
Catalogue: ht-con-the-functor-2-9-embedding-admissible-n-strings-into-half-gri. -/
def proj : HalfGridShape n ⥤ (Fin (n + 1))ᵒᵖ := ObjectProperty.ι _ ⋙ Prod.snd _ _

/-- The functor of half-grid shapes induced by `θ : [m] → [n]` in `Δ`, `(i, j) ↦ (θ i, θ j)`: the
restriction of `θ × θᵒᵖ`, which preserves `i ≤ j`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
def map {m k : ℕ} (θ : Fin (m + 1) →o Fin (k + 1)) : HalfGridShape m ⥤ HalfGridShape k :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ θ.monotone.functor.prod θ.monotone.functor.op)
    fun x => θ.monotone x.property

end HalfGridShape

namespace CorrespondenceClasses

variable {C : Type u} [Category.{v} C] (K : CorrespondenceClasses C) {I J : Type*} [Category I]
  [Category J]

/-- A Cartesian grid: vertical maps in `vert`, horizontal maps in `horiz`, and every square
`c (i₀, j₁) → c (i₀, j₀), c (i₁, j₁) → c (i₁, j₀)` Cartesian (the objects of `Grid_{m,n}(C)`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.3.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.1.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al.
Catalogue: ht-con-bi-simplicial-1-category-of-cartesian-grids-grid-c-adm-vert. -/
structure IsCartesianGrid (c : I × Jᵒᵖ ⥤ C) : Prop where
  vert_mem {i₀ i₁ : I} (f : i₀ ⟶ i₁) (j : Jᵒᵖ) : K.vert (c.map (f ×ₘ 𝟙 j))
  horiz_mem (i : I) {j₀ j₁ : J} (g : j₀ ⟶ j₁) : K.horiz (c.map (𝟙 i ×ₘ g.op))
  isPullback {i₀ i₁ : I} {j₀ j₁ : J} (f : i₀ ⟶ i₁) (g : j₀ ⟶ j₁) :
    IsPullback (c.map (𝟙 i₀ ×ₘ g.op)) (c.map (f ×ₘ 𝟙 (op j₁))) (c.map (f ×ₘ 𝟙 (op j₀)))
      (c.map (𝟙 i₁ ×ₘ g.op))

variable {K}

/-- Precomposition with `u × vᵒᵖ` preserves Cartesian grids (the restriction of `Grid_{●,●}` along
`Δ × Δ`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.3.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
private theorem IsCartesianGrid.prod_comp {c : I × Jᵒᵖ ⥤ C} (hc : K.IsCartesianGrid c)
    {I' J' : Type*} [Category I'] [Category J'] (u : I' ⥤ I) (w : J' ⥤ J) :
    K.IsCartesianGrid (u.prod w.op ⋙ c) where
  vert_mem f j := by
    change K.vert (c.map (u.map f ×ₘ (w.map (𝟙 j.unop)).op))
    rw [Functor.map_id]
    exact hc.vert_mem _ _
  horiz_mem i {_ _} g := by
    change K.horiz (c.map (u.map (𝟙 i) ×ₘ (w.map g).op))
    rw [Functor.map_id]
    exact hc.horiz_mem _ _
  isPullback {i₀ i₁ j₀ j₁} f g := by
    change IsPullback (c.map (u.map (𝟙 i₀) ×ₘ (w.map g).op))
      (c.map (u.map f ×ₘ (w.map (𝟙 j₁)).op)) (c.map (u.map f ×ₘ (w.map (𝟙 j₀)).op))
      (c.map (u.map (𝟙 i₁) ×ₘ (w.map g).op))
    simp only [Functor.map_id]
    exact hc.isPullback _ _

/-- The correspondence `c (i, j) ← c (i, j') → c (i', j')` of a grid over `(i, j) ⟶ (i', j')`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.4.2-2.4.3.
See more: Gaitsgory–Rozenblyum, vol. I, Chapter 7, §2.2.6, maps (2.6)-(2.7).
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
def IsCartesianGrid.span {c : I × Jᵒᵖ ⥤ C} (hc : K.IsCartesianGrid c) {x y : I × J} (φ : x ⟶ y) :
    Span K.horiz K.vert (c.obj (x.1, op x.2)) (c.obj (y.1, op y.2)) :=
  ⟨c.obj (x.1, op y.2), c.map (𝟙 x.1 ×ₘ φ.2.op), c.map (φ.1 ×ₘ 𝟙 (op y.2)), hc.horiz_mem _ _,
    hc.vert_mem _ _⟩

/-- Two 2-morphisms of `Corr K` into the correspondence of a grid over `φ` agree: its legs are the
projections of the Cartesian square of `c` over `φ`, hence jointly monomorphic.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.4.2-2.4.3.
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
private theorem IsCartesianGrid.hom₂_eq {c : I × Jᵒᵖ ⥤ C} (hc : K.IsCartesianGrid c)
    {x y : I × J} (φ : x ⟶ y) {s : (⟨c.obj (x.1, op x.2)⟩ : Corr K) ⟶ ⟨c.obj (y.1, op y.2)⟩}
    (η θ : s ⟶ ⟨hc.span φ⟩) : η = θ :=
  Corr.hom₂_ext ((hc.isPullback φ.1 φ.2).hom_ext
    ((CoreHom.iso η).hom.hom_l.trans (CoreHom.iso θ).hom.hom_l.symm)
    ((CoreHom.iso η).hom.hom_r.trans (CoreHom.iso θ).hom.hom_r.symm))

variable (K)

/-- A half grid: a diagram on `([n] × [n]ᵒᵖ)^{≥dgnl}` every box of which is a Cartesian grid (the
objects of `″Grid^{≥n dgnl}(C)`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.2.1-1.2.3.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1.
Catalogue: ht-con-half-grid-1-categories-grid-n-dgnl-c-and-the-simplicial-obje. -/
def IsHalfGrid {n : ℕ} (c : HalfGridShape n ⥤ C) : Prop :=
  ∀ (a b : Fin 2 →o Fin (n + 1)) (h : ∀ k l, a k ≤ b l),
    K.IsCartesianGrid (HalfGridShape.box n a b h ⋙ c)

end CorrespondenceClasses

namespace AdmissibleTriple

variable {C : Type u} [Category.{v} C] (T : AdmissibleTriple C) {I J : Type*} [Category I]
  [Category J]

/-- A grid with defect: vertical maps in `vert`, horizontal maps in `horiz`, and the defect of
Cartesianness `c (i₀, j₁) → c (i₀, j₀) ×_{c (i₁, j₀)} c (i₁, j₁)` of every square in `adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.4.
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
structure IsGridWithDefect (c : I × Jᵒᵖ ⥤ C) : Prop where
  vert_mem {i₀ i₁ : I} (f : i₀ ⟶ i₁) (j : Jᵒᵖ) : T.vert (c.map (f ×ₘ 𝟙 j))
  horiz_mem (i : I) {j₀ j₁ : J} (g : j₀ ⟶ j₁) : T.horiz (c.map (𝟙 i ×ₘ g.op))
  adm_defect {i₀ i₁ : I} {j₀ j₁ : J} (f : i₀ ⟶ i₁) (g : j₀ ⟶ j₁) :
    haveI := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
      (horiz_mem i₁ g) (vert_mem f (op j₀))
    haveI := hasPullback_symmetry (c.map (𝟙 i₁ ×ₘ g.op)) (c.map (f ×ₘ 𝟙 (op j₀)))
    T.adm (CommSq.defect (fst := c.map (𝟙 i₀ ×ₘ g.op)) (snd := c.map (f ×ₘ 𝟙 (op j₁)))
      (f := c.map (f ×ₘ 𝟙 (op j₀))) (g := c.map (𝟙 i₁ ×ₘ g.op))
      ⟨by simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]⟩)

variable (I J) in
/-- The space `Maps(I × Jᵒᵖ, C)^adm_{vert;horiz}` of grids with defect: the groupoid core of the
full subcategory of `I × Jᵒᵖ ⥤ C` on the grids with defect.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.4.
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
abbrev GridWithDefect :=
  Core (ObjectProperty.FullSubcategory fun c : I × Jᵒᵖ ⥤ C => T.IsGridWithDefect c)

/-- `′Grid_{m,n}(C)^adm_{vert;horiz}`: Cartesian `[m] × [n]ᵒᵖ`-grids, 1-morphisms the maps all of
whose components lie in `adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.3.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
abbrev PrimeGrid (m n : ℕ) :=
  OneFullSubcategory (T.adm.functorCategory (Fin (m + 1) × (Fin (n + 1))ᵒᵖ))
    fun c => T.IsCartesianGrid c

/-- Restriction of `′Grid_{m,n}` along `(θ, θ') : ([m'] → [m]) × ([n'] → [n])` in `Δ × Δ`,
`c ↦ c ∘ (θ × θ'ᵒᵖ)`; all-`adm` maps restrict to all-`adm` maps.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.3.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
def PrimeGrid.restrict {m m' n n' : ℕ} (θ : Fin (m' + 1) →o Fin (m + 1))
    (θ' : Fin (n' + 1) →o Fin (n + 1)) : T.PrimeGrid m n ⥤ T.PrimeGrid m' n' where
  obj X := ⟨⟨θ.monotone.functor.prod θ'.monotone.functor.op ⋙ X.obj.obj⟩,
    X.property.prod_comp _ _⟩
  map α := ObjectProperty.homMk
    ⟨Functor.whiskerLeft (θ.monotone.functor.prod θ'.monotone.functor.op) α.hom.hom,
      fun _ => α.hom.property _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bisimplicial object `′Grid_{●,●}(C)^adm_{vert;horiz}` of `Cat`: `([m], [n]) ↦ PrimeGrid m n`
with restriction along `Δ × Δ`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.3.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
def primeGridBisimplicial : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj x := Cat.of (T.PrimeGrid x.1.unop.len x.2.unop.len)
  map θ := (PrimeGrid.restrict T θ.1.unop.toOrderHom θ.2.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `′Grid^{≥n dgnl}(C)^adm_{vert;horiz}`: half grids, 1-morphisms the maps all of whose
components lie in `adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
abbrev PrimeHalfGrid (n : ℕ) :=
  OneFullSubcategory (T.adm.functorCategory (HalfGridShape n)) fun c => T.IsHalfGrid c

/-- Restriction of `′Grid^{≥n dgnl}` along `θ : [m] → [n]` in `Δ`, `c ↦ c ∘ θ`; all-`adm` maps
restrict to all-`adm` maps.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
def PrimeHalfGrid.restrict {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    T.PrimeHalfGrid n ⥤ T.PrimeHalfGrid m where
  obj X := ⟨⟨HalfGridShape.map θ ⋙ X.obj.obj⟩,
    fun a b h => X.property (θ.comp a) (θ.comp b) fun k l => θ.monotone (h k l)⟩
  map α := ObjectProperty.homMk ⟨Functor.whiskerLeft (HalfGridShape.map θ) α.hom.hom,
    fun _ => α.hom.property _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial object of `Cat` given by `[n] ↦ PrimeHalfGrid n`, with restriction along
maps of `Δ`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
def primeHalfGridSimplicial : SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj n := Cat.of (T.PrimeHalfGrid n.unop.len)
  map θ := (PrimeHalfGrid.restrict T θ.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map of diagrams with components in `vert`, into a diagram whose `H`-morphisms go to `horiz`,
whose naturality square along each `H`-morphism `φ : x ⟶ y` has defect
`c x → c y ×_{c' y} c' x` in `adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
structure IsVertAdmDefect {L : Type*} [Category L] (H : MorphismProperty L) {c c' : L ⥤ C}
    (α : c ⟶ c') : Prop where
  vert_mem (x : L) : T.vert (α.app x)
  horiz_mem {x y : L} (φ : x ⟶ y) (hφ : H φ) : T.horiz (c'.map φ)
  adm_defect {x y : L} (φ : x ⟶ y) (hφ : H φ) :
    haveI := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
      (horiz_mem φ hφ) (vert_mem y)
    haveI := hasPullback_symmetry (c'.map φ) (α.app y)
    T.adm (CommSq.defect (f := α.app y) (g := c'.map φ) ⟨α.naturality φ⟩)

/-- The class of maps of diagrams of `IsVertAdmDefect`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
def vertAdmDefect {L : Type*} [Category L] (H : MorphismProperty L) : MorphismProperty (L ⥤ C) :=
  fun _ _ α => T.IsVertAdmDefect H α

/-- `Grid^{≥n dgnl}(C)^adm_{vert;horiz}`: half grids, 1-morphisms generated by the maps with
components in `vert` and horizontal defects in `adm` (GR take these maps themselves; between half
grids the closure adds nothing, `AdmissibleTriple.vertAdmDefect_multiplicativeClosure_iff` in the
sanity file).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
abbrev HalfGrid (n : ℕ) :=
  OneFullSubcategory (T.vertAdmDefect (HalfGridShape.horizontal n)).multiplicativeClosure
    fun c => T.IsHalfGrid c

/-- Restriction of `Grid^{≥n dgnl}` along `θ : [m] → [n]` in `Δ`, `c ↦ c ∘ θ`: `θ` sends
horizontal morphisms to horizontal ones, so the generating maps restrict to generating maps.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
def HalfGrid.restrict {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    T.HalfGrid n ⥤ T.HalfGrid m where
  obj X := ⟨⟨HalfGridShape.map θ ⋙ X.obj.obj⟩,
    fun a b h => X.property (θ.comp a) (θ.comp b) fun k l => θ.monotone (h k l)⟩
  map α := ObjectProperty.homMk ⟨Functor.whiskerLeft (HalfGridShape.map θ) α.hom.hom,
    (MorphismProperty.multiplicativeClosure_le_iff _
      (((T.vertAdmDefect (HalfGridShape.horizontal m)).multiplicativeClosure).inverseImage
        ((Functor.whiskeringLeft _ _ C).obj (HalfGridShape.map θ)))).2
      (fun _ _ _ hβ => .of _ ⟨fun _ => hβ.vert_mem _,
        fun _ hφ => hβ.horiz_mem _ (congrArg θ hφ),
        fun φ hφ => hβ.adm_defect ((HalfGridShape.map θ).map φ) (congrArg θ hφ)⟩)
      _ α.hom.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial object of `Cat` given by `[n] ↦ HalfGrid n`, with restriction along the
morphisms of `Δ`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
def halfGridSimplicial : SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj n := Cat.of (T.HalfGrid n.unop.len)
  map θ := (HalfGrid.restrict T θ.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Maps([n]ᵒᵖ, C)^adm_{vert;horiz}`: strings of horizontal maps, 1-morphisms generated by the maps
with components in `vert` and defects in `adm` (the domain of map (2.9)).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.3.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.2.
Catalogue: ht-con-the-functor-2-9-embedding-admissible-n-strings-into-half-gri.
Catalogue: ht-con-category-of-admissible-n-strings-maps-n-op-c-adm-vert-horiz. -/
abbrev AdmissibleString (n : ℕ) :=
  OneFullSubcategory (T.vertAdmDefect (L := (Fin (n + 1))ᵒᵖ) ⊤).multiplicativeClosure
    fun s => ∀ ⦃x y⦄ (φ : x ⟶ y), T.horiz (s.map φ)

/-- The functor (2.9), `Maps([n]ᵒᵖ, C)^adm → Grid^{≥n dgnl}(C)^adm`: the string `s` goes to the
half grid `(i, j) ↦ s j` with identity vertical maps.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.3.
Catalogue: ht-con-the-functor-2-9-embedding-admissible-n-strings-into-half-gri. -/
def stringToHalfGrid (n : ℕ) : T.AdmissibleString n ⥤ T.HalfGrid n where
  obj s := ⟨⟨HalfGridShape.proj n ⋙ s.obj.obj⟩, fun a b h =>
    { vert_mem := fun _ _ => by
        change T.vert (s.obj.obj.map (𝟙 _))
        rw [Functor.map_id]
        exact T.vert.id_mem _
      horiz_mem := fun _ {_ _} _ => s.property _
      isPullback := fun _ _ => by
        change IsPullback (s.obj.obj.map _) (s.obj.obj.map (𝟙 _)) (s.obj.obj.map (𝟙 _))
          (s.obj.obj.map _)
        rw [Functor.map_id, Functor.map_id]
        exact IsPullback.of_id_snd }⟩
  map {s s'} α := ObjectProperty.homMk ⟨Functor.whiskerLeft (HalfGridShape.proj n) α.hom.hom,
    (MorphismProperty.multiplicativeClosure_le_iff _
      (((T.vertAdmDefect (HalfGridShape.horizontal n)).multiplicativeClosure).inverseImage
        ((Functor.whiskeringLeft _ _ C).obj (HalfGridShape.proj n)))).2
      (fun _ _ β hβ => .of _ ⟨fun _ => hβ.vert_mem _, fun _ _ => hβ.horiz_mem _ trivial,
        fun _ _ => hβ.adm_defect _ trivial⟩)
      _ α.hom.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end AdmissibleTriple

namespace Corr

variable {C : Type u} [Category.{v} C] {K : CorrespondenceClasses C} {I J : Type*} [Category I]
  [Category J]

/-- The canonical map (2.6) at level `l = 0`: a Cartesian grid `c` gives the pseudofunctor
`I × J → Corr(C)_{vert;horiz}` out of the locally discrete bicategory of `I × J`, sending
`(i, j) ⟶ (i', j')` to `c (i, j) ← c (i, j') → c (i', j')`; `mapComp` is the comparison with the
composite given by the Cartesian square of `c`, and the coherence laws hold because 2-morphisms
into a correspondence of the grid are unique (`IsCartesianGrid.hom₂_eq`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.4.2-2.4.3.
See more: Gaitsgory–Rozenblyum, vol. I, Chapter 7, §2.2.6, maps (2.6)-(2.7).
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
noncomputable def ofCartesianGrid (c : I × Jᵒᵖ ⥤ C) (hc : K.IsCartesianGrid c) :
    LocallyDiscrete (I × J) ⥤ᵖ Corr K :=
  LocallyDiscrete.mkPseudofunctor (fun x => ⟨c.obj (x.1, op x.2)⟩) (fun φ => ⟨hc.span φ⟩)
    (fun x => Core.isoMk (Span.mkIso (Iso.refl _)
      (by simp only [CorrespondenceClasses.IsCartesianGrid.span, prod_id_snd, op_id,
        ← prod_id, Functor.map_id, Iso.refl_hom, id_of, Span.id_l]; exact Category.id_comp _)
      (by simp only [CorrespondenceClasses.IsCartesianGrid.span, prod_id_fst, ← prod_id,
        Functor.map_id, Iso.refl_hom, id_of, Span.id_r]; exact Category.id_comp _)))
    (fun φ ψ => Core.isoMk (compIsoOfIsPullback (s := hc.span φ) (t := hc.span ψ)
      (hc.span (φ ≫ ψ)) (hc.isPullback φ.1 ψ.2)
      (by simp only [CorrespondenceClasses.IsCartesianGrid.span, ← Functor.map_comp, prod_comp,
        Category.id_comp, op_comp])
      (by simp only [CorrespondenceClasses.IsCartesianGrid.span, ← Functor.map_comp, prod_comp,
        Category.id_comp])).symm)
    (fun _ _ _ => hc.hom₂_eq _ _ _) (fun _ => hc.hom₂_eq _ _ _) (fun _ => hc.hom₂_eq _ _ _)

/-- Map (2.17) at level `l = 0`: a pseudofunctor `Φ : Corr(C) → S` into a bicategory `S` goes to
its values `Φ ∘ ofCartesianGrid c` on the Cartesian grid `c`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.4.4-2.4.5.
Catalogue: ht-con-the-map-2-15-2-17-factoring-the-theorem-2-2-7-map-through-th. -/
noncomputable def gridRestriction {S : Type*} [Bicategory S] (c : I × Jᵒᵖ ⥤ C)
    (hc : K.IsCartesianGrid c) (Φ : Corr K ⥤ᵖ S) : LocallyDiscrete (I × J) ⥤ᵖ S :=
  (ofCartesianGrid c hc).comp Φ

end Corr

namespace HoCorr

variable {C : Type u} [Category.{v} C] {K : CorrespondenceClasses C} {I J : Type*} [Category I]
  [Category J]

/-- The 1-truncation of `Corr.ofCartesianGrid`: the functor `I × J ⥤ HoCorr K` sending
`(i, j) ⟶ (i', j')` to the class of `c (i, j) ← c (i, j') → c (i', j')`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.4.2-2.4.3.
See more: Gaitsgory–Rozenblyum, vol. I, Chapter 7, §2.2.6, maps (2.6)-(2.7).
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
noncomputable def ofCartesianGrid (c : I × Jᵒᵖ ⥤ C) (hc : K.IsCartesianGrid c) :
    I × J ⥤ HoCorr K where
  obj x := ⟨c.obj (x.1, op x.2)⟩
  map φ := ⟦hc.span φ⟧
  map_id _ := Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, prod_id_snd, op_id,
      ← prod_id, Functor.map_id, Iso.refl_hom, Span.id_l]; exact Category.id_comp _)
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, prod_id_fst, ← prod_id,
      Functor.map_id, Iso.refl_hom, Span.id_r]; exact Category.id_comp _)))
  map_comp φ ψ := (Quotient.sound (Nonempty.intro (Corr.compIsoOfIsPullback
    (hc.span (φ ≫ ψ)) (hc.isPullback φ.1 ψ.2)
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, ← Functor.map_comp, prod_comp,
      Category.id_comp, op_comp])
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, ← Functor.map_comp, prod_comp,
      Category.id_comp])))).symm

end HoCorr

namespace AdmissibleTriple

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {T : AdmissibleTriple C}
  {T' : AdmissibleTriple D}

/-- The functor `F_n : ′Grid^{≥n dgnl}(C)^adm → ′Grid^{≥n dgnl}(D)^adm`, `c ↦ F ∘ c`, induced by a
functor preserving `vert`, `horiz`, `adm` and the fibre products of the axioms. GR also take `F`
fully faithful and reflecting `adm` (so that `F_n` is fully faithful); the construction does not
need these hypotheses and is stated without them.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.2.1, unnumbered.
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
def primeHalfGridMap (n : ℕ) (F : C ⥤ D)
    (hF : T.toCorrespondenceClasses.Preserves T'.toCorrespondenceClasses F)
    (hadm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T.adm f → T'.adm (F.map f)) :
    T.PrimeHalfGrid n ⥤ T'.PrimeHalfGrid n where
  obj X := ⟨⟨X.obj.obj ⋙ F⟩, fun a b h =>
    { vert_mem := fun f _ => hF.map_vert ((X.property a b h).vert_mem f _)
      horiz_mem := fun _ {_ _} g => hF.map_horiz ((X.property a b h).horiz_mem _ g)
      isPullback := fun f g => hF.map_isPullback ((X.property a b h).isPullback f g)
        ((X.property a b h).vert_mem f _) ((X.property a b h).horiz_mem _ g) }⟩
  map α := ObjectProperty.homMk ⟨Functor.whiskerRight α.hom.hom F,
    fun x => hadm _ (α.hom.property x)⟩
  map_id _ := by
    ext
    simp only [ObjectProperty.FullSubcategory.id_hom, WideSubcategory.id_def,
      Functor.whiskerRight_id', ObjectProperty.homMk_hom]
  map_comp _ _ := by
    ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, WideSubcategory.comp_def,
      Functor.whiskerRight_comp, ObjectProperty.homMk_hom]

/-- `Ψ_n := LKE_{F_n}(Φ_n)`: the left Kan extension of `Φ_n : ′Grid^{≥n dgnl}(C)^adm ⥤ E` along
`F_n` (GR take `E = Seq^ext_n(S)`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.2.1, unnumbered.
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
noncomputable def levelwiseLan (n : ℕ) (F : C ⥤ D)
    (hF : T.toCorrespondenceClasses.Preserves T'.toCorrespondenceClasses F)
    (hadm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T.adm f → T'.adm (F.map f)) {E : Type*} [Category E]
    (Φ : T.PrimeHalfGrid n ⥤ E) [(primeHalfGridMap n F hF hadm).HasLeftKanExtension Φ] :
    T'.PrimeHalfGrid n ⥤ E :=
  (primeHalfGridMap n F hF hadm).leftKanExtension Φ

end AdmissibleTriple

namespace AdmissibleTriple

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {T : AdmissibleTriple C}
  {T' : AdmissibleTriple D}

/-- The simplicial functor `F_● : ′Grid^{≥● dgnl}(C)^adm → ′Grid^{≥● dgnl}(D)^adm` with components
`F_n = primeHalfGridMap n F`; postcomposition with `F` commutes with restriction along `Δ`. `C` and
`D` share universes so that both simplicial objects land in the same `Cat`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.2.1, unnumbered.
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
def primeHalfGridSimplicialMap (F : C ⥤ D)
    (hF : T.toCorrespondenceClasses.Preserves T'.toCorrespondenceClasses F)
    (hadm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T.adm f → T'.adm (F.map f)) :
    T.primeHalfGridSimplicial ⟶ T'.primeHalfGridSimplicial where
  app n := (primeHalfGridMap n.unop.len F hF hadm).toCatHom
  naturality _ _ _ := rfl

end AdmissibleTriple

end CategoryTheory

import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.GridMaps
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Limits

universe v v' u u'

open CategoryTheory Limits Opposite CategoryTheory.Prod CategoryTheory.Bicategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {I J : Type*} [Category I]
  [Category J]

/-- A commutative square whose defect is an isomorphism is Cartesian. -/
theorem isPullback_of_isIso_defect {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : CommSq fst snd f g) [HasPullback f g] [IsIso sq.defect] :
    IsPullback fst snd f g :=
  IsPullback.of_iso_pullback sq (asIso sq.defect) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

/-- The defect of a Cartesian square is an isomorphism. -/
theorem isIso_defect_of_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) [HasPullback f g] : IsIso h.toCommSq.defect := by
  have : h.toCommSq.defect = h.isoPullback.hom :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
  rw [this]
  infer_instance

/-- Maps of diagrams whose naturality squares along `H` are Cartesian. -/
def cartesianAlong {L : Type*} [Category L] (H : MorphismProperty L) :
    MorphismProperty (L ⥤ C) :=
  fun c c' α => ∀ ⦃x y : L⦄ (φ : x ⟶ y), H φ → IsPullback (c.map φ) (α.app x) (α.app y) (c'.map φ)

/-- Cartesian naturality squares paste. -/
instance {L : Type*} [Category L] (H : MorphismProperty L) :
    (cartesianAlong (C := C) H).IsMultiplicative where
  id_mem _ _ _ _ _ := IsPullback.of_id_snd
  comp_mem _ _ hα hβ _ _ φ hφ := (hα φ hφ).paste_vert (hβ φ hφ)

/-- The half-grid shape is thin. -/
theorem HalfGridShape.hom_eq {n : ℕ} {x y : HalfGridShape n} (φ ψ : x ⟶ y) : φ = ψ := by
  ext
  · exact Subsingleton.elim _ _
  · exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- A map whose composite with an isomorphism is an isomorphism is admissible. -/
theorem AdmissibleTriple.adm_of_comp_eq (T : AdmissibleTriple C) {X Y Z : C} {d : X ⟶ Y}
    (p : Y ⟶ Z) [IsIso p] (e : X ⟶ Z) [IsIso e] (h : d ≫ p = e) : T.adm d := by
  have : IsIso (d ≫ p) := h ▸ inferInstance
  have : IsIso d := IsIso.of_isIso_comp_right d p
  exact T.adm.of_isIso d

/-- Defects paste. Given the squares `(fst₁, snd₁, f₁, g₁)` above `(g₁, snd₂, f₂, g₂)`, with
comparison maps `d₁`, `d₂` into pullbacks of `(f₁, g₁)`, `(f₂, g₂)` lying in `P`, the comparison
map `d` of the outer square lies in `P`: it is `d₁` followed by a base change of `d₂` along a base
change `r` of `f₁`. -/
theorem mem_of_defect_paste {P Q₁ Q₂ : MorphismProperty C} [P.IsMultiplicative]
    [Q₁.IsStableUnderBaseChangeAgainst Q₂] [P.IsStableUnderBaseChangeAgainst Q₁]
    {A B A' B' A'' B'' P₁ P₂ P₀ : C} {fst₁ : A ⟶ B} {snd₁ : A ⟶ A'} {f₁ : B ⟶ B'}
    {g₁ : A' ⟶ B'} {snd₂ : A' ⟶ A''} {f₂ : B' ⟶ B''} {g₂ : A'' ⟶ B''} {p₁ : P₁ ⟶ B}
    {q₁ : P₁ ⟶ A'} {p₂ : P₂ ⟶ B'} {q₂ : P₂ ⟶ A''} {p : P₀ ⟶ B} {q : P₀ ⟶ A''}
    (h₁ : IsPullback p₁ q₁ f₁ g₁) (h₂ : IsPullback p₂ q₂ f₂ g₂) (h : IsPullback p q (f₁ ≫ f₂) g₂)
    (hf₁ : Q₁ f₁) (hp₂ : Q₂ p₂) {d₁ : A ⟶ P₁} (hd₁ : P d₁) (hd₁p : d₁ ≫ p₁ = fst₁)
    (hd₁q : d₁ ≫ q₁ = snd₁) {d₂ : A' ⟶ P₂} (hd₂ : P d₂) (hd₂p : d₂ ≫ p₂ = g₁)
    (hd₂q : d₂ ≫ q₂ = snd₂) {d : A ⟶ P₀} (hdp : d ≫ p = fst₁) (hdq : d ≫ q = snd₁ ≫ snd₂) :
    P d := by
  have w₂ : g₁ ≫ f₂ = snd₂ ≫ g₂ := by
    rw [← hd₂p, ← hd₂q, Category.assoc, Category.assoc, h₂.w]
  let r : P₀ ⟶ P₂ := h₂.lift (p ≫ f₁) q (by rw [Category.assoc]; exact h.w)
  have hr₁ : r ≫ p₂ = p ≫ f₁ := h₂.lift_fst _ _ _
  have hr₂ : r ≫ q₂ = q := h₂.lift_snd _ _ _
  have S₁ : IsPullback p r f₁ p₂ := IsPullback.of_bot (by rwa [hr₂]) hr₁.symm h₂
  have hr : Q₁ r :=
    MorphismProperty.IsStableUnderBaseChangeAlong.of_isPullback
      (self := MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _ hp₂)
      S₁ hf₁
  let m : P₁ ⟶ P₀ := h.lift p₁ (q₁ ≫ snd₂) (by rw [h₁.w_assoc, w₂, Category.assoc])
  have hm₁ : m ≫ p = p₁ := h.lift_fst _ _ _
  have hm₂ : m ≫ q = q₁ ≫ snd₂ := h.lift_snd _ _ _
  have comm : q₁ ≫ d₂ = m ≫ r := h₂.hom_ext
    (by simp only [Category.assoc, hd₂p, hr₁]; rw [← Category.assoc, hm₁, h₁.w])
    (by simp only [Category.assoc, hd₂q, hr₂, hm₂])
  have S₂ : IsPullback q₁ m d₂ r :=
    IsPullback.of_bot (v₂₁ := p) (v₂₂ := p₂) (by rw [hm₁, hd₂p]; exact h₁.flip) comm S₁.flip
  have hm : P m :=
    MorphismProperty.IsStableUnderBaseChangeAlong.of_isPullback
      (self := MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _ hr)
      S₂ hd₂
  have hd : d = d₁ ≫ m := h.hom_ext (by rw [hdp, Category.assoc, hm₁, hd₁p])
    (by rw [hdq, Category.assoc, hm₂, ← Category.assoc, hd₁q])
  rw [hd]
  exact P.comp_mem _ _ hd₁ hm

/-- Degenerate case: a constant diagram is a Cartesian grid. Fails if `IsCartesianGrid` demands
non-identity maps or drops the identity case of the Cartesian condition.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
theorem CorrespondenceClasses.isCartesianGrid_const (K : CorrespondenceClasses C) (X : C) :
    K.IsCartesianGrid ((Functor.const (I × Jᵒᵖ)).obj X) where
  vert_mem _ _ := K.vert.id_mem X
  horiz_mem := fun _ {_ _} _ => K.horiz.id_mem X
  isPullback _ _ := IsPullback.of_id_fst

/-- Precomposition with `u × wᵒᵖ` preserves Cartesian grids, so that restriction along `Δ × Δ` is
defined on `′Grid_{●,●}` (the statement behind `PrimeGrid.restrict`). Fails if `IsCartesianGrid`
tests only the squares of elementary morphisms.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
theorem CorrespondenceClasses.IsCartesianGrid.prod_comp {K : CorrespondenceClasses C}
    {c : I × Jᵒᵖ ⥤ C} (hc : K.IsCartesianGrid c) {I' J' : Type*} [Category I'] [Category J']
    (u : I' ⥤ I) (w : J' ⥤ J) : K.IsCartesianGrid (u.prod w.op ⋙ c) where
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

/-- A Cartesian grid is a grid with defect (its defects are isomorphisms, hence admissible). Fails
if the defect is taken with the wrong corner or required in a class not containing isomorphisms
(for instance, defect in `vert` instead of `adm`).
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
theorem AdmissibleTriple.IsCartesianGrid.isGridWithDefect {T : AdmissibleTriple C}
    {c : I × Jᵒᵖ ⥤ C} (hc : T.IsCartesianGrid c) : T.IsGridWithDefect c where
  vert_mem := hc.vert_mem
  horiz_mem := hc.horiz_mem
  adm_defect {_ i₁ j₀ _} f g := by
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (hc.horiz_mem _ g)
      (hc.vert_mem f (op j₀))
    have := hasPullback_symmetry (c.map (𝟙 i₁ ×ₘ g.op)) (c.map (f ×ₘ 𝟙 (op j₀)))
    have := isIso_defect_of_isPullback (hc.isPullback f g)
    exact T.adm.of_isIso _

/-- If `adm` consists of isomorphisms, a grid with defect is a Cartesian grid. Fails if the defect
condition is weaker than `adm` (for instance, defect only in `vert`).
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
theorem AdmissibleTriple.IsGridWithDefect.isCartesianGrid {T : AdmissibleTriple C}
    (hT : T.adm ≤ MorphismProperty.isomorphisms C) {c : I × Jᵒᵖ ⥤ C}
    (hc : T.IsGridWithDefect c) : T.IsCartesianGrid c where
  vert_mem := hc.vert_mem
  horiz_mem := hc.horiz_mem
  isPullback {i₀ i₁ _ _} f g := by
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (hc.horiz_mem _ g)
      (hc.vert_mem f (op _))
    have := hasPullback_symmetry (c.map (𝟙 i₁ ×ₘ g.op)) (c.map (f ×ₘ 𝟙 (op _)))
    have : IsIso _ := hT _ (hc.adm_defect f g)
    exact isPullback_of_isIso_defect
      ⟨by simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]⟩

/-- The space of grids with defect is a groupoid. Fails if the carrier is the category of grids
rather than its groupoid core.
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
theorem AdmissibleTriple.GridWithDefect.isIso (T : AdmissibleTriple C)
    {X Y : T.GridWithDefect I J} (f : X ⟶ Y) : IsIso f :=
  inferInstance

/-- If `adm` consists of isomorphisms, every 1-morphism of `′Grid_{m,n}` is a componentwise
isomorphism. Fails if the components are taken in `vert`.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
theorem AdmissibleTriple.PrimeGrid.isIso_app {T : AdmissibleTriple C}
    (hT : T.adm ≤ MorphismProperty.isomorphisms C) {m n : ℕ} {X Y : T.PrimeGrid m n} (f : X ⟶ Y)
    (x : Fin (m + 1) × (Fin (n + 1))ᵒᵖ) : IsIso (f.hom.hom.app x) :=
  hT _ (f.hom.property x)

/-- If `adm` consists of isomorphisms, every 1-morphism of `′Grid^{≥n dgnl}` is a componentwise
isomorphism. Fails if the components are taken in a class larger than `adm`.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
theorem AdmissibleTriple.PrimeHalfGrid.isIso_app {T : AdmissibleTriple C}
    (hT : T.adm ≤ MorphismProperty.isomorphisms C) {n : ℕ} {X Y : T.PrimeHalfGrid n} (f : X ⟶ Y)
    (x : HalfGridShape n) : IsIso (f.hom.hom.app x) :=
  hT _ (f.hom.property x)

/-- Degenerate case: a constant diagram is a half grid. Fails if `IsHalfGrid` demands more than
Cartesian boxes.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
theorem CorrespondenceClasses.isHalfGrid_const (K : CorrespondenceClasses C) (n : ℕ) (X : C) :
    K.IsHalfGrid ((Functor.const (HalfGridShape n)).obj X) :=
  fun _ _ _ => K.isCartesianGrid_const X

/-- Restriction along `θ : [m] → [n]` preserves half grids: a box of `c ∘ θ` is the box
`(θ ∘ a, θ ∘ b)` of `c`. Fails if `IsHalfGrid` quantifies over boxes not closed under `Δ`.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
theorem CorrespondenceClasses.IsHalfGrid.restrict {K : CorrespondenceClasses C} {m n : ℕ}
    {c : HalfGridShape n ⥤ C} (hc : K.IsHalfGrid c) (θ : Fin (m + 1) →o Fin (n + 1)) :
    K.IsHalfGrid (HalfGridShape.map θ ⋙ c) :=
  fun a b h => hc (θ.comp a) (θ.comp b) fun k l => θ.monotone (h k l)

/-- Restriction of `′Grid^{≥1 dgnl}` along the face map `δ 0 : [0] → [1]`, `0 ↦ 1`, evaluates the
half grid at the vertex `(1, 1)`. Fails if the restriction is not precomposition with `θ × θᵒᵖ`.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
theorem AdmissibleTriple.primeHalfGridSimplicial_map_δ_zero (T : AdmissibleTriple C)
    (X : T.PrimeHalfGrid 1) :
    ((T.primeHalfGridSimplicial.map (SimplexCategory.δ (n := 0) 0).op).toFunctor.obj
      X).obj.obj.obj ⟨(0, op 0), le_rfl⟩ = X.obj.obj.obj ⟨(1, op 1), le_rfl⟩ :=
  rfl

/-- Restriction of `Grid^{≥1 dgnl}` along the face map `δ 0 : [0] → [1]`, `0 ↦ 1`, evaluates the
half grid at the vertex `(1, 1)`. Fails if the restriction is not precomposition with `θ × θᵒᵖ`.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem AdmissibleTriple.halfGridSimplicial_map_δ_zero (T : AdmissibleTriple C)
    (X : T.HalfGrid 1) :
    ((T.halfGridSimplicial.map (SimplexCategory.δ (n := 0) 0).op).toFunctor.obj
      X).obj.obj.obj ⟨(0, op 0), le_rfl⟩ = X.obj.obj.obj ⟨(1, op 1), le_rfl⟩ :=
  rfl

/-- Restriction of `′Grid_{1,1}` along the pair of face maps `(δ 0, δ 1) : ([0], [0]) → ([1], [1])`
evaluates the grid at `(1, 0)`: the first face acts on the row index, the second on the column
index. Fails if the two factors are swapped or the restriction is not along `θ × θ'ᵒᵖ`.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
theorem AdmissibleTriple.primeGridBisimplicial_map_δ (T : AdmissibleTriple C)
    (X : T.PrimeGrid 1 1) :
    ((T.primeGridBisimplicial.map
      ((SimplexCategory.δ (n := 0) 0).op ×ₘ (SimplexCategory.δ (n := 0) 1).op)).toFunctor.obj
      X).obj.obj.obj (0, op 0) = X.obj.obj.obj (1, op 0) :=
  rfl

/-- Non-instance: the vertical morphism `(0, 1) ⟶ (1, 1)` of the half grid is not horizontal. Fails
if `horizontal` picks the morphisms within a column.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem HalfGridShape.not_horizontal_vertical :
    ¬ HalfGridShape.horizontal 1 (ObjectProperty.homMk (homOfLE (Fin.zero_le 1) ×ₘ 𝟙 (op 1)) :
      (⟨(0, op 1), Fin.zero_le _⟩ : HalfGridShape 1) ⟶ ⟨(1, op 1), le_rfl⟩) := by
  simp only [HalfGridShape.horizontal, Nat.reduceAdd, Fin.isValue, Fin.zero_eq_one_iff,
    Nat.succ_ne_self, not_false_eq_true]

/-- Every horizontal map `c (i, j) → c (i, j')` of a half grid lies in `horiz`. Fails if the boxes
never test horizontal maps (a degenerate `box`, or `IsHalfGrid` over degenerate boxes) or
if `horizontal` means vertical.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
theorem CorrespondenceClasses.IsHalfGrid.horiz_mem {K : CorrespondenceClasses C} {n : ℕ}
    {c : HalfGridShape n ⥤ C} (hc : K.IsHalfGrid c) {x y : HalfGridShape n} (φ : x ⟶ y)
    (hφ : HalfGridShape.horizontal n φ) : K.horiz (c.map φ) := by
  obtain ⟨⟨i, ⟨j⟩⟩, hx⟩ := x
  obtain ⟨⟨i', ⟨j'⟩⟩, hy⟩ := y
  obtain rfl : i = i' := hφ
  have hj : j' ≤ j := leOfHom φ.hom.2.unop
  let b : Fin 2 →o Fin (n + 1) := ⟨![j', j], fun k l hkl => by
    fin_cases k <;> fin_cases l
    · exact le_rfl
    · exact hj
    · exact absurd hkl (by decide)
    · exact le_rfl⟩
  have h : ∀ k l, OrderHom.const (Fin 2) i k ≤ b l := fun _ l => by
    fin_cases l
    · exact hy
    · exact hy.trans hj
  exact (hc _ b h).horiz_mem 0 (homOfLE (Fin.zero_le 1))

/-- If `adm` consists of isomorphisms, every 1-morphism of `Grid^{≥n dgnl}` has Cartesian
horizontal naturality squares. Fails if the defect is only required in `vert` or the
condition is imposed off the horizontal class.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem AdmissibleTriple.HalfGrid.isPullback {T : AdmissibleTriple C}
    (hT : T.adm ≤ MorphismProperty.isomorphisms C) {n : ℕ} {X Y : T.HalfGrid n} (f : X ⟶ Y)
    {x y : HalfGridShape n} (φ : x ⟶ y) (hφ : HalfGridShape.horizontal n φ) :
    IsPullback (X.obj.obj.map φ) (f.hom.hom.app x) (f.hom.hom.app y) (Y.obj.obj.map φ) :=
  (MorphismProperty.multiplicativeClosure_le_iff _ (cartesianAlong _)).2
    (fun _ c' α hα _ y φ hφ => by
      have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
        (hα.horiz_mem φ hφ) (hα.vert_mem y)
      have := hasPullback_symmetry (c'.map φ) (α.app y)
      have : IsIso _ := hT _ (hα.adm_defect φ hφ)
      exact isPullback_of_isIso_defect ⟨α.naturality φ⟩)
    _ f.hom.property φ hφ

/-- A map of diagrams with all components in `adm` has vertical components and admissible
horizontal defects. Fails if the defect is required in `vert` or to be an isomorphism.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem AdmissibleTriple.isVertAdmDefect_of_adm (T : AdmissibleTriple C) {L : Type*}
    [Category L] {H : MorphismProperty L} {c c' : L ⥤ C} (α : c ⟶ c')
    (hα : T.adm.functorCategory L α) (hc' : ∀ ⦃x y⦄ (φ : x ⟶ y), H φ → T.horiz (c'.map φ)) :
    T.IsVertAdmDefect H α where
  vert_mem x := T.adm_le_vert _ (hα x)
  horiz_mem φ hφ := hc' φ hφ
  adm_defect {x y} φ hφ := by
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (hc' φ hφ)
      (T.adm_le_vert _ (hα y))
    have := hasPullback_symmetry (c'.map φ) (α.app y)
    have := MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong
      (P := T.adm) (P' := T.horiz) _ (hc' φ hφ)
    have h2 : T.adm (pullback.snd (α.app y) (c'.map φ)) :=
      MorphismProperty.IsStableUnderBaseChangeAlong.of_isPullback (IsPullback.of_hasPullback _ _)
        (hα y)
    exact T.adm.of_postcomp _ _ h2 (by convert hα x using 1; exact pullback.lift_snd _ _ _)

/-- Every 1-morphism of `′Grid_{m,n}` has vertical components and admissible defects along the
horizontal morphisms `(i, j) → (i, j')` of `[m] × [n]ᵒᵖ` (it is a 1-morphism of `Grid_{m,n}`).
Fails if the components are taken in `vert`, or if the horizontal maps of the target are not
required in `horiz`.
Catalogue: ht-con-variant-bi-simplicial-category-grid-c-adm-vert-horiz-with-al. -/
theorem AdmissibleTriple.PrimeGrid.isVertAdmDefect {T : AdmissibleTriple C} {m n : ℕ}
    {X Y : T.PrimeGrid m n} (f : X ⟶ Y) :
    T.IsVertAdmDefect (fun x y (_ : x ⟶ y) => x.1 = y.1) f.hom.hom :=
  T.isVertAdmDefect_of_adm _ f.hom.property fun x y φ hφ => by
    obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    obtain rfl : i = i' := hφ
    have : φ = 𝟙 i ×ₘ φ.2.unop.op := Prod.ext (Subsingleton.elim _ _) rfl
    rw [this]
    exact Y.property.horiz_mem i φ.2.unop

/-- Every 1-morphism of `′Grid^{≥n dgnl}` is a 1-morphism of `Grid^{≥n dgnl}` with the same
components. Fails if the defect condition of `Grid` is imposed on all morphisms, vertical ones
included.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-all-adm-1. -/
theorem AdmissibleTriple.PrimeHalfGrid.exists_halfGrid_hom {T : AdmissibleTriple C} {n : ℕ}
    {X Y : T.PrimeHalfGrid n} (f : X ⟶ Y) :
    ∃ g : (⟨⟨X.obj.obj⟩, X.property⟩ : T.HalfGrid n) ⟶ ⟨⟨Y.obj.obj⟩, Y.property⟩,
      g.hom.hom = f.hom.hom :=
  ⟨ObjectProperty.homMk ⟨f.hom.hom, .of _ (T.isVertAdmDefect_of_adm _ f.hom.property
    fun _ _ φ hφ => CorrespondenceClasses.IsHalfGrid.horiz_mem Y.property φ hφ)⟩, rfl⟩

/-- Maps of diagrams with vertical components and admissible defects compose: the outer defect is
the first defect followed by a base change of the second along a vertical map. Fails if the
defect is required to be an isomorphism or in a class not stable under base change.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem AdmissibleTriple.IsVertAdmDefect.comp {T : AdmissibleTriple C} {L : Type*} [Category L]
    {H : MorphismProperty L} {c c' c'' : L ⥤ C} {α : c ⟶ c'} {β : c' ⟶ c''}
    (hα : T.IsVertAdmDefect H α) (hβ : T.IsVertAdmDefect H β) : T.IsVertAdmDefect H (α ≫ β) where
  vert_mem x := T.vert.comp_mem _ _ (hα.vert_mem x) (hβ.vert_mem x)
  horiz_mem := hβ.horiz_mem
  adm_defect {x y} φ hφ := by
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (hα.horiz_mem φ hφ)
      (hα.vert_mem y)
    have := hasPullback_symmetry (c'.map φ) (α.app y)
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (hβ.horiz_mem φ hφ)
      (hβ.vert_mem y)
    have := hasPullback_symmetry (c''.map φ) (β.app y)
    have : HasPullback (c''.map φ) ((α ≫ β).app y) :=
      hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (hβ.horiz_mem φ hφ)
        (T.vert.comp_mem _ _ (hα.vert_mem y) (hβ.vert_mem y))
    have := hasPullback_symmetry (c''.map φ) ((α ≫ β).app y)
    exact mem_of_defect_paste (Q₁ := T.vert) (Q₂ := T.horiz)
      (IsPullback.of_hasPullback (α.app y) (c'.map φ))
      (IsPullback.of_hasPullback (β.app y) (c''.map φ))
      (IsPullback.of_hasPullback ((α ≫ β).app y) (c''.map φ)) (hα.vert_mem y)
      ((MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong
        (P := T.horiz) (P' := T.vert) _ (hβ.vert_mem y)).of_isPullback
          (IsPullback.of_hasPullback _ _).flip (hβ.horiz_mem φ hφ))
      (hα.adm_defect φ hφ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (hβ.adm_defect φ hφ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- On maps out of a diagram whose `H`-morphisms lie in `horiz` (for instance a half grid), the
multiplicative closure of `vertAdmDefect H` is `vertAdmDefect H` itself: GR's class is closed
under composition, so `HalfGrid n` has GR's 1-morphisms. (Unrestricted, the closure also contains
the identities of diagrams whose `H`-morphisms are not in `horiz`.) Fails if the defect condition
is not stable under composition.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem AdmissibleTriple.vertAdmDefect_multiplicativeClosure_iff (T : AdmissibleTriple C)
    {L : Type*} [Category L] {H : MorphismProperty L} {c c' : L ⥤ C}
    (hc : ∀ ⦃x y : L⦄ (φ : x ⟶ y), H φ → T.horiz (c.map φ)) (α : c ⟶ c') :
    (T.vertAdmDefect H).multiplicativeClosure α ↔ T.vertAdmDefect H α := by
  refine ⟨fun h => ?_, .of _⟩
  revert hc
  induction h with
  | of _ hf => exact fun _ => hf
  | id c =>
    intro hc
    exact
      { vert_mem := fun _ => T.vert.id_mem _
        horiz_mem := fun φ hφ => hc φ hφ
        adm_defect := fun {x y} φ hφ => by
          have : HasPullback (c.map φ) (NatTrans.app (𝟙 c) y) :=
            hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) (hc φ hφ)
              (T.vert.id_mem (c.obj y))
          have := hasPullback_symmetry (c.map φ) (NatTrans.app (𝟙 c) y)
          have : IsIso (NatTrans.app (𝟙 c) y) := inferInstanceAs (IsIso (𝟙 (c.obj y)))
          exact T.adm_of_comp_eq (pullback.snd (NatTrans.app (𝟙 c) y) (c.map φ)) (𝟙 (c.obj x))
            (pullback.lift_snd _ _ _) }
  | comp_of f g _ hg ih => exact fun hc => AdmissibleTriple.IsVertAdmDefect.comp (ih hc) hg

/-- The adjacent horizontal morphisms `(i, j) → (i, j - 1)` of the half grid. -/
def HalfGridShape.adjacent (n : ℕ) : MorphismProperty (HalfGridShape n) :=
  fun x y _ => x.obj.1 = y.obj.1 ∧ (y.obj.2.unop : ℕ) + 1 = x.obj.2.unop

/-- GR's adjacent-pairs condition suffices: a map into a half grid with vertical components and
admissible defects along the adjacent horizontal morphisms `(i, j) → (i, j - 1)` has admissible
defects along all horizontal morphisms (defects paste horizontally). Fails if the defect condition
is not stable under pasting or if `horizontal` is not the class of morphisms within a row.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem AdmissibleTriple.isVertAdmDefect_horizontal_of_adjacent {T : AdmissibleTriple C} {n : ℕ}
    {c c' : HalfGridShape n ⥤ C} (hc' : T.IsHalfGrid c') (α : c ⟶ c')
    (hα : T.IsVertAdmDefect (HalfGridShape.adjacent n) α) :
    T.IsVertAdmDefect (HalfGridShape.horizontal n) α where
  vert_mem := hα.vert_mem
  horiz_mem φ hφ := hc'.horiz_mem φ hφ
  adm_defect {x y} φ hφ := by
    obtain ⟨k, hk⟩ : ∃ k, (x.obj.2.unop : ℕ) = y.obj.2.unop + k :=
      ⟨_, (Nat.add_sub_cancel' (Fin.le_iff_val_le_val.1 (leOfHom φ.hom.2.unop))).symm⟩
    induction k generalizing x with
    | zero =>
      obtain ⟨⟨i, ⟨j⟩⟩, hx⟩ := x
      obtain ⟨⟨i', ⟨j'⟩⟩, hy⟩ := y
      obtain rfl : i = i' := hφ
      obtain rfl : j = j' := Fin.ext hk
      let x₀ : HalfGridShape n := ⟨(i, op j), hx⟩
      obtain rfl : φ = 𝟙 x₀ := HalfGridShape.hom_eq _ _
      have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
        (hc'.horiz_mem (𝟙 x₀) rfl) (hα.vert_mem x₀)
      have := hasPullback_symmetry (c'.map (𝟙 x₀)) (α.app x₀)
      have : IsIso (c'.map (𝟙 x₀)) := by rw [Functor.map_id]; infer_instance
      have : IsIso (c.map (𝟙 x₀)) := by rw [Functor.map_id]; infer_instance
      exact T.adm_of_comp_eq (pullback.fst (α.app x₀) (c'.map (𝟙 x₀))) (c.map (𝟙 x₀))
        (pullback.lift_fst _ _ _)
    | succ k ih =>
      obtain ⟨⟨i, ⟨j⟩⟩, hx⟩ := x
      obtain ⟨⟨i', ⟨j'⟩⟩, hy⟩ := y
      obtain rfl : i = i' := hφ
      simp only at hk hx hy
      let z : HalfGridShape n := ⟨(i, op ⟨j' + k, by omega⟩), by
        change (i : ℕ) ≤ j' + k
        have := Fin.le_iff_val_le_val.1 hy
        omega⟩
      let φ₁ : (⟨(i, op j), hx⟩ : HalfGridShape n) ⟶ z :=
        ObjectProperty.homMk (𝟙 i ×ₘ (homOfLE (Fin.le_iff_val_le_val.2 (by simp only; omega))).op)
      let φ₂ : z ⟶ ⟨(i, op j'), hy⟩ :=
        ObjectProperty.homMk
          (𝟙 i ×ₘ (homOfLE (Fin.le_iff_val_le_val.2 (by simp only [Nat.le_add_right]))).op)
      obtain rfl : φ = φ₁ ≫ φ₂ := HalfGridShape.hom_eq _ _
      have hz := hα.vert_mem z
      have hφ₁ := hc'.horiz_mem φ₁ rfl
      have hφ₂ := hc'.horiz_mem φ₂ rfl
      have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) hφ₁ hz
      have := hasPullback_symmetry (c'.map φ₁) (α.app z)
      have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) hφ₂
        (hα.vert_mem _)
      have := hasPullback_symmetry (c'.map φ₂) (α.app ⟨(i, op j'), hy⟩)
      have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
        (hc'.horiz_mem (φ₁ ≫ φ₂) rfl) (hα.vert_mem _)
      have := hasPullback_symmetry (c'.map (φ₁ ≫ φ₂)) (α.app ⟨(i, op j'), hy⟩)
      exact mem_of_defect_paste (Q₁ := T.horiz) (Q₂ := T.vert)
        (p := pullback.snd (α.app ⟨(i, op j'), hy⟩) (c'.map (φ₁ ≫ φ₂)))
        (q := pullback.fst (α.app ⟨(i, op j'), hy⟩) (c'.map (φ₁ ≫ φ₂)))
        (IsPullback.of_hasPullback (α.app z) (c'.map φ₁)).flip
        (IsPullback.of_hasPullback (α.app ⟨(i, op j'), hy⟩) (c'.map φ₂)).flip
        (by rw [← Functor.map_comp]; exact (IsPullback.of_hasPullback _ _).flip) hφ₁
        ((MorphismProperty.IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong
          (P := T.vert) (P' := T.horiz) _ hφ₂).of_isPullback (IsPullback.of_hasPullback _ _)
            (hα.vert_mem _))
        (hα.adm_defect φ₁ ⟨rfl, by simp only [z]; omega⟩) (pullback.lift_snd _ _ _)
        (pullback.lift_fst _ _ _)
        (ih φ₂ rfl (by simp only [z])) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
        (pullback.lift_snd _ _ _) ((pullback.lift_fst _ _ _).trans (c.map_comp _ _))

/-- A constant string satisfies the object condition of `Maps([n]ᵒᵖ, C)^adm_{vert;horiz}`: its maps
are identities, which lie in `horiz`. Fails if the object condition asks more of the string's maps
than membership in `horiz`.
Catalogue: ht-con-category-of-admissible-n-strings-maps-n-op-c-adm-vert-horiz. -/
theorem AdmissibleTriple.AdmissibleString.horiz_const (T : AdmissibleTriple C) (n : ℕ) (X : C) :
    ∀ ⦃x y : (Fin (n + 1))ᵒᵖ⦄ (φ : x ⟶ y), T.horiz (((Functor.const _).obj X).map φ) :=
  fun _ _ _ => T.horiz.id_mem X

/-- Between admissible strings the multiplicative closure adds nothing: the 1-morphisms of
`AdmissibleString n` are GR's maps of strings, with components in `vert` and defects in `adm`.
Fails if the defect condition is not stable under composition.
Catalogue: ht-con-category-of-admissible-n-strings-maps-n-op-c-adm-vert-horiz. -/
theorem AdmissibleTriple.AdmissibleString.multiplicativeClosure_iff (T : AdmissibleTriple C)
    (n : ℕ) (s s' : T.AdmissibleString n) (α : s.obj.obj ⟶ s'.obj.obj) :
    (T.vertAdmDefect (L := (Fin (n + 1))ᵒᵖ) ⊤).multiplicativeClosure α ↔
      T.vertAdmDefect ⊤ α :=
  T.vertAdmDefect_multiplicativeClosure_iff (fun _ _ φ _ => s.property φ) α

/-- If `adm` consists of isomorphisms, every 1-morphism of admissible strings has Cartesian
naturality squares. Fails if the defect is only required in `vert`.
Catalogue: ht-con-category-of-admissible-n-strings-maps-n-op-c-adm-vert-horiz. -/
theorem AdmissibleTriple.AdmissibleString.isPullback {T : AdmissibleTriple C}
    (hT : T.adm ≤ MorphismProperty.isomorphisms C) {n : ℕ} {s s' : T.AdmissibleString n}
    (f : s ⟶ s') {x y : (Fin (n + 1))ᵒᵖ} (φ : x ⟶ y) :
    IsPullback (s.obj.obj.map φ) (f.hom.hom.app x) (f.hom.hom.app y) (s'.obj.obj.map φ) :=
  (MorphismProperty.multiplicativeClosure_le_iff _ (cartesianAlong ⊤)).2
    (fun _ c' α hα _ y φ hφ => by
      have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
        (hα.horiz_mem φ hφ) (hα.vert_mem y)
      have := hasPullback_symmetry (c'.map φ) (α.app y)
      have : IsIso _ := hT _ (hα.adm_defect φ hφ)
      exact isPullback_of_isIso_defect ⟨α.naturality φ⟩)
    _ f.hom.property φ trivial

/-- A string of isomorphisms goes to a half grid all of whose maps are isomorphisms, the
maps being those of the string. Fails if the half grid does not come from the string by the
column projection.
Catalogue: ht-con-the-functor-2-9-embedding-admissible-n-strings-into-half-gri. -/
theorem AdmissibleTriple.stringToHalfGrid_isIso (T : AdmissibleTriple C) (n : ℕ)
    (s : T.AdmissibleString n) (hs : ∀ ⦃x y⦄ (φ : x ⟶ y), IsIso (s.obj.obj.map φ))
    {x y : HalfGridShape n} (φ : x ⟶ y) :
    IsIso (((T.stringToHalfGrid n).obj s).obj.obj.map φ) :=
  hs ((HalfGridShape.proj n).map φ)

/-- The image of a string `s` under (2.9) has the entry `s j` at `(i, j)`. Fails if the half grid
is constant at one entry or the projection is not `(i, j) ↦ j`.
Catalogue: ht-con-the-functor-2-9-embedding-admissible-n-strings-into-half-gri. -/
theorem AdmissibleTriple.stringToHalfGrid_obj_obj (T : AdmissibleTriple C) (n : ℕ)
    (s : T.AdmissibleString n) (x : HalfGridShape n) :
    ((T.stringToHalfGrid n).obj s).obj.obj.obj x = s.obj.obj.obj x.obj.2 :=
  rfl

/-- The vertical maps of the image of (2.9) are isomorphisms (identities). Fails if the entry
depends on the row `i`.
Catalogue: ht-con-the-functor-2-9-embedding-admissible-n-strings-into-half-gri. -/
theorem AdmissibleTriple.stringToHalfGrid_isIso_vert (T : AdmissibleTriple C) (n : ℕ)
    (s : T.AdmissibleString n) {x y : HalfGridShape n} (φ : x ⟶ y) (h : x.obj.2 = y.obj.2) :
    IsIso (((T.stringToHalfGrid n).obj s).obj.obj.map φ) := by
  obtain ⟨⟨i, j⟩, hx⟩ := x
  obtain ⟨⟨i', j'⟩, hy⟩ := y
  obtain rfl : j = j' := h
  change IsIso (s.obj.obj.map (𝟙 _))
  rw [Functor.map_id]
  infer_instance

/-- The functor (2.9) is faithful. Fails if the half grid forgets entries of the string.
Catalogue: ht-con-the-functor-2-9-embedding-admissible-n-strings-into-half-gri. -/
theorem AdmissibleTriple.stringToHalfGrid_faithful (T : AdmissibleTriple C) (n : ℕ) :
    (T.stringToHalfGrid n).Faithful where
  map_injective {_ _} {_ _} h := by
    ext j
    exact congrArg (fun γ => γ.hom.hom.app ⟨(j.unop, j), le_rfl⟩) h

/-- On a vertical morphism the canonical pseudofunctor is `C_vert → Corr(C)`, `X ← X → Y`, on the
nose. Fails if the apex or the legs are taken from the wrong corner.
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
theorem Corr.ofCartesianGrid_map_vert {K : CorrespondenceClasses C} {c : I × Jᵒᵖ ⥤ C}
    (hc : K.IsCartesianGrid c) {i₀ i₁ : I} (f : i₀ ⟶ i₁) (j : J) :
    (Corr.ofCartesianGrid c hc).map (f ×ₘ 𝟙 j).toLoc =
      (Corr.vertFunctor K.vert le_rfl).map (Quiver.Hom.toLoc
        (⟨c.map (f ×ₘ 𝟙 (op j)), hc.vert_mem f (op j)⟩ :
          (⟨c.obj (i₀, op j)⟩ : WideSubcategory K.vert) ⟶ ⟨c.obj (i₁, op j)⟩)) := by
  change (⟨hc.span (f ×ₘ 𝟙 j)⟩ : Core _) = ⟨⟨_, 𝟙 _, c.map (f ×ₘ 𝟙 (op j)), _, _⟩⟩
  unfold CorrespondenceClasses.IsCartesianGrid.span
  congr 2
  simp only [op_id, ← prod_id, Functor.map_id]

/-- On a horizontal morphism the canonical pseudofunctor is `(C_horiz)ᵒᵖ → Corr(C)`, `Y ← X → X`,
on the nose. Fails if the apex or the legs are taken from the wrong corner.
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
theorem Corr.ofCartesianGrid_map_horiz {K : CorrespondenceClasses C} {c : I × Jᵒᵖ ⥤ C}
    (hc : K.IsCartesianGrid c) (i : I) {j₀ j₁ : J} (g : j₀ ⟶ j₁) :
    (Corr.ofCartesianGrid c hc).map (𝟙 i ×ₘ g).toLoc =
      (Corr.horizFunctor K.horiz le_rfl).map (Quiver.Hom.toLoc (Quiver.Hom.op
        (⟨c.map (𝟙 i ×ₘ g.op), hc.horiz_mem i g⟩ :
          (⟨c.obj (i, op j₁)⟩ : WideSubcategory K.horiz) ⟶ ⟨c.obj (i, op j₀)⟩))) := by
  change (⟨hc.span (𝟙 i ×ₘ g)⟩ : Core _) = ⟨⟨_, c.map (𝟙 i ×ₘ g.op), 𝟙 _, _, _⟩⟩
  unfold CorrespondenceClasses.IsCartesianGrid.span
  congr 2
  simp only [← prod_id, Functor.map_id]

/-- Degenerate case: the canonical pseudofunctor of a constant grid sends every morphism to the
identity correspondence. Fails if the apex is not `c (i, j')` or a leg is not a map of `c`.
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
theorem Corr.ofCartesianGrid_const {K : CorrespondenceClasses C} (X : C) {x y : I × J}
    (φ : x ⟶ y) :
    (Corr.ofCartesianGrid _ (K.isCartesianGrid_const (I := I) (J := J) X)).map φ.toLoc =
      𝟙 (⟨X⟩ : Corr K) :=
  rfl

/-- On a vertical morphism the 1-truncated canonical map is `C_vert → HoCorr(C)`, `X ← X → Y`.
Fails if the apex or the legs are taken from the wrong corner.
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
theorem HoCorr.ofCartesianGrid_map_vert {K : CorrespondenceClasses C} {c : I × Jᵒᵖ ⥤ C}
    (hc : K.IsCartesianGrid c) {i₀ i₁ : I} (f : i₀ ⟶ i₁) (j : J) :
    (HoCorr.ofCartesianGrid c hc).map (f ×ₘ 𝟙 j) =
      (HoCorr.vertFunctor K.vert le_rfl).map (X := ⟨c.obj (i₀, op j)⟩) (Y := ⟨c.obj (i₁, op j)⟩)
        ⟨c.map (f ×ₘ 𝟙 (op j)), hc.vert_mem f (op j)⟩ :=
  Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, op_id, ← prod_id, Iso.refl_hom,
      Category.comp_id, Functor.map_id])
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, op_id, Iso.refl_hom,
      Category.id_comp])))

/-- On a horizontal morphism the 1-truncated canonical map is `(C_horiz)ᵒᵖ → HoCorr(C)`,
`Y ← X → X`. Fails if the apex or the legs are taken from the wrong corner.
Catalogue: ht-con-the-canonical-maps-2-6-2-7-seq-grid-c-cu-corr-c. -/
theorem HoCorr.ofCartesianGrid_map_horiz {K : CorrespondenceClasses C} {c : I × Jᵒᵖ ⥤ C}
    (hc : K.IsCartesianGrid c) (i : I) {j₀ j₁ : J} (g : j₀ ⟶ j₁) :
    (HoCorr.ofCartesianGrid c hc).map (𝟙 i ×ₘ g) =
      (HoCorr.horizFunctor K.horiz le_rfl).map (Quiver.Hom.op
        (⟨c.map (𝟙 i ×ₘ g.op), hc.horiz_mem i g⟩ :
          (⟨c.obj (i, op j₁)⟩ : WideSubcategory K.horiz) ⟶ ⟨c.obj (i, op j₀)⟩)) :=
  Quotient.sound (Nonempty.intro (Span.mkIso (Iso.refl _)
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, Quiver.Hom.unop_op, Iso.refl_hom,
      Category.id_comp])
    (by simp only [CorrespondenceClasses.IsCartesianGrid.span, ← prod_id, Quiver.Hom.unop_op,
      Iso.refl_hom, Category.comp_id, Functor.map_id])))

/-- Map (2.17) at `l = 0` restricts, on vertical maps, to `Φ|_{C_vert} = Corr.restrictVert Φ`.
Fails if the restriction is not along the canonical map of the grid.
Catalogue: ht-con-the-map-2-15-2-17-factoring-the-theorem-2-2-7-map-through-th. -/
theorem Corr.gridRestriction_map_vert {T : AdmissibleTriple C} {S : Type*} [Bicategory S]
    (Φ : Corr T.toCorrespondenceClasses ⥤ᵖ S) {c : I × Jᵒᵖ ⥤ C} (hc : T.IsCartesianGrid c)
    {i₀ i₁ : I} (f : i₀ ⟶ i₁) (j : J) :
    (Corr.gridRestriction c hc Φ).map (f ×ₘ 𝟙 j).toLoc =
      (Corr.restrictVert Φ).map (Quiver.Hom.toLoc
        (⟨c.map (f ×ₘ 𝟙 (op j)), hc.vert_mem f (op j)⟩ :
          (⟨c.obj (i₀, op j)⟩ : WideSubcategory T.vert) ⟶ ⟨c.obj (i₁, op j)⟩)) :=
  congrArg Φ.map (Corr.ofCartesianGrid_map_vert hc f j)

/-- Map (2.17) at `l = 0` restricts, on horizontal maps, to `Φ_! = Corr.restrictShriek Φ`. Fails if
the restriction is not along the canonical map of the grid.
Catalogue: ht-con-the-map-2-15-2-17-factoring-the-theorem-2-2-7-map-through-th. -/
theorem Corr.gridRestriction_map_horiz {T : AdmissibleTriple C} {S : Type*} [Bicategory S]
    (Φ : Corr T.toCorrespondenceClasses ⥤ᵖ S) {c : I × Jᵒᵖ ⥤ C} (hc : T.IsCartesianGrid c)
    (i : I) {j₀ j₁ : J} (g : j₀ ⟶ j₁) :
    (Corr.gridRestriction c hc Φ).map (𝟙 i ×ₘ g).toLoc =
      (Corr.restrictShriek Φ).map (Quiver.Hom.toLoc (Quiver.Hom.op
        (⟨c.map (𝟙 i ×ₘ g.op), hc.horiz_mem i g⟩ :
          (⟨c.obj (i, op j₁)⟩ : WideSubcategory T.horiz) ⟶ ⟨c.obj (i, op j₀)⟩))) :=
  congrArg Φ.map (Corr.ofCartesianGrid_map_horiz hc i g)

/-- Degenerate case: on a constant grid at `X`, map (2.17) at `l = 0` sends every morphism to `Φ`
of the identity correspondence of `X`. Fails if the restriction is not along the canonical map of
the grid.
Catalogue: ht-con-the-map-2-15-2-17-factoring-the-theorem-2-2-7-map-through-th. -/
theorem Corr.gridRestriction_const {K : CorrespondenceClasses C} {S : Type*} [Bicategory S]
    (Φ : Corr K ⥤ᵖ S) (X : C) {x y : I × J} (φ : x ⟶ y) :
    (Corr.gridRestriction _ (K.isCartesianGrid_const (I := I) (J := J) X) Φ).map φ.toLoc =
      Φ.map (𝟙 (⟨X⟩ : Corr K)) :=
  congrArg Φ.map (Corr.ofCartesianGrid_const X φ)

/-- `F_n` is postcomposition with `F`. Fails if `F_n` sends a half grid to anything other than `c ⋙
F` (for instance the constant diagram at `F` of the apex).
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
theorem AdmissibleTriple.primeHalfGridMap_obj_obj {T : AdmissibleTriple C}
    {T' : AdmissibleTriple D} (n : ℕ) (F : C ⥤ D)
    (hF : T.toCorrespondenceClasses.Preserves T'.toCorrespondenceClasses F)
    (hadm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T.adm f → T'.adm (F.map f)) (X : T.PrimeHalfGrid n) :
    ((AdmissibleTriple.primeHalfGridMap n F hF hadm).obj X).obj.obj = X.obj.obj ⋙ F :=
  rfl

/-- `F_n` is faithful when `F` is. Fails if `F_n` forgets components.
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
theorem AdmissibleTriple.primeHalfGridMap_faithful {T : AdmissibleTriple C}
    {T' : AdmissibleTriple D} (n : ℕ) (F : C ⥤ D) [F.Faithful]
    (hF : T.toCorrespondenceClasses.Preserves T'.toCorrespondenceClasses F)
    (hadm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T.adm f → T'.adm (F.map f)) :
    (AdmissibleTriple.primeHalfGridMap n F hF hadm).Faithful where
  map_injective {_ _} {_ _} h := by
    ext x
    exact F.map_injective (congrArg (fun γ => γ.hom.hom.app x) h)

/-- `Ψ_n` is a left Kan extension of `Φ_n` along `F_n`. Fails if `Ψ_n` is any other extension or is
taken along another functor.
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
theorem AdmissibleTriple.levelwiseLan_isLeftKanExtension {T : AdmissibleTriple C}
    {T' : AdmissibleTriple D} (n : ℕ) (F : C ⥤ D)
    (hF : T.toCorrespondenceClasses.Preserves T'.toCorrespondenceClasses F)
    (hadm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T.adm f → T'.adm (F.map f)) {E : Type*} [Category E]
    (Φ : T.PrimeHalfGrid n ⥤ E)
    [(AdmissibleTriple.primeHalfGridMap n F hF hadm).HasLeftKanExtension Φ] :
    (AdmissibleTriple.levelwiseLan n F hF hadm Φ).IsLeftKanExtension
      ((AdmissibleTriple.primeHalfGridMap n F hF hadm).leftKanExtensionUnit Φ) := by
  unfold AdmissibleTriple.levelwiseLan
  infer_instance

/-- Degenerate case `F = 𝟭`, `T' = T`: `F_n` is the identity functor. Fails if `F_n` is not
postcomposition with `F`.
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
theorem AdmissibleTriple.primeHalfGridMap_id {T : AdmissibleTriple C} (n : ℕ)
    (hF : T.toCorrespondenceClasses.Preserves T.toCorrespondenceClasses (𝟭 C)) :
    AdmissibleTriple.primeHalfGridMap n (𝟭 C) hF (fun _ _ _ h => h) = 𝟭 _ :=
  rfl

/-- Degenerate case `F = 𝟭`, `T' = T`: `Ψ_n ≅ Φ_n`. Fails if `Ψ_n` is not a left Kan extension
along `F_n`, or if `F_n` is not the identity for `F = 𝟭`.
Catalogue: ht-con-simplicial-functor-constructed-levelwise-as-a-left-kan-exten. -/
theorem AdmissibleTriple.levelwiseLan_id {T : AdmissibleTriple C} (n : ℕ)
    (hF : T.toCorrespondenceClasses.Preserves T.toCorrespondenceClasses (𝟭 C)) {E : Type*}
    [Category E] (Φ : T.PrimeHalfGrid n ⥤ E)
    [(AdmissibleTriple.primeHalfGridMap n (𝟭 C) hF fun _ _ _ h => h).HasLeftKanExtension Φ] :
    Nonempty (AdmissibleTriple.levelwiseLan n (𝟭 C) hF (fun _ _ _ h => h) Φ ≅ Φ) := by
  have := AdmissibleTriple.levelwiseLan_isLeftKanExtension n (𝟭 C) hF (fun _ _ _ h => h) Φ
  have : Φ.IsLeftKanExtension (L := AdmissibleTriple.primeHalfGridMap n (𝟭 C) hF
      fun _ _ _ h => h) Φ.leftUnitor.inv := Functor.isLeftKanExtensionId Φ
  exact ⟨Functor.leftKanExtensionUnique _
    ((AdmissibleTriple.primeHalfGridMap n (𝟭 C) hF fun _ _ _ h => h).leftKanExtensionUnit Φ) Φ
    Φ.leftUnitor.inv⟩

end CategoryTheory

namespace CategoryTheory.GridSets

open CategoryTheory Limits Opposite CategoryTheory.Prod

/-- The map `Bool → Unit` as a functor `[1] ⥤ Type`. -/
def boolToUnit : Fin 2 ⥤ Type := ComposableArrows.mk₁ (TypeCat.ofHom fun _ : Bool => ())

/-- The reversal `[1]ᵒᵖ ⥤ [1]`, `j ↦ 1 - j`. -/
def finTwoReverse : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj j := Fin.rev j.unop
  map f := homOfLE (Fin.rev_le_rev.2 (leOfHom f.unop))

/-- The box product `(i, j) ↦ A i × B j` of `A : I ⥤ Type` and `B : Jᵒᵖ ⥤ Type`. -/
def boxProd {I J : Type*} [Category I] [Category J] (A : I ⥤ Type) (B : Jᵒᵖ ⥤ Type) :
    I × Jᵒᵖ ⥤ Type where
  obj x := A.obj x.1 × B.obj x.2
  map f := TypeCat.ofHom (Prod.map (A.map f.1) (B.map f.2))
  map_id x := by
    ext ⟨a, b⟩ <;> simp
  map_comp f g := by
    ext ⟨a, b⟩ <;> simp

/-- The action of the box product on elements. -/
@[simp]
theorem boxProd_map_apply {I J : Type*} [Category I] [Category J] (A : I ⥤ Type)
    (B : Jᵒᵖ ⥤ Type) {x y : I × Jᵒᵖ} (f : x ⟶ y) (p : A.obj x.1 × B.obj x.2) :
    (boxProd A B).map f p = (A.map f.1 p.1, B.map f.2 p.2) :=
  rfl

/-- The defect of a commutative square whose top map is a monomorphism is a
monomorphism. -/
theorem mono_defect_of_mono_fst {P X Y Z : Type} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : CommSq fst snd f g) [HasPullback f g] [Mono fst] : Mono sq.defect :=
  mono_of_mono_fac (pullback.lift_fst _ _ sq.w)

/-- The defect of a commutative square whose left map is a monomorphism is a
monomorphism. -/
theorem mono_defect_of_mono_snd {P X Y Z : Type} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : CommSq fst snd f g) [HasPullback f g] [Mono snd] : Mono sq.defect :=
  mono_of_mono_fac (pullback.lift_snd _ _ sq.w)

/-- The indicator `[1] × [1]ᵒᵖ ⥤ [1]` of the corner `(1, 0)`, `(i, j) ↦ min i (1 - j)`. -/
def corner : Fin 2 × (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj x := min x.1 (Fin.rev x.2.unop)
  map f := homOfLE (min_le_min (leOfHom f.1) (Fin.rev_le_rev.2 (leOfHom f.2.unop)))

/-- A map of `[1] ⥤ Type` between equal objects is a monomorphism (it is the
identity). -/
theorem mono_map_of_eq (A : Fin 2 ⥤ Type) {a b : Fin 2} (φ : a ⟶ b) (h : a = b) :
    Mono (A.map φ) := by
  subst h
  rw [Subsingleton.elim φ (𝟙 a), A.map_id]
  exact IsIso.mono_of_iso _

/-- The components `A 0 → A x` of the unique map out of the constant diagram at `A 0`. -/
def fromZero (A : Fin 2 ⥤ Type) : (Functor.const (Fin 2)).obj (A.obj 0) ⟶ A where
  app x := A.map (homOfLE (Fin.zero_le x))
  naturality x y φ := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, ← A.map_comp]
    rfl

/-- Sets with all maps vertical and horizontal and the monomorphisms (injections) admissible.
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
def monoTriple : AdmissibleTriple (Type) where
  vert := ⊤
  horiz := ⊤
  adm := MorphismProperty.monomorphisms _
  adm_le_vert := le_top
  adm_le_horiz := le_top
  adm_isStableUnderBaseChangeAgainst_vert :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 inferInstance
  adm_isStableUnderBaseChangeAgainst_horiz :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 inferInstance
  adm_hasOfPostcompProperty := ⟨fun f g _ h => by
    have : Mono (f ≫ g) := h
    exact (mono_of_mono f g : Mono f)⟩

/-- The box product of set-valued functors is a Cartesian grid.
Catalogue: ht-con-bi-simplicial-1-category-of-cartesian-grids-grid-c-adm-vert. -/
theorem boxProd_isCartesianGrid {I J : Type*} [Category I] [Category J] (A : I ⥤ Type)
    (B : Jᵒᵖ ⥤ Type) : monoTriple.IsCartesianGrid (boxProd A B) where
  vert_mem _ _ := trivial
  horiz_mem := fun _ {_ _} _ => trivial
  isPullback f g := by
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp]
      simp
    · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h₁, h₂⟩
      have e₁ := congrArg _root_.Prod.fst h₁
      have e₂ := congrArg _root_.Prod.snd h₂
      simp only [boxProd_map_apply] at e₁ e₂
      exact _root_.Prod.ext (by simpa using e₁) (by simpa using e₂)
    · rintro ⟨a₀, b₀⟩ ⟨a₁, b₁⟩ h
      have e₁ := congrArg _root_.Prod.fst h
      have e₂ := congrArg _root_.Prod.snd h
      simp only [boxProd_map_apply] at e₁ e₂
      refine ⟨(a₀, b₁), _root_.Prod.ext ?_ ?_, _root_.Prod.ext ?_ ?_⟩
      · simp
      · simpa using e₂.symm
      · simpa using e₁
      · simp

/-- The product square `Bool × Bool → Bool × pt, pt × Bool → pt × pt` as a `[1] × [1]ᵒᵖ`-grid of
sets: the box product of `Bool → Unit` with itself.
Catalogue: ht-con-bi-simplicial-1-category-of-cartesian-grids-grid-c-adm-vert. -/
def productGrid : Fin 2 × (Fin 2)ᵒᵖ ⥤ Type := boxProd boolToUnit (finTwoReverse ⋙ boolToUnit)

/-- Witness: the product square of sets, a non-constant square with non-invertible maps, is a
Cartesian grid for `monoTriple` (an object of `Grid_{1,1}(Set)`).
Catalogue: ht-con-bi-simplicial-1-category-of-cartesian-grids-grid-c-adm-vert. -/
theorem productGrid_prepWitness : monoTriple.IsCartesianGrid productGrid :=
  boxProd_isCartesianGrid _ _

/-- The diagonal square `Bool → Bool, Bool → Bool, Bool → pt, Bool → pt` as a `[1] × [1]ᵒᵖ`-grid of
sets; its defect is the diagonal `Bool → Bool × Bool`, injective but not bijective.
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
def diagonalGrid : Fin 2 × (Fin 2)ᵒᵖ ⥤ Type := corner ⋙ boolToUnit

/-- Witness: the diagonal square of sets is a grid with defect for `monoTriple` (injective
defects); it is not Cartesian (`diagonalGrid_not_isCartesianGrid`).
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
theorem diagonalGrid_prepWitness : monoTriple.IsGridWithDefect diagonalGrid where
  vert_mem _ _ := trivial
  horiz_mem := fun _ {_ _} _ => trivial
  adm_defect {i₀ i₁ j₀ j₁} f g := by
    by_cases h : i₀ = 0
    · subst h
      have : Mono (diagonalGrid.map (𝟙 (0 : Fin 2) ×ₘ g.op)) :=
        mono_map_of_eq boolToUnit (corner.map (𝟙 (0 : Fin 2) ×ₘ g.op)) (by simp [corner])
      exact mono_defect_of_mono_fst _
    · have hi₀ : i₀ = 1 := by omega
      subst hi₀
      have hi₁ : i₁ = 1 := le_antisymm (Fin.le_last _) (leOfHom f)
      subst hi₁
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      have : Mono (diagonalGrid.map ((𝟙 (1 : Fin 2)) ×ₘ 𝟙 (op j₁))) :=
        mono_map_of_eq boolToUnit (corner.map (𝟙 (1 : Fin 2) ×ₘ 𝟙 (op j₁))) rfl
      exact mono_defect_of_mono_snd _

/-- Non-instance: the diagonal square is not Cartesian: `true` and `false` agree in `pt` but no
element of the corner `Bool` maps to both. So `diagonalGrid_prepWitness` is a grid with a
genuine (non-invertible) defect.
Catalogue: ht-con-grids-indexed-by-general-1-categories-i-j-maps-i-j-op-c-adm. -/
theorem diagonalGrid_not_isCartesianGrid : ¬ monoTriple.IsCartesianGrid diagonalGrid := by
  intro h
  let φ : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)
  obtain ⟨x, hx₁, hx₂⟩ :=
    Types.exists_of_isPullback (h.isPullback φ φ) (true : Bool) (false : Bool) rfl
  have e : ∀ (ψ : (0 : Fin 2) ⟶ 0) (y : boolToUnit.obj 0), boolToUnit.map ψ y = y := by
    intro ψ y
    rw [Subsingleton.elim ψ (𝟙 _)]
    simp
  have h₁ := (e (corner.map (𝟙 (0 : Fin 2) ×ₘ φ.op)) x).symm.trans hx₁
  have h₂ := (e (corner.map (φ ×ₘ 𝟙 (op (1 : Fin 2)))) x).symm.trans hx₂
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- Witness: the map of strings `const Bool ⟶ (Bool → pt)` has vertical components and injective
defects; its naturality square along `0 ⟶ 1` is the diagonal square of `Bool`, whose defect is not
an isomorphism.
Catalogue: ht-con-half-grid-category-grid-dgnl-c-adm-vert-horiz-with-vert-plus. -/
theorem diagonalString_prepWitness :
    monoTriple.IsVertAdmDefect (⊤ : MorphismProperty (Fin 2)) (fromZero boolToUnit) where
  vert_mem _ := trivial
  horiz_mem _ _ := trivial
  adm_defect φ _ := by
    have : Mono (((Functor.const (Fin 2)).obj (boolToUnit.obj 0)).map φ) := by
      show Mono (𝟙 _)
      infer_instance
    exact mono_defect_of_mono_fst _

end CategoryTheory.GridSets


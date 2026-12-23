import Canon.AlgebraicTopology.Quasicategory.TwoCategory.CorrespondenceDuality
import Canon.AlgebraicTopology.Quasicategory.Cosmos.TwoSided.Sanity

universe v u

open CategoryTheory Limits Opposite Simplicial CategoryTheory.Prod SimplicialCategory
  HomotopicalAlgebra InfinityCosmos

namespace CorrespondenceDualitySanity

/-- Degenerate: `([0] × [0]ᵒᵖ)^{>dgnl}` is empty (nothing lies strictly above the diagonal of
`[0]`).
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem strictHalfGridShape_zero_isEmpty : IsEmpty (StrictHalfGridShape 0) :=
  ⟨fun x => by
    have h := x.property
    have h₁ := x.obj.1.isLt
    have h₂ := x.obj.2.unop.isLt
    rw [Fin.lt_def] at h
    omega⟩

/-- The only object of `([1] × [1]ᵒᵖ)^{>dgnl}` is the apex `(0, 1)`: the diagonal `(0, 0)`,
`(1, 1)` and the point `(1, 0)` below it are excluded.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem strictHalfGridShape_one_obj (x : StrictHalfGridShape 1) : x.obj = (0, op 1) := by
  rcases x with ⟨⟨i, ⟨j⟩⟩, h⟩
  change i < j at h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Degenerate: `Grid^{>0}_dgnl(C)` is a point: any two of its objects have the same (empty)
underlying diagram on objects.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem strictHalfGrid_zero_obj_eq {C : Type u} [Category.{v} C] (T : AdmissibleTriple C)
    (X Y : T.StrictHalfGrid 0) : X.obj.obj.obj = Y.obj.obj.obj :=
  funext fun x => strictHalfGridShape_zero_isEmpty.elim x

/-- Characterisation (box condition): in a strict half grid on `[2]`, the horizontal map
`d (0, 2) → d (0, 1)` lies in `horiz` (it is a side of the box `{0} × [1, 2]ᵒᵖ`).
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem isStrictHalfGrid_horiz {C : Type u} [Category.{v} C] (K : CorrespondenceClasses C)
    {d : StrictHalfGridShape 2 ⥤ C} (hd : K.IsStrictHalfGrid d) :
    K.horiz (d.map (ObjectProperty.homMk (X := (⟨(0, op 2), by decide⟩ : StrictHalfGridShape 2))
      (Y := ⟨(0, op 1), by decide⟩)
      (homOfLE (le_refl (0 : Fin 3)) ×ₘ (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).op))) :=
  (hd (OrderHom.const (Fin 2) (0 : Fin 3)) ⟨Fin.succ, Fin.strictMono_succ.monotone⟩
    (ObjectProperty.lift _ ((OrderHom.const (Fin 2) (0 : Fin 3)).monotone.functor.prod
      (Fin.strictMono_succ.monotone.functor.op)) fun x => Fin.succ_pos x.2.unop)
    fun _ => rfl).horiz_mem 0 (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

/-- The inclusion `([1] × [1]ᵒᵖ)^{>dgnl} ⊆ ([1] × [1]ᵒᵖ)^{≥dgnl}` sends the only object to
the apex `(0, 1)` of the half grid.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem toHalfGridShape_one_obj (x : StrictHalfGridShape 1) :
    ((StrictHalfGridShape.toHalfGridShape 1).obj x).obj = (0, op 1) :=
  strictHalfGridShape_one_obj x

/-- Non-instance: no diagonal point `(i, i)` of `([n] × [n]ᵒᵖ)^{≥dgnl}` is in the image of the
strict part.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem toHalfGridShape_obj_ne_diagonal (n : ℕ) (x : StrictHalfGridShape n) (i : Fin (n + 1)) :
    ((StrictHalfGridShape.toHalfGridShape n).obj x).obj ≠ (i, op i) := fun h => by
  have hx : x.obj.1 < x.obj.2.unop := x.property
  have h' : x.obj = (i, op i) := h
  rw [h'] at hx
  exact lt_irrefl _ hx

/-- Restricting a half grid on `[1]` to the strict part keeps its apex `(0, 1)` (and
forgets the diagonal `(0, 0)`, `(1, 1)`).
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGrid_toStrict_one_apex {C : Type u} [Category.{v} C] (T : AdmissibleTriple C)
    (X : T.HalfGrid 1) (x : StrictHalfGridShape 1) :
    ((AdmissibleTriple.HalfGrid.toStrict T 1).obj X).obj.obj.obj x =
      X.obj.obj.obj ⟨(0, op 1), by decide⟩ :=
  congrArg X.obj.obj.obj (ObjectProperty.FullSubcategory.ext (strictHalfGridShape_one_obj x))

/-- Characterisation (naturality of restriction, GR's `(4.9) ⇒ (4.10)`): cutting off the diagonal
commutes with restriction along an injective `θ : [m] → [n]`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGrid_toStrict_restrict {C : Type u} [Category.{v} C] (T : AdmissibleTriple C)
    {m n : ℕ} (θ : Fin (m + 1) ↪o Fin (n + 1)) (X : T.HalfGrid n) :
    (AdmissibleTriple.HalfGrid.toStrict T m).obj
        ((AdmissibleTriple.HalfGrid.restrict T θ.toOrderHom).obj X) =
      (AdmissibleTriple.StrictHalfGrid.restrict T θ).obj
        ((AdmissibleTriple.HalfGrid.toStrict T n).obj X) :=
  rfl

/-- The component of `(4.9) ⇒ (4.10)` at `[1]` keeps the apex `(0, 1)` of a half grid.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridToStrict_app_one_apex {C : Type u} [Category.{v} C] (T : AdmissibleTriple C)
    (X : T.HalfGrid 1) (x : StrictHalfGridShape 1) :
    ((T.halfGridToStrict.app (op ⟨⦋1⦌⟩)).toFunctor.obj X).obj.obj.obj x =
      X.obj.obj.obj ⟨(0, op 1), by decide⟩ :=
  halfGrid_toStrict_one_apex T X x

/-- Degenerate: the component of `(4.9) ⇒ (4.10)` at `[0]` lands in the point `Grid^{>0}`: the
images of any two half grids on `[0]` have the same (empty) diagram on objects.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridToStrict_app_zero {C : Type u} [Category.{v} C] (T : AdmissibleTriple C)
    (X Y : T.HalfGrid 0) :
    ((T.halfGridToStrict.app (op ⟨⦋0⦌⟩)).toFunctor.obj X).obj.obj.obj =
      ((T.halfGridToStrict.app (op ⟨⦋0⦌⟩)).toFunctor.obj Y).obj.obj.obj :=
  strictHalfGrid_zero_obj_eq T _ _

/-- Characterisation: `E → E′` is a functor over `(mono Δ)ᵒᵖ`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem grothendieckHalfGridToStrict_comp_forget {C : Type u} [Category.{v} C]
    (T : AdmissibleTriple C) :
    T.grothendieckHalfGridToStrict ⋙ Grothendieck.forget _ = Grothendieck.forget _ :=
  Grothendieck.functor_comp_forget

/-- `E → E′` sends a half grid on `[1]` to a strict half grid on `[1]` with the same apex
`(0, 1)`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem grothendieckHalfGridToStrict_one_apex {C : Type u} [Category.{v} C]
    (T : AdmissibleTriple C) (X : T.HalfGrid 1) (x : StrictHalfGridShape 1) :
    (T.grothendieckHalfGridToStrict.obj ⟨op ⟨⦋1⦌⟩, X⟩).fiber.obj.obj.obj x =
      X.obj.obj.obj ⟨(0, op 1), by decide⟩ :=
  halfGrid_toStrict_one_apex T X x

/-- Characterisation (objects of (4.9)): every object of `Grid^{≥n}_dgnl(C) ×_{C^{n+1}} {c, ..., c}`
has diagonal entries `c`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridFiber_diagonal {C : Type u} [Category.{v} C] (T : AdmissibleTriple C) (c : C)
    {n : ℕ} (X : T.HalfGridFiber c n) (i : Fin (n + 1)) :
    X.1.obj.obj.obj ⟨(i, op i), le_rfl⟩ = c :=
  congrFun X.2 i

/-- Characterisation (morphisms of (4.9), a non-full subcategory): every 1-morphism of
`Grid^{≥n}_dgnl(C) ×_{C^{n+1}} {c, ..., c}` is the identity of `c` on each diagonal entry.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridFiber_map_diagonal {C : Type u} [Category.{v} C] (T : AdmissibleTriple C) (c : C)
    {n : ℕ} {X Y : T.HalfGridFiber c n} (φ : X ⟶ Y) (i : Fin (n + 1)) :
    φ.1.hom.hom.app ⟨(i, op i), le_rfl⟩ =
      eqToHom ((halfGridFiber_diagonal T c X i).trans (halfGridFiber_diagonal T c Y i).symm) := by
  have := φ.2
  have h := IsHomLift.fac' (AdmissibleTriple.HalfGrid.diagonal T n) (𝟙 fun _ => c) φ.1
  have hi := congrFun h i
  simp only [Category.id_comp, Pi.comp_apply, Functor.eqToHom_proj, eqToHom_trans] at hi
  exact hi

/-- Degenerate: `Grid^{≥0}_dgnl(C) ×_C {c}` is a point on objects: any two of its objects have the
same underlying diagram on objects (the single entry `(0, 0)` being `c`).
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridFiber_zero_obj_eq {C : Type u} [Category.{v} C] (T : AdmissibleTriple C) (c : C)
    (X Y : T.HalfGridFiber c 0) : X.1.obj.obj.obj = Y.1.obj.obj.obj := by
  funext x
  obtain ⟨⟨i, ⟨j⟩⟩, h⟩ := x
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (halfGridFiber_diagonal T c X 0).trans (halfGridFiber_diagonal T c Y 0).symm

/-- Agreement: restricting an object of (4.9) along `θ` restricts its underlying half grid.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridFiber_restrict_obj {C : Type u} [Category.{v} C] (T : AdmissibleTriple C) (c : C)
    {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (X : T.HalfGridFiber c n) :
    ((AdmissibleTriple.HalfGridFiber.restrict T c θ).obj X).1 =
      (AdmissibleTriple.HalfGrid.restrict T θ).obj X.1 :=
  rfl

/-- Agreement: `(4.9) ⇒ (4.10)` is the restriction of the whole-Grid transformation
`halfGridToStrict` to the fibre over the constant diagonal `c`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridFiberToStrict_app {C : Type u} [Category.{v} C] (T : AdmissibleTriple C) (c : C)
    (n : (WideSubcategory (MorphismProperty.monomorphisms SimplexCategory))ᵒᵖ) :
    (T.halfGridFiberToStrict c).app n =
      (T.halfGridFiberInclusion c).app (op n.unop.obj) ≫ T.halfGridToStrict.app n :=
  rfl

/-- The component of `(4.9) ⇒ (4.10)` at `[1]` keeps the apex `(0, 1)` of a half grid with
diagonal `c`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem halfGridFiberToStrict_app_one_apex {C : Type u} [Category.{v} C] (T : AdmissibleTriple C)
    (c : C) (X : T.HalfGridFiber c 1) (x : StrictHalfGridShape 1) :
    (((T.halfGridFiberToStrict c).app (op ⟨⦋1⦌⟩)).toFunctor.obj X).obj.obj.obj x =
      X.1.obj.obj.obj ⟨(0, op 1), by decide⟩ :=
  halfGrid_toStrict_one_apex T X.1 x

/-- Characterisation: GR's `E → E′` is a functor over `(mono Δ)ᵒᵖ`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem grothendieckHalfGridFiberToStrict_comp_forget {C : Type u} [Category.{v} C]
    (T : AdmissibleTriple C) (c : C) :
    T.grothendieckHalfGridFiberToStrict c ⋙ Grothendieck.forget _ = Grothendieck.forget _ :=
  Grothendieck.functor_comp_forget

/-- GR's `E → E′` sends a half grid on `[1]` with diagonal `c` to a strict half grid on
`[1]` with the same apex `(0, 1)`.
Catalogue: ht-con-the-functor-n-grid-n-dgnl-c. -/
theorem grothendieckHalfGridFiberToStrict_one_apex {C : Type u} [Category.{v} C]
    (T : AdmissibleTriple C) (c : C) (X : T.HalfGridFiber c 1) (x : StrictHalfGridShape 1) :
    ((T.grothendieckHalfGridFiberToStrict c).obj ⟨op ⟨⦋1⦌⟩, X⟩).fiber.obj.obj.obj x =
      X.1.obj.obj.obj ⟨(0, op 1), by decide⟩ :=
  halfGrid_toStrict_one_apex T X.1 x

/-- The reflection of `([1] × [1]ᵒᵖ)^{≥dgnl}` exchanges the objects `(0, 0)` and `(1, 1)`
of a correspondence `c (0, 0) ← c (0, 1) → c (1, 1)` and fixes its apex `(0, 1)`: it swaps the legs.
Catalogue: ht-def-the-canonical-anti-involution-on-corr-c. -/
theorem reflect_obj_one :
    ((HalfGridShape.reflect 1).obj ⟨(0, op 0), le_rfl⟩).obj = (1, op 1) ∧
      ((HalfGridShape.reflect 1).obj ⟨(0, op 1), by decide⟩).obj = (0, op 1) :=
  ⟨rfl, rfl⟩

/-- The reflection `(i, j) ↦ (n - j, n - i)` is an involution.
Catalogue: ht-def-the-canonical-anti-involution-on-corr-c. -/
theorem reflect_reflect (n : ℕ) (x : HalfGridShape n) :
    (HalfGridShape.reflect n).obj ((HalfGridShape.reflect n).obj x) = x :=
  ObjectProperty.FullSubcategory.ext (Prod.ext (Fin.rev_rev _) (congrArg op (Fin.rev_rev _)))

/-- `$ ∘ $ = id` on morphisms (for `vert = horiz`, `adm = isom`).
Catalogue: ht-def-the-canonical-anti-involution-on-corr-c. -/
theorem antiInvolution_antiInvolution {C : Type u} [Category.{v} C] {K : CorrespondenceClasses C}
    (h : K.vert = K.horiz) {X Y : HoCorr K} (φ : X ⟶ Y) :
    ((HoCorr.antiInvolution h).map ((HoCorr.antiInvolution h).map φ).unop).unop = φ := by
  obtain ⟨s⟩ := φ
  rfl

/-- Characterisation: `$` swaps vertical and horizontal arrows: the vertical correspondence
`X ← X → Y` of `f` goes to the horizontal correspondence `Y ← X → X` of `f`.
Catalogue: ht-def-the-canonical-anti-involution-on-corr-c. -/
theorem antiInvolution_map_vertFunctor {C : Type u} [Category.{v} C] {K : CorrespondenceClasses C}
    (h : K.vert = K.horiz) (P : MorphismProperty C) [P.IsMultiplicative] (hP : P ≤ K.vert)
    {X Y : WideSubcategory P} (f : X ⟶ Y) :
    ((HoCorr.antiInvolution h).map ((HoCorr.vertFunctor P hP).map f)).unop =
      (HoCorr.horizFunctor P (hP.trans h.le)).map f.op :=
  rfl

/-- The pseudofunctor `$ : Corr K → (Corr K)ᵒᵖ` is the identity on objects and swaps the
two legs of a correspondence `X ← S → Y`, keeping its apex `S`.
Catalogue: ht-def-the-canonical-anti-involution-on-corr-c. -/
theorem corr_antiInvolution_obj_map {C : Type u} [Category.{v} C] {K : CorrespondenceClasses C}
    (h : K.vert = K.horiz) {X Y : Corr K} (s : X ⟶ Y) :
    (Corr.antiInvolution h).obj X = op X ∧
      ((Corr.antiInvolution h).map s).unop.of.apex = s.of.apex ∧
      ((Corr.antiInvolution h).map s).unop.of.l = s.of.r ∧
        ((Corr.antiInvolution h).map s).unop.of.r = s.of.l :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `$ ∘ $ = id` on the 1-cells of `Corr K`.
Catalogue: ht-def-the-canonical-anti-involution-on-corr-c. -/
theorem corr_antiInvolution_map_map {C : Type u} [Category.{v} C] {K : CorrespondenceClasses C}
    (h : K.vert = K.horiz) {X Y : Corr K} (s : X ⟶ Y) :
    ((Corr.antiInvolution h).map ((Corr.antiInvolution h).map s).unop).unop = s :=
  rfl

/-- Agreement: `HoCorr.antiInvolution` is the truncation of `Corr.antiInvolution`: on the class of
a correspondence it is the class of its image under the pseudofunctor.
Catalogue: ht-def-the-canonical-anti-involution-on-corr-c. -/
theorem hoCorr_antiInvolution_map_mk {C : Type u} [Category.{v} C] {K : CorrespondenceClasses C}
    (h : K.vert = K.horiz) {X Y : C} (s : Span K.horiz K.vert X Y) :
    ((HoCorr.antiInvolution h).map (Quotient.mk _ s : (⟨X⟩ : HoCorr K) ⟶ ⟨Y⟩)).unop =
      (Quotient.mk _ ((Corr.antiInvolution h).map (⟨s⟩ : (⟨X⟩ : Corr K) ⟶ ⟨Y⟩)).unop.of :
        (⟨Y⟩ : HoCorr K) ⟶ ⟨X⟩) :=
  rfl

section Collage

variable {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)

/-- Characterisation (fibre over `0`): a vertex of `col(f, g)` over `0 ∈ Δ[1]` lies over a vertex
of `A`: its `C`-vertex is `f` of its `A`-part.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collage_vertex_over_zero (x : (SSet.collage f g) _⦋0⦌)
    (hx : ∀ i, (x : SSet.CollageSimplex f g ⦋0⦌).ρ i = 0) :
    ∃ y : A _⦋0⦌, f.app _ y = (x : SSet.CollageSimplex f g ⦋0⦌).c :=
  ⟨(x : SSet.CollageSimplex f g ⦋0⦌).a OrderHom.id hx,
    ((x : SSet.CollageSimplex f g ⦋0⦌).f_a OrderHom.id hx).trans (C.map_id_apply _ _)⟩

/-- Characterisation (fibre over `1`): a vertex of `col(f, g)` over `1 ∈ Δ[1]` lies over a vertex
of `B`: its `C`-vertex is `g` of its `B`-part.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collage_vertex_over_one (x : (SSet.collage f g) _⦋0⦌)
    (hx : ∀ i, (x : SSet.CollageSimplex f g ⦋0⦌).ρ i = 1) :
    ∃ y : B _⦋0⦌, g.app _ y = (x : SSet.CollageSimplex f g ⦋0⦌).c :=
  ⟨(x : SSet.CollageSimplex f g ⦋0⦌).b OrderHom.id hx,
    ((x : SSet.CollageSimplex f g ⦋0⦌).g_b OrderHom.id hx).trans (C.map_id_apply _ _)⟩

/-- Characterisation (inclusion of `A`): every vertex `y` of `A` gives a vertex of `col(f, g)` over
`0` with `C`-vertex `f y`, whatever `B` is (the fibre over `1` is empty, so no `B`-data is needed).
Catalogue: ht-def-collage-of-a-cospan. -/
theorem exists_collage_vertex (y : A _⦋0⦌) :
    ∃ x : (SSet.collage f g) _⦋0⦌, (∀ i, (x : SSet.CollageSimplex f g ⦋0⦌).ρ i = 0) ∧
      (x : SSet.CollageSimplex f g ⦋0⦌).c = f.app _ y :=
  ⟨({ ρ := OrderHom.const _ 0
      c := f.app _ y
      a := fun m τ _ => A.map (Quiver.Hom.op (X := m) (Y := ⦋0⦌) (.mk τ)) y
      b := fun _ _ h => absurd (h 0) (by simp)
      a_map := fun m _ τ σ _ => A.map_comp_apply (Quiver.Hom.op (X := m) (Y := ⦋0⦌) (.mk τ)) σ.op y
      b_map := fun _ _ _ _ h => absurd (h 0) (by simp)
      f_a := fun m τ _ =>
        ConcreteCategory.congr_hom (f.naturality (Quiver.Hom.op (X := m) (Y := ⦋0⦌) (.mk τ))) y
      g_b := fun _ _ h => absurd (h 0) (by simp) } : SSet.CollageSimplex f g ⦋0⦌),
    fun _ => rfl, rfl⟩

/-- Characterisation: the projection `ρ : col(f, g) → Δ[1]` sends a vertex over `1` to the vertex
`1` of `Δ[1]`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collage_proj_over_one (x : (SSet.collage f g) _⦋0⦌)
    (hx : ∀ i, (x : SSet.CollageSimplex f g ⦋0⦌).ρ i = 1) (i : Fin 1) :
    (SSet.stdSimplex.objEquiv ((SSet.collage.proj f g).app (op ⦋0⦌) x)).toOrderHom i = 1 :=
  hx i

/-- Characterisation (inclusion of `A`): `A ↪ col(f, g)` lies over the vertex `0` of `Δ[1]`:
`collage.inl ≫ collage.proj` is the constant map at `0`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collage_inl_comp_proj :
    SSet.collage.inl f g ≫ SSet.collage.proj f g =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext n y
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

/-- Characterisation (inclusion of `B`): `B ↪ col(f, g)` lies over the vertex `1` of `Δ[1]`:
`collage.inr ≫ collage.proj` is the constant map at `1`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collage_inr_comp_proj :
    SSet.collage.inr f g ≫ SSet.collage.proj f g =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  ext n y
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

/-- Characterisation: the inclusion `A ↪ col(f, g)` lies over `f`: the `C`-simplex of the image of
`y` is `f y`, and its `A`-part on the whole simplex is `y`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collage_inl_app (n : SimplexCategory) (y : A.obj (op n)) :
    ((SSet.collage.inl f g).app (op n) y : SSet.CollageSimplex f g n).c = f.app _ y ∧
      ((SSet.collage.inl f g).app (op n) y : SSet.CollageSimplex f g n).a OrderHom.id
        (fun _ => rfl) = y :=
  ⟨rfl, A.map_id_apply _ _⟩

/-- Characterisation: the inclusion `B ↪ col(f, g)` lies over `g`: the `C`-simplex of the image of
`y` is `g y`, and its `B`-part on the whole simplex is `y`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collage_inr_app (n : SimplexCategory) (y : B.obj (op n)) :
    ((SSet.collage.inr f g).app (op n) y : SSet.CollageSimplex f g n).c = g.app _ y ∧
      ((SSet.collage.inr f g).app (op n) y : SSet.CollageSimplex f g n).b OrderHom.id
        (fun _ => rfl) = y :=
  ⟨rfl, B.map_id_apply _ _⟩

end Collage

/-- Characterisation: a vertex of `col(f, B)` over `0` lies over a vertex of `A` along `f`.
Catalogue: ht-not-collage-of-a-functor-with-an-identity-col-f-b. -/
theorem collageId_vertex_over_zero {A B : SSet.{u}} (f : A ⟶ B) (x : (SSet.collageId f) _⦋0⦌)
    (hx : ∀ i, SSet.CollageSimplex.ρ x i = 0) : ∃ y : A _⦋0⦌, f.app _ y = SSet.CollageSimplex.c x :=
  ⟨SSet.CollageSimplex.a x OrderHom.id hx,
    (SSet.CollageSimplex.f_a x OrderHom.id hx).trans (B.map_id_apply _ _)⟩

/-- Characterisation: a vertex of `col(f, B)` over `1` is its own `B`-part, a vertex of `B`.
Catalogue: ht-not-collage-of-a-functor-with-an-identity-col-f-b. -/
theorem collageId_vertex_over_one {A B : SSet.{u}} (f : A ⟶ B) (x : (SSet.collageId f) _⦋0⦌)
    (hx : ∀ i, SSet.CollageSimplex.ρ x i = 1) :
    SSet.CollageSimplex.b x OrderHom.id hx = SSet.CollageSimplex.c x :=
  (SSet.CollageSimplex.g_b x OrderHom.id hx).trans (B.map_id_apply _ _)

/-- The `n`-simplex of the collage `col(𝟙 C, 𝟙 C) ≅ C × Δ[1]` of the identity cospan of `C` given
by a simplex `c` of `C` and a projection `ρ : [n] → [1]`: both fibre families are faces of `c`.
Catalogue: ht-def-collage-of-a-cospan. -/
def collageSimplexId (C : SSet.{u}) {n : SimplexCategory} (ρ : Fin (n.len + 1) →o Fin 2)
    (c : C.obj (op n)) : SSet.CollageSimplex (𝟙 C) (𝟙 C) n where
  ρ := ρ
  c := c
  a := fun m τ _ => C.map (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) c
  b := fun m τ _ => C.map (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) c
  a_map := fun m _ τ σ _ => C.map_comp_apply (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) σ.op c
  b_map := fun m _ τ σ _ => C.map_comp_apply (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) σ.op c
  f_a := fun _ _ _ => rfl
  g_b := fun _ _ _ => rfl

/-- Example (at the identity cospan, degenerate; the labelled model is `collageEdgeVertex`): the
edge of the collage `col(𝟙 Δ[1], 𝟙 Δ[1]) ≅ Δ[1] × Δ[1]` of the identity cospan of `Δ[1]` from the
vertex `0` of the fibre `A = Δ[1]` over `0` to the vertex `1` of the fibre `B = Δ[1]` over `1`:
`ρ = id`, `c` the nondegenerate edge of `Δ[1]` (RV, Definition F.5.2, with `i = j = 0`).
Catalogue: ht-def-collage-of-a-cospan. -/
def collageSimplexIdEdge : SSet.CollageSimplex (𝟙 Δ[1]) (𝟙 Δ[1]) ⦋1⦌ :=
  collageSimplexId Δ[1] OrderHom.id (SSet.stdSimplex.objMk OrderHom.id)

/-- The model edge crosses from the fibre over `0` to the fibre over `1`, its `A`-vertex
and `B`-vertex being the two distinct vertices `0` and `1` of `Δ[1]`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collageSimplexIdEdge_crosses :
    collageSimplexIdEdge.ρ 0 = 0 ∧ collageSimplexIdEdge.ρ 1 = 1 ∧
      collageSimplexIdEdge.a (m := ⦋0⦌) (OrderHom.const _ 0) (fun _ => rfl) ≠
        collageSimplexIdEdge.b (m := ⦋0⦌) (OrderHom.const _ 1) (fun _ => rfl) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have := congrArg (fun x => SSet.stdSimplex.objEquiv x |>.toOrderHom 0) h
  exact absurd this (by decide)

/-- Example (both fibres points, degenerate; the labelled model is `collageEdgeVertex`): the edge of
the collage of the cospan `Δ[0] –0→ Δ[1] ←1– Δ[0]` (the two vertices of `Δ[1]`) from the point
`A = Δ[0]` over `0` to the point `B = Δ[0]` over `1`: `ρ = id`, `c` the nondegenerate edge of
`Δ[1]`, and `a`, `b` the unique vertices (RV, Definition F.5.2, with `i = j = 0`).
Catalogue: ht-def-collage-of-a-cospan. -/
def collageVertexEdge :
    SSet.CollageSimplex (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ⦋1⦌ where
  ρ := OrderHom.id
  c := SSet.stdSimplex.objMk OrderHom.id
  a := fun m _ _ => SSet.stdSimplex.const 0 0 (op m)
  b := fun m _ _ => SSet.stdSimplex.const 0 0 (op m)
  a_map := fun _ _ _ _ _ => SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  b_map := fun _ _ _ _ _ => SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  f_a := fun _ _ h => SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => (h i).symm)))
  g_b := fun _ _ h => SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => (h i).symm)))

/-- The example edge at the cospan `Δ[0] –0→ Δ[1] ←1– Δ[0]` crosses from the fibre over `0`
to the fibre over `1`: its `A`-vertex and `B`-vertex lie over the two distinct vertices `0` and `1`
of `C = Δ[1]`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collageVertexEdge_crosses :
    collageVertexEdge.ρ 0 = 0 ∧ collageVertexEdge.ρ 1 = 1 ∧
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app _
          (collageVertexEdge.a (m := ⦋0⦌) (OrderHom.const _ 0) (fun _ => rfl)) ≠
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app _
          (collageVertexEdge.b (m := ⦋0⦌) (OrderHom.const _ 1) (fun _ => rfl)) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have := congrArg (fun x => SSet.stdSimplex.objEquiv x |>.toOrderHom 0) h
  exact absurd this (by decide)

/-- Example: the 2-simplex of the collage of the cospan `Δ[1] –δ₂→ Δ[2] ←2– Δ[0]` (the face
`{0, 1}` and the vertex `2` of `Δ[2]`) with `ρ = (0, 0, 1)`, `c` the nondegenerate 2-simplex of
`Δ[2]`, the `A`-part the edge `{0, 1}` corestricted to `A = Δ[1]` (a simplex `τ` of the fibre
`ρ⁻¹(0)` goes to `τ` as a simplex of `Δ[1]`) and the `B`-part the unique vertex of `B = Δ[0]`
(RV, Definition F.5.2, with `i = 1`, `j = 0`, `n = 2`).
Catalogue: ht-def-collage-of-a-cospan. -/
def collageEdgeVertex :
    SSet.CollageSimplex (SSet.stdSimplex.map (SimplexCategory.δ (n := 1) 2))
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ⦋2⦌ where
  ρ := (⟨fun i : Fin 3 => ⟨i / 2, by omega⟩, fun i j hij => by
    change (i : ℕ) / 2 ≤ (j : ℕ) / 2
    exact Nat.div_le_div_right hij⟩ : Fin 3 →o Fin 2)
  c := SSet.stdSimplex.objMk OrderHom.id
  a := fun _ τ h => SSet.stdSimplex.objMk
    ⟨fun i => ⟨τ i, by
        have := congrArg Fin.val (h i)
        change (τ i : ℕ) / 2 = 0 at this
        show (τ i : ℕ) < 2
        omega⟩,
      fun i j hij => by
        change (τ i : ℕ) ≤ τ j
        exact τ.monotone hij⟩
  b := fun m _ _ => SSet.stdSimplex.const 0 0 (op m)
  a_map := fun _ _ _ _ _ => rfl
  b_map := fun _ _ _ _ _ => SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  f_a := fun _ τ h => SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by
      have := congrArg Fin.val (h i)
      change (τ i : ℕ) / 2 = 0 at this
      apply Fin.ext
      change ((Fin.succAbove 2 ⟨τ i, by omega⟩ : Fin 3) : ℕ) = τ i
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
      rfl)))
  g_b := fun _ τ h => SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by
      have := congrArg Fin.val (h i)
      change (τ i : ℕ) / 2 = 1 at this
      have hlt := (τ i).isLt
      change (τ i : ℕ) < 3 at hlt
      apply Fin.ext
      change 2 = (τ i : ℕ)
      omega)))

/-- The model 2-simplex crosses from the fibre over `0` to the fibre over `1`: `ρ` is
`(0, 0, 1)`, and its `A`-vertex at `0` and its `B`-vertex at `2` lie over the two distinct vertices
`0` and `2` of `C = Δ[2]`.
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collageEdgeVertex_crosses :
    collageEdgeVertex.{u}.ρ 0 = 0 ∧ collageEdgeVertex.{u}.ρ 1 = 0 ∧ collageEdgeVertex.{u}.ρ 2 = 1 ∧
      (SSet.stdSimplex.map (SimplexCategory.δ (n := 1) 2)).app _
          (collageEdgeVertex.{u}.a (m := ⦋0⦌) (OrderHom.const (Fin 1) (0 : Fin 3))
            (fun _ => (rfl : collageEdgeVertex.{u}.ρ 0 = 0))) ≠
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).app _
          (collageEdgeVertex.{u}.b (m := ⦋0⦌) (OrderHom.const (Fin 1) (2 : Fin 3))
            (fun _ => (rfl : collageEdgeVertex.{u}.ρ 2 = 1))) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  have := congrArg (fun x => SSet.stdSimplex.objEquiv x |>.toOrderHom 0) h
  exact absurd this (by decide)

/-- The `A`-part of the model 2-simplex on the face `{0, 1}` of the fibre over `0` is the
nondegenerate edge of `A = Δ[1]` (a non-point fibre, with non-degenerate data).
Catalogue: ht-def-collage-of-a-cospan. -/
theorem collageEdgeVertex_a_edge :
    collageEdgeVertex.{u}.a (m := ⦋1⦌) (SimplexCategory.δ (n := 1) 2).toOrderHom (by decide) =
      SSet.stdSimplex.objMk OrderHom.id := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

section TwoSided

open CocartesianSanity TwoSidedSanity

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

/-- Agreement (Theorem 7.1.4): a two-sided fibration is cartesian on the right.
Catalogue: ht-def-two-sided-isofibration-cartesian-on-the-right. -/
theorem isCartesianOnRight_of_isTwoSidedFibration {A B E : C} {c : BinaryFan A B}
    {hc : IsLimit c} {q : E ⟶ A} {p : E ⟶ B} (h : IsTwoSidedFibration hc q p) :
    IsCartesianOnRight hc q p :=
  ⟨h.1.1, h.2.1, h.2.2.1⟩

/-- Non-instance: a span whose `(q, p) : E ⟶ A × B` is not an isofibration is not cartesian on the
right, even if `p` is a cartesian fibration.
Catalogue: ht-def-two-sided-isofibration-cartesian-on-the-right. -/
theorem not_isCartesianOnRight_of_not_fibration {A B E : C} {c : BinaryFan A B} (hc : IsLimit c)
    {q : E ⟶ A} {p : E ⟶ B} (hn : ¬ Fibration (hc.lift (BinaryFan.mk q p))) :
    ¬ IsCartesianOnRight hc q p :=
  fun h => hn h.1

/-- Degenerate instance: in `Ch true` (every functor space the point) every span is cartesian on
the right.
Catalogue: ht-def-two-sided-isofibration-cartesian-on-the-right. -/
theorem isCartesianOnRight_ch {A B E : Ch true} {c : BinaryFan A B} (hc : IsLimit c) (q : E ⟶ A)
    (p : E ⟶ B) : IsCartesianOnRight hc q p :=
  isCartesianOnRight_of_isTwoSidedFibration (isTwoSidedFibration_ch hc q p)

/-- Non-instance: in `Ch false` the identity span `o₀ ← o₀ → o₀` is not cartesian on the right: its
right leg `𝟙 o₀` is not a cartesian fibration.
Catalogue: ht-def-two-sided-isofibration-cartesian-on-the-right. -/
theorem not_isCartesianOnRight_ch {c : BinaryFan (o₀ : Ch false) o₀} (hc : IsLimit c) :
    ¬ IsCartesianOnRight hc (𝟙 o₀) (𝟙 o₀) :=
  fun h => not_isCartesianFibration_ch h.2.1

/-- Agreement (Definition 7.2.1): a cartesian functor between two-sided fibrations over `A × B` is
a 0-arrow of `A\Fib(𝒦)/B`.
Catalogue: ht-def-cartesian-functor-between-two-sided-fibrations. -/
theorem twoSidedFib_hom_of_isTwoSidedCartesianFunctor {A B : C} {c : BinaryFan A B}
    (hc : IsLimit c) {E F : Over c.pt} (f : E ⟶ F)
    (h : IsTwoSidedCartesianFunctor hc (E.hom ≫ c.fst) (E.hom ≫ c.snd) (F.hom ≫ c.fst)
      (F.hom ≫ c.snd) f.left) : (twoSidedFib hc).hom f :=
  ⟨h.1, h.2.1, .of _ ⟨h.2.2.1, h.2.2.2⟩⟩

/-- Non-instance: a map of spans that is not a cartesian functor over `B` is not a cartesian functor
between two-sided fibrations (being cocartesian over `A` does not suffice).
Catalogue: ht-def-cartesian-functor-between-two-sided-fibrations. -/
theorem not_isTwoSidedCartesianFunctor_of_not_isCartesianFunctor {A B E F : C}
    {c : BinaryFan A B} (hc : IsLimit c) {q : E ⟶ A} {p : E ⟶ B} {s : F ⟶ A} {r : F ⟶ B}
    {h : E ⟶ F} (hn : ¬ IsCartesianFunctor r p h (𝟙 B)) :
    ¬ IsTwoSidedCartesianFunctor hc q p s r h :=
  fun H => hn H.2.2.2

/-- Degenerate instance: in `Ch true` every map of spans between spans from `A` to `B` is a
cartesian functor between two-sided fibrations.
Catalogue: ht-def-cartesian-functor-between-two-sided-fibrations. -/
theorem isTwoSidedCartesianFunctor_ch {A B E F : Ch true} {c : BinaryFan A B} (hc : IsLimit c)
    (q : E ⟶ A) (p : E ⟶ B) (s : F ⟶ A) (r : F ⟶ B) (h : E ⟶ F) :
    IsTwoSidedCartesianFunctor hc q p s r h :=
  ⟨isTwoSidedFibration_ch hc q p, isTwoSidedFibration_ch hc s r,
    ⟨isCocartesianFibration_ch s, isCocartesianFibration_ch q, Subsingleton.elim _ _,
      fun _ _ _ _ _ _ _ => isCocartesianArrow_ch _ _ _⟩,
    ⟨isCartesianFibration_ch r, isCartesianFibration_ch p, Subsingleton.elim _ _,
      fun _ _ _ _ _ _ _ => ⟨fibration_ch_true r, fun _ _ _ _ _ _ _ m _ _ _ _ =>
        ⟨fibration_ch_true m, isEquivalence_ch m⟩⟩⟩⟩

/-- Non-instance: in `Ch false` the identity of the identity span `o₀ ← o₀ → o₀` is not a cartesian
functor between two-sided fibrations, the span not being a two-sided fibration.
Catalogue: ht-def-cartesian-functor-between-two-sided-fibrations. -/
theorem not_isTwoSidedCartesianFunctor_ch {c : BinaryFan (o₀ : Ch false) o₀} (hc : IsLimit c) :
    ¬ IsTwoSidedCartesianFunctor hc (𝟙 o₀) (𝟙 o₀) (𝟙 o₀) (𝟙 o₀) (𝟙 o₀) :=
  fun h => not_isTwoSidedFibration_ch hc h.1

end TwoSided

end CorrespondenceDualitySanity

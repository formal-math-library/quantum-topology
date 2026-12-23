import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Category

universe u

section

open CategoryTheory Limits Simplicial Opposite SimplexCategory

noncomputable section

namespace SSet.NonSymmetricCategorySanity

open CategoricalPattern

variable {S : SSet.{u}}

/-- Relative to the identity, every cone is a limit diagram. -/
theorem isJoinRelativeLimit_id {X K : SSet.{u}} (c : leftCone K ⟶ X) :
    IsJoinRelativeLimit (𝟙 X) c :=
  fun _ _ _ σ τ _ h => ⟨τ, h.trans (Category.comp_id σ), Category.comp_id τ⟩

/-- Every edge is coCartesian for an isomorphism. -/
theorem mem_cocartesianEdges_of_isIso {E B : SSet.{u}} (p : E ⟶ B) [IsIso p] (e : E _⦋1⦌) :
    e ∈ cocartesianEdges p := fun _ σ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv p
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- An isomorphism is a coCartesian fibration. -/
theorem isCocartesianFibration_of_isIso {E B : SSet.{u}} (p : E ⟶ B) [IsIso p] :
    IsCocartesianFibration p :=
  ⟨MorphismProperty.rlp_of_isIso _ _, fun x g hg => ⟨(inv p).app _ g, by
    have h := NatTrans.naturality_apply (inv p) (SimplexCategory.δ (1 : Fin 2)).op g
    simp only [SimplicialObject.δ] at hg ⊢
    rw [← h, hg, ← NatTrans.comp_app_apply, IsIso.hom_inv_id, NatTrans.id_app, types_id_apply],
    by rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id, NatTrans.id_app, types_id_apply],
    mem_cocartesianEdges_of_isIso p _⟩⟩

/-- Over the identity, every edge is locally coCartesian. -/
theorem isCocartesianOver_id {n : ℕ} (σ : S _⦋n⦌) (ι : (Δ[n] : SSet.{u}) _⦋1⦌) (e : S _⦋1⦌) :
    IsCocartesianOver (𝟙 S) σ ι e :=
  fun _ _ _ => mem_cocartesianEdges_of_isIso _ _

/-- `S` over itself by the identity, marked by the marked edges of `P`. -/
def selfMarked (P : CategoricalPattern S) : MarkedOver S Unit :=
  ⟨S, 𝟙 S, fun _ => P.markedEdges, fun _ => P.degenerate_subset_markedEdges⟩

instance (P : CategoricalPattern S) : IsIso (selfMarked P).hom := inferInstanceAs (IsIso (𝟙 S))

/-- `S` over itself, marked by `P`, is `P`-fibered. -/
theorem isFibered_selfMarked (P : CategoricalPattern S) : P.IsFibered (selfMarked P) where
  innerFibration := MorphismProperty.rlp_of_isIso _ _
  cocartesianFibration _ _ := isCocartesianFibration_of_isIso _
  marked_iff _ := ⟨fun h => ⟨h, isCocartesianOver_id _ _ _⟩, fun h => h.1⟩
  marked_triangle _ _ _ _ := isCocartesianOver_id _ _ _
  extend_section α s₀ hs₀ := by
    refine ⟨pullback.lift (P.diagram α : _ ⟶ (selfMarked P).obj) (𝟙 _)
      (Category.comp_id _), ⟨pullback.lift_snd _ _ _, fun _ =>
        mem_cocartesianEdges_of_isIso _ _⟩, ?_⟩
    erw [pullback.lift_fst]
    have h : pullback.fst (selfMarked P).hom (leftConeIncl.app _ ≫ P.diagram α) =
        pullback.snd _ _ ≫ leftConeIncl.app _ ≫ P.diagram α :=
      (Category.comp_id _).symm.trans pullback.condition
    have h' : leftConeIncl.app _ ≫ P.diagram α =
        s₀ ≫ pullback.snd _ _ ≫ leftConeIncl.app _ ≫ P.diagram α := by
      rw [← Category.assoc, hs₀.1, Category.id_comp]
    exact h'.trans (congrArg (s₀ ≫ ·) h).symm
  isLimit _ _ _ := isJoinRelativeLimit_id _

/-- The fibrant object `selfMarked P`. -/
def selfFibrant (P : CategoricalPattern S) : P.Fibrant :=
  ⟨⟨selfMarked P, fun _ he => he⟩, isFibered_selfMarked P⟩

/-- The constant vertex of `P.infinityCategory` at a fibrant object. -/
def constVertex {P : CategoricalPattern S} (X : P.Fibrant) : P.infinityCategory _⦋0⦌ where
  obj _ := X
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} X
  map_id _ := by
    ext n x
    apply MarkedOver.Hom.ext
    ext
    rfl
  map_comp _ _ _ := by
    ext n x
    apply MarkedOver.Hom.ext
    ext
    rfl

/-- The constant vertex of `Monlax∞` at an object. -/
def constVertexLax (X : LaxMonoidal.{u}) : laxMonoidalInfinityCategories.{u} _⦋0⦌ where
  obj _ := X
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} X
  map_id _ := by
    ext n x
    apply MarkedOver.Hom.ext
    ext
    rfl
  map_comp _ _ _ := by
    ext n x
    apply MarkedOver.Hom.ext
    ext
    rfl

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

open CartesianMonoidalCategory MonoidalClosed in
/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

open CartesianMonoidalCategory MonoidalClosed in
/-- The functor underlying `vertexOfHom F` is `F`. -/
theorem toHom_vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom,
    ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- No inert `[0] → [1]` in `Δᵒᵖ`, so the Segal cone at `[0]` is on the empty diagram. -/
instance isEmpty_segalUnder_zero : IsEmpty (SegalUnder 0) := ⟨fun x => by
  obtain ⟨c, hc⟩ := x.obj.hom.property
  let j : Fin (x.obj.right.obj.obj.unop.len + 1) := ⟨1, by rw [x.property]; omega⟩
  have h1 := hc j
  have h2 := (x.obj.hom.hom.unop.toOrderHom j).isLt
  simp only [j] at h1 h2
  omega⟩

/-- `G_{[n]/}` is nonempty (the inert `[n] → [0]`). -/
theorem nonempty_elementaryUnder (n : ℕ) : Nonempty (ElementaryUnder n) :=
  ⟨StructuredArrow.mk (Y := (⟨⟨op ⦋0⦌⟩, by simp⟩ : ElementaryOp))
    ⟨(SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op, ⟨0, fun j => by fin_cases j; rfl⟩⟩⟩

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- The empty simplicial set over `S`. -/
def emptyMarked (S : SSet.{u}) : MarkedOver S Unit :=
  ⟨emptySSet, { app _ := TypeCat.ofHom PEmpty.elim, naturality _ _ _ := by ext x; exact x.elim },
    fun _ => Set.univ, fun _ => Set.subset_univ _⟩

/-- A map out of a simplicial set without vertices is an inner fibration. -/
theorem innerFibrations_of_isEmpty {E B : SSet.{u}} (p : E ⟶ B) (h : IsEmpty (E _⦋0⦌)) :
    innerFibrations p := by
  intro _ _ _ hi
  obtain ⟨i, -, -⟩ := hi
  exact ⟨fun {t _} _ => (h.false (t.app _ (horn.const _ i 0 (op ⦋0⦌)))).elim⟩

/-- If every cone base of `P` has a vertex, the empty object is `P`-fibered (every
section condition is vacuous). -/
theorem isFibered_emptyMarked (P : CategoricalPattern S)
    (hP : ∀ α, Nonempty ((P.diagramBase α) _⦋0⦌)) : P.IsFibered (emptyMarked S) := by
  have hE (g : Δ[1] ⟶ S) : IsEmpty ((pullback (emptyMarked S).hom g) _⦋0⦌) :=
    ⟨fun x => ((pullback.fst (emptyMarked S).hom g).app _ x).elim⟩
  exact
    { innerFibration := innerFibrations_of_isEmpty _ ⟨fun x => x.elim⟩
      cocartesianFibration := fun f _ =>
        ⟨innerFibrations_of_isEmpty _ (hE _), fun x => ((hE _).false x).elim⟩
      marked_iff := fun e => e.elim
      marked_triangle := fun e => e.elim
      extend_section := fun α s₀ _ =>
        (hP α).elim fun v => ((s₀ ≫ pullback.fst _ _).app _ v).elim
      isLimit := fun _ s _ =>
        ((s ≫ pullback.fst _ _).app _ (yonedaEquiv (leftConePoint.app _))).elim }

/-- The empty object is `O_ns^gen`- and `D`-fibered (`G_{[n]/}` is never empty). -/
theorem isFibered_emptyMarked_elementary {M : Set (deltaOpNerve.{u} _⦋1⦌)}
    (hM : deltaOpNerve.{u}.degenerate 1 ⊆ M) :
    (ofNerveCones M hM ElementaryUnder elementaryCone).IsFibered (emptyMarked _) :=
  isFibered_emptyMarked _ fun α =>
    ⟨ULift.up (ComposableArrows.mk₀ (nonempty_elementaryUnder α.1).some)⟩

/-- An object fibered over a pattern with the Segal cones has a vertex: the Segal cone at
`[0]` has empty base, so `extend_section` gives a section over its cone point. -/
theorem nonempty_of_isFibered_segal {M : Set (deltaOpNerve.{u} _⦋1⦌)}
    (hM : deltaOpNerve.{u}.degenerate 1 ⊆ M) {X : MarkedOver deltaOpNerve.{u} Unit}
    (h : (ofNerveCones M hM SegalUnder segalCone).IsFibered X) : Nonempty (X.obj _⦋0⦌) := by
  let NJ : SSet.{u} := uliftFunctor.obj (nerve (SegalUnder 0))
  have hNJ (n : SimplexCategoryᵒᵖ) : IsEmpty (NJ.obj n) :=
    ⟨fun x => isEmptyElim (x.down.obj 0)⟩
  let y : deltaOpNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ ((segalCone 0).obj .star))
  let d : leftCone NJ ⟶ deltaOpNerve.{u} := const y
  have hd : IsNerveCone.{u} (segalCone 0) d := by
    refine ⟨by ext n x; exact (hNJ n).elim x, ?_, fun x => isEmptyElim x⟩
    change deltaOpNerve.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i; fin_cases i; rfl]
    simp only [op_id, Functor.map_id_apply]
  have hedge (e : (leftCone NJ) _⦋1⦌) : d.app _ e ∈ M := hM (degenerate_app_apply
    (Set.eq_univ_iff_forall.1 ((Δ[0] : SSet.{u}).degenerate_eq_univ_of_hasDimensionLT (0 + 1) 1)
      ((stdSimplex.isTerminalObj₀.from _).app _ e)) (const y : Δ[0] ⟶ deltaOpNerve.{u}))
  let α : (ofNerveCones M hM SegalUnder segalCone).Index := ⟨0, d, hd, hedge⟩
  let s₀ : NJ ⟶ pullback X.hom (leftConeIncl.app NJ ≫ d) :=
    { app n := TypeCat.ofHom fun x => (hNJ n).elim x
      naturality n _ _ := ConcreteCategory.hom_ext _ _ fun x => (hNJ n).elim x }
  obtain ⟨s, -, -⟩ := h.extend_section α s₀
    ⟨by ext n x; exact (hNJ n).elim x, fun e => (hNJ _).elim e⟩
  exact ⟨(s ≫ pullback.fst _ _).app _ (yonedaEquiv (leftConePoint.app _))⟩

/-- Every vertex of the ∞-category of `(Set⁺_Δ)_P` is a `P`-fibered object. Catches a nerve of
all of `(Set⁺_Δ)_P` (the fibrancy condition dropped).
Catalogue: ht-def-the-category-opd-ns-of-non-symmetric-operads. -/
theorem isFibered_of_vertex (P : CategoricalPattern S) (x : P.infinityCategory _⦋0⦌) :
    P.IsFibered (x.obj ⟨⟨0⟩⟩).obj.obj :=
  (x.obj ⟨⟨0⟩⟩).property

/-- Every `P`-fibered object is a vertex of the ∞-category of `(Set⁺_Δ)_P`. Catches a fibrancy
condition stronger than `P`-fibered (objects lost).
Catalogue: ht-def-the-category-opd-ns-of-non-symmetric-operads. -/
theorem exists_vertex_of_isFibered (P : CategoricalPattern S) (X : P.MarkedOver)
    (h : P.IsFibered X.obj) : ∃ x : P.infinityCategory _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj = X :=
  ⟨constVertex ⟨X, h⟩, rfl⟩

/-- The marked edges of every object of `Opd^ns∞` lie over inert edges (or identities). Catches
`Opd^ns∞` built on a pattern marking all edges (`M` or `D`: monoidal, not operads).
Catalogue: ht-def-the-category-opd-ns-of-non-symmetric-operads. -/
theorem nonSymmetricOperads_marked (x : nonSymmetricOperads.{u} _⦋0⦌)
    (e : (x.obj ⟨⟨0⟩⟩).obj.obj.obj _⦋1⦌) (he : e ∈ (x.obj ⟨⟨0⟩⟩).obj.obj.marked ()) :
    IsInertDeltaOpEdge ((x.obj ⟨⟨0⟩⟩).obj.obj.hom.app _ e) ∨
      (x.obj ⟨⟨0⟩⟩).obj.obj.hom.app _ e ∈ deltaOpNerve.{u}.degenerate 1 :=
  (x.obj ⟨⟨0⟩⟩).obj.property e he

/-- The associative operad (`N(Δᵒᵖ)` over itself, inert edges marked) is an object of `Opd^ns∞`.
Catches `Opd^ns∞` on a pattern other than `O_ns` (the inert marking is not fibrant there).
Catalogue: ht-def-the-category-opd-ns-of-non-symmetric-operads. -/
theorem associativeOperad_mem_nonSymmetricOperads :
    ∃ x : nonSymmetricOperads.{u} _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj.obj = selfMarked nonSymmetricOperad :=
  ⟨constVertex (selfFibrant _), rfl⟩

/-- Every object of `Opd^ns∞` has a vertex: `extend_section` at the Segal cone over `[0]`, whose
base `K_{[0]}` is empty. Catches `Opd^ns∞` built on `O_ns^gen` (cones on `G_{[n]/}`, never empty:
the empty object is `O_ns^gen`-fibered).
Catalogue: ht-def-the-category-opd-ns-of-non-symmetric-operads. -/
theorem nonempty_of_mem_nonSymmetricOperads (x : nonSymmetricOperads.{u} _⦋0⦌) :
    Nonempty ((x.obj ⟨⟨0⟩⟩).obj.obj.obj _⦋0⦌) :=
  nonempty_of_isFibered_segal _ (x.obj ⟨⟨0⟩⟩).property

/-- The marked edges of every object of `Opd^{ns,gen}∞` lie over inert edges (or identities).
Catches `Opd^{ns,gen}∞` built on a pattern marking all edges (`D`, `M`).
Catalogue: ht-def-the-category-opd-ns-gen-of-generalized-non-symmetric-operads. -/
theorem generalizedNonSymmetricOperads_marked (x : generalizedNonSymmetricOperads.{u} _⦋0⦌)
    (e : (x.obj ⟨⟨0⟩⟩).obj.obj.obj _⦋1⦌) (he : e ∈ (x.obj ⟨⟨0⟩⟩).obj.obj.marked ()) :
    IsInertDeltaOpEdge ((x.obj ⟨⟨0⟩⟩).obj.obj.hom.app _ e) ∨
      (x.obj ⟨⟨0⟩⟩).obj.obj.hom.app _ e ∈ deltaOpNerve.{u}.degenerate 1 :=
  (x.obj ⟨⟨0⟩⟩).obj.property e he

/-- `N(Δᵒᵖ)` over itself, inert edges marked, is an object of `Opd^{ns,gen}∞`. Catches a pattern
other than `O_ns^gen`.
Catalogue: ht-def-the-category-opd-ns-gen-of-generalized-non-symmetric-operads. -/
theorem associativeOperad_mem_generalized : ∃ x : generalizedNonSymmetricOperads.{u} _⦋0⦌,
    (x.obj ⟨⟨0⟩⟩).obj.obj = selfMarked generalizedOperad :=
  ⟨constVertex (selfFibrant _), rfl⟩

/-- The empty object is an object of `Opd^{ns,gen}∞` (`G_{[n]/}` is nonempty, so the section
conditions are vacuous). Catches `Opd^{ns,gen}∞` built on `O_ns` (the Segal cone at `[0]` forces
a vertex).
Catalogue: ht-def-the-category-opd-ns-gen-of-generalized-non-symmetric-operads. -/
theorem empty_mem_generalizedNonSymmetricOperads :
    ∃ x : generalizedNonSymmetricOperads.{u} _⦋0⦌, IsEmpty ((x.obj ⟨⟨0⟩⟩).obj.obj.obj _⦋0⦌) :=
  ⟨constVertex ⟨⟨emptyMarked _, fun e => e.elim⟩, isFibered_emptyMarked_elementary _⟩,
    ⟨fun x => x.elim⟩⟩

/-- Every object of `Mon∞` is locally coCartesian over every edge of `Δᵒᵖ` (not only the inert
ones): a monoidal ∞-category. Catches `Mon∞` built on `O_ns` (coCartesian only over inert edges:
operads, not monoidal ∞-categories).
Catalogue: ht-def-the-category-mon-of-monoidal-categories. -/
theorem monoidalInfinityCategories_cocartesian (x : monoidalInfinityCategories.{u} _⦋0⦌)
    (f : deltaOpNerve.{u} _⦋1⦌) :
    IsCocartesianFibration (pullback.snd (x.obj ⟨⟨0⟩⟩).obj.obj.hom (yonedaEquiv.symm f)) :=
  (x.obj ⟨⟨0⟩⟩).property.cocartesianFibration f (Set.mem_univ f)

/-- `N(Δᵒᵖ)` over itself with every edge marked (the trivial monoidal ∞-category) is an object of
`Mon∞`. Catches a pattern other than `M`.
Catalogue: ht-def-the-category-mon-of-monoidal-categories. -/
theorem trivial_mem_monoidalInfinityCategories : ∃ x : monoidalInfinityCategories.{u} _⦋0⦌,
    (x.obj ⟨⟨0⟩⟩).obj.obj = selfMarked monoidal :=
  ⟨constVertex (selfFibrant _), rfl⟩

/-- Every object of `Mon∞` has a vertex (the Segal cone over `[0]`). Catches `Mon∞` built on `D`
(the empty object is `D`-fibered).
Catalogue: ht-def-the-category-mon-of-monoidal-categories. -/
theorem nonempty_of_mem_monoidalInfinityCategories (x : monoidalInfinityCategories.{u} _⦋0⦌) :
    Nonempty ((x.obj ⟨⟨0⟩⟩).obj.obj.obj _⦋0⦌) :=
  nonempty_of_isFibered_segal _ (x.obj ⟨⟨0⟩⟩).property

/-- Every object of `Dbl∞` is locally coCartesian over every edge of `Δᵒᵖ`. Catches `Dbl∞` built on
`O_ns^gen` (coCartesian only over inert edges: generalized operads, not double ∞-categories).
Catalogue: ht-def-the-category-dbl-of-double-categories. -/
theorem doubleInfinityCategories_cocartesian (x : doubleInfinityCategories.{u} _⦋0⦌)
    (f : deltaOpNerve.{u} _⦋1⦌) :
    IsCocartesianFibration (pullback.snd (x.obj ⟨⟨0⟩⟩).obj.obj.hom (yonedaEquiv.symm f)) :=
  (x.obj ⟨⟨0⟩⟩).property.cocartesianFibration f (Set.mem_univ f)

/-- `N(Δᵒᵖ)` over itself with every edge marked is an object of `Dbl∞`. Catches a pattern other
than `D`.
Catalogue: ht-def-the-category-dbl-of-double-categories. -/
theorem trivial_mem_doubleInfinityCategories : ∃ x : doubleInfinityCategories.{u} _⦋0⦌,
    (x.obj ⟨⟨0⟩⟩).obj.obj = selfMarked double :=
  ⟨constVertex (selfFibrant _), rfl⟩

/-- The empty object is an object of `Dbl∞`. Catches `Dbl∞` built on `M` (the Segal cone at `[0]`
forces a vertex).
Catalogue: ht-def-the-category-dbl-of-double-categories. -/
theorem empty_mem_doubleInfinityCategories :
    ∃ x : doubleInfinityCategories.{u} _⦋0⦌, IsEmpty ((x.obj ⟨⟨0⟩⟩).obj.obj.obj _⦋0⦌) :=
  ⟨constVertex ⟨⟨emptyMarked _, fun e => e.elim⟩, isFibered_emptyMarked_elementary _⟩,
    ⟨fun x => x.elim⟩⟩

/-- Every object of `Monlax∞` is a coCartesian fibration over `Δᵒᵖ`. Catches `Monlax∞` as all of
`Opd^ns∞` (the coCartesian-fibration condition dropped).
Catalogue: ht-def-morphisms-of-mon-the-category-monlax-of-lax-monoidal-functor. -/
theorem laxMonoidal_isCocartesianFibration (x : laxMonoidalInfinityCategories.{u} _⦋0⦌) :
    IsCocartesianFibration (x.obj ⟨⟨0⟩⟩).obj.obj.obj.hom :=
  (x.obj ⟨⟨0⟩⟩).property

/-- Every object of `Monlax∞` carries the operad marking (inert edges), not all coCartesian edges:
its edges are lax, not strong, monoidal functors. Catches `Monlax∞` on `M`-fibered objects (all
coCartesian edges marked: the edges would be strong monoidal functors, i.e. `Mon∞`).
Catalogue: ht-def-morphisms-of-mon-the-category-monlax-of-lax-monoidal-functor. -/
theorem laxMonoidal_marked (x : laxMonoidalInfinityCategories.{u} _⦋0⦌)
    (e : (x.obj ⟨⟨0⟩⟩).obj.obj.obj.obj _⦋1⦌) (he : e ∈ (x.obj ⟨⟨0⟩⟩).obj.obj.obj.marked ()) :
    IsInertDeltaOpEdge ((x.obj ⟨⟨0⟩⟩).obj.obj.obj.hom.app _ e) ∨
      (x.obj ⟨⟨0⟩⟩).obj.obj.obj.hom.app _ e ∈ deltaOpNerve.{u}.degenerate 1 :=
  (x.obj ⟨⟨0⟩⟩).obj.obj.property e he

/-- The associative operad `N(Δᵒᵖ) → N(Δᵒᵖ)` is a monoidal ∞-category: an object of `Monlax∞`.
Catches `Monlax∞` over a pattern other than `O_ns`.
Catalogue: ht-def-morphisms-of-mon-the-category-monlax-of-lax-monoidal-functor. -/
theorem associativeOperad_mem_laxMonoidal : ∃ x : laxMonoidalInfinityCategories.{u} _⦋0⦌,
    (x.obj ⟨⟨0⟩⟩).obj.obj.obj = selfMarked nonSymmetricOperad :=
  ⟨constVertexLax ⟨selfFibrant _, isCocartesianFibration_of_isIso (selfMarked _).hom⟩, rfl⟩

/-- Every object of `Monlax∞` has a vertex (the Segal cone over `[0]`). Catches `Monlax∞` on
`O_ns^gen`-fibered objects (double ∞-categories with lax functors; the empty one among them).
Catalogue: ht-def-morphisms-of-mon-the-category-monlax-of-lax-monoidal-functor. -/
theorem nonempty_of_mem_laxMonoidalInfinityCategories
    (x : laxMonoidalInfinityCategories.{u} _⦋0⦌) :
    Nonempty ((x.obj ⟨⟨0⟩⟩).obj.obj.obj.obj _⦋0⦌) :=
  nonempty_of_isFibered_segal _ (x.obj ⟨⟨0⟩⟩).obj.property

/-- Every vertex of `Alg_M(N)` carries inert edges of `M` to inert edges of `N`. Catches
`Alg_M(N)` as all of `Fun_{Δᵒᵖ}(M, N)` (inert preservation dropped).
Catalogue: ht-def-algebra-over-an-operad-2. -/
theorem planarOperadAlgebras_vertex {M N : SSet.{u}} (π : M ⟶ deltaOpNerve.{u})
    (ρ : N ⟶ deltaOpNerve.{u}) (v : (relativeFunctorSpace π ρ) _⦋0⦌)
    (hv : v ∈ (planarOperadAlgebras π ρ).obj (op ⦋0⦌)) (e : M _⦋1⦌) (he : IsPlanarInertEdge π e) :
    IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  simp only [planarOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith] at hv
  obtain ⟨A, ⟨B, hB, rfl⟩, hs⟩ := by simpa using hv
  exact hB v hs e he

/-- Conversely, a functor over `Δᵒᵖ` carrying inert edges to inert edges is a vertex of
`Alg_M(N)`. Catches `Alg_M(N)` demanding more (every edge of `M` sent to an inert edge).
Catalogue: ht-def-algebra-over-an-operad-2. -/
theorem mem_planarOperadAlgebras_of_vertex {M N : SSet.{u}} (π : M ⟶ deltaOpNerve.{u})
    (ρ : N ⟶ deltaOpNerve.{u}) (v : (relativeFunctorSpace π ρ) _⦋0⦌)
    (h : ∀ e, IsPlanarInertEdge π e →
      IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e)) :
    v ∈ (planarOperadAlgebras π ρ).obj (op ⦋0⦌) :=
  mem_largestWith_zero h

/-- The identity `M ⟶ M` is an `M`-algebra in `M`. Catches `Alg_M(N)` demanding that every edge
(not only the inert ones) go to an inert edge, which the identity fails on non-inert edges.
Catalogue: ht-def-algebra-over-an-operad-2. -/
theorem id_mem_planarOperadAlgebras {M : SSet.{u}} (π : M ⟶ deltaOpNerve.{u}) :
    vertexOfHom (𝟙 M) (Category.id_comp π) ∈ (planarOperadAlgebras π π).obj (op ⦋0⦌) :=
  mem_largestWith_zero fun e he => by rw [toHom_vertexOfHom]; exact he

section OPD

open MonoidalCategory CartesianMonoidalCategory

variable {P : CategoricalPattern S} {X Y : P.Fibrant}

/-- The simplex of `Map_S(X, Y)` named by a map `X × Δⁿ♭ ⟶ Y` over `S`. -/
def mkSimplex {n : ℕ} (α : Marked.prod X.toMarked (Marked.flat Δ[n]) ⟶ Y.toMarked)
    (h : α.hom ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom) : (markedMapping X Y).toSSet _⦋n⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm α) (stdSimplex.isTerminalObj₀.from _)
    (yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp]
      refine Marked.Hom.ext ?_
      exact (congrArg (fun β : Marked.prod X.toMarked (Marked.flat Δ[n]) ⟶ Y.toMarked =>
        β.hom ≫ Y.obj.obj.hom) (Equiv.apply_symm_apply
          (yonedaEquiv (X := (Marked.map X.toMarked Y.toMarked).toSSet) (n := ⦋n⦌)) α)).trans h)))

/-- The underlying map of `mkSimplex α h` is `α`. -/
theorem ι_mkSimplex {n : ℕ} (α : Marked.prod X.toMarked (Marked.flat Δ[n]) ⟶ Y.toMarked)
    (h : α.hom ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom) :
    (markedMappingι X Y).app _ (mkSimplex α h) = α := by
  refine (yonedaEquiv_comp _ (markedMappingι X Y)).symm.trans ?_
  refine (congrArg yonedaEquiv (pullback.lift_fst _ _ _)).trans ?_
  exact Equiv.apply_symm_apply _ _

/-- A simplex of `Map_S(X, Y)` is determined by its underlying map. -/
theorem markedMapping_ext {n : ℕ} {a b : (markedMapping X Y).toSSet _⦋n⦌}
    (h : (markedMappingι X Y).app _ a = (markedMappingι X Y).app _ b) : a = b := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply yonedaEquiv.injective
    erw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `ι` of a composite is the composite of the underlying maps. -/
theorem ι_markedMappingComp {Z : P.Fibrant} {n : SimplexCategoryᵒᵖ}
    (x : (Marked.prod (markedMapping X Y) (markedMapping Y Z)).toSSet.obj n) :
    (markedMappingι X Z).app _ ((markedMappingComp X Y Z).hom.app _ x) =
      (markedMapComp X.toMarked Y.toMarked Z.toMarked).hom.app _
        ((markedMappingι X Y).app _ x.1, (markedMappingι Y Z).app _ x.2) := by
  rw [← NatTrans.comp_app_apply]
  erw [pullback.lift_fst]
  rfl

/-- The underlying map of the identity vertex is the projection `X × Δ⁰ ⟶ X`. -/
theorem ι_markedMappingId (X : P.Fibrant) :
    ((markedMappingι X X).app _ (markedMappingId X)).hom = fst _ _ :=
  congrArg Marked.Hom.hom (ι_mkSimplex (X := X) (Y := X) ⟨fst _ _, fun _ he => he.1⟩ rfl)

/-- The underlying map `X × Δⁿ ⟶ Y` of a simplex of `Map_S(X, Y)` lies over `S`. -/
theorem markedMapping_hom_comp (X Y : P.Fibrant) {n : SimplexCategoryᵒᵖ}
    (a : (markedMapping X Y).toSSet.obj n) :
    Marked.Hom.hom ((markedMappingι X Y).app n a) ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom := by
  have h := congrArg (fun φ : (markedMapping X Y).toSSet ⟶ _ => Marked.Hom.hom (φ.app n a))
    (pullback.condition (f := ((Marked.mapFunctor.obj (op X.toMarked)).map
      (⟨Y.obj.obj.hom, fun _ _ => trivial⟩ : Y.toMarked ⟶ Marked.sharp S)).hom)
      (g := yonedaEquiv.symm (show (Marked.map X.toMarked (Marked.sharp S)).toSSet _⦋0⦌ from
        ⟨fst _ _ ≫ X.obj.obj.hom, fun _ _ => trivial⟩)))
  exact h.trans rfl

/-- The vertices of `Map_S(X, Y)` are the morphisms `X ⟶ Y` of `(Set⁺_Δ)_P` between fibrant
objects. Catches `Map_S(X, Y)` taken as all of `Map(X, Y)` (maps not over `S`), or a fibre over
another vertex of `Map(X, S♯)`.
Catalogue: ht-con-the-2-categories-opdns-and-opd-ns-gen. -/
theorem markedMapping_vertices (X Y : P.Fibrant) :
    Nonempty ((markedMapping X Y).toSSet _⦋0⦌ ≃ (X ⟶ Y)) := by
  have hsec : fst X.obj.obj.obj Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
    ext : 1
    · simp only [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hsec' {L : SSet.{u}} (g : X.obj.obj.obj ⊗ Δ[0] ⟶ L) :
      fst _ _ ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ g = g := by
    rw [← Category.assoc, hsec, Category.id_comp]
  have hw {K : SSet.{u}} (α : X.obj.obj.obj ⊗ K ⟶ Y.obj.obj.obj)
      (hα : α ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom) (t : X.obj.obj.obj ⟶ K) :
      (lift (𝟙 _) t ≫ α) ≫ Y.obj.obj.hom = X.obj.obj.hom := by
    rw [Category.assoc, hα, lift_fst_assoc, Category.id_comp]
  refine ⟨
    { toFun := fun v => ⟨⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
          ((markedMappingι X Y).app _ v).hom, hw _ (markedMapping_hom_comp X Y v) _,
          fun _ e he => ((markedMappingι X Y).app _ v).map_marked (e, _) ⟨he,
            Set.eq_univ_iff_forall.1
              ((Δ[0] : SSet.{u}).degenerate_eq_univ_of_hasDimensionLT (0 + 1) 1) _⟩⟩⟩
      invFun := fun f =>
        mkSimplex ⟨fst _ _ ≫ f.hom.hom.hom, fun e he => f.hom.hom.map_mem () _ he.1⟩
        ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) f.hom.hom.w))
      left_inv := fun v => markedMapping_ext ((ι_mkSimplex _ _).trans
        (Marked.Hom.ext (hsec' _)))
      right_inv := fun f => by
        ext : 3
        refine MarkedOver.Hom.ext ?_
        have e1 := ι_mkSimplex (X := X) (Y := Y) (n := 0)
          ⟨fst _ _ ≫ f.hom.hom.hom, fun e he => f.hom.hom.map_mem () _ he.1⟩
          ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) f.hom.hom.w))
        exact (congrArg (fun β => lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ Marked.Hom.hom β)
          e1).trans ((lift_fst_assoc (𝟙 _) _ f.hom.hom.hom).trans (Category.id_comp _)) }⟩

/-- Every edge of the simplicial hom `X ⟶[SSet] Y` of `(Set⁺_Δ)_P` (a map `Δ¹♯ × X ⟶ Y` over `S`)
is a marked edge of `Map_S(X, Y)`: natural equivalences are marked. Catches a hom marking
reduced to the degenerate edges.
Catalogue: ht-con-the-2-categories-opdns-and-opd-ns-gen. -/
theorem exists_marked_of_sHom (φ : (X ⟶[SSet] Y) _⦋1⦌) :
    ∃ α ∈ (markedMapping X Y).marked,
      ((markedMappingι X Y).app _ α).hom = (β_ _ _).hom ≫ φ.hom := by
  let a : Marked.prod X.toMarked (Marked.flat Δ[1]) ⟶ Y.toMarked :=
    ⟨(β_ _ _).hom ≫ φ.hom, fun e he => φ.map_mem () _ he.1⟩
  have key {K : SSet.{u}} (ψ : K ⊗ X.obj.obj.obj ⟶ Y.obj.obj.obj)
      (hψ : ψ ≫ Y.obj.obj.hom = snd _ _ ≫ X.obj.obj.hom) :
      ((β_ X.obj.obj.obj K).hom ≫ ψ) ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom := by
    rw [Category.assoc, hψ, braiding_hom_snd_assoc]
  have ha : a.hom ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom := key _ φ.w
  refine ⟨mkSimplex a ha, ?_, congrArg Marked.Hom.hom (ι_mkSimplex a ha)⟩
  exact (congrArg (· ∈ (Marked.map X.toMarked Y.toMarked).marked) (ι_mkSimplex a ha)).mpr
    fun e he => φ.map_mem () _ he

/-- Conversely, every marked edge of `Map_S(X, Y)` is an edge of the simplicial hom `X ⟶[SSet] Y`
(a map `Δ¹♯ × X ⟶ Y` over `S`): the marked edges are exactly the natural equivalences. Catches a
hom marking enlarged to every edge.
Catalogue: ht-con-the-2-categories-opdns-and-opd-ns-gen. -/
theorem exists_sHom_of_marked (α : (markedMapping X Y).toSSet _⦋1⦌)
    (hα : α ∈ (markedMapping X Y).marked) :
    ∃ φ : (X ⟶[SSet] Y) _⦋1⦌, ((markedMappingι X Y).app _ α).hom = (β_ _ _).hom ≫ φ.hom := by
  have key {K : SSet.{u}} (ψ : X.obj.obj.obj ⊗ K ⟶ Y.obj.obj.obj)
      (hψ : ψ ≫ Y.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom) :
      ((β_ K X.obj.obj.obj).hom ≫ ψ) ≫ Y.obj.obj.hom = snd _ _ ≫ X.obj.obj.hom := by
    rw [Category.assoc, hψ, braiding_hom_fst_assoc]
  have key' {K : SSet.{u}} (ψ : X.obj.obj.obj ⊗ K ⟶ Y.obj.obj.obj) :
      ψ = (β_ X.obj.obj.obj K).hom ≫ (β_ K X.obj.obj.obj).hom ≫ ψ := by
    rw [SymmetricCategory.symmetry_assoc]
  exact ⟨⟨(β_ _ _).hom ≫ ((markedMappingι X Y).app _ α).hom,
    key _ (markedMapping_hom_comp X Y α), fun _ e he => hα (e.2, e.1) he⟩, key' _⟩

/-- Associativity of the composition of `Map_S`, elementwise (no monoidal structure on `Marked`
is needed). Catches a composition that is not through the diagonal of `Δⁿ` in both factors.
Catalogue: ht-con-the-2-categories-opdns-and-opd-ns-gen. -/
theorem markedMappingComp_assoc {Z W : P.Fibrant} {n : SimplexCategoryᵒᵖ}
    (a : (markedMapping X Y).toSSet.obj n) (b : (markedMapping Y Z).toSSet.obj n)
    (c : (markedMapping Z W).toSSet.obj n) :
    (markedMappingComp X Z W).hom.app n ((markedMappingComp X Y Z).hom.app n (a, b), c) =
      (markedMappingComp X Y W).hom.app n (a, (markedMappingComp Y Z W).hom.app n (b, c)) := by
  apply markedMapping_ext
  refine (ι_markedMappingComp (X := X) (Y := Z) (Z := W)
    ((markedMappingComp X Y Z).hom.app n (a, b), c)).trans ?_
  refine Eq.trans ?_ (ι_markedMappingComp (X := X) (Y := Y) (Z := W)
    (a, (markedMappingComp Y Z W).hom.app n (b, c))).symm
  have h1 := ι_markedMappingComp (X := X) (Y := Y) (Z := Z) (n := n) (a, b)
  have h2 := ι_markedMappingComp (X := Y) (Y := Z) (Z := W) (n := n) (b, c)
  apply Marked.Hom.ext
  change lift (Marked.Hom.hom ((markedMappingι X Z).app _ _)) (snd _ _) ≫ _ =
    lift _ (snd _ _) ≫ Marked.Hom.hom ((markedMappingι Y W).app _ _)
  erw [h1, h2]
  have key {K : SSet.{u}} (α : X.obj.obj.obj ⊗ K ⟶ Y.obj.obj.obj)
      (β : Y.obj.obj.obj ⊗ K ⟶ Z.obj.obj.obj) (γ : Z.obj.obj.obj ⊗ K ⟶ W.obj.obj.obj) :
      lift (lift α (snd _ _) ≫ β) (snd _ _) ≫ γ = lift α (snd _ _) ≫ lift β (snd _ _) ≫ γ := by
    rw [← Category.assoc]
    congr 1
  exact key _ _ _

/-- Left unit law: composing with the identity vertex of `Map_S(X, X)` fixes every vertex of
`Map_S(X, Y)`. Catches a composition that does not go through the diagonal of `Δⁿ`, or an
identity vertex other than the projection.
Catalogue: ht-con-the-2-categories-opdns-and-opd-ns-gen. -/
theorem markedMappingComp_id_left (v : (markedMapping X Y).toSSet _⦋0⦌) :
    (markedMappingComp X X Y).hom.app _ (markedMappingId X, v) = v :=
  markedMapping_ext (by
    have key {K L : SSet.{u}} (α : X.obj.obj.obj ⊗ K ⟶ L) : lift (fst _ _) (snd _ _) ≫ α = α := by
      rw [lift_fst_snd, Category.id_comp]
    refine (ι_markedMappingComp (markedMappingId X, v)).trans (Marked.Hom.ext ?_)
    exact (congrArg (fun t => lift t (snd _ _) ≫ ((markedMappingι X Y).app _ v).hom)
      (ι_markedMappingId X)).trans (key _))

/-- Right unit law: composing with the identity vertex of `Map_S(Y, Y)` fixes every vertex of
`Map_S(X, Y)`.
Catalogue: ht-con-the-2-categories-opdns-and-opd-ns-gen. -/
theorem markedMappingComp_id_right (v : (markedMapping X Y).toSSet _⦋0⦌) :
    (markedMappingComp X Y Y).hom.app _ (v, markedMappingId Y) = v :=
  markedMapping_ext (by
    refine (ι_markedMappingComp (v, markedMappingId Y)).trans (Marked.Hom.ext ?_)
    exact (congrArg (fun t => lift ((markedMappingι X Y).app _ v).hom (snd _ _) ≫ t)
      (ι_markedMappingId Y)).trans (lift_fst _ _))

end OPD

/-- The counit of `γ! ⊣ γ*` at `M` is `τ_M : M_triv ⟶ M`. Catches the adjunction along another
map to `N(Δᵒᵖ)` (e.g. `N(G)`, restricting straight to the elementary objects).
Catalogue: ht-con-the-adjunction-between-fun-g-cat-and-opd-ns-gen. -/
theorem gammaAdjunction_counit (Y : MarkedOver deltaOpNerve.{u} Unit) :
    (gammaAdjunction.counit.app Y).hom = trivialGeneralizedOperadι Y.hom :=
  Category.id_comp _

/-- `γ!γ*M` is `M_triv` over `Δᵒᵖ`, through `M_triv ⟶ M ⟶ Δᵒᵖ`. Catches `γ!` that does not
postcompose with `Δᵒᵖ_int ⟶ Δᵒᵖ`, or `γ*` that is not the base change.
Catalogue: ht-con-the-adjunction-between-fun-g-cat-and-opd-ns-gen. -/
theorem postcomp_baseChange_hom (Y : MarkedOver deltaOpNerve.{u} Unit) :
    ((MarkedOver.postcomp inertDeltaOpInclusion).obj
      ((MarkedOver.baseChange inertDeltaOpInclusion).obj Y)).hom =
      trivialGeneralizedOperadι Y.hom ≫ Y.hom :=
  pullback.condition.symm

/-- `M`-category objects are right Kan extended from `M_glob` (not from `M_{[1]}`). Catches the
category condition confused with the monoid condition.
Catalogue: ht-def-internal-category-object. -/
theorem isCategoryObject_iff {M V : SSet.{u}} (π : M ⟶ deltaOpNerve.{u}) (F : M ⟶ V) :
    IsCategoryObject π F ↔
      IsRestrictionRightKanExtension (elementaryPartι π) (trivialGeneralizedOperadι π ≫ F) :=
  Iff.rfl

/-- A vertex of `Cat_M(V)` is an `M`-category object. Catches `Cat_M(V)` spanned by another
condition (all of `Fun(M, V)`, or the monoid objects).
Catalogue: ht-def-internal-category-object. -/
theorem isCategoryObject_of_mem {M V : SSet.{u}} (π : M ⟶ deltaOpNerve.{u})
    (x : ((ihom M).obj V) _⦋0⦌) (hx : x ∈ (categoryObjects π V).obj (op ⦋0⦌)) :
    IsCategoryObject π (homOfVertex x) := by
  simpa using hx (𝟙 _)

/-- `M`-monoid objects are right Kan extended from `M_{[1]}` (not from `M_glob`). Catches the
monoid condition confused with the category condition.
Catalogue: ht-def-m-monoid-object. -/
theorem isOperadicMonoidObject_iff {M V : SSet.{u}} (π : M ⟶ deltaOpNerve.{u}) (F : M ⟶ V) :
    IsOperadicMonoidObject π F ↔
      IsRestrictionRightKanExtension (oneFibreι π) (trivialGeneralizedOperadι π ≫ F) :=
  Iff.rfl

/-- A vertex of `Mon_M(V)` is an `M`-monoid object. Catches `Mon_M(V)` spanned by another
condition (all of `Fun(M, V)`, or the category objects).
Catalogue: ht-def-m-monoid-object. -/
theorem isOperadicMonoidObject_of_mem {M V : SSet.{u}} (π : M ⟶ deltaOpNerve.{u})
    (x : ((ihom M).obj V) _⦋0⦌) (hx : x ∈ (operadicMonoidObjects π V).obj (op ⦋0⦌)) :
    IsOperadicMonoidObject π (homOfVertex x) := by
  simpa using hx (𝟙 _)

section Terminal

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory

/-- A pullback of terminal objects over a terminal object is terminal. -/
def isTerminalPullback {A B T : SSet.{u}} (f : A ⟶ T) (g : B ⟶ T) (hA : IsTerminal A)
    (hB : IsTerminal B) (hT : IsTerminal T) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Z => pullback.lift (hA.from Z) (hB.from Z) (hT.hom_ext _ _))
    fun _ _ => pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A product of terminal objects is terminal. -/
def isTerminalTensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Z => lift (hA.from Z) (hB.from Z))
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- An exponential into a terminal object is terminal. -/
def isTerminalIhom (A : SSet.{u}) {E : SSet.{u}} (hE : IsTerminal E) :
    IsTerminal ((ihom A).obj E) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hE.from _)) fun _ m => by
    rw [← curry_uncurry m]; exact congrArg curry (hE.hom_ext _ _)

/-- Into a terminal simplicial set every map has the universal property of a right Kan
extension (the comma and its mapping spaces are terminal). -/
theorem isRightKanExtension_of_isTerminal {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E)
    (Ψ : C ⟶ E) (ε : Δ[1] ⊗ D ⟶ E) (hE : IsTerminal E) : IsUniversalCounit F Φ Ψ ε := by
  have hH (A : SSet.{u}) : IsTerminal (sHom A E) := isTerminalIhom A hE
  have hC : IsTerminal (comma (eHomWhiskerRight SSet F E)
      (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E)) :=
    isTerminalPullback _ _ (isTerminalIhom _ (hH _))
      (isTerminalTensor (hH _) stdSimplex.isTerminalObj₀)
      (isTerminalTensor (isTerminalIhom _ (hH _)) (isTerminalIhom _ (hH _)))
  refine ⟨yonedaEquiv (hC.from _), (isTerminalIhom _ (hH _)).hom_ext _ _, (hH _).hom_ext _ _,
    fun w => ?_⟩
  have hS : IsTerminal (homSpace _ w (yonedaEquiv (hC.from _))) :=
    isTerminalPullback _ _ (isTerminalIhom _ hC) stdSimplex.isTerminalObj₀
      (isTerminalTensor hC hC)
  have : IsIso (toUnit (homSpace _ w (yonedaEquiv (hC.from _)))) :=
    ⟨⟨hS.from _, hS.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

end Terminal

/-- Degenerate case: every `F : M ⟶ Δ⁰` is an `M`-category object (`Δ⁰` is terminal, so the
comma and all its mapping spaces are contractible). Catches a category condition that fails at
the terminal target (e.g. a left/right confusion that asks for an initial vertex of `Φ ↓ F^*`
with a nonempty obstruction, or an always-false condition).
Catalogue: ht-def-internal-category-object. -/
theorem isCategoryObject_stdSimplex_zero {M : SSet.{u}} (π : M ⟶ deltaOpNerve.{u})
    (F : M ⟶ Δ[0]) : IsCategoryObject π F :=
  isRightKanExtension_of_isTerminal _ _ _ _ stdSimplex.isTerminalObj₀

/-- Degenerate case: every `F : M ⟶ Δ⁰` is an `M`-monoid object.
Catalogue: ht-def-m-monoid-object. -/
theorem isOperadicMonoidObject_stdSimplex_zero {M : SSet.{u}} (π : M ⟶ deltaOpNerve.{u})
    (F : M ⟶ Δ[0]) : IsOperadicMonoidObject π F :=
  isRightKanExtension_of_isTerminal _ _ _ _ stdSimplex.isTerminalObj₀

section Vertex

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory

/-- The discrete simplicial set on two vertices. -/
def twoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- A map into `twoPoints` is constant along faces and degeneracies. -/
theorem twoPoints_app_map {K : SSet.{0}} (g : K ⟶ twoPoints) {n m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) (x : K.obj n) : g.app m (K.map θ x) = g.app n x :=
  NatTrans.naturality_apply g θ x

/-- The vertex `i` of `Δ[1]`. -/
abbrev vtx (i : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The unique vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- A map `A × Δ¹ × W ⟶ twoPoints` takes the same value at `(a, i, w)` and `(a, 1, w)`. -/
theorem twoPoints_vtx {A W : SSet.{0}} (G : A ⊗ ((Δ[1] : SSet.{0}) ⊗ W) ⟶ twoPoints)
    (a : A _⦋0⦌) (w : W _⦋0⦌) (i : Fin 2) :
    G.app _ (a, (vtx i, w)) = G.app _ (a, (vtx 1, w)) := by
  let p : (A ⊗ ((Δ[1] : SSet.{0}) ⊗ W)) _⦋1⦌ :=
    (A.map (SimplexCategory.σ 0).op a, (stdSimplex.objMk OrderHom.id,
      W.map (SimplexCategory.σ 0).op w))
  have hs {K : SSet.{0}} (x : K _⦋0⦌) (j : Fin 2) :
      K.map (SimplexCategory.δ j).op (K.map (SimplexCategory.σ 0).op x) = x := by
    rw [← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.δ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  have hp (j : Fin 2) : (A ⊗ ((Δ[1] : SSet.{0}) ⊗ W)).map (SimplexCategory.δ j.rev).op p =
      (a, (vtx j, w)) :=
    Prod.ext (hs a _) (Prod.ext (stdSimplex.ext _ _ fun l => by fin_cases j <;> fin_cases l <;> rfl)
      (hs w _))
  exact (congrArg (fun x => G.app _ x) (hp i)).symm.trans
    ((twoPoints_app_map G (SimplexCategory.δ i.rev).op p).trans
      ((twoPoints_app_map G (SimplexCategory.δ (1 : Fin 2).rev).op p).symm.trans
        (congrArg (fun x => G.app _ x) (hp 1))))

/-- Maps `A × Δ¹ × W ⟶ twoPoints` are determined on `A × {1} × W`. -/
theorem hom_ext_twoPoints {A W : SSet.{0}} {G G' : A ⊗ ((Δ[1] : SSet.{0}) ⊗ W) ⟶ twoPoints}
    (h : A ◁ ((const (vtx 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ W) ≫ G =
      A ◁ ((const (vtx 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ W) ≫ G') : G = G' := by
  ext n x
  obtain ⟨a, s, w⟩ := x
  let θ : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{0}).map θ s)
  have hc : (const (vtx 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app _ pt = vtx 1 :=
    stdSimplex.ext _ _ fun k => by fin_cases k; rfl
  have key (H : A ⊗ ((Δ[1] : SSet.{0}) ⊗ W) ⟶ twoPoints) : H.app n (a, (s, w)) =
      (A ◁ ((const (vtx 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ W) ≫ H).app _
        (A.map θ a, (pt, W.map θ w)) := by
    refine (twoPoints_app_map H θ (a, (s, w))).symm.trans ?_
    refine (congrArg (fun y => H.app _ (A.map θ a, (y, W.map θ w))) hi.symm).trans ?_
    refine (twoPoints_vtx H _ _ i).trans ?_
    exact congrArg (fun y => H.app _ (A.map θ a, (y, W.map θ w))) hc.symm
  exact (key G).trans ((congrArg (fun φ => φ.app _ (A.map θ a, (pt, W.map θ w))) h).trans
    (key G').symm)

/-- Restriction of exponentials is precomposition. -/
theorem curry_eHomWhiskerRight' {A A' W B : SSet.{0}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- Arrows of `twoPoints^A` are determined by their targets. -/
theorem arrow_ext_twoPoints {A W : SSet.{0}} {α α' : W ⟶ sHom Δ[1] (sHom A twoPoints)}
    (h : α ≫ (sHom A twoPoints).evVertex 1 = α' ≫ (sHom A twoPoints).evVertex 1) : α = α' := by
  rw [← curry_uncurry α, ← curry_uncurry α'] at h ⊢
  rw [evVertex] at h
  erw [curry_eHomWhiskerRight', curry_eHomWhiskerRight'] at h
  replace h := congrArg uncurry (curry_injective h)
  erw [uncurry_natural_left, uncurry_natural_left] at h
  congr 1
  exact uncurry_injective (hom_ext_twoPoints h)

/-- The two equations of a family of objects of a comma. -/
theorem comma_condition' {E' F' B W : SSet.{0}} {p : E' ⟶ B} {q : F' ⟶ B}
    (x : W ⟶ comma p q) :
    x ≫ comma.toArrow p q ≫ B.evVertex 0 =
        x ≫ comma.toProd p q ≫ fst _ _ ≫ p ≫ B.toEHomStdSimplexZero ∧
      x ≫ comma.toArrow p q ≫ B.evVertex 1 =
        x ≫ comma.toProd p q ≫ snd _ _ ≫ q ≫ B.toEHomStdSimplexZero := by
  constructor
  · rw [← lift_fst (B.evVertex 0) (B.evVertex 1), ← tensorHom_fst (p ≫ _) (q ≫ _)]
    exact x ≫= pullback.condition_assoc _
  · rw [← lift_snd (B.evVertex 0) (B.evVertex 1), ← tensorHom_snd (p ≫ _) (q ≫ _)]
    exact x ≫= pullback.condition_assoc _

/-- Evaluation of a family of maps `A ⟶ X` along `t`. -/
theorem comp_lift_ev {A W X : SSet.{0}} (g : W ⟶ (ihom A).obj X) (t : (ihom A).obj X ⟶ A) :
    g ≫ lift t (𝟙 _) ≫ (ihom.ev A).app X = lift (g ≫ t) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluating a family of edges at a vertex of `Δ¹`. -/
theorem comp_eval {W X : SSet.{0}} (g : W ⟶ (ihom Δ[1]).obj X) (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const v) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The constant map `B ⟶ B^{Δ⁰}` is a monomorphism. -/
instance (B : SSet.{0}) : Mono B.toEHomStdSimplexZero := by
  have h : B.toEHomStdSimplexZero ≫ (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
      (ihom.ev Δ[0]).app B) = 𝟙 B := by
    rw [show B.toEHomStdSimplexZero = curry (snd _ _) by ext n x; rfl]
    erw [comp_lift_ev, uncurry_curry, lift_snd]
  exact mono_of_mono_fac h

/-- Along an isomorphism `ι`, restriction `V^B ⟶ V^A` is a monomorphism. -/
theorem eHomWhiskerRight_cancel {A B V W : SSet.{0}} (ι : A ⟶ B) [IsIso ι]
    {ψ ψ' : W ⟶ sHom B V} (h : ψ ≫ eHomWhiskerRight SSet ι V = ψ' ≫ eHomWhiskerRight SSet ι V) :
    ψ = ψ' := by
  rw [← curry_uncurry ψ, ← curry_uncurry ψ'] at h ⊢
  erw [curry_eHomWhiskerRight', curry_eHomWhiskerRight'] at h
  exact congrArg curry ((cancel_epi _).1 (curry_injective h))

/-- Composing with the constant map `B ⟶ B^{Δ⁰}`. -/
theorem comp_curry_snd {X B : SSet.{0}} (g : X ⟶ B) :
    g ≫ curry (snd Δ[0] B) = curry (snd Δ[0] X ≫ g) := by
  rw [← curry_natural_left, whiskerLeft_snd]

/-- Right Kan extension along an isomorphism, with identity counit, into the discrete `twoPoints`:
the comma is terminal. -/
theorem isRestrictionRightKanExtension_of_isIso {A B : SSet.{0}} (ι : A ⟶ B) [IsIso ι]
    (Ψ : B ⟶ twoPoints) : IsRestrictionRightKanExtension ι Ψ := by
  have cond : curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ snd _ _ ≫ ι ≫ Ψ)) ≫
      lift ((sHom A twoPoints).evVertex 0) ((sHom A twoPoints).evVertex 1) =
      lift (curry (fst B Δ[0] ≫ Ψ)) (𝟙 _) ≫
        ((eHomWhiskerRight SSet ι twoPoints ≫ (sHom A twoPoints).toEHomStdSimplexZero) ⊗ₘ
          ((curry (fst A Δ[0] ≫ ι ≫ Ψ) : Δ[0] ⟶ sHom A twoPoints) ≫
            (sHom A twoPoints).toEHomStdSimplexZero)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
      rw [evVertex, show (sHom A twoPoints).toEHomStdSimplexZero = curry (snd _ _) by
        ext n x; rfl]
      erw [curry_eHomWhiskerRight']
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.id_comp]
      rw [evVertex, show (sHom A twoPoints).toEHomStdSimplexZero = curry (snd _ _) by
        ext n x; rfl]
      erw [curry_eHomWhiskerRight']
  set C := comma (eHomWhiskerRight SSet ι twoPoints)
    (curry (fst A Δ[0] ≫ ι ≫ Ψ) : Δ[0] ⟶ sHom A twoPoints)
  let v : C _⦋0⦌ := yonedaEquiv (pullback.lift _ _ cond)
  have uniq {W : SSet.{0}} (a b : W ⟶ C) : a = b := by
    obtain ⟨a0, a1⟩ := comma_condition' a
    obtain ⟨b0, b1⟩ := comma_condition' b
    have ht : a ≫ comma.toProd _ _ ≫ snd _ _ = b ≫ comma.toProd _ _ ≫ snd _ _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hα : a ≫ comma.toArrow _ _ = b ≫ comma.toArrow _ _ := by
      apply arrow_ext_twoPoints
      simp only [Category.assoc, a1, b1, reassoc_of% ht]
    have hψ : a ≫ comma.toProd _ _ ≫ fst _ _ = b ≫ comma.toProd _ _ ≫ fst _ _ := by
      apply eHomWhiskerRight_cancel ι
      rw [← cancel_mono (sHom A twoPoints).toEHomStdSimplexZero]
      simp only [Category.assoc, ← a0, ← b0, reassoc_of% hα]
    apply pullback.hom_ext hα
    exact CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans hψ)
      ((Category.assoc _ _ _).trans ht)
  have hC : IsTerminal C :=
    IsTerminal.ofUniqueHom (fun W => stdSimplex.isTerminalObj₀.from W ≫ yonedaEquiv.symm v)
      fun _ _ => uniq _ _
  refine ⟨v, ?_, ?_, fun w => ?_⟩
  · erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _
  · erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)
  · have hS : IsTerminal (homSpace _ w v) :=
      isTerminalPullback _ _ (isTerminalIhom _ hC) stdSimplex.isTerminalObj₀
        (isTerminalTensor hC hC)
    have : IsIso (toUnit (homSpace _ w v)) :=
      ⟨⟨hS.from _, hS.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
    exact MorphismProperty.rlp_of_isIso _ _

/-- A simplicial set without vertices is initial. -/
def isInitialOfIsEmpty {A : SSet.{0}} (hA : IsEmpty (A _⦋0⦌)) : IsInitial A :=
  have h (n : SimplexCategoryᵒᵖ) (x : A.obj n) : False :=
    hA.false (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)
  IsInitial.ofUniqueHom
    (fun _ => { app n := TypeCat.ofHom fun x => (h n x).elim
                naturality n _ _ := by ext x; exact (h n x).elim })
    fun _ _ => by ext n x; exact (h n x).elim

/-- The vertex of `homSpace` forces its endpoints in `twoPoints` to agree. -/
theorem eq_of_homSpace_twoPoints {p q : twoPoints _⦋0⦌} (z : (homSpace twoPoints p q) _⦋0⦌) :
    p = q := by
  have hc := yonedaEquiv.symm z ≫= pullback.condition
  let g := uncurry (yonedaEquiv.symm z ≫ pullback.fst _ _)
  have h0 : lift (const (vtx 0)) (𝟙 Δ[0]) ≫ g = const p := by
    rw [← comp_eval]
    exact yonedaEquiv.symm z ≫= pullback.condition_assoc (fst _ _)
  have h1 : lift (const (vtx 1)) (𝟙 Δ[0]) ≫ g = const q := by
    rw [← comp_eval]
    exact yonedaEquiv.symm z ≫= pullback.condition_assoc (snd _ _)
  have e0 := congrArg (fun φ => φ.app _ pt) h0
  have e1 := congrArg (fun φ => φ.app _ pt) h1
  have hv := twoPoints_vtx (A := Δ[0]) (W := Δ[0])
    (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ g) pt pt 0
  have hc (i : Fin 2) : (const (vtx i) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app _ pt = vtx i :=
    stdSimplex.ext _ _ fun k => by fin_cases k; rfl
  simp only [NatTrans.comp_app, types_comp_apply] at e0 e1 hv
  have a0 : (lift (const (vtx 0)) (𝟙 Δ[0])).app _ pt = (vtx 0, pt) := Prod.ext (hc 0) rfl
  have a1 : (lift (const (vtx 1)) (𝟙 Δ[0])).app _ pt = (vtx 1, pt) := Prod.ext (hc 1) rfl
  rw [a0] at e0
  rw [a1] at e1
  exact e0.symm.trans (hv.trans e1)

/-- Evaluation `X^B ⟶ X` at a vertex `b` of `B`. -/
def evalAt {B X : SSet.{0}} (b : B _⦋0⦌) : (ihom B).obj X ⟶ X :=
  lift (const b) (𝟙 _) ≫ (ihom.ev B).app X

/-- Evaluation at a vertex `b` of the family named by `g : B ⟶ X`. -/
theorem ev_app_curry {B X : SSet.{0}} (b : B _⦋0⦌) (g : B ⟶ X) :
    (evalAt b).app _ (yonedaEquiv (curry (fst B Δ[0] ≫ g))) = g.app _ b := by
  rw [evalAt, ← yonedaEquiv_comp, comp_lift_ev, uncurry_curry, lift_fst_assoc, comp_const,
    yonedaEquiv_comp, yonedaEquiv_const]

/-- `X × Δ⁰ ⟶ X` is an isomorphism. -/
instance (X : SSet.{0}) : IsIso (fst X (Δ[0] : SSet.{0})) :=
  ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _),
    CartesianMonoidalCategory.hom_ext _ _ rfl (stdSimplex.isTerminalObj₀.hom_ext _ _), rfl⟩

/-- Over a terminal `B`, the projection of a comma to the product of its legs is an iso. -/
theorem isIso_comma_toProd {X Y B : SSet.{0}} (hB : IsTerminal B) (p : X ⟶ B) (q : Y ⟶ B) :
    IsIso (comma.toProd p q) := by
  have : IsIso (lift (B.evVertex 0) (B.evVertex 1)) :=
    isIso_of_isTerminal (hB.isTerminalObj (ihom Δ[1]) B)
      (isTerminalTensor (hB.isTerminalObj (ihom Δ[0]) B) (hB.isTerminalObj (ihom Δ[0]) B)) _
  unfold comma.toProd comma
  infer_instance

/-- A map `f : X ⟶ Y` induces maps of path spaces. -/
def homSpaceMap {X Y : SSet.{0}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

/-- A contractible simplicial set has a vertex. -/
theorem nonempty_of_contractible {H : SSet.{0}} (h : trivialFibrations (toUnit H)) :
    Nonempty (H _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to H)
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := h (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- The Boolean negation of `twoPoints`. -/
def twoPointsNot : twoPoints ⟶ twoPoints where
  app _ := TypeCat.ofHom fun x : Bool => !x

/-- Right Kan extension from a simplicial set without vertices needs a terminal vertex: into the
discrete `twoPoints` (no terminal vertex) there is none, once the target has a vertex `b`. -/
theorem not_isRestrictionRightKanExtension_of_isEmpty {A B : SSet.{0}} (ι : A ⟶ B)
    (hA : IsEmpty (A _⦋0⦌)) (b : B _⦋0⦌) (Ψ : B ⟶ twoPoints) :
    ¬ IsRestrictionRightKanExtension ι Ψ := by
  rintro ⟨v, -, hP, hv⟩
  have hB : IsTerminal ((ihom A).obj twoPoints) :=
    IsTerminal.ofUniqueHom
      (fun W => curry ((isInitialOfIsEmpty (A := A ⊗ W) ⟨fun x => hA.false x.1⟩).to _))
      fun W m => by
        rw [← curry_uncurry m]
        exact congrArg curry ((isInitialOfIsEmpty (A := A ⊗ W) ⟨fun x => hA.false x.1⟩).hom_ext _ _)
  have hI := isIso_comma_toProd hB (eHomWhiskerRight SSet ι twoPoints)
    (curry (fst A Δ[0] ≫ ι ≫ Ψ) : Δ[0] ⟶ sHom A twoPoints)
  let e := @asIso _ _ _ _ _ hI ≪≫ asIso (fst _ _)
  let x : (sHom B twoPoints) _⦋0⦌ := yonedaEquiv (curry (fst B Δ[0] ≫ Ψ ≫ twoPointsNot))
  have hx : e.hom.app _ (e.inv.app _ x) = x := by
    rw [← NatTrans.comp_app_apply, e.inv_hom_id]; rfl
  have hve : e.hom.app _ v = yonedaEquiv (curry (fst B Δ[0] ≫ Ψ)) := by
    rw [← hP]
    erw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  obtain ⟨z⟩ := nonempty_of_contractible (hv (e.inv.app _ x))
  have hz := eq_of_homSpace_twoPoints
    ((homSpaceMap (e.hom ≫ evalAt b) (e.inv.app _ x) v).app _ z)
  change (evalAt b).app _ (e.hom.app _ (e.inv.app _ x)) = (evalAt b).app _ (e.hom.app _ v) at hz
  rw [hx, hve, ev_app_curry] at hz
  erw [ev_app_curry] at hz
  exact Bool.not_ne_self _ hz

/-- The vertex `[k]` of `N(Δᵒᵖ)`, as a map `Δ[0] ⟶ N(Δᵒᵖ)`. -/
abbrev deltaOpVertex (k : ℕ) : (Δ[0] : SSet.{0}) ⟶ deltaOpNerve.{0} :=
  yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ (op ⦋k⦌)))

/-- The vertex `[k]` of `N(Δᵒᵖ_int)`. -/
abbrev inertVertex (k : ℕ) :
    (Δ[0] : SSet.{0}) ⟶ uliftFunctor.obj (nerve SimplexCategory.InertOp) :=
  yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ (⟨op ⦋k⦌⟩ : SimplexCategory.InertOp)))

/-- The vertex `[k]` of `N(Δᵒᵖ)` comes from `N(Δᵒᵖ_int)`. -/
theorem deltaOpVertex_eq (k : ℕ) :
    deltaOpVertex k = inertVertex k ≫ inertDeltaOpInclusion.{0} := by
  dsimp only [inertVertex, deltaOpVertex]
  erw [yonedaEquiv_symm_comp]
  rfl

/-- The nerve of a faithful functor injective on objects is a monomorphism. -/
theorem mono_uliftFunctor_map_nerveMap {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) [F.Faithful] (hF : Function.Injective F.obj) :
    Mono (uliftFunctor.{0, 0}.map (nerveMap F)) := by
  have (m : SimplexCategoryᵒᵖ) : Mono ((uliftFunctor.{0, 0}.map (nerveMap F)).app m) :=
    (mono_iff_injective _).2 fun σ τ h => by
      have h' : σ.down ⋙ F = τ.down ⋙ F := congrArg ULift.down h
      refine congrArg ULift.up (CategoryTheory.Functor.ext (fun i => hF (congrArg (·.obj i) h'))
        (fun i j f => F.map_injective ?_))
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact CategoryTheory.Functor.congr_hom h' f
  exact NatTrans.mono_of_mono_app _

/-- `N(Δᵒᵖ_int) ⟶ N(Δᵒᵖ)` is a monomorphism. -/
instance : Mono inertDeltaOpInclusion.{0} :=
  mono_uliftFunctor_map_nerveMap _ fun a b h => by cases a; cases b; cases h; rfl

/-- Over the vertex `[k]`, `M_triv ⟶ N(Δᵒᵖ_int)` is constant at `[k]`. -/
theorem pullback_snd_deltaOpVertex (k : ℕ) :
    pullback.snd (deltaOpVertex k) inertDeltaOpInclusion.{0} =
      stdSimplex.isTerminalObj₀.from _ ≫ inertVertex k := by
  rw [← cancel_mono inertDeltaOpInclusion.{0}, ← pullback.condition, Category.assoc,
    ← deltaOpVertex_eq]
  congr 1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A vertex of `M_triv` over the vertex `[k]`. -/
def trivVertex (k : ℕ) : (trivialGeneralizedOperad (deltaOpVertex k)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (𝟙 _) (inertVertex k) (by rw [Category.id_comp, deltaOpVertex_eq]))

/-- `G`, the objects of `Δᵒᵖ_int` of length at most `1`. -/
abbrev elementaryProp : ObjectProperty SimplexCategory.InertOp := fun X => X.obj.unop.len ≤ 1

/-- Over the vertex `[k]`, `k ≤ 1`, `M_glob ⟶ M_triv` is an isomorphism. -/
theorem isIso_elementaryPartι (k : ℕ) (hk : k ≤ 1) : IsIso (elementaryPartι (deltaOpVertex k)) := by
  have : Mono (uliftFunctor.{0, 0}.map (nerveMap elementaryProp.ι)) :=
    mono_uliftFunctor_map_nerveMap _ fun a b h => ObjectProperty.FullSubcategory.ext h
  let c : (Δ[0] : SSet.{0}) ⟶ uliftFunctor.obj (nerve elementaryProp.FullSubcategory) :=
    yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ ⟨⟨op ⦋k⦌⟩, hk⟩))
  have hc : inertVertex k = c ≫ uliftFunctor.map (nerveMap elementaryProp.ι) := by
    dsimp only [inertVertex, c]
    erw [yonedaEquiv_symm_comp]
    rfl
  have w : 𝟙 _ ≫ pullback.snd (deltaOpVertex k) inertDeltaOpInclusion.{0} =
      (stdSimplex.isTerminalObj₀.from _ ≫ c) ≫ uliftFunctor.map (nerveMap elementaryProp.ι) := by
    rw [Category.id_comp, pullback_snd_deltaOpVertex, hc, Category.assoc]
  have hf : pullback.snd (deltaOpVertex k) inertDeltaOpInclusion.{0} =
      stdSimplex.isTerminalObj₀.from _ ≫ c ≫ uliftFunctor.map (nerveMap elementaryProp.ι) := by
    rw [pullback_snd_deltaOpVertex, hc]
  refine ⟨⟨pullback.lift (𝟙 _) _ w, ?_, pullback.lift_fst _ _ _⟩⟩
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (fun t => pullback.fst _ _ ≫ t)
      (pullback.lift_fst _ _ _)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  · rw [← cancel_mono (uliftFunctor.map (nerveMap elementaryProp.ι)), Category.id_comp]
    erw [Category.assoc, Category.assoc, pullback.lift_snd_assoc]
    refine Eq.trans ?_ pullback.condition
    exact congrArg (fun t => pullback.fst _ _ ≫ t) ((Category.assoc _ _ _).trans hf.symm)

/-- Over the vertex `[1]`, `M_{[1]} ⟶ M_triv` is an isomorphism. -/
theorem isIso_oneFibreι : IsIso (oneFibreι (deltaOpVertex 1)) := by
  have w : 𝟙 _ ≫ pullback.snd (deltaOpVertex 1) inertDeltaOpInclusion.{0} =
      stdSimplex.isTerminalObj₀.from _ ≫ const (X := Δ[0])
        (ULift.up (ComposableArrows.mk₀ (⟨op ⦋1⦌⟩ : SimplexCategory.InertOp))) := by
    rw [Category.id_comp, pullback_snd_deltaOpVertex, inertVertex]
    erw [yonedaEquiv_symm_zero]
    rfl
  refine ⟨⟨pullback.lift (𝟙 _) _ w, ?_, pullback.lift_fst _ _ _⟩⟩
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (fun t => pullback.fst _ _ ≫ t)
      (pullback.lift_fst _ _ _)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The object of `Δᵒᵖ_int` under a vertex of `M_triv` over `[k]` is `[k]`. -/
theorem len_pullback_snd (k : ℕ) (x : (trivialGeneralizedOperad (deltaOpVertex k)) _⦋0⦌) :
    (((pullback.snd (deltaOpVertex k) inertDeltaOpInclusion.{0}).app _ x).down.obj 0).obj.unop.len =
      k := by
  rw [pullback_snd_deltaOpVertex]
  rfl

/-- Over the vertex `[k]`, `k ≥ 2`, `M_glob` has no vertex. -/
theorem isEmpty_elementaryPart (k : ℕ) (hk : 2 ≤ k) :
    IsEmpty ((pullback (pullback.snd (deltaOpVertex k) inertDeltaOpInclusion.{0})
      (uliftFunctor.map (nerveMap elementaryProp.ι))) _⦋0⦌) := ⟨fun z => by
  have h := congrArg (fun y => (y.down.obj 0).obj.unop.len)
    (congrArg (fun φ => φ.app _ z) (pullback.condition (f := pullback.snd (deltaOpVertex k)
      inertDeltaOpInclusion.{0}) (g := uliftFunctor.map (nerveMap elementaryProp.ι))))
  have h' : k ≤ 1 := by
    refine (len_pullback_snd k ((pullback.fst (pullback.snd (deltaOpVertex k)
      inertDeltaOpInclusion.{0}) (uliftFunctor.map (nerveMap elementaryProp.ι))).app _
        z)).symm.trans_le ?_
    exact h.trans_le (((pullback.snd (pullback.snd (deltaOpVertex k)
      inertDeltaOpInclusion.{0}) (uliftFunctor.map (nerveMap elementaryProp.ι))).app _
        z).down.obj 0).property
  omega⟩

/-- Over the vertex `[k]`, `k ≠ 1`, `M_{[1]}` has no vertex. -/
theorem isEmpty_oneFibre (k : ℕ) (hk : k ≠ 1) :
    IsEmpty ((pullback (pullback.snd (deltaOpVertex k) inertDeltaOpInclusion.{0})
      (const (X := Δ[0]) (ULift.up (ComposableArrows.mk₀
        (⟨op ⦋1⦌⟩ : SimplexCategory.InertOp))))) _⦋0⦌) := ⟨fun z => by
  have h := congrArg (fun y => (y.down.obj 0).obj.unop.len)
    (congrArg (fun φ => φ.app _ z) (pullback.condition (f := pullback.snd (deltaOpVertex k)
      inertDeltaOpInclusion.{0}) (g := const (X := Δ[0]) (ULift.up (ComposableArrows.mk₀
        (⟨op ⦋1⦌⟩ : SimplexCategory.InertOp))))))
  exact hk ((len_pullback_snd k ((pullback.fst (pullback.snd (deltaOpVertex k)
    inertDeltaOpInclusion.{0}) (const (X := Δ[0]) (ULift.up (ComposableArrows.mk₀
      (⟨op ⦋1⦌⟩ : SimplexCategory.InertOp))))).app _ z)).symm.trans h)⟩

/-- Exclusion: over the vertex `[2]` of `N(Δᵒᵖ)` (`M = Δ⁰`), `M_glob` is empty, so a category
object must pick a terminal vertex; the discrete two-point `V` has none. Catches `M_glob` taken over
objects of length `≤ 2`.
Catalogue: ht-def-internal-category-object. -/
theorem not_isCategoryObject_two (F : (Δ[0] : SSet.{0}) ⟶ twoPoints) :
    ¬ IsCategoryObject (deltaOpVertex 2) F :=
  not_isRestrictionRightKanExtension_of_isEmpty _ (isEmpty_elementaryPart 2 le_rfl)
    (trivVertex 2) _

/-- Admission: over the vertex `[0]`, `M_glob = M_triv`, so every `F` into the discrete two-point
`V` is a category object. Catches an always-false or a monoid-type category condition.
Catalogue: ht-def-internal-category-object. -/
theorem isCategoryObject_zero (F : (Δ[0] : SSet.{0}) ⟶ twoPoints) :
    IsCategoryObject (deltaOpVertex 0) F :=
  have := isIso_elementaryPartι 0 zero_le_one
  isRestrictionRightKanExtension_of_isIso _ _

/-- Admission: over the vertex `[1]`, `M_glob = M_triv`, so every `F` into the discrete two-point
`V` is a category object. Catches `M_glob` taken over objects of length `≤ 0`.
Catalogue: ht-def-internal-category-object. -/
theorem isCategoryObject_one (F : (Δ[0] : SSet.{0}) ⟶ twoPoints) :
    IsCategoryObject (deltaOpVertex 1) F :=
  have := isIso_elementaryPartι 1 le_rfl
  isRestrictionRightKanExtension_of_isIso _ _

/-- Exclusion: over the vertex `[0]`, `M_{[1]}` is empty, so no `F` into the discrete two-point `V`
is a monoid object (it would need a terminal vertex). Catches the fibre over `[0]`, and the
monoid condition confused with the category condition (admitted at `[0]`).
Catalogue: ht-def-m-monoid-object. -/
theorem not_isOperadicMonoidObject_zero (F : (Δ[0] : SSet.{0}) ⟶ twoPoints) :
    ¬ IsOperadicMonoidObject (deltaOpVertex 0) F :=
  not_isRestrictionRightKanExtension_of_isEmpty _ (isEmpty_oneFibre 0 zero_ne_one)
    (trivVertex 0) _

/-- Exclusion: over the vertex `[2]`, `M_{[1]}` is empty, so no `F` into the discrete two-point `V`
is a monoid object.
Catalogue: ht-def-m-monoid-object. -/
theorem not_isOperadicMonoidObject_two (F : (Δ[0] : SSet.{0}) ⟶ twoPoints) :
    ¬ IsOperadicMonoidObject (deltaOpVertex 2) F :=
  not_isRestrictionRightKanExtension_of_isEmpty _ (isEmpty_oneFibre 2 (by decide))
    (trivVertex 2) _

/-- Admission: over the vertex `[1]`, `M_{[1]} = M_triv`, so every `F` into the discrete two-point
`V` is a monoid object. Catches the fibre over another vertex than `[1]`, or an always-false
condition.
Catalogue: ht-def-m-monoid-object. -/
theorem isOperadicMonoidObject_one (F : (Δ[0] : SSet.{0}) ⟶ twoPoints) :
    IsOperadicMonoidObject (deltaOpVertex 1) F :=
  have := isIso_oneFibreι
  isRestrictionRightKanExtension_of_isIso _ _

end Vertex

/-- For `C = ∅`, `C^{Δᵒᵖ}` has no vertices (`∅^{n+1} = ∅` for all `n`). Catches fibres `C^n`
(or `C^∅ = ∗`: the right Kan extension along `∅` instead of `{[0]}`), nonempty over `[0]`.
Catalogue: ht-def-double-category-associated-to-an-category. -/
theorem doubleInfinityCategoryOf_empty (b : deltaOpNerve.{0} _⦋0⦌) :
    ¬ ∃ x, (doubleInfinityCategoryOf
      ((Functor.const SimplexCategoryᵒᵖ).obj (PEmpty : Type) : SSet.{0})).app _ x = b := by
  rintro ⟨x, -⟩
  let v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ (op ⟨(x.1.1.down.obj 0).unop,
      show Fin ((x.1.1.down.obj 0).unop.len + 1) from 0⟩))
  obtain ⟨s, -⟩ := Option.isSome_iff_exists.1 ((x.2.1 (op ⦋0⦌) (𝟙 _) v).2
    (congrArg ULift.up (ComposableArrows.ext₀ rfl)))
  exact s.elim

/-- For `C = Δ⁰`, every vertex of `N(Δᵒᵖ)` lifts to `C^{Δᵒᵖ}` (`i_*Δ⁰` is terminal). Catches a
total space with empty fibres over some `[n]` (e.g. a left instead of right Kan extension).
Catalogue: ht-def-double-category-associated-to-an-category. -/
theorem doubleInfinityCategoryOf_point (b : deltaOpNerve.{0} _⦋0⦌) :
    ∃ x, (doubleInfinityCategoryOf (Δ[0] : SSet.{0})).app _ x = b := by
  classical
  let q : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) ⟶
      deltaOpNerve.{0} :=
    uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)
  refine ⟨⟨(b, fun m f v => if deltaOpNerve.map f.op b = q.app m v then
      some (stdSimplex.obj₀Equiv.symm 0 |> fun z => (Δ[0] : SSet.{0}).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op z) else none),
    fun m f v => by dsimp only [q]; split_ifs with h <;> simp [h],
    fun m m' θ f v s hs => ?_⟩, rfl⟩
  dsimp only at hs ⊢
  split_ifs at hs with h
  have h' : deltaOpNerve.map (θ.unop ≫ f).op b = q.app m' ((uliftFunctor.obj
      (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).map θ v) := by
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply, h]
    exact (NatTrans.naturality_apply q θ v).symm
  rw [if_pos h']
  congr 1
  exact yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The codiscrete simplicial set on two vertices (`m`-simplices `Fin (m + 1) → Bool`). -/
def codiscreteBool : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → Bool
  map θ := TypeCat.ofHom fun s => s ∘ θ.unop.toOrderHom

/-- The vertex of `C^{Δᵒᵖ}` over `[1]`, `C = codiscreteBool`, labelling the fibre
`{0, 1}` of `V` by `g` (a simplex `v` of the fibre goes to the simplex `j ↦ g (v j)` of `C`). -/
def vertexOverOne (g : (forget SimplexCategory).Elementsᵒᵖ → Bool) :
    (relativeExponential (uliftFunctor.map (nerveMap (CategoryOfElements.π
      (forget SimplexCategory)).op) :
        (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) ⟶
          deltaOpNerve.{0}) codiscreteBool) _⦋0⦌ := by
  classical
  let q : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) ⟶
      deltaOpNerve.{0} :=
    uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)
  let b : deltaOpNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋1⦌))
  refine ⟨(b, fun m f v => if deltaOpNerve.map f.op b = q.app m v then
      some (fun j => g (v.down.obj j)) else none),
    fun m f v => by
      dsimp only [q]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · simp [h],
    fun m m' θ f v s hs => ?_⟩
  dsimp only at hs ⊢
  split_ifs at hs with h
  have h' : deltaOpNerve.map (θ.unop ≫ f).op b = q.app m' ((uliftFunctor.obj
      (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}).map θ v) := by
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply, h]
    exact (NatTrans.naturality_apply q θ v).symm
  rw [if_pos h']
  cases hs
  rfl

/-- The vertex `k` of the fibre `{0, 1}` of `V` over `[1]`. -/
def fibreVertex (k : Fin 2) : (forget SimplexCategory).Elementsᵒᵖ :=
  op ⟨⦋1⦌, show Fin (⦋1⦌.len + 1) from k⟩

/-- For `C` codiscrete on two vertices, `C^{Δᵒᵖ}` has at least three vertices over `[1]` (the fibre
is `C^2`, four vertices). Catches `C^{Δᵒᵖ}` as the constant family `C × Δᵒᵖ` (fibre `C`, two
vertices), or any family whose fibre over `[1]` is not `C^{1+1}`.
Catalogue: ht-def-double-category-associated-to-an-category. -/
theorem doubleInfinityCategoryOf_three_vertices_over_one :
    ∃ x y z, (doubleInfinityCategoryOf codiscreteBool).app _ x =
        (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)) : deltaOpNerve.{0} _⦋0⦌) ∧
      (doubleInfinityCategoryOf codiscreteBool).app _ y =
        (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)) : deltaOpNerve.{0} _⦋0⦌) ∧
      (doubleInfinityCategoryOf codiscreteBool).app _ z =
        (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)) : deltaOpNerve.{0} _⦋0⦌) ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  have key (g g' : (forget SimplexCategory).Elementsᵒᵖ → Bool) (k : Fin 2)
      (h : vertexOverOne g = vertexOverOne g') :
      g (fibreVertex k) = g' (fibreVertex k) := by
    let v : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) _⦋0⦌ :=
      ULift.up (ComposableArrows.mk₀ (fibreVertex k))
    have e := congrArg (fun x => x.1.2 (op ⦋0⦌) (𝟙 _) v) h
    have hc : deltaOpNerve.{0}.map (𝟙 ⦋0⦌).op
        (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)) : deltaOpNerve.{0} _⦋0⦌) =
        (uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op) :
          (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{0}) ⟶
            deltaOpNerve.{0}).app _ v := by
      rw [op_id]
      exact (deltaOpNerve.{0}.map_id_apply _ _).trans
        (congrArg ULift.up (ComposableArrows.ext₀ rfl))
    simp only [vertexOverOne] at e
    rw [if_pos hc, if_pos hc] at e
    exact congrFun (Option.some.inj e) 0
  refine ⟨vertexOverOne fun _ => false, vertexOverOne fun _ => true,
    vertexOverOne fun e => decide ((show Fin (e.unop.1.len + 1) from e.unop.2).val = 1),
    rfl, rfl, rfl,
    fun h => absurd (key _ _ 0 h) (by decide), fun h => absurd (key _ _ 1 h) (by decide),
    fun h => absurd (key _ _ 0 h) (by decide)⟩

/-- Every fibrant object of `(Set⁺_Δ)_{O_ns}` has a vertex (the Segal cone over `[0]` has empty
base). Catches the fibrancy condition dropped (the empty object, not `O_ns`-fibered, becomes an
object).
Catalogue: ht-def-the-category-opd-ns-of-non-symmetric-operads. -/
theorem nonempty_of_fibrant_nonSymmetricOperad (X : nonSymmetricOperad.{u}.Fibrant) :
    Nonempty (X.obj.obj.obj _⦋0⦌) :=
  nonempty_of_isFibered_segal _ X.property

/-- `N(Δᵒᵖ)` over itself, inert edges marked, is an object of `Opd^ns∞` (the helper `selfMarked`
written out). Catches `Opd^ns∞` built on `M` (the non-inert `σ₀ᵒᵖ`, coCartesian over the
identity, would have to be marked).
Catalogue: ht-def-the-category-opd-ns-of-non-symmetric-operads. -/
theorem inertMarked_mem_nonSymmetricOperads :
    ∃ x : nonSymmetricOperads.{u} _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj.obj =
      (⟨deltaOpNerve.{u}, 𝟙 _, fun _ => nonSymmetricOperad.markedEdges,
        fun _ => nonSymmetricOperad.degenerate_subset_markedEdges⟩ :
          MarkedOver deltaOpNerve.{u} Unit) :=
  ⟨constVertex (selfFibrant nonSymmetricOperad), rfl⟩

/-- `N(Δᵒᵖ)` over itself, inert edges marked, is an object of `Opd^{ns,gen}∞` (written out).
Catches `Opd^{ns,gen}∞` built on `D`.
Catalogue: ht-def-the-category-opd-ns-gen-of-generalized-non-symmetric-operads. -/
theorem inertMarked_mem_generalizedNonSymmetricOperads :
    ∃ x : generalizedNonSymmetricOperads.{u} _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj.obj =
      (⟨deltaOpNerve.{u}, 𝟙 _, fun _ => generalizedOperad.markedEdges,
        fun _ => generalizedOperad.degenerate_subset_markedEdges⟩ :
          MarkedOver deltaOpNerve.{u} Unit) :=
  ⟨constVertex (selfFibrant generalizedOperad), rfl⟩

/-- `N(Δᵒᵖ)` over itself, every edge marked, is an object of `Mon∞` (written out). Catches `Mon∞`
built on `O_ns` (the marked edge `σ₀ᵒᵖ` is neither inert nor degenerate).
Catalogue: ht-def-the-category-mon-of-monoidal-categories. -/
theorem allMarked_mem_monoidalInfinityCategories :
    ∃ x : monoidalInfinityCategories.{u} _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj.obj =
      (⟨deltaOpNerve.{u}, 𝟙 _, fun _ => monoidal.markedEdges,
        fun _ => monoidal.degenerate_subset_markedEdges⟩ : MarkedOver deltaOpNerve.{u} Unit) :=
  ⟨constVertex (selfFibrant monoidal), rfl⟩

/-- `N(Δᵒᵖ)` over itself, every edge marked, is an object of `Dbl∞` (written out). Catches `Dbl∞`
built on `O_ns^gen`.
Catalogue: ht-def-the-category-dbl-of-double-categories. -/
theorem allMarked_mem_doubleInfinityCategories :
    ∃ x : doubleInfinityCategories.{u} _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj.obj =
      (⟨deltaOpNerve.{u}, 𝟙 _, fun _ => double.markedEdges,
        fun _ => double.degenerate_subset_markedEdges⟩ : MarkedOver deltaOpNerve.{u} Unit) :=
  ⟨constVertex (selfFibrant double), rfl⟩

/-- The associative operad, inert edges marked, is an object of `Monlax∞` (written out). Catches
`Monlax∞` on `M`-fibered objects.
Catalogue: ht-def-morphisms-of-mon-the-category-monlax-of-lax-monoidal-functor. -/
theorem inertMarked_mem_laxMonoidal :
    ∃ x : laxMonoidalInfinityCategories.{u} _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj.obj.obj =
      (⟨deltaOpNerve.{u}, 𝟙 _, fun _ => nonSymmetricOperad.markedEdges,
        fun _ => nonSymmetricOperad.degenerate_subset_markedEdges⟩ :
          MarkedOver deltaOpNerve.{u} Unit) :=
  ⟨constVertexLax ⟨selfFibrant _, isCocartesianFibration_of_isIso (selfMarked _).hom⟩, rfl⟩

/-- `doubleInfinityCategoryOf_three_vertices_over_one` with the codiscrete simplicial set on two
vertices written out. Catches the constant family `C × Δᵒᵖ` (two vertices over `[1]`).
Catalogue: ht-def-double-category-associated-to-an-category. -/
theorem doubleInfinityCategoryOf_three_vertices_over_one_of_eq (C : SSet.{0})
    (hC : C =
        { obj m := Fin (m.unop.len + 1) → Bool
          map θ := TypeCat.ofHom fun s => s ∘ θ.unop.toOrderHom }) :
    ∃ x y z, (doubleInfinityCategoryOf C).app _ x =
        (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)) : deltaOpNerve.{0} _⦋0⦌) ∧
      (doubleInfinityCategoryOf C).app _ y =
        (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)) : deltaOpNerve.{0} _⦋0⦌) ∧
      (doubleInfinityCategoryOf C).app _ z =
        (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)) : deltaOpNerve.{0} _⦋0⦌) ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  subst hC
  exact doubleInfinityCategoryOf_three_vertices_over_one

/-- `not_isCategoryObject_two` with the vertex `[2]` and the discrete two-point target written
out. Catches `M_glob` taken over the objects of length `≤ 2`.
Catalogue: ht-def-internal-category-object. -/
theorem not_isCategoryObject_two_of_const
    (F : (Δ[0] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool) :
    ¬ IsCategoryObject (yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ (op ⦋2⦌))) :
      (Δ[0] : SSet.{0}) ⟶ deltaOpNerve.{0}) F :=
  not_isCategoryObject_two F

/-- `not_isOperadicMonoidObject_zero` with the vertex `[0]` and the discrete two-point target
written out. Catches the monoid condition read from `M_glob` or from the fibre over `[0]`: both are all of `M_triv` over `[0]`.
Catalogue: ht-def-m-monoid-object. -/
theorem not_isOperadicMonoidObject_zero_of_const
    (F : (Δ[0] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool) :
    ¬ IsOperadicMonoidObject (yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))) :
      (Δ[0] : SSet.{0}) ⟶ deltaOpNerve.{0}) F :=
  not_isOperadicMonoidObject_zero F

/-- `isCategoryObject_zero` with the vertex `[0]` and the discrete two-point target written out:
over `[0]`, `M_glob = M_triv`, so every `F` is a category object. Catches the category condition
read from `M_{[1]}` (empty over `[0]`, so a terminal vertex of the two-point target would be
needed).
Catalogue: ht-def-internal-category-object. -/
theorem isCategoryObject_zero_of_const
    (F : (Δ[0] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool) :
    IsCategoryObject (yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))) :
      (Δ[0] : SSet.{0}) ⟶ deltaOpNerve.{0}) F :=
  isCategoryObject_zero F

end SSet.NonSymmetricCategorySanity

end

end

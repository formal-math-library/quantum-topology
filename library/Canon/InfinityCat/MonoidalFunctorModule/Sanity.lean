/-
Tests of monoidal functors and of the tensored infinity-categories they give.
-/
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.InfinityCat.LeftModuleObject.Sanity
import Canon.InfinityCat.LeftModules
import Canon.InfinityCat.RightSelfTensored.Sanity
import Canon.Lemmas.InfinityCat.ProductInterval
import Canon.Lemmas.FurtherTheory.FunctorBar.RightModule
import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.ActionFormula
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.ActiveInert
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.Monoid
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.Underlying
import Canon.Models.FurtherTheory.WeakEnrichment.Right
import Canon.Models.FurtherNotions.InfinityCat.MarkedColour

/-!
# Tests of monoidal functors and of the tensored infinity-categories they give

Identities and composites are monoidal functors, and so is the unit of the types with the
disjoint union.  The algebra at a type with one element is a map over the base that keeps inert
edges coCartesian and is not monoidal, and the map that adds a marked vertex keeps all edges
coCartesian and is not over the base.

Maps into either construction have the universal property of the source, whose infinity-category
`M^⊛` is, for every weak enrichment from the left or from the right, a case of them.  Through a
monoidal functor `f` they are tensored infinity-categories, on which `a` acts by `f a ⊗ b` and by
`b ⊗ f a`; the map to the source of `f` is a locally coCartesian fibration, and the modules are
those over the images of the algebras.  The right action is the left one of the reverses.

Along the identity the two constructions give the two actions of a monoidal infinity-category on
itself, along the unit every type is tensored over the point, and a monoid acts on another through a
homomorphism `φ` by `φ a * b` and by `b * φ a`.
-/

namespace InfinityCat.MonoidalFunctorModuleSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open LeftModuleObjectSanity (types emptyAlg)

attribute [local instance] LeftModuleObjectSanity.isDeltaMonoidal_types

variable {A B C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
  {r : C ⟶ NDelta.{u} 1}

/-- The value of a map of simplicial sets at a vertex. -/
abbrev onVertices {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) : Y _⦋0⦌ := f.app _ x

/-- The value of a map of simplicial sets at an edge. -/
abbrev onEdges {X Y : SSet.{u}} (f : X ⟶ Y) (e : X _⦋1⦌) : Y _⦋1⦌ := f.app _ e

/-- The map `h` restricts to `g` on the given subcomplexes. -/
abbrev Restricts {X Y : SSet.{u}} {S : X.Subcomplex} {T : Y.Subcomplex} (h : X ⟶ Y)
    (g : (S : SSet.{u}) ⟶ T) : Prop :=
  g ≫ T.ι = S.ι ≫ h

/-- The identity is a monoidal functor. -/
theorem isMonoidalFunctor_id (p : A ⟶ NDelta.{u} 1) : IsMonoidalFunctor p p (𝟙 A) :=
  ⟨Category.id_comp _, fun _ h => h⟩

/-- A composite of monoidal functors is a monoidal functor. -/
theorem isMonoidalFunctor_comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsMonoidalFunctor p q f)
    (hg : IsMonoidalFunctor q r g) : IsMonoidalFunctor p r (f ≫ g) :=
  ⟨by rw [Category.assoc, hg.1, hf.1], fun e he => hg.2 _ (hf.2 e he)⟩

/-- **The source's monoidal functors.**  Between monoidal infinity-categories a monoidal functor
is the same as a map of operads over the base, one that keeps the coCartesian edges over inert
morphisms, which carries all coCartesian edges to coCartesian edges; for this the maps to the
base need not be monoidal. -/
theorem isMonoidalFunctor_iff_isDeltaAlg {f : A ⟶ B} :
    IsMonoidalFunctor p q f ↔
      IsDeltaAlg p q f ∧ ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (f.app _ e) :=
  ⟨fun h => ⟨⟨h.1, fun e he _ => h.2 e he⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- **Lax against strong.**  Between monoidal infinity-categories a map of operads is a monoidal
functor exactly when it keeps the coCartesian edges over active morphisms, the edges that give the
tensor products and the units. -/
theorem isMonoidalFunctor_iff_active [IsDeltaMonoidal 1 p] [IsDeltaMonoidal 1 q] {f : A ⟶ B} :
    IsMonoidalFunctor p q f ↔ IsDeltaAlg p q f ∧ ∀ e, IsCoCartesianEdge p e →
      NDelta.IsActiveEdge (p.app _ e) → IsCoCartesianEdge q (f.app _ e) := by
  refine ⟨fun h => ⟨⟨h.1, fun e he _ => h.2 e he⟩, fun e he _ => h.2 e he⟩,
    fun ⟨hf, hact⟩ => ⟨hf.1, fun e he => ?_⟩⟩
  have hp := (inferInstance : IsDeltaMonoidal 1 p).isCoCartesianFibration
  have hq := (inferInstance : IsDeltaMonoidal 1 q).isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  let p' : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  let E : Edge (A.δ 1 e) (A.δ 0 e) := Edge.mk e rfl rfl
  choose c h i hh hi hg using fun k =>
    FurtherTheory.ActiveInert.exists_active_inert ((arrowBelow p' E).unop k)
  let i' : DeltaN.of c ⟶ (nerveEquiv (p'.app _ (A.δ 1 e))).unop := i
  let h' : (nerveEquiv (p'.app _ (A.δ 0 e))).unop ⟶ DeltaN.of c := h
  let j : nerveEquiv (p'.app _ (A.δ 1 e)) ⟶ op (DeltaN.of c) := i'.op
  obtain ⟨y, e₁, he₁p, he₁⟩ := IsCoCartesianFibration.exists_edge (p := p') hp (A.δ 1 e) j
  have he₁a := congrArg (fun z : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 => Arrow.mk z.hom)
    ((mk₁_arrowBelow p' e₁).trans he₁p)
  have hy : nerveEquiv (p'.app _ y) = op (DeltaN.of c) := congrArg (fun z => z.right) he₁a
  have hbelow : arrowBelow p' e₁ ≫ eqToHom hy = j := by
    have key : ∀ {X Y Z : (DeltaN.{u} 1)ᵒᵖ} (v : X ⟶ Y) (w : X ⟶ Z), Arrow.mk v = Arrow.mk w →
        ∀ hv : Y = Z, v ≫ eqToHom hv = w := by
      intro X Y Z v w hvw hv
      subst hv
      simpa using (Arrow.mk_inj _ _).1 hvw
    exact key _ _ he₁a hy
  obtain ⟨r, hr, ⟨s⟩⟩ := he₁.exists_comp_eq E (eqToHom hy ≫ h'.op) (by
    rw [← Category.assoc, hbelow, ← op_comp]
    exact congrArg Quiver.Hom.op (funext hg))
  have hrc : IsCoCartesianEdge p' r.edge := by
    rw [← s.d₀]
    exact IsCoCartesianEdge.of_triangle hp.1 s.simplex (by rw [s.d₂]; exact he₁)
      (by rw [s.d₁]; exact he)
  have h₁ : IsCoCartesianEdge q (f.app _ e₁.edge) := hf.2 _ he₁ (by
    show DeltaN.IsInert (ComposableArrows.hom (p'.app _ e₁.edge)).unop
    rw [he₁p]; exact hi)
  have h₂ : IsCoCartesianEdge q (f.app _ r.edge) := hact _ hrc (by
    show DeltaN.IsActive (ComposableArrows.hom (p'.app _ r.edge)).unop
    rw [← mk₁_arrowBelow, hr]
    have key : ∀ {X : (DeltaN.{u} 1)ᵒᵖ} (w : X = op (DeltaN.of c)),
        DeltaN.IsActive (eqToHom w ≫ h'.op).unop := by
      rintro _ rfl
      rw [eqToHom_refl, Category.id_comp]
      exact hh
    exact key hy)
  rw [show e = A.δ 1 s.simplex from s.d₁.symm, δ_naturality_apply]
  exact IsCoCartesianEdge.long_of_triangle hq.1 _
    (by rw [← δ_naturality_apply, s.d₂]; exact h₁) (by rw [← δ_naturality_apply, s.d₀]; exact h₂)

/-- **Equivalences.**  A monoidal functor is an equivalence exactly when its restriction to the
underlying infinity-categories is one. -/
theorem isEquivalence_iff [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q] {f : A ⟶ B}
    (hf : IsMonoidalFunctor p q f) {F : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q}
    (hF : Restricts f F) : IsEquivalence f ↔ IsEquivalence F := by
  obtain rfl : F = fibreMap f hf.1 _ :=
    (cancel_mono (deltaUnderlying 1 q).ι).1 (hF.trans (Subcomplex.lift_ι _ _).symm)
  exact FurtherTheory.MonoidalEquivalence.isEquivalence_iff hp hq hf

/-- The map that adds a marked vertex sends every edge to a coCartesian edge over the identity
of the base and is not a monoidal functor, as it is not a map over the base. -/
theorem not_isMonoidalFunctor_addMarked :
    (∀ e, IsCoCartesianEdge (𝟙 (NDelta.{u} 1)) ((NDelta.addMarked.{u}).app _ e)) ∧
      ¬ IsMonoidalFunctor (𝟙 (NDelta.{u} 1)) (𝟙 _) NDelta.addMarked := by
  refine ⟨fun e => isCoCartesianEdge_id _, fun h => ?_⟩
  have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌))
    ((Category.comp_id _).symm.trans h.1)
  have h2 : NDelta.pt.{u} (fun _ : Fin 1 => ⦋1⦌) = NDelta.pt fun _ => ⦋0⦌ :=
    (nerveMap_app_mk₀ DeltaN.addMarked.{u}.op _).symm.trans h1
  have h3 := congrArg (fun z : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 =>
    ((z.obj 0).unop.shape 0).len) h2
  exact absurd h3 (by decide)

/-- The unit of the types with the disjoint union is a monoidal functor from the point. -/
theorem isMonoidalFunctor_emptyAlg : IsMonoidalFunctor (𝟙 (NDelta.{1} 1)) types emptyAlg := by
  refine ⟨TypeFam.constMap_snd _ PEmpty (𝟭 _), fun e _ => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine IsCoCartesianEdge.of_isPullback (TypeFam.isPullback_deltaProj 1) ?_
  rw [show (TypeFam.deltaFst 1).app (op ⦋1⦌) (emptyAlg.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      _ from (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
        (TypeFam.constMap_fst (TypeFam.isPullback_deltaProj 1) PEmpty (𝟭 _))).trans
        (nerveMap_app_mk₁ _ f)]
  exact TypeFam.isCoCartesianEdge_of_bijective _ fun z => z.2.elim

/-- **An algebra that is not a monoidal functor.**  The type with one element is an algebra, so
it keeps inert edges coCartesian, and its multiplication folds two points to one. -/
theorem not_isMonoidalFunctor_pointAlg :
    IsDeltaAlg (𝟙 (NDelta.{1} 1)) (TypeFam.deltaProj 1)
        (TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PUnit (𝟭 _)) ∧
      ¬ IsMonoidalFunctor (𝟙 (NDelta.{1} 1)) (TypeFam.deltaProj 1)
        (TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PUnit
          (𝟭 _)) := by
  let pointAlg := TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1)
    PUnit (𝟭 (DeltaN.{1} 1)ᵒᵖ)
  refine ⟨TypeFam.isDeltaAlg_constMap _ PUnit (𝟭 _), fun h => ?_⟩
  let g : DeltaN.of.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋2⦌ :=
    fun _ => SimplexCategory.δ (1 : Fin 3)
  have h1 : IsCoCartesianEdge TypeFam.proj ((TypeFam.deltaFst 1).app _
      (pointAlg.app _ (ComposableArrows.mk₁ g.op))) :=
    isCoCartesianEdge_app_of_isPullback TypeFam.index (TypeFam.isPullback_deltaProj 1)
      (inferInstance : IsSymmetricMonoidal TypeFam.proj).isCoCartesianFibration
      (h.2 _ (isCoCartesianEdge_id _))
  rw [show (TypeFam.deltaFst 1).app (op ⦋1⦌) (pointAlg.app (op ⦋1⦌) (ComposableArrows.mk₁ g.op)) =
      _ from (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g.op))
        (TypeFam.constMap_fst (TypeFam.isPullback_deltaProj 1) PUnit (𝟭 _))).trans
        (nerveMap_app_mk₁ _ g.op)] at h1
  let cell (c : Fin 2) : Fin (DeltaN.numCells fun _ : Fin 1 => ⦋2⦌) :=
    DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => c
  have hg : DeltaN.IsActive g := fun _ => ⟨rfl, rfl⟩
  have hsub : Subsingleton (Fin (DeltaN.numCells fun _ : Fin 1 => ⦋1⦌)) :=
    ⟨fun a b => Fin.ext (by
      have ha := a.isLt
      have hb := b.isLt
      have : DeltaN.numCells (fun _ : Fin 1 => ⦋1⦌) = 1 := rfl
      omega)⟩
  have himg : ∀ c, ∃ d, (DeltaN.cut.{1} 1).map g.op (cell c) = some d := fun c =>
    Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive hg _)
  obtain ⟨d, hd⟩ := himg 0
  obtain ⟨d', hd'⟩ := himg 1
  obtain rfl : d' = d := hsub.elim _ _
  obtain ⟨x, -, hu⟩ := TypeFam.existsUnique_of_isCoCartesianEdge _ h1 ⟨d', PUnit.unit⟩
  have hmap : ∀ c, (DeltaN.cut.{1} 1).map g.op (cell c) = some d' →
      ((TypeFam.constFam (DeltaN.cut.{1} 1) PUnit).map g.op).1.2 ⟨cell c, PUnit.unit⟩ =
        some ⟨d', PUnit.unit⟩ := fun c hc =>
    congrArg (fun o => Option.map (fun i => (⟨i, PUnit.unit⟩ :
      ((TypeFam.constFam (DeltaN.cut.{1} 1) PUnit).obj (op (DeltaN.of fun _ => ⦋1⦌))).total)) o) hc
  have h2 := congrArg Sigma.fst ((hu ⟨cell 0, PUnit.unit⟩ (hmap 0 hd)).trans
    (hu ⟨cell 1, PUnit.unit⟩ (hmap 1 hd')).symm)
  exact absurd (congrFun ((DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌)).injective h2) 0) (by decide)

/-! ### The two actions -/

/-- An object is an object `a` of `A` with a coCartesian edge to `f a` whose source lies over
the base of `a` with the marked last vertex added. -/
theorem objects_left {f : A ⟶ B} (hf : f ≫ q = p)
    (z : (leftModuleOfFunctor q f) _⦋0⦌) :
    IsCoCartesianEdge q (ihomEdge (onVertices (leftModuleOfFunctor.arrow q f) z)) ∧
      onVertices (leftModuleOfFunctor.arrow q f ≫ arrowEnd B 1) z =
        onVertices f (onVertices (leftModuleOfFunctor.toAlgebra q f) z) ∧
      onVertices q (onVertices (leftModuleOfFunctor.source q f) z) =
        onVertices NDelta.addMarked
          (onVertices p (onVertices (leftModuleOfFunctor.toAlgebra q f) z)) := by
  have hw : leftModuleOfFunctor.toAlgebra q f ≫ f =
      pullback.snd _ _ ≫ selfTensored.toOperad q := pullback.condition
  refine ⟨selfTensored.isCoCartesianEdge_vertex
      ((pullback.snd f (selfTensored.toOperad q)).app _ z),
    congrArg (fun φ => φ.app _ z) hw.symm, congrArg (fun φ => φ.app _ z) (?_ :
      leftModuleOfFunctor.source q f ≫ q =
        leftModuleOfFunctor.toAlgebra q f ≫ p ≫ NDelta.addMarked)⟩
  rw [← hf, leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp,
    selfTensored.toBase]
  simp only [← Category.assoc]
  rw [hw]

/-- The same for the action from the right, with the marked first vertex. -/
theorem objects_right {f : A ⟶ B} (hf : f ≫ q = p)
    (z : (rightModuleOfFunctor q f) _⦋0⦌) :
    IsCoCartesianEdge q (ihomEdge (onVertices (rightModuleOfFunctor.arrow q f) z)) ∧
      onVertices (rightModuleOfFunctor.arrow q f ≫ arrowEnd B 1) z =
        onVertices f (onVertices (rightModuleOfFunctor.toAlgebra q f) z) ∧
      onVertices q (onVertices (rightModuleOfFunctor.source q f) z) =
        onVertices NDelta.addMarkedFirst
          (onVertices p (onVertices (rightModuleOfFunctor.toAlgebra q f) z)) := by
  have hw : rightModuleOfFunctor.toAlgebra q f ≫ f =
      pullback.snd _ _ ≫ rightSelfTensored.toOperad q := pullback.condition
  refine ⟨rightSelfTensored.isCoCartesianEdge_vertex
      ((pullback.snd f (rightSelfTensored.toOperad q)).app _ z),
    congrArg (fun φ => φ.app _ z) hw.symm, congrArg (fun φ => φ.app _ z) (?_ :
      rightModuleOfFunctor.source q f ≫ q =
        rightModuleOfFunctor.toAlgebra q f ≫ p ≫ NDelta.addMarkedFirst)⟩
  rw [← hf, rightModuleOfFunctor.source, Category.assoc, rightSelfTensored.source_comp,
    rightSelfTensored.toBase]
  simp only [← Category.assoc]
  rw [hw]

/-- Through a monoidal functor, `B` is fibred over `A` and over the base: the map to `A` is an
isofibration, the composite to the base a coCartesian fibration, and an edge is coCartesian exactly
when its family of `A` and its marked source in `B` are. -/
theorem isCoCartesianFibration_left {f : A ⟶ B} (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsIsofibration (leftModuleOfFunctor.toAlgebra q f) ∧
      IsCoCartesianFibration (leftModuleOfFunctor.toAlgebra q f ≫ p) ∧
      ∀ e, IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p) e ↔
        IsCoCartesianEdge p ((leftModuleOfFunctor.toAlgebra q f).app _ e) ∧
          IsCoCartesianEdge q ((leftModuleOfFunctor.source q f).app _ e) :=
  ⟨leftModuleOfFunctor.isIsofibration_toAlgebra hp hq, hf.isCoCartesianFibration_module hp hq,
    hf.isCoCartesianEdge_module_iff hp hq⟩

/-- Along the identity the left action is that of `B` on itself. -/
theorem left_id (q : B ⟶ NDelta.{u} 1) :
    ∃ e : leftModuleOfFunctor q (𝟙 B) ≅ (selfTensored q : SSet.{u}),
      e.hom ≫ (selfTensored q).ι = leftModuleOfFunctor.arrow q (𝟙 B) ∧
        e.hom ≫ selfTensored.toOperad q = leftModuleOfFunctor.toAlgebra q (𝟙 B) ∧
        e.hom ≫ selfTensored.source q = leftModuleOfFunctor.source q (𝟙 B) :=
  ⟨asIso (pullback.snd (𝟙 B) (selfTensored.toOperad q)), rfl,
    pullback.condition.symm.trans (Category.comp_id _), rfl⟩

/-- Along the identity the right action is that of `B` on itself. -/
theorem right_id (q : B ⟶ NDelta.{u} 1) :
    ∃ e : rightModuleOfFunctor q (𝟙 B) ≅ (rightSelfTensored q : SSet.{u}),
      e.hom ≫ (rightSelfTensored q).ι = rightModuleOfFunctor.arrow q (𝟙 B) ∧
        e.hom ≫ rightSelfTensored.toOperad q = rightModuleOfFunctor.toAlgebra q (𝟙 B) ∧
        e.hom ≫ rightSelfTensored.source q = rightModuleOfFunctor.source q (𝟙 B) :=
  ⟨asIso (pullback.snd (𝟙 B) (rightSelfTensored.toOperad q)), rfl,
    pullback.condition.symm.trans (Category.comp_id _), rfl⟩

/-- At the base, the edge that forgets the last vertex is an object of the left action and not
of the right one. -/
theorem markedArrow_left_not_right :
    (∃ z, (leftModuleOfFunctor.arrow (𝟙 (NDelta.{u} 1)) (𝟙 _)).app (op ⦋0⦌) z =
        (NDelta.markedArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌)) ∧
      ¬ ∃ z, (rightModuleOfFunctor.arrow (𝟙 (NDelta.{u} 1)) (𝟙 _)).app (op ⦋0⦌) z =
        (NDelta.markedArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) := by
  refine ⟨?_, fun ⟨z, hz⟩ => RightSelfTensoredSanity.markedArrow_not_mem
    (hz ▸ ((pullback.snd (𝟙 _) (rightSelfTensored.toOperad (𝟙 (NDelta.{u} 1)))).app _ z).2)⟩
  have hm : (NDelta.markedArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) ∈
      (selfTensored (𝟙 (NDelta.{u} 1))).obj (op ⦋0⦌) := by
    refine ⟨(vertex_mem_fullSubcomplex_iff _).2 (isCoCartesianEdge_id _), ?_⟩
    change ((ihom (Δ[1] : SSet.{u})).map (𝟙 (NDelta.{u} 1))).app (op ⦋0⦌) _ =
      (NDelta.markedArrow.{u}).app _ ((NDelta.markedArrow.{u} ≫ arrowEnd _ 1).app _ _)
    rw [CategoryTheory.Functor.map_id, NDelta.markedArrow_arrowEnd_one]
    rfl
  obtain ⟨z, -, hz⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (𝟙 _)
    (selfTensored.toOperad (𝟙 (NDelta.{u} 1)))) (Δ := op ⦋0⦌) _ ⟨_, hm⟩ rfl
  exact ⟨z, congrArg Subtype.val hz⟩

/-- At the base, the edge that forgets the first vertex is an object of the right action and not
of the left one. -/
theorem markedFirstArrow_right_not_left :
    (∃ z, (rightModuleOfFunctor.arrow (𝟙 (NDelta.{u} 1)) (𝟙 _)).app (op ⦋0⦌) z =
        (NDelta.markedFirstArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌)) ∧
      ¬ ∃ z, (leftModuleOfFunctor.arrow (𝟙 (NDelta.{u} 1)) (𝟙 _)).app (op ⦋0⦌) z =
        (NDelta.markedFirstArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) := by
  have hm : (NDelta.markedFirstArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) ∈
      (rightSelfTensored (𝟙 (NDelta.{u} 1))).obj (op ⦋0⦌) := by
    refine ⟨(vertex_mem_fullSubcomplex_iff _).2 (isCoCartesianEdge_id _), ?_⟩
    change ((ihom (Δ[1] : SSet.{u})).map (𝟙 (NDelta.{u} 1))).app (op ⦋0⦌) _ =
      (NDelta.markedFirstArrow.{u}).app _
        ((NDelta.markedFirstArrow.{u} ≫ arrowEnd _ 1).app _ _)
    rw [CategoryTheory.Functor.map_id, NDelta.markedFirstArrow_arrowEnd_one]
    rfl
  refine ⟨?_, fun ⟨z, hz⟩ => ?_⟩
  · obtain ⟨z, -, hz⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (𝟙 _)
      (rightSelfTensored.toOperad (𝟙 (NDelta.{u} 1)))) (Δ := op ⦋0⦌) _ ⟨_, hm⟩ rfl
    exact ⟨z, congrArg Subtype.val hz⟩
  · have h0 : (NDelta.markedFirstArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) ∈
        (selfTensored (𝟙 (NDelta.{u} 1))).obj (op ⦋0⦌) := by
      rw [← hz]
      exact ((pullback.snd (𝟙 _) (selfTensored.toOperad (𝟙 (NDelta.{u} 1)))).app _ z).2
    have h : _ = (NDelta.markedArrow.{u}).app (op ⦋0⦌)
        ((arrowEnd _ 1).app _ ((NDelta.markedFirstArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌))) :=
      h0.2
    rw [CategoryTheory.Functor.map_id] at h
    have h' : (NDelta.markedFirstArrow.{u}).app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌) =
        (NDelta.markedArrow.{u}).app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌) :=
      h.trans (congrArg ((NDelta.markedArrow.{u}).app _) (congrArg (fun φ => φ.app (op ⦋0⦌)
        (NDelta.pt fun _ => ⦋0⦌)) NDelta.markedFirstArrow_arrowEnd_one))
    exact RightSelfTensoredSanity.markedArrow_not_mem (h' ▸ hm)

/-- **The types are tensored over the point through the unit.**  Every type is the marked object
of a section of the left action. -/
theorem exists_action (W : Type) :
    ∃ M : NDelta.{1} 1 ⟶ leftModuleOfFunctor types emptyAlg,
      M ≫ leftModuleOfFunctor.toAlgebra types emptyAlg = 𝟙 _ ∧ ∃ X : TypeFam,
        (TypeFam.deltaFst 1).app _ ((leftModuleOfFunctor.source types emptyAlg).app _
          (M.app _ (NDelta.pt fun _ => ⦋0⦌))) = nerveEquiv.symm X ∧
          Nonempty (X.total ≃ W) := by
  obtain ⟨M, hM, X, hX, hW⟩ := LeftModuleObjectSanity.exists_module W
  have hw : 𝟙 _ ≫ emptyAlg = M ≫ selfTensored.toOperad types :=
    (Category.id_comp _).trans hM.comp_toOperad.symm
  refine ⟨pullback.lift (𝟙 _) M hw, pullback.lift_fst _ _ _, X, ?_, hW⟩
  rw [show (leftModuleOfFunctor.source types emptyAlg).app _
      ((pullback.lift (𝟙 _) M hw).app _ (NDelta.pt fun _ => ⦋0⦌)) =
      leftModuleUnderlying types M from congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌))
        (pullback.lift_snd_assoc _ _ hw (selfTensored.source types))]
  exact hX

/-! ### The defining property -/

/-- **Notation 4.2.2.17 for the left action.**  A map into `B`, as left tensored over `A`, is the
same as a map `a` to `A` with a family of coCartesian edges of `B` over the edges that forget the
last vertex, ending at `f ∘ a`. -/
theorem left_universal {f : A ⟶ B} (hf : f ≫ q = p) {K : SSet.{u}} (a : K ⟶ A)
    (k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj B) :
    (∃! g : K ⟶ leftModuleOfFunctor q f, g ≫ leftModuleOfFunctor.toAlgebra q f = a ∧
        g ≫ leftModuleOfFunctor.arrow q f = k) ↔
      k ≫ (ihom (Δ[1] : SSet.{u})).map q = a ≫ p ≫ NDelta.markedArrow ∧
        k ≫ arrowEnd B 1 = a ≫ f ∧ ∀ y, IsCoCartesianEdge q (ihomEdge (k.app _ y)) := by
  subst hf
  constructor
  · rintro ⟨g, ⟨rfl, rfl⟩, -⟩
    have hw : leftModuleOfFunctor.toAlgebra q f ≫ f =
        pullback.snd _ _ ≫ selfTensored.toOperad q := pullback.condition
    refine ⟨?_, ?_, fun y => selfTensored.isCoCartesianEdge_vertex
      ((pullback.snd f (selfTensored.toOperad q)).app _ (g.app _ y))⟩
    · simp only [leftModuleOfFunctor.arrow, Category.assoc]
      rw [selfTensored.ι_map, selfTensored.toBase, Category.assoc, reassoc_of% hw]
    · rw [Category.assoc g (leftModuleOfFunctor.toAlgebra q f), hw]
      rfl
  · rintro ⟨h₁, h₂, h₃⟩
    have hle := selfTensored.range_le k
      (by rw [h₁, reassoc_of% h₂]; simp only [Category.assoc]) h₃
    have hw : a ≫ f = Subcomplex.lift k hle ≫ selfTensored.toOperad q := by
      rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, h₂]
    refine ⟨pullback.lift a (Subcomplex.lift k hle) hw, ⟨pullback.lift_fst _ _ _, ?_⟩, ?_⟩
    · rw [leftModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]
    · rintro g ⟨hg₁, hg₂⟩
      refine pullback.hom_ext (hg₁.trans (pullback.lift_fst _ _ _).symm) ?_
      rw [pullback.lift_snd, ← cancel_mono (selfTensored q).ι, Category.assoc, Subcomplex.lift_ι]
      exact hg₂

/-- **The same for the right action**, with the first vertex forgotten. -/
theorem right_universal {f : A ⟶ B} (hf : f ≫ q = p) {K : SSet.{u}} (a : K ⟶ A)
    (k : K ⟶ (ihom (Δ[1] : SSet.{u})).obj B) :
    (∃! g : K ⟶ rightModuleOfFunctor q f, g ≫ rightModuleOfFunctor.toAlgebra q f = a ∧
        g ≫ rightModuleOfFunctor.arrow q f = k) ↔
      k ≫ (ihom (Δ[1] : SSet.{u})).map q = a ≫ p ≫ NDelta.markedFirstArrow ∧
        k ≫ arrowEnd B 1 = a ≫ f ∧ ∀ y, IsCoCartesianEdge q (ihomEdge (k.app _ y)) := by
  subst hf
  constructor
  · rintro ⟨g, ⟨rfl, rfl⟩, -⟩
    have hw : rightModuleOfFunctor.toAlgebra q f ≫ f =
        pullback.snd _ _ ≫ rightSelfTensored.toOperad q := pullback.condition
    refine ⟨?_, ?_, fun y => rightSelfTensored.isCoCartesianEdge_vertex
      ((pullback.snd f (rightSelfTensored.toOperad q)).app _ (g.app _ y))⟩
    · simp only [rightModuleOfFunctor.arrow, Category.assoc]
      rw [rightSelfTensored.ι_map, rightSelfTensored.toBase, Category.assoc, reassoc_of% hw]
    · rw [Category.assoc g (rightModuleOfFunctor.toAlgebra q f), hw]
      rfl
  · rintro ⟨h₁, h₂, h₃⟩
    have hle := rightSelfTensored.range_le k
      (by rw [h₁, reassoc_of% h₂]; simp only [Category.assoc]) h₃
    have hw : a ≫ f = Subcomplex.lift k hle ≫ rightSelfTensored.toOperad q := by
      rw [rightSelfTensored.toOperad, Subcomplex.lift_ι_assoc, h₂]
    refine ⟨pullback.lift a (Subcomplex.lift k hle) hw, ⟨pullback.lift_fst _ _ _, ?_⟩, ?_⟩
    · rw [rightModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]
    · rintro g ⟨hg₁, hg₂⟩
      refine pullback.hom_ext (hg₁.trans (pullback.lift_fst _ _ _).symm) ?_
      rw [pullback.lift_snd, ← cancel_mono (rightSelfTensored q).ι, Category.assoc,
        Subcomplex.lift_ι]
      exact hg₂

/-! ### The action from the right -/

/-- Through a monoidal functor `B` is right tensored over `A`: the map to `A` is an isofibration,
the composite to the base a coCartesian fibration, and an edge is coCartesian exactly when its
family of `A` and its marked source in `B` are. -/
theorem isCoCartesianFibration_right {f : A ⟶ B} (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsIsofibration (rightModuleOfFunctor.toAlgebra q f) ∧
      IsCoCartesianFibration (rightModuleOfFunctor.toAlgebra q f ≫ p) ∧
      ∀ e, IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f ≫ p) e ↔
        IsCoCartesianEdge p ((rightModuleOfFunctor.toAlgebra q f).app _ e) ∧
          IsCoCartesianEdge q ((rightModuleOfFunctor.source q f).app _ e) :=
  ⟨FurtherTheory.ModuleReversal.isIsofibration_toAlgebra hf hp hq,
    FurtherTheory.ModuleReversal.isCoCartesianFibration_module hf hp hq,
    FurtherTheory.ModuleReversal.isCoCartesianEdge_module_iff hf hp hq⟩

/-- **The right action of `A` on `B` is the left action of the reverse of `A` on the reverse of
`B`**: the two simplicial sets are isomorphic over `A`, compatibly with the marked source. -/
theorem right_eq_left_reversed (q : B ⟶ NDelta.{u} 1) (f : A ⟶ B) :
    ∃ e : rightModuleOfFunctor q f ≅ leftModuleOfFunctor (reversedMonoidal q) f,
      e.hom ≫ leftModuleOfFunctor.toAlgebra _ f = rightModuleOfFunctor.toAlgebra q f ∧
        e.hom ≫ leftModuleOfFunctor.source _ f = rightModuleOfFunctor.source q f := by
  suffices h : ∀ S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex,
      S = selfTensored (reversedMonoidal q) →
        ∃ e : pullback f (S.ι ≫ arrowEnd B 1) ≅ leftModuleOfFunctor (reversedMonoidal q) f,
          e.hom ≫ leftModuleOfFunctor.toAlgebra _ f = pullback.fst _ _ ∧
            e.hom ≫ leftModuleOfFunctor.source _ f =
              pullback.snd _ _ ≫ S.ι ≫ arrowEnd B 0 from
    h _ (FurtherTheory.ModuleReversal.rightSelfTensored_eq_selfTensored q)
  rintro S rfl
  exact ⟨Iso.refl _, Category.id_comp _, Category.id_comp _⟩

/-! ### Every weak enrichment -/

section weakEnrichment

open FurtherTheory.WeakEnrichment

variable {O : SSet.{u}}

/-- **Notation 4.2.2.17 for every weak enrichment.**  Let `r : O ⟶ LM^⊗` be a fibration of
infinity-operads.  The simplicial set `M^⊛` of the inert edges of `O` over the edges
`([n], 0) ⟶ ([n], 1)` is the construction for the inclusion of the part of `O` over
`N(Δᵒᵖ × {1})`, which is the monoidal infinity-category of `r`, in the part over `N(Δᵒᵖ × [1])`.
The map to the monoidal infinity-category is the source's, and the inert edges are kept. -/
theorem weakEnrichment_left {r : O ⟶ lmNerve.{u}} (hr : IsFibrationOfOperads lmProj r) :
    ∃ e : (lmNaturalInert r : SSet.{u}) ≅ leftModuleOfFunctor (totalMap r) (algebraInclusion r),
      e.hom ≫ leftModuleOfFunctor.toAlgebra _ _ = toAlgebraPart r ∧
        e.hom ≫ leftModuleOfFunctor.arrow _ _ ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst r lcutGammaNerve) = arrowPart r :=
  ⟨moduleIso hr, toModule_toAlgebra hr, toModule_moduleArrow hr⟩

/-- **Every weak enrichment from the right.**  The same for a fibration of infinity-operads
`r : O ⟶ RM^⊗`, which is one over `LM^⊗` by the isomorphism that reverses orders. -/
theorem weakEnrichment_right {r : O ⟶ rmNerve.{u}} (hr : IsFibrationOfOperads rmProj r) :
    ∃ e : (lmNaturalInert (r ≫ rmRevLM) : SSet.{u}) ≅ rightModuleOfFunctor
        (reversedMonoidal (totalMap (r ≫ rmRevLM))) (algebraInclusion (r ≫ rmRevLM)),
      e.hom ≫ rightModuleOfFunctor.toAlgebra _ _ = toAlgebraPart (r ≫ rmRevLM) ∧
        e.hom ≫ rightModuleOfFunctor.arrow _ _ ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst (r ≫ rmRevLM) lcutGammaNerve) =
          arrowPart (r ≫ rmRevLM) := by
  have hr' := isFibrationOfOperads_rmRevLM hr
  obtain ⟨e, h₁, h₂⟩ := exists_rightModuleOfFunctor_iso (totalMap (r ≫ rmRevLM))
    (algebraInclusion (r ≫ rmRevLM))
  refine ⟨moduleIso hr' ≪≫ e, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, h₁]
    exact toModule_toAlgebra hr'
  · rw [Iso.trans_hom, Category.assoc, reassoc_of% h₂]
    exact toModule_moduleArrow hr'

open MonoidalClosed (uncurry)

/-- **The universal property of Notation 4.2.2.17, for every weak enrichment.**  A map from `K` over
`N(Δᵒᵖ)` to the construction for the part of `O` over `N(Δᵒᵖ × {1})` is a map from `Δ[1] × K` to `O`
over `LM^⊗` that is inert at every vertex of `K`. -/
theorem weakEnrichment_left_universal {r : O ⟶ lmNerve.{u}} (hr : IsFibrationOfOperads lmProj r)
    {K : SSet.{u}} (κ : K ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ))
    (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ O) :
    (∃! g : K ⟶ leftModuleOfFunctor (totalMap r) (algebraInclusion r),
        g ≫ moduleBase r = κ ∧ uncurry (g ≫ moduleArrow r) = H) ↔
      H ≫ r = (Δ[1] : SSet.{u}) ◁ κ ≫ intervalTimesDeltaOp ≫ lcutGammaNerve ∧
        ∀ k : K _⦋0⦌, IsInertOver (r ≫ lmProj)
          (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) ≫ H)) :=
  existsUnique_module hr κ H

/-- **The same from the right**, for a fibration of infinity-operads `r : O ⟶ RM^⊗`. -/
theorem weakEnrichment_right_universal {r : O ⟶ rmNerve.{u}} (hr : IsFibrationOfOperads rmProj r)
    {K : SSet.{u}} (κ : K ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ))
    (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ O) :
    (∃! g : K ⟶ rightModuleOfFunctor (reversedMonoidal (totalMap (r ≫ rmRevLM)))
          (algebraInclusion (r ≫ rmRevLM)),
        g ≫ rightModuleBase r = κ ∧ uncurry (g ≫ rightModuleArrow r) = H) ↔
      H ≫ r = (Δ[1] : SSet.{u}) ◁ κ ≫ intervalTimesDeltaOp ≫ lcutGammaNerve ≫ lmRevRM ∧
        ∀ k : K _⦋0⦌, IsInertOver (r ≫ rmProj)
          (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) ≫ H)) :=
  existsUnique_rightModule hr κ H

open FurtherNotions.MarkedColour in
/-- **A weak enrichment from the right as a part of an action.**  Without its colours `O` lies over
`N(Δᵒᵖ)`, and its algebra part acts on it from the right.  The simplicial set `M^⊛` of the inert
edges of `O` that forget a first entry, of the colour of the module, is the full part of this action
on the objects whose marked entry has that colour. -/
theorem weakEnrichment_right_part {r : O ⟶ rmNerve.{u}} (hr : IsFibrationOfOperads rmProj r) :
    ∃ (M : (rightModuleOfFunctor (planarProj r) (planarInclusion r)).Subcomplex)
      (e : (FurtherTheory.RightCut.inertMarkedEdges r : SSet.{u}) ≅ (M : SSet.{u})),
      M = moduleColoured r ∧ e.hom ≫ M.ι ≫ planarArrow r = inertArrow r ∧
        e.hom ≫ M.ι ≫ planarBase r = inertBase r :=
  have ⟨e, h⟩ := exists_iso_moduleColoured hr
  ⟨moduleColoured r, e, rfl, h⟩

end weakEnrichment

/-! ### The underlying infinity-category and the modules -/

/-- **Tensored infinity-categories.**  Through a monoidal functor `B` is left tensored over `A`
and, for the reverses, right tensored: over `[n]` the family of `A` and the marked object form an
equivalence with the product of the families of `A` and the underlying infinity-category. -/
theorem isLeftTensored [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q] {f : A ⟶ B}
    (hf : IsMonoidalFunctor p q f) :
    IsLeftTensored p (leftModuleOfFunctor.toAlgebra q f) ∧
      IsLeftTensored (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f) :=
  ⟨FurtherTheory.LeftTensored.isLeftTensored_leftModuleOfFunctor hp hq hf,
    FurtherTheory.FunctorBar.isLeftTensored_rightModuleOfFunctor hp hq hf⟩

/-- The pair of the values in the other order: `(x, y) ↦ (G y, F x)`. -/
noncomputable abbrev swap {X Y Z W : SSet.{u}} (F : X ⟶ Z) (G : Y ⟶ W) : X ⊗ Y ⟶ W ⊗ Z :=
  lift (snd X Y ≫ G) (fst X Y ≫ F)

/-- **`a` acts from the left by `f a ⊗ b`.**  The marked source identifies the objects over the
empty family with the underlying infinity-category of `B`, and there every action functor is the
tensor product of `B` with the first variable in `A`. -/
theorem isActionFunctor_left [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q] {f : A ⟶ B}
    (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
        deltaUnderlying 1 q),
      Restricts f F ∧ Restricts (leftModuleOfFunctor.source q f) S ∧ IsEquivalence S ∧
        ∀ T P, IsActionFunctor p (leftModuleOfFunctor.toAlgebra q f) T → IsMonoidalProduct q P →
          AreNaturallyEquivalent (T ≫ S) ((F ⊗ₘ S) ≫ P) :=
  FurtherTheory.ModuleReversal.exists_left_formula hp hq hf

/-- **`a` acts from the right by `b ⊗ f a`**, as an action of the reverse of `A` from the left. -/
theorem isActionFunctor_right [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q] {f : A ⟶ B}
    (hf : IsMonoidalFunctor p q f) :
    ∃ (F : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (S : (tensoredUnderlying (reversedMonoidal p)
        (rightModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q),
      Restricts f F ∧ Restricts (rightModuleOfFunctor.source q f) S ∧ IsEquivalence S ∧
        ∀ T P, IsActionFunctor (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f) T →
          IsMonoidalProduct q P → AreNaturallyEquivalent (T ≫ S) (swap F S ≫ P) :=
  FurtherTheory.ModuleReversal.exists_right_formula hp hq hf

/-- **Lemma 4.2.2.20 for the left action.**  Through a monoidal functor the map to `A` is a locally
coCartesian fibration: an edge out of the image of `x` has a locally coCartesian lift out of `x`. -/
theorem exists_isLocallyCoCartesianEdge_left [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q]
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f) (x : (leftModuleOfFunctor q f) _⦋0⦌) {a : A _⦋0⦌}
    (φ : Edge (onVertices (leftModuleOfFunctor.toAlgebra q f) x) a) :
    ∃ y, ∃ e : Edge x y, onEdges (leftModuleOfFunctor.toAlgebra q f) e.edge = φ.edge ∧
      IsLocallyCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f) e.edge := by
  obtain ⟨e, h₁, h₂, h₃⟩ := FurtherTheory.LeftTensored.exists_isLocallyCoCartesianEdge
    (isLeftTensored hf).1 x φ.edge φ.src_eq
  exact ⟨_, Edge.mk e h₁ rfl, h₂, h₃⟩

/-- **And for the right action.** -/
theorem exists_isLocallyCoCartesianEdge_right [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q]
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f) (x : (rightModuleOfFunctor q f) _⦋0⦌) {a : A _⦋0⦌}
    (φ : Edge (onVertices (rightModuleOfFunctor.toAlgebra q f) x) a) :
    ∃ y, ∃ e : Edge x y, onEdges (rightModuleOfFunctor.toAlgebra q f) e.edge = φ.edge ∧
      IsLocallyCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f) e.edge := by
  obtain ⟨e, h₁, h₂, h₃⟩ := FurtherTheory.LeftTensored.exists_isLocallyCoCartesianEdge
    (isLeftTensored hf).2 x φ.edge φ.src_eq
  exact ⟨_, Edge.mk e h₁ rfl, h₂, h₃⟩

/-- **Remark 4.2.2.21 for the left action.**  An edge `e` is locally coCartesian over `A` exactly
when its composite `d` with the projection `ρ` of its end to the marked entry is coCartesian over
the base: over `α : [m] → [n]` the marked entry is multiplied by the entries after `α m`. -/
theorem isLocallyCoCartesianEdge_left_iff [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q]
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f) {x y z : (leftModuleOfFunctor q f) _⦋0⦌}
    {e : Edge x y} {ρ : Edge y z} {d : Edge x z} (t : Edge.CompStruct e ρ d) (m : ℕ)
    (hρ : IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p) ρ.edge)
    (hm : (leftModuleOfFunctor.toAlgebra q f ≫ p).app _ ρ.edge = (NDelta.lastVertexEdge m).edge) :
    IsLocallyCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f) e.edge ↔
      IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p) d.edge :=
  FurtherTheory.LeftTensored.isLocallyCoCartesianEdge_iff (isLeftTensored hf).1 t m hρ hm

/-- **And for the right action**, over the reverse of `A`. -/
theorem isLocallyCoCartesianEdge_right_iff [hp : IsDeltaMonoidal 1 p] [hq : IsDeltaMonoidal 1 q]
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f) {x y z : (rightModuleOfFunctor q f) _⦋0⦌}
    {e : Edge x y} {ρ : Edge y z} {d : Edge x z} (t : Edge.CompStruct e ρ d) (m : ℕ)
    (hρ : IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f ≫ reversedMonoidal p) ρ.edge)
    (hm : (rightModuleOfFunctor.toAlgebra q f ≫ reversedMonoidal p).app _ ρ.edge =
      (NDelta.lastVertexEdge m).edge) :
    IsLocallyCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f) e.edge ↔
      IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f ≫ reversedMonoidal p) d.edge :=
  FurtherTheory.LeftTensored.isLocallyCoCartesianEdge_iff (isLeftTensored hf).2 t m hρ hm

/-- **Left modules.**  A map from `N(Δᵒᵖ)` into `B`, as left tensored over `A`, is a left module
exactly when its family of `A` is an algebra and the inclusions of intervals that keep the last
vertex go to coCartesian edges of the marked families of `B`. -/
theorem isLeftModule_left {f : A ⟶ B} (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (F : NDelta.{u} 1 ⟶ leftModuleOfFunctor q f) :
    IsLeftModule p (leftModuleOfFunctor.toAlgebra q f) F ↔
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) p (F ≫ leftModuleOfFunctor.toAlgebra q f) ∧
        ∀ e, NDelta.IsLastVertexEdge e →
          IsCoCartesianEdge q ((F ≫ leftModuleOfFunctor.source q f).app _ e) :=
  ⟨fun h => ⟨h.isAlgebra, fun e he =>
      ((hf.isCoCartesianEdge_module_iff hp hq _).1 (h.isCoCartesianEdge e he)).2⟩,
    fun h => ⟨h.1, fun e he => (hf.isCoCartesianEdge_module_iff hp hq _).2
      ⟨h.1.2 e (isCoCartesianEdge_id e) he.1, h.2 e he⟩⟩⟩

/-- **Restriction along `f`.**  A left module over an algebra `a` of `A` in `B`, as left tensored
over `A` through `f`, is a left module over the algebra `f a` in `B`. -/
theorem isLeftModule_left_iff_isLeftModuleObject [hB : IsDeltaMonoidal 1 q] {f : A ⟶ B}
    (hf : IsMonoidalFunctor p q f) (hp : IsCoCartesianFibration p)
    (F : NDelta.{u} 1 ⟶ leftModuleOfFunctor q f) :
    IsLeftModule p (leftModuleOfFunctor.toAlgebra q f) F ↔
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) p (F ≫ leftModuleOfFunctor.toAlgebra q f) ∧
        IsLeftModuleObject q (F ≫ leftModuleOfFunctor.toAlgebra q f ≫ f)
          (F ≫ pullback.snd f (selfTensored.toOperad q)) := by
  have hq := hB.isCoCartesianFibration
  rw [isLeftModule_left hf hp hq]
  refine and_congr_right fun hA => ⟨fun h => ⟨⟨?_, fun e he hi => hf.2 _ (hA.2 e he hi)⟩, ?_,
    fun e he => selfTensored.isCoCartesianEdge_toBase hq (h e he)⟩,
    fun h e he => selfTensored.isCoCartesianEdge_source hq (h.isCoCartesianEdge e he)⟩
  · rw [Category.assoc, Category.assoc, hf.1, ← Category.assoc]
    exact hA.1
  · rw [Category.assoc, ← pullback.condition]
    rfl

/-- **Right modules.**  The same for the right action: a right module is a left module for the
reversed monoidal infinity-categories. -/
theorem isLeftModule_right {f : A ⟶ B} (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (F : NDelta.{u} 1 ⟶ rightModuleOfFunctor q f) :
    IsLeftModule (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f) F ↔
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) (reversedMonoidal p) (F ≫ rightModuleOfFunctor.toAlgebra q f) ∧
        ∀ e, NDelta.IsLastVertexEdge e →
          IsCoCartesianEdge q ((F ≫ rightModuleOfFunctor.source q f).app _ e) := by
  have key : ∀ e, IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f ≫ reversedMonoidal p) e ↔
      IsCoCartesianEdge (reversedMonoidal p) ((rightModuleOfFunctor.toAlgebra q f).app _ e) ∧
        IsCoCartesianEdge q ((rightModuleOfFunctor.source q f).app _ e) := fun e => by
    rw [reversedMonoidal, ← Category.assoc]
    exact (FurtherTheory.ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff _ _).trans
      ((FurtherTheory.ModuleReversal.isCoCartesianEdge_module_iff hf hp hq e).trans (and_congr_left'
        (FurtherTheory.ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff p _).symm))
  exact ⟨fun h => ⟨h.isAlgebra, fun e he => ((key _).1 (h.isCoCartesianEdge e he)).2⟩,
    fun h => ⟨h.1, fun e he => (key _).2 ⟨h.1.2 e (isCoCartesianEdge_id e) he.1, h.2 e he⟩⟩⟩

/-- **Restriction along `f` for right modules.**  A right module over an algebra `a` of `A` in `B`,
as right tensored over `A` through `f`, is a right module over `f a` in `B`, with the same edges. -/
theorem isLeftModule_right_iff_isLeftModuleObject [IsDeltaMonoidal 1 (reversedMonoidal q)]
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f) (hp : IsCoCartesianFibration p)
    (F : NDelta.{u} 1 ⟶ rightModuleOfFunctor q f) :
    IsLeftModule (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f) F ↔
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) (reversedMonoidal p) (F ≫ rightModuleOfFunctor.toAlgebra q f) ∧
        ∃ G : NDelta.{u} 1 ⟶ (selfTensored (reversedMonoidal q) : SSet.{u}),
          G ≫ (selfTensored (reversedMonoidal q)).ι = F ≫ rightModuleOfFunctor.arrow q f ∧
            IsLeftModuleObject (reversedMonoidal q)
              (F ≫ rightModuleOfFunctor.toAlgebra q f ≫ f) G := by
  suffices h : ∀ R : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex,
      R = selfTensored (reversedMonoidal q) → ∀ F : NDelta.{u} 1 ⟶ pullback f (R.ι ≫ arrowEnd B 1),
        IsLeftModule (reversedMonoidal p) (pullback.fst _ _) F ↔
          IsDeltaAlg (𝟙 (NDelta.{u} 1)) (reversedMonoidal p) (F ≫ pullback.fst _ _) ∧
            ∃ G : NDelta.{u} 1 ⟶ (selfTensored (reversedMonoidal q) : SSet.{u}),
              G ≫ (selfTensored (reversedMonoidal q)).ι = F ≫ pullback.snd _ _ ≫ R.ι ∧
                IsLeftModuleObject (reversedMonoidal q) (F ≫ pullback.fst _ _ ≫ f) G from
    h _ (FurtherTheory.ModuleReversal.rightSelfTensored_eq_selfTensored q) F
  rintro _ rfl F
  refine (isLeftModule_left_iff_isLeftModuleObject
    (FurtherTheory.ModuleReversal.isMonoidalFunctor_reversed hf)
    (FurtherTheory.ModuleReversal.isCoCartesianFibration_reversedMonoidal hp) F).trans
      (and_congr_right fun _ => ⟨fun h => ⟨_, Category.assoc _ _ _, h⟩, ?_⟩)
  rintro ⟨G, hG, h⟩
  obtain rfl : G = F ≫ pullback.snd _ _ :=
    (cancel_mono (selfTensored (reversedMonoidal q)).ι).1 (hG.trans (Category.assoc _ _ _).symm)
  exact h

/-! ### A base with a further coordinate -/

/-- In the product of the base with the interval `0 ≤ 1` the marked family and the family of the
algebra lie at the same end: forgetting the marked entry does not move along the interval. -/
theorem objects_left_interval (z : (leftModuleOfFunctor
      (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2))) (𝟙 _)) _⦋0⦌) :
    (((leftModuleOfFunctor.source (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
        (𝟙 _)).app _ z).obj 0).2 =
      (((leftModuleOfFunctor.toAlgebra (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
        (𝟙 _)).app _ z).obj 0).2 := by
  let q₂ := nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2))
  let s := (pullback.snd (𝟙 _) (selfTensored.toOperad q₂)).app (op ⦋0⦌) z
  have hw : (leftModuleOfFunctor.toAlgebra q₂ (𝟙 _)).app _ z = (arrowEnd _ 1).app _ s.1 :=
    congrArg (fun φ : leftModuleOfFunctor q₂ (𝟙 _) ⟶ _ => φ.app (op ⦋0⦌) z)
      ((Category.comp_id _).symm.trans
        (pullback.condition (f := 𝟙 _) (g := selfTensored.toOperad q₂)))
  obtain ⟨X, Y, φ, hφ⟩ := ComposableArrows.mk₁_surjective (ihomEdge s.1)
  have h : IsCoCartesianEdge q₂ (ihomEdge s.1) := selfTensored.isCoCartesianEdge_vertex s
  rw [hφ] at h
  have hX : (leftModuleOfFunctor.source q₂ (𝟙 _)).app _ z = ComposableArrows.mk₀ X :=
    (ihomEdge_δ_one_eq s.1).symm.trans ((congrArg _ hφ).trans (ComposableArrows.ext₀ rfl))
  have hY : (leftModuleOfFunctor.toAlgebra q₂ (𝟙 _)).app _ z = ComposableArrows.mk₀ Y :=
    hw.trans ((ihomEdge_δ_zero_eq s.1).symm.trans
      ((congrArg _ hφ).trans (ComposableArrows.ext₀ rfl)))
  rw [hX, hY]
  exact (ProductInterval.isCoCartesianEdge_fst_iff φ).1 h

/-- The same for the action from the right. -/
theorem objects_right_interval (z : (rightModuleOfFunctor
      (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2))) (𝟙 _)) _⦋0⦌) :
    (((rightModuleOfFunctor.source (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2)))
        (𝟙 _)).app _ z).obj 0).2 =
      (((rightModuleOfFunctor.toAlgebra
        (nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2))) (𝟙 _)).app _ z).obj 0).2 := by
  let q₂ := nerveMap (CategoryTheory.Prod.fst (DeltaN.{0} 1)ᵒᵖ (Fin 2))
  let s := (pullback.snd (𝟙 _) (rightSelfTensored.toOperad q₂)).app (op ⦋0⦌) z
  have hw : (rightModuleOfFunctor.toAlgebra q₂ (𝟙 _)).app _ z = (arrowEnd _ 1).app _ s.1 :=
    congrArg (fun φ : rightModuleOfFunctor q₂ (𝟙 _) ⟶ _ => φ.app (op ⦋0⦌) z)
      ((Category.comp_id _).symm.trans
        (pullback.condition (f := 𝟙 _) (g := rightSelfTensored.toOperad q₂)))
  obtain ⟨X, Y, φ, hφ⟩ := ComposableArrows.mk₁_surjective (ihomEdge s.1)
  have h : IsCoCartesianEdge q₂ (ihomEdge s.1) := rightSelfTensored.isCoCartesianEdge_vertex s
  rw [hφ] at h
  have hX : (rightModuleOfFunctor.source q₂ (𝟙 _)).app _ z = ComposableArrows.mk₀ X :=
    (ihomEdge_δ_one_eq s.1).symm.trans ((congrArg _ hφ).trans (ComposableArrows.ext₀ rfl))
  have hY : (rightModuleOfFunctor.toAlgebra q₂ (𝟙 _)).app _ z = ComposableArrows.mk₀ Y :=
    hw.trans ((ihomEdge_δ_zero_eq s.1).symm.trans
      ((congrArg _ hφ).trans (ComposableArrows.ext₀ rfl)))
  rw [hX, hY]
  exact (ProductInterval.isCoCartesianEdge_fst_iff φ).1 h

/-! ### A monoid acting on another through a homomorphism -/

section monoid

open MonoidNerve

variable {N M : Type u} [Monoid N] [Monoid M]

/-- The map of the monoidal infinity-categories of a homomorphism of monoids. -/
noncomputable abbrev homMap (φ : N →* M) :
    nerve (barFunctor.{u} N).Elements ⟶ nerve (barFunctor.{u} M).Elements :=
  nerveMap
    { obj := fun X => ⟨X.1, fun i => φ (X.2 i)⟩
      map := fun {X Y} g => ⟨g.1, by
        refine funext fun i => Eq.trans ?_ (congrArg φ (congrFun g.2 i))
        change segProd (fun i => φ (X.2 i)) _ _ = φ (segProd X.2 _ _)
        unfold segProd
        rw [map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
        simp only [Function.comp_apply]
        split_ifs <;> simp⟩
      map_id := fun _ => Subtype.ext rfl
      map_comp := fun _ _ => Subtype.ext rfl }

/-- A homomorphism of monoids is a monoidal functor. -/
theorem isMonoidalFunctor_homMap (φ : N →* M) :
    IsMonoidalFunctor (proj N) (proj M) (homMap φ) :=
  ⟨rfl, fun _ _ => isCoCartesianEdge_nerveMap_π _ _⟩

/-- A homomorphism sends the family `z` to the family of the images. -/
theorem homMap_vertex (φ : N →* M) {n : ℕ} (z : Fin n → N) :
    (homMap φ).app _ (vertex N z) = vertex M (fun i => φ (z i)) :=
  nerveMap_app_mk₀ _ _

/-- **The objects of the left action.**  The marked family of an object with the entries `a` is that
of their images, followed by a marked element, which is any element of `M`. -/
theorem left_entries (φ : N →* M) {n : ℕ} (a : Fin n → N)
    (w : (nerve (barFunctor.{u} M).Elements) _⦋0⦌) :
    (∃ x, onVertices (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ)) x = vertex N a ∧
        onVertices (leftModuleOfFunctor.source (proj M) (homMap φ)) x = w) ↔
      ∃ b : M, w = vertex M (Fin.snoc (fun i => φ (a i)) b) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    let s := (pullback.snd (homMap φ) (selfTensored.toOperad (proj M))).app _ x
    have ht : (selfTensored.toOperad (proj M)).app _ s = vertex M fun i => φ (a i) :=
      (congrArg (fun ψ : leftModuleOfFunctor (proj M) (homMap φ) ⟶ _ => ψ.app (op ⦋0⦌) x)
        (pullback.condition (f := homMap φ) (g := selfTensored.toOperad (proj M)))).symm.trans
          ((congrArg ((homMap φ).app _) hx).trans (homMap_vertex φ a))
    have hb : (selfTensored.toBase (proj M)).app _ s = NDelta.pt fun _ => ⦋n⦌ :=
      (congrArg ((proj M).app _) ht).trans (proj_vertex M _)
    obtain ⟨z, hz⟩ := exists_eq_vertex M (n := n + 1)
      (v := (selfTensored.source (proj M)).app _ s) (by
        rw [← NatTrans.comp_app_apply, selfTensored.source_comp, NatTrans.comp_app_apply, hb]
        exact (nerveMap_app_mk₀ DeltaN.addMarked.{u}.op _).trans (ComposableArrows.ext₀ rfl))
    refine ⟨z (Fin.last n), hz.trans (congrArg (vertex M) ?_)⟩
    rw [← vertex_injective M ((selfTensored_target M s hb hz).symm.trans ht)]
    exact (Fin.snoc_init_self z).symm
  · rintro ⟨b, rfl⟩
    obtain ⟨s, hs₁, hs₂⟩ := FurtherTheory.MonoidObjects.exists_selfTensored M
      (Fin.snoc (α := fun _ => M) (fun i => φ (a i)) b)
    obtain ⟨x, hx₁, hx₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (homMap φ)
      (selfTensored.toOperad (proj M))) (Δ := op ⦋0⦌) (vertex N a) s (by
        rw [homMap_vertex, selfTensored_target M s hs₁ hs₂]
        simp)
    exact ⟨x, hx₁, (congrArg ((selfTensored.source (proj M)).app _) hx₂).trans hs₂⟩

/-- **The objects of the right action.**  The same, with the marked element first. -/
theorem right_entries (φ : N →* M) {n : ℕ} (a : Fin n → N)
    (w : (nerve (barFunctor.{u} M).Elements) _⦋0⦌) :
    (∃ x, onVertices (rightModuleOfFunctor.toAlgebra (proj M) (homMap φ)) x = vertex N a ∧
        onVertices (rightModuleOfFunctor.source (proj M) (homMap φ)) x = w) ↔
      ∃ b : M, w = vertex M (Fin.cons b fun i => φ (a i)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    let s := (pullback.snd (homMap φ) (rightSelfTensored.toOperad (proj M))).app _ x
    have ht : (rightSelfTensored.toOperad (proj M)).app _ s = vertex M fun i => φ (a i) :=
      (congrArg (fun ψ : rightModuleOfFunctor (proj M) (homMap φ) ⟶ _ => ψ.app (op ⦋0⦌) x)
        (pullback.condition (f := homMap φ) (g := rightSelfTensored.toOperad (proj M)))).symm.trans
          ((congrArg ((homMap φ).app _) hx).trans (homMap_vertex φ a))
    have hb : (rightSelfTensored.toBase (proj M)).app _ s = NDelta.pt fun _ => ⦋n⦌ :=
      (congrArg ((proj M).app _) ht).trans (proj_vertex M _)
    obtain ⟨z, hz⟩ := exists_eq_vertex M (n := n + 1)
      (v := (rightSelfTensored.source (proj M)).app _ s) (by
        rw [← NatTrans.comp_app_apply, rightSelfTensored.source_comp, NatTrans.comp_app_apply, hb]
        exact (nerveMap_app_mk₀ DeltaN.addMarkedFirst.{u}.op _).trans (ComposableArrows.ext₀ rfl))
    refine ⟨z 0, hz.trans (congrArg (vertex M) ?_)⟩
    rw [← vertex_injective M
      ((FurtherTheory.MonoidObjects.rightSelfTensored_target M s hb hz).symm.trans ht)]
    exact (Fin.cons_self_tail z).symm
  · rintro ⟨b, rfl⟩
    obtain ⟨s, hs₁, hs₂⟩ := FurtherTheory.MonoidObjects.exists_rightSelfTensored M
      (Fin.cons (α := fun _ => M) b fun i => φ (a i))
    obtain ⟨x, hx₁, hx₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (homMap φ)
      (rightSelfTensored.toOperad (proj M))) (Δ := op ⦋0⦌) (vertex N a) s (by
        rw [homMap_vertex, FurtherTheory.MonoidObjects.rightSelfTensored_target M s hs₁ hs₂]
        simp)
    exact ⟨x, hx₁, (congrArg ((rightSelfTensored.source (proj M)).app _) hx₂).trans hs₂⟩

/-- **A monoid acts through `φ` by multiplication on the left.**  Over the map `[0] → [1]` at the
vertex `0`, for which both entries multiply, an object with entry `a` and marked element `b` goes to
the marked element `φ a * b`. -/
theorem left_action (φ : N →* M) {a : N} {b c : M}
    {x y : (leftModuleOfFunctor (proj M) (homMap φ)) _⦋0⦌} (e : Edge x y)
    (ha : onVertices (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ)) x = vertex N ![a])
    (hb : onVertices (leftModuleOfFunctor.source (proj M) (homMap φ)) x = vertex M ![c, b])
    (he : onEdges (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) e.edge =
      ComposableArrows.mk₁ (opHom.{u} (SimplexCategory.δ (1 : Fin 2)))) :
    onVertices (leftModuleOfFunctor.source (proj M) (homMap φ)) y = vertex M ![φ a * b] := by
  obtain ⟨b', hb'⟩ := (left_entries φ ![a] _).1 ⟨x, ha, rfl⟩
  have hz := vertex_injective M (hb.symm.trans hb')
  obtain rfl : c = φ a := congrFun hz 0
  have hw : leftModuleOfFunctor.source (proj M) (homMap φ) ≫ proj M =
      (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) ≫ NDelta.addMarked := by
    rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp, selfTensored.toBase,
      Category.assoc, ← pullback.condition_assoc]
    rfl
  have hedge : (proj M).app _ ((leftModuleOfFunctor.source (proj M) (homMap φ)).app _ e.edge) =
      ComposableArrows.mk₁ (opHom.{u} (SimplexCategory.δ (1 : Fin 3))) := by
    rw [← NatTrans.comp_app_apply, hw, NatTrans.comp_app_apply]
    refine (congrArg ((NDelta.addMarked.{u}).app _) he).trans
      ((nerveMap_app_mk₁ DeltaN.addMarked.{u}.op _).trans ?_)
    refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => ?_))
    ext i : 3
    fin_cases i <;> rfl
  refine (congrArg ((leftModuleOfFunctor.source (proj M) (homMap φ)).app _) e.tgt_eq.symm).trans
    ((δ_naturality_apply _ 0 _).trans ((edge_target M _ ((δ_naturality_apply _ 1 _).symm.trans
      ((congrArg _ e.src_eq).trans hb)) hedge).trans (congrArg (vertex M) (funext fun i => ?_))))
  exact (barFunctor_map_opHom_δ_one.{u} ![φ a, b] i).trans (by fin_cases i; rfl)

/-- **And by multiplication on the right.**  Over the map `[0] → [1]` at the vertex `1` an object
with entry `a` and marked element `b` goes to the marked element `b * φ a`. -/
theorem right_action (φ : N →* M) {a : N} {b c : M}
    {x y : (rightModuleOfFunctor (proj M) (homMap φ)) _⦋0⦌} (e : Edge x y)
    (ha : onVertices (rightModuleOfFunctor.toAlgebra (proj M) (homMap φ)) x = vertex N ![a])
    (hb : onVertices (rightModuleOfFunctor.source (proj M) (homMap φ)) x = vertex M ![b, c])
    (he : onEdges (rightModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) e.edge =
      ComposableArrows.mk₁ (opHom.{u} (SimplexCategory.δ (0 : Fin 2)))) :
    onVertices (rightModuleOfFunctor.source (proj M) (homMap φ)) y = vertex M ![b * φ a] := by
  obtain ⟨b', hb'⟩ := (right_entries φ ![a] _).1 ⟨x, ha, rfl⟩
  have hz := vertex_injective M (hb.symm.trans hb')
  obtain rfl : c = φ a := congrFun hz 1
  have hw : rightModuleOfFunctor.source (proj M) (homMap φ) ≫ proj M =
      (rightModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) ≫ NDelta.addMarkedFirst := by
    rw [rightModuleOfFunctor.source, Category.assoc, rightSelfTensored.source_comp,
      rightSelfTensored.toBase, Category.assoc, ← pullback.condition_assoc]
    rfl
  have hedge : (proj M).app _ ((rightModuleOfFunctor.source (proj M) (homMap φ)).app _ e.edge) =
      ComposableArrows.mk₁ (opHom.{u} (SimplexCategory.δ (1 : Fin 3))) := by
    rw [← NatTrans.comp_app_apply, hw, NatTrans.comp_app_apply]
    refine (congrArg ((NDelta.addMarkedFirst.{u}).app _) he).trans
      ((nerveMap_app_mk₁ DeltaN.addMarkedFirst.{u}.op _).trans ?_)
    refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => ?_))
    ext i : 3
    fin_cases i <;> rfl
  refine (congrArg ((rightModuleOfFunctor.source (proj M) (homMap φ)).app _) e.tgt_eq.symm).trans
    ((δ_naturality_apply _ 0 _).trans ((edge_target M _ ((δ_naturality_apply _ 1 _).symm.trans
      ((congrArg _ e.src_eq).trans hb)) hedge).trans (congrArg (vertex M) (funext fun i => ?_))))
  exact (barFunctor_map_opHom_δ_one.{u} ![b, φ a] i).trans (by fin_cases i; rfl)

/-- For an endomorphism `φ` the map to the algebra returns the acting element `a`, not its image
`φ a`, which is what the marked family holds: from the left and from the right. -/
theorem endomorphism_toAlgebra (φ : N →* N) (a b : N) :
    (∃ x, onVertices (leftModuleOfFunctor.toAlgebra (proj N) (homMap φ)) x = vertex N ![a] ∧
        onVertices (leftModuleOfFunctor.source (proj N) (homMap φ)) x = vertex N ![φ a, b]) ∧
      ∃ x, onVertices (rightModuleOfFunctor.toAlgebra (proj N) (homMap φ)) x = vertex N ![a] ∧
        onVertices (rightModuleOfFunctor.source (proj N) (homMap φ)) x = vertex N ![b, φ a] :=
  ⟨(left_entries φ ![a] _).2 ⟨b, congrArg (vertex N) (by ext i; fin_cases i <;> rfl)⟩,
    (right_entries φ ![a] _).2 ⟨b, congrArg (vertex N) (by ext i; fin_cases i <;> rfl)⟩⟩

/-- Every edge of the base out of the image of an object lifts to the left action. -/
theorem exists_left_edge (φ : N →* M) (x : (leftModuleOfFunctor (proj M) (homMap φ)) _⦋0⦌)
    {i : (NDelta.{u} 1) _⦋0⦌}
    (g : Edge (onVertices (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) x) i) :
    ∃ y, ∃ e : Edge x y,
      onEdges (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) e.edge = g.edge := by
  obtain ⟨e, h₁, h₂, -⟩ := ((isMonoidalFunctor_homMap φ).isCoCartesianFibration_module
    (isDeltaMonoidal_proj N).isCoCartesianFibration
    (isDeltaMonoidal_proj M).isCoCartesianFibration).2 x g.edge g.src_eq
  exact ⟨_, Edge.mk e h₁ rfl, h₂⟩

/-- Every edge of the base out of the image of an object lifts to the right action. -/
theorem exists_right_edge (φ : N →* M) (x : (rightModuleOfFunctor (proj M) (homMap φ)) _⦋0⦌)
    {i : (NDelta.{u} 1) _⦋0⦌}
    (g : Edge (onVertices (rightModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) x) i) :
    ∃ y, ∃ e : Edge x y,
      onEdges (rightModuleOfFunctor.toAlgebra (proj M) (homMap φ) ≫ proj N) e.edge = g.edge := by
  obtain ⟨e, h₁, h₂, -⟩ := (FurtherTheory.ModuleReversal.isCoCartesianFibration_module
    (isMonoidalFunctor_homMap φ) (isDeltaMonoidal_proj N).isCoCartesianFibration
    (isDeltaMonoidal_proj M).isCoCartesianFibration).2 x g.edge g.src_eq
  exact ⟨_, Edge.mk e h₁ rfl, h₂⟩

end monoid

end InfinityCat.MonoidalFunctorModuleSanity

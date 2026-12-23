import Canon.InfinityCat.Conservative
import Canon.InfinityCat.LeftModules
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityCat.LeftModuleObject.Sanity
import Canon.InfinityCat.LeftTensored.Sanity
import Canon.Lemmas.InfinityCat.AlgebraShrinking
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.OrderedActionEdges
import Canon.Lemmas.InfinityCat.ProductSections
import Canon.Lemmas.StatementNotions.LeftModules.CartesianRestriction
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Tests for infinity-categories of left modules

For the action of a monoidal infinity-category on itself the left modules are the left module
objects.  For an ordered monoid acting on a partial order the modules over the algebra `a` are
the `x` with `a • x ≤ x`, a module is sent to its algebra and to `x`, and restriction along
`a ≤ b` keeps `x`; there the free module on `x` is the least module above it and greatest lower
bounds of modules are modules.  Forgetting the action is conservative, forgetting down to the
algebra commutes with evaluation and is a Cartesian fibration whose Cartesian edges are invertible
on underlying objects.  The regular module of an algebra has the underlying object of the algebra,
not its tensor square.  An action that is no equivalence and a section that is no module are
exhibited over the trivial monoidal category.  In the extended natural numbers with multiplication
restriction from `⊤` to `1` includes the modules `0` and `⊤` among all elements.
-/

namespace InfinityCat.LeftModulesSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

/-! ### The modules and their maps -/

section General

variable {A M : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)

/-- The vertices of the modules are the left modules. -/
theorem homVertexEquiv_mem_leftModules_iff (F : NDelta.{u} 1 ⟶ M) :
    (∃ μ : (leftModules p r : SSet.{u}) _⦋0⦌, μ.1 = homVertexEquiv _ _ F) ↔
      IsLeftModule p r F := by
  constructor
  · rintro ⟨μ, h⟩
    have h' := (vertex_mem_fullSubcomplex_iff _).1 μ.2.2
    rw [h] at h'
    change IsLeftModule p r ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F)) at h'
    rwa [Equiv.symm_apply_apply] at h'
  · intro h
    refine ⟨⟨_, ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩⟩, rfl⟩
    · rw [vertex_mem_fibre_iff]
      refine (homVertexEquiv _ _).symm.injective ?_
      rw [homVertexEquiv_symm_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        ← Category.assoc]
      exact h.isAlgebra.1
    · change IsLeftModule p r ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
      rwa [Equiv.symm_apply_apply]

/-- Value: a module is sent to its image in the monoidal infinity-category. -/
theorem leftModulesToAlgebras_app (F : NDelta.{u} 1 ⟶ M)
    (μ : (leftModules p r : SSet.{u}) _⦋0⦌) (h : μ.1 = homVertexEquiv _ _ F) :
    ((leftModulesToAlgebras p r).app _ μ).1 = homVertexEquiv _ _ (F ≫ r) := by
  refine (homVertexEquiv _ _).symm.injective ((homVertexEquiv_symm_map r _).trans ?_)
  change (homVertexEquiv _ _).symm μ.1 ≫ r = _
  rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Value: the underlying object of a module is its value at `[0]`. -/
theorem leftModulesForget_app (a : (algebraObjects p) _⦋0⦌) (F : NDelta.{u} 1 ⟶ M)
    (μ : (leftModulesOver p r a) _⦋0⦌) (h : μ.1.1 = homVertexEquiv _ _ F) :
    ((leftModulesForget p r a).app _ μ).1 = F.app _ (NDelta.pt fun _ => ⦋0⦌) := by
  change (evalVertex M (NDelta.pt fun _ => ⦋0⦌)).app _ μ.1.1 = _
  rw [h, evalVertex_homVertexEquiv]

/-- The modules over `a` are the modules with image `a`. -/
theorem exists_leftModulesOver_iff (a : (algebraObjects p) _⦋0⦌)
    (μ : (leftModules p r : SSet.{u}) _⦋0⦌) :
    (∃ ν : (leftModulesOver p r a) _⦋0⦌, ν.1 = μ) ↔ (leftModulesToAlgebras p r).app _ μ = a :=
  ⟨fun ⟨ν, h⟩ => h ▸ (vertex_mem_fibre_iff _ _ _).1 ν.2,
    fun h => ⟨⟨μ, (vertex_mem_fibre_iff _ _ _).2 h⟩, rfl⟩⟩

/-- The identity is restriction along the identity of an algebra. -/
theorem isRestrictionOfScalars_id (a : (algebraObjects p) _⦋0⦌) :
    IsRestrictionOfScalars (p := p) (r := r) (Edge.id a) (𝟙 (leftModulesOver p r a)) := by
  refine ⟨fst _ _ ≫ (fibre (leftModulesToAlgebras p r) a).ι, ?_, ?_, ?_, fun k => ?_⟩
  · have e : yonedaEquiv.symm (Edge.id a).edge = SSet.const a := by
      rw [Equiv.symm_apply_eq, Edge.id_edge]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (algebraObjects p).map g.op a) (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1))
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    rw [Category.assoc, fibre_ι_comp, e, comp_const, comp_const]
  · rw [ι₀_fst_assoc, Category.id_comp]
  · rw [ι₁_fst_assoc]
  · rw [Category.assoc]
    exact isInvertibleEdge_of_edge_eq (f := Edge.id _)
      (component_fst_comp ((fibre (leftModulesToAlgebras p r) a).ι ≫
        leftModulesUnderlyingMap p r) k).symm (isInvertibleEdge_id _)

end General

/-! ### Properties of the forgetful maps -/

section Properties

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The square of the forgetful maps, in every dimension and at every `[n]`: the algebra of a
family of modules takes there the image in `A` of the values of the family. -/
theorem leftModulesToAlgebras_evalVertex (v : (NDelta.{u} 1) _⦋0⦌) :
    leftModulesToAlgebras p r ≫ (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι ≫ evalVertex A v =
      (leftModules p r).ι ≫ evalVertex M v ≫ r := by
  rw [leftModulesToAlgebras, Subcomplex.lift_ι_assoc, Category.assoc, map_evalVertex]

/-- The square with the forgetful map of algebras: the underlying object of the algebra of a
family of modules is the image of its value at `[1]`. -/
theorem leftModulesToAlgebras_algebraForget :
    leftModulesToAlgebras p r ≫ algebraForget p ≫ (deltaUnderlying 1 p).ι =
      (leftModules p r).ι ≫ evalVertex M (NDelta.corolla 1) ≫ r :=
  (congrArg (leftModulesToAlgebras p r ≫ ·) (Subcomplex.lift_ι _ _)).trans
    (leftModulesToAlgebras_evalVertex _)

/-- Forgetting the action is conservative. -/
theorem isConservative_forget (hr : IsLeftTensored p r) (a : (algebraObjects p) _⦋0⦌) :
    IsConservative (leftModulesForget p r a) :=
  isConservative_leftModulesForget hr a

/-- The forgetful map to algebras is a Cartesian fibration, and an edge is Cartesian exactly
when it is invertible among underlying objects. -/
theorem isCartesianFibration_and_criterion (hr : IsLeftTensored p r) :
    IsCartesianFibration (leftModulesToAlgebras p r) ∧
      ∀ e : (leftModules p r : SSet.{u}) _⦋1⦌,
        IsCoCartesianEdge (opFunctor.map (leftModulesToAlgebras p r)) (opObjEquiv.symm e) ↔
          (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
            ((leftModulesUnderlyingMap p r).app _ e) :=
  ⟨StatementNotions.isCartesianFibration_leftModulesToAlgebras hr,
    StatementNotions.isCartesianEdge_leftModulesToAlgebras_iff hr⟩

end Properties

section SelfTensored

variable {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) [IsDeltaMonoidal 1 p]

/-- For the action of a monoidal infinity-category on itself the left modules are the left
module objects. -/
theorem isLeftModule_selfTensored_iff (M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})) :
    IsLeftModule p (selfTensored.toOperad p) M ↔
      IsLeftModuleObject p (M ≫ selfTensored.toOperad p) M :=
  ⟨fun h => ⟨h.isAlgebra, rfl, h.isCoCartesianEdge⟩,
    fun h => ⟨h.isAlgebra, h.isCoCartesianEdge⟩⟩

/-- Example: in the action of a monoidal infinity-category on itself every algebra acts on a
module, namely on itself. -/
theorem nonempty_leftModulesOver_selfTensored (α : (algebraObjects p) _⦋0⦌) :
    Nonempty ((leftModulesOver p (selfTensored.toOperad p) α) _⦋0⦌) := by
  obtain ⟨A, hA⟩ := (homVertexEquiv (NDelta.{u} 1) C).surjective α.1
  have hA' : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A := by
    have h := (vertex_mem_fullSubcomplex_iff _).1 α.2.2
    rw [← hA] at h
    change IsDeltaAlg _ p ((homVertexEquiv _ _).symm (homVertexEquiv _ _ A)) at h
    rwa [Equiv.symm_apply_apply] at h
  obtain ⟨M, hM, -⟩ := LeftModuleObjectSanity.exists_regular_module hA'
  have hM' := (isLeftModule_selfTensored_iff p M).2
    ⟨by rw [hM.comp_toOperad]; exact hA', rfl, hM.isCoCartesianEdge⟩
  obtain ⟨μ, hμ⟩ := (homVertexEquiv_mem_leftModules_iff p _ M).2 hM'
  obtain ⟨ν, -⟩ := (exists_leftModulesOver_iff p (selfTensored.toOperad p) α μ).2 (Subtype.ext
    ((leftModulesToAlgebras_app p _ M μ hμ).trans (by rw [hM.comp_toOperad, hA])))
  exact ⟨ν⟩

/-- Example: forgetting the action of the regular module of an algebra `A`, the module whose
marked sources are the values of `A` with a vertex added, gives the underlying object of `A`,
not its tensor square. -/
theorem exists_forget_regular (A : NDelta.{u} 1 ⟶ C)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A) :
    ∃ α μ, (homVertexEquiv _ _).symm μ.1.1 ≫ selfTensored.source p = NDelta.addMarked ≫ A ∧
      (selfTensored.source p).app (op ⦋0⦌)
          ((leftModulesForget p (selfTensored.toOperad p) α).app (op ⦋0⦌) μ).1 =
        A.app (op ⦋0⦌) (NDelta.corolla 1) := by
  obtain ⟨M, hM, hs, hu, -⟩ := LeftModuleObjectSanity.exists_regular_module hA
  have hM' := (isLeftModule_selfTensored_iff p M).2
    ⟨by rw [hM.comp_toOperad]; exact hA, rfl, hM.isCoCartesianEdge⟩
  obtain ⟨μ, hμ⟩ := (homVertexEquiv_mem_leftModules_iff p _ M).2 hM'
  obtain ⟨ν, hν⟩ := (exists_leftModulesOver_iff p (selfTensored.toOperad p) _ μ).2 rfl
  have hν' : ν.1.1 = homVertexEquiv _ _ M := (congrArg Subtype.val hν).trans hμ
  refine ⟨_, ν, ?_, ?_⟩
  · rw [hν', Equiv.symm_apply_apply, hs]
  · rw [leftModulesForget_app p _ _ M ν hν']
    exact hu

end SelfTensored

/-- Non-example: in the action of a monoidal infinity-category on itself a section over an
algebra need not be a left module. -/
theorem exists_not_isLeftModule_selfTensored :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), IsDeltaMonoidal 1 p ∧
      IsDeltaAlg (𝟙 (NDelta.{1} 1)) p (M ≫ selfTensored.toOperad p) ∧
        ¬ IsLeftModule p (selfTensored.toOperad p) M := by
  obtain ⟨C, p, hp, A, M, hA, rfl, h⟩ := LeftModuleObjectSanity.exists_not_module
  exact ⟨C, p, M, hp, hA, fun hM => h ((isLeftModule_selfTensored_iff p M).1 hM)⟩

/-! ### The base with one further object -/

section Further

/-- The base as identities and, as further object, the morphism of `0 ↦ 0` or `0 ↦ 1`. -/
abbrev furtherObj (i : Fin 2) (o : Option (DeltaN.{u} 1)ᵒᵖ) : Arrow (DeltaN.{u} 1)ᵒᵖ :=
  o.elim (Arrow.mk (OrderedAction.endHom.{u} i)) fun b => Arrow.mk (𝟙 b)

/-- The projection of the base with one further object, to the ends of the arrows. -/
abbrev furtherProj (i : Fin 2) :
    nerve (InducedCategory _ (furtherObj.{u} i)) ⟶ NDelta.{u} 1 :=
  nerveMap (inducedFunctor (furtherObj i) ⋙ Arrow.rightFunc)

/-- The base inside the base with one further object. -/
def furtherSection (i : Fin 2) :
    (DeltaN.{u} 1)ᵒᵖ ⥤ InducedCategory _ (furtherObj.{u} i) where
  obj b := some b
  map f := InducedCategory.homMk (Arrow.homMk f f
    (by simp))

/-- The inclusion of the base into the base with one further object. -/
abbrev furtherMap (i : Fin 2) : NDelta.{u} 1 ⟶ nerve (InducedCategory _ (furtherObj.{u} i)) :=
  nerveMap (furtherSection i)

theorem isAlgebra_furtherSection (i : Fin 2) :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (𝟙 (NDelta.{u} 1))
      (furtherMap i ≫ furtherProj i) :=
  ⟨rfl, fun _ _ _ => isCoCartesianEdge_id _⟩

/-- The image of a morphism is coCartesian when every map from the further object's source
that agrees with it on the marked vertex factors through it. -/
theorem isCoCartesianEdge_furtherSection_iff (i : Fin 2) {x y : (DeltaN.{u} 1)ᵒᵖ} (f : x ⟶ y) :
    IsCoCartesianEdge (furtherProj i ≫ 𝟙 _)
        ((furtherMap i).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ↔
      ∀ (g : x ⟶ OrderedAction.level 1) (k : y ⟶ OrderedAction.level 0),
        g ≫ OrderedAction.endHom i = f ≫ k →
          ∃! g' : y ⟶ OrderedAction.level 1, f ≫ g' = g ∧ g' ≫ OrderedAction.endHom i = k := by
  rw [Category.comp_id]
  refine (congrArg (IsCoCartesianEdge (furtherProj i))
    (nerveMap_app_mk₁ (furtherSection i) f)).to_iff.trans
      ((isCoCartesianEdge_nerveMap_mk₁_iff _ _).trans ?_)
  constructor
  · intro h g k hgk
    let g₀ : (furtherSection i).obj x ⟶ (none : InducedCategory _ (furtherObj.{u} i)) :=
      InducedCategory.homMk (Arrow.homMk g (f ≫ k) (hgk.trans (Category.id_comp _).symm))
    obtain ⟨l, ⟨hl, hfl⟩, hu⟩ := h g₀ k rfl
    have hw : l.hom.left ≫ OrderedAction.endHom i = k := by
      have h' := Arrow.w l.hom
      exact h'.trans ((Category.id_comp _).trans hl)
    refine ⟨l.hom.left, ⟨congrArg (fun m => m.hom.left) hfl, hw⟩, fun g' hg' => ?_⟩
    exact congrArg (fun m => m.hom.left) (hu (InducedCategory.homMk (Arrow.homMk g' k
      (by simp [furtherSection, hg'.2]))) ⟨rfl, InducedCategory.hom_ext
        (Arrow.hom_ext _ _ hg'.1 rfl)⟩)
  · intro h z
    cases z with
    | some c =>
      intro g w hw
      have hg : g.hom.left = g.hom.right := by simpa [furtherObj, furtherSection] using Arrow.w g.hom
      refine ⟨InducedCategory.homMk (Arrow.homMk w w
        ((Category.comp_id w).trans (Category.id_comp w).symm)),
        ⟨rfl, InducedCategory.hom_ext (Arrow.hom_ext _ _ (hw.trans hg.symm) hw)⟩, fun l hl => ?_⟩
      have hl' : l.hom.left = l.hom.right := by simpa [furtherObj, furtherSection] using Arrow.w l.hom
      exact InducedCategory.hom_ext (Arrow.hom_ext _ _ (hl'.trans hl.1) hl.1)
    | none =>
      intro g w hw
      have hg : g.hom.left ≫ OrderedAction.endHom i = g.hom.right := by
        simpa [furtherObj, furtherSection] using Arrow.w g.hom
      obtain ⟨g', ⟨h1, h2⟩, hu⟩ := h g.hom.left w (hg.trans hw.symm)
      refine ⟨InducedCategory.homMk (Arrow.homMk g' w (h2.trans (Category.id_comp w).symm)),
        ⟨rfl, InducedCategory.hom_ext (Arrow.hom_ext _ _ h1 hw)⟩, fun l hl => ?_⟩
      refine InducedCategory.hom_ext (Arrow.hom_ext _ _ (hu _ ⟨?_, ?_⟩) hl.1)
      · exact congrArg (fun m => m.hom.left) hl.2
      · have := Arrow.w l.hom
        exact this.trans ((Category.id_comp _).trans hl.1)

/-- The edge of `0 ↦ 0` is not coCartesian with `0 ↦ 0` as further object, and that of `0 ↦ 1`
is not with `0 ↦ 1`. -/
theorem not_isCoCartesianEdge_furtherSection (i : Fin 2) :
    ¬ IsCoCartesianEdge (furtherProj i ≫ 𝟙 _) ((furtherMap i).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OrderedAction.endHom.{u} i))) := by
  intro h
  obtain ⟨g', ⟨h', -⟩, -⟩ :=
    (isCoCartesianEdge_furtherSection_iff i _).1 h (𝟙 _) (𝟙 _) (by simp)
  have key : ∀ (u : ⦋1⦌ ⟶ ⦋0⦌) (v : ⦋0⦌ ⟶ ⦋1⦌), u ≫ v ≠ 𝟙 _ := fun u v huv => by
    have h0 := congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom 0) huv
    have h1 := congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom 1) huv
    exact absurd ((h0.symm.trans (congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _))).trans
      h1) (show (0 : Fin 2) ≠ 1 by decide)
  exact key _ _ (congrFun (congrArg Quiver.Hom.unop h') 0)

/-- With `0 ↦ 0` as further object the base is a left module. -/
theorem isLeftModule_furtherSection :
    IsLeftModule (𝟙 (NDelta.{u} 1)) (furtherProj 1) (furtherMap 1) where
  isAlgebra := isAlgebra_furtherSection 1
  isCoCartesianEdge e he := by
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (isCoCartesianEdge_furtherSection_iff 1 f).2 fun g k hgk => ?_
    let φ : y.unop.shape 0 ⟶ x.unop.shape 0 := f.unop 0
    let v : ⦋1⦌ ⟶ x.unop.shape 0 := g.unop 0
    let c : ⦋0⦌ ⟶ y.unop.shape 0 := k.unop 0
    have hv : v.toOrderHom 0 = φ.toOrderHom (c.toOrderHom 0) :=
      congrArg (fun m : ⦋0⦌ ⟶ x.unop.shape 0 => m.toOrderHom 0)
        (congrFun (congrArg Quiver.Hom.unop hgk) 0)
    have hφ : ∀ j, (φ.toOrderHom j : ℕ) = (φ.toOrderHom 0 : ℕ) + j := he.1 0
    have hlast : (φ.toOrderHom 0 : ℕ) + (y.unop.shape 0).len = (x.unop.shape 0).len := by
      exact (hφ (Fin.last _)).symm.trans (congrArg Fin.val he.2)
    have h0 : (φ.toOrderHom 0 : ℕ) ≤ (v.toOrderHom 0 : ℕ) := by
      rw [hv]
      exact (Nat.le_add_right _ _).trans (hφ _).symm.le
    have hlow : ∀ j : Fin 2, (φ.toOrderHom 0 : ℕ) ≤ (v.toOrderHom j : ℕ) := fun j =>
      h0.trans (Fin.le_def.1 (v.toOrderHom.monotone (Fin.zero_le j)))
    have hinj : ∀ j j', φ.toOrderHom j = φ.toOrderHom j' → j = j' := fun j j' h => by
      have h' := congrArg Fin.val h
      rw [hφ j, hφ j'] at h'
      exact Fin.ext (Nat.add_left_cancel h')
    let w : ⦋1⦌ ⟶ y.unop.shape 0 := SimplexCategory.Hom.mk
      { toFun := fun j => ⟨(v.toOrderHom j : ℕ) - (φ.toOrderHom 0 : ℕ), by
          have := (v.toOrderHom j).2
          have := hlow j
          omega⟩
        monotone' := fun j j' h => Fin.le_def.2
          (Nat.sub_le_sub_right (Fin.le_def.1 (v.toOrderHom.monotone h)) _) }
    have hw : ∀ j, φ.toOrderHom (w.toOrderHom j) = v.toOrderHom j := fun j =>
      Fin.ext ((hφ _).trans (Nat.add_sub_of_le (hlow j)))
    refine ⟨Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := y.unop)
      (fun l => by obtain rfl : l = 0 := Subsingleton.elim _ _; exact w), ⟨?_, ?_⟩, fun g' hg' => ?_⟩
    · refine Quiver.Hom.unop_inj (funext fun l => ?_)
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hw))
    · refine Quiver.Hom.unop_inj (funext fun l => ?_)
      obtain rfl : l = 0 := Subsingleton.elim _ _
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => hinj _ _ ?_))
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (hw _).trans hv
    · refine Quiver.Hom.unop_inj (funext fun l => ?_)
      obtain rfl : l = 0 := Subsingleton.elim _ _
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => hinj _ _ ?_))
      exact (congrArg (fun m : ⦋1⦌ ⟶ x.unop.shape 0 => m.toOrderHom j)
        (congrFun (congrArg Quiver.Hom.unop hg'.1) 0)).trans (hw j).symm

/-- The action of a module need not be coCartesian: only the inclusions of intervals that keep
the last vertex must go to coCartesian edges. -/
theorem exists_isLeftModule_not_isCoCartesianEdge :
    ∃ (A M : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (F : NDelta.{0} 1 ⟶ M)
      (e : (NDelta.{0} 1) _⦋1⦌), NDelta.IsInertEdge e ∧ IsLeftModule p r F ∧
        ¬ IsCoCartesianEdge (r ≫ p) (F.app _ e) :=
  ⟨_, _, _, _, _, _, fun _ i => by fin_cases i; rfl, isLeftModule_furtherSection,
    not_isCoCartesianEdge_furtherSection 1⟩

/-- Non-example: with `0 ↦ 1` as further object the base is a section over an algebra and no
left module. -/
theorem exists_not_isLeftModule :
    ∃ (A M : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (F : NDelta.{0} 1 ⟶ M),
      IsDeltaAlg (𝟙 (NDelta.{0} 1)) p (F ≫ r) ∧ ¬ IsLeftModule p r F :=
  ⟨_, _, _, _, _, isAlgebra_furtherSection 0, fun h => not_isCoCartesianEdge_furtherSection 0
    (h.isCoCartesianEdge _ ⟨fun _ i => by fin_cases i; rfl, rfl⟩)⟩

/-- Value: the underlying object of the base as a module, with `0 ↦ 0` as further object, is the
identity of `[0]` and so its value there, not the further object, to which `0 ↦ 0` sends the
value at `[1]`. -/
theorem exists_forget_furtherSection :
    ∃ μ, ((leftModulesForget (𝟙 (NDelta.{0} 1)) (furtherProj 1) idAlgebra).app (op ⦋0⦌) μ).1 =
      (furtherMap 1).app _ (NDelta.pt fun _ => ⦋0⦌) := by
  obtain ⟨μ, hμ⟩ := (homVertexEquiv_mem_leftModules_iff _ _ _).2 isLeftModule_furtherSection.{0}
  exact ⟨⟨μ, (vertex_mem_fibre_iff _ _ _).2 (eq_idAlgebra _)⟩,
    leftModulesForget_app _ _ _ _ _ hμ⟩

end Further

/-! ### Modules of an ordered monoid -/

section Ordered

open OrderedAction MonoidBar

variable {G X : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- The underlying objects of the modules over `a` are the `x` with `a • x ≤ x`. -/
theorem exists_leftModulesForget_ordered_iff (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) :
    (∃ μ, (leftModulesForget (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂)).app _ μ =
      elementPt G X x) ↔ a • x ≤ x :=
  exists_leftModulesForget_iff a h₁ h₂ x

/-- Value: the modules over `a` are sent to the algebra of `a`. -/
theorem exists_moduleVertex_over (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) (hx : a • x ≤ x) :
    ∃ μ : (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) _⦋0⦌,
      (algebraForget (orderedBarProj G)).app _
          ((leftModulesToAlgebras (orderedBarProj G) (proj G X)).app _ μ) = scalar G a ∧
        (leftModulesUnderlyingMap (orderedBarProj G) (proj G X)).app _ μ = elementPt G X x :=
  ⟨moduleVertex a h₁ h₂ x hx,
    (congrArg _ (leftModulesToAlgebras_moduleVertex a h₁ h₂ x hx)).trans
      (algebraForget_algebraVertex a h₁ h₂),
    leftModulesUnderlyingMap_moduleVertex a h₁ h₂ x hx⟩

/-- A module is determined by its algebra and its underlying object. -/
theorem leftModulesForget_injective (α : (algebraObjects (orderedBarProj G)) _⦋0⦌) :
    Function.Injective
      ((leftModulesForget (orderedBarProj G) (proj G X) α).app (op ⦋0⦌)) := by
  rintro ⟨μ, hμ⟩ ⟨ν, hν⟩ h
  obtain ⟨a, h₁, h₂, x, hx, rfl⟩ := exists_eq_moduleVertex μ
  obtain ⟨b, h₁', h₂', y, hy, rfl⟩ := exists_eq_moduleVertex ν
  have e := ((vertex_mem_fibre_iff _ _ _).1 hμ).trans ((vertex_mem_fibre_iff _ _ _).1 hν).symm
  rw [leftModulesToAlgebras_moduleVertex, leftModulesToAlgebras_moduleVertex] at e
  obtain rfl : a = b := scalar_injective G (by
    rw [← algebraForget_algebraVertex a h₁ h₂, ← algebraForget_algebraVertex b h₁' h₂', e])
  obtain rfl : x = y := elementPt_injective G X
    (((leftModulesUnderlyingMap_moduleVertex a h₁ h₂ x hx).symm.trans h).trans
      (leftModulesUnderlyingMap_moduleVertex a h₁' h₂' y hy))
  rfl

/-- Value: the free module over `a` on `x` has underlying object `a • x`; this lies above `x` and
below the underlying object of every module over `a` that lies above `x`. -/
theorem exists_free_ordered (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) :
    (∃ μ, (leftModulesForget (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂)).app _ μ =
        elementPt G X (a • x)) ∧ x ≤ a • x ∧
      ∀ y : X, (∃ ν, (leftModulesForget (orderedBarProj G) (proj G X)
        (algebraVertex a h₁ h₂)).app _ ν = elementPt G X y) → x ≤ y → a • x ≤ y := by
  refine ⟨(exists_leftModulesForget_iff a h₁ h₂ _).2 ?_, ?_, fun y hy hxy =>
    le_trans (IsOrderedSMul.smul_le_smul_left _ _ hxy a) ((exists_leftModulesForget_iff a h₁ h₂ y).1 hy)⟩
  · rw [← mul_smul]
    exact IsOrderedSMul.smul_le_smul h₂ le_rfl
  · simpa using IsOrderedSMul.smul_le_smul h₁ (le_refl x)

/-- Limits are created: a greatest lower bound of underlying objects of modules over `a` is the
underlying object of one. -/
theorem exists_module_of_isGLB (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) {s : Set X} {z : X}
    (hs : ∀ y ∈ s, ∃ ν, (leftModulesForget (orderedBarProj G) (proj G X)
      (algebraVertex a h₁ h₂)).app _ ν = elementPt G X y) (hz : IsGLB s z) :
    ∃ μ, (leftModulesForget (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂)).app _ μ =
      elementPt G X z :=
  (exists_leftModulesForget_iff a h₁ h₂ z).2 (hz.2 fun y hy =>
    le_trans (IsOrderedSMul.smul_le_smul_left _ _ (hz.1 hy) a) ((exists_leftModulesForget_iff a h₁ h₂ y).1 (hs y hy)))

/-- The identity of the monoid acts on every element. -/
theorem exists_leftModulesForget_one (x : X) :
    ∃ μ, (leftModulesForget (orderedBarProj G) (proj G X)
      (algebraVertex 1 le_rfl (mul_one (1 : G)).le)).app _ μ = elementPt G X x :=
  (exists_leftModulesForget_iff 1 le_rfl (mul_one (1 : G)).le x).2 (one_smul G x).le

variable {a b : G} {x y : X} (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (hx : a • x ≤ x)
  (h₁' : 1 ≤ b) (h₂' : b * b ≤ b) (hy : b • y ≤ y)

/-- The edge of algebras under the edge from the module of `x` to that of `y`. -/
noncomputable def algebraEdge (hab : a ≤ b) (hxy : x ≤ y) :
    Edge (algebraVertex a h₁ h₂) (algebraVertex b h₁' h₂') :=
  Edge.mk (yonedaEquiv (moduleEdgeMap h₁ h₂ hx h₁' h₂' hy hab hxy ≫
      leftModulesToAlgebras (orderedBarProj G) (proj G X)))
    (by
      rw [SSet.yonedaEquiv_comp, ← δ_naturality_apply, ← leftModulesToAlgebras_moduleVertex a h₁ h₂ x hx]
      refine congrArg _ ?_
      rw [← moduleEdgeMap_zero h₁ h₂ hx h₁' h₂' hy hab hxy, ← stdSimplex_δ_one_id,
        δ_naturality_apply]
      rfl)
    (by
      rw [SSet.yonedaEquiv_comp, ← δ_naturality_apply,
        ← leftModulesToAlgebras_moduleVertex b h₁' h₂' y hy]
      refine congrArg _ ?_
      rw [← moduleEdgeMap_one h₁ h₂ hx h₁' h₂' hy hab hxy, ← stdSimplex_δ_zero_id,
        δ_naturality_apply]
      rfl)

/-- When `y` is the only module over `b`, the constant functor at the module of `x` is
restriction along `a ≤ b` if `x = y`. -/
theorem isRestrictionOfScalars_const (hab : a ≤ b) (hby : ∀ z : X, b • z ≤ z → z = y)
    (hay : a • y ≤ y) :
    IsRestrictionOfScalars (r := proj G X) (algebraEdge h₁ h₂ hay h₁' h₂' hy hab le_rfl)
      (SSet.const (moduleOverVertex a h₁ h₂ y hay)) := by
  refine ⟨snd _ _ ≫ moduleEdgeMap h₁ h₂ hay h₁' h₂' hy hab le_rfl, ?_, ?_, ?_, fun k => ?_⟩
  · exact (Category.assoc _ _ _).trans
      (congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _).symm)
  · refine modules_hom_ext fun ν => ?_
    exact (congrArg ((moduleEdgeMap h₁ h₂ hay h₁' h₂' hy hab le_rfl).app (op ⦋0⦌))
      (const_app_vertex _ ν)).trans ((moduleEdgeMap_zero h₁ h₂ hay h₁' h₂' hy hab le_rfl).trans
        (congrArg Subtype.val (const_app_vertex (moduleOverVertex a h₁ h₂ y hay) ν)).symm)
  · refine modules_hom_ext fun ν => ?_
    refine (congrArg ((moduleEdgeMap h₁ h₂ hay h₁' h₂' hy hab le_rfl).app (op ⦋0⦌))
      (const_app_vertex _ ν)).trans ((moduleEdgeMap_one h₁ h₂ hay h₁' h₂' hy hab le_rfl).trans ?_)
    obtain ⟨c, hc₁, hc₂, z, hz, hν⟩ := exists_eq_moduleVertex ν.1
    have e := (vertex_mem_fibre_iff _ _ _).1 ν.2
    rw [hν, leftModulesToAlgebras_moduleVertex] at e
    obtain rfl : c = b := scalar_injective G (by
      rw [← algebraForget_algebraVertex c hc₁ hc₂, ← algebraForget_algebraVertex b h₁' h₂', e])
    obtain rfl := hby z hz
    exact hν.symm
  · have e : moduleEdgeMap h₁ h₂ hay h₁' h₂' hy hab le_rfl ≫
        leftModulesUnderlyingMap (orderedBarProj G) (proj G X) =
          SSet.const (elementPt G X y) := by
      refine (cancel_mono (elementIso G X).inv).1 (nerve_hom_ext_of_isThin fun v => ?_)
      refine congrArg ((elementIso G X).inv.app (op ⦋0⦌)) ?_
      refine Eq.trans ?_ (const_app_vertex (elementPt G X y) v).symm
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · exact (congrArg ((leftModulesUnderlyingMap _ _).app (op ⦋0⦌))
          (moduleEdgeMap_zero h₁ h₂ hay h₁' h₂' hy hab le_rfl)).trans
            (leftModulesUnderlyingMap_moduleVertex a h₁ h₂ y hay)
      · exact (congrArg ((leftModulesUnderlyingMap _ _).app (op ⦋0⦌))
          (moduleEdgeMap_one h₁ h₂ hay h₁' h₂' hy hab le_rfl)).trans
            (leftModulesUnderlyingMap_moduleVertex b h₁' h₂' y hy)
    rw [Category.assoc, e, comp_const,
      ← comp_const (f := fst (leftModulesOver (orderedBarProj G) (proj G X)
        (algebraVertex b h₁' h₂')) Δ[1])]
    exact isInvertibleEdge_of_edge_eq (f := Edge.id _)
      (component_fst_comp (SSet.const (elementPt G X y)) k).symm (isInvertibleEdge_id _)

/-- Value: restriction of scalars keeps the underlying object. -/
theorem leftModulesForget_of_isRestrictionOfScalars
    {α β : (algebraObjects (orderedBarProj G)) _⦋0⦌} {f : Edge α β}
    {F : leftModulesOver (orderedBarProj G) (proj G X) β ⟶
      leftModulesOver (orderedBarProj G) (proj G X) α}
    (hF : IsRestrictionOfScalars f F) :
    F ≫ leftModulesForget (orderedBarProj G) (proj G X) α =
      leftModulesForget (orderedBarProj G) (proj G X) β := by
  obtain ⟨h, -, h0, h1, hinv⟩ := hF
  refine eq_of_areNaturallyEquivalent (F := actFunctor G X) (b := level.{u} 0)
    ⟨h ≫ leftModulesUnderlyingMap _ _, ?_, ?_, hinv⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ leftModulesUnderlyingMap (orderedBarProj G) (proj G X)) h0).trans
        (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ leftModulesUnderlyingMap (orderedBarProj G) (proj G X)) h1)

/-- When `y` is the only module over `b`, a smaller module `x` over `a` gives a natural
transformation over `a ≤ b` from the constant functor at `x` to the inclusion, and that functor
is no restriction. -/
theorem exists_not_isRestrictionOfScalars_of_lt (hab : a ≤ b) (hxy : x ≤ y) (hne : x ≠ y)
    (hby : ∀ z : X, b • z ≤ z → z = y) :
    let f := algebraEdge h₁ h₂ hx h₁' h₂' hy hab hxy
    let F : leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex b h₁' h₂') ⟶
        leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex a h₁ h₂) :=
      SSet.const (moduleOverVertex a h₁ h₂ x hx)
    (∃ h : leftModulesOver (orderedBarProj G) (proj G X) (algebraVertex b h₁' h₂') ⊗ Δ[1] ⟶
        (leftModules (orderedBarProj G) (proj G X) : SSet.{u}),
      h ≫ leftModulesToAlgebras _ _ = snd _ Δ[1] ≫ yonedaEquiv.symm f.edge ∧
        ι₀ ≫ h = F ≫ (fibre (leftModulesToAlgebras _ _) _).ι ∧
        ι₁ ≫ h = (fibre (leftModulesToAlgebras _ _) _).ι) ∧
      ¬ IsRestrictionOfScalars f F := by
  refine ⟨⟨snd _ _ ≫ moduleEdgeMap h₁ h₂ hx h₁' h₂' hy hab hxy, ?_, ?_, ?_⟩, fun hF => ?_⟩
  · exact (Category.assoc _ _ _).trans
      (congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _).symm)
  · refine modules_hom_ext fun ν => ?_
    exact (congrArg ((moduleEdgeMap h₁ h₂ hx h₁' h₂' hy hab hxy).app (op ⦋0⦌))
      (const_app_vertex _ ν)).trans ((moduleEdgeMap_zero h₁ h₂ hx h₁' h₂' hy hab hxy).trans
        (congrArg Subtype.val (const_app_vertex (moduleOverVertex a h₁ h₂ x hx) ν)).symm)
  · refine modules_hom_ext fun ν => ?_
    refine (congrArg ((moduleEdgeMap h₁ h₂ hx h₁' h₂' hy hab hxy).app (op ⦋0⦌))
      (const_app_vertex _ ν)).trans ((moduleEdgeMap_one h₁ h₂ hx h₁' h₂' hy hab hxy).trans ?_)
    obtain ⟨c, hc₁, hc₂, z, hz, hν⟩ := exists_eq_moduleVertex ν.1
    have e := (vertex_mem_fibre_iff _ _ _).1 ν.2
    rw [hν, leftModulesToAlgebras_moduleVertex] at e
    obtain rfl : c = b := scalar_injective G (by
      rw [← algebraForget_algebraVertex c hc₁ hc₂, ← algebraForget_algebraVertex b h₁' h₂', e])
    obtain rfl := hby z hz
    exact hν.symm
  · refine hne (elementPt_injective G X ?_)
    have e := congrFun (congrArg (fun φ : leftModulesOver (orderedBarProj G) (proj G X)
      (algebraVertex b h₁' h₂') ⟶ _ => ⇑(φ.app (op ⦋0⦌)))
        (leftModulesForget_of_isRestrictionOfScalars hF)) (moduleOverVertex b h₁' h₂' y hy)
    refine ((leftModulesUnderlyingMap_moduleVertex a h₁ h₂ x hx).symm.trans
      (Eq.trans ?_ e)).trans (leftModulesUnderlyingMap_moduleVertex b h₁' h₂' y hy)
    exact congrArg ((leftModulesForget (orderedBarProj G) (proj G X) _).app (op ⦋0⦌))
      (const_app_vertex (moduleOverVertex a h₁ h₂ x hx) _).symm

end Ordered

section Tropical

open OrderedAction MonoidBar

/-- The algebra of an extended natural number under addition. -/
noncomputable abbrev addAlgebra (a : Multiplicative ℕ∞) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) :
    (algebraObjects (orderedBarProj (Multiplicative ℕ∞))) _⦋0⦌ :=
  algebraVertex a h₁ h₂

/-- Example and non-example: in the extended natural numbers with addition `⊤` is a module over
the algebra `⊤` and `0` is none. -/
theorem modules_add_top :
    (∃ μ, (leftModulesForget (orderedBarProj (Multiplicative ℕ∞))
        (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞))
        (addAlgebra (Multiplicative.ofAdd ⊤) (le_top (α := ℕ∞)) (le_top (α := ℕ∞)))).app _ μ =
          elementPt _ _ (Multiplicative.ofAdd (⊤ : ℕ∞))) ∧
      ¬ ∃ μ, (leftModulesForget (orderedBarProj (Multiplicative ℕ∞))
        (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞))
        (addAlgebra (Multiplicative.ofAdd ⊤) (le_top (α := ℕ∞)) (le_top (α := ℕ∞)))).app _ μ =
          elementPt _ _ (Multiplicative.ofAdd (0 : ℕ∞)) := by
  exact ⟨(exists_leftModulesForget_iff _ _ _ _).2 (le_top (α := ℕ∞)),
    fun h => absurd ((exists_leftModulesForget_iff _ _ _ _).1 h) (by decide)⟩

theorem eq_top_of_top_smul_le (z : Multiplicative ℕ∞)
    (h : Multiplicative.ofAdd (⊤ : ℕ∞) • z ≤ z) : z = Multiplicative.ofAdd ⊤ :=
  top_le_iff.1 ((top_add z.toAdd).symm.le.trans h : (⊤ : ℕ∞) ≤ z.toAdd)

/-- Restriction along a morphism of algebras that is not invertible exists: in the extended
natural numbers with addition, from `⊤` to the unit. -/
theorem exists_isRestrictionOfScalars :
    ∃ (A M : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (α β : (algebraObjects p) _⦋0⦌)
      (f : Edge α β) (F : leftModulesOver p r β ⟶ leftModulesOver p r α),
      α ≠ β ∧ Nonempty ((leftModulesOver p r β) _⦋0⦌) ∧ IsRestrictionOfScalars f F := by
  let b : Multiplicative ℕ∞ := Multiplicative.ofAdd ⊤
  refine ⟨_, _, orderedBarProj (Multiplicative ℕ∞), proj (Multiplicative ℕ∞) (Multiplicative ℕ∞),
    _, _, _, _, fun e => ?_, ?_, isRestrictionOfScalars_const (a := 1) (b := b) (y := b)
      le_rfl (mul_one _).le (le_top (α := ℕ∞)) (le_top (α := ℕ∞)) (le_top (α := ℕ∞))
      (le_top (α := ℕ∞)) eq_top_of_top_smul_le (one_smul _ b).le⟩
  · have e' := congrArg ((algebraForget (orderedBarProj (Multiplicative ℕ∞))).app (op ⦋0⦌)) e
    exact absurd (scalar_injective _ ((algebraForget_algebraVertex _ _ _).symm.trans
      (e'.trans (algebraForget_algebraVertex _ _ _)))) (show (1 : Multiplicative ℕ∞) ≠ b by decide)
  · exact ⟨moduleOverVertex b (le_top (α := ℕ∞)) (le_top (α := ℕ∞)) b (le_top (α := ℕ∞))⟩

/-- A natural transformation over a morphism of algebras from a functor to the inclusion does
not make the functor a restriction: its components must be invertible on underlying objects. -/
theorem exists_not_isRestrictionOfScalars :
    ∃ (A M : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (α β : (algebraObjects p) _⦋0⦌)
      (f : Edge α β) (F : leftModulesOver p r β ⟶ leftModulesOver p r α),
      (∃ h : leftModulesOver p r β ⊗ Δ[1] ⟶ (leftModules p r : SSet.{0}),
        h ≫ leftModulesToAlgebras p r = snd _ Δ[1] ≫ yonedaEquiv.symm f.edge ∧
          ι₀ ≫ h = F ≫ (fibre (leftModulesToAlgebras p r) α).ι ∧
          ι₁ ≫ h = (fibre (leftModulesToAlgebras p r) β).ι) ∧
        ¬ IsRestrictionOfScalars f F := by
  let b : Multiplicative ℕ∞ := Multiplicative.ofAdd ⊤
  obtain ⟨h, h'⟩ := exists_not_isRestrictionOfScalars_of_lt (a := 1) (b := b)
    (x := Multiplicative.ofAdd 0) (y := b)
    le_rfl (mul_one _).le (one_smul _ _).le (le_top (α := ℕ∞)) (le_top (α := ℕ∞))
    (le_top (α := ℕ∞)) (le_top (α := ℕ∞)) (le_top (α := ℕ∞)) (by decide) eq_top_of_top_smul_le
  exact ⟨_, _, _, _, _, _, _, _, h, h'⟩

end Tropical

/-! ### Restriction along `1 ≤ ⊤` -/

/-- The endomorphism of the extended natural numbers that sends `0` to `0` and the rest to `1`. -/
noncomputable def capOne : ℕ∞ →* ℕ∞ where
  toFun g := if g = 0 then 0 else 1
  map_one' := by simp
  map_mul' x y := by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

/-- Example: along the edge from the algebra `1` to the algebra `⊤` of the extended natural
numbers there is a restriction of scalars; it sends the modules `0` and `⊤` to themselves among
all the elements. -/
theorem exists_restriction_enat :
    OrderedAction.algebraVertex (1 : ℕ∞) le_rfl (mul_one _).le ≠
        OrderedAction.algebraVertex ⊤ le_top le_top ∧
      ∃ (f : Edge (OrderedAction.algebraVertex (1 : ℕ∞) le_rfl (mul_one _).le)
          (OrderedAction.algebraVertex ⊤ le_top le_top))
        (R : leftModulesOver (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
            (OrderedAction.algebraVertex ⊤ le_top le_top) ⟶
          leftModulesOver (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
            (OrderedAction.algebraVertex 1 le_rfl (mul_one _).le)),
        IsRestrictionOfScalars f R ∧
          R ≫ leftModulesForget (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
              (OrderedAction.algebraVertex 1 le_rfl (mul_one _).le) =
            leftModulesForget (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
              (OrderedAction.algebraVertex ⊤ le_top le_top) := by
  refine ⟨fun e => ?_, ?_⟩
  · have h := congrArg ((algebraForget (MonoidBar.orderedBarProj ℕ∞)).app (op ⦋0⦌)) e
    rw [OrderedAction.algebraForget_algebraVertex, OrderedAction.algebraForget_algebraVertex] at h
    exact absurd (OrderedAction.scalar_injective ℕ∞ h) (by decide)
  · have key : ∀ b (hb : capOne ⊤ = b) (h₁ : 1 ≤ b) (h₂ : b * b ≤ b),
        ∃ (f : Edge (OrderedAction.algebraVertex b h₁ h₂)
            (OrderedAction.algebraVertex ⊤ le_top le_top))
          (R : leftModulesOver (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
              (OrderedAction.algebraVertex ⊤ le_top le_top) ⟶
            leftModulesOver (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
              (OrderedAction.algebraVertex b h₁ h₂)),
          IsRestrictionOfScalars f R := by
      rintro b rfl h₁ h₂
      refine OrderedAction.exists_isRestrictionOfScalars capOne (fun x y hxy => ?_) (fun g => ?_)
        ⊤ le_top le_top h₁ h₂
      · by_cases hx : x = 0
        · simp [capOne, hx]
        · simp [capOne, hx, show y ≠ 0 from fun hy => hx (le_antisymm (hy ▸ hxy) bot_le)]
      · by_cases hg : g = 0
        · simp [capOne, hg]
        · simp [capOne, hg, Order.one_le_iff_pos, pos_iff_ne_zero]
    obtain ⟨f, R, hR⟩ := key 1 (by simp [capOne]) le_rfl (mul_one _).le
    exact ⟨f, R, hR, leftModulesForget_of_isRestrictionOfScalars hR⟩

open OrderedAction MonoidBar in
/-- Restriction exists along a morphism of algebras that is not invertible on underlying objects:
the value at `[0]` forgets the algebra. -/
theorem exists_restriction_not_invertible :
    ∃ (A M : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (α β : (algebraObjects p) _⦋0⦌)
      (f : Edge α β) (F : leftModulesOver p r β ⟶ leftModulesOver p r α),
      Nonempty ((leftModulesOver p r β) _⦋0⦌) ∧
        ¬ IsInvertibleEdge (f.map (algebraForget p)) ∧ IsRestrictionOfScalars f F := by
  obtain ⟨-, f, R, hR, -⟩ := exists_restriction_enat
  refine ⟨_, _, _, _, _, _, f, R, ⟨moduleOverVertex ⊤ le_top le_top ⊤ le_top⟩, fun hi => ?_, hR⟩
  let e := f.map (algebraForget (orderedBarProj ℕ∞))
  have he : SSet.const (X := (Δ[0] : SSet.{0})) (scalar ℕ∞ 1) = SSet.const (scalar ℕ∞ ⊤) :=
    eq_of_areNaturallyEquivalent (F := orderedBarFunctor ℕ∞) (b := level.{0} 1)
      ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge,
        (ι₀_snd_yonedaEquiv_symm e.edge).trans
          (congrArg SSet.const (e.src_eq.trans (algebraForget_algebraVertex _ _ _))),
        (ι₁_snd_yonedaEquiv_symm e.edge).trans
          (congrArg SSet.const (e.tgt_eq.trans (algebraForget_algebraVertex _ _ _))),
        fun k => isInvertibleEdge_of_edge_eq (component_snd_yonedaEquiv_symm e.edge k).symm hi⟩
  have he' := congrFun (congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ _ => ⇑(φ.app (op ⦋0⦌))) he)
    (stdSimplex.obj₀Equiv.symm 0)
  rw [const_app_vertex, const_app_vertex] at he'
  exact absurd (scalar_injective ℕ∞ he') (by decide)

section Products

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}

/-! ### Neither condition follows from the other -/

/-- Non-example: the diagonal of the product of the base with itself lies over the algebra of the
base and is no module, as its last vertex edge is not coCartesian. -/
theorem not_isLeftModule_diagonal :
    ¬ IsLeftModule (𝟙 (NDelta.{0} 1)) (nerveMap (CategoryTheory.Prod.fst DeltaOp DeltaOp))
      (nerveMap (Functor.diag DeltaOp)) := fun h => by
  have he := h.isCoCartesianEdge (ComposableArrows.mk₁ deltaOpLast)
    ⟨isInertEdge_deltaOpLast, rfl⟩
  exact not_isCoCartesianEdge_diagonal he

/-- The diagonal is no object of `LMod`. -/
theorem diagonal_not_mem_leftModules :
    homVertexEquiv (NDelta.{0} 1) _ (nerveMap (Functor.diag DeltaOp)) ∉
      (leftModules (𝟙 (NDelta.{0} 1))
        (nerveMap (CategoryTheory.Prod.fst DeltaOp DeltaOp))).obj (op ⦋0⦌) :=
  fun h => not_isLeftModule_diagonal ((homVertexEquiv_mem_leftModules_iff _ _ _).1 ⟨⟨_, h⟩, rfl⟩)

/-- Non-example: the identity of the base, tensored over the product by the diagonal, has all
last vertex edges coCartesian and is no module, as its image is no algebra. -/
theorem not_isLeftModule_of_not_algebra :
    ¬ IsLeftModule (nerveMap (CategoryTheory.Prod.fst DeltaOp DeltaOp))
      (nerveMap (Functor.diag DeltaOp)) (𝟙 (NDelta.{0} 1)) := fun h => by
  have he := h.isAlgebra.2 (ComposableArrows.mk₁ deltaOpLast) (isCoCartesianEdge_id _)
    isInertEdge_deltaOpLast
  exact not_isCoCartesianEdge_diagonal he

/-! ### The category acting on itself through the identity -/

/-- The modules of `A` over itself by the identity are the algebras. -/
theorem isLeftModule_id_iff (F : NDelta.{u} 1 ⟶ A) :
    IsLeftModule p (𝟙 A) F ↔ IsDeltaAlg (𝟙 (NDelta.{u} 1)) p F := by
  refine ⟨fun h => ?_, fun h => ⟨?_, fun e he => ?_⟩⟩
  · simpa only [Category.comp_id] using h.isAlgebra
  · rwa [Category.comp_id]
  · rw [Category.id_comp]
    exact h.2 e (isCoCartesianEdge_id _) he.1

/-- Over the identity, an algebra has one module. -/
theorem subsingleton_leftModulesOver_id {B : SSet.{u}} (q : B ⟶ NDelta.{u} 1)
    (a : (algebraObjects q) _⦋0⦌) : Subsingleton ((leftModulesOver q (𝟙 B) a) _⦋0⦌) := by
  refine ⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩
  have hx := congrArg Subtype.val ((vertex_mem_fibre_iff _ _ _).1 x.2)
  have hy := congrArg Subtype.val ((vertex_mem_fibre_iff _ _ _).1 y.2)
  have key : ∀ v : (leftModules q (𝟙 B) : SSet.{u}) _⦋0⦌,
      ((leftModulesToAlgebras q (𝟙 B)).app _ v).1 = v.1 := fun v => by
    rw [leftModulesToAlgebras_app q (𝟙 B) ((homVertexEquiv _ _).symm v.1) v
      (Equiv.apply_symm_apply _ _).symm, Category.comp_id, Equiv.apply_symm_apply]
  exact (key x.1).symm.trans (hx.trans (hy.symm.trans (key y.1)))

/-- Over the identity of the product with two objects, an algebra has one module. -/
theorem subsingleton_leftModulesOver_bool
    (a : (algebraObjects (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool) :
      nerve (DeltaOp × Bool) ⟶ NDelta.{0} 1)) _⦋0⦌) :
    Subsingleton ((leftModulesOver (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool) :
      nerve (DeltaOp × Bool) ⟶ NDelta.{0} 1) (𝟙 _) a) _⦋0⦌) :=
  subsingleton_leftModulesOver_id _ a

/-! ### A trivial action on the truth values -/

/-- For the trivial action on two ordered objects each object underlies a module. -/
theorem exists_forget_bool (b : Bool) :
    ∃ μ, ((leftModulesForget (𝟙 (NDelta.{0} 1))
        (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool)) idAlgebra).app (op ⦋0⦌) μ).1 =
      (nerveMap (CategoryTheory.Prod.sectL DeltaOp b)).app _ (NDelta.pt fun _ => ⦋0⦌) := by
  have hF : IsLeftModule (𝟙 (NDelta.{0} 1)) (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool))
      (nerveMap (CategoryTheory.Prod.sectL DeltaOp b)) := by
    refine ⟨?_, fun e _ => ?_⟩
    · exact isDeltaAlg_id
    · exact isCoCartesianEdge_sectL b e
  obtain ⟨μ, hμ⟩ := (homVertexEquiv_mem_leftModules_iff _ _ _).2 hF
  refine ⟨⟨μ, (vertex_mem_fibre_iff _ _ _).2 (eq_idAlgebra _)⟩, ?_⟩
  refine (congrArg ((evalVertex _ (NDelta.pt fun _ => ⦋0⦌)).app (op ⦋0⦌)) hμ).trans ?_
  exact evalVertex_homVertexEquiv (nerveMap (CategoryTheory.Prod.sectL DeltaOp b))
    (NDelta.pt fun _ : Fin 1 => ⦋0⦌)

/-- For the trivial action on two ordered objects, restriction along the identity keeps each
underlying object. -/
theorem forget_restriction_bool
    (R : leftModulesOver (𝟙 (NDelta.{0} 1)) (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool))
        idAlgebra ⟶
      leftModulesOver (𝟙 (NDelta.{0} 1)) (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool))
        idAlgebra)
    (hR : IsRestrictionOfScalars (Edge.id idAlgebra) R) :
    ∀ μ, (leftModulesForget (𝟙 (NDelta.{0} 1))
        (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool)) idAlgebra).app (op ⦋0⦌)
        (R.app _ μ) =
      (leftModulesForget (𝟙 (NDelta.{0} 1))
        (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool)) idAlgebra).app (op ⦋0⦌) μ := by
  intro μ
  obtain ⟨h, -, h₀, h₁, hinv⟩ := hR
  let U := tensoredUnderlying (𝟙 (NDelta.{0} 1))
    (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool))
  let P : (U : SSet.{0}) ⟶ nerve Bool :=
    (U : (nerve (DeltaOp × Bool)).Subcomplex).ι ≫
      nerveMap (CategoryTheory.Prod.snd DeltaOp Bool)
  let G := leftModulesForget (𝟙 (NDelta.{0} 1))
    (nerveMap (CategoryTheory.Prod.fst DeltaOp Bool)) idAlgebra
  have e : (R ≫ G) ≫ P = G ≫ P := eq_of_areNaturallyEquivalent_nerve (J := Bool)
    (fun _ _ i => le_antisymm (leOfHom i.hom) (leOfHom i.inv))
    (AreNaturallyEquivalent.comp_right ⟨_,
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ leftModulesUnderlyingMap _ _) h₀).trans (Category.assoc _ _ _)),
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ leftModulesUnderlyingMap _ _) h₁),
      hinv⟩ P)
  have e' := congrFun (congrArg (fun φ : _ ⟶ nerve Bool => ⇑(φ.app (op ⦋0⦌))) e) μ
  apply Subtype.ext
  have hb : ∀ v w : (U : SSet.{0}) _⦋0⦌,
      (nerveMap (CategoryTheory.Prod.snd DeltaOp Bool)).app _ v.1 =
        (nerveMap (CategoryTheory.Prod.snd DeltaOp Bool)).app _ w.1 → v.1 = w.1 := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    have hv' := (vertex_mem_fibre_iff _ _ _).1 hv
    have hw' := (vertex_mem_fibre_iff _ _ _).1 hw
    refine ComposableArrows.ext₀ (Prod.ext ?_ ?_)
    · exact congrArg (fun s : ComposableArrows DeltaOp 0 => s.obj 0) (hv'.trans hw'.symm)
    · exact congrArg (fun s : ComposableArrows Bool 0 => s.obj 0) hvw
  exact hb _ _ e'

end Products

end InfinityCat.LeftModulesSanity

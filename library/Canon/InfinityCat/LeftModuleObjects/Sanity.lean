import Canon.InfinityCat.LeftModuleObjects
import Canon.InfinityCat.LeftModules.Sanity
import Canon.InfinityCat.NDelta.Sanity
import Canon.Lemmas.InfinityCat.FurtherObject
import Canon.Lemmas.InfinityCat.OrderedModulesNerve
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Models.FoundationalLemmas.LeftModule.ActionModule

/-!
# Tests for the infinity-category of left modules

* The maps into it are the families of sections that are left modules at every vertex; so its
  objects are the left modules.
* For a left tensored infinity-category it is an infinity-category with a Cartesian fibration to the
  algebras, whose fibre over an algebra is the infinity-category of the modules over that algebra.
* A monoidal infinity-category acts on the point, and there every algebra has one module. It acts on
  itself, and there every algebra is a module over itself, by a section of the map to the algebras.
* For an ordered monoid acting on a partial order it is the nerve of the partial order of the pairs
  of an algebra `a` and an `x` with `a • x ≤ x`: its edges change the algebra and the module.
* In the types with the product, a monoid with a type on which it acts from the left is an object.
* Only the inclusions that keep the last vertex are asked to go to coCartesian edges, and these are.
* There are no left modules when the tensoring is constant, nor when the sections have images that
  are no algebras.
-/

namespace InfinityCat.LeftModuleObjectsSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

variable {A M : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)

/-- The maps into the infinity-category are the families of sections that are left modules at every
vertex; so its simplices of every dimension are such families. -/
theorem exists_comp_eq_curry_iff {K : SSet.{u}} (G : NDelta.{u} 1 ⊗ K ⟶ M) :
    (∃ h : K ⟶ leftModuleObjects p r, h ≫ (leftModules p r).ι = MonoidalClosed.curry G) ↔
      G ≫ r ≫ p = fst _ _ ∧ ∀ k : K _⦋0⦌, IsLeftModule p r (lift (𝟙 _) (SSet.const k) ≫ G) := by
  constructor
  · rintro ⟨h, hG⟩
    refine ⟨MonoidalClosed.curry_injective ?_, fun k => ?_⟩
    · rw [MonoidalClosed.curry_natural_right, ← hG, OrderedAction.curry_fst]
      have e := fibre_ι_comp ((ihom (NDelta.{u} 1)).map (r ≫ p))
        (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _))
      exact (congrArg (fun g => h ≫ Subcomplex.homOfLE inf_le_left ≫ g) e).trans
        ((congrArg (h ≫ ·) (comp_const _ _)).trans (comp_const _ _))
    · rw [← OrderedAction.homVertexEquiv_symm_curry, ← hG]
      exact (vertex_mem_fullSubcomplex_iff _).1 (h.app _ k).2.2
  · rintro ⟨hG, hv⟩
    refine ⟨Subcomplex.lift (MonoidalClosed.curry G) (le_inf (range_le_fibre _ _ _ ?_)
      (range_le_fullSubcomplex _ fun k => ?_)), Subcomplex.lift_ι _ _⟩
    · rw [← MonoidalClosed.curry_natural_right, hG, OrderedAction.curry_fst]
    · exact (congrArg (IsLeftModule p r) (OrderedAction.homVertexEquiv_symm_curry G k)).mpr (hv k)

/-- The objects are the left modules. -/
theorem exists_vertex_iff (F : NDelta.{u} 1 ⟶ M) :
    (∃ μ : (leftModuleObjects p r) _⦋0⦌, μ.1 = homVertexEquiv _ _ F) ↔ IsLeftModule p r F :=
  LeftModulesSanity.homVertexEquiv_mem_leftModules_iff p r F

/-- **Value.** A monoidal infinity-category acts on the point in one way, by the identity of `A`,
and there every algebra has one module: the forgetful map to the algebras is an isomorphism. -/
theorem exists_iso_algebraObjects :
    ∃ e : leftModuleObjects p (𝟙 A) ≅ algebraObjects p, e.hom = leftModulesToAlgebras p (𝟙 A) := by
  have hι : leftModulesToAlgebras p (𝟙 A) ≫ (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι =
      (leftModules p (𝟙 A)).ι := by
    rw [leftModulesToAlgebras, Subcomplex.lift_ι, CategoryTheory.Functor.map_id, Category.comp_id]
  have hle : DeltaAlg (𝟙 (NDelta.{u} 1)) p ≤ leftModules p (𝟙 A) := by
    refine le_inf ?_ fun Δ x hx v => ?_
    · rw [Category.id_comp]
      exact inf_le_left
    · have h : IsDeltaAlg _ p ((homVertexEquiv _ _).symm _) := hx.2 v
      exact (LeftModulesSanity.isLeftModule_id_iff _).2 h
  refine ⟨⟨leftModulesToAlgebras p (𝟙 A), Subcomplex.homOfLE hle, ?_, ?_⟩, rfl⟩
  · rw [← cancel_mono (leftModules p (𝟙 A)).ι]
    exact (Category.assoc _ _ _).trans (hι.trans (Category.id_comp _).symm)
  · rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, Category.assoc, hι]
    exact (Category.id_comp _).symm

section LeftTensored

variable {p r}

/-- For a left tensored infinity-category it is an infinity-category. -/
theorem quasicategory (hr : IsLeftTensored p r) : Quasicategory (leftModuleObjects p r) := by
  have : InnerFibration (r ≫ p) := hr.isCoCartesianFibration.1
  have : Quasicategory (fibre ((ihom (NDelta.{u} 1)).map (r ≫ p))
      (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _)) : SSet.{u}) := inferInstance
  exact quasicategory_inf_fullSubcomplex _ _

/-- It has a Cartesian fibration to the algebras, so that modules can be restricted along maps of
algebras, and the modules over one algebra are the fibre of that fibration. -/
theorem exists_isCartesianFibration (hr : IsLeftTensored p r) :
    ∃ θ : leftModuleObjects p r ⟶ algebraObjects p, IsCartesianFibration θ ∧
      ∀ a, Nonempty ((fibre θ a : SSet.{u}) ≅ leftModulesOver p r a) :=
  ⟨leftModulesToAlgebras p r, StatementNotions.isCartesianFibration_leftModulesToAlgebras hr,
    fun _ => ⟨Iso.refl _⟩⟩

end LeftTensored

section Regular

variable {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)

/-- The values of the algebras of a monoidal infinity-category. -/
noncomputable abbrev algebraValues : NDelta.{u} 1 ⊗ algebraObjects p ⟶ C :=
  MonoidalClosed.uncurry (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι

theorem algebraValues_comp : algebraValues p ≫ p = fst _ _ := by
  refine MonoidalClosed.curry_injective ?_
  rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry, OrderedAction.curry_fst]
  have e := fibre_ι_comp ((ihom (NDelta.{u} 1)).map p)
    (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _))
  exact (congrArg (Subcomplex.homOfLE inf_le_left ≫ ·) e).trans (comp_const _ _)

/-- The values of one algebra. -/
theorem lift_algebraValues (a : (algebraObjects p) _⦋0⦌) :
    lift (𝟙 _) (SSet.const a) ≫ algebraValues p = (homVertexEquiv _ _).symm a.1 := by
  rw [← OrderedAction.homVertexEquiv_symm_curry, MonoidalClosed.curry_uncurry]
  rfl

/-- The edges of `C` that forget the marked entry of an algebra taken as a module over itself: the
images under the algebra of the edges from `[n + 1]` to `[n]`. -/
noncomputable def regularEdges :
    NDelta.{u} 1 ⊗ algebraObjects p ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  MonoidalClosed.curry ((α_ _ _ _).inv ≫
    MonoidalClosed.uncurry NDelta.markedArrow.{u} ▷ _ ≫ algebraValues p)

theorem lift_regularEdges (a : (algebraObjects p) _⦋0⦌) :
    lift (𝟙 _) (SSet.const a) ≫ regularEdges p =
      NDelta.markedArrow ≫ (ihom (Δ[1] : SSet.{u})).map ((homVertexEquiv _ _).symm a.1) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left, regularEdges,
    MonoidalClosed.uncurry_curry, ← lift_algebraValues]
  have e : (Δ[1] : SSet.{u}) ◁ lift (𝟙 (NDelta.{u} 1)) (SSet.const a) ≫ (α_ _ _ _).inv ≫
      MonoidalClosed.uncurry NDelta.markedArrow.{u} ▷ algebraObjects p =
        MonoidalClosed.uncurry NDelta.markedArrow ≫ lift (𝟙 _) (SSet.const a) := by
    have e' : (Δ[1] : SSet.{u}) ◁ lift (𝟙 (NDelta.{u} 1)) (SSet.const a) ≫ (α_ _ _ _).inv =
        lift (𝟙 _) (SSet.const a) := by
      exact CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) (by simp)
    rw [← Category.assoc, e', lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
      comp_const]
  simp only [← Category.assoc] at e ⊢
  rw [e]

theorem regularEdges_arrowEnd : regularEdges p ≫ arrowEnd C 1 = algebraValues p := by
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have e : lift (SSet.const v) (𝟙 (NDelta.{u} 1 ⊗ algebraObjects p)) ≫
      (α_ _ _ _).inv ≫ MonoidalClosed.uncurry NDelta.markedArrow.{u} ▷ algebraObjects p =
        𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    have e' : lift (SSet.const v) (𝟙 (NDelta.{u} 1 ⊗ algebraObjects p)) ≫ (α_ _ _ _).inv ≫
        fst _ _ = fst _ _ ≫ lift (SSet.const v) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    simp only [Category.assoc, whiskerRight_fst, Category.id_comp]
    rw [reassoc_of% e', lift_const_uncurry, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  rw [regularEdges, curry_arrowEnd]
  simp only [← Category.assoc] at e ⊢
  rw [e, Category.id_comp]

theorem regularEdges_map :
    regularEdges p ≫ (ihom (Δ[1] : SSet.{u})).map p = fst _ _ ≫ NDelta.markedArrow := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left, regularEdges,
    MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc, algebraValues_comp,
    whiskerRight_fst]
  have e : (α_ (Δ[1] : SSet.{u}) (NDelta.{u} 1) (algebraObjects p)).inv ≫ fst _ _ =
      (Δ[1] : SSet.{u}) ◁ fst _ _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [reassoc_of% e]

theorem isDeltaAlg_vertex (a : (algebraObjects p) _⦋0⦌) :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) p ((homVertexEquiv _ _).symm a.1) :=
  (vertex_mem_fullSubcomplex_iff _).1 a.2.2

theorem ihomEdge_regularEdges (n : (NDelta.{u} 1) _⦋0⦌) (a : (algebraObjects p) _⦋0⦌) :
    ihomEdge ((regularEdges p).app (op ⦋0⦌) (n, a)) =
      ((homVertexEquiv _ _).symm a.1).app _ (ihomEdge ((NDelta.markedArrow.{u}).app _ n)) := by
  rw [← LeftModuleObjectSanity.ihomEdge_map]
  refine congrArg ihomEdge ?_
  have hy : (SSet.const a : NDelta.{u} 1 ⟶ algebraObjects p).app _ n = a :=
    SSet.const_app_vertex _ _
  exact (congrArg (fun z : (algebraObjects p) _⦋0⦌ => (regularEdges p).app (op ⦋0⦌) (n, z))
    hy.symm).trans (congrArg (fun φ => φ.app _ n) (lift_regularEdges p a))

/-- **Example.** A monoidal infinity-category acts on itself, and the forgetful map from the modules
to the algebras has a section, which takes every algebra as a left module over itself: the family of
the module over `[n]` is the value of the algebra at `[n + 1]`. -/
theorem exists_regular [hp : IsDeltaMonoidal 1 p] :
    ∃ s : algebraObjects p ⟶ leftModuleObjects p (selfTensored.toOperad p),
      s ≫ leftModulesToAlgebras p (selfTensored.toOperad p) = 𝟙 _ ∧
        ∀ a : (algebraObjects p) _⦋0⦌,
          (homVertexEquiv _ _).symm (s.app _ a).1 ≫ selfTensored.source p =
            NDelta.addMarked ≫ (homVertexEquiv _ _).symm a.1 := by
  have hle : Subcomplex.range (regularEdges p) ≤ selfTensored p := by
    refine selfTensored.range_le _ ?_ fun ⟨n, a⟩ => ?_
    · rw [regularEdges_map, ← Category.assoc, regularEdges_arrowEnd, algebraValues_comp]
    · rw [ihomEdge_regularEdges]
      exact (isDeltaAlg_vertex p a).2 _ (isCoCartesianEdge_id _)
        (LeftModuleObjectSanity.isInertEdge_markedArrow n)
  let G : NDelta.{u} 1 ⊗ algebraObjects p ⟶ (selfTensored p : SSet.{u}) :=
    Subcomplex.lift (regularEdges p) hle
  have hG : G ≫ selfTensored.toOperad p = algebraValues p := by
    rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, regularEdges_arrowEnd]
  have hs (a : (algebraObjects p) _⦋0⦌) : (lift (𝟙 _) (SSet.const a) ≫ G) ≫
      selfTensored.source p = NDelta.addMarked ≫ (homVertexEquiv _ _).symm a.1 := by
    rw [selfTensored.source, Category.assoc, Subcomplex.lift_ι_assoc, ← Category.assoc,
      lift_regularEdges, Category.assoc, map_arrowEnd, ← Category.assoc,
      NDelta.markedArrow_arrowEnd_zero]
  have hm (a : (algebraObjects p) _⦋0⦌) :
      IsLeftModule p (selfTensored.toOperad p) (lift (𝟙 _) (SSet.const a) ≫ G) := by
    refine ⟨?_, fun e he => selfTensored.isCoCartesianEdge_toBase hp.isCoCartesianFibration ?_⟩
    · rw [Category.assoc, hG, lift_algebraValues]
      exact isDeltaAlg_vertex p a
    · rw [show (selfTensored.source p).app _ ((lift (𝟙 _) (SSet.const a) ≫ G).app _ e) = _ from
        congrArg (fun φ => φ.app _ e) (hs a)]
      exact (isDeltaAlg_vertex p a).2 _ (isCoCartesianEdge_id _)
        (LeftModuleObjectSanity.isInertEdge_addMarked he)
  obtain ⟨s, h⟩ := (exists_comp_eq_curry_iff p (selfTensored.toOperad p) G).2
    ⟨by rw [← Category.assoc, hG, algebraValues_comp], hm⟩
  refine ⟨s, ?_, fun a => ?_⟩
  · rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, Category.assoc, leftModulesToAlgebras,
      Subcomplex.lift_ι, ← Category.assoc, h, ← MonoidalClosed.curry_natural_right, hG,
      MonoidalClosed.curry_uncurry, Category.id_comp]
  · rw [← hs, ← OrderedAction.homVertexEquiv_symm_curry, ← h]
    rfl

end Regular

section Ordered

open MonoidBar OrderedAction

variable {G X : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- **Example.** For an ordered monoid acting on a partial order the infinity-category is the nerve
of the pairs of an algebra `a` and a module `x` over it, ordered in both entries. -/
theorem nonempty_iso_nerve :
    Nonempty (nerve {z : G × X // (1 ≤ z.1 ∧ z.1 * z.1 ≤ z.1) ∧ z.1 • z.2 ≤ z.2} ≅
      leftModuleObjects (orderedBarProj G) (proj G X)) :=
  have := isIso_modulesMap (G := G) (X := X)
  ⟨asIso modulesMap⟩

/-- There is an object over the algebra of `a` with underlying object `x` exactly when
`a • x ≤ x`. -/
theorem exists_vertex_ordered_iff (a : G) (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (x : X) :
    (∃ μ : (leftModuleObjects (orderedBarProj G) (proj G X)) _⦋0⦌,
      (leftModulesToAlgebras (orderedBarProj G) (proj G X)).app _ μ = algebraVertex a h₁ h₂ ∧
        (leftModulesUnderlyingMap (orderedBarProj G) (proj G X)).app _ μ = elementPt G X x) ↔
      a • x ≤ x := by
  refine ⟨fun ⟨μ, hα, hx⟩ => (exists_leftModulesForget_iff a h₁ h₂ x).1
    ⟨⟨μ, (vertex_mem_fibre_iff _ _ _).2 hα⟩, hx⟩, fun hx => ?_⟩
  exact ⟨moduleVertex a h₁ h₂ x hx, leftModulesToAlgebras_moduleVertex a h₁ h₂ x hx,
    leftModulesUnderlyingMap_moduleVertex a h₁ h₂ x hx⟩

/-- **Non-example.** In the extended natural numbers with addition `0` underlies no object over the
algebra `⊤`. -/
theorem not_exists_vertex_top_zero : ¬ ∃ μ : (leftModuleObjects (orderedBarProj (Multiplicative ℕ∞))
      (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞))) _⦋0⦌,
    (leftModulesToAlgebras (orderedBarProj (Multiplicative ℕ∞))
        (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞))).app _ μ =
        algebraVertex (Multiplicative.ofAdd ⊤) (le_top (α := ℕ∞)) (le_top (α := ℕ∞)) ∧
      (leftModulesUnderlyingMap (orderedBarProj (Multiplicative ℕ∞))
        (proj (Multiplicative ℕ∞) (Multiplicative ℕ∞))).app _ μ =
        elementPt _ _ (Multiplicative.ofAdd (0 : ℕ∞)) :=
  fun h => absurd ((exists_vertex_ordered_iff _ _ _ _).1 h) (by decide)

/-- The base with the map from `[1]` to `[0]` given by a vertex of `[1]` as one further object: for
the first vertex the base itself is a module, and for the last vertex there is no module, since the
base does not send the inclusion of the last vertex to a coCartesian edge. -/
theorem nonempty_isEmpty_further :
    Nonempty ((leftModuleObjects (𝟙 (NDelta.{0} 1))
      (nerveMap (inducedFunctor (furtherArrow 1) ⋙ Arrow.rightFunc))) _⦋0⦌) ∧
    IsEmpty ((leftModuleObjects (𝟙 (NDelta.{0} 1))
      (nerveMap (inducedFunctor (furtherArrow 0) ⋙ Arrow.rightFunc))) _⦋0⦌) := by
  constructor
  · obtain ⟨μ, -⟩ := (exists_vertex_iff _ _ _).2 LeftModulesSanity.isLeftModule_furtherSection.{0}
    exact ⟨μ⟩
  · refine ⟨fun μ => ?_⟩
    obtain ⟨F, hF⟩ := (homVertexEquiv _ _).surjective μ.1
    have h := (exists_vertex_iff _ _ F).1 ⟨μ, hF.symm⟩
    refine not_isCoCartesianEdge_further 0 F ((Category.comp_id _).symm.trans h.isAlgebra.1) ?_
    exact (congrArg (fun q => IsCoCartesianEdge q _) (Category.comp_id _)).mp
      (h.isCoCartesianEdge _ ⟨fun _ i => by fin_cases i; rfl, rfl⟩)

end Ordered

section Action

open FoundationalLemmas.MonoidAction

attribute [local instance] isDeltaMonoidal_prodTypes

/-- **Example.** In the types with the product, a monoid with a type on which it acts from the left
is an object, with the map `(m, x) ↦ m • x` at the inclusion of `0` in `[1]`. -/
theorem exists_action (M X : Type) [Monoid M] [MulAction M X] :
    ∃ μ : (leftModuleObjects prodTypes (selfTensored.toOperad prodTypes)) _⦋0⦌,
      μ.1 = homVertexEquiv _ _ (actionModule M X) :=
  (exists_vertex_iff _ _ _).2 ((LeftModulesSanity.isLeftModule_selfTensored_iff _ _).2
    ((actionModule_toOperad M X).symm ▸ isLeftModuleObject_actionModule M X))

end Action

/-- When the tensoring is constant no section lies over an algebra, so there is no module. -/
theorem isEmpty_leftModuleObjects_const : IsEmpty ((leftModuleObjects (𝟙 (NDelta.{0} 1))
    (SSet.const (X := NDelta.{0} 1) (NDelta.pt fun _ => ⦋0⦌))) _⦋0⦌) := by
  refine ⟨fun μ => ?_⟩
  obtain ⟨F, hF⟩ := (homVertexEquiv _ _).surjective μ.1
  have h := ((LeftModulesSanity.homVertexEquiv_mem_leftModules_iff _ _ F).1
    ⟨μ, hF.symm⟩).isAlgebra.1
  have e : (SSet.const (NDelta.pt.{0} (fun _ : Fin 1 => ⦋0⦌)) : NDelta.{0} 1 ⟶ NDelta.{0} 1).app _
      (F.app _ (NDelta.pt fun _ => ⦋1⦌)) = NDelta.pt fun _ => ⦋1⦌ :=
    congrArg (fun φ => φ.app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) h
  exact absurd (congrFun (NDeltaSanity.pt_injective ((SSet.const_app_vertex _ _).symm.trans e)) 0)
    (fun h' => absurd (congrArg SimplexCategory.len h') (by simp))

/-- **Non-example.** The identity of the base lies over the diagonal of the base with itself, which
is a section of the first projection and no algebra; so there is no object. -/
theorem isEmpty_leftModuleObjects_diagonal :
    IsEmpty ((leftModuleObjects (nerveMap (CategoryTheory.Prod.fst DeltaOp DeltaOp))
      (nerveMap (Functor.diag DeltaOp))) _⦋0⦌) := by
  refine ⟨fun μ => ?_⟩
  obtain ⟨F, hF⟩ := (homVertexEquiv _ _).surjective μ.1
  have h := (exists_vertex_iff _ _ F).1 ⟨μ, hF.symm⟩
  have e : F = 𝟙 _ :=
    (Category.comp_id F).symm.trans ((Category.assoc _ _ _).symm.trans h.isAlgebra.1)
  exact LeftModulesSanity.not_isLeftModule_of_not_algebra (e ▸ h)

end InfinityCat.LeftModuleObjectsSanity

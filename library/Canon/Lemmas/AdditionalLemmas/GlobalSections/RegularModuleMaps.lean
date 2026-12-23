import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.CommutativeModules.FamiliesOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Operators.ModuleAction
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnitOfAdjunction

/-!
# Maps out of the regular module

A map of modules out of a commutative algebra `A`, as a module over itself, that lies over a map of
algebras `A ⟶ T` is determined by the value at the unit, through which it factors over `T`.  So if
it is invertible on underlying objects, then `A ⟶ T` is monic in the homotopy category.

## Main results

* `AdditionalLemmas.eq_of_comp_eq_of_action`: the argument in a category of operators.
* `AdditionalLemmas.mono_of_regularModule`: the map of algebras is monic.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.LocalizationExistence
open SSet.Truncated (HomotopyCategory)

namespace AdditionalLemmas

section

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
  {𝒜 : FinPtd.{w} ⥤ E} (h𝒜 : P.obj (𝒜.obj (FinPtd.of 0)) = FinPtd.of 0)

include hP h𝒜 in
/-- Let `T₁ : A ⟶ M`, `T₃ : A ⟶ B` and `T₂` be the components of a map of modules, with the actions
`𝒜.map (fold 2)` and `μ`. -/
theorem eq_of_comp_eq_of_action {M X B v : E} (hX : P.obj X = FinPtd.of 2)
    {p₀ : X ⟶ M} {p₁ : X ⟶ B} {μ : X ⟶ M} (h₀ : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 0) p₀)
    (h₁ : P.IsStronglyCocartesian (FinPtd.rho.{w} 2 1) p₁) {T₁ : 𝒜.obj (FinPtd.of 1) ⟶ M}
    {T₂ : 𝒜.obj (FinPtd.of 2) ⟶ X} {T₃ : 𝒜.obj (FinPtd.of 1) ⟶ B}
    (e₀ : 𝒜.map (FinPtd.rho.{w} 2 0) ≫ T₁ = T₂ ≫ p₀)
    (e₁ : 𝒜.map (FinPtd.rho.{w} 2 1) ≫ T₃ = T₂ ≫ p₁)
    (e₂ : 𝒜.map (FinPtd.fold.{w} 2) ≫ T₁ = T₂ ≫ μ) (hT : Mono T₁)
    {a b : v ⟶ 𝒜.obj (FinPtd.of 1)} (h : a ≫ T₃ = b ≫ T₃) : a = b := by
  let j : FinPtd.of.{w} 1 ⟶ FinPtd.of 2 := fun _ => some (1 : Fin 2)
  have hj : j ≫ FinPtd.fold.{w} 2 = 𝟙 _ := finOne_hom_ext.{w} rfl
  have hj₀ : j ≫ FinPtd.rho.{w} 2 0 = toBase ≫ FinPtd.fold.{w} 0 := finOne_hom_ext.{w} rfl
  have hj₁ : j ≫ FinPtd.rho.{w} 2 1 = 𝟙 _ := finOne_hom_ext.{w} rfl
  have hμ (c : v ⟶ 𝒜.obj (FinPtd.of 1)) : c ≫ T₁ = (c ≫ 𝒜.map j ≫ T₂) ≫ μ := by
    rw [Category.assoc, Category.assoc, ← e₂, ← 𝒜.map_comp_assoc, hj, 𝒜.map_id, Category.id_comp]
  let x : Fin 2 → E := fun i => if i = 0 then M else B
  let π : ∀ i, X ⟶ x i := Fin.cases p₀ fun i => Fin.cases p₁ (fun i => i.elim0) i
  have hπ : IsOperatorTuple P π := Fin.cases h₀ fun i => Fin.cases h₁ (fun i => i.elim0) i
  refine (cancel_mono T₁).1 ?_
  rw [hμ, hμ]
  refine congrArg (· ≫ μ) (hπ.hom_ext hP hX
    (Fin.cases ?_ fun i => Fin.cases ?_ (fun i => i.elim0) i))
  · change (a ≫ 𝒜.map j ≫ T₂) ≫ p₀ = (b ≫ 𝒜.map j ≫ T₂) ≫ p₀
    obtain ⟨h, hh⟩ := FurtherNotions.existsUnique_hom_empty hP h𝒜 v
    simp only [Category.assoc, ← e₀, ← 𝒜.map_comp_assoc, hj₀]
    rw [𝒜.map_comp, Category.assoc, ← Category.assoc, ← Category.assoc b, hh (a ≫ _), hh (b ≫ _)]
  · change (a ≫ 𝒜.map j ≫ T₂) ≫ p₁ = (b ≫ 𝒜.map j ≫ T₂) ≫ p₁
    simp only [Category.assoc, ← e₁, ← 𝒜.map_comp_assoc, hj₁]
    rwa [𝒜.map_id, Category.id_comp]

end

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The modules over all commutative algebras. -/
noncomputable abbrev allModules : (commutativeModules C.proj).Subcomplex :=
  fibre (commutativeModules.toFinPointed C.proj) (NFin.pt 1)

/-- The values of the modules at the semi-inert maps out of `{*, 1}`. -/
noncomputable abbrev moduleValues :
    nerve (SemiInertFrom.{u} 1) ⊗ (allModules C : SSet.{u}) ⟶ C.total :=
  SemiInertFrom.familyOf (allModules C).ι (fibre_ι_comp _ _)

variable {C} {M N : (allModules C : SSet.{u}) _⦋0⦌}

/-- The component of a map of modules at a semi-inert map. -/
noncomputable def moduleComponent (b : SemiInertFrom.{u} 1) (e : Edge M N) :
    hoObj ((moduleValues C).app _ (nerveEquiv.symm b, M)) ⟶
      hoObj ((moduleValues C).app _ (nerveEquiv.symm b, N)) :=
  HomotopyCategory.homMk
    ((pairEdge (Edge.id (nerveEquiv.symm b)) e).map (moduleValues C)).toTruncated

/-- The action on a module. -/
noncomputable def moduleMap {b b' : SemiInertFrom.{u} 1} (f : b ⟶ b')
    (M : (allModules C : SSet.{u}) _⦋0⦌) :
    hoObj ((moduleValues C).app _ (nerveEquiv.symm b, M)) ⟶
      hoObj ((moduleValues C).app _ (nerveEquiv.symm b', M)) :=
  HomotopyCategory.homMk ((pairEdge (nerve.edgeMk f) (Edge.id M)).map (moduleValues C)).toTruncated

/-- A map of modules commutes with the actions. -/
theorem moduleMap_component {b b' : SemiInertFrom.{u} 1} (f : b ⟶ b') (e : Edge M N) :
    moduleMap f M ≫ moduleComponent b' e = moduleComponent b e ≫ moduleMap f N :=
  homMk_square (moduleValues C) (nerve.edgeMk f) e

variable (A : (commutativeAlgebras C.proj) _⦋0⦌)

/-- The modules over `A` among all modules. -/
noncomputable def toAllModules :
    (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) ⟶ allModules C :=
  Subcomplex.lift ((underlying (commutativeModulesOver.proj C.proj A)).ι ≫
    (commutativeModulesOver C.proj A).ι) (range_le_fibre _ _ _ (fibre_ι_comp _ _))

/-- The regular module. -/
noncomputable abbrev regular : (allModules C : SSet.{u}) _⦋0⦌ :=
  (toAllModules A).app _ (regularModule C.proj A)

/-- The action of an algebra on itself is its multiplication. -/
theorem moduleMap_regular {b b' : SemiInertFrom.{u} 1} (f : b ⟶ b') :
    moduleMap f (regular A) = (algebraFunctor C A).map f.hom.right :=
  congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated) (Edge.ext
    (congrArg ((algebraSection C.proj A).app _) (ComposableArrows.arrowEquiv.injective rfl)))

/-- The projections of a module. -/
theorem isStronglyCocartesian_moduleMap {b b' : SemiInertFrom.{u} 1} (f : b ⟶ b')
    (hf : FinPtd.IsInert f.hom.right) (N : (allModules C : SSet.{u}) _⦋0⦌) :
    (homotopyIndex C.proj).IsStronglyCocartesian f.hom.right (moduleMap f N) := by
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C) ?_ _ ?_
  · exact commutativeModules.isCoCartesianEdge_value N.1
      ((SemiInertFrom.arrows 1).app _ (nerve.edgeMk f).edge) hf _
  · exact (congrArg (fun φ : nerve (SemiInertFrom.{u} 1) ⊗ (allModules C : SSet.{u}) ⟶ NFin.{u} =>
        φ.app (op ⦋1⦌) ((nerve.edgeMk f).edge, (Edge.id N).edge))
      (SemiInertFrom.familyOf_comp (allModules C).ι (fibre_ι_comp _ _))).trans
        (ComposableArrows.arrowEquiv.injective rfl)

/-- The identity of `{*, 1}`. -/
abbrev oneArrow : SemiInertFrom.{u} 1 :=
  .mk (𝟙 (FinPtd.of 1)) (FinPtd.isSemiInert_id _)

/-- The null map from `{*, 1}` to itself. -/
abbrev nullArrow : SemiInertFrom.{u} 1 :=
  .mk (noPoint (FinPtd.of.{u} 1)) (FinPtd.IsNull.isSemiInert fun _ => rfl)

/-- The inclusion of `{*, 1}` in `{*, 1, 2}`. -/
abbrev inclArrow : SemiInertFrom.{u} 1 :=
  .mk (T := FinPtd.of.{u} 2) (fun _ => some (0 : Fin 2))
    fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

variable {A} in
/-- **A map out of the regular module that is monic is monic on the algebra**. -/
theorem eq_of_comp_nullArrow_eq
    (t : ∀ b : SemiInertFrom.{u} 1, hoObj ((moduleValues C).app _ (nerveEquiv.symm b, regular A)) ⟶
      hoObj ((moduleValues C).app _ (nerveEquiv.symm b, N)))
    (ht : ∀ {b b' : SemiInertFrom.{u} 1} (f : b ⟶ b'),
      moduleMap f (regular A) ≫ t b' = t b ≫ moduleMap f N)
    (hm : Mono (t oneArrow)) {v : ((truncation 2).obj C.total).HomotopyCategory}
    {a b : v ⟶ (algebraFunctor C A).obj (FinPtd.of 1)}
    (h : a ≫ t nullArrow = b ≫ t nullArrow) : a = b := by
  let p₀ : inclArrow.{u} ⟶ oneArrow :=
    SemiInertFrom.homMk (FinPtd.rho.{u} 2 0) (finOne_hom_ext.{u} rfl)
  let p₁ : inclArrow.{u} ⟶ nullArrow :=
    SemiInertFrom.homMk (FinPtd.rho.{u} 2 1) (finOne_hom_ext.{u} rfl)
  let μ : inclArrow.{u} ⟶ oneArrow :=
    SemiInertFrom.homMk (FinPtd.fold.{u} 2) (finOne_hom_ext.{u} rfl)
  have e {b b' : SemiInertFrom.{u} 1} (f : b ⟶ b') :
      (algebraFunctor C A).map f.hom.right ≫ t b' = t b ≫ moduleMap f N :=
    (congrArg (· ≫ t b') (moduleMap_regular A f).symm).trans (ht f)
  exact eq_of_comp_eq_of_action (isOperatorCategory_homotopyIndex C) (𝒜 := algebraFunctor C A)
    (X := hoObj ((moduleValues C).app _ (nerveEquiv.symm inclArrow, N)))
    ((congrArg nerveEquiv (ConcreteCategory.congr_hom
      (NatTrans.congr_app (isOperadMap_algebraSection C.proj A).1 (op ⦋0⦌))
        (nerveEquiv.symm (FinPtd.of 0)))).trans (nerveEquiv.apply_symm_apply _))
    (congrArg (fun φ : nerve (SemiInertFrom.{u} 1) ⊗ (allModules C : SSet.{u}) ⟶ NFin.{u} =>
        nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm inclArrow, N)))
      (SemiInertFrom.familyOf_comp (allModules C).ι (fibre_ι_comp _ _)))
    (isStronglyCocartesian_moduleMap p₀ (isInert_rho 0) N)
    (isStronglyCocartesian_moduleMap p₁ (isInert_rho 1) N) (e p₀) (e p₁) (e μ) hm h

variable {A} {T : (commutativeAlgebras C.proj) _⦋0⦌}

variable (C) in
/-- The underlying object of a commutative algebra. -/
noncomputable abbrev algebraObject : (commutativeAlgebras C.proj) ⟶ C.total :=
  lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ algebraEval C.proj

/-- A map of modules lies over the identity of `⟨1⟩`. -/
theorem toFinPointed_edge (e : (allModules C : SSet.{u}) _⦋1⦌) :
    (commutativeModules.toFinPointed C.proj).app _ e.1 = NFin.{u}.σ 0 (NFin.pt 1) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (commutativeModules.toFinPointed
    C.proj) (NFin.pt 1)) (op ⦋1⦌)) e).trans (congrArg (fun α => NFin.{u}.map (Quiver.Hom.op α)
      (NFin.pt 1)) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- At the null map a map of modules is the map of algebras. -/
theorem app_nullArrow (e : (allModules C : SSet.{u}) _⦋1⦌) :
    (moduleValues C).app _ ((nerve (SemiInertFrom.{u} 1)).σ 0 (nerveEquiv.symm nullArrow), e) =
      (algebraObject C).app _ ((commutativeModules.toAlgebras C.proj).app _ e.1) := by
  refine (commutativeModules.value_of_mem_null e.1 ((SemiInertFrom.arrows 1).app _
    ((nerve (SemiInertFrom.{u} 1)).σ 0 (nerveEquiv.symm nullArrow))) (fun _ _ => rfl)
      (toFinPointed_edge e)).trans ?_
  exact congrArg ((algebraEval C.proj).app (op ⦋1⦌)) (Prod.ext rfl
    (ComposableArrows.arrowEquiv.injective rfl))

/-- At the identity a map of modules is the map of underlying objects. -/
theorem app_oneArrow (e : (allModules C : SSet.{u}) _⦋1⦌) :
    (moduleValues C).app _ ((nerve (SemiInertFrom.{u} 1)).σ 0 (nerveEquiv.symm oneArrow), e) =
      (commutativeModules.forget C.proj).app _ e.1 := by
  refine commutativeModules.value_congr rfl ?_ (toFinPointed_edge e)
  change _ = semiInertArrows.diagonal.app _ ((commutativeModules.toFinPointed C.proj).app _ e.1)
  rw [toFinPointed_edge]
  rfl

/-- The component at the identity is invertible if the map of underlying objects is. -/
theorem isIso_component_oneArrow {e : Edge M N} {x y : C.total _⦋0⦌} {f : Edge x y}
    (h : f.edge = (commutativeModules.forget C.proj).app _ e.edge.1) (hf : IsInvertibleEdge f) :
    IsIso (moduleComponent oneArrow e) :=
  (isInvertibleEdge_iff_isIso_class _).1
    (isInvertibleEdge_of_edge_eq (h.trans (app_oneArrow _).symm) hf)

/-- An edge that is equal to a monic one is monic. -/
theorem mono_homMk_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (h : e.edge = e'.edge) (he : Mono (HomotopyCategory.homMk e.toTruncated)) :
    Mono (HomotopyCategory.homMk e'.toTruncated) := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  exact Edge.ext h ▸ he

/-- If the composite of an identity and an edge is monic, then so is the edge. -/
theorem mono_homMk_of_comp {X : SSet.{u}} {x y z x' : X _⦋0⦌} {e : Edge x y} {f : Edge y z}
    (he : e.edge = (Edge.id x').edge)
    (h : Mono (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk f.toTruncated)) :
    Mono (HomotopyCategory.homMk f.toTruncated) := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ he).trans (Edge.id x').src_eq)
  obtain rfl : y = x := e.tgt_eq.symm.trans ((congrArg _ he).trans (Edge.id x).tgt_eq)
  have hi : HomotopyCategory.homMk e.toTruncated = 𝟙 _ :=
    (congrArg (fun e : Edge y y => HomotopyCategory.homMk e.toTruncated) (Edge.ext he)).trans
      (HomotopyCategory.homMk_id (V := (truncation 2).obj X) _)
  rwa [hi, Category.id_comp] at h

/-- **A map of modules out of the regular module that is invertible on objects is monic on
algebras.** -/
theorem mono_of_regularModule {ε : Edge A T}
    {M : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌}
    {N : (underlying (commutativeModulesOver.proj C.proj T) : SSet.{u}) _⦋0⦌}
    {e : Edge (regularModule C.proj A) M} (he : IsInvertibleEdge e)
    {ν : Edge (X := commutativeModules C.proj) M.1.1 N.1.1}
    (h₁ : (commutativeModules.toAlgebras C.proj).app _ ν.edge = ε.edge)
    (h₂ : (commutativeModules.toFinPointed C.proj).app _ ν.edge = NFin.{u}.σ 0 (NFin.pt 1))
    (hν : IsInvertibleEdge (ν.map (commutativeModules.forget C.proj))) :
    Mono (HomotopyCategory.homMk (ε.map (algebraObject C)).toTruncated) := by
  let ν' : Edge ((toAllModules A).app _ M) ((toAllModules T).app _ N) :=
    Edge.mk ⟨ν.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) h₂⟩ (Subtype.ext ν.src_eq)
      (Subtype.ext ν.tgt_eq)
  let e' := e.map (toAllModules A)
  have i₁ : IsIso (moduleComponent oneArrow e') := isIso_component_oneArrow rfl
    (he.map (toAllModules A ≫ (allModules C).ι ≫ commutativeModules.forget C.proj))
  have i₂ : IsIso (moduleComponent oneArrow ν') := isIso_component_oneArrow rfl hν
  let E₁ := (pairEdge (Edge.id (nerveEquiv.symm nullArrow)) e').map (moduleValues C)
  let E₂ := (pairEdge (Edge.id (nerveEquiv.symm nullArrow)) ν').map (moduleValues C)
  have hE₁ : E₁.edge = (Edge.id ((algebraObject C).app _ A)).edge :=
    (app_nullArrow e'.edge).trans ((congrArg _ (eq_σ_of_mem_fibre e.edge.1.2)).trans
      (SSet.σ_naturality_apply (algebraObject C) 0 A))
  have hE₂ : E₂.edge = (ε.map (algebraObject C)).edge :=
    (app_nullArrow ν'.edge).trans (congrArg _ h₁)
  refine mono_homMk_congr hE₂ (mono_homMk_of_comp hE₁ ⟨fun a b => ?_⟩)
  refine eq_of_comp_nullArrow_eq (N := (toAllModules T).app _ N)
    (fun b => moduleComponent b e' ≫ moduleComponent b ν') (fun f => ?_) inferInstance
  rw [← Category.assoc, moduleMap_component, Category.assoc, moduleMap_component, Category.assoc]

end AdditionalLemmas

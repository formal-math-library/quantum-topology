import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Semi-inert arrows out of the colour of the associative operad

* `SSet.AssocSemiInert.isInertOver_of_inert`: an edge of `N(Assoc^⊗)` over an inert map is
  inert, so every arrow out of `⟨1⟩` is semi-inert (`mem_semiInertArrows_of_one`).
* `SSet.AssocSemiInert.nullSection`: the null arrows `⟨1⟩ → ⟨n⟩` form a section of the target map
  on null arrows.  Restriction of algebras to the null arrows is therefore injective
  (`eq_of_null_comp_eq`).
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.AssocSemiInert

variable {C : SSet.{u}}

/-- Every map of `Fin∗` out of a set of at most one element is idle. -/
theorem idle_of_le_one {a b : FinPointed} (h : Subsingleton (Fin a)) (f : a ⟶ b) :
    FinPointed.idle f := by
  intro j i i' hi hi'
  rcases i with _ | i
  · cases f.hom.map_point.symm.trans hi
  rcases i' with _ | i'
  · cases f.hom.map_point.symm.trans hi'
  exact congrArg some (Subsingleton.elim i i')

/-- An edge of `N(Assoc^⊗)` over an inert map is inert. -/
theorem isInertOver_of_inert {e : assNerve.{u} _⦋1⦌}
    (h : FinPointed.inert (assProj.app _ e).down.hom) : IsInertOver assProj e :=
  ⟨h, AssCocartesian.isCocartesianEdge_assProj e h⟩

/-- An arrow of `Assoc^⊗` whose source has at most one element is semi-inert. -/
theorem mem_semiInertArrows_of_one {v : ((ihom Δ[1]).obj assNerve.{u}) _⦋0⦌}
    (h : (edgeOfArrowVertex v).down.obj 0 = (1 : ℕ)) :
    v ∈ (semiInertArrowCategory assProj.{u}).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff_pred _ _).2 ⟨idle_of_le_one ?_ _,
    fun _ _ _ hi => isInertOver_of_inert hi⟩
  change Subsingleton (Fin ((edgeOfArrowVertex v).down.obj 0 : ℕ))
  rw [h]
  infer_instance

/-- The null morphism out of `⟨1⟩`. -/
def nullHom (n : Assoc) : (show Assoc from (1 : ℕ)) ⟶ n :=
  ⟨FinPointed.ofPartial fun _ => none, fun _ => [], fun _ => List.nodup_nil, fun i j => by
    simp only [List.not_mem_nil, false_iff]
    exact Option.some_ne_none j ∘ Eq.symm⟩

/-- The null morphisms are natural in their target. -/
def nullNat : (Functor.const Assoc).obj (show Assoc from (1 : ℕ)) ⟶ 𝟭 Assoc where
  app := nullHom
  naturality {m n} φ := by
    refine (Category.id_comp _).trans (Ass.Hom.ext ?_ ?_)
    · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext ?_))
      rintro (_ | i)
      · exact (nullHom n).toFinPointed.hom.map_point.trans
          ((nullHom m ≫ φ).toFinPointed.hom.map_point).symm
      · exact φ.toFinPointed.hom.map_point.symm
    · funext j
      exact (List.flatMap_eq_nil_iff.2 fun _ _ => rfl).symm

/-- The functor `(0, n) ↦ ⟨1⟩`, `(1, n) ↦ ⟨n⟩` of the null morphisms. -/
def collapse : ULift.{u} (Fin 2) × Assoc ⥤ Assoc :=
  Functor.prod (Monotone.functor (f := ULift.down) fun _ _ h ↦ h) (𝟭 Assoc) ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ nullNat)

/-- The functor of null morphisms sends a morphism from the end `0` to the end `1` to a null
morphism. -/
theorem collapse_map_toFun {a b : Assoc} (f : ((⟨0⟩ : ULift.{u} (Fin 2)), a) ⟶ (⟨1⟩, b))
    (i : Option (Fin (1 : ℕ))) : (collapse.{u}.map f).toFinPointed.hom.toFun i = none := by
  rcases i with _ | i
  · exact (collapse.{u}.map f).toFinPointed.hom.map_point
  · change (nullHom a ≫ f.2).toFinPointed.hom.toFun (some i) = none
    exact f.2.toFinPointed.hom.map_point

/-- The homotopy of null morphisms from the constant map at `⟨1⟩` to the identity. -/
def nullHtpy : Δ[1] ⊗ assNerve.{u} ⟶ assNerve.{u} where
  app m := ↾fun p => ULift.up (Functor.prod' ((stdSimplex.isoNerve.{u} 1).hom.app m p.1) p.2.down ⋙
    collapse)
  naturality _ _ _ := rfl

/-- The end at `0` of the null homotopy is constant. -/
theorem nullHtpy_zero : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 assNerve.{u}) ≫ nullHtpy =
    const (assVertex 1) := by
  ext m s
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  rfl

/-- The end at `1` of the null homotopy is the identity. -/
theorem nullHtpy_one : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 assNerve.{u}) ≫ nullHtpy =
    𝟙 _ := by
  ext m s
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.id_comp _

/-- The arrow named by a vertex of the adjunct of a homotopy. -/
theorem edgeOfArrowVertex_curry {X Y : SSet.{u}} (F : Δ[1] ⊗ Y ⟶ X) (v : Y _⦋0⦌) :
    edgeOfArrowVertex ((curry F).app _ v) = yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ F) := by
  rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, lift_whiskerLeft, yonedaEquiv_symm_zero, comp_const]

/-- The adjunct of a homotopy, evaluated at an end. -/
theorem curry_comp_evalArrow {X Y : SSet.{u}} (F : Δ[1] ⊗ Y ⟶ X) (i : Fin 2) :
    curry F ≫ evalArrow X i = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Y) ≫ F := by
  rw [evalArrow, comp_lift_assoc, comp_const, Category.comp_id,
    show lift (const (stdSimplex.obj₀Equiv.symm i)) (curry F) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Y) ≫ (Δ[1] ◁ curry F) by
    rw [lift_whiskerLeft, Category.id_comp], Category.assoc]
  erw [whiskerLeft_curry_ihom_ev_app]

/-- The null morphisms are semi-inert. -/
theorem range_nullHtpy_le :
    Subcomplex.range (curry nullHtpy) ≤ semiInertArrowCategory assProj.{u} := by
  rintro n _ ⟨t, rfl⟩ g
  rw [← NatTrans.naturality_apply]
  refine (vertex_mem_fullSubcomplex_iff_pred _ _).1 (mem_semiInertArrows_of_one ?_)
  rw [edgeOfArrowVertex_curry]
  rfl

/-- The null morphisms as semi-inert arrows out of `⟨1⟩`. -/
def nullSection' : assNerve.{u} ⟶ operadSemiInertArrowsToOne assProj (assVertex.{u} 1) :=
  pullback.lift (Subcomplex.lift _ range_nullHtpy_le) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Subcomplex.lift_ι_assoc, comp_const, curry_comp_evalArrow, nullHtpy_zero])

/-- The null morphisms are null arrows. -/
theorem range_nullSection'_le : Subcomplex.range nullSection'.{u} ≤
    operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1) := by
  rintro m _ ⟨t, rfl⟩ g
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  generalize assNerve.map g.op t = v
  have hv : edgeOfArrowVertex ((semiInertArrowCategory assProj.{u}).ι.app _
      ((pullback.fst _ _ : operadSemiInertArrowsToOne assProj (assVertex.{u} 1) ⟶ _).app _
        (nullSection'.app _ v))) = yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ nullHtpy) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, nullSection', ← Category.assoc,
      pullback.lift_fst, Subcomplex.lift_ι, edgeOfArrowVertex_curry]
  intro i
  revert i
  rw [hv]
  exact fun i => collapse_map_toFun (a := v.down.obj 0) (b := v.down.obj 0) _ i

/-- The section of the target map on null arrows. -/
def nullSection :
    assNerve.{u} ⟶ (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1) : SSet.{u}) :=
  Subcomplex.lift nullSection' range_nullSection'_le

/-- The target of the null morphism to a place is that place. -/
theorem nullSection_target :
    nullSection ≫ (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι ≫
      operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) = 𝟙 _ := by
  rw [nullSection, Subcomplex.lift_ι_assoc, nullSection', operadSemiInertArrowsToOne.target,
    pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, curry_comp_evalArrow, nullHtpy_one]

/-- The source of every semi-inert arrow out of `⟨1⟩` is `⟨1⟩`. -/
theorem source_eq_const :
    pullback.fst _ _ ≫ (semiInertArrowCategory assProj.{u}).ι ≫ evalArrow _ 0 =
      (const (assVertex 1) : operadSemiInertArrowsToOne assProj (assVertex.{u} 1) ⟶ _) := by
  rw [pullback.condition, comp_const]

/-- Two maps that agree after the target map on null arrows agree. -/
theorem eq_of_null_comp_eq {A A' : assNerve.{u} ⟶ C}
    (h : (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι ≫
        operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) ≫ A =
      (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι ≫
        operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) ≫ A') : A = A' := by
  have h' := congrArg (nullSection.{u} ≫ ·) h
  have e := nullSection_target.{u}
  simp only [← Category.assoc] at h' e
  rwa [e, Category.id_comp, Category.id_comp] at h'

/-- The vertex of the maps over a base named by a map over it. -/
def overVertex {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  ArrowVertex.pullbackMk (diagramVertex F) (stdSimplex.obj₀Equiv.symm 0) (by
    rw [ArrowVertex.const_app, diagramVertex, ← yonedaEquiv_comp, ← curry_natural_right,
      Category.assoc, hF])

/-- The map named by `overVertex F` is `F`. -/
theorem toHom_overVertex {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (overVertex F hF) = F :=
  (congrArg homOfVertex (ArrowVertex.fst_pullbackMk _ _ _)).trans (homOfVertex_diagramVertex_eq F)

/-- A map named by a vertex of the maps over a base lies over it. -/
theorem toHom_comp {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have h := congrArg homOfVertex ((ArrowVertex.pullback_vertex_condition v).trans
    (ArrowVertex.const_app _ _))
  replace h := h.trans (homOfVertex_diagramVertex_eq f)
  refine Eq.trans ?_ h
  rw [relativeFunctorSpace.toHom, homOfVertex, homOfVertex,
    ← SSet.yonedaEquiv_symm_comp ((pullback.fst ((ihom A).map q) _).app _ v) ((ihom A).map q),
    uncurry_natural_right, Category.assoc]

/-- `A` as a functor on the semi-inert arrows out of `⟨1⟩`: the value at the target. -/
def regularPremodule (q : C ⟶ assNerve.{u}) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    (operadPremodules assProj (assVertex.{u} 1) q : SSet.{u}) _⦋0⦌ :=
  ⟨overVertex
      (operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) ≫
        relativeFunctorSpace.toHom A.1)
      (by rw [Category.assoc, toHom_comp, Category.comp_id]),
    ArrowVertex.mem_largestWith_zero.2 fun e he => by
      rw [toHom_overVertex]
      exact ArrowVertex.mem_largestWith_zero.1 A.2 _ he⟩

/-- The map named by the regular functor. -/
theorem toHom_regularPremodule (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom (regularPremodule q A).1 =
      operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) ≫
        relativeFunctorSpace.toHom A.1 :=
  toHom_overVertex _ (by rw [Category.assoc, toHom_comp, Category.comp_id])

end SSet.AssocSemiInert

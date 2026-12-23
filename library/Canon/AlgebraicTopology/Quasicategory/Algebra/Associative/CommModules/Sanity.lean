import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative.CommModules

universe u

noncomputable section

namespace SSet.CommModulesSanity

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

variable {C : SSet.{u}}

/-- `const y` evaluated at a vertex is `y`. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- A simplex of a `largestWith` subcomplex satisfies its predicate. -/
lemma of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- A simplex all of whose self-maps satisfy the predicate lies in `largestWith`. -/
lemma mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (h : ∀ g : ⦋n⦌ ⟶ ⦋n⦌, R (X.map g.op x)) :
    x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X n R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    exact h g
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- A vertex satisfying the predicate lies in `largestWith _ 0`. -/
lemma mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) :=
  SSet.CommModulesSanity.mem_largestWith fun g => by
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
lemma toHom_vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) :
    relativeFunctorSpace.toHom (SSet.CommModulesSanity.vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, SSet.CommModulesSanity.vertexOfHom,
    ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- The vertex of `Fun(Δ¹, X)` named by an edge of `X`. -/
def arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- The arrow named by `arrowVertex e` is `e`. -/
lemma edgeOfArrowVertex_arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) :
    edgeOfArrowVertex (SSet.CommModulesSanity.arrowVertex e) = e := by
  rw [edgeOfArrowVertex, SSet.CommModulesSanity.arrowVertex, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- Evaluating the arrow `arrowVertex e` at `i ∈ Δ¹` gives the vertex `i` of `e`. -/
lemma arrowVertex_evalArrow {X : SSet.{u}} (e : X _⦋1⦌) (i : Fin 2) :
    yonedaEquiv.symm (SSet.CommModulesSanity.arrowVertex e) ≫ evalArrow X i =
      const (stdSimplex.obj₀Equiv.symm i) ≫ yonedaEquiv.symm e := by
  rw [SSet.CommModulesSanity.arrowVertex, Equiv.symm_apply_apply, evalArrow, comp_lift_assoc,
    comp_const, Category.comp_id, ← Category.id_comp (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e)),
    ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_fst_assoc]

/-- Precomposition `Fun(K, C) → Fun(L, C)` with `i : L ⟶ K` on the named functors. -/
lemma homOfVertex_pre_app {K L : SSet.{u}} (i : L ⟶ K) (G : ((ihom K).obj C) _⦋0⦌) :
    homOfVertex (((pre i).app C).app _ G) = i ≫ homOfVertex G := by
  rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc,
    lift_whiskerRight, Category.id_comp, ← Category.assoc, comp_lift, Category.comp_id]
  congr 2

/-- Every edge is coCartesian for an identity map (the horn's lift is the base simplex). -/
lemma isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ
        fac_left := sq.w.symm.trans (Category.comp_id _)
        fac_right := Category.comp_id _ }⟩⟩

/-- Every map of `Fin∗` out of `⟨1⟩` is semi-inert. -/
lemma idle_of_one {b : FinPointed} (f : (FinPointed.of 1 : FinPointed) ⟶ b) :
    FinPointed.idle f := by
  intro j i i' hi hi'
  cases i with
  | none => exact absurd (f.hom.map_point.symm.trans hi) (by simp only [reduceCtorEq,
      not_false_eq_true])
  | some i =>
    cases i' with
    | none => exact absurd (f.hom.map_point.symm.trans hi') (by simp only [reduceCtorEq,
        not_false_eq_true])
    | some i' => exact congrArg some (Subsingleton.elim i i')

/-- The null map `⟨1⟩ → ⟨0⟩`. -/
def nullFromOne : FinPointed.of 1 ⟶ FinPointed.of 0 := FinPointed.ofPartial fun _ => none

/-- `α : ⟨1⟩ → ⟨2⟩`, the inclusion of the point `2`. -/
def slotTwo : FinPointed.of 1 ⟶ FinPointed.of 2 := FinPointed.ofPartial fun _ => some 1

/-- The fold `⟨2⟩ → ⟨1⟩`, both points to `1`. -/
def fold : FinPointed.of 2 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun _ => some 0

/-- The object of `K_Comm ×_{N(Fin∗)} {⟨1⟩}` (under `e₀`) named by `f : ⟨1⟩ → ⟨m⟩`. -/
def arrowFromOneVertex {m : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of m) :
    (operadSemiInertArrowsToOne (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm
    ⟨SSet.CommModulesSanity.arrowVertex (finStarEdge.{u} f),
      fun g => by
        rw [Subsingleton.elim g (𝟙 _), op_id, Functor.map_id_apply]
        refine ⟨?_, fun _ _ _ hi => ⟨hi, SSet.CommModulesSanity.isCocartesianEdge_id _⟩⟩
        show FinPointed.idle (edgeOfArrowVertex
          (SSet.CommModulesSanity.arrowVertex (finStarEdge.{u} f))).down.hom
        rw [SSet.CommModulesSanity.edgeOfArrowVertex_arrowVertex]
        exact SSet.CommModulesSanity.idle_of_one f⟩) (𝟙 _) (by
    rw [Category.id_comp, ← Category.assoc]
    change yonedaEquiv.symm (SSet.CommModulesSanity.arrowVertex (finStarEdge.{u} f)) ≫
      evalArrow _ 0 = _
    rw [SSet.CommModulesSanity.arrowVertex_evalArrow]
    rfl))

/-- `f : ⟨1⟩ → ⟨m⟩` is a null arrow exactly when it sends everything to `∗`. -/
lemma arrowFromOneVertex_mem_iff {m : ℕ} (f : FinPointed.of 1 ⟶ FinPointed.of m) :
    SSet.CommModulesSanity.arrowFromOneVertex.{u} f ∈
        (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)).obj (op ⦋0⦌) ↔
      ∀ i, f.hom.toFun i = none := by
  have key : (∀ i, (edgeOfArrowVertex
      ((semiInertArrowCategory (𝟙 finPointedNerve.{u})).ι.app _
        ((pullback.fst _ _ : operadSemiInertArrowsToOne (𝟙 finPointedNerve.{u})
          (finStarVertex.{u} 1) ⟶ _).app _
        (SSet.CommModulesSanity.arrowFromOneVertex f)))).down.hom.hom.toFun i = none) ↔
      ∀ i, f.hom.toFun i = none := by
    rw [SSet.CommModulesSanity.arrowFromOneVertex, ← yonedaEquiv_comp, pullback.lift_fst]
    change (∀ i, (edgeOfArrowVertex (SSet.CommModulesSanity.arrowVertex
      (finStarEdge.{u} f))).down.hom.hom.toFun i = none) ↔ _
    rw [SSet.CommModulesSanity.edgeOfArrowVertex_arrowVertex]
    exact Iff.rfl
  refine ⟨fun H => key.1 ?_, fun H g => ?_⟩
  · have := H (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · rw [Subsingleton.elim g (𝟙 _), op_id, Functor.map_id_apply]
    exact key.2 H

/-- `[1] × [1] → [2]`, `(0, t) ↦ 0`, `(1, t) ↦ 1 + t`. -/
def actionCollapse : Δ[1] ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) where
  app m := TypeCat.ofHom fun p : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m => stdSimplex.objMk
    { toFun j := ⟨if (stdSimplex.asOrderHom p.1 j : ℕ) = 0 then 0
        else 1 + (stdSimplex.asOrderHom p.2 j : ℕ), by
          have := (stdSimplex.asOrderHom p.2 j).isLt
          change _ < 3
          split_ifs <;> omega⟩
      monotone' a b h := by
        have h1 := (stdSimplex.asOrderHom p.1).monotone h
        have h2 := (stdSimplex.asOrderHom p.2).monotone h
        simp only [Fin.le_def] at h1 h2 ⊢
        split_ifs <;> omega }
  naturality _ _ _ := rfl

/-- The edge named by the vertex `v` of `curry F : Y → Fun(Δ¹, X)`. -/
lemma edgeOfArrowVertex_curry {X Y : SSet.{u}} (F : Δ[1] ⊗ Y ⟶ X) (v : Y _⦋0⦌) :
    edgeOfArrowVertex ((curry F).app _ v) = yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ F) := by
  rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, lift_whiskerLeft, yonedaEquiv_symm_zero, comp_const]

/-- The 2-simplex `⟨1⟩ → ⟨2⟩ → ⟨1⟩` (`α`, then the fold) of `N(Fin∗)`. -/
def foldSimplex : finPointedNerve.{u} _⦋2⦌ :=
  ULift.up (ComposableArrows.mk₂ SSet.CommModulesSanity.slotTwo SSet.CommModulesSanity.fold)

/-- The action square of `Fun(Δ¹, N(Fin∗))`: from `α : ⟨1⟩ → ⟨2⟩` to `id_⟨1⟩`, with
source side `id_⟨1⟩` and target side the fold `⟨2⟩ → ⟨1⟩`. -/
def foldSquare : Δ[1] ⟶ (ihom Δ[1]).obj finPointedNerve.{u} :=
  curry (SSet.CommModulesSanity.actionCollapse ≫
    yonedaEquiv.symm SSet.CommModulesSanity.foldSimplex)

/-- `K_Comm` of this module is `K_O` at `O = Comm`: the semi-inert arrows of `N(Fin∗)` are those of
`semiInertArrowCategory (𝟙 N(Fin∗))`, on which `commModules` is built.
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem operadSemiInertArrows_id_eq_semiInertArrows :
    semiInertArrowCategory (𝟙 finPointedNerve.{u}) = semiInertArrows.{u} := by
  refine le_antisymm (le_sSup fun v hv => ?_) (sSup_le fun B hB n t ht g => ?_)
  · have h : IsSemiInertArrow (𝟙 finPointedNerve.{u}) (edgeOfArrowVertex v) := by
      simpa using hv (𝟙 _)
    exact h.1
  · exact ⟨hB _ (B.map g.op ht),
      fun _ _ _ hi => ⟨hi, SSet.CommModulesSanity.isCocartesianEdge_id _⟩⟩

/-- The action edge (HA Construction 3.3.3.1 at `O = Comm`, `X = ⟨1⟩`): the square from
`α : ⟨1⟩ → ⟨2⟩` (the point `2`) to `id_⟨1⟩`, lying over the fold `⟨2⟩ → ⟨1⟩` by the target, is an
edge of the index `K_Comm ×_{N(Fin∗)} {⟨1⟩}` of `commModuleFunctors` (the fibre of `e₀`).
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem exists_foldSquare_lift :
    ∃ a : Δ[1] ⟶ operadSemiInertArrowsToOne (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1),
      a ≫ pullback.fst _ _ ≫ Subcomplex.ι _ = SSet.CommModulesSanity.foldSquare := by
  have hr : Subcomplex.range SSet.CommModulesSanity.foldSquare.{u} ≤
      semiInertArrowCategory (𝟙 finPointedNerve.{u}) := by
    rintro n _ ⟨t, rfl⟩ g
    rw [← NatTrans.naturality_apply]
    generalize (Δ[1] : SSet.{u}).map g.op t = v
    rw [SSet.CommModulesSanity.foldSquare, SSet.CommModulesSanity.edgeOfArrowVertex_curry]
    exact ⟨SSet.CommModulesSanity.idle_of_one _,
      fun _ _ _ hi => ⟨hi, SSet.CommModulesSanity.isCocartesianEdge_id _⟩⟩
  have h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      SSet.CommModulesSanity.actionCollapse.{u} = const (stdSimplex.obj₀Equiv.symm 0) := by
    ext ⟨n⟩ x
    induction n using SimplexCategory.rec with | _ m
    ext j
    rfl
  refine ⟨pullback.lift (Subcomplex.lift _ hr) (stdSimplex.isTerminalObj₀.from _) ?_, ?_⟩
  · rw [Subcomplex.lift_ι_assoc, comp_const, SSet.CommModulesSanity.foldSquare, evalArrow,
      comp_lift_assoc, comp_const, Category.comp_id, show lift (const (stdSimplex.obj₀Equiv.symm 0))
        (curry (SSet.CommModulesSanity.actionCollapse.{u} ≫
          yonedaEquiv.symm SSet.CommModulesSanity.foldSimplex)) =
          lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (Δ[1] ◁ curry _) by
        rw [lift_whiskerLeft, Category.id_comp], Category.assoc]
    erw [whiskerLeft_curry_ihom_ev_app]
    erw [reassoc_of% h0]
    rw [const_comp]
    exact congrArg const (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  · rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]

/-- The null arrow `⟨1⟩ → ⟨0⟩` is one of the null arrows `⟨1⟩ → Y` (the copy of `N(Fin∗)`).
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem nullFromOne_mem_operadNullArrowsToOne :
    SSet.CommModulesSanity.arrowFromOneVertex.{u} SSet.CommModulesSanity.nullFromOne ∈
      (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)).obj (op ⦋0⦌) :=
  (SSet.CommModulesSanity.arrowFromOneVertex_mem_iff _).2 fun i => by
    rcases i with _ | ⟨k⟩ <;> rfl

/-- Degenerate case: `id_⟨1⟩` (semi-inert, the module object itself) is not a null arrow.
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem id_not_mem_operadNullArrowsToOne :
    SSet.CommModulesSanity.arrowFromOneVertex.{u} (𝟙 (FinPointed.of 1)) ∉
      (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)).obj (op ⦋0⦌) :=
  fun h => Option.some_ne_none (0 : Fin 1)
    ((SSet.CommModulesSanity.arrowFromOneVertex_mem_iff _).1 h (some 0))

end SSet.CommModulesSanity

namespace SSet

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

variable {C : SSet.{u}}

/-- A functor `K_Comm ×_{N(Fin∗)} {⟨1⟩} → C^⊗` lies in `Mod^Comm(C)_⟨1⟩` exactly when it carries
the arrows with inert target component to inert edges of `C^⊗`.
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem mem_commModuleFunctors_iff (q : C ⟶ finPointedNerve.{u})
    (v : (relativeFunctorSpace (operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u})
      (finStarVertex.{u} 1)) q) _⦋0⦌) :
    v ∈ (commModuleFunctors q).obj (op ⦋0⦌) ↔
      ∀ e, FinPointed.inert ((operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u})
          (finStarVertex.{u} 1)).app _ e).down.hom →
        IsInertOver q ((relativeFunctorSpace.toHom v).app _ e) := by
  refine ⟨fun hv e he => ?_, fun h => SSet.CommModulesSanity.mem_largestWith_zero fun e he => ?_⟩
  · have := SSet.CommModulesSanity.of_mem_largestWith hv e
      ⟨he, SSet.CommModulesSanity.isCocartesianEdge_id _⟩
    rwa [Category.comp_id] at this
  · rw [Category.comp_id]
    exact h e he.1

/-- Fibre characterisation: the functor of a module `M ∈ Mod_A(C)`, restricted to the null arrows
`⟨1⟩ → Y` (the copy of `N(Fin∗)`), is `A` composed with the target map `e₁`.
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem commModules_restrict_nullArrows (q : C ⟶ finPointedNerve.{u})
    (A : finPointedNerve.{u} ⟶ C) (M : (commModules q A) _⦋0⦌) :
    (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)).ι ≫
      relativeFunctorSpace.toHom
        ((commModuleFunctors q).ι.app _ ((pullback.fst _ _ : commModules q A ⟶ _).app _ M)) =
      (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)).ι ≫
        operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1) ≫ A := by
  have hc := congrArg (fun φ => φ.app (op ⦋0⦌) M) (pullback.condition
    (f := (commModuleFunctors q).ι ≫ pullback.fst _ _ ≫
      (pre (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)).ι).app C)
    (g := const (X := Δ[0]) (yonedaEquiv (curry (fst _ Δ[0] ≫
      (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1)).ι ≫
      operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1) ≫ A)))))
  simp only [NatTrans.comp_app, types_comp_apply, SSet.CommModulesSanity.const_app_zero] at hc
  rw [relativeFunctorSpace.toHom, ← SSet.CommModulesSanity.homOfVertex_pre_app, hc, homOfVertex,
    Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Instance: the unit module. Over the terminal operad `Comm^⊗ = N(Fin∗)` (`q = 𝟙`) and its unit
algebra `A = 𝟙`, the target map `e₁` is a vertex of `Mod_A(C)`.
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem nonempty_commModules_id :
    Nonempty ((commModules (𝟙 finPointedNerve.{u}) (𝟙 _)) _⦋0⦌) := by
  let v := SSet.CommModulesSanity.vertexOfHom (q := 𝟙 finPointedNerve.{u})
    (operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1))
    (Category.comp_id _)
  have hv : v ∈ (commModuleFunctors (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) :=
    SSet.CommModulesSanity.mem_largestWith_zero fun e he => by
      rw [SSet.CommModulesSanity.toHom_vertexOfHom, Category.comp_id]
      exact ⟨he.1, SSet.CommModulesSanity.isCocartesianEdge_id _⟩
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm ⟨v, hv⟩) (𝟙 Δ[0]) ?_)⟩
  conv_rhs => rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _),
    Equiv.symm_apply_apply, Category.comp_id]
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) (yonedaEquiv_symm_comp
    (X := (commModuleFunctors (𝟙 finPointedNerve.{u}) : SSet.{u})) (n := ⦋0⦌) ⟨v, hv⟩
    (commModuleFunctors (𝟙 finPointedNerve.{u})).ι)).trans ?_
  change yonedaEquiv.symm v ≫ _ = _
  simp only [v]
  rw [SSet.CommModulesSanity.vertexOfHom, Equiv.symm_apply_apply, pullback.lift_fst_assoc,
    curry_pre_app, whiskerRight_fst_assoc]

end SSet

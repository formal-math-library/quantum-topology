import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

universe u

noncomputable section

namespace SSet.ModulesAtNonAlgebraWidening

open CategoryTheory Limits Simplicial Opposite MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory

/-- `Δ[0]` has one simplex in each degree. -/
theorem stdSimplex_zero_ext' (n : SimplexCategory) (a b : (Δ[0] : SSet.{u}).obj (op n)) : a = b :=
  yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
theorem mem_largestWith_zero' {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌} (h : R s) :
    s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hs (t : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm s).app _ t = s := by
    rw [stdSimplex_zero_ext' _ t (yonedaEquiv (𝟙 _)), ← yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  refine (show Subcomplex.range (yonedaEquiv.symm s) ≤ Subcomplex.largestWith X 0 R from
    le_sSup ?_) (op ⦋0⦌) ⟨yonedaEquiv (𝟙 _), hs _⟩
  rintro _ ⟨t, rfl⟩
  rw [hs]
  exact h

/-- Every edge is coCartesian for an identity. -/
theorem isCocartesianEdge_id (X : SSet.{u}) (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm }⟩⟩

/-- The functor named by `yonedaEquiv (curry (fst _ Δ[0] ≫ g))` is `g`. -/
theorem homOfVertex_curry_fst' {X Y : SSet.{u}} (g : X ⟶ Y) :
    homOfVertex (yonedaEquiv (curry (fst X Δ[0] ≫ g))) = g := by
  rw [homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- `homOfVertex` after restriction `Fun(A, C) → Fun(A', C)` along `g`. -/
theorem homOfVertex_comp_pre {A A' C : SSet.{u}} (g : A' ⟶ A) (y : Δ[0] ⟶ (ihom A).obj C) :
    homOfVertex (yonedaEquiv (y ≫ (pre g).app C)) = g ≫ homOfVertex (yonedaEquiv y) := by
  simp only [homOfVertex, Equiv.symm_apply_apply, uncurry_pre_app]
  rw [← Category.assoc, lift_whiskerRight, Category.id_comp, ← Category.assoc, comp_lift,
    Category.comp_id]
  congr 2

/-- Every map into `Fun_X(A, X)` (over `𝟙 X`) names `f`. -/
theorem comp_fst_relativeFunctorSpace {A X Z : SSet.{u}} (f : A ⟶ X)
    (x : Z ⟶ relativeFunctorSpace f (𝟙 X)) :
    x ≫ pullback.fst _ _ = const (yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
  have e : (ihom A).map (𝟙 X) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  calc x ≫ pullback.fst _ _ = x ≫ pullback.fst _ _ ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = x ≫ pullback.fst _ _ ≫ (ihom A).map (𝟙 X) :=
      congrArg (fun φ => x ≫ pullback.fst _ _ ≫ φ) e.symm
    _ = x ≫ pullback.snd _ _ ≫ const _ := by rw [pullback.condition]
    _ = const _ := by rw [← Category.assoc, comp_const]

/-- The point `f` of `Fun_X(A, X)`. -/
def functorPoint {A X : SSet.{u}} (f : A ⟶ X) : Δ[0] ⟶ relativeFunctorSpace f (𝟙 X) :=
  pullback.lift (const (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])

/-- The functor named by `functorPoint f` is `f`. -/
theorem toHom_functorPoint {A X : SSet.{u}} (f : A ⟶ X) :
    relativeFunctorSpace.toHom (yonedaEquiv (functorPoint f)) = f := by
  rw [relativeFunctorSpace.toHom, ← yonedaEquiv_comp, comp_fst_relativeFunctorSpace,
    yonedaEquiv_const, homOfVertex_curry_fst']

/-- `e₁` lies in `Mod^O(O)_X` (it carries inert edges of `K_O` to inert edges). -/
theorem functorPoint_target_mem {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (X : O _⦋0⦌) :
    yonedaEquiv (functorPoint (operadSemiInertArrowsToOne.target pO X)) ∈
      (operadPremodules pO X (𝟙 O)).obj (op ⦋0⦌) := by
  unfold operadPremodules edgePreservingFunctors
  refine mem_largestWith_zero' fun e he => ?_
  rw [toHom_functorPoint, Category.id_comp]
  exact he

/-- `e₁` as a vertex of `Mod^O(O)_X`. -/
abbrev operadModuleVertex {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (X : O _⦋0⦌) :
    (operadPremodules pO X (𝟙 O) : SSet.{u}) _⦋0⦌ :=
  ⟨yonedaEquiv (functorPoint (operadSemiInertArrowsToOne.target pO X)),
    functorPoint_target_mem pO X⟩

/-- The point of `Mod^O_𝟙(O)_X`. -/
def operadModulePoint {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (X : O _⦋0⦌) :
    Δ[0] ⟶ operadModules pO X (𝟙 O) (𝟙 O) :=
  pullback.lift (yonedaEquiv.symm (operadModuleVertex pO X)) (𝟙 _) (by
    have h1 : yonedaEquiv.symm (operadModuleVertex pO X) ≫
        (operadPremodules pO X (𝟙 O)).ι = functorPoint _ := by
      rw [yonedaEquiv_symm_comp]
      exact yonedaEquiv.symm_apply_apply _
    rw [reassoc_of% h1, reassoc_of% (comp_fst_relativeFunctorSpace _ (functorPoint _)),
      const_comp, Category.id_comp, ← yonedaEquiv_comp, curry_pre_app, whiskerRight_fst_assoc,
      Category.comp_id])

/-- Maps into `Mod^O_A(O)_X` (at `q = 𝟙`) agree, for every `A`. -/
theorem operadModules_id_ext {O Z : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (X : O _⦋0⦌)
    (A : O ⟶ O) (f g : Z ⟶ operadModules pO X (𝟙 O) A) : f = g := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← cancel_mono (Subcomplex.ι _)]
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [comp_fst_relativeFunctorSpace, comp_fst_relativeFunctorSpace]

/-- The edge named by the vertex `v` of `curry F : Y → Fun(Δ¹, X)`. -/
theorem edgeOfArrowVertex_curry {X Y : SSet.{u}} (F : Δ[1] ⊗ Y ⟶ X) (v : Y _⦋0⦌) :
    edgeOfArrowVertex ((curry F).app _ v) = yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ F) := by
  rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, lift_whiskerLeft, yonedaEquiv_symm_zero, comp_const]

/-- Every map of `Fin∗` out of `⟨1⟩` is semi-inert. -/
theorem idle_of_one {b : FinPointed} (f : (FinPointed.of 1 : FinPointed) ⟶ b) :
    FinPointed.idle f := by
  intro j i i' hi hi'
  cases i with
  | none => exact absurd (f.hom.map_point.symm.trans hi) (by simp)
  | some i =>
    cases i' with
    | none => exact absurd (f.hom.map_point.symm.trans hi') (by simp)
    | some i' => exact congrArg some (Subsingleton.elim i i')

/-- `δ₀` of an edge is its value at the vertex `1`. -/
theorem const_one_comp {W X : SSet.{u}} (f : X _⦋1⦌) :
    (const (stdSimplex.obj₀Equiv.symm 1) : W ⟶ Δ[1]) ≫ yonedaEquiv.symm f = const (X.δ 0 f) := by
  rw [const_comp]
  congr 1
  change X.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm 1)).op f = X.map _ f
  have h : (stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) : ⦋0⦌ ⟶ ⦋1⦌) =
      SimplexCategory.δ 0 := by
    ext i
    fin_cases i
    rfl
  rw [h]

/-- `δ₁` of an edge is its value at the vertex `0`. -/
theorem const_zero_comp {W X : SSet.{u}} (f : X _⦋1⦌) :
    (const (stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[1]) ≫ yonedaEquiv.symm f = const (X.δ 1 f) := by
  rw [const_comp]
  congr 1
  change X.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm 0)).op f = X.map _ f
  have h : (stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) : ⦋0⦌ ⟶ ⦋1⦌) =
      SimplexCategory.δ 1 := by
    ext i
    fin_cases i
    rfl
  rw [h]

/-- The curry of `F : Δ¹ × Y → X`, evaluated at the vertex `i` of `Δ¹`. -/
theorem curry_comp_evalArrow {X Y : SSet.{u}} (F : Δ[1] ⊗ Y ⟶ X) (i : Fin 2) :
    curry F ≫ evalArrow X i = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Y) ≫ F := by
  rw [evalArrow, comp_lift_assoc, comp_const, Category.comp_id,
    show lift (const (stdSimplex.obj₀Equiv.symm i)) (curry F) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Y) ≫ (Δ[1] ◁ curry F) by
    rw [lift_whiskerLeft, Category.id_comp], Category.assoc]
  erw [whiskerLeft_curry_ihom_ev_app]

/-- A point of `Y` whose vertex satisfies `S` lies in the full subcomplex on `S`. -/
theorem range_le_fullSubcomplex {Y : SSet.{u}} (S : Y _⦋0⦌ → Prop) (f : Δ[0] ⟶ Y)
    (h : S (yonedaEquiv f)) : Subcomplex.range f ≤ fullSubcomplex Y S := by
  rintro n _ ⟨t, rfl⟩ g
  have e : Y.map g.op (f.app n t) = yonedaEquiv f := by
    rw [← NatTrans.naturality_apply,
      stdSimplex_zero_ext' ⦋0⦌ ((Δ[0] : SSet.{u}).map g.op t) (yonedaEquiv (𝟙 _)),
      ← yonedaEquiv_comp, Category.id_comp]
  rw [e]
  exact h

/-- Degenerate: `Mod^Assoc_A(Assoc^⊗)` at the colour `⟨1⟩`, for `q = 𝟙` and `A` the constant map
at `⟨0⟩`, has at most one point: every two maps into it agree. -/
theorem operadModules_const_ext {Z : SSet.{u}}
    (f g : Z ⟶ operadModules assProj.{u} (assVertex 1) (𝟙 assNerve.{u}) (const (assVertex 0))) :
    f = g :=
  operadModules_id_ext _ _ _ f g

/-- The constant map `A` at `⟨0⟩` is no section of `q = 𝟙 : Assoc^⊗ → Assoc^⊗`: `A ≫ q` sends the
vertex `⟨1⟩` to `⟨0⟩`. An algebra object of `q` is a section of `q` (carrying inert edges to inert
edges); this one is not. -/
theorem const_comp_id_ne_id :
    (const (assVertex 0) : assNerve.{u} ⟶ assNerve.{u}) ≫ 𝟙 assNerve.{u} ≠ 𝟙 assNerve.{u} := by
  intro h
  have h2 := congrArg (fun φ : assNerve.{u} ⟶ assNerve.{u} =>
    ((φ.app _ (assVertex 1)).down.obj 0 : ℕ)) h
  exact absurd (show (0 : ℕ) = 1 from h2) zero_ne_one

/-- The null map `⟨1⟩ → ⟨1⟩` of `Fin∗`, sending the point of `⟨1⟩°` to the base point. -/
def nullOne : (FinPointed.of 1 : FinPointed) ⟶ FinPointed.of 1 :=
  FinPointed.ofPartial fun _ => none

/-- `nullOne` as a point of `Fun(Δ¹, N(Fin∗))`. -/
def nullArrow : Δ[0] ⟶ (ihom Δ[1]).obj finPointedNerve.{u} :=
  curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm (finStarEdge nullOne))

/-- `nullOne` is a semi-inert arrow of `N(Fin∗)` over `pO = 𝟙`. -/
theorem range_nullArrow_le :
    Subcomplex.range nullArrow.{u} ≤ semiInertArrowCategory (𝟙 finPointedNerve.{u}) := by
  rintro n _ ⟨t, rfl⟩ g
  rw [← NatTrans.naturality_apply]
  generalize (Δ[0] : SSet.{u}).map g.op t = v
  rw [nullArrow, edgeOfArrowVertex_curry, lift_fst_assoc, Category.id_comp,
    Equiv.apply_symm_apply]
  exact ⟨idle_of_one _, fun _ _ _ hi => ⟨hi, isCocartesianEdge_id _ _⟩⟩

/-- `nullOne` as a point of `K_Comm ×_{N(Fin∗)} {⟨1⟩}`. -/
def nullArrowToOne :
    Δ[0] ⟶ operadSemiInertArrowsToOne (𝟙 finPointedNerve.{u}) (finStarVertex 1) :=
  pullback.lift (Subcomplex.lift _ range_nullArrow_le) (𝟙 _) (by
    rw [Subcomplex.lift_ι_assoc, nullArrow, curry_comp_evalArrow, lift_fst_assoc,
      const_zero_comp, Category.id_comp]
    exact congrArg const (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))

/-- `nullOne` as a point of the null arrows of `K_Comm ×_{N(Fin∗)} {⟨1⟩}`. -/
def nullPoint :
    Δ[0] ⟶ (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex 1) : SSet.{u}) :=
  Subcomplex.lift nullArrowToOne (by
    rintro n _ ⟨t, rfl⟩
    change (nullArrowToOne.{u} ≫ pullback.fst _ _).app n t ∈ (nullArrows _).obj n
    unfold nullArrows
    refine (range_le_fullSubcomplex _ (nullArrowToOne.{u} ≫ pullback.fst _ _) ?_) n ⟨t, rfl⟩
    rw [yonedaEquiv_comp]
    have h : nullArrowToOne.{u} ≫ pullback.fst _ _ ≫ Subcomplex.ι _ = nullArrow := by
      rw [nullArrowToOne, pullback.lift_fst_assoc, Subcomplex.lift_ι]
    have hv : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 finPointedNerve.{u})).ι.app _
        ((pullback.fst _ _ : operadSemiInertArrowsToOne (𝟙 finPointedNerve.{u}) (finStarVertex 1)
          ⟶ _).app _ (yonedaEquiv nullArrowToOne))) = finStarEdge nullOne := by
      rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, h,
        ← Category.id_comp nullArrow.{u}, yonedaEquiv_comp, nullArrow, edgeOfArrowVertex_curry,
        lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have hn : ∀ e : finPointedNerve.{u} _⦋1⦌, e = finStarEdge nullOne →
        ∀ i, e.down.hom.hom.toFun i = none := by
      rintro _ rfl i
      cases i <;> rfl
    exact hn _ hv)

/-- The case the source admits, given back: at the section `A = 𝟙` of `q = 𝟙` (the unit algebra
of the terminal `Comm`-monoidal ∞-category), `Mod^Comm_A(Comm)` at `⟨1⟩` is a point. -/
theorem nonempty_isTerminal_operadModules_comm :
    Nonempty (IsTerminal (operadModules (𝟙 finPointedNerve.{u}) (finStarVertex 1)
      (𝟙 finPointedNerve.{u}) (𝟙 _))) :=
  ⟨IsTerminal.ofUniqueHom
    (fun Z => stdSimplex.isTerminalObj₀.from Z ≫ operadModulePoint (𝟙 _) (finStarVertex 1))
    (fun _ _ => operadModules_id_ext _ _ _ _ _)⟩

/-- At the commutative ∞-operad, `q = 𝟙`, and `A` the constant map at `⟨0⟩`, `Mod^Comm_A(Comm)` at
`⟨1⟩` has no point: a point names `e₁`, whose restriction to the null arrows would have to be
`A ∘ e₁`; at the null arrow `⟨1⟩ → ⟨1⟩` the first is `⟨1⟩` and the second `⟨0⟩`. -/
theorem isEmpty_operadModules_comm_const :
    IsEmpty (Δ[0] ⟶ operadModules (𝟙 finPointedNerve.{u}) (finStarVertex 1)
      (𝟙 finPointedNerve.{u}) (const (finStarVertex 0))) := ⟨fun x => by
  have h1 : x ≫ pullback.fst _ _ ≫ Subcomplex.ι _ ≫ pullback.fst _ _ ≫
      (pre (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex 1)).ι).app
        finPointedNerve.{u} =
      const (yonedaEquiv (curry (fst _ Δ[0] ≫
        (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex 1)).ι ≫
        operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u}) (finStarVertex 1) ≫
        const (finStarVertex 0)))) := by
    rw [pullback.condition]
    rfl
  have h2 : x ≫ pullback.fst _ _ ≫ Subcomplex.ι _ ≫ pullback.fst _ _ =
      const (yonedaEquiv (curry (fst _ Δ[0] ≫
        operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u}) (finStarVertex 1)))) := by
    simpa only [Category.assoc] using
      comp_fst_relativeFunctorSpace _ (x ≫ pullback.fst _ _ ≫ Subcomplex.ι _)
  have e1 := homOfVertex_comp_pre
    (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex 1)).ι
    (x ≫ pullback.fst _ _ ≫ Subcomplex.ι _ ≫ pullback.fst _ _)
  simp only [Category.assoc] at e1
  rw [h1, h2] at e1
  simp only [yonedaEquiv_const, homOfVertex_curry_fst'] at e1
  have e2 := congrArg (nullPoint.{u} ≫ ·) e1
  have e3 : nullPoint.{u} ≫ Subcomplex.ι _ ≫
      operadSemiInertArrowsToOne.target (𝟙 finPointedNerve.{u}) (finStarVertex 1) =
        const (finStarVertex 1) := by
    have hp : nullPoint.{u} ≫ (operadSemiInertArrowsToOne.null (𝟙 finPointedNerve.{u}) (finStarVertex 1)).ι =
        nullArrowToOne := Subcomplex.lift_ι _ _
    rw [← Category.assoc, hp, operadSemiInertArrowsToOne.target, nullArrowToOne,
      pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, nullArrow, curry_comp_evalArrow,
      lift_fst_assoc, const_one_comp]
    exact congrArg const (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  simp only [comp_const] at e2
  rw [e3] at e2
  have e4 := congrArg yonedaEquiv e2
  rw [yonedaEquiv_const, yonedaEquiv_const] at e4
  have h : (0 : ℕ) = 1 := congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => (v.down.obj 0 : ℕ)) e4
  exact absurd h zero_ne_one⟩

/-- The constant map `A` at `⟨0⟩` is no section of `q = 𝟙 : N(Fin∗) → N(Fin∗)`: `A ≫ q` sends the
vertex `⟨1⟩` to `⟨0⟩`, so `A` is no algebra object of `q`. -/
theorem const_comp_id_ne_id_comm :
    (const (finStarVertex 0) : finPointedNerve.{u} ⟶ finPointedNerve.{u}) ≫ 𝟙 _ ≠ 𝟙 _ := by
  intro h
  have h2 := congrArg (fun φ : finPointedNerve.{u} ⟶ finPointedNerve.{u} =>
    ((φ.app _ (finStarVertex 1)).down.obj 0 : ℕ)) h
  exact absurd (show (0 : ℕ) = 1 from h2) zero_ne_one

end SSet.ModulesAtNonAlgebraWidening

import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free
import Canon.AlgebraicTopology.Quasicategory.CategoricalPattern.Anodyne

/-!
# The ∞-operad of module objects

For an ∞-operad `O` and a map of ∞-operads from `C` to it, the module objects of `C` over all
algebra objects form an ∞-category over `O`. It is built from the semi-inert arrows of `O`: a module
object gives values to these, and an algebra object to the null ones.

## Main definitions

* `SSet.IsSemiInertArrow`, `SSet.semiInertArrowCategory`
* `SSet.modObjectsOperad`, `SSet.modObjectsOver`: the module objects over all algebra objects and
  over a given one.
* `SSet.inertSquarePattern`: the categorical pattern of inert edges and squares.
* `SSet.Subcomplex.Reflector`: reflections to a full subcategory.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})

/-- An edge `f` of the ∞-operad `O` is *semi-inert* if no two elements have the same image other
than the base point, and its composite with an inert edge is inert as soon as the composite of the
underlying pointed maps is. -/
def IsSemiInertArrow (f : O _⦋1⦌) : Prop :=
  FinPointed.idle (pO.app _ f).down.hom ∧ ∀ τ : O _⦋2⦌, O.δ 2 τ = f → IsInertOver pO (O.δ 0 τ) →
    FinPointed.inert (pO.app _ (O.δ 1 τ)).down.hom → IsInertOver pO (O.δ 1 τ)

/-- The ∞-category of the semi-inert edges of `O`, a full subcategory of all arrows. -/
def semiInertArrowCategory : ((ihom Δ[1]).obj O).Subcomplex :=
  fullSubcomplex _ fun v => IsSemiInertArrow pO (edgeOfArrowVertex v)

/-- The source (`i = 0`) or the target (`i = 1`) of a semi-inert edge. -/
abbrev semiInertArrowCategory.eval (i : Fin 2) : (semiInertArrowCategory pO : SSet.{u}) ⟶ O :=
  (semiInertArrowCategory pO).ι ≫ evalArrow O i

/-- A morphism of semi-inert edges is *inert* if it is inert on the sources and on the targets. -/
def semiInertArrowCategory.IsInert (α : (semiInertArrowCategory pO : SSet.{u}) _⦋1⦌) : Prop :=
  IsInertOver pO ((semiInertArrowCategory.eval pO 0).app _ α) ∧
    IsInertOver pO ((semiInertArrowCategory.eval pO 1).app _ α)

/-- The semi-inert edges that send everything to the base point. -/
def nullArrows : (semiInertArrowCategory pO : SSet.{u}).Subcomplex :=
  fullSubcomplex _ fun v => ∀ i, (pO.app _ (edgeOfArrowVertex
    ((semiInertArrowCategory pO).ι.app _ v))).down.hom.hom.toFun i = none

/-- The source (`i = 0`) or the target (`i = 1`) of a null edge. -/
abbrev nullArrows.eval (i : Fin 2) : (nullArrows pO : SSet.{u}) ⟶ O :=
  (nullArrows pO).ι ≫ semiInertArrowCategory.eval pO i

/-- The simplicial set over `B` whose fibre over `b` consists of the maps from the fibre of `Y` over
`b` to `C` over `S`. -/
def fiberwiseSections {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) : SSet.{u} where
  obj n := {p : B.obj n × (∀ k : SimplexCategory, (k ⟶ n.unop) → Y.obj (op k) →
      Option (C.obj (op k))) //
    (∀ k a y, (p.2 k a y).isSome ↔ B.map a.op p.1 = π.app _ y) ∧
    (∀ k j (b : j ⟶ k) a y c, p.2 k a y = some c →
      p.2 j (b ≫ a) (Y.map b.op y) = some (C.map b.op c)) ∧
    ∀ k a y c, p.2 k a y = some c → q.app _ c = r.app _ y}
  map f := ↾fun p => ⟨(B.map f p.1.1, fun k a y => p.1.2 k (a ≫ f.unop) y),
    fun k a y => (p.2.1 k (a ≫ f.unop) y).trans (by
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]),
    fun k j b a y c h => by simpa only [Category.assoc] using p.2.2.1 k j b (a ≫ f.unop) y c h,
    fun k a y c h => p.2.2.2 k (a ≫ f.unop) y c h⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact Functor.map_id_apply B _ p.1.1
    · funext k a y; exact congrArg (p.1.2 k · y) (Category.comp_id a)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact Functor.map_comp_apply B f g p.1.1
    · funext k a y; exact congrArg (p.1.2 k · y) (Category.assoc a g.unop f.unop).symm

/-- The projection to `B`. -/
def fiberwiseSections.proj {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) :
    fiberwiseSections π r q ⟶ B where
  app _ := ↾fun p => p.1.1
  naturality _ _ _ := rfl

/-- The maps of fibres that send the edges in `IY` to edges in `IC`. -/
def fiberwiseSections.preserving {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S)
    (IY : Y _⦋1⦌ → Prop) (IC : C _⦋1⦌ → Prop) : (fiberwiseSections π r q).Subcomplex :=
  fullSubcomplex _ fun p => ∀ (a : ⦋1⦌ ⟶ ⦋0⦌) y c, IY y → p.1.2 ⦋1⦌ a y = some c → IC c

variable (q : C ⟶ O)

/-- The maps from the null edges with a given source to `C`, over their targets. -/
abbrev algObjectsTilde : SSet.{u} :=
  fiberwiseSections (nullArrows.eval pO 0) (nullArrows.eval pO 1) q

/-- Those of these maps that preserve inert edges. They come from algebra objects. -/
def algObjects : (algObjectsTilde pO q).Subcomplex :=
  fiberwiseSections.preserving _ _ q
    (fun α => semiInertArrowCategory.IsInert pO ((nullArrows pO).ι.app _ α)) (IsInertOver (q ≫ pO))

/-- The maps from the semi-inert edges with a given source to `C`, over their targets. -/
abbrev modObjectsTilde : SSet.{u} :=
  fiberwiseSections (semiInertArrowCategory.eval pO 0) (semiInertArrowCategory.eval pO 1) q

/-- Those of these maps that preserve inert edges, the module objects over an algebra object that is
not fixed. -/
def modObjects : (modObjectsTilde pO q).Subcomplex :=
  fiberwiseSections.preserving _ _ q (semiInertArrowCategory.IsInert pO) (IsInertOver (q ≫ pO))

/-- The algebra objects of `C` over `O`: the sections of the map to `O` that preserve inert edges.
-/
abbrev algSections : (relativeFunctorSpace (𝟙 O) q).Subcomplex :=
  edgePreservingFunctors (𝟙 O) q (IsInertOver pO) (IsInertOver (q ≫ pO))

/-- An algebra object as a map `O ⟶ C`. -/
abbrev algSections.toFun : relativeFunctorSpace (𝟙 O) q ⟶ (ihom O).obj C := pullback.fst _ _

/-- The module objects with their algebra object: on the null edges a module object has the values
of the algebra object. -/
def modObjectsOperad :
    ((modObjects pO q : SSet.{u}) ⊗ (algSections pO q : SSet.{u})).Subcomplex :=
  sSup {T | ∀ n, ∀ s ∈ T.obj n, ∀ k a y c, y ∈ (nullArrows pO).obj (op k) →
    s.1.1.1.2 k a y = some c → c = (uncurry (yonedaEquiv.symm ((algSections.toFun q).app _
      s.2.1))).app _ ((semiInertArrowCategory.eval pO 1).app _ y, stdSimplex.objEquiv.symm a)}

/-- The module objects over the algebra object `A`. -/
abbrev modObjectsOver (A : (algSections pO q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber ((modObjectsOperad pO q).ι ≫ snd _ _) A

/-- The active edges of `O` with target `Z`. -/
def activeOverSlice (Z : O _⦋0⦌) : (fiber (evalArrow O 1) Z).Subcomplex :=
  fullSubcomplex _ fun v => IsActiveOver pO (edgeOfArrowVertex
    ((pullback.fst (evalArrow O 1) (const (X := Δ[0]) Z)).app _ v))

/-- A reflection of the ∞-category `X` to the full subcategory `B`: a functor `toHom` with a natural
map from the identity whose components are initial among the maps to objects of `B`. -/
structure Subcomplex.Reflector {X : SSet.{u}} (B : X.Subcomplex) where
  /-- The functor to the full subcategory. -/
  toHom : X ⟶ (B : SSet.{u})
  /-- The natural map from the identity. -/
  unit : X ⊗ Δ[1] ⟶ X
  /-- Its source is the identity. -/
  unit_zero : (CartesianMonoidalCategory.lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) :
    X ⟶ X ⊗ Δ[1]) ≫ unit = 𝟙 X
  /-- Its target is the functor. -/
  unit_one : (CartesianMonoidalCategory.lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) :
    X ⟶ X ⊗ Δ[1]) ≫ unit = toHom ≫ B.ι
  /-- Its components are initial among the maps to objects of the subcategory. -/
  unit_initial (x : X _⦋0⦌) (w : (fullSubcomplex (fiber (evalArrow X 0) x) fun w =>
      (evalArrow X 1).app _ ((pullback.fst (evalArrow X 0) (const (X := Δ[0]) x)).app _ w) ∈
        B.obj _ : SSet.{u}) _⦋0⦌) :
    edgeOfArrowVertex ((pullback.fst (evalArrow X 0) (const (X := Δ[0]) x)).app _ w.1) =
      yonedaEquiv ((CartesianMonoidalCategory.lift (const x) (𝟙 _) : Δ[1] ⟶ X ⊗ Δ[1]) ≫ unit) →
        IsHomInitial _ w

variable (σ : (Λ[2, 0] : SSet.{u}) ⟶ O)

/-- The ∞-category of cocones under the span `σ` in `O`. -/
abbrev spanUnderSlice : SSet.{u} :=
  relativeUnderSlice (stdSimplex.isTerminalObj₀.from O) (snd Δ[0] _ ≫ σ)

/-- A cocone as a map. -/
abbrev spanUnderSlice.diagram : spanUnderSlice σ ⟶ (ihom (rightCone Λ[2, 0])).obj O :=
  pullback.fst _ _

/-- The apex of a cocone. -/
abbrev spanUnderSlice.apex : spanUnderSlice σ ⟶ O :=
  spanUnderSlice.diagram σ ≫ lift (const (yonedaEquiv (rightConePoint.app (Λ[2, 0] : SSet.{u}) :
    Δ[0] ⟶ rightCone _))) (𝟙 _) ≫ (ihom.ev _).app O

/-- For a cocone `Z` under the span, the morphisms to `Z` that are active on the apex and whose
source has a semi-inert leg from the vertex `1`. -/
def activeTargetSubcategory (Z : (spanUnderSlice σ) _⦋0⦌) :
    (fiber (evalArrow (spanUnderSlice σ) 1) Z).Subcomplex :=
  fullSubcomplex _ fun v =>
    let e := edgeOfArrowVertex ((pullback.fst (evalArrow _ 1) (const (X := Δ[0]) Z)).app _ v)
    (∀ ε : (rightCone (Λ[2, 0] : SSet.{u})) _⦋1⦌,
      (rightCone _).δ 1 ε = (rightConeIncl.app _).app _ (horn.const 0 0 1 _) →
      (rightCone _).δ 0 ε = yonedaEquiv (rightConePoint.app _ : Δ[0] ⟶ rightCone _) →
      IsSemiInertArrow pO ((homOfVertex ((spanUnderSlice.diagram σ).app _
        ((spanUnderSlice σ).δ 1 e))).app _ ε)) ∧
    IsActiveOver pO ((spanUnderSlice.apex σ).app _ e)

/-- A square of finite pointed sets, given as a cone over a cospan, in which every element of the
corner survives in a side, and in all of the square if it survives in both sides. -/
def IsPushoutInertSquare (s : leftCone (Λ[2, 2] : SSet.{u}) ⟶ finPointedNerve.{u}) : Prop :=
  let c := yonedaEquiv (leftConePoint.app (Λ[2, 2] : SSet.{u}) : Δ[0] ⟶ leftCone _)
  let E := {ε : (leftCone (Λ[2, 2] : SSet.{u})) _⦋1⦌ | (leftCone _).δ 1 ε = c ∧
    ∃ v, (leftCone _).δ 0 ε = (leftConeIncl.app _).app _ v}
  let hits (ε : (leftCone (Λ[2, 2] : SSet.{u})) _⦋1⦌) (i : ℕ) : Prop :=
    ∃ j : Fin (s.app _ ε).down.left, j.1 = i ∧ (s.app _ ε).down.hom.hom.toFun (some j) ≠ none
  ∀ i : Fin (s.app _ c).down.left, (∃ ε ∈ E, hits ε i) ∧ ∀ ε₁ ∈ E, ∀ ε₂ ∈ E,
    (leftCone _).δ 0 ε₁ ≠ (leftCone _).δ 0 ε₂ → hits ε₁ i → hits ε₂ i → ∀ ε ∈ E, hits ε i

/-- The categorical pattern on `O` with the inert edges as marked edges, all triangles, and the
squares of inert edges that satisfy `SSet.IsPushoutInertSquare`. -/
def inertSquarePattern : CategoricalPattern O where
  markedEdges := {e | IsInertOver pO e} ∪ O.degenerate 1
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_union_right
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := {τ : leftCone (Λ[2, 2] : SSet.{u}) ⟶ O //
    (∀ e, τ.app _ e ∈ {e | IsInertOver pO e} ∪ O.degenerate 1) ∧ IsPushoutInertSquare (τ ≫ pO)}
  diagramBase _ := Λ[2, 2]
  diagram α := α.1
  diagram_edge_mem α e := α.2.1 e
  diagram_triangle_mem _ _ := Set.mem_univ _

/-- The inert and the degenerate morphisms of semi-inert edges. -/
def semiInertArrowCategory.inertMarking : Set ((semiInertArrowCategory pO : SSet.{u}) _⦋1⦌) :=
  {α | semiInertArrowCategory.IsInert pO α} ∪ (semiInertArrowCategory pO : SSet.{u}).degenerate 1

/-- Pulls a marked simplicial set over `O` back to the semi-inert edges along their sources and
regards it over `O` by their targets. -/
@[simps]
def semiInertArrowCategory.markedPullback : MarkedOver O Unit ⥤ MarkedOver O Unit where
  obj X := ⟨pullback X.hom (semiInertArrowCategory.eval pO 0),
    pullback.snd _ _ ≫ semiInertArrowCategory.eval pO 1,
    fun _ => {e | (pullback.fst X.hom (semiInertArrowCategory.eval pO 0)).app _ e ∈ X.marked () ∧
      (pullback.snd X.hom (semiInertArrowCategory.eval pO 0)).app _ e ∈
        semiInertArrowCategory.inertMarking pO},
    fun _ _ h => ⟨X.degenerate_subset () (degenerate_app_apply h _),
      Or.inr (degenerate_app_apply h _)⟩⟩
  map f := ⟨pullback.lift (pullback.fst _ _ ≫ f.hom) (pullback.snd _ _)
      (by rw [Category.assoc, f.w, pullback.condition]),
    by rw [pullback.lift_snd_assoc], fun _ e h => ⟨by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.comp_app_apply]
      exact f.map_mem () _ h.1, by
      rw [← NatTrans.comp_app_apply, pullback.lift_snd]; exact h.2⟩⟩
  map_id _ := by
    have h (Z : MarkedOver O Unit) : (𝟙 Z : Z ⟶ Z).hom = 𝟙 Z.obj := rfl
    exact MarkedOver.Hom.ext (pullback.hom_ext
      (by simp only [h, Category.comp_id, pullback.lift_fst_snd, Category.id_comp])
      (by simp only [h, Category.comp_id, pullback.lift_fst_snd, Category.id_comp]))
  map_comp _ _ := by
    have h {X Y Z : MarkedOver O Unit} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom :=
      rfl
    exact MarkedOver.Hom.ext (pullback.hom_ext
      (by simp only [h, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc])
      (by simp only [h, pullback.lift_snd, Category.assoc]))

/-- The same functor on the simplicial sets that are compatible with the categorical pattern. -/
def inertSquarePattern.arrowPullback :
    (inertSquarePattern pO).MarkedOver ⥤ (inertSquarePattern pO).MarkedOver :=
  (inertSquarePattern pO).compatible.lift
    ((inertSquarePattern pO).compatible.ι ⋙ semiInertArrowCategory.markedPullback pO)
    fun _ _ he => he.2.elim (fun h => Or.inl h.2) fun h =>
      Or.inr (degenerate_app_apply h (semiInertArrowCategory.eval pO 1))

/-- Natural semi-inert edges to the objects of `O` from objects over `⟨0⟩`: a homotopy of edges with
a fixed target that ends at the identities. -/
structure PointingMap where
  /-- The homotopy of semi-inert edges. -/
  toHom : O ⊗ Δ[1] ⟶ (semiInertArrowCategory pO : SSet.{u})
  /-- The target is fixed. -/
  eval_one : toHom ≫ semiInertArrowCategory.eval pO 1 = fst O Δ[1]
  /-- At the end the edges are identities. -/
  at_one : (lift (𝟙 O) (const (stdSimplex.obj₀Equiv.symm 1)) : O ⟶ O ⊗ Δ[1]) ≫ toHom ≫
    (semiInertArrowCategory pO).ι = curry (snd Δ[1] O)
  /-- At the beginning the sources lie over `⟨0⟩`. -/
  source_zero (x : O _⦋0⦌) : pO.app _ ((semiInertArrowCategory.eval pO 0).app _
    (toHom.app _ (x, (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)))) = finStarVertex 0

end SSet

import Canon.HigherCat.DualizableObject
import Canon.HigherCat.KDualizableObject
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.Reflect
import Canon.Lemmas.HigherCat.PointedMoritaTruthValues
import Canon.Lemmas.HigherCat.TwoFold.EquivalentObjects
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects

/-!
# Two-dualizable algebras in the truth values

In a pointed Morita category of algebras with `n` multiplications every object is `n`-dualizable,
and in general no more. Here the truth values with disjunction are tested, with one
multiplication: an algebra is a truth value `a`, a bimodule from `a` to `b` a truth value implied
by both, and a bimodule with a right adjoint implies its target. So the evaluation of a
2-dualizable algebra is false, and the algebra is the unit.

## Main results

* `Checks.PointedMorita.not_truth_of_isKDualizableObject`
* `Checks.PointedMorita.exists_isPointedMoritaGamma_not_isKDualizableObject`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat PropFam
open HigherCat.NUpleSimplicialSpace

namespace Checks.PointedMorita

/-- An arrow of the homotopy category is given by an edge whose image in a space with constant
paths has the images of its ends as ends. -/
theorem exists_edge {X X' : SimplicialObject SSet.{u}} (h : HasConstantPaths (X' _⦋0⦌))
    (G : X ⟶ X') (w : HoArrow X) : ∃ f : (X _⦋1⦌) _⦋0⦌,
      edgeSource X' ((G.app (op ⦋1⦌)).app (op ⦋0⦌) f) = (G.app (op ⦋0⦌)).app (op ⦋0⦌) w.src ∧
        edgeTarget X' ((G.app (op ⦋1⦌)).app (op ⦋0⦌) f) =
          (G.app (op ⦋0⦌)).app (op ⦋0⦌) w.tgt := by
  obtain ⟨x, y, c⟩ := w
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e, hx, hy, he⟩ := mapSpace.exists_eq_point X' h ((mapSpace.map G x y).app (op ⦋0⦌) p)
  have h₁ := congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) he
  have h₂ : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.point X' e hx hy) = e :=
    (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e)
  have h₃ : (hoPullback.fst _ _).app (op ⦋0⦌) ((mapSpace.map G x y).app (op ⦋0⦌) p) =
      (G.app (op ⦋1⦌)).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) p) :=
    congrArg (fun t : mapSpace X x y ⟶ X' _⦋1⦌ => t.app (op ⦋0⦌) p)
      (hoPullback.map_fst _ _ _ _ _)
  have h₄ := h₃.symm.trans (h₁.trans h₂)
  refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) p, ?_⟩
  exact ⟨(congrArg (edgeSource X') h₄).trans hx, (congrArg (edgeTarget X') h₄).trans hy⟩

/-- The index of the rows of `a` 1-morphisms and `b` 2-morphisms. -/
abbrev shape (a b : ℕ) : Fin 2 → SimplexCategory := (cellIndexFunctor 1 2).obj (⦋a⦌, ⦋b⦌)

/-- The box of a pair of vertices. -/
def box {a b : ℕ} (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    DeltaN.corolla.{u} 1 ⟶ DeltaN.of ((initFunctor 1).obj (shape a b)) :=
  fun i => match i with | 0 => φ

/-- A map of simplices carries the box of a pair of vertices to the box of their images. -/
theorem box_comp {a a' b : ℕ} (ψ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a'⦌) :
    box.{u} (b := b) φ ≫ (DeltaN.lift.{u} 1).map ((initFunctor 1).map
      ((cellIndexFunctor 1 2).map (Prod.mkHom ψ (𝟙 (⦋b⦌ : SimplexCategory))))) =
      box (φ ≫ ψ) := by
  funext i
  match i with
  | 0 => rfl

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (F : D ⟶ chainGamma.{u} 1)

/-- The truth value of a row of `a` bimodules on the part between two vertices. -/
def val {a : ℕ} (m : SegalGamma) (f : ((((D.obj m).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌)
    (j : Fin (FinPtd.ofGamma.{u}.obj m).card) (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) : Prop :=
  (chainEquiv (shape a 0) ((((F.app m).app (op (shape a 0))).app (op ⦋0⦌) f :
    Fin (FinPtd.ofGamma.{u}.obj m).card → (chainType.{u} 1).obj (op (shape a 0))) j) 0).1 (box φ)

/-- The value of the restriction of a row along `ψ` on a part is the value of the row on the image
of this part. -/
theorem val_map {a a' : ℕ} (m : SegalGamma) (ψ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (f : ((((D.obj m).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌)
    (j : Fin (FinPtd.ofGamma.{u}.obj m).card) (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a'⦌) :
    val F m (((((D.obj m).cells 1).map ψ.op).app (op ⦋0⦌)).app (op ⦋0⦌) f) j φ ↔
      val F m f j (φ ≫ ψ) := by
  let g : shape a' 0 ⟶ shape a 0 :=
    (cellIndexFunctor 1 2).map (Prod.mkHom ψ (𝟙 (⦋0⦌ : SimplexCategory)))
  have h : (((F.app m).app (op (shape a' 0))).app (op ⦋0⦌)
      ((((((D.obj m).cells 1).map ψ.op).app (op ⦋0⦌)).app (op ⦋0⦌)) f) :
        Fin (FinPtd.ofGamma.{u}.obj m).card → (chainType.{u} 1).obj (op (shape a' 0))) j =
      (chainType.{u} 1).map g.op ((((F.app m).app (op (shape a 0))).app (op ⦋0⦌) f :
        Fin (FinPtd.ofGamma.{u}.obj m).card → (chainType.{u} 1).obj (op (shape a 0))) j) :=
    congrFun (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) f)
      ((F.app m).naturality g.op)) j
  refine iff_of_eq ((congrArg (fun t => (chainEquiv (shape a' 0) t 0).1 (box φ)) h).trans ?_)
  have := chainEquiv_map g ((((F.app m).app (op (shape a 0))).app (op ⦋0⦌) f :
        Fin (FinPtd.ofGamma.{u}.obj m).card → (chainType.{u} 1).obj (op (shape a 0))) j) 0
  refine (congrArg (fun t : CompPred.{u} 1 _ => t.1 (box φ)) this).trans ?_
  unfold val
  rw [← box_comp]
  rfl

/-- A 2-morphism is an implication. -/
theorem val_of_hoArrow (m : SegalGamma) (w : HoArrow (((D.obj m).cells 1) _⦋1⦌))
    (j : Fin (FinPtd.ofGamma.{u}.obj m).card) (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌)
    (h : val F m w.src j φ) : val F m w.tgt j φ := by
  let G := (FurtherTheory.FusionLoops.HigherCat.Bridge.cellsMap 1 (F.app m)).app (op ⦋1⦌)
  obtain ⟨f, hs, ht⟩ := exists_edge (hasConstantPaths_discrete _) G w
  let e : Fin (FinPtd.ofGamma.{u}.obj m).card → (chainType.{u} 1).obj (op (shape 1 1)) :=
    (G.app (op ⦋1⦌)).app (op ⦋0⦌) f
  have key : ∀ (r : Fin 2) (v : Fin (FinPtd.ofGamma.{u}.obj m).card →
      (chainType.{u} 1).obj (op (shape 1 0))),
      (fun i => (chainType.{u} 1).map ((cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r))).op (e i)) = v →
      ((chainEquiv (shape 1 0) (v j) 0).1 (box φ) ↔
        (chainEquiv (shape 1 1) (e j) r).1 (box φ)) := by
    rintro r _ rfl
    have hb : box.{u} (b := 0) φ ≫ (DeltaN.lift.{u} 1).map ((initFunctor 1).map
        ((cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)))) =
        box (b := 1) φ := by
      funext i
      match i with
      | 0 => exact Category.comp_id φ
    rw [← hb]
    rfl
  exact (key 1 _ ht).2 ((chainEquiv (shape 1 1) (e j)).monotone (Fin.zero_le _) _
    ((key 0 _ hs).1 h))

/-- A part implies every larger part. -/
theorem val_mono {a : ℕ} (m : SegalGamma) (f : ((((D.obj m).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌)
    (j : Fin (FinPtd.ofGamma.{u}.obj m).card) {φ φ' : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌}
    (h₀ : φ'.toOrderHom 0 ≤ φ.toOrderHom 0) (h₁ : φ.toOrderHom 1 ≤ φ'.toOrderHom 1)
    (h : val F m f j φ) : val F m f j φ' :=
  CompPred.mono _ (ξ := box φ) (ξ' := box φ') (fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨h₀, h₁⟩) h

/-- The values of an edge of a row are those of the row on the parts of this edge. -/
theorem val_edgeOf {a : ℕ} (m : SegalGamma) (ω : ((((D.obj m).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌)
    (j : Fin (FinPtd.ofGamma.{u}.obj m).card) (b c : Fin (a + 1))
    (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    val F m (edgeOf ((D.obj m).cells 1) ω b c) j φ ↔
      val F m ω j (φ ≫ SimplexCategory.mkOfLe b (b ⊔ c) le_sup_left) :=
  val_map F m _ ω j φ

/-- A bimodule with a right adjoint implies its target. -/
theorem val_of_isAdjointPair (m : SegalGamma) {l r : ((((D.obj m).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair ((D.obj m).cells 1) l r)
    (j : Fin (FinPtd.ofGamma.{u}.obj m).card) (hl : val F m l j (𝟙 _)) :
    val F m l j (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
  obtain ⟨ω, ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, -, -, -, -, -, -, hs, ht, -⟩,
    ⟨e, ⟨⟨v, hv⟩, -⟩, rfl, he⟩, -⟩ := h
  have h₁ := val_of_hoArrow F m e j (𝟙 _) hl
  rw [he, val_edgeOf] at h₁
  have h₂ : val F m ε.src j (𝟙 _) := by
    rw [hs, val_edgeOf]
    exact val_mono F m ω j (by decide) (by decide) h₁
  have h₃ := val_of_hoArrow F m ε j (𝟙 _) h₂
  rw [ht, val_edgeOf] at h₃
  obtain ⟨h₄, h₅, h₆⟩ := hv.endpoints
  have h₇ : val F m v.src j (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
    rw [← h₄, he, val_edgeOf]
    exact val_mono F m ω j (by decide) (by decide) h₃
  have h₈ := val_of_hoArrow F m v j _ h₇
  rwa [← h₆] at h₈

/-- The index of the level `(a, b)` of the bar construction. -/
abbrev barIndex (a b : ℕ) : Fin 2 → SimplexCategory :=
  fun j => (cellIndexFunctor 1 3).obj (⦋a⦌, ⦋b⦌) j.succ

/-- The object of a point of the level `(a, 0)` of the bar construction. -/
def barObject (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) {a : ℕ}
    (p : ((((deloopingSpace C).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌) :
    (C.obj (SegalGamma.ofSimplex.obj (op ⦋a⦌))).Obj :=
  ((C.obj (SegalGamma.ofSimplex.obj (op ⦋a⦌))).map (X := op (barIndex a 0))
    (Y := op (zeroIndex 2)) (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0)).app (op ⦋0⦌) p

/-- An object, regarded as a 1-morphism of the delooping, has itself as its object. -/
theorem barObject_deloopingArrow (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)
    (x : (C.obj (1 : ℕ)).Obj) : barObject C (deloopingArrow C x) = x := by
  have h := (C.obj (1 : ℕ)).map_comp (X := op (zeroIndex 2)) (Y := op (barIndex 1 0))
    (Z := op (zeroIndex 2)) (toZero (barIndex 1 0)).op
    (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0)
  rw [show (toZero (barIndex 1 0)).op ≫ (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0) =
    𝟙 (op (zeroIndex 2)) from congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _),
    CategoryTheory.Functor.map_id] at h
  exact congrArg (fun t => t.app (op ⦋0⦌) x) h.symm

/-- The object of the restriction of a point along `ψ` is the image of its object under the functor
that belongs to `ψ`. -/
theorem barObject_map (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) {a a' : ℕ}
    (ψ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (p : ((((deloopingSpace C).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌) :
    barObject C (((((deloopingSpace C).cells 1).map ψ.op).app (op ⦋0⦌)).app (op ⦋0⦌) p) =
      objMap (C.map (SegalGamma.ofSimplex.map ψ.op)) (barObject C p) := by
  let Ca := C.obj (SegalGamma.ofSimplex.obj (op ⦋a⦌))
  let Ca' := C.obj (SegalGamma.ofSimplex.obj (op ⦋a'⦌))
  let F := C.map (SegalGamma.ofSimplex.map ψ.op)
  let κ' : op (barIndex a' 0) ⟶ op (zeroIndex 2) :=
    Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0
  let κ : op (barIndex a 0) ⟶ op (zeroIndex 2) :=
    Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0
  let g : op (barIndex a 0) ⟶ op (barIndex a' 0) :=
    Quiver.Hom.op fun j =>
      (cellIndexFunctor 1 3).map (Prod.mkHom ψ (𝟙 (⦋0⦌ : SimplexCategory))) j.succ
  have h : (F.app (op (barIndex a 0)) ≫ Ca'.map g) ≫ Ca'.map κ' =
      Ca.map κ ≫ F.app (op (zeroIndex 2)) := by
    have : g ≫ κ' = κ := congrArg Quiver.Hom.op (funext fun i => by
      fin_cases i
      · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
      · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
    rw [Category.assoc, ← Ca'.map_comp, this]
    exact (F.naturality κ).symm
  exact congrArg (fun t => t.app (op ⦋0⦌) p) h

/-- The end `r` of a 1-morphism. -/
abbrev vertex (r : Fin 2) : zeroIndex 2 ⟶ shape 1 0 := fun j => match j with
  | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ r
  | 1 => 𝟙 (⦋0⦌ : SimplexCategory)

/-- The level `(1, 1)` of the bar construction consists of the 1-morphisms. -/
abbrev barShape : shape 1 0 ⟶ barIndex 1 1 := fun j => match j with
  | 0 => 𝟙 (⦋1⦌ : SimplexCategory)
  | 1 => 𝟙 (⦋0⦌ : SimplexCategory)

/-- The object of an end of a point of the level `(1, 1)` is the end of the 1-morphism which this
point is. -/
theorem barObject_end (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) (r : Fin 2)
    (p : ((((deloopingSpace C).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌) :
    barObject C (((((deloopingSpace C).cells 1) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌) p) =
      ((C.obj (1 : ℕ)).map (X := op (barIndex 1 1)) (vertex r ≫ barShape).op).app (op ⦋0⦌) p := by
  let C₁ := C.obj (SegalGamma.ofSimplex.obj (op ⦋1⦌))
  let κ : op (barIndex 1 0) ⟶ op (zeroIndex 2) :=
    Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0
  let g : op (barIndex 1 1) ⟶ op (barIndex 1 0) := Quiver.Hom.op fun j =>
    (cellIndexFunctor 1 3).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)) j.succ
  have h : ((C.map (SegalGamma.ofSimplex.map (𝟙 (op ⦋1⦌)))).app (op (barIndex 1 1)) ≫ C₁.map g) ≫
      C₁.map κ = C₁.map (vertex r ≫ barShape).op := by
    have : g ≫ κ = (vertex r ≫ barShape).op := congrArg Quiver.Hom.op (funext fun i => by
      match i with
      | 0 => exact (SimplexCategory.const_comp _ _ _).trans (Category.comp_id _).symm
      | 1 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, ← C₁.map_comp, this]
  exact congrArg (fun t => t.app (op ⦋0⦌) p) h

/-- The truth values of an object of `D⟨m⟩`. -/
def objVal (m : SegalGamma) (x : (D.obj m).Obj) (j : Fin (FinPtd.ofGamma.{u}.obj m).card) : Prop :=
  (chainEquiv (zeroIndex 2) ((objMap (F.app m) x :
    Fin (FinPtd.ofGamma.{u}.obj m).card → (chainType.{u} 1).obj (op (zeroIndex 2))) j) 0).1
      (fun _ => SimplexCategory.const ⦋1⦌ _ 0)

/-- A 1-morphism of the bar construction is given by a bimodule between its ends. -/
theorem exists_val_iff (w : HoArrow (((deloopingSpace D).cells 1) _⦋1⦌)) :
    ∃ f : ((((D.obj (1 : ℕ)).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌, ∀ j,
      (val F (1 : ℕ) f j (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ↔
        objVal F (1 : ℕ) (barObject D w.src) j) ∧
      (val F (1 : ℕ) f j (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) ↔
        objVal F (1 : ℕ) (barObject D w.tgt) j) := by
  let G := (FurtherTheory.FusionLoops.HigherCat.Bridge.cellsMap 1
    ((deloopingSpaceFunctor 2).map F)).app (op ⦋1⦌)
  obtain ⟨f, hs, ht⟩ := exists_edge (hasConstantPaths_discrete _) G w
  refine ⟨((D.obj (1 : ℕ)).map (X := op (barIndex 1 1)) barShape.op).app (op ⦋0⦌) f, ?_⟩
  let v : Fin 1 → (chainType.{u} 1).obj (op (barIndex 1 1)) :=
    ((F.app (1 : ℕ)).app (op (barIndex 1 1))).app (op ⦋0⦌) f
  have key : ∀ (r : Fin 2) (z : ((((deloopingSpace D).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌),
      (((((deloopingSpace (chainGamma.{u} 1)).cells 1) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌)) ((G.app (op ⦋1⦌)).app (op ⦋0⦌) f) =
          (G.app (op ⦋0⦌)).app (op ⦋0⦌) z → ∀ j,
      (val F (1 : ℕ) (((D.obj (1 : ℕ)).map (X := op (barIndex 1 1)) barShape.op).app (op ⦋0⦌) f) j
        (SimplexCategory.const ⦋1⦌ ⦋1⦌ r) ↔ objVal F (1 : ℕ) (barObject D z) j) := by
    intro r z hr j
    have h₁ : objMap (F.app (1 : ℕ)) (barObject D z) =
        (((chainGamma.{u} 1).obj (1 : ℕ)).map (X := op (barIndex 1 1))
          (vertex r ≫ barShape).op).app (op ⦋0⦌) v := by
      refine Eq.trans ?_ ((congrArg (barObject (chainGamma.{u} 1)) hr).symm.trans
        (barObject_end _ r _))
      exact congrArg (fun t : (D.obj (1 : ℕ)).obj (op (barIndex 1 0)) ⟶
          ((chainGamma.{u} 1).obj (1 : ℕ)).obj (op (zeroIndex 2)) => t.app (op ⦋0⦌) z)
        ((F.app (1 : ℕ)).naturality (X := op (barIndex 1 0)) (Y := op (zeroIndex 2))
          (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0))
    have h₂ : (((F.app (1 : ℕ)).app (op (shape 1 0))).app (op ⦋0⦌)
        (((D.obj (1 : ℕ)).map (X := op (barIndex 1 1)) barShape.op).app (op ⦋0⦌) f)) =
        (((chainGamma.{u} 1).obj (1 : ℕ)).map (X := op (barIndex 1 1))
          barShape.op).app (op ⦋0⦌) v :=
      congrArg (fun t : (D.obj (1 : ℕ)).obj (op (barIndex 1 1)) ⟶
          ((chainGamma.{u} 1).obj (1 : ℕ)).obj (op (shape 1 0)) => t.app (op ⦋0⦌) f)
        ((F.app (1 : ℕ)).naturality (X := op (barIndex 1 1)) barShape.op)
    unfold val objVal
    rw [h₁, h₂]
    have hb : (show DeltaN.corolla.{u} 1 ⟶ DeltaN.of ((initFunctor 1).obj (zeroIndex 2)) from
          fun _ => SimplexCategory.const ⦋1⦌ _ 0) ≫
        (DeltaN.lift.{u} 1).map ((initFunctor 1).map (vertex r ≫ barShape)) =
        box (SimplexCategory.const ⦋1⦌ ⦋1⦌ r) ≫
          (DeltaN.lift.{u} 1).map ((initFunctor 1).map barShape) := by
      funext i
      match i with
      | 0 => rfl
    exact iff_of_eq (congrArg (chainEquiv (barIndex 1 1) (v j) 0).1 hb.symm)
  exact fun j => ⟨key 0 _ hs j, key 1 _ ht j⟩

/-- The tensor product is the disjunction. -/
theorem objVal_map {m m' : SegalGamma} (α : m ⟶ m') (x : (D.obj m).Obj)
    (j : Fin (FinPtd.ofGamma.{u}.obj m').card) :
    objVal F m' (objMap (D.map α) x) j ↔
      ∃ i, (FinPtd.ofGamma.{u}.map α) i = some j ∧ objVal F m x i := by
  have h : objMap (F.app m') (objMap (D.map α) x) =
      objMap ((chainGamma.{u} 1).map α) (objMap (F.app m) x) :=
    congrArg (fun t : D.obj m ⟶ (chainGamma.{u} 1).obj m' => objMap t x) (F.naturality α)
  unfold objVal
  rw [h]
  exact chainFamilies_map_iff _ _ _ _ _ _

/-- If bimodules have adjoints, each one shows that its source implies its target. -/
theorem objVal_of_hoArrow (h : AdmitsAdjoints 1 (D.obj (1 : ℕ)))
    (w : HoArrow (((deloopingSpace D).cells 1) _⦋1⦌)) (j : Fin 1)
    (hw : objVal F (1 : ℕ) (barObject D w.src) j) :
    objVal F (1 : ℕ) (barObject D w.tgt) j := by
  obtain ⟨f, hf⟩ := exists_val_iff F w
  obtain ⟨-, r, hr⟩ := h f
  exact (hf j).2.1 (val_of_isAdjointPair F (1 : ℕ) hr j
    (val_mono F (1 : ℕ) f j (by decide) (by decide) ((hf j).1.2 hw)))

/-- An edge of a 4-simplex of the bar construction is true exactly if one of the objects between its
ends is true. -/
theorem objVal_edgeOf (ω : ((((deloopingSpace D).cells 1) _⦋4⦌) _⦋0⦌) _⦋0⦌) (a c : Fin 5) :
    objVal F (1 : ℕ) (barObject D (edgeOf ((deloopingSpace D).cells 1) ω a c)) (0 : Fin 1) ↔
      ∃ i : Fin 4, cutIndex (SimplexCategory.mkOfLe a (a ⊔ c) le_sup_left).toOrderHom i.succ = 1 ∧
        objVal F (4 : ℕ) (barObject D ω) i := by
  unfold edgeOf
  rw [barObject_map]
  refine (objVal_map F _ _ _).trans (exists_congr fun i => and_congr_left fun _ => ?_)
  have h : ∀ t : Fin 2,
      (if h : t = 0 then none else some (t.pred h)) = some (0 : Fin 1) ↔ t = 1 := by decide
  exact h _

/-- Under a symmetric monoidal functor from a 2-dualizable category every object is false. -/
theorem not_objVal (h : IsKDualizable 2 D) (d : (D.obj (1 : ℕ)).Obj) :
    ¬ objVal F (1 : ℕ) d (0 : Fin 1) := by
  intro hd
  obtain ⟨-, r, ω, ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, -, -, -, -, -, -, hs, ht, -⟩,
    ⟨e, -, he, he'⟩, -⟩ := h.1 (deloopingArrow D d)
  have h₁ := h.2 1 one_pos one_lt_two
  rw [← barObject_deloopingArrow D d, ← he] at hd
  have h₂ := objVal_of_hoArrow F h₁ e 0 hd
  rw [he', objVal_edgeOf] at h₂
  obtain ⟨i, hi, h₃⟩ := h₂
  have hle : ∀ i : Fin 4,
      cutIndex (SimplexCategory.mkOfLe (1 : Fin 5) (1 ⊔ 2) le_sup_left).toOrderHom i.succ = 1 →
      cutIndex (SimplexCategory.mkOfLe (0 : Fin 5) (0 ⊔ 2) le_sup_left).toOrderHom i.succ = 1 := by
    decide
  have h₄ := objVal_of_hoArrow F h₁ ε 0 (by
    rw [hs, objVal_edgeOf]
    exact ⟨i, hle i hi, h₃⟩)
  rw [ht, objVal_edgeOf] at h₄
  obtain ⟨i', hi', -⟩ := h₄
  revert hi'; revert i'; decide

/-- The pointed Morita category of the truth values, with one multiplication. -/
noncomputable abbrev truthMorita : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  chainGamma.{u} 1 ⋙ underlyingSegal 2

/-- The truth value that underlies an algebra. -/
noncomputable def truth (x : (truthMorita.{u}.obj (1 : ℕ)).Obj) : Prop :=
  chainTypeZeroEquiv.{u} ((show Fin 1 → (chainType.{u} 1).obj (op (zeroIndex 2)) from
    objMap ((underlyingSegalCounit 2).app ((chainGamma.{u} 1).obj (1 : ℕ))) x) 0)

/-- Some algebra is true. -/
theorem exists_truth : ∃ x, truth.{u} x := by
  obtain ⟨x, hx⟩ := objMap_underlyingSegalCounit_surjective 2 ((chainGamma.{u} 1).obj (1 : ℕ))
    (fun _ : Fin 1 => chainTypeZeroEquiv.{u}.symm True)
  refine ⟨x, ?_⟩
  unfold truth
  rw [hx]
  exact (chainTypeZeroEquiv.{u}.apply_symm_apply True).symm ▸ trivial

/-- **A 2-dualizable algebra in the truth values is the unit.** -/
theorem not_truth_of_isKDualizableObject {x : (truthMorita.{u}.obj (1 : ℕ)).Obj}
    (h : IsKDualizableObject 2 truthMorita.{u} x) : ¬ truth x := by
  obtain ⟨D, ι, d, -, -, hD, he⟩ := h
  let F : truthMorita.{u} ⟶ chainGamma.{u} 1 :=
    Functor.whiskerLeft (chainGamma.{u} 1) (underlyingSegalCounit 2)
  have h₁ := not_objVal (ι ≫ F) hD d
  have h₂ := (TwoFold.isEquivalentObj_iff_π₀_mk_eq
    (isCompleteNFoldSegal_underlyingSegal_chainGamma_one (1 : ℕ)) _ _).1 he
  have h₃ : objMap (F.app (1 : ℕ)) (objMap (ι.app (1 : ℕ)) d) = objMap (F.app (1 : ℕ)) x := by
    have h := congrArg (SSet.mapπ₀ ((F.app (1 : ℕ)).app (op (zeroIndex 2)))) h₂
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    exact congrArg (π₀DiscreteEquiv _) h
  intro hx
  refine h₁ ?_
  unfold truth at hx
  rw [show objMap ((underlyingSegalCounit 2).app ((chainGamma.{u} 1).obj (1 : ℕ))) x = _
    from h₃.symm] at hx
  let v : Fin 1 → (chainType.{u} 1).obj (op (zeroIndex 2)) :=
    objMap (F.app (1 : ℕ)) (objMap (ι.app (1 : ℕ)) d)
  let P : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ => ⦋0⦌) → Prop :=
    (chainEquiv (zeroIndex 2) (v 0) 0).1
  exact Eq.mpr (congrArg P (DeltaN.eq_box_zero _)) hx

/-- **Algebras with one multiplication need not be 2-dualizable in a pointed Morita category.** -/
theorem exists_isPointedMoritaGamma_not_isKDualizableObject :
    ∃ (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2),
      IsPointedMoritaGamma (m := 0) S 1 A ∧
        ∃ x : (A.obj (1 : ℕ)).Obj, ¬ IsKDualizableObject 2 A x :=
  ⟨_, truthMorita, isPointedMoritaGamma_chainGamma_one,
    exists_truth.imp fun _ h h' => not_truth_of_isKDualizableObject h' h⟩

end Checks.PointedMorita

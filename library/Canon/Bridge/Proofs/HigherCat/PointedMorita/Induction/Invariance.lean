import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.Morita.UpleSpaces
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent

/-!
# Spaces of arrows and adjoints along chains of levelwise weak equivalences

Objects in one path component have linked spaces of arrows: the diagram of paths maps to both by
levelwise weak homotopy equivalences. So along a chain of levelwise weak homotopy equivalences of
diagrams of Kan complexes every space of arrows on one side is linked to one on the other, and
adjoints for the cells of the underlying n-fold Segal space go along such a chain.

## Main results

* `HigherCat.Bridge.eqvGen_homSpace_of_π₀_eq`
* `HigherCat.Bridge.exists_eqvGen_homSpace`
* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_iff_of_eqvGen`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A levelwise weak homotopy equivalence links the spaces of arrows. -/
theorem levelwiseLink_homSpace {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {x x' : X.Obj}
    {y y' : Y.Obj} (hx : objMap f x = y) (hx' : objMap f x' = y')
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (h : ∀ K, IsWeakEquivalence (f.app K)) :
    LevelwiseLink (X.homSpace x x') (Y.homSpace y y') :=
  ⟨kanComplex_homSpace_obj kX x x', kanComplex_homSpace_obj kY y y', homSpaceMapOfEq f hx hx',
    isWeakEquivalence_homSpaceMapOfEq_app f hx hx' kX kY h⟩

/-- The diagram of the paths in the levels of a diagram. -/
noncomputable abbrev paths (X : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n :=
  X ⋙ ihom Δ[1]

/-- A path between two objects as an object of the diagram of paths. -/
theorem exists_obj_paths (X : NUpleSimplicialSpace.{u} n) (kX : ∀ K, SSet.KanComplex (X.obj K))
    {x x' : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    ∃ γ : (paths X).Obj,
      (pathSpace.ev (X.obj (op (zeroIndex n))) 0).app (op ⦋0⦌) γ = x ∧
        (pathSpace.ev (X.obj (op (zeroIndex n))) 1).app (op ⦋0⦌) γ = x' := by
  have := kX (op (zeroIndex n))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge _ _).2 (nonempty_edge_of_π₀_mk_eq _ h)
  exact ⟨SSet.yonedaEquiv c,
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const x)),
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const x'))⟩

/-- The evaluation of the paths in a diagram at an end point. -/
noncomputable def pathsEv (X : NUpleSimplicialSpace.{u} n) (i : Fin 2) : paths X ⟶ X where
  app K := pathSpace.ev (X.obj K) i
  naturality _ _ φ := pathSpace.map_ev (X.map φ) i

/-- Spaces of arrows between objects in the same components are linked. -/
theorem eqvGen_homSpace_of_π₀_eq {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) {x x' y y' : X.Obj}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    Relation.EqvGen LevelwiseLink (X.homSpace x y) (X.homSpace x' y') := by
  obtain ⟨γ, γ₀, γ₁⟩ := exists_obj_paths X kX hx
  obtain ⟨δ, δ₀, δ₁⟩ := exists_obj_paths X kX hy
  have kP : ∀ K, SSet.KanComplex ((paths X).obj K) := fun K => by
    have := kX K
    exact kanComplex_pathSpace _
  exact .trans _ _ _
    (.symm _ _ (.rel _ _ (levelwiseLink_homSpace (pathsEv X 0) γ₀ δ₀ kP kX
      fun K => isWeakEquivalence_pathSpace_ev _ 0)))
    (.rel _ _ (levelwiseLink_homSpace (pathsEv X 1) γ₁ δ₁ kP kX
      fun K => isWeakEquivalence_pathSpace_ev _ 1))

/-- Along a chain of links one side has Kan levels exactly when the other has. -/
theorem kanComplex_iff_of_eqvGen {X X' : NUpleSimplicialSpace.{u} n}
    (h : Relation.EqvGen LevelwiseLink X X') :
    (∀ K, SSet.KanComplex (X.obj K)) ↔ ∀ K, SSet.KanComplex (X'.obj K) := by
  induction h with
  | rel _ _ h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Along a chain of links every space of arrows of one side is linked to one of the other. -/
theorem exists_eqvGen_homSpace {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    (h : Relation.EqvGen LevelwiseLink X X') (kX : ∀ K, SSet.KanComplex (X.obj K)) :
    (∀ x y : X.Obj, ∃ x' y' : X'.Obj,
        Relation.EqvGen LevelwiseLink (X.homSpace x y) (X'.homSpace x' y')) ∧
      ∀ x' y' : X'.Obj, ∃ x y : X.Obj,
        Relation.EqvGen LevelwiseLink (X.homSpace x y) (X'.homSpace x' y') := by
  induction h with
  | rel X X' h =>
    obtain ⟨kX, kX', f, hf⟩ := h
    refine ⟨fun x y => ⟨objMap f x, objMap f y,
      .rel _ _ (levelwiseLink_homSpace f rfl rfl kX kX' hf)⟩, fun x' y' => ?_⟩
    have surj : ∀ z : X'.Obj, ∃ w : X.Obj, SSet.π₀.mk (objMap f w) = SSet.π₀.mk z := fun z => by
      obtain ⟨w, hw⟩ := (hf (op (zeroIndex _))).bijective_mapπ₀.2 (SSet.π₀.mk z)
      obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
      exact ⟨w, (SSet.mapπ₀_mk _ _).symm.trans hw⟩
    obtain ⟨x, hx⟩ := surj x'
    obtain ⟨y, hy⟩ := surj y'
    exact ⟨x, y, .trans _ _ _ (.rel _ _ (levelwiseLink_homSpace f rfl rfl kX kX' hf))
      (eqvGen_homSpace_of_π₀_eq kX' hx hy)⟩
  | refl X => exact ⟨fun x y => ⟨x, y, .refl _⟩, fun x y => ⟨x, y, .refl _⟩⟩
  | symm X X' h ih =>
    have ih := ih ((kanComplex_iff_of_eqvGen h).2 kX)
    refine ⟨fun x y => ?_, fun x' y' => ?_⟩
    · obtain ⟨a, b, hab⟩ := ih.2 x y
      exact ⟨a, b, .symm _ _ hab⟩
    · obtain ⟨a, b, hab⟩ := ih.1 x' y'
      exact ⟨a, b, .symm _ _ hab⟩
  | trans X X' X'' h h' ih ih' =>
    have ih := ih kX
    have ih' := ih' ((kanComplex_iff_of_eqvGen h).1 kX)
    refine ⟨fun x y => ?_, fun x'' y'' => ?_⟩
    · obtain ⟨a, b, hab⟩ := ih.1 x y
      obtain ⟨a', b', hab'⟩ := ih'.1 a b
      exact ⟨a', b', .trans _ _ _ hab hab'⟩
    · obtain ⟨a, b, hab⟩ := ih'.2 x'' y''
      obtain ⟨a', b', hab'⟩ := ih.2 a b
      exact ⟨a', b', .trans _ _ _ hab' hab⟩

/-- Adjoints for the cells of the underlying n-fold Segal space go along a chain of links. -/
theorem admitsAdjointCells_underlyingSegal_iff_of_eqvGen (j : ℕ)
    {X X' : NUpleSimplicialSpace.{u} n} (h : Relation.EqvGen LevelwiseLink X X') :
    AdmitsAdjointCells (((underlyingSegal n).obj X).cells j) ↔
      AdmitsAdjointCells (((underlyingSegal n).obj X').cells j) := by
  induction h with
  | rel X X' h =>
    obtain ⟨kX, kX', f, hf⟩ := h
    exact admitsAdjointCells_cells_iff j ((underlyingSegal n).map f)
      (kanComplex_underlyingSegal_obj n X kX) (kanComplex_underlyingSegal_obj n X' kX')
      (isWeakEquivalence_underlyingSegal_map_app n X X' f kX kX' hf)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end HigherCat.Bridge

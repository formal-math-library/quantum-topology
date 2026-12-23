import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Dwyer–Kan equivalences that are surjective on components of objects

A map of n-uple simplicial spaces is a surjective Dwyer–Kan equivalence when it is surjective on
the path components of objects and, recursively, so are the maps that it induces on spaces of
arrows, down to weak homotopy equivalences at the bottom. Between diagrams of Kan complexes this
implies being a Dwyer–Kan equivalence, and, unlike that notion, it is visibly invariant under
levelwise weak homotopy equivalences: completions are surjective on components at every level,
so this stronger property is what they are shown to have.

## Main results

* `HigherCat.IsSurjDwyerKan.isDwyerKanEquivalence`
* `HigherCat.isSurjDwyerKan_iff_of_square`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace HigherCat

open NUpleSimplicialSpace

/-- A map of n-uple simplicial spaces that is surjective on path components of objects, as are
all the maps that it induces on iterated spaces of arrows, with weak homotopy equivalences at
the bottom. -/
def IsSurjDwyerKan : {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} n} → (X ⟶ Y) → Prop
  | 0, _, _, f => IsWeakEquivalence (f.app (op (zeroIndex 0)))
  | _ + 1, X, Y, f =>
      (∀ y : Y.Obj, ∃ x : X.Obj, SSet.π₀.mk (objMap f x) = SSet.π₀.mk y) ∧
        ∀ x x' : X.Obj, IsSurjDwyerKan (homSpaceMap f x x')

/-- A surjective Dwyer–Kan equivalence into a diagram of Kan complexes is a Dwyer–Kan
equivalence. -/
theorem IsSurjDwyerKan.isDwyerKanEquivalence : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y}, (∀ K, SSet.KanComplex (Y.obj K)) → IsSurjDwyerKan f → IsDwyerKanEquivalence f
  | 0, _, _, _, _, h => h
  | _ + 1, _, Y, _, kY, h => by
    refine ⟨fun y => ?_, fun x x' =>
      (h.2 x x').isDwyerKanEquivalence (kanComplex_homSpace_obj kY _ _)⟩
    obtain ⟨x, hx⟩ := h.1 y
    have := kY (op (zeroIndex _))
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hx
    exact ⟨x, isEquivalentObj_of_edge Y e⟩

/-- The levelwise paths of an n-uple simplicial space. -/
noncomputable abbrev pathDiagram {n : ℕ} (X : NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.{u} n :=
  X ⋙ ihom Δ[1]

/-- Evaluation of the levelwise paths at an end point. -/
noncomputable def pathDiagram.ev {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (i : Fin 2) :
    pathDiagram X ⟶ X where
  app K := pathSpace.ev (X.obj K) i
  naturality _ _ φ := pathSpace.map_ev (X.map φ) i

/-- Evaluation of paths is natural in the diagram. -/
theorem pathDiagram.map_ev {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (i : Fin 2) :
    Functor.whiskerRight f (ihom Δ[1]) ≫ pathDiagram.ev Y i = pathDiagram.ev X i ≫ f := by
  ext K : 2
  exact pathSpace.map_ev (f.app K) i

/-- A path of objects is an object of the levelwise paths, with the given end points. -/
theorem exists_pathDiagram_obj {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) {x x' : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    ∃ γ : (pathDiagram X).Obj,
      objMap (pathDiagram.ev X 0) γ = x ∧ objMap (pathDiagram.ev X 1) γ = x' := by
  have := kX (op (zeroIndex n))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge x x').2 (nonempty_edge_of_π₀_mk_eq _ h)
  refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp c _).symm.trans
      ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const x))
  · exact (SSet.yonedaEquiv_comp c _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const x'))

/-- The invariance of surjective Dwyer–Kan equivalences, as a property of the number of
directions. -/
def SurjDwyerKanInvariant (n : ℕ) : Prop :=
  ∀ ⦃X Y X' Y' : NUpleSimplicialSpace.{u} n⦄ ⦃f : X ⟶ Y⦄ ⦃f' : X' ⟶ Y'⦄ ⦃a : X ⟶ X'⦄
    ⦃b : Y ⟶ Y'⦄, f ≫ b = a ≫ f' → (∀ K, SSet.KanComplex (X.obj K)) →
    (∀ K, SSet.KanComplex (Y.obj K)) → (∀ K, SSet.KanComplex (X'.obj K)) →
    (∀ K, SSet.KanComplex (Y'.obj K)) → (∀ K, IsWeakEquivalence (a.app K)) →
    (∀ K, IsWeakEquivalence (b.app K)) → (IsSurjDwyerKan f ↔ IsSurjDwyerKan f')

/-- The maps induced on spaces of arrows by the two rows of a square correspond. -/
theorem SurjDwyerKanInvariant.homSpaceMapOfEq_iff {n : ℕ} (H : SurjDwyerKanInvariant.{u} n)
    {X Y X' Y' : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'}
    {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f') (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (kX' : ∀ K, SSet.KanComplex (X'.obj K))
    (kY' : ∀ K, SSet.KanComplex (Y'.obj K)) (ha : ∀ K, IsWeakEquivalence (a.app K))
    (hb : ∀ K, IsWeakEquivalence (b.app K)) {x₀ x₁ : X.Obj} {y₀ y₁ : Y.Obj} {x₀' x₁' : X'.Obj}
    {y₀' y₁' : Y'.Obj} (hf₀ : objMap f x₀ = y₀) (hf₁ : objMap f x₁ = y₁)
    (ha₀ : objMap a x₀ = x₀') (ha₁ : objMap a x₁ = x₁') (hb₀ : objMap b y₀ = y₀')
    (hb₁ : objMap b y₁ = y₁') (hg₀ : objMap f' x₀' = y₀') (hg₁ : objMap f' x₁' = y₁') :
    IsSurjDwyerKan (homSpaceMapOfEq f hf₀ hf₁) ↔
      IsSurjDwyerKan (homSpaceMapOfEq f' hg₀ hg₁) := by
  have h₀ : objMap (f ≫ b) x₀ = y₀' := (congrArg (objMap b) hf₀).trans hb₀
  have h₁ : objMap (f ≫ b) x₁ = y₁' := (congrArg (objMap b) hf₁).trans hb₁
  have h₀' : objMap (a ≫ f') x₀ = y₀' := (congrArg (objMap f') ha₀).trans hg₀
  have h₁' : objMap (a ≫ f') x₁ = y₁' := (congrArg (objMap f') ha₁).trans hg₁
  refine H (a := homSpaceMapOfEq a ha₀ ha₁) (b := homSpaceMapOfEq b hb₀ hb₁) ?_
    (kanComplex_homSpace_obj kX _ _) (kanComplex_homSpace_obj kY _ _)
    (kanComplex_homSpace_obj kX' _ _) (kanComplex_homSpace_obj kY' _ _)
    (isWeakEquivalence_homSpaceMapOfEq_app a ha₀ ha₁ kX kX' ha)
    (isWeakEquivalence_homSpaceMapOfEq_app b hb₀ hb₁ kY kY' hb)
  exact ((homSpaceMapOfEq_comp f b hf₀ hf₁ hb₀ hb₁ h₀ h₁).symm.trans
    (homSpaceMapOfEq_congr w h₀ h₁ h₀' h₁')).trans
      (homSpaceMapOfEq_comp a f' ha₀ ha₁ hg₀ hg₁ h₀' h₁')

/-- Surjective Dwyer–Kan equivalences are invariant under levelwise weak homotopy equivalences of
diagrams of Kan complexes. -/
theorem surjDwyerKanInvariant : ∀ n : ℕ, SurjDwyerKanInvariant.{u} n
  | 0 => by
    intro X Y X' Y' f f' a b w _ _ _ _ ha hb
    have w' : f.app (op (zeroIndex 0)) ≫ b.app (op (zeroIndex 0)) =
        a.app (op (zeroIndex 0)) ≫ f'.app (op (zeroIndex 0)) := NatTrans.congr_app w _
    exact ⟨fun h => IsWeakEquivalence.of_comp_left (ha _) (w' ▸ IsWeakEquivalence.comp h (hb _)),
      fun h => IsWeakEquivalence.of_comp_right (hb _)
        (w'.symm ▸ IsWeakEquivalence.comp (ha _) h)⟩
  | n + 1 => by
    intro X Y X' Y' f f' a b w kX kY kX' kY' ha hb
    have H := surjDwyerKanInvariant n
    have hw : ∀ x, objMap b (objMap f x) = objMap f' (objMap a x) := fun x =>
      congrArg (fun t : X ⟶ Y' => objMap t x) w
    have hb₀ := (hb (op (zeroIndex (n + 1)))).bijective_mapπ₀
    have key : ∀ x x', IsSurjDwyerKan (homSpaceMap f x x') ↔
        IsSurjDwyerKan (homSpaceMap f' (objMap a x) (objMap a x')) := fun x x' =>
      H.homSpaceMapOfEq_iff w kX kY kX' kY' ha hb rfl rfl rfl rfl (hw x) (hw x') rfl rfl
    constructor
    · intro h
      refine ⟨fun y' => ?_, fun x₀' x₁' => ?_⟩
      · obtain ⟨c, hc⟩ := hb₀.2 (SSet.π₀.mk y')
        obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
        obtain ⟨x, hx⟩ := h.1 y
        refine ⟨objMap a x, ?_⟩
        rw [← hw, ← hc, ← hx, SSet.mapπ₀_mk]
      · have ha₀ := (ha (op (zeroIndex (n + 1)))).bijective_mapπ₀
        obtain ⟨c₀, hc₀⟩ := ha₀.2 (SSet.π₀.mk x₀')
        obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective c₀
        obtain ⟨c₁, hc₁⟩ := ha₀.2 (SSet.π₀.mk x₁')
        obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective c₁
        rw [SSet.mapπ₀_mk] at hc₀ hc₁
        obtain ⟨γ₀, p₀, q₀⟩ := exists_pathDiagram_obj kX' hc₀
        obtain ⟨γ₁, p₁, q₁⟩ := exists_pathDiagram_obj kX' hc₁
        have kPX : ∀ K, SSet.KanComplex ((pathDiagram X').obj K) := fun K =>
          have := kX' K
          kanComplex_pathSpace _
        have kPY : ∀ K, SSet.KanComplex ((pathDiagram Y').obj K) := fun K =>
          have := kY' K
          kanComplex_pathSpace _
        have hev : ∀ (i : Fin 2) γ,
            objMap (pathDiagram.ev Y' i) (objMap (Functor.whiskerRight f' (ihom Δ[1])) γ) =
              objMap f' (objMap (pathDiagram.ev X' i) γ) := fun i γ =>
          congrArg (fun t : pathDiagram X' ⟶ Y' => objMap t γ) (pathDiagram.map_ev f' i)
        have e₀ := H.homSpaceMapOfEq_iff (pathDiagram.map_ev f' 0) kPX kPY kX' kY'
          (fun K => isWeakEquivalence_pathSpace_ev _ 0)
          (fun K => isWeakEquivalence_pathSpace_ev _ 0) rfl rfl p₀ p₁
          ((hev 0 γ₀).trans (congrArg (objMap f') p₀)) ((hev 0 γ₁).trans (congrArg (objMap f') p₁))
          rfl rfl
        have e₁ := H.homSpaceMapOfEq_iff (pathDiagram.map_ev f' 1) kPX kPY kX' kY'
          (fun K => isWeakEquivalence_pathSpace_ev _ 1)
          (fun K => isWeakEquivalence_pathSpace_ev _ 1) rfl rfl q₀ q₁
          ((hev 1 γ₀).trans (congrArg (objMap f') q₀)) ((hev 1 γ₁).trans (congrArg (objMap f') q₁))
          rfl rfl
        exact e₁.1 (e₀.2 ((key x₀ x₁).1 (h.2 x₀ x₁)))
    · intro h
      refine ⟨fun y => ?_, fun x x' => (key x x').2 (h.2 _ _)⟩
      obtain ⟨x', hx'⟩ := h.1 (objMap b y)
      obtain ⟨c, hc⟩ := (ha (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk x')
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      refine ⟨x, hb₀.1 ?_⟩
      rw [SSet.mapπ₀_mk] at hc
      have e := congrArg (SSet.mapπ₀ (f'.app (op (zeroIndex (n + 1))))) hc
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact ((congrArg SSet.π₀.mk (hw x)).trans e).trans hx'

/-- In a commutative square of diagrams of Kan complexes whose sides are levelwise weak homotopy
equivalences, one row is a surjective Dwyer–Kan equivalence exactly when the other is. -/
theorem isSurjDwyerKan_iff_of_square {n : ℕ} {X Y X' Y' : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f')
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (kX' : ∀ K, SSet.KanComplex (X'.obj K)) (kY' : ∀ K, SSet.KanComplex (Y'.obj K))
    (ha : ∀ K, IsWeakEquivalence (a.app K)) (hb : ∀ K, IsWeakEquivalence (b.app K)) :
    IsSurjDwyerKan f ↔ IsSurjDwyerKan f' :=
  surjDwyerKanInvariant n w kX kY kX' kY' ha hb

/-- A levelwise weak homotopy equivalence of diagrams of Kan complexes is a surjective Dwyer–Kan
equivalence. -/
theorem isSurjDwyerKan_of_forall_isWeakEquivalence :
    ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y),
      (∀ K, SSet.KanComplex (X.obj K)) → (∀ K, SSet.KanComplex (Y.obj K)) →
      (∀ K, IsWeakEquivalence (f.app K)) → IsSurjDwyerKan f
  | 0, _, _, _, _, _, h => h _
  | n + 1, X, Y, f, kX, kY, h => by
    refine ⟨fun y => ?_, fun x x' =>
      isSurjDwyerKan_of_forall_isWeakEquivalence (homSpaceMap f x x')
        (kanComplex_homSpace_obj kX x x') (kanComplex_homSpace_obj kY _ _)
        (isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kX kY h)⟩
    obtain ⟨c, hc⟩ := (h (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨x, hc⟩

/-- Composites of surjective Dwyer–Kan equivalences are surjective Dwyer–Kan equivalences. -/
theorem IsSurjDwyerKan.comp : ∀ {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    {g : Y ⟶ Z}, IsSurjDwyerKan f → IsSurjDwyerKan g → IsSurjDwyerKan (f ≫ g)
  | 0, _, _, _, _, _, hf, hg => IsWeakEquivalence.comp hf hg
  | n + 1, X, Y, Z, f, g, hf, hg => by
    refine ⟨fun z => ?_, fun x x' => ?_⟩
    · obtain ⟨y, hy⟩ := hg.1 z
      obtain ⟨x, hx⟩ := hf.1 y
      refine ⟨x, ?_⟩
      have e := congrArg (SSet.mapπ₀ (g.app (op (zeroIndex (n + 1))))) hx
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
      exact e.trans hy
    · rw [homSpaceMap_comp]
      exact IsSurjDwyerKan.comp (hf.2 x x') (hg.2 _ _)

end HigherCat

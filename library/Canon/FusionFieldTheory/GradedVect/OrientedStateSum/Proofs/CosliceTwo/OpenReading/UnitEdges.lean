/-
Squares at a unit over closed edges: their ends at the two constant chains.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ClosedEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedUnits

/-!
# Squares at a unit over closed edges

Edges with both ends pinned at the units carry squares at a unit whose strict end is pinned at
the last end of the edge.  When they bound triangles at a unit with first face the point at the
start, the square at the first chain is the last face with both ends pinned, and at the last
chain it is degenerate, as soon as the points at the units are degenerate.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.closedEdgePins`, `closedEdgeSquare`: the pinned edges and squares.
* `FusionFieldTheory.CosliceTwo.sameClass_unitPins`: points at units pinned.
* `FusionFieldTheory.CosliceTwo.sameClass_closedEdgeSquare_start`, `_finish`: **the two chains.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Paths from the image to the pins, at every chain. -/
def chainsPins {A H K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (f : A ⟶ H) (g : K ⟶ H) :
    chainsTimes (hoPullbackFunctor f g) ⟶ hoPullbackFunctor (snd chainsInto A ≫ f) g :=
  hoPullbackMk (chainsInto ◁ hoPullbackFunctor.fst f g)
    (snd _ _ ≫ hoPullbackFunctor.snd f g) (snd _ _ ≫ hoPullbackPaths f g)
    (by rw [Category.assoc, hoPullbackPaths_start, ← Category.assoc (chainsInto ◁ _),
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc])
    (by rw [Category.assoc, hoPullbackPaths_end, Category.assoc])

/-- The pins of the chains at a constant chain. -/
theorem atChain_chainsPins {A H K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (f : A ⟶ H)
    (g : K ⟶ H) (e : Fin 2) :
    atChain e _ ≫ chainsPins f g =
      hoPullbackFunctor.map (atChain e A) (𝟙 K) (𝟙 H)
        ((Category.comp_id f).trans (by
          rw [atChain, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]))
        ((Category.comp_id g).trans (Category.id_comp g).symm) := by
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, chainsPins, hoPullbackMk_fst, atChain_naturality,
      hoPullbackFunctor.map_fst]
  · rw [Category.assoc, chainsPins, hoPullbackMk_snd, hoPullbackMap_snd, Category.comp_id,
      atChain, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, chainsPins, hoPullbackMk_path, hoPullbackMap_paths,
      Functor.whiskerRight_id', atChain, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
    exact (Category.comp_id _).symm

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {k : K ⟶ stepCells Z m ⦋0⦌} {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z m ⦋0⦌)
  {X O O₀ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (d₀ d₁ : X ⟶ O) {l : O₀ ⟶ O}
  {t : O ⟶ stepCells Z m ⦋0⦌} {κ : O₀ ⟶ K} (hκ : κ ≫ k = l ≫ t)

/-- The pins of the ends of closed edges. -/
def closedEdgePins : closedPoints d₀ d₁ l ⟶ hoPullbackFunctor (lift (d₀ ≫ t) (d₁ ≫ t)) (k ⊗ₘ k) :=
  hoPullbackFunctor.map (𝟙 X) (κ ⊗ₘ κ) (t ⊗ₘ t)
    (by rw [Category.id_comp, CartesianMonoidalCategory.lift_map])
    (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hκ])

/-- The pin of the last end. -/
def lastEndPins : closedPoints d₀ d₁ l ⟶ hoPullbackFunctor (d₁ ≫ t) k :=
  closedEdgePins d₀ d₁ hκ ≫ hoPullbackFunctor.map (𝟙 X) (pinTail K 1) (edgeTail Z m 1)
    (by rw [Category.id_comp, edgeTail, CartesianMonoidalCategory.lift_snd]) (pinTail_pins Z m 1)

variable {v : chainsTimes X ⟶ unitResolved Z m}
  (hv : v ≫ unitTail Z m = snd _ _ ≫ d₁ ≫ t)

/-- **The squares over closed edges**, with both ends pinned. -/
def closedEdgeSquare : chainsTimes (closedPoints d₀ d₁ l) ⟶ closedPins k :=
  chainsInto ◁ lastEndPins d₀ d₁ hκ ≫ chainsPins (d₁ ≫ t) k ≫ overPins (unitTail Z m) k v hv ≫
    pinStart Z m hj

/-- The squares at a constant chain. -/
theorem atChain_closedEdgeSquare (e : Fin 2) :
    atChain e _ ≫ closedEdgeSquare hj d₀ d₁ hκ hv =
      lastEndPins d₀ d₁ hκ ≫ overPins (unitTail Z m) k (atChain e X ≫ v)
        (by rw [Category.assoc, hv, atChain, CartesianMonoidalCategory.lift_snd_assoc,
          Category.id_comp]) ≫ pinStart Z m hj := by
  rw [closedEdgeSquare, ← Category.assoc, atChain_naturality, Category.assoc]
  refine congrArg (lastEndPins d₀ d₁ hκ ≫ ·) ?_
  rw [← Category.assoc, atChain_chainsPins, ← Category.assoc,
    overPins_precomp (atChain e X) (ι' := d₁ ≫ t) (by
      rw [atChain, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]) v hv]

variable (l t κ) in
/-- A point over a unit, with the pins of the unit. -/
def unitPointPins (p : O ⟶ unitResolved Z m) (hp : p ≫ unitTail Z m = t) (hκ : κ ≫ k = l ≫ t) :
    O₀ ⟶ hoPullbackFunctor (unitTail Z m) k :=
  hoPullbackFunctor.lift (a := l ≫ p) (b := κ) (by rw [Category.assoc, hp, hκ])

variable {p : O ⟶ unitResolved Z m} (hp : p ≫ unitTail Z m = t)
  (hO : ∀ q, SSet.KanComplex (O.obj q)) (hO₀ : ∀ q, SSet.KanComplex (O₀.obj q))
  (hZ' : Canon.IsInjectivelyFibrant Z) (hK : Canon.IsInjectivelyFibrant K)
  (c₀ : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ K)
  (hpoint : SameClass (unitPointPins l t κ p hp hκ ≫ pinStart Z m hj)
    (toUnit O₀ ≫ c₀ ≫ degeneratePins k))

include hO hO₀ hZ' hK hpoint in
/-- **Points at units are degenerate with their pins**, over all pins. -/
theorem sameClass_unitPins :
    SameClass
      (hoPullbackFunctor.map (f := 𝟙 O) (g := l) p κ t ((Category.id_comp t).trans hp.symm)
        hκ.symm ≫ pinStart Z m hj)
      (toUnit (hoPullbackFunctor (𝟙 O) l) ≫ c₀ ≫ degeneratePins k) := by
  let i : O₀ ⟶ hoPullbackFunctor (𝟙 O) l :=
    hoPullbackFunctor.lift (a := l) (b := 𝟙 O₀) ((Category.comp_id l).trans (Category.id_comp l).symm)
  refine sameClass_of_precomp (isInjectivelyFibrant_closedPins k hZ' hK) (i := i)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 ?_) ?_
  · have := hO q
    have := hO₀ q
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_hoPullback_snd_of_isIso ((𝟙 O : O ⟶ O).app q) (l.app q)) ?_
    refine (congrArg IsWeakEquivalence (show i.app q ≫ hoPullback.snd _ _ = 𝟙 _ from
      hoPullback.lift_snd (NatTrans.congr_app
        ((Category.comp_id l).trans (Category.id_comp l).symm) q))).mpr ?_
    exact isWeakEquivalence_id _
  · rw [← Category.assoc i (toUnit _), CartesianMonoidalCategory.comp_toUnit]
    refine (congrArg (fun u ↦ SSet.π₀.mk (Canon.mapSpace.ofHom u)) (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (fun u ↦ SSet.π₀.mk (Canon.mapSpace.ofHom (u ≫ pinStart Z m hj)))
      (show i ≫ hoPullbackFunctor.map p κ t ((Category.id_comp t).trans hp.symm) hκ.symm =
        unitPointPins l t κ p hp hκ from
          hoPullbackFunctor_lift_comp_map _ _ _ _ _ _ _ rfl (Category.id_comp κ))).trans ?_
    exact hpoint

include hO hO₀ hZ' hK hpoint in
/-- An end of a closed edge valued by the points is degenerate with its pins. -/
theorem sameClass_endPins (e : Fin 2) {d : X ⟶ O} (hd : lift d₀ d₁ ≫ pinTail O e = d)
    {a : X ⟶ unitResolved Z m} (ha : SameOver (unitTail Z m) k (d ≫ t) a (d ≫ p)) :
    SameClass
      (closedEdgePins d₀ d₁ hκ ≫ hoPullbackFunctor.map a (pinTail K e) (edgeTail Z m e)
        (by rw [ha.1, ← hd]; fin_cases e <;> simp [edgeTail, pinTail]) (pinTail_pins Z m e) ≫
          pinStart Z m hj)
      (toUnit (closedPoints d₀ d₁ l) ≫ c₀ ≫ degeneratePins k) := by
  let q₁ : closedPoints d₀ d₁ l ⟶ hoPullbackFunctor (d ≫ t) k :=
    closedEdgePins d₀ d₁ hκ ≫ hoPullbackFunctor.map (𝟙 X) (pinTail K e) (edgeTail Z m e)
      (by rw [Category.id_comp, ← hd]; fin_cases e <;> simp [edgeTail, pinTail])
      (pinTail_pins Z m e)
  have e₁ : ∀ (b : X ⟶ unitResolved Z m) (h : b ≫ unitTail Z m = d ≫ t) (h₁ h₂),
      closedEdgePins d₀ d₁ hκ ≫ hoPullbackFunctor.map b (pinTail K e) (edgeTail Z m e) h₁ h₂ =
        q₁ ≫ overPins (unitTail Z m) k b h := fun b h h₁ h₂ ↦ by
    rw [Category.assoc, overPins, hoPullbackFunctor.map_comp]
    exact congrArg (_ ≫ ·) (hoPullbackFunctor.map_congr _ _ (Category.id_comp b).symm
      (Category.comp_id _).symm (Category.comp_id _).symm)
  let g : closedPoints d₀ d₁ l ⟶ hoPullbackFunctor (𝟙 O) l :=
    hoPullbackFunctor.map d (pinTail O₀ e) (pinTail O e) (by rw [Category.comp_id, hd])
      (by fin_cases e <;> simp [pinTail])
  have e₂ : q₁ ≫ overPins (unitTail Z m) k (d ≫ p) ha.2.1 =
      g ≫ hoPullbackFunctor.map p κ t ((Category.id_comp t).trans hp.symm) hκ.symm := by
    rw [overPins, Category.assoc, hoPullbackFunctor.map_comp, closedEdgePins,
      hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
    refine hoPullbackFunctor.map_congr _ _ (by simp) ?_ ?_ <;>
      fin_cases e <;> simp [edgeTail, pinTail]
  have h₁ := Canon.mapSpace.π₀_mk_ofHom_comp_right
    (Canon.mapSpace.π₀_mk_ofHom_comp_left q₁ (ha.sameClass_pinned ha.1 ha.2.1)) (pinStart Z m hj)
  rw [← Category.assoc, e₁ a ha.1]
  refine h₁.trans ?_
  rw [e₂, Category.assoc]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_left g
    (sameClass_unitPins hj hκ hp hO hO₀ hZ' hK c₀ hpoint)).trans ?_
  rw [← Category.assoc g, CartesianMonoidalCategory.comp_toUnit]

include hO hO₀ hZ' hK hpoint in
/-- **At the last chain the squares are degenerate.** -/
theorem sameClass_closedEdgeSquare_finish
    (h₁ : SameOver (unitTail Z m) k (d₁ ≫ t) (atChain 1 X ≫ v) (d₁ ≫ p)) :
    SameClass (atChain 1 _ ≫ closedEdgeSquare hj d₀ d₁ hκ hv)
      (toUnit (closedPoints d₀ d₁ l) ≫ c₀ ≫ degeneratePins k) := by
  refine Eq.trans ?_ (sameClass_endPins hj d₀ d₁ hκ hp hO hO₀ hZ' hK c₀ hpoint 1
    (CartesianMonoidalCategory.lift_snd _ _) h₁)
  rw [atChain_closedEdgeSquare, lastEndPins, overPins, ← Category.assoc, Category.assoc
    (closedEdgePins d₀ d₁ hκ), hoPullbackFunctor.map_comp, Category.assoc]
  simp only [Category.id_comp, Category.comp_id]

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hc : ∀ q, IsWeakEquivalence (toUnit (K.obj q)))
  {T : X ⟶ unitTriangles Z m} (hT : T ≫ unitTails Z m = lift (d₀ ≫ t) (d₁ ≫ t))
  {r : X ⟶ resolved (stepEnds Z m)} (hr : r ≫ resolvedImage _ = lift (d₀ ≫ t) (d₁ ≫ t))

include hO hO₀ hZ' hK hpoint hZ hc hT in
/-- **At the first chain the squares are the last faces of the triangles**, with both ends
pinned. -/
theorem sameClass_closedEdgeSquare_start
    (h₀ : SameOver (unitTail Z m) k (d₀ ≫ t) (T ≫ unitFace Z m 0) (d₀ ≫ p))
    (h₁ : SameOver (unitTail Z m) k (d₁ ≫ t) (T ≫ unitFace Z m 1) (atChain 0 X ≫ v))
    (h₂ : SameOver (resolvedImage (stepEnds Z m)) (k ⊗ₘ k) (lift (d₀ ≫ t) (d₁ ≫ t))
      (T ≫ unitLastFace Z m) r) :
    SameClass (atChain 0 _ ≫ closedEdgeSquare hj d₀ d₁ hκ hv)
      (closedEdgePins d₀ d₁ hκ ≫ overPins (resolvedImage (stepEnds Z m)) (k ⊗ₘ k) r hr) := by
  let a : closedPoints d₀ d₁ l ⟶ closedTriangles k :=
    closedEdgePins d₀ d₁ hκ ≫ overPins (unitTails Z m) (k ⊗ₘ k) T hT ≫ pinTriangles Z m hj
  have hface : ∀ e, a ≫ trianglesFace k (faceIndex e) =
      closedEdgePins d₀ d₁ hκ ≫ hoPullbackFunctor.map (T ≫ unitFace Z m e) (pinTail K e)
        (edgeTail Z m e) (by rw [Category.assoc, unitFace_tail, ← Category.assoc, hT])
        (pinTail_pins Z m e) ≫ pinStart Z m hj := fun e ↦ by
    rw [Category.assoc, Category.assoc, pinTriangles_face, ← Category.assoc (overPins _ _ _ _),
      overPins, hoPullbackFunctor.map_comp]
    simp only [Category.id_comp]
  have h : SameClass (a ≫ trianglesFace k 2)
      (toUnit (closedPoints d₀ d₁ l) ≫ c₀ ≫ degeneratePins k) :=
    Eq.trans (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (hface 0))
      (sameClass_endPins hj d₀ d₁ hκ hp hO hO₀ hZ' hK c₀ hpoint 0
        (CartesianMonoidalCategory.lift_fst _ _) h₀)
  have key := sameClass_trianglesFace k hZ' hK hc hZ a c₀ h
  have e₁ : SameClass (a ≫ trianglesFace k 1)
      (atChain 0 _ ≫ closedEdgeSquare hj d₀ d₁ hκ hv) := by
    refine Eq.trans (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (hface 1)) ?_
    rw [atChain_closedEdgeSquare]
    refine Eq.trans ?_ (Canon.mapSpace.π₀_mk_ofHom_comp_left (lastEndPins d₀ d₁ hκ)
      (Canon.mapSpace.π₀_mk_ofHom_comp_right (h₁.sameClass_pinned h₁.1 h₁.2.1) (pinStart Z m hj)))
    simp only [lastEndPins, overPins, Category.assoc]
    rw [← Category.assoc (hoPullbackFunctor.map (𝟙 X) _ _ _ _), hoPullbackFunctor.map_comp]
    simp only [Category.id_comp, Category.comp_id]
  have e₂ : a ≫ trianglesFace k 0 =
      closedEdgePins d₀ d₁ hκ ≫
        overPins (resolvedImage (stepEnds Z m)) (k ⊗ₘ k) (T ≫ unitLastFace Z m) h₂.1 := by
    rw [Category.assoc, Category.assoc, pinTriangles_last, overPins, overPins,
      hoPullbackFunctor.map_comp]
    simp only [Category.id_comp]
  refine (e₁.symm.trans key).trans (Eq.trans (congrArg (fun t ↦ SSet.π₀.mk
    (Canon.mapSpace.ofHom t)) e₂) ?_)
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left (closedEdgePins d₀ d₁ hκ) (h₂.sameClass_pinned h₂.1 hr)

end FusionFieldTheory.CosliceTwo

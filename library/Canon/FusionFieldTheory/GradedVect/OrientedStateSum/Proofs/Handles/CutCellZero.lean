/-
A cut cell of the looped space with a zero step has a zero long face.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutZero
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LongSide
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.UnitLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic

/-!
# Cut cells with a zero step

A cell of multi-index `(1, 2, K)` whose faces in the first two directions come from the unit part
is a triangle of arrows with both ends in the unit part whose corners come from the unit part, and
its three sides are closed cells of dimension two.

## Main results

* `FusionFieldTheory.Handles.exists_cut_triangle`: the triangle of a cut cell.
* `FusionFieldTheory.Handles.map_loopedHom_eq_zero_of_cut`: **a zero step gives a zero long
  face.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory TensorCat

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- The closed cell of dimension one on the image of a cell of the source is the arrow of that
cell. -/
theorem ofParallel_one_of_eq {U X : NUpleSimplicialSpace.{0} (n + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (q : (X.obj (op (loopIndex 1 K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 1 K))) _⦋0⦌)
    (h : HaveSameFaces 1 X K q ((u.app (op (loopIndex 1 K))).app (op ⦋0⦌) e))
    (hq : q = (u.app (op (loopIndex 1 K))).app (op ⦋0⦌) e) :
    relLooping.ofParallel 1 (n := n) u K q e h =
      ((relUnit u).app (op (loopIndex 0 K))).app (op ⦋0⦌) e := by
  subst hq
  exact (ofParallel_one_eq_vertex u K _ e h).trans (relUnit_app_app (k := 0) u _ e).symm

/-- Arrows with constant paths on equal cells with equal ends are equal. -/
theorem relVertex_congr {U X : NUpleSimplicialSpace.{0} (n + 1)} (u : U ⟶ X)
    (L : Fin n → SimplexCategory) {p p' : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌}
    {e e' : ((U.curry _⦋1⦌).obj (op L)) _⦋0⦌}
    (h : (X.ends.app (op L)).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌)
        ((U.ends.app (op L)).app (op ⦋0⦌) e))
    (h' : (X.ends.app (op L)).app (op ⦋0⦌) p' =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌)
        ((U.ends.app (op L)).app (op ⦋0⦌) e'))
    (hp : p = p') (he : e = e') : relVertex u L p e h = relVertex u L p' e' h' := by
  subst hp he
  rfl

variable {U X : NUpleSimplicialSpace.{0} (n + 1 + 1)} (u : U ⟶ X) {K : Fin n → SimplexCategory}

/-- The map of multi-indices given by a map in the second direction. -/
abbrev cutMap {a b : SimplexCategory} (f : a ⟶ b) :
    (consFunctor n).obj (a, K) ⟶ (consFunctor n).obj (b, K) :=
  (consFunctor n).map ((f, 𝟙 K) : ((a, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (b, K))

/-- A face of a cut cell in the second direction. -/
theorem exists_cutFace (s : (X.obj (op (loopIndex 1 ((consFunctor n).obj (⦋2⦌, K))))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 1 ((consFunctor n).obj (⦋2⦌, K))))) _⦋0⦌)
    (h : HaveSameFaces 1 (n := n + 1) X ((consFunctor n).obj (⦋2⦌, K)) s
      ((u.app (op (loopIndex 1 ((consFunctor n).obj (⦋2⦌, K))))).app (op ⦋0⦌) e))
    {a : SimplexCategory} (f : a ⟶ ⦋2⦌) :
    ∃ h' : HaveSameFaces 1 (n := n + 1) X ((consFunctor n).obj (a, K))
        ((X.map (loopIndexMap 1 (cutMap f)).op).app (op ⦋0⦌) s)
        ((u.app (op (loopIndex 1 ((consFunctor n).obj (a, K))))).app (op ⦋0⦌)
          ((U.map (loopIndexMap 1 (cutMap f)).op).app (op ⦋0⦌) e)),
      (((relHom u).curry.map f.op).app (op K)).app (op ⦋0⦌)
          (relLooping.ofParallel 1 (n := n + 1) u ((consFunctor n).obj (⦋2⦌, K)) s e h) =
        relLooping.ofParallel 1 (n := n + 1) u ((consFunctor n).obj (a, K))
          ((X.map (loopIndexMap 1 (cutMap f)).op).app (op ⦋0⦌) s)
          ((U.map (loopIndexMap 1 (cutMap f)).op).app (op ⦋0⦌) e) h' := by
  have hn : (u.app (op (loopIndex 1 ((consFunctor n).obj (a, K))))).app (op ⦋0⦌)
        ((U.map (loopIndexMap 1 (cutMap f)).op).app (op ⦋0⦌) e) =
      (X.map (loopIndexMap 1 (cutMap f)).op).app (op ⦋0⦌)
        ((u.app (op (loopIndex 1 ((consFunctor n).obj (⦋2⦌, K))))).app (op ⦋0⦌) e) :=
    congrArg (fun t => t.app (op ⦋0⦌) e) (u.naturality (loopIndexMap 1 (cutMap f)).op)
  have h' := HaveSameFaces.map_loopIndexMap (k := 1) (n := n + 1) (X := X) (cutMap f) h
  rw [← hn] at h'
  exact ⟨h', relLooping.map_ofParallel 1 (n := n + 1) u (cutMap f) s e h h'⟩

set_option maxHeartbeats 400000 in
-- the corners of the triangle are compared on nested shapes
/-- **The triangle of a cut cell**: its corners come from the source, and its sides with constant
paths are the closed cells of dimension two on its faces. -/
theorem exists_cut_triangle (s : (X.obj (op (loopIndex 1 ((consFunctor n).obj (⦋2⦌, K))))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 1 ((consFunctor n).obj (⦋2⦌, K))))) _⦋0⦌)
    (h : HaveSameFaces 1 (n := n + 1) X ((consFunctor n).obj (⦋2⦌, K)) s
      ((u.app (op (loopIndex 1 ((consFunctor n).obj (⦋2⦌, K))))).app (op ⦋0⦌) e))
    (hcorner : ∀ j : Fin 3,
      (X.map (loopIndexMap 1 (cutMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ j))).op).app (op ⦋0⦌) s =
        (u.app (op _)).app (op ⦋0⦌)
          ((U.map (loopIndexMap 1 (cutMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ j))).op).app (op ⦋0⦌) e))
    (h₂ : ∀ i : Fin 3, HaveSameFaces (1 + 1) (n := n) X K
      ((X.map (loopIndexMap 1 (cutMap (SimplexCategory.δ i))).op).app (op ⦋0⦌) s)
      ((u.app (op (loopIndex (1 + 1) K))).app (op ⦋0⦌)
        ((U.map (loopIndexMap 1 (cutMap (SimplexCategory.δ i))).op).app (op ⦋0⦌) e))) :
    ∃ (t : (((relHom u).curry _⦋2⦌).obj (op K)) _⦋0⦌)
      (e' : (((U.curry _⦋1⦌).curry _⦋2⦌).obj (op K)) _⦋0⦌)
      (hc : ∀ j : Fin 3,
        (((relHom u).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app (op ⦋0⦌) t =
          (((curryMap (relUnit u)).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌)
            ((((U.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app
              (op ⦋0⦌) e')),
      ∀ i : Fin 3, HEq
        (relLooping.ofParallel (1 + 1) (n := n) u K
          ((X.map (loopIndexMap 1 (cutMap (SimplexCategory.δ i))).op).app (op ⦋0⦌) s)
          ((U.map (loopIndexMap 1 (cutMap (SimplexCategory.δ i))).op).app (op ⦋0⦌) e) (h₂ i))
        (relVertex (relUnit u) K _ _
          (ends_edge_of_corners (relUnit u) t e' hc i)) := by
  refine ⟨relLooping.ofParallel 1 (n := n + 1) u ((consFunctor n).obj (⦋2⦌, K)) s e h, e,
    fun j => ?_, fun i => ?_⟩
  · obtain ⟨h', he⟩ := exists_cutFace u s e h (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)
    exact he.trans (ofParallel_one_of_eq (n := n + 1) u _ _ _ h' (hcorner j))
  · obtain ⟨h', he⟩ := exists_cutFace u s e h (SimplexCategory.δ i)
    obtain ⟨hu, hh⟩ := heq_ofParallel_two u K _ _ (h₂ i) h'
    refine hh.trans (heq_of_eq ?_)
    refine relVertex_congr (n := n) (relUnit u) K _ _ ?_ ?_
    · exact he.symm
    · rfl

/-- A functor on the homotopy category of one of two equal spaces reads zeros on the other. -/
theorem exists_transport {Y W : NUpleSimplicialSpace.{0} 1} (p : Y = W) {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] (V : hoCat Y ⥤ C) [V.IsEquivalence] :
    ∃ V' : hoCat W ⥤ C, V'.IsEquivalence ∧
      ∀ {d : (Y.zeroSlice _⦋1⦌) _⦋0⦌} {d' : (W.zeroSlice _⦋1⦌) _⦋0⦌}, HEq d d' →
        ∀ {x y : Y.Obj} (hs : edgeSource Y.zeroSlice d = Y.objZero x)
          (ht : edgeTarget Y.zeroSlice d = Y.objZero y) {x' y' : W.Obj}
          (hs' : edgeSource W.zeroSlice d' = W.objZero x')
          (ht' : edgeTarget W.zeroSlice d' = W.objZero y'),
          V.map (hoCat.homOfEdge d hs ht) = 0 ↔ V'.map (hoCat.homOfEdge d' hs' ht') = 0 := by
  subst p
  refine ⟨V, inferInstance, fun {d d'} hd {x y} hs ht {x' y'} hs' ht' => ?_⟩
  cases hd
  exact ⟨fun h => map_homOfEdge_eq_zero_congr V h _ _, fun h => map_homOfEdge_eq_zero_congr V h _ _⟩

section Resolution

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e₀ : (A.obj (0 : ℕ)).Obj}

/-- The faces of a cut cell in the second direction, in the resolution. -/
abbrev slabCutFace {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (s : ((G.obj (1 : ℕ)).obj (op (loopIndex 1
      ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌) (i : Fin 3) :
    ((G.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌ :=
  ((G.obj (1 : ℕ)).map (loopIndexMap 1 (cutMap (n := 1)
    (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (SimplexCategory.δ i))).op).app (op ⦋0⦌) s

/-- The images of a cut cell in the first two directions come from the unit part. -/
def HasUnitSides {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {I : Fin 3 → SimplexCategory}
    (s : ((G.obj (1 : ℕ)).obj (op I)) _⦋0⦌) : Prop :=
  ∀ (L : Fin 3 → SimplexCategory) (g : L ⟶ I) (i : Fin 3), (i : ℕ) < 2 →
    (∀ a b, (g i).toOrderHom a = (g i).toOrderHom b) →
      ((G.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) s =
        ((G.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
          (((G.map (SegalGamma.unitHom (1 : ℕ))).app (op I)).app (op ⦋0⦌)
            (closedCells.unitCell G I s))

/-- A map of diagrams keeps the faces in the unit part. -/
theorem HasUnitSides.app {G G' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : G ⟶ G')
    {I : Fin 3 → SimplexCategory} {s : ((G.obj (1 : ℕ)).obj (op I)) _⦋0⦌} (h : HasUnitSides s) :
    HasUnitSides (((α.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) s) := by
  intro L g i hi hg
  have hn : ∀ z, ((G'.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
      (((α.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) z) =
      ((α.app (1 : ℕ)).app (op L)).app (op ⦋0⦌) (((G.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) z) :=
    fun z => (congrArg (fun t => t.app (op ⦋0⦌) z) ((α.app (1 : ℕ)).naturality g.op)).symm
  have hu : ((G'.map (SegalGamma.unitHom (1 : ℕ))).app (op I)).app (op ⦋0⦌)
      (closedCells.unitCell G' I (((α.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) s)) =
      ((α.app (1 : ℕ)).app (op I)).app (op ⦋0⦌)
        (((G.map (SegalGamma.unitHom (1 : ℕ))).app (op I)).app (op ⦋0⦌)
          (closedCells.unitCell G I s)) := by
    rw [closedCells.unitCell_app α]
    exact congrArg (fun t => (t.app (op I)).app (op ⦋0⦌) (closedCells.unitCell G I s))
      (α.naturality (SegalGamma.unitHom (1 : ℕ))).symm
  rw [hu, hn, hn, h L g i hi hg]

/-- **The triangle of a cut cell of a diagram**: its sides are the looped cells of its faces. -/
theorem exists_cut_triangle_looped {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (s : ((G.obj (1 : ℕ)).obj (op (loopIndex 1
      ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌)
    (hside : HasUnitSides s)
    (hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) G
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i)) :
    ∃ (t : (((relHom (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ)))).curry _⦋2⦌).obj
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌)
      (e' : ((((G.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).obj
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌)
      (hc : ∀ j : Fin 3,
        (((relHom (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ)))).curry.map
            (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op _)).app (op ⦋0⦌) t =
          (((curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app
            (op ⦋0⦌)).app (op _)).app (op ⦋0⦌)
              (((((G.obj (0 : ℕ)).curry _⦋1⦌).curry.map
                (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op _)).app (op ⦋0⦌) e')),
      ∀ i : Fin 3, HEq (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i))
        (relVertex (m := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ)))) _ _ _
          (ends_edge_of_corners (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))
            t e' hc i)) := by
  let u := G.map (SegalGamma.unitHom (1 : ℕ))
  let K : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)
  let I : Fin 3 → SimplexCategory := loopIndex 1 ((consFunctor 1).obj (⦋2⦌, K))
  let e := closedCells.unitCell G I s
  have hn : ∀ {L : Fin 3 → SimplexCategory} (g : L ⟶ I),
      (u.app (op L)).app (op ⦋0⦌) (((G.obj (0 : ℕ)).map g.op).app (op ⦋0⦌) e) =
        ((G.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) ((u.app (op I)).app (op ⦋0⦌) e) :=
    fun g => congrArg (fun t => t.app (op ⦋0⦌) e) (u.naturality g.op)
  have h₁ : HaveSameFaces 1 (n := 2) (G.obj (1 : ℕ)) ((consFunctor 1).obj (⦋2⦌, K)) s
      ((u.app (op I)).app (op ⦋0⦌) e) :=
    fun L g i hi hg => hside L g i (Nat.lt_succ_of_lt hi) hg
  have hcor : ∀ j : Fin 3,
      ((G.obj (1 : ℕ)).map (loopIndexMap 1 (cutMap (n := 1) (K := K)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ j))).op).app (op ⦋0⦌) s =
        (u.app (op _)).app (op ⦋0⦌) (((G.obj (0 : ℕ)).map (loopIndexMap 1 (cutMap (n := 1) (K := K)
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ j))).op).app (op ⦋0⦌) e) :=
    fun j => (hside _ _ 1 (by decide) (fun _ _ => rfl)).trans (hn _).symm
  have h₂ : ∀ i : Fin 3, HaveSameFaces (1 + 1) (n := 1) (G.obj (1 : ℕ)) K (slabCutFace s i)
      ((u.app (op (loopIndex (1 + 1) K))).app (op ⦋0⦌)
        (((G.obj (0 : ℕ)).map (loopIndexMap 1 (cutMap (n := 1) (K := K)
          (SimplexCategory.δ i))).op).app (op ⦋0⦌) e)) := by
    intro i
    rw [← closedCells.unitCell_map]
    exact hq i
  obtain ⟨t, e', hc, hside₂⟩ := exists_cut_triangle (n := 1) u (K := K) s e h₁ hcor h₂
  refine ⟨t, e', hc, fun i => HEq.trans (heq_of_eq ?_) (hside₂ i)⟩
  exact ((closedCells.ofParallel_eq_ofCell 2 (n := 1) G K (slabCutFace s i) _ (h₂ i)).trans
    (closedCells.ofCell_congr 2 (n := 1) G K _ (hq i) rfl)).symm

/-- A cut cell with a zero step has a zero long face, for any diagram with Kan levels and a
contractible unit part into whose empty legs the 1-morphisms of vector spaces map. -/
theorem map_loopedHom_eq_zero_of_legs (P : TCPresentation k A)
    {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (kG : ∀ (m : SegalGamma) M, SSet.KanComplex ((G.obj m).obj M))
    (cG : ∀ M, IsWeakEquivalence (toUnit ((G.obj (0 : ℕ)).obj M)))
    (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶
      relHom (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))
    {c : (Functor.const _).obj Δ[0] ⟶ ((G.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌}
    (hΦc : c ≫ (curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app
        (op ⦋0⦌) =
      (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
          (P.obj (FinTensorCat.vect k))).objPoint
        (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
    (hΦ : ∀ M, IsWeakEquivalence (Φ.app M))
    (p : closedCells 2 (n := 1) G =
      legsHom (n := 1)
        ((curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))
        ((curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)))
    (V : hoCat (closedCells 2 (n := 1) G) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence]
    (s : ((G.obj (1 : ℕ)).obj (op (loopIndex 1
      ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌)
    (hside : HasUnitSides s)
    (hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) G
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i))
    {x y : Fin 3 → (closedCells 2 (n := 1) G).Obj}
    (hs : ∀ i, edgeSource (closedCells 2 (n := 1) G).zeroSlice
      (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) = (closedCells 2 (n := 1) G).objZero (x i))
    (ht : ∀ i, edgeTarget (closedCells 2 (n := 1) G).zeroSlice
      (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) = (closedCells 2 (n := 1) G).objZero (y i))
    (hzero : V.map (loopedHom _ (hq 2) (hs 2) (ht 2)) = 0 ∨
      V.map (loopedHom _ (hq 0) (hs 0) (ht 0)) = 0) :
    V.map (loopedHom _ (hq 1) (hs 1) (ht 1)) = 0 := by
  obtain ⟨t, e', hc, hd⟩ := exists_cut_triangle_looped s hside hq
  obtain ⟨V', hV', hiff⟩ := exists_transport p V
  choose x' hx' using fun i => (objZero_bijective (Y := legsHom (n := 1) _ _)).2
    (edgeSource (legsHom (n := 1)
      ((curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))
      ((curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app
        (op ⦋0⦌))).zeroSlice
      (relVertex (m := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ)))) _ _ _
        (ends_edge_of_corners (n := 1) _ t e' hc i)))
  choose y' hy' using fun i => (objZero_bijective (Y := legsHom (n := 1) _ _)).2
    (edgeTarget (legsHom (n := 1)
      ((curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))
      ((curryMap (n := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ))))).app
        (op ⦋0⦌))).zeroSlice
      (relVertex (m := 1) (relUnit (n := 2) (G.map (SegalGamma.unitHom (1 : ℕ)))) _ _ _
        (ends_edge_of_corners (n := 1) _ t e' hc i)))
  exact (hiff (hd 1) (hs 1) (ht 1) (hx' 1).symm (hy' 1).symm).2
    (map_homOfEdge_relVertex_eq_zero_of_cut P _ Φ hΦc hΦ
      (fun M => kG _ _)
      (fun M => kanComplex_relHom_obj (G.map (SegalGamma.unitHom (1 : ℕ))) (kG _) (kG _) M)
      (fun M => cG _) V' t e' hc (fun i => (hx' i).symm) (fun i => (hy' i).symm)
      (hzero.imp (hiff (hd 2) (hs 2) (ht 2) (hx' 2).symm (hy' 2).symm).1
        (hiff (hd 0) (hs 0) (ht 0) (hx' 0).symm (hy' 0).symm).1))

/-- **A cut cell with a zero step.** Let the faces of a cell of multi-index `(1, 2, 1)` in the
first two directions come from the unit part.  If an equivalence with the bimodule functors
annihilates the class of one of the short faces, it annihilates that of the long one. -/
theorem map_loopedHom_eq_zero_of_cut (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)
    (V : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence]
    (s : (((symmMonoidalFun.resolution A).obj (1 : ℕ)).obj (op (loopIndex 1
      ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌)
    (hside : HasUnitSides s)
    (hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i))
    {x y : Fin 3 → (closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)).Obj}
    (hs : ∀ i, edgeSource (closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)).zeroSlice
      (loopedCell _ ⦋1⦌ (slabCutFace s i) (hq i)) =
        (closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)).objZero (x i))
    (ht : ∀ i, edgeTarget (closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)).zeroSlice
      (loopedCell _ ⦋1⦌ (slabCutFace s i) (hq i)) =
        (closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)).objZero (y i))
    (hzero : V.map (loopedHom _ (hq 2) (hs 2) (ht 2)) = 0 ∨
      V.map (loopedHom _ (hq 0) (hs 0) (ht 0)) = 0) :
    V.map (loopedHom _ (hq 1) (hs 1) (ht 1)) = 0 := by
  obtain ⟨Φ, c, hΦc, p, hΦ, -, -, -⟩ := exists_emptyLeg P hP
  exact map_loopedHom_eq_zero_of_legs P
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
    (isWeakEquivalence_toUnit_resolution P) Φ hΦc hΦ p V s hside hq hs ht hzero

/-- The functor of a map of diagrams takes the class of a cell to that of its image. -/
theorem exists_map_loopedHom {G G' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : G ⟶ G')
    (q : ((G.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {x y : (closedCells 2 (n := 1) G).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero y)
    {q' : ((G'.obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌}
    (hq' : ((α.app (1 : ℕ)).app
      (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))).app (op ⦋0⦌) q = q') :
    ∃ (h' : closedCells.HasUnitFaces 2 (n := 1) G' ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q')
      (hs' : edgeSource (closedCells 2 (n := 1) G').zeroSlice (loopedCell G' ⦋1⦌ q' h') =
        (closedCells 2 (n := 1) G').objZero (objMap (closedCellsMap 2 (n := 1) α) x))
      (ht' : edgeTarget (closedCells 2 (n := 1) G').zeroSlice (loopedCell G' ⦋1⦌ q' h') =
        (closedCells 2 (n := 1) G').objZero (objMap (closedCellsMap 2 (n := 1) α) y)),
      (hoCat.map (closedCellsMap 2 (n := 1) α)).map (loopedHom q h hs ht) =
        loopedHom q' h' hs' ht' := by
  subst hq'
  exact ⟨h.app α, exists_map_homOfEdge (closedCellsMap 2 (n := 1) α) _ hs ht
    (closedCellsMap_app_ofCell 2 (n := 1) α ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q h)⟩

/-- The images of the faces of a cut cell are the faces of its image. -/
theorem app_cutFace {G G' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : G ⟶ G')
    (s : ((G.obj (1 : ℕ)).obj (op (loopIndex 1
      ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌) (i : Fin 3) :
    ((α.app (1 : ℕ)).app (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))).app
        (op ⦋0⦌) (slabCutFace s i) =
      slabCutFace (((α.app (1 : ℕ)).app (op (loopIndex 1
        ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))).app (op ⦋0⦌) s) i :=
  congrArg (fun t => t.app (op ⦋0⦌) s) ((α.app (1 : ℕ)).naturality
    (loopIndexMap 1 (cutMap (n := 1) (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (SimplexCategory.δ i))).op)

/-- What holds of the cut cells of a diagram holds of their preimages under a map. -/
theorem map_map_loopedHom_eq_zero_of_forall {G G' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (α : G ⟶ G') {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    (V : hoCat (closedCells 2 (n := 1) G') ⥤ C)
    (key : ∀ (r : ((G'.obj (1 : ℕ)).obj (op (loopIndex 1
        ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌),
      HasUnitSides r → ∀ (hr : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) G'
          ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace r i))
        {x y : Fin 3 → (closedCells 2 (n := 1) G').Obj}
        (hs : ∀ i, edgeSource (closedCells 2 (n := 1) G').zeroSlice
          (loopedCell G' ⦋1⦌ (slabCutFace r i) (hr i)) = (closedCells 2 (n := 1) G').objZero (x i))
        (ht : ∀ i, edgeTarget (closedCells 2 (n := 1) G').zeroSlice
          (loopedCell G' ⦋1⦌ (slabCutFace r i) (hr i)) = (closedCells 2 (n := 1) G').objZero (y i)),
        (V.map (loopedHom _ (hr 2) (hs 2) (ht 2)) = 0 ∨
          V.map (loopedHom _ (hr 0) (hs 0) (ht 0)) = 0) →
          V.map (loopedHom _ (hr 1) (hs 1) (ht 1)) = 0)
    (s : ((G.obj (1 : ℕ)).obj (op (loopIndex 1
      ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌)
    (hside : HasUnitSides s)
    (hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) G
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i))
    {x y : Fin 3 → (closedCells 2 (n := 1) G).Obj}
    (hs : ∀ i, edgeSource (closedCells 2 (n := 1) G).zeroSlice
      (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) = (closedCells 2 (n := 1) G).objZero (x i))
    (ht : ∀ i, edgeTarget (closedCells 2 (n := 1) G).zeroSlice
      (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) = (closedCells 2 (n := 1) G).objZero (y i))
    (hzero : V.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map
        (loopedHom _ (hq 2) (hs 2) (ht 2))) = 0 ∨
      V.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map
        (loopedHom _ (hq 0) (hs 0) (ht 0))) = 0) :
    V.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map
      (loopedHom _ (hq 1) (hs 1) (ht 1))) = 0 := by
  choose hq' hs' ht' hmap using fun i =>
    exists_map_loopedHom α _ (hq i) (hs i) (ht i) (app_cutFace α s i)
  exact (congrArg V.map (hmap 1)).trans (key _ (hside.app α) hq' hs' ht'
    (hzero.imp (congrArg V.map (hmap 2)).symm.trans (congrArg V.map (hmap 0)).symm.trans))

/-- A cut cell of a diagram over the resolution with a zero step has a zero long face: the form
in which the value of a diagram uses `FusionFieldTheory.Handles.map_loopedHom_eq_zero_of_cut`. -/
theorem map_map_loopedHom_eq_zero_of_cut (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)
    {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : G ⟶ symmMonoidalFun.resolution A)
    (V : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A)) ⥤
      (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)))
    [V.IsEquivalence]
    (s : ((G.obj (1 : ℕ)).obj (op (loopIndex 1
      ((consFunctor 1).obj (⦋2⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))) _⦋0⦌)
    (hside : HasUnitSides s)
    (hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) G
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (slabCutFace s i))
    {x y : Fin 3 → (closedCells 2 (n := 1) G).Obj}
    (hs : ∀ i, edgeSource (closedCells 2 (n := 1) G).zeroSlice
      (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) = (closedCells 2 (n := 1) G).objZero (x i))
    (ht : ∀ i, edgeTarget (closedCells 2 (n := 1) G).zeroSlice
      (loopedCell G ⦋1⦌ (slabCutFace s i) (hq i)) = (closedCells 2 (n := 1) G).objZero (y i))
    (hzero : V.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map
        (loopedHom _ (hq 2) (hs 2) (ht 2))) = 0 ∨
      V.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map
        (loopedHom _ (hq 0) (hs 0) (ht 0))) = 0) :
    V.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map
      (loopedHom _ (hq 1) (hs 1) (ht 1))) = 0 :=
  map_map_loopedHom_eq_zero_of_forall α V
    (fun r hr hf {_ _} h₁ h₂ h => map_loopedHom_eq_zero_of_cut P hP V r hr hf h₁ h₂ h)
    s hside hq hs ht hzero

end Resolution

end FusionFieldTheory.Handles

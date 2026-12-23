import Canon.Lemmas.Braid.Homological.Rel.Cells

/-!
# Maps and moves of the cells of pairs

This file collects what is needed to compute with the classes `Braid.LKCover.triCell` and
`Braid.LKCover.sqCell` of the cells of pairs of real points: the image of a class of affine
triangles under the map induced by a self-map of the cover, the three convex regions of the
plane of pairs that the lower section maps above the bad set, the fact that the edges of the
cells lie in them, and the two consequences that the class of a cell does not depend on the
truncation and is carried to itself by the map from the homology modulo a smaller bad set.

## Main results

* `Braid.LKCover.relMap_ofAffineChain`, `Braid.LKCover.relMap_ofTriangle`,
  `Braid.LKCover.relMap_ofSquare`: the induced map on classes of affine chains.
* `Braid.LKCover.segmentMapsTo_tri`, `Braid.LKCover.segmentMapsTo_sq`: the edges of the cells
  lie above the bad set.
* `Braid.LKCover.relMap_triCell`, `Braid.LKCover.relMap_sqCell`: the image of a cell.
* `Braid.LKCover.relMap_id_triCell`, `Braid.LKCover.relMap_id_sqCell`: enlarging the bad set.
* `Braid.LKCover.triCell_eq_of_lt`, `Braid.LKCover.sqCell_eq_of_lt`: independence of the
  truncation.
-/

open Metric AlgebraicTopology TupleComplex

namespace Braid

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-! ### The induced map on classes of affine chains -/

section General

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q)

/-- The map induced on relative homology by a self-map `f` of the cover sends the class of a
chain of affine triangles, read through `Φ`, to the class of the same chain read through
`f ∘ Φ`. -/
theorem relMap_ofAffineChain (Φ : C(Q, LKCover P)) (f : C(LKCover P, LKCover P))
    (hf : ∀ g x, f (deck P g x) = deck P g (f x)) {B B' : Set (PairConfig P)}
    (hB : Set.MapsTo f (over P B) (over P B')) {c : Chain Q 3}
    (hc : TupleComplex.bdry Q 2 c ∈ thinChains hQ Φ (over P B) 1) :
    relMap P f hf hB 2
        (relativeHomology.ofAffineChain ℤ hQ Set.univ (over P B) (Set.subset_univ _) Φ 2 c) =
      relativeHomology.ofAffineChain ℤ hQ Set.univ (over P B') (Set.subset_univ _) (f.comp Φ)
        2 c :=
  relativeHomology.map_ofAffineChain ℤ hQ (Set.subset_univ _) f (Set.subset_univ _)
    (Set.mapsTo_univ _ _) hB (fun _ => Set.mem_univ _) hc

/-- The map induced on relative homology by a self-map `f` of the cover sends the class of an
affine triangle, read through `Φ`, to the class of the same triangle read through `f ∘ Φ`. -/
theorem relMap_ofTriangle (Φ : C(Q, LKCover P)) (f : C(LKCover P, LKCover P))
    (hf : ∀ g x, f (deck P g x) = deck P g (f x)) {B B' : Set (PairConfig P)}
    (hB : Set.MapsTo f (over P B) (over P B')) {a b c : Q}
    (hab : SegmentMapsTo Φ (over P B) a b) (hbc : SegmentMapsTo Φ (over P B) b c)
    (hac : SegmentMapsTo Φ (over P B) a c) :
    relMap P f hf hB 2
        (relativeHomology.ofTriangle ℤ hQ Set.univ (over P B) (Set.subset_univ _) Φ a b c) =
      relativeHomology.ofTriangle ℤ hQ Set.univ (over P B') (Set.subset_univ _) (f.comp Φ)
        a b c := by
  rw [relativeHomology.ofTriangle_eq_ofAffineChain ℤ hQ _ (fun _ => Set.mem_univ _),
    relativeHomology.ofTriangle_eq_ofAffineChain ℤ hQ _ (fun _ => Set.mem_univ _)]
  exact relMap_ofAffineChain hQ Φ f hf hB (bdry_tri_mem_thinChains hQ hab hbc hac)

/-- The map induced on relative homology by a self-map `f` of the cover sends the class of an
affine quadrilateral, read through `Φ`, to the class of the same quadrilateral read through
`f ∘ Φ`. -/
theorem relMap_ofSquare (Φ : C(Q, LKCover P)) (f : C(LKCover P, LKCover P))
    (hf : ∀ g x, f (deck P g x) = deck P g (f x)) {B B' : Set (PairConfig P)}
    (hB : Set.MapsTo f (over P B) (over P B')) {a b c d : Q}
    (hab : SegmentMapsTo Φ (over P B) a b) (hbc : SegmentMapsTo Φ (over P B) b c)
    (hcd : SegmentMapsTo Φ (over P B) c d) (had : SegmentMapsTo Φ (over P B) a d) :
    relMap P f hf hB 2
        (relativeHomology.ofSquare ℤ hQ Set.univ (over P B) (Set.subset_univ _) Φ a b c d) =
      relativeHomology.ofSquare ℤ hQ Set.univ (over P B') (Set.subset_univ _) (f.comp Φ)
        a b c d :=
  relMap_ofAffineChain hQ Φ f hf hB (bdry_quad_mem_thinChains hQ hab hbc hcd had)

end General

/-! ### The three regions of the plane of pairs above the bad set -/

/-- The pairs `(x, y)` whose first point is at distance less than `δ` from the `j`-th standard
coordinate. -/
def nearFst (n j : ℕ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1 - standardCoord n j| < δ}

/-- The pairs `(x, y)` whose second point is at distance less than `δ` from the `j`-th standard
coordinate. -/
def nearSnd (n j : ℕ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.2 - standardCoord n j| < δ}

/-- The pairs `(x, y)` with `y - x < δ`. -/
def nearDiagonal (δ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 - z.1 < δ}

/-- The set `nearFst n j δ` is convex. -/
theorem convex_nearFst (n j : ℕ) (δ : ℝ) : Convex ℝ (nearFst n j δ) := by
  have h1 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e : nearFst n j δ = {z : ℝ × ℝ | standardCoord n j - δ < z.1} ∩
      {z : ℝ × ℝ | z.1 < standardCoord n j + δ} := by
    ext z
    simp only [nearFst, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [e]
  exact (convex_halfSpace_gt h1 _).inter (convex_halfSpace_lt h1 _)

/-- The set `nearSnd n j δ` is convex. -/
theorem convex_nearSnd (n j : ℕ) (δ : ℝ) : Convex ℝ (nearSnd n j δ) := by
  have h1 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e : nearSnd n j δ = {z : ℝ × ℝ | standardCoord n j - δ < z.2} ∩
      {z : ℝ × ℝ | z.2 < standardCoord n j + δ} := by
    ext z
    simp only [nearSnd, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [e]
  exact (convex_halfSpace_gt h1 _).inter (convex_halfSpace_lt h1 _)

/-- The set `nearDiagonal δ` is convex. -/
theorem convex_nearDiagonal (δ : ℝ) : Convex ℝ (nearDiagonal δ) := by
  have h3 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2 - z.1) :=
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  exact convex_halfSpace_lt h3 δ

variable {n : ℕ} {a b : ℕ}

/-- The lifted cell lies above the bad set on the region `nearFst`. -/
theorem cellMap_mem_of_mem_nearFst {j : ℕ} (hj : j < n) {δ : ℝ} (z : cellDom n a b)
    (hz : (z : ℝ × ℝ) ∈ nearFst n j δ) :
    cellMap n a b z ∈ over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) :=
  cellMap_mem_over_badSet_of_fst z hj hz

/-- The lifted cell lies above the bad set on the region `nearSnd`. -/
theorem cellMap_mem_of_mem_nearSnd {j : ℕ} (hj : j < n) {δ : ℝ} (z : cellDom n a b)
    (hz : (z : ℝ × ℝ) ∈ nearSnd n j δ) :
    cellMap n a b z ∈ over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) :=
  cellMap_mem_over_badSet_of_snd z hj hz

/-- The lifted cell lies above the bad set on the region `nearDiagonal`. -/
theorem cellMap_mem_of_mem_nearDiagonal {δ : ℝ} (z : cellDom n a b)
    (hz : (z : ℝ × ℝ) ∈ nearDiagonal δ) :
    cellMap n a b z ∈ over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) :=
  cellMap_mem_over_badSet_of_sub z hz

/-! ### The corners and the edges of the cells -/

section Corners

variable (n : ℕ) (a : Fin (n - 1)) {b : Fin (n - 1)} (hab : a < b) {η : ℝ} (hη : 0 < η)
  (hη' : 3 * η < 2 / ((n : ℝ) + 1))

/-- The first corner `(p_a + η, p_a + 2 η)` of the triangle cell. -/
noncomputable def triA : cellDom n a a := cellPt _ _ (triCorner_mem n a hη hη').1

/-- The second corner `(p_{a+1} - 2 η, p_{a+1} - η)` of the triangle cell. -/
noncomputable def triB : cellDom n a a := cellPt _ _ (triCorner_mem n a hη hη').2.1

/-- The third corner `(p_a + η, p_{a+1} - η)` of the triangle cell. -/
noncomputable def triC : cellDom n a a := cellPt _ _ (triCorner_mem n a hη hη').2.2

/-- The first corner `(p_a + η, p_b + η)` of the square cell. -/
noncomputable def sqA : cellDom n a b := cellPt _ _ (sqCorner_mem n hab hη hη').1

/-- The second corner `(p_{a+1} - η, p_b + η)` of the square cell. -/
noncomputable def sqB : cellDom n a b := cellPt _ _ (sqCorner_mem n hab hη hη').2.1

/-- The third corner `(p_{a+1} - η, p_{b+1} - η)` of the square cell. -/
noncomputable def sqC : cellDom n a b := cellPt _ _ (sqCorner_mem n hab hη hη').2.2.1

/-- The fourth corner `(p_a + η, p_{b+1} - η)` of the square cell. -/
noncomputable def sqD : cellDom n a b := cellPt _ _ (sqCorner_mem n hab hη hη').2.2.2

/-- The triangle cell is the class of the triangle with the corners `triA`, `triB`, `triC`. -/
theorem triCell_eq (δ : ℝ) :
    triCell n a δ hη hη' = relativeHomology.ofTriangle ℤ (convex_cellDom n a a) Set.univ
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (Set.subset_univ _) (cellMap n a a) (triA n a hη hη') (triB n a hη hη')
      (triC n a hη hη') :=
  rfl

/-- The square cell is the class of the quadrilateral with the corners `sqA`, `sqB`, `sqC`,
`sqD`. -/
theorem sqCell_eq (δ : ℝ) :
    sqCell n hab δ hη hη' = relativeHomology.ofSquare ℤ (convex_cellDom n a b) Set.univ
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (Set.subset_univ _) (cellMap n a b) (sqA n a hab hη hη') (sqB n a hab hη hη')
      (sqC n a hab hη hη') (sqD n a hab hη hη') :=
  rfl

variable {δ : ℝ}

/-- The corners `triA` and `triB` lie in the region `nearDiagonal`. -/
theorem triA_triB_mem (hηδ : η < δ) :
    ((triA n a hη hη' : cellDom n a a) : ℝ × ℝ) ∈ nearDiagonal δ ∧
      ((triB n a hη hη' : cellDom n a a) : ℝ × ℝ) ∈ nearDiagonal δ := by
  constructor
  · show standardCoord n a + 2 * η - (standardCoord n a + η) < δ
    linarith
  · show standardCoord n (a + 1) - η - (standardCoord n (a + 1) - 2 * η) < δ
    linarith

/-- The corners `triB` and `triC` lie in the region `nearSnd` of the puncture `p_{a+1}`. -/
theorem triB_triC_mem (hηδ : η < δ) :
    ((triB n a hη hη' : cellDom n a a) : ℝ × ℝ) ∈ nearSnd n (a + 1) δ ∧
      ((triC n a hη hη' : cellDom n a a) : ℝ × ℝ) ∈ nearSnd n (a + 1) δ := by
  have h : |standardCoord n (a + 1) - η - standardCoord n (a + 1)| < δ := by
    rw [show standardCoord n (a + 1) - η - standardCoord n (a + 1) = -η by ring, abs_neg,
      abs_of_pos hη]
    exact hηδ
  exact ⟨h, h⟩

/-- The corners `triA` and `triC` lie in the region `nearFst` of the puncture `p_a`. -/
theorem triA_triC_mem (hηδ : η < δ) :
    ((triA n a hη hη' : cellDom n a a) : ℝ × ℝ) ∈ nearFst n a δ ∧
      ((triC n a hη hη' : cellDom n a a) : ℝ × ℝ) ∈ nearFst n a δ := by
  have h : |standardCoord n a + η - standardCoord n a| < δ := by
    rw [show standardCoord n a + η - standardCoord n a = η by ring, abs_of_pos hη]
    exact hηδ
  exact ⟨h, h⟩

/-- **The edges of the triangle cell lie above the bad set** when the truncation is less than
the scale of the bad set. -/
theorem segmentMapsTo_tri (hηδ : η < δ) :
    SegmentMapsTo (cellMap n a a)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (triA n a hη hη') (triB n a hη hη') ∧
      SegmentMapsTo (cellMap n a a)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (triB n a hη hη') (triC n a hη hη') ∧
      SegmentMapsTo (cellMap n a a)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (triA n a hη hη') (triC n a hη hη') :=
  ⟨SegmentMapsTo.of_convex (convex_nearDiagonal δ) (triA_triB_mem n a hη hη' hηδ).1
      (triA_triB_mem n a hη hη' hηδ).2 fun z hz => cellMap_mem_of_mem_nearDiagonal z hz,
    SegmentMapsTo.of_convex (convex_nearSnd n (a + 1) δ) (triB_triC_mem n a hη hη' hηδ).1
      (triB_triC_mem n a hη hη' hηδ).2
      fun z hz => cellMap_mem_of_mem_nearSnd (by have := a.2; omega) z hz,
    SegmentMapsTo.of_convex (convex_nearFst n a δ) (triA_triC_mem n a hη hη' hηδ).1
      (triA_triC_mem n a hη hη' hηδ).2
      fun z hz => cellMap_mem_of_mem_nearFst (by have := a.2; omega) z hz⟩

/-- **The sides of the square cell lie above the bad set** when the truncation is less than the
scale of the bad set. -/
theorem segmentMapsTo_sq (hηδ : η < δ) :
    SegmentMapsTo (cellMap n a b)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (sqA n a hab hη hη') (sqB n a hab hη hη') ∧
      SegmentMapsTo (cellMap n a b)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (sqB n a hab hη hη') (sqC n a hab hη hη') ∧
      SegmentMapsTo (cellMap n a b)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (sqC n a hab hη hη') (sqD n a hab hη hη') ∧
      SegmentMapsTo (cellMap n a b)
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (sqA n a hab hη hη') (sqD n a hab hη hη') := by
  have hlo : ∀ c : ℝ, |c + η - c| < δ := fun c => by
    rw [show c + η - c = η by ring, abs_of_pos hη]
    exact hηδ
  have hhi : ∀ c : ℝ, |c - η - c| < δ := fun c => by
    rw [show c - η - c = -η by ring, abs_neg, abs_of_pos hη]
    exact hηδ
  have ha := a.2
  have hb := b.2
  exact ⟨SegmentMapsTo.of_convex (convex_nearSnd n b δ) (hlo _) (hlo _)
      fun z hz => cellMap_mem_of_mem_nearSnd (by omega) z hz,
    SegmentMapsTo.of_convex (convex_nearFst n (a + 1) δ) (hhi _) (hhi _)
      fun z hz => cellMap_mem_of_mem_nearFst (by omega) z hz,
    SegmentMapsTo.of_convex (convex_nearSnd n (b + 1) δ) (hhi _) (hhi _)
      fun z hz => cellMap_mem_of_mem_nearSnd (by omega) z hz,
    SegmentMapsTo.of_convex (convex_nearFst n a δ) (hlo _) (hlo _)
      fun z hz => cellMap_mem_of_mem_nearFst (by omega) z hz⟩

/-! ### The image of a cell under a self-map of the cover -/

/-- The map induced by a self-map `f` of the cover sends the triangle cell to the class of the
same triangle lifted by `f ∘ cellMap`. -/
theorem relMap_triCell (f : C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
    (hf : ∀ g x, f (deck (standardPunctures n) g x) = deck (standardPunctures n) g (f x))
    {δ' : ℝ}
    (hB : Set.MapsTo f
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (hηδ : η < δ) :
    relMap (standardPunctures n) f hf hB 2 (triCell n a δ hη hη') =
      relativeHomology.ofTriangle ℤ (convex_cellDom n a a) Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))
        (Set.subset_univ _) (f.comp (cellMap n a a)) (triA n a hη hη') (triB n a hη hη')
        (triC n a hη hη') :=
  relMap_ofTriangle (convex_cellDom n a a) (cellMap n a a) f hf hB
    (segmentMapsTo_tri n a hη hη' hηδ).1 (segmentMapsTo_tri n a hη hη' hηδ).2.1
    (segmentMapsTo_tri n a hη hη' hηδ).2.2

/-- The map induced by a self-map `f` of the cover sends the square cell to the class of the
same quadrilateral lifted by `f ∘ cellMap`. -/
theorem relMap_sqCell (f : C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
    (hf : ∀ g x, f (deck (standardPunctures n) g x) = deck (standardPunctures n) g (f x))
    {δ' : ℝ}
    (hB : Set.MapsTo f
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (hηδ : η < δ) :
    relMap (standardPunctures n) f hf hB 2 (sqCell n hab δ hη hη') =
      relativeHomology.ofSquare ℤ (convex_cellDom n a b) Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))
        (Set.subset_univ _) (f.comp (cellMap n a b)) (sqA n a hab hη hη') (sqB n a hab hη hη')
        (sqC n a hab hη hη') (sqD n a hab hη hη') :=
  relMap_ofSquare (convex_cellDom n a b) (cellMap n a b) f hf hB
    (segmentMapsTo_sq n a hab hη hη' hηδ).1 (segmentMapsTo_sq n a hab hη hη' hηδ).2.1
    (segmentMapsTo_sq n a hab hη hη' hηδ).2.2.1 (segmentMapsTo_sq n a hab hη hη' hηδ).2.2.2

/-- **Enlarging the bad set** carries the triangle cell to the triangle cell. -/
theorem relMap_id_triCell {δ' : ℝ}
    (hid : ∀ g x, (ContinuousMap.id (LKCover (standardPunctures n)))
      (deck (standardPunctures n) g x) =
      deck (standardPunctures n) g ((ContinuousMap.id (LKCover (standardPunctures n))) x))
    (hB : Set.MapsTo (ContinuousMap.id (LKCover (standardPunctures n)))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (hηδ : η < δ) :
    relMap (standardPunctures n) (ContinuousMap.id _) hid hB 2 (triCell n a δ hη hη') =
      triCell n a δ' hη hη' :=
  relMap_triCell n a hη hη' _ hid hB hηδ

/-- **Enlarging the bad set** carries the square cell to the square cell. -/
theorem relMap_id_sqCell {δ' : ℝ}
    (hid : ∀ g x, (ContinuousMap.id (LKCover (standardPunctures n)))
      (deck (standardPunctures n) g x) =
      deck (standardPunctures n) g ((ContinuousMap.id (LKCover (standardPunctures n))) x))
    (hB : Set.MapsTo (ContinuousMap.id (LKCover (standardPunctures n)))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (hηδ : η < δ) :
    relMap (standardPunctures n) (ContinuousMap.id _) hid hB 2 (sqCell n hab δ hη hη') =
      sqCell n hab δ' hη hη' :=
  relMap_sqCell n a hab hη hη' _ hid hB hηδ

/-! ### Independence of the truncation -/

/-- **The class of the triangle cell does not depend on the truncation**, as long as it is less
than the scale of the bad set. -/
theorem triCell_eq_of_lt {η₂ : ℝ} (hη₂ : 0 < η₂) (hη₂' : 3 * η₂ < 2 / ((n : ℝ) + 1))
    (hηδ : η < δ) (hη₂δ : η₂ < δ) : triCell n a δ hη₂ hη₂' = triCell n a δ hη hη' := by
  have ha := a.2
  rw [triCell_eq, triCell_eq]
  refine relativeHomology.ofTriangle_prism ℤ (convex_cellDom n a a) (Set.subset_univ _)
    (fun _ => Set.mem_univ _) ?_ ?_ ?_
  · refine AffineMapsTo.of_convex (convex_nearDiagonal δ) (fun i => ?_)
      fun z hz => cellMap_mem_of_mem_nearDiagonal z hz
    fin_cases i
    · exact (triA_triB_mem n a hη hη' hηδ).1
    · exact (triA_triB_mem n a hη hη' hηδ).2
    · exact (triA_triB_mem n a hη₂ hη₂' hη₂δ).1
    · exact (triA_triB_mem n a hη₂ hη₂' hη₂δ).2
  · refine AffineMapsTo.of_convex (convex_nearFst n a δ) (fun i => ?_)
      fun z hz => cellMap_mem_of_mem_nearFst (by omega) z hz
    fin_cases i
    · exact (triA_triC_mem n a hη hη' hηδ).1
    · exact (triA_triC_mem n a hη hη' hηδ).2
    · exact (triA_triC_mem n a hη₂ hη₂' hη₂δ).1
    · exact (triA_triC_mem n a hη₂ hη₂' hη₂δ).2
  · refine AffineMapsTo.of_convex (convex_nearSnd n (a + 1) δ) (fun i => ?_)
      fun z hz => cellMap_mem_of_mem_nearSnd (by omega) z hz
    fin_cases i
    · exact (triB_triC_mem n a hη hη' hηδ).1
    · exact (triB_triC_mem n a hη hη' hηδ).2
    · exact (triB_triC_mem n a hη₂ hη₂' hη₂δ).1
    · exact (triB_triC_mem n a hη₂ hη₂' hη₂δ).2

/-- **The class of the square cell does not depend on the truncation**, as long as it is less
than the scale of the bad set. -/
theorem sqCell_eq_of_lt {η₂ : ℝ} (hη₂ : 0 < η₂) (hη₂' : 3 * η₂ < 2 / ((n : ℝ) + 1))
    (hηδ : η < δ) (hη₂δ : η₂ < δ) : sqCell n hab δ hη₂ hη₂' = sqCell n hab δ hη hη' := by
  have ha := a.2
  have hb := b.2
  have hlo : ∀ (c e : ℝ), 0 < e → e < δ → |c + e - c| < δ := fun c e he heδ => by
    rw [show c + e - c = e by ring, abs_of_pos he]
    exact heδ
  have hhi : ∀ (c e : ℝ), 0 < e → e < δ → |c - e - c| < δ := fun c e he heδ => by
    rw [show c - e - c = -e by ring, abs_neg, abs_of_pos he]
    exact heδ
  rw [sqCell_eq, sqCell_eq]
  refine relativeHomology.ofSquare_prism ℤ (convex_cellDom n a b) (Set.subset_univ _) ?_ ?_ ?_ ?_
  · refine AffineMapsTo.of_convex (convex_nearSnd n b δ) (fun i => ?_)
      fun z hz => cellMap_mem_of_mem_nearSnd (by omega) z hz
    fin_cases i
    · exact hlo _ _ hη hηδ
    · exact hlo _ _ hη hηδ
    · exact hlo _ _ hη₂ hη₂δ
    · exact hlo _ _ hη₂ hη₂δ
  · refine AffineMapsTo.of_convex (convex_nearFst n (a + 1) δ) (fun i => ?_)
      fun z hz => cellMap_mem_of_mem_nearFst (by omega) z hz
    fin_cases i
    · exact hhi _ _ hη hηδ
    · exact hhi _ _ hη hηδ
    · exact hhi _ _ hη₂ hη₂δ
    · exact hhi _ _ hη₂ hη₂δ
  · refine AffineMapsTo.of_convex (convex_nearSnd n (b + 1) δ) (fun i => ?_)
      fun z hz => cellMap_mem_of_mem_nearSnd (by omega) z hz
    fin_cases i
    · exact hhi _ _ hη hηδ
    · exact hhi _ _ hη hηδ
    · exact hhi _ _ hη₂ hη₂δ
    · exact hhi _ _ hη₂ hη₂δ
  · refine AffineMapsTo.of_convex (convex_nearFst n a δ) (fun i => ?_)
      fun z hz => cellMap_mem_of_mem_nearFst (by omega) z hz
    fin_cases i
    · exact hlo _ _ hη hηδ
    · exact hlo _ _ hη hηδ
    · exact hlo _ _ hη₂ hη₂δ
    · exact hlo _ _ hη₂ hη₂δ

end Corners

end LKCover

end Braid

import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.CobordismGeneral.Rotation.CircleParts
import Canon.Lemmas.CobordismGeneral.Rotation.KinkHalves

/-!
# The moving folds of the kink and their sides

The fold of each half is cut out of the half, and its two bands out of the three bands.  Over an
edge of weights these move from the kink to the circle.  The outer sides of the folds are empty,
the middle ones are their bands, and on the circle the first and the last band coincide.

## Main definitions

* `CobordismGeneral.Rotation.lowerFoldTuple`, `upperFoldTuple`: the folds as tuples.
* `CobordismGeneral.Rotation.lowerBandPair`, `upperBandPair`: their pairs of bands.

## Main results

* `CobordismGeneral.Rotation.lowerFoldTuple_middle`, `upperFoldTuple_middle`: the middle sides.
* `CobordismGeneral.Rotation.lowerFoldTuple_end`, `upperFoldTuple_end`: the outer sides are empty.
* `CobordismGeneral.Rotation.lowerBandPair_one`: on the circle the pairs are exchanged.
-/

open CategoryTheory Bundle HigherBord Real

noncomputable section

namespace CobordismGeneral.Rotation

variable {n l m : ℕ}

/-! ### Weights at the vertices -/

/-- At the vertices of the edge the weight of the second one is zero and one. -/
theorem weight_one_map (i : Fin 2) (f : Fin 1 → Fin 2) (hf : f 0 = i) (s : ExtSimplex 0) :
    weight 1 (ExtSimplex.map f s).1 = if i = 1 then 1 else 0 := by
  rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex, hf, weight_vertex]
  simp [eq_comm]

/-- The three bands pull back to the bands at the pulled back weights. -/
theorem bands_spatial (f : Fin (m + 1) → Fin (l + 1)) (u v x : FoldWeight l)
    (u' v' x' : FoldWeight m) (hux : ∀ s : ExtSimplex l, u.toFun s.1 = 0 ∨ x.toFun s.1 = 0)
    (hux' : ∀ s : ExtSimplex m, u'.toFun s.1 = 0 ∨ x'.toFun s.1 = 0)
    (hu : ∀ s : ExtSimplex m, u.toFun (ExtSimplex.map f s).1 = u'.toFun s.1)
    (hv : ∀ s : ExtSimplex m, v.toFun (ExtSimplex.map f s).1 = v'.toFun s.1)
    (hx : ∀ s : ExtSimplex m, x.toFun (ExtSimplex.map f s).1 = x'.toFun s.1) :
    (bands n u v x hux).spatial f = bands n u' v' x' hux' := by
  have hI : (fun i => (bandIntervals n l i).spatial f) = bandIntervals n m := funext fun i =>
    congrArg (fun J : IntSimplex (cutLevel n i) m =>
        (J.reindex (pairFace n 0 i)).reindex (endFace n 0 i))
      (congrFun (cutIntervals_spatial f) i)
  refine Subtype.ext (Prod.ext hI (funext fun j => ?_))
  fin_cases j
  · exact graph_foldPiece_spatial u f hI (isFoldWindow_band u 0) (isFoldWindow_band u' 0) hu
  · exact graph_foldPiece_spatial v f hI (isFoldWindow_band v 1) (isFoldWindow_band v' 1) hv
  · exact graph_foldPiece_spatial x f hI (isFoldWindow_band x 2) (isFoldWindow_band x' 2) hx

/-! ### The folds and their pairs of bands -/

variable (w : FoldWeight l)

/-- The fold of the lower half, alone. -/
def lowerFoldTuple (n : ℕ) (w : FoldWeight l) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1 (circleLevel n) l :=
  (lowerHalf n w).gamma ![0, 0, 1]

/-- The fold of the upper half, alone. -/
def upperFoldTuple (n : ℕ) (w : FoldWeight l) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1 (circleLevel n) l :=
  (upperHalf n w).gamma ![0, 1, 0]

/-- The last two bands, those of the lower fold. -/
def lowerBandPair (n : ℕ) (w : FoldWeight l) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 2 (fun _ => 0) l :=
  (bands n (FoldWeight.zero l) w w fun _ => Or.inl rfl).gamma ![0, 0, 1, 2]

/-- The first two bands, those of the upper fold. -/
def upperBandPair (n : ℕ) (w : FoldWeight l) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 2 (fun _ => 0) l :=
  (bands n w w (FoldWeight.zero l) fun _ => Or.inr rfl).gamma ![0, 1, 2, 0]

/-- The lower fold alone has the graph of the fold. -/
theorem lowerFoldTuple_graph (j : Fin 1) :
    (lowerFoldTuple n w).1.2 j = (lowerFold n w).graph := by
  obtain rfl := Fin.fin_one_eq_zero j
  ext z
  simp [lowerFoldTuple, lowerHalf, StableStrTuple.gamma, ArcFamily.tuple, Fin.exists_fin_succ]

/-- The upper fold alone has the graph of the fold. -/
theorem upperFoldTuple_graph (j : Fin 1) :
    (upperFoldTuple n w).1.2 j = (upperFold n w).graph := by
  obtain rfl := Fin.fin_one_eq_zero j
  ext z
  simp [upperFoldTuple, upperHalf, StableStrTuple.gamma, ArcFamily.tuple, Fin.exists_fin_succ]

/-- The lower fold pulls back to the fold at the pulled back weight. -/
theorem lowerFoldTuple_spatial (f : Fin (m + 1) → Fin (l + 1)) (w' : FoldWeight m)
    (hw : ∀ s : ExtSimplex m, w.toFun (ExtSimplex.map f s).1 = w'.toFun s.1) :
    (lowerFoldTuple n w).spatial f = lowerFoldTuple n w' := by
  rw [lowerFoldTuple, ← StableStrTuple.gamma_spatial, lowerHalf_spatial w f w' hw, lowerFoldTuple]

/-- The upper fold pulls back to the fold at the pulled back weight. -/
theorem upperFoldTuple_spatial (f : Fin (m + 1) → Fin (l + 1)) (w' : FoldWeight m)
    (hw : ∀ s : ExtSimplex m, w.toFun (ExtSimplex.map f s).1 = w'.toFun s.1) :
    (upperFoldTuple n w).spatial f = upperFoldTuple n w' := by
  rw [upperFoldTuple, ← StableStrTuple.gamma_spatial, upperHalf_spatial w f w' hw, upperFoldTuple]

/-- The pair of the lower fold pulls back to the pair at the pulled back weight. -/
theorem lowerBandPair_spatial (f : Fin (m + 1) → Fin (l + 1)) (w' : FoldWeight m)
    (hw : ∀ s : ExtSimplex m, w.toFun (ExtSimplex.map f s).1 = w'.toFun s.1) :
    (lowerBandPair n w).spatial f = lowerBandPair n w' := by
  rw [lowerBandPair, ← StableStrTuple.gamma_spatial,
    bands_spatial f _ w w (FoldWeight.zero m) w' w' _ (fun _ => Or.inl rfl) (fun _ => rfl) hw hw,
    lowerBandPair]

/-- The pair of the upper fold pulls back to the pair at the pulled back weight. -/
theorem upperBandPair_spatial (f : Fin (m + 1) → Fin (l + 1)) (w' : FoldWeight m)
    (hw : ∀ s : ExtSimplex m, w.toFun (ExtSimplex.map f s).1 = w'.toFun s.1) :
    (upperBandPair n w).spatial f = upperBandPair n w' := by
  rw [upperBandPair, ← StableStrTuple.gamma_spatial,
    bands_spatial f w w _ w' w' (FoldWeight.zero m) _ (fun _ => Or.inr rfl) hw hw (fun _ => rfl),
    upperBandPair]

/-- In the middle the lower fold is the union of its two bands. -/
theorem lowerFoldTuple_middle (g : Fin 3 → Fin 2) (h₀ : g 1 = 1) (h₁ : g 2 = 1) :
    (lowerFoldTuple n w).reindex (endFace n 1) = (lowerBandPair n w).gamma g := by
  refine Subtype.ext (Prod.ext (lowerIntervals_end n l) (funext fun j => ?_))
  show (lowerFoldTuple n w).1.2 j ∩ _ = _
  rw [lowerFoldTuple_graph]
  refine ((lowerFold n w).graph_reindex (endFace n 1)).symm.trans
    ((lowerFold_middle w).trans (Set.ext fun z => ?_))
  simp [lowerBandPair, bands, StableStrTuple.gamma, ArcFamily.tuple, Fin.exists_fin_succ,
    Fin.fin_one_eq_zero j, h₀, h₁]

/-- In the middle the upper fold is the union of its two bands. -/
theorem upperFoldTuple_middle (g : Fin 3 → Fin 2) (h₀ : g 1 = 1) (h₁ : g 2 = 1) :
    (upperFoldTuple n w).reindex (endFace n 0) = (upperBandPair n w).gamma g := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  show (upperFoldTuple n w).1.2 j ∩ _ = _
  rw [upperFoldTuple_graph]
  refine ((upperFold n w).graph_reindex (endFace n 0)).symm.trans
    ((upperFold_middle w).trans (Set.ext fun z => ?_))
  simp [upperBandPair, bands, StableStrTuple.gamma, ArcFamily.tuple, Fin.exists_fin_succ,
    Fin.fin_one_eq_zero j, h₀, h₁]

/-- The outer side of the lower fold is empty. -/
theorem lowerFoldTuple_end (j : Fin 1) :
    ((lowerFoldTuple n w).reindex (endFace n 0)).1.2 j = ∅ := by
  show (lowerFoldTuple n w).1.2 j ∩ _ = _
  rw [lowerFoldTuple_graph]
  exact ((lowerFold n w).graph_reindex (endFace n 0)).symm.trans (lowerFold_end w)

/-- The outer side of the upper fold is empty. -/
theorem upperFoldTuple_end (j : Fin 1) :
    ((upperFoldTuple n w).reindex (endFace n 1)).1.2 j = ∅ := by
  show (upperFoldTuple n w).1.2 j ∩ _ = _
  rw [upperFoldTuple_graph]
  exact ((upperFold n w).graph_reindex (endFace n 1)).symm.trans (upperFold_end w)

/-- The intervals at the outer side of the lower half are those at the first end of the circle. -/
theorem lowerIntervals_start (n l : ℕ) (i : Fin (n + 2)) :
    (lowerIntervals n l i).reindex (endFace n 0 i) =
      ((circleIntervals n i).reindex (endFace n 0 i)).spatial (fun _ : Fin (l + 1) => 0) := by
  refine Fin.cases ?_ (fun j => rfl) i
  refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
    obtain rfl := Fin.fin_one_eq_zero j <;> rfl

/-- The intervals at the outer side of the upper half are those at the last end of the circle. -/
theorem upperIntervals_stop (n l : ℕ) (i : Fin (n + 2)) :
    (upperIntervals n l i).reindex (endFace n 1 i) =
      ((circleIntervals n i).reindex (endFace n 1 i)).spatial (fun _ : Fin (l + 1) => 0) := by
  refine Fin.cases ?_ (fun j => rfl) i
  refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
    obtain rfl := Fin.fin_one_eq_zero j <;> rfl

/-- The lower half of the circle is the lower fold at the weight one. -/
theorem cutCircle_lowerFoldTuple (n : ℕ) :
    (cutCircle n).reindex (pairFace n 2) = lowerFoldTuple n (FoldWeight.one 0) :=
  (cutCircle_lowerFold (w := FoldWeight.one 0) fun _ => rfl).trans
    (Subtype.ext (Prod.ext rfl (funext fun j => (lowerFoldTuple_graph _ j).symm)))

/-- The upper half of the circle is the upper fold at the weight one. -/
theorem cutCircle_upperFoldTuple (n : ℕ) :
    (cutCircle n).reindex (pairFace n 0) = upperFoldTuple n (FoldWeight.one 0) :=
  (cutCircle_upperFold (w := FoldWeight.one 0) fun _ => rfl).trans
    (Subtype.ext (Prod.ext rfl (funext fun j => (upperFoldTuple_graph _ j).symm)))

/-- On the circle the pair of the lower fold is that of the upper one, exchanged. -/
theorem lowerBandPair_one (n l : ℕ) (g : Fin 3 → Fin 3) (h₀ : g 1 = 2) (h₁ : g 2 = 1) :
    lowerBandPair n (FoldWeight.one l) = (upperBandPair n (FoldWeight.one l)).gamma g := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_))
  fin_cases j <;>
    simp [lowerBandPair, upperBandPair, bands, StableStrTuple.gamma, ArcFamily.tuple,
      Fin.exists_fin_succ, h₀, h₁, band_outer_graph (w := FoldWeight.one l) fun _ => rfl]

/-- A pair whose second entry is empty is its first entry with an empty one. -/
theorem gamma_left_unit {k : Fin (n + 2) → ℕ} (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 2 k l)
    (h : p.1.2 1 = ∅) (g : Fin 2 → Fin 3) (hg : g 1 = 1) : (p.gamma ![0, 1, 0]).gamma g = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_))
  fin_cases j <;> simp [StableStrTuple.gamma, Fin.exists_fin_succ, hg, h]

/-- A pair whose first entry is empty is its second entry after an empty one. -/
theorem gamma_right_unit {k : Fin (n + 2) → ℕ} (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 2 k l)
    (h : p.1.2 0 = ∅) (g : Fin 2 → Fin 3) (hg : g 1 = 2) : (p.gamma ![0, 0, 1]).gamma g = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_))
  fin_cases j <;> simp [StableStrTuple.gamma, Fin.exists_fin_succ, hg, h]

/-- The fold does not reach the outer side of the lower half. -/
theorem lowerHalf_end : ((lowerHalf n w).reindex (endFace n 0)).1.2 1 = ∅ :=
  ((lowerFold n w).graph_reindex (endFace n 0)).symm.trans (lowerFold_end w)

/-- The fold does not reach the outer side of the upper half. -/
theorem upperHalf_end : ((upperHalf n w).reindex (endFace n 1)).1.2 0 = ∅ := by
  have h := upperFold_end (n := n) w
  rw [ArcFamily.graph_reindex] at h
  simpa only [StableStrTuple.reindex, upperHalf, ArcFamily.tuple, Matrix.cons_val_zero] using h

/-- Two triples with the same middle entry have pairs sharing it. -/
theorem gamma_middle {k : Fin (n + 2) → ℕ} (p q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 3 k l)
    (hI : p.1.1 = q.1.1) (hm : p.1.2 1 = q.1.2 1) (g g' : Fin 3 → Fin 2) (h₀ : g 1 = 1)
    (h₁ : g 2 = 0) (h₀' : g' 1 = 0) (h₁' : g' 2 = 1) :
    (p.gamma ![0, 0, 1, 2]).gamma g = (q.gamma ![0, 1, 2, 0]).gamma g' := by
  refine Subtype.ext (Prod.ext hI (funext fun j => Set.ext fun z => ?_))
  simp [StableStrTuple.gamma, Fin.exists_fin_succ, Fin.fin_one_eq_zero j, hm, h₀, h₁, h₀', h₁']

/-- The two pairs share the band in the middle. -/
theorem lowerBandPair_middle (g g' : Fin 3 → Fin 2) (h₀ : g 1 = 1) (h₁ : g 2 = 0) (h₀' : g' 1 = 0)
    (h₁' : g' 2 = 1) : (lowerBandPair n w).gamma g = (upperBandPair n w).gamma g' := by
  have hI : ∀ (u v x : FoldWeight l) hux, (bands n u v x hux).1.1 = bandIntervals n l :=
    fun _ _ _ _ => rfl
  have hm : ∀ (u v x : FoldWeight l) hux, (bands n u v x hux).1.2 1 = (band n v 1).graph :=
    fun _ _ _ _ => by simp [bands, ArcFamily.tuple]
  rw [lowerBandPair, upperBandPair]
  exact gamma_middle _ _ ((hI _ _ _ _).trans (hI _ _ _ _).symm)
    ((hm _ _ _ _).trans (hm _ _ _ _).symm) g g' h₀ h₁ h₀' h₁'

/-- Any two maps to the point pull intervals back alike. -/
theorem spatial_constant {k : ℕ} (I : IntSimplex k 0) (f g : Fin (l + 1) → Fin 1) :
    I.spatial f = I.spatial g :=
  congrArg (IntSimplex.spatial · I) (Subsingleton.elim f g)

/-- Over the point a pullback changes nothing. -/
theorem spatial_point {k : ℕ} (I : IntSimplex k 0) (f : Fin 1 → Fin 1) : I.spatial f = I :=
  (spatial_constant I f id).trans I.spatial_id

/-- A tuple recoloured from no colours has empty entries. -/
theorem fromZero_empty {k : Fin (n + 2) → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 0 k l)
    (j : Fin 1) {g : Fin 1 → Fin 2} : (p.gamma g).1.2 j = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
  exact β.elim0

/-- The first of the bands of the upper fold. -/
theorem upperBandPair_first (g : Fin 3 → Fin 2) (h₀ : g 1 = 1) (h₁ : g 2 = 0) :
    (upperBandPair n w).gamma g =
      ArcFamily.tuple (fun _ : Fin 1 => band n w 0) (ArcFamily.areDisjoint_of_subsingleton _) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_))
  simp [upperBandPair, bands, StableStrTuple.gamma, ArcFamily.tuple, Fin.exists_fin_succ,
    Fin.fin_one_eq_zero j, h₀, h₁]

/-- The last of the bands of the lower fold. -/
theorem lowerBandPair_last (g : Fin 3 → Fin 2) (h₀ : g 1 = 0) (h₁ : g 2 = 1) :
    (lowerBandPair n w).gamma g =
      ArcFamily.tuple (fun _ : Fin 1 => band n w 2) (ArcFamily.areDisjoint_of_subsingleton _) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_))
  simp [lowerBandPair, bands, StableStrTuple.gamma, ArcFamily.tuple, Fin.exists_fin_succ,
    Fin.fin_one_eq_zero j, h₀, h₁]

end CobordismGeneral.Rotation

end

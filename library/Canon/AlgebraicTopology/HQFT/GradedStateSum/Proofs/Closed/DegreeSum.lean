/-
The normalised state sum of a closed complex on numbers with given degrees of its edges.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexGauge
import Canon.Lemmas.HQFT.StateSum.Closed.Sum
import Canon.Lemmas.HQFT.StateSum.Relative.Moves
import Canon.Lemmas.StateSum.Graded.GhostCone

/-!
# The state sum of given degrees

For a closed oriented complex and degrees of its edges the labels of each edge range over the
representatives of its degree; the sum is divided by the dimension of the neutral component to the
number of vertices.

* `HQFT.StateSum.Reps.degreeSum`: this sum.
* `HQFT.StateSum.Reps.degreeSum_congr`: it depends on the degrees of the edges only.
* `HQFT.StateSum.Reps.degreeSum_stellar`, `HQFT.StateSum.Reps.degreeSum_map`: it is kept by
  stellar subdivision with flat degrees and by renamings.
* `HQFT.StateSum.Reps.degreeSum_map_val`: it does not change when the vertices are read as
  numbers.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {V : Type*} [LinearOrder V]

open Classical in
/-- The weight of a label on an edge of degree `h u v`: the dimension if it has this degree. -/
def Reps.degreeWeight (h : V → V → G) (u v : V) (j : R.Label) : k :=
  if j.1 = h u v then R.weight j else 0

/-- The normalised state sum of the complex `K`, oriented by `P`, with degrees `h`. -/
def Reps.degreeSum (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (h : V → V → G) : k :=
  (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ K.vertices.ncard *
    _root_.StateSum.positionalSum R.gp R.gn ∅ (R.degreeWeight h) (fun _ _ _ _ => 1) K P

/-- The sum depends only on the degrees of the edges. -/
theorem Reps.degreeSum_congr {K : PreAbstractSimplicialComplex V} (P : Set (Fin 4 → V))
    {h h' : V → V → G} (hh : ∀ u v, u < v → {u, v} ∈ K.faces → h u v = h' u v) :
    R.degreeSum K P h = R.degreeSum K P h' := by
  unfold Reps.degreeSum
  refine congrArg (_ * ·) (_root_.StateSum.positionalSum_congr_weights fun e => ?_)
  funext j
  rw [Reps.degreeWeight, Reps.degreeWeight, hh _ _ e.2.1 e.2.2]

/-- The vertices read as numbers give the same sum. -/
theorem Reps.degreeSum_map_val (j₀ : R.Label) {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (P : Set (Fin 4 → Fin n)) (h : ℕ → ℕ → G) :
    R.degreeSum (K.map Fin.val) ((fun p => Fin.val ∘ p) '' P) h =
      R.degreeSum K P fun u v => h u v := by
  have hv : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  have hf : IsOrdEmbedding Fin.val K (K.map Fin.val) :=
    ⟨hv, fun _ _ h _ => h, fun s hs => ⟨s, hs, rfl⟩⟩
  unfold Reps.degreeSum
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [_root_.PreAbstractSimplicialComplex.vertices_map, Set.ncard_image_of_injective _ hv]
  refine _root_.StateSum.positionalSum_eq_of_isOrdEmbedding hf
    ((Set.toFinite K.faces).image _) (fun _ => Iff.rfl) (fun σ => ?_) (fun e => rfl) (fun t => rfl)
    (fun σ hσ => ?_) j₀ (fun e he => ?_) 0 fun t ht => ?_
  · exact hv.comp_left.mem_set_image
  · obtain ⟨s, hs, hs'⟩ := mem_faces_map.1 σ.2.2.2.2
    exact absurd (hf.exists_push_tetrahedron σ hs hs') hσ
  · obtain ⟨s, hs, hs'⟩ := mem_faces_map.1 e.2.2
    exact absurd (hf.exists_push_edge e hs hs') he
  · obtain ⟨s, hs, hs'⟩ := mem_faces_map.1 t.2.2.2
    exact absurd (hf.exists_push_triangle t hs hs') ht

section Moves

variable {K : PreAbstractSimplicialComplex ℕ} {P : Set (Fin 4 → ℕ)}

/-- A point outside the vertices is in no face, and its deletion changes nothing. -/
theorem exists_deletion_eq_self (hfin : K.faces.Finite) (a : ℕ) :
    ∃ q : ℕ, q ≠ a ∧ q ∉ K.vertices ∧ (∀ s ∈ K.faces, q ∉ s) ∧ K.deletion q = K := by
  obtain ⟨q, hq⟩ := ((finite_vertices hfin).insert a).exists_notMem
  rw [Set.mem_insert_iff, not_or] at hq
  have hs : ∀ s ∈ K.faces, q ∉ s := fun s hs h => hq.2 (subset_vertices_of_mem hs h)
  exact ⟨q, hq.1, hq.2, hs,
    PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h, hs s h⟩⟩)⟩

/-- Stellar subdivision with degrees that multiply at the new vertex keeps the sum. -/
theorem Reps.degreeSum_stellar (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) {e : Finset ℕ} (he : e ∈ K.faces) (h2 : 2 ≤ e.card) {a : ℕ}
    (ha : a ∉ K.vertices) (H : ℕ → ℕ → G)
    (hflat : ∀ T ∈ K.faces, T.card = 4 → e ⊆ T →
      _root_.StateSum.IsFlatOn H (insert a T : Finset ℕ)) :
    R.degreeSum (K.stellarSubdivisionB e a) (stellarOrientation P e a) H =
      R.degreeSum K P H := by
  classical
  obtain ⟨q, hqa, -, hq, hKq⟩ := exists_deletion_eq_self hK.1 a
  have hLq : (K.stellarSubdivisionB e a).deletion q = K.stellarSubdivisionB e a := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩)
    rcases h with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact hq s h
    · exact fun hqs => hq _ h (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hqa, hqs⟩))
  have hqe : insert q e ∉ K.faces := fun h => hq _ h (Finset.mem_insert_self q e)
  have key := R.normalized_positionalSum_stellar (de := R.degreeWeight H)
    (wt := fun _ _ _ _ => 1) hγ hD hK hP he h2 hqe ha hqa.symm
    (fun x y j _ hj => by
      rw [Reps.degreeWeight] at hj
      by_contra hne
      exact hj (if_neg hne))
    (fun _ _ _ _ _ _ => rfl)
    (fun T hT h4 hsub b hb c hc d hd => hflat T hT h4 hsub b hb c hc d hd)
    fun _ _ _ _ x _ y _ _ j => by rw [Reps.degreeWeight]
  rwa [hKq, hLq] at key

/-- A renaming that carries the degrees along keeps the sum. -/
theorem Reps.degreeSum_map (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) {f : ℕ → ℕ}
    (hf : Set.InjOn f K.vertices) {H H' : ℕ → ℕ → G}
    (hH : ∀ x y, {x, y} ∈ K.faces → H' (f x) (f y) = H x y)
    (hinv : ∀ x y, {x, y} ∈ K.faces → H y x = (H x y)⁻¹) :
    R.degreeSum (K.map f) ((f ∘ ·) '' P) H' = R.degreeSum K P H := by
  classical
  obtain ⟨q, -, hqV, hq, hKq⟩ := exists_deletion_eq_self hK.1 0
  obtain ⟨q', -, hqV', hq', hLq⟩ := exists_deletion_eq_self (hK.map_of_injOn hf).1 0
  let f' : ℕ → ℕ := Function.update f q q'
  have hf' : ∀ x ∈ K.vertices, f' x = f x := fun x hx =>
    Function.update_of_ne (by rintro rfl; exact hqV hx) _ _
  have hfq : f' q = q' := Function.update_self ..
  have hmap : K.map f' = K.map f :=
    PreAbstractSimplicialComplex.ext (Set.image_congr fun s hs => Finset.image_congr fun x hx =>
      hf' x (subset_vertices_of_mem hs hx))
  have himg : (f' ∘ ·) '' P = (f ∘ ·) '' P := Set.image_congr fun v hv => funext fun i =>
    hf' _ (subset_vertices_of_mem (hP.1 v hv).2 (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  have hmem : ∀ {x y : ℕ}, {x, y} ∈ (K.deletion q).faces → x ∈ K.vertices ∧ y ∈ K.vertices :=
    fun h => ⟨subset_vertices_of_mem h.1 (by simp), subset_vertices_of_mem h.1 (by simp)⟩
  have hne : ∀ {s : Finset ℕ}, q ∈ s → s ∉ K.faces := fun h hs => hq _ hs h
  have hinj : Set.InjOn f' (insert q K.vertices) := by
    rw [Set.injOn_insert hqV, hfq]
    refine ⟨hf.congr fun x hx => (hf' x hx).symm, ?_⟩
    rintro ⟨x, hx, hxq⟩
    rw [hf' x hx] at hxq
    exact hqV' (by rw [vertices_map]; exact ⟨x, hx, hxq⟩)
  have key := R.positionalSum_map_deletion (de := R.degreeWeight H)
    (de' := R.degreeWeight H') (wt := fun _ _ _ _ => 1) (wt' := fun _ _ _ _ => 1) hD hK hP hinj
    (fun x y _ _ _ h => absurd h (hne (by simp)))
    (H' := H') (fun x y h => by rw [hf' x (hmem h).1, hf' y (hmem h).2]; exact hH x y h.1)
    (fun x y h => hinv x y h.1)
    (fun x y j _ _ hj => by
      rw [Reps.degreeWeight] at hj
      by_contra hne
      exact hj (if_neg hne))
    (fun x y _ h _ _ => absurd h (hne (by simp)))
    (fun x y _ _ _ j => by rw [Reps.degreeWeight])
    (fun x y _ _ _ j => by rw [Reps.degreeWeight])
    (fun x y z _ _ _ _ _ h => absurd h (hne (by simp)))
    (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => rfl
  rw [hKq, hfq, hmap, himg, hLq] at key
  unfold Reps.degreeSum
  rw [key, vertices_map, hf.ncard_image]

end Moves

end HQFT.StateSum

end

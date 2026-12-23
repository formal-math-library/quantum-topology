import Canon.HigherFusion.Ribbon.Tube
import Canon.Tangle.Higher.Point

/-!
# Tests of cells and tubes

The cell of one point is the generating cell of the tangles: one gap square `(-1, 1)²` and the
line `(-3, -1)`.  Its identity tube is the straight strand with the square as neighbourhood.  A
mirror image of it is no tube, since it reverses the orientation that the curves and their normal
planes induce; a map at a constant height off the intervals is none either; and composition is
taking preimages.
-/

namespace HigherFusion.Tube.Sanity

open scoped Matrix

open CategoryTheory HigherBord

/-- The intervals of a cell leave open gaps: an interval never reaches the next one, so cells with
overlapping intervals are excluded. -/
theorem lt_of_separated (J : Cell) (i : Fin 3) (j : Fin (J.len i)) (s : ExtSimplex J.dim) :
    (J.I i).b j.castSucc s < (J.I i).a j.succ s :=
  J.separated i Fin.castSucc_lt_succ s

/-- The cell with one gap in the first two directions and one interval in the last. -/
noncomputable def onePoint : Cell :=
  Cell.standard ![1, 1, 0]

/-- The cell with one interval in every direction. -/
noncomputable def noGap : Cell :=
  Cell.standard ![0, 0, 0]

/-- The centre line of the gap square at height `-2`. -/
noncomputable def centre : SpacePoint onePoint.dim :=
  (![0, 0, -2], ExtSimplex.vertex 0)

/-- The centre line lies in the strand region, between the intervals `[-3, -1]` and `[1, 3]`. -/
theorem centre_mem : centre ∈ onePoint.tubeSpace := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · change 4 * (((0 : Fin (onePoint.len i + 1)) : ℕ) : ℝ) - 3 < centre.1 i ∧
      centre.1 i < 4 * (((Fin.last (onePoint.len i) : Fin _) : ℕ) : ℝ) - 1
    rw [Fin.val_zero, Fin.val_last, show onePoint.len = ![1, 1, 0] from rfl]
    fin_cases i <;> norm_num [centre]
  · rintro ⟨j, hj⟩
    exact HigherTangle.not_zero_mem_standardIntervals j (ExtSimplex.vertex 0) hj
  · rintro ⟨j, hj⟩
    exact HigherTangle.not_zero_mem_standardIntervals j (ExtSimplex.vertex 0) hj

/-- A single interval in a delooping direction leaves no room for strands. -/
theorem tubeSpace_noGap : noGap.tubeSpace = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.2.1 ⟨0, ?_, ?_⟩
  · exact (hx.1 0).1.le
  · exact (hx.1 0).2.le

/-- The straight strand is a tube with the whole gap square as its neighbourhood and the identity
as its map. -/
theorem straightStrand : centre ∈ (𝟙 onePoint : TubeMap onePoint onePoint).U ∧
    (𝟙 onePoint : TubeMap onePoint onePoint).ψ centre = centre.1 := by
  constructor
  · change centre ∈ (TubeMap.id onePoint).U
    rw [TubeMap.id_U]
    exact centre_mem
  · exact TubeMap.id_ψ onePoint centre_mem

/-- Composition takes the preimage of the second tube and composes the maps there. -/
theorem comp_eq_preimage {J K N : Cell} (f : J ⟶ K) (g : K ⟶ N) (x : SpacePoint J.dim) :
    (x ∈ (f ≫ g).U ↔ x ∈ f.U ∧ (f.ψ x, ExtSimplex.map f.param x.2) ∈ g.U) ∧
      (x ∈ (f ≫ g).U → (f ≫ g).ψ x = g.ψ (f.ψ x, ExtSimplex.map f.param x.2)) :=
  ⟨Iff.rfl, fun h => TubeMap.compMap_of_mem f g h⟩

/-- No tube maps the square by a reflection at the centre: `(y, x, z)` reverses the induced
orientation. -/
theorem not_isTubeMap_of_reflection (U : Set (SpacePoint onePoint.dim))
    (ψ : SpacePoint onePoint.dim → Fin 3 → ℝ) (hx : centre ∈ U)
    (hψ : spaceJacobian ψ centre = !![0, 1, 0; 1, 0, 0; 0, 0, 1]) :
    ¬ IsTubeMap onePoint onePoint OrderHom.id U ψ := by
  intro h
  obtain ⟨-, -, -, -, -, -, hdet, -⟩ := h
  have := hdet centre hx
  rw [hψ, Matrix.det_fin_three] at this
  simp at this
  linarith

/-- The height may rest only over an interval of the target. -/
theorem not_isTubeMap_of_rest_off_interval {J K : Cell}
    (param : Fin (J.dim + 1) →o Fin (K.dim + 1)) (U : Set (SpacePoint J.dim))
    (ψ : SpacePoint J.dim → Fin 3 → ℝ) {x : SpacePoint J.dim} (hx : x ∈ U)
    (h0 : (spaceJacobian ψ x).det = 0)
    (hK : ¬ K.InSlab 2 (ψ x, ExtSimplex.map param x.2)) : ¬ IsTubeMap J K param U ψ := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, hs, -⟩ := h
  exact hK (hs x hx h0).1

/-- A tube into a cell with no gap is empty, as only empty tangles lie over such a cell. -/
theorem eq_empty_of_noGap {J : Cell} (f : J ⟶ noGap) : f.U = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx => by
    simpa [tubeSpace_noGap] using f.mapsTo x hx

end HigherFusion.Tube.Sanity

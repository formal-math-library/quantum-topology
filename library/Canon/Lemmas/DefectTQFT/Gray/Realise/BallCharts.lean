/-
Bordisms pictured along frames are balls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallFrames
import Canon.Lemmas.DefectTQFT.Gray.Engine.BallSeat

/-!
# Bordisms pictured along frames are balls

A bordism pictured in the box of a ball with its outgoing end where a frame of the ball puts the
sphere, and its incoming spheres around the holes, is a ball in the sense of presentations.

## Main results

* `DefectTQFT.isBall_of_isPictured`, `DefectTQFT.isBallWithHoles_of_isPictured`.
* `DefectTQFT.isStraighteningBall_of_isPictured`.
-/

noncomputable section

open Set

namespace DefectTQFT

open StratifiedComplex

universe u

variable {D : DefectData.{u} 3} {M N S T : DefectObj D} {μ ν ν₀ : (Fin 3 → ℝ) → Mark D.Label}
  {size : Fin 3 → ℝ} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {δ : ℝ}
  {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A point of the outgoing end of a pictured bordism sits at its place, and only there. -/
theorem sitsAt_outMap_iff {W : DefectBordism M N} {X : Set (Fin 3 → ℝ)}
    {n₀ : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : W.complex.PictureIso X μ n₀)
    {σ : N.complex.Space → Fin 3 → ℝ}
    (hσ : ∀ x (y : W.complex.Space), y.1 = markPoint W.outMap N.complex.vertexFinset x.1 →
      (φ.toHomeomorph y).1 = σ x) (x : N.complex.Space) (r : Fin 3 → ℝ) :
    φ.SitsAt W.outMap x r ↔ r = σ x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hσ x y (hy.trans (markPoint_support _ _ _))
  · rintro rfl
    obtain ⟨y, hy⟩ := (Prebordism.isDecorated_toPrebordism W).toHasEnds.exists_outPoint x
    exact ⟨y, hy.trans (markPoint_support _ _ _).symm, hσ x y hy⟩

/-- A frame carries the boundary of the cube onto that of the box. -/
theorem IsCollarFrame.exists_boundary (hF : IsCollarFrame ν₀ size μ F δ ν) {r : Fin 3 → ℝ}
    (hr : ∀ i, r i ∈ Icc 0 (size i)) (hb : ∃ i, r i = 0 ∨ r i = size i) :
    ∃ q ∈ cubeBoundary, F q = r := by
  obtain ⟨q, hq, rfl⟩ : r ∈ F '' Icc 0 1 :=
    hF.image_cube ▸ ⟨fun i => (hr i).1, fun i => (hr i).2⟩
  refine ⟨q, ⟨fun i => ⟨hq.1 i, hq.2 i⟩, ?_⟩, rfl⟩
  by_contra hn
  have hint : F q ∈ interior (Icc (0 : Fin 3 → ℝ) size) := by
    rw [← hF.image_cube, ← F.image_interior]
    refine mem_image_of_mem F ?_
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    intro i _
    simp only [not_exists, not_or] at hn
    simp only [interior_Icc]
    exact ⟨(hq.1 i).lt_of_ne' (hn i).1, (hq.2 i).lt_of_ne (hn i).2⟩
  rw [← pi_univ_Icc, interior_pi_set finite_univ] at hint
  obtain ⟨i, hi⟩ := hb
  have h := hint i trivial
  simp only [interior_Icc] at h
  rcases hi with hi | hi
  exacts [h.1.ne' hi, h.2.ne hi]

/-- A frame as a homeomorphism of the boundary of the cube with that of the box. -/
def IsCollarFrame.boundary (hF : IsCollarFrame ν₀ size μ F δ ν) :
    cubeBoundary ≃ₜ boxBoundary size :=
  F.subtype fun q => by
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have h : F q ∈ Icc 0 size := hF.image_cube ▸
        mem_image_of_mem F ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩
      exact ⟨fun i => ⟨h.1 i, h.2 i⟩,
        hq.2.imp fun i => Or.imp (hF.face q hq i).1 (hF.face q hq i).2⟩
    · obtain ⟨q', hq', h⟩ := hF.exists_boundary hq.1 hq.2
      rwa [← F.injective h]

/-- With the outgoing end where a frame puts the sphere, the end is the boundary of the box after the
rescaling by the frame. -/
theorem isRescaledBoundary_of_isCollarFrame (hF : IsCollarFrame ν₀ size μ F δ ν)
    {W : DefectBordism M N} {X : Set (Fin 3 → ℝ)} {n₀ : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (φ : W.complex.PictureIso X μ n₀) (ψ : N.complex.PictureIso cubeBoundary ν₀ n)
    (hσ : ∀ x (y : W.complex.Space), y.1 = markPoint W.outMap N.complex.vertexFinset x.1 →
      (φ.toHomeomorph y).1 = F (ψ.toHomeomorph x).1) {K : (Fin 3 → ℝ) → Prop}
    (hK : ∀ q ∈ cubeBoundary, ∀ q' ∈ cubeBoundary, K q → (∀ j, j ≠ 0 → q' j = q j) →
      ∀ j, j ≠ 0 → F q' j = F q j) : φ.IsRescaledBoundary ψ W.outMap size K :=
  ⟨hF.boundary, fun q => hF.face q.1 q.2, fun q q' hq hl j hj => hK _ q.2 _ q'.2 hq hl j hj,
    fun x => (sitsAt_outMap_iff φ hσ x _).2 rfl⟩

/-- With the outgoing end where a frame puts the sphere, the end is the outer boundary. -/
theorem isOuterBoundary_of_isBallFrame (hF : IsBallFrame ν₀ size μ F δ ν) {W : DefectBordism M N}
    {holes : List (Fin 3 → ℝ)} {n₀ : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (φ : W.complex.PictureIso (boxWithHoles size holes) μ n₀) (ψ : N.complex.PictureIso cubeBoundary ν₀ n)
    (hσ : ∀ x (y : W.complex.Space), y.1 = markPoint W.outMap N.complex.vertexFinset x.1 →
      (φ.toHomeomorph y).1 = F (ψ.toHomeomorph x).1) :
    φ.IsOuterBoundary ψ W.outMap size := by
  refine isRescaledBoundary_of_isCollarFrame hF.toIsCollarFrame φ ψ hσ
    fun q hq q' hq' ⟨i, hi, hqi⟩ hj => ?_
  have hmem : ∀ {z : Fin 3 → ℝ} {c : Bool}, z ∈ cubeBoundary → z i = (if c then 1 else 0) →
      z ∈ cubeFacet (i, c) := fun hz h => ⟨⟨fun l => (hz.1 l).1, fun l => (hz.1 l).2⟩, h⟩
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
  obtain ⟨c, hc⟩ : ∃ c : Bool, q i.succ = (if c then 1 else 0) := by
    rcases hqi with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  exact hF.lines (i, c) _ (hmem hq hc) _ (hmem hq' ((hj _ hi0).trans hc)) hj

/-- A bordism pictured in the box with its end along a frame is a ball. -/
theorem isBall_of_isPictured (hF : IsBallFrame ν₀ size μ F δ ν)
    {W : DefectBordism (DefectObj.empty D) N} (ψ : N.complex.PictureIso cubeBoundary ν₀ n)
    (htame : IsTame (boxWithHoles size []) μ (fun _ => []) 0)
    {ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ}
    (h : W.toPrebordism.IsPictured (boxWithHoles size []) μ ρ fun x =>
      F (ψ.toHomeomorph x).1) : W.IsBall μ size ψ := by
  obtain ⟨C, -, ho⟩ := h
  obtain ⟨φ, hφ⟩ := C.exists_chart htame
  exact ⟨φ, isOuterBoundary_of_isBallFrame hF φ ψ fun x y hy => by
    rw [hφ]; exact ho x y hy⟩

/-- A bordism pictured in the box less two inner cubes, with its end along a frame and the two
spheres around the holes, is a ball with holes. -/
theorem isBallWithHoles_of_isPictured {νS νT : (Fin 3 → ℝ) → Mark D.Label}
    {nS nT : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (hF : IsBallFrame ν₀ size μ F δ ν)
    {W : DefectBordism (S.tensor T) N} (ψ : N.complex.PictureIso cubeBoundary ν₀ n)
    (ψS : S.complex.PictureIso cubeBoundary νS nS) (o : Fin 3 → ℝ)
    (ψT : T.complex.PictureIso cubeBoundary νT nT) (o' : Fin 3 → ℝ)
    (htame : IsTame (boxWithHoles size [o, o']) μ (fun _ => []) 0)
    (h : W.toPrebordism.IsPictured (boxWithHoles size [o, o']) μ
      (tensorPlace (fun x => holePlace o (ψS.toHomeomorph x).1)
        fun x => holePlace o' (ψT.toHomeomorph x).1)
      fun x => F (ψ.toHomeomorph x).1) :
    W.IsBallWithHoles μ size ψ ψS o ψT o' := by
  obtain ⟨C, hin, ho⟩ := h
  obtain ⟨φ, hφ⟩ := C.exists_chart htame
  -- a point of a summand is a point of the union
  have key : ∀ (A : DefectObj D) (g : ℕ → ℕ), Function.Injective g →
      (∀ s ∈ A.complex.faces, s.image g ∈ (S.tensor T).complex.faces) → ∀ x : A.complex.Space,
      ∃ (z : (S.tensor T).complex.Space) (y : W.complex.Space),
        z.1 = markPoint g A.complex.vertexFinset x.1 ∧
        y.1 = markPoint W.inMap (S.tensor T).complex.vertexFinset z.1 ∧
        y.1 = markPoint (fun v => W.inMap (g v)) (A.complex.support x.1) x.1 := by
    intro A g hg hfaces x
    have hz := markPoint_mem_points (hfaces _ x.2.2.2.1) hg.injOn x.2.1
      (sum_eq_one A.complex x (Finset.filter_subset _ _) subset_rfl)
    rw [markPoint_support] at hz
    obtain ⟨y, hy⟩ :=
      (Prebordism.isDecorated_toPrebordism W).toHasEnds.exists_inPoint ⟨_, hz⟩
    refine ⟨⟨_, hz⟩, y, rfl, hy, ?_⟩
    rw [markPoint_support]
    refine hy.trans (markPoint_markPoint fun v hv _ => ?_)
    exact mem_vertexFinset.2 (mem_vertices_of_mem (hfaces _ (mem_vertexFinset.1 hv))
      (Finset.mem_image_of_mem g (Finset.mem_singleton_self v)))
  have hunion := faces_union (S.complex.map (2 * ·)) (T.complex.map (2 * · + 1))
  refine ⟨φ, isOuterBoundary_of_isBallFrame hF φ ψ fun x y hy => by rw [hφ]; exact ho x y hy,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, y, hz, hy, hy'⟩ := key S (2 * ·) (fun a b e => by simpa using e) (fun s hs =>
      (Set.ext_iff.1 hunion _).2 (.inl ((mem_faces_map (injOn_two_mul _)).2 ⟨s, hs, rfl⟩))) x
    refine ⟨y, hy', ?_⟩
    rw [hφ]
    exact (hin z y hy).trans (tensorPlace_left x z hz)
  · obtain ⟨z, y, hz, hy, hy'⟩ := key T (2 * · + 1) (fun a b e => by simpa using e) (fun s hs =>
      (Set.ext_iff.1 hunion _).2 (.inr ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨s, hs, rfl⟩)))
      x
    refine ⟨y, hy', ?_⟩
    rw [hφ]
    exact (hin z y hy).trans (tensorPlace_right x z hz)

/-- A bordism pictured in the cube with its end along a frame that fixes the top and the faces of
the middle coordinate is a straightening ball. -/
theorem isStraighteningBall_of_isPictured (hF : IsCollarFrame ν₀ ![1, 1, 1] μ F δ ν)
    (hfix : ∀ q ∈ cubeBoundary, OnTopOrEnds q → F q = q)
    {W : DefectBordism (DefectObj.empty D) N} (ψ : N.complex.PictureIso cubeBoundary ν₀ n)
    (htame : IsTame (boxWithHoles ![1, 1, 1] []) μ (fun _ => []) 0)
    {ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ}
    (h : W.toPrebordism.IsPictured (boxWithHoles ![1, 1, 1] []) μ ρ fun x =>
      F (ψ.toHomeomorph x).1) :
    ∃ φ : W.complex.PictureIso (boxWithHoles ![1, 1, 1] []) μ (fun _ => []),
      φ.IsStraighteningBoundary ψ W.outMap := by
  obtain ⟨C, -, ho⟩ := h
  obtain ⟨φ, hφ⟩ := C.exists_chart htame
  refine ⟨φ, isRescaledBoundary_of_isCollarFrame hF φ ψ
    (fun x y hy => by rw [hφ]; exact ho x y hy) fun q hq q' hq' h hj => ?_⟩
  rwa [hfix q hq h, hfix q' hq' (by rwa [OnTopOrEnds, hj 1 (by decide), hj 2 (by decide)])]

end DefectTQFT

end

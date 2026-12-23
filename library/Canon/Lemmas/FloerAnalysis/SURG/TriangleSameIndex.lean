/-
In a window the thin families are met on the circles over the coarse circle of the window.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleThin

/-!
# The circle of a crossing in a window

The thin circle over a core stays in that tunnel and the two over the axes stay in the cross.
Outside the tunnel or cross of its crossing a window is a compact set off the coarse picture,
which thin families miss.  So in the window of a crossing with a coarse circle the thin families
are met only on their circles with the index of that circle.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_same_index`: small `ε` sort the crossings.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery

/-- A map that is a local diffeomorphism on an open set has open image there. -/
theorem isOpen_image_of_isLocalDiffeomorphAt {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {f : ℝ × ℝ → S} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f x) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hΦ, hE⟩ := h x hx
  refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hU) inter_subset_left).mem_nhds ⟨x, ⟨hΦ, hx⟩, (hE hΦ).symm⟩) ?_
  rintro _ ⟨y, ⟨hys, hyU⟩, rfl⟩
  exact ⟨y, hyU, hE hys⟩

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The tunnel with the index of a circle, the cross for the last index. -/
def piece : Fin (t + 1) → Set S :=
  Fin.snoc (α := fun _ => Set S) (fun i => F.band i '' {p | |p.2| < 1})
    (F.torus '' cross F.radius)

/-- The pieces are open. -/
theorem isOpen_piece (j : Fin (t + 1)) : IsOpen (F.piece j) := by
  induction j using Fin.lastCases with
  | last =>
    simp only [piece, Fin.snoc_last]
    refine isOpen_image_of_isLocalDiffeomorphAt ?_ F.torus_isLocalDiffeomorphAt
    rw [show cross F.radius = (⋃ m : ℤ, {x : ℝ × ℝ | |x.1 - m| < F.radius}) ∪
      ⋃ m : ℤ, {x : ℝ × ℝ | |x.2 - m| < F.radius} from Set.ext fun x => by simp [mem_cross]]
    exact (isOpen_iUnion fun m =>
      isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).union
      (isOpen_iUnion fun m => isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  | cast i =>
    simp only [piece, Fin.snoc_castSucc]
    exact isOpen_image_of_isLocalDiffeomorphAt (isOpen_lt continuous_snd.abs continuous_const)
      fun p hp => (F.isBand i).isLocalDiffeomorphAt p hp

/-- The pieces are disjoint. -/
theorem eq_of_mem_piece {j j' : Fin (t + 1)} {x : S} (h : x ∈ F.piece j) (h' : x ∈ F.piece j') :
    j = j' := by
  induction j using Fin.lastCases with
  | last =>
    induction j' using Fin.lastCases with
    | last => rfl
    | cast i =>
      simp only [piece, Fin.snoc_last, Fin.snoc_castSucc] at h h'
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨p, hp, he⟩ := h'
      exact absurd he (F.band_ne_torus i p hp y hy)
  | cast i =>
    induction j' using Fin.lastCases with
    | last =>
      simp only [piece, Fin.snoc_last, Fin.snoc_castSucc] at h h'
      obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨y, hy, he⟩ := h'
      exact absurd he.symm (F.band_ne_torus i p hp y hy)
    | cast i' =>
      simp only [piece, Fin.snoc_castSucc] at h h'
      obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨p', hp', he⟩ := h'
      rw [F.band_disjoint i' i p' p hp' hp he]

/-- Each circle of the four upper systems lies in the piece of its index. -/
theorem range_subset_piece {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius)
    (j : Fin (t + 1)) :
    range (F.meridianSystem j) ⊆ F.piece j ∧ range (F.coreLongitude j) ⊆ F.piece j ∧
      range (F.middleSystem hε (hε'.le.trans (by norm_num)) j) ⊆ F.piece j ∧
      range (F.longitudeSystem ε j) ⊆ F.piece j := by
  induction j using Fin.lastCases with
  | last =>
    simp only [piece, meridianSystem, coreLongitude, middleSystem, longitudeSystem, Fin.snoc_last]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, F.meridian_mem_cross _, rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, F.longitude_mem_cross _, rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, diagonalHeight_mem_cross _ _ hε _ (by norm_num) (by norm_num) hr _, rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, F.longitude_mem_cross _, rfl⟩
  | cast i =>
    simp only [piece, meridianSystem, coreLongitude, middleSystem, longitudeSystem,
      Fin.snoc_castSucc]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro _ ⟨u, rfl⟩ <;> refine ⟨(_, _), ?_, rfl⟩
    · simp
    · simp
    · exact abs_middleGraph_lt hε (by linarith) _
    · exact abs_longitudeGraph_lt hε hε' _

variable [RiemannSurface S] [CompactSpace S] {F} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [CompactSpace S] in
/-- **Small `ε` sort the crossings.**  In the window of a crossing with a coarse circle a lower
circle meets the thin families only on the circles with the index of that circle. -/
theorem exists_same_index (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem, ∀ θ ∈ Icc (lo p) (hi p), ∀ j,
        p ∈ range (F.meridianSystem j) ∪ range (F.coreLongitude j) →
        (F.lower (circ p) (Circle.exp θ) ∈ circleSet (F.middleSystem hε hε') →
          F.lower (circ p) (Circle.exp θ) ∈ range (F.middleSystem hε hε' j)) ∧
        (F.lower (circ p) (Circle.exp θ) ∈ circleSet (F.longitudeSystem ε) →
          F.lower (circ p) (Circle.exp θ) ∈ range (F.longitudeSystem ε j)) := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  set Z := circleSet F.lower ∩ circleSet F.coarseSystem with hZ
  have hfin : Z.Finite := by
    rw [hZ, circleSet_coarseSystem, inter_union_distrib_left]
    exact (finite_curves_inter ha F.isCurveFamily_meridianSystem F.crosses_lower_axes.1).union
      (finite_curves_inter ha F.isCurveFamily_coreLongitude F.crosses_lower_axes.2)
  set C : Set S := ⋃ p ∈ Z, ⋃ j ∈ {j | p ∈ F.piece j},
    (fun θ => F.lower (circ p) (Circle.exp θ)) '' Icc (lo p) (hi p) \ F.piece j with hCdef
  have hC : IsCompact C := hfin.isCompact_biUnion fun p _ =>
    (Set.toFinite _).isCompact_biUnion fun j _ =>
      (isCompact_Icc.image (ha.contMDiff _).continuous).diff (F.isOpen_piece j)
  have hCA : Disjoint C (circleSet F.coarseSystem) := by
    refine disjoint_left.2 fun x hx hA => ?_
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨j, hj, ⟨θ, hθ, rfl⟩, hxj⟩ := mem_iUnion₂.1 hx
    obtain ⟨-, θ₀, hθ₀, h₀⟩ := hfar.window p hp
    obtain rfl := window_only hfar hp (Ioo_subset_Icc_self hθ₀) h₀ hθ hA
    exact hxj (show F.lower (circ p) (Circle.exp θ) ∈ F.piece j from h₀.symm ▸ hj)
  obtain ⟨δ, hδ, hδr, hδ1, hdisj⟩ := F.exists_disjoint_thin hC hCA
  refine ⟨δ / 2, half_pos hδ, fun ε hε hε' hlt p hp θ hθ j hj => ?_⟩
  have hε2 : ε < 1 / 2 := by linarith
  have hr : ε ≤ F.radius := by linarith
  have hpj : p ∈ F.piece j := hj.elim (fun h => (F.range_subset_piece hε hε2 hr j).1 h)
    fun h => (F.range_subset_piece hε hε2 hr j).2.1 h
  set x := F.lower (circ p) (Circle.exp θ) with hx
  have hthin : x ∈ circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε) →
      x ∈ F.piece j := fun h => by
    by_contra hn
    refine disjoint_left.1 hdisj
      (mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨j, hpj, ⟨θ, hθ, rfl⟩, hn⟩⟩) ?_
    have hmono : (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) ⊆
        (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ :=
      union_subset_union (iUnion_mono fun i => image_mono fun q (hq : |q.2| ≤ 2 * ε) =>
        show |q.2| ≤ δ by linarith) (image_mono fun y hy => mem_cross.2 <| (mem_cross.1 hy).imp
          (fun ⟨m, h⟩ => ⟨m, h.trans (by linarith)⟩) fun ⟨m, h⟩ => ⟨m, h.trans (by linarith)⟩)
    exact hmono (h.elim (fun h => F.middleSystem_subset hε hε' h)
      fun h => F.longitudeSystem_subset hε h)
  constructor <;> intro h
  · obtain ⟨j', hj'⟩ := mem_iUnion.1 h
    rwa [F.eq_of_mem_piece (hthin (Or.inl h)) ((F.range_subset_piece hε hε2 hr j').2.2.1 hj')]
  · obtain ⟨j', hj'⟩ := mem_iUnion.1 h
    rwa [F.eq_of_mem_piece (hthin (Or.inr h)) ((F.range_subset_piece hε hε2 hr j').2.2.2 hj')]

end TriangleFrame

end FloerAnalysis.Surgery

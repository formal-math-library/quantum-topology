/-
Cells with different faces do not interleave in a face.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Sections

/-!
# Cells in a face

Two cells on sides of one ball with different sets of faces have, besides a face that they share,
two different further faces.  Through these and the sections of the cells the ends of each in the
shared face are joined by disjoint connected sets off the face, so on the sphere of the ball the
ends of the one do not separate those of the other on the rim of the face.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_sphere_of_face`: the sphere round a face.
* `SkeinStructure.Guts.DiscSystem.exists_other_faces`: different further faces.
* `SkeinStructure.Guts.DiscSystem.false_of_interleaved_cells`: no interleaving.
-/

open Set Metric Topology

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A point of a side in a face is on an edge of that face. -/
theorem exists_edge_of_side_mem {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1} {F : Set X}
    {i' : Fin m} {b' : Bool} {f : Fin (D.sides i')} (hF : D.edgeFace i' b' f = F)
    (hz : D.side i b z ∈ F) (hk : D.sides i ≠ 0) :
    ∃ j, z ∈ D.edgeArc i j ∧ D.edgeFace i b j = F := by
  subst hF
  have hP := connectedComponentIn_subset _ _ hz
  obtain ⟨j, hj, -, hface⟩ := exists_face_side_eq_edgeFace ((D.slab_mem_iff i _).1 hP.1) hk
  exact ⟨j, hj, (hface b).symm.trans (connectedComponentIn_eq hz).symm⟩

/-- **The sphere round a face.**  It holds the face, the sides at the face and their faces, and
the face is a closed disc of it. -/
theorem exists_sphere_of_face (hX : IsPared P) {i : Fin m} {b : Bool} {f : Fin (D.sides i)}
    {φ : ℂ → X} (hφ : ContinuousOn φ (closedBall 0 1)) (hφi : InjOn φ (closedBall 0 1))
    (himg : φ '' closedBall 0 1 = D.edgeFace i b f) :
    ∃ (ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X)
      (e : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsEmbedding ι ∧ Continuous e ∧ Function.Injective e ∧ (∀ z, ι (e z) = φ z) ∧
      ∀ (w : Fin m × Bool) (j : Fin (D.sides w.1)), D.edgeFace w.1 w.2 j = D.edgeFace i b f →
        range (D.side w.1 w.2) ⊆ range ι ∧ ∀ j', D.edgeFace w.1 w.2 j' ⊆ range ι := by
  have := hX.t2Space
  obtain ⟨ι, e₀, hι, -, -, hside, hS⟩ := exists_sphere_of_side (D := D) hX i b
  have hF : D.edgeFace i b f ⊆ range ι :=
    (hS _ isPreconnected_connectedComponentIn (fun x hx => Or.inl (connectedComponentIn_subset _ _ hx))
      ⟨_, side_mem_edgeFace i b f⟩).1
  choose e he using fun z : closedBall (0 : ℂ) 1 => hF (himg ▸ mem_image_of_mem φ z.2)
  refine ⟨ι, e, hι, hι.isInducing.continuous_iff.2 ?_, fun z z' h => ?_, he, fun w j hj => ?_⟩
  · rw [show ι ∘ e = fun z : closedBall (0 : ℂ) 1 => φ z from funext he]
    exact hφ.comp_continuous continuous_subtype_val fun z => z.2
  · exact Subtype.ext (hφi z.2 z'.2 ((he z).symm.trans ((congrArg ι h).trans (he z'))))
  have hside' : range (D.side i b) ⊆ range ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, hside z⟩
  have hsp : ∀ w : Fin m × Bool, IsPreconnected (range (D.side w.1 w.2)) := fun w => by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
      (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact isPreconnected_range (continuous_side w.1 w.2)
  rcases eq_or_ne w (i, b) with rfl | hw
  · exact ⟨hside', fun j' => (hS _ isPreconnected_connectedComponentIn
      (fun x hx => Or.inl (connectedComponentIn_subset _ _ hx)) ⟨_, side_mem_edgeFace i b j'⟩).1⟩
  have hmem : D.side w.1 w.2 (D.edgePoint w.1 j) ∈ D.edgeFace i b f := hj ▸ side_mem_edgeFace _ _ _
  have hU : IsPreconnected (D.edgeFace i b f ∪ range (D.side w.1 w.2)) :=
    IsPreconnected.union _ hmem (mem_range_self _) isPreconnected_connectedComponentIn (hsp w)
  refine ⟨(hS _ hU ?_ ⟨_, Or.inl (side_mem_edgeFace i b f)⟩).1.trans' subset_union_right,
    fun j' => (hS _ (IsPreconnected.union _ (Or.inr (mem_range_self _)) (side_mem_edgeFace w.1 w.2 j')
      hU isPreconnected_connectedComponentIn) ?_
      ⟨_, Or.inl (Or.inl (side_mem_edgeFace i b f))⟩).1.trans' subset_union_right⟩
  · rintro x (hx | hx)
    exacts [Or.inl (connectedComponentIn_subset _ _ hx), Or.inr ⟨w, hw, hx⟩]
  · rintro x ((hx | hx) | hx)
    exacts [Or.inl (connectedComponentIn_subset _ _ hx), Or.inr ⟨w, hw, hx⟩,
      Or.inl (connectedComponentIn_subset _ _ hx)]

/-- Two different sets of faces through a face have two different further faces. -/
theorem exists_other_faces {α : Type*} {Φ Φ' : Set α} {F : α} (hne : Φ ≠ Φ') (hF : F ∈ Φ)
    (hF' : F ∈ Φ') (h : 2 ≤ Φ.ncard) (h' : 2 ≤ Φ'.ncard) :
    ∃ G ∈ Φ, ∃ G' ∈ Φ', G ≠ F ∧ G' ≠ F ∧ G ≠ G' := by
  obtain ⟨G, hG, hGF⟩ := exists_ne_of_one_lt_ncard (s := Φ) (by omega) F
  obtain ⟨G', hG', hGF'⟩ := exists_ne_of_one_lt_ncard (s := Φ') (by omega) F
  by_contra! hall
  have e := hall G hG G' hG' hGF hGF'
  refine hne (Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
  · rcases eq_or_ne x F with rfl | hxF
    exacts [hF', (hall x hx G' hG' hxF hGF').symm ▸ hG']
  · rcases eq_or_ne x F with rfl | hxF
    exacts [hF, hall G hG x hx hGF hxF ▸ hG]

/-- A cell reaches each of its faces in its section. -/
theorem exists_mem_cellSection_of_face (hD : D.IsPrime) {i : Fin m} {b : Bool}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) {G : Set X}
    (hG : G ∈ D.cellFaces b V) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ (z : ℂ) ∈ D.cellSection i V t ∧
      D.side i b z ∈ G ∧ ∃ j, D.edgeFace i b j = G := by
  obtain ⟨⟨i', j⟩, hx, rfl⟩ := hG
  obtain rfl : i' = i := hV.2 _ hx
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := t) i' j.pos ht
  have hm := rimAt_mem_cellSection hD hV.1 hx rfl ht (d := 0) (by simpa using w₁.le)
  refine ⟨⟨_, hm.1⟩, norm_rimAt _ _, hm, ?_, j, rfl⟩
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV.1 hx
  have hk : (0 : ℝ) < 1 / D.sides i' := div_pos one_pos (Nat.cast_pos.2 j.pos)
  simp only at p₁ p₂
  have hedge : (⟨_, hm.1⟩ : closedBall (0 : ℂ) 1) ∈ D.edgeArc i' j := by
    refine ⟨Real.pi * (2 * (j : ℕ) + D.cellPos V ⟨i', j⟩ + 0) / D.sides i', ⟨?_, ?_⟩, rfl⟩ <;>
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
        (Nat.cast_nonneg _)
  show _ ∈ D.edgeFace i' b j
  rw [edgeFace, ← face_side_eq b (edgePoint_mem_edges D i' j)
    (show _ ∈ connectedComponentIn (D.edges i') (D.edgePoint i' j) by
      rw [connectedComponentIn_edgePoint]; exact hedge)]
  exact mem_connectedComponentIn (side_mem b (edgeArc_subset_edges i' j hedge))

/-- **Cells with different faces do not interleave in a face.** -/
theorem false_of_interleaved_cells (hX : IsPared P) (hD : D.IsPrime) {i : Fin m} {b : Bool}
    {f : Fin (D.sides i)} {φ : ℂ → X} (hφ : ContinuousOn φ (closedBall 0 1))
    (hφi : InjOn φ (closedBall 0 1)) (himg : φ '' closedBall 0 1 = D.edgeFace i b f)
    (hφs : ∀ v ∈ ball (0 : ℂ) 1, ∀ i b z, φ v ≠ D.side i b z) {t : ℝ} (ht : |t| ≤ 1)
    {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (hθ' : θ 3 < θ 0 + 2 * Real.pi)
    (w : Fin 4 → Fin m × Bool) (z : Fin 4 → closedBall (0 : ℂ) 1)
    (V : Fin 4 → Set (Σ i, Fin (D.sides i))) (hV : ∀ k, V k ∈ D.cellsOn (w k).1)
    (hzV : ∀ k, ((z k : closedBall (0 : ℂ) 1) : ℂ) ∈ D.cellSection (w k).1 (V k) t)
    (hz : ∀ k, φ (Circle.exp (θ k)) = D.side (w k).1 (w k).2 (z k))
    (h02 : D.cellFaces (w 0).2 (V 0) = D.cellFaces (w 2).2 (V 2))
    (h13 : D.cellFaces (w 1).2 (V 1) = D.cellFaces (w 3).2 (V 3))
    (hne : D.cellFaces (w 0).2 (V 0) ≠ D.cellFaces (w 1).2 (V 1)) : False := by
  have := hX.t2Space
  obtain ⟨ι, e, hι, hec, hei, he, hsph⟩ := exists_sphere_of_face hX hφ hφi himg
  set F := D.edgeFace i b f with hFdef
  have hzF : ∀ k, D.side (w k).1 (w k).2 (z k) ∈ F := fun k => hz k ▸ himg ▸
    mem_image_of_mem φ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
  choose j hj hjF using fun k => exists_edge_of_side_mem hFdef.symm (hzF k)
    (Nat.ne_zero_of_lt (hD.two_le_sides (w k).1))
  -- the edge met belongs to the cell
  have hjV : ∀ k, (⟨(w k).1, j k⟩ : Σ i, Fin (D.sides i)) ∈ V k := fun k => by
    by_contra hno
    obtain ⟨u, ⟨hu₁, hu₂⟩, hu⟩ := hj k
    have hk : (0 : ℝ) < D.sides (w k).1 := Nat.cast_pos.2 (j k).pos
    refine rimAt_notMem_cellSection hD (hV k).1 hno (hV k).2 ht (u := u * D.sides (w k).1 / Real.pi)
      ⟨?_, ?_⟩ ?_
    · rw [le_div_iff₀ Real.pi_pos, mul_comm]
      rwa [div_le_iff₀ hk] at hu₁
    · rw [div_le_iff₀ Real.pi_pos, mul_comm (2 * _ + 1)]
      rwa [le_div_iff₀ hk] at hu₂
    · have : D.rimAt (w k).1 (u * D.sides (w k).1 / Real.pi) = (z k : ℂ) := by
        rw [← hu, rimAt, show Real.pi * (u * D.sides (w k).1 / Real.pi) / D.sides (w k).1 = u by
          field_simp]
        rfl
      rw [this]
      exact hzV k
  have hFΦ : ∀ k, F ∈ D.cellFaces (w k).2 (V k) := fun k => ⟨_, hjV k, hjF k⟩
  have hcard : ∀ k, 2 ≤ (D.cellFaces (w k).2 (V k)).ncard := fun k => by
    rw [ncard_cellFaces hD (hV k).1]
    exact two_le_ncard_of_mem_cells hD (hV k).1
  obtain ⟨G₀, hG₀, G₁, hG₁, hG₀F, hG₁F, hGG⟩ :=
    exists_other_faces hne (hFΦ 0) (hFΦ 1) (hcard 0) (hcard 1)
  let G : Fin 4 → Set X := ![G₀, G₁, G₀, G₁]
  have hG : ∀ k, G k ∈ D.cellFaces (w k).2 (V k) := fun k => by
    fin_cases k
    exacts [hG₀, hG₁, h02 ▸ hG₀, h13 ▸ hG₁]
  have hGF : ∀ k, G k ≠ F := fun k => by
    fin_cases k <;> assumption
  choose g hgn hgV hgG hgj using fun k => exists_mem_cellSection_of_face hD (hV k) (hG k) ht
  choose jg hjg using hgj
  let S : Fin 4 → Set X := fun k =>
    D.side (w k).1 (w k).2 '' chordSet (z k) (g k) ∪ G k
  have hseg : ∀ k, chordSet (z k) (g k) ⊆ Subtype.val ⁻¹' D.cellSection (w k).1 (V k) t :=
    fun k v hv => (isCompact_cellSection (V k)).2.segment_subset (hzV k) (hgV k) hv
  -- faces meet the connections at the ends only
  have hchord : ∀ k, ∀ v ∈ chordSet (z k) (g k), ∀ H : Set X,
      (∃ w' : Fin m × Bool, ∃ j', D.edgeFace w'.1 w'.2 j' = H) →
      D.side (w k).1 (w k).2 v ∈ H → H = F ∧ v = z k ∨ H = G k := by
    rintro k v hv _ ⟨w', j', rfl⟩ hvH
    have hn := ((D.slab_mem_iff _ _).1 (connectedComponentIn_subset _ _ hvH).1).1
    rcases eq_or_eq_of_mem_chordSet hv hn with rfl | rfl
    · exact Or.inl ⟨edgeFace_eq_of_mem hvH (hFdef ▸ hzF k), rfl⟩
    · exact Or.inr ((edgeFace_eq_of_mem hvH (by rw [hjg k]; exact hgG k :
        D.side (w k).1 (w k).2 (g k) ∈ D.edgeFace (w k).1 (w k).2 (jg k))).trans (hjg k))
  have hd : ∀ k l, D.cellFaces (w k).2 (V k) ≠ D.cellFaces (w l).2 (V l) → G k ≠ G l →
      Disjoint (S k) (S l) := by
    intro k l hkl hGkl
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', he'⟩
      obtain ⟨hw, rfl⟩ := side_inj he'.symm
      obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 hw
      have hVl := hV l
      have hvl := hseg l hv'
      simp only at hw1 hw2
      rw [← hw1] at hVl hvl
      refine disjoint_left.1 (disjoint_cellSection hX hD (hV k).1 hVl.1 ?_
        (fun s hs => hs.elim ((hV k).2 s) (hVl.2 s)) ht ht) (hseg k hv) hvl
      intro hVV
      exact hkl (by rw [hw2, hVV])
    · rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ hvG
      rcases hchord k v hv (G l) ⟨w l, jg l, hjg l⟩ hvG with ⟨h, -⟩ | h
      exacts [hGF l h, hGkl h.symm]
    · rw [disjoint_right]
      rintro _ ⟨v, hv, rfl⟩ hvG
      rcases hchord l v hv (G k) ⟨w k, jg k, hjg k⟩ hvG with ⟨h, -⟩ | h
      exacts [hGF k h, hGkl h]
    · refine disjoint_left.2 fun x hx hx' => hGkl ?_
      rw [← hjg k] at hx ⊢
      rw [← hjg l] at hx' ⊢
      exact edgeFace_eq_of_mem hx hx'
  have hSc : ∀ k, IsClosed (S k) := fun k =>
    ((isClosed_chordSet _ _).isCompact.image (continuous_side _ _)).isClosed.union
      (hjg k ▸ isClosed_edgeFace hX.isClosed _ _ _)
  have hSp : ∀ k, IsPreconnected (S k) := fun k =>
    IsPreconnected.union _ (mem_image_of_mem _ (right_mem_chordSet _ _)) (hgG k)
      ((isPreconnected_chordSet _ _).image _ (continuous_side _ _).continuousOn)
      (hjg k ▸ isPreconnected_connectedComponentIn)
  have hSι : ∀ k, S k ⊆ range ι := fun k => by
    obtain ⟨h1, h2⟩ := hsph (w k) (j k) (hjF k)
    exact union_subset ((image_subset_range _ _).trans h1) (hjg k ▸ h2 (jg k))
  have hpre : ∀ {U : Set X}, IsPreconnected U → U ⊆ range ι → IsPreconnected (ι ⁻¹' U) :=
    fun {U} h h' => hι.isInducing.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset h'])
  have hU : ∀ k l, G k = G l → IsPreconnected (S k ∪ S l) := fun k l h =>
    IsPreconnected.union _ (Or.inr (hgG k)) (Or.inr (h ▸ hgG k)) (hSp k) (hSp l)
  have hrim : ∀ k, e (rimPoint (θ k)) ∈ ι ⁻¹' S k := fun k => by
    rw [mem_preimage, he]
    exact Or.inl ⟨z k, left_mem_chordSet _ _, (hz k).symm⟩
  have hoff : ∀ v : closedBall (0 : ℂ) 1, ‖(v : ℂ)‖ < 1 → ∀ k, e v ∉ ι ⁻¹' S k := by
    intro v hv k hm
    rw [mem_preimage, he] at hm
    rcases hm with ⟨u, -, hu⟩ | hm
    · exact hφs v (mem_ball_zero_iff.2 hv) _ _ u hu.symm
    · have h' : φ v ∈ F := himg ▸ mem_image_of_mem φ v.2
      rw [← hjg k] at hm
      exact hGF k ((hjg k).symm.trans (edgeFace_eq_of_mem hm h'))
  have h01 : (θ 0 < θ 1 ∧ θ 1 < θ 2) ∧ θ 2 < θ 3 :=
    ⟨⟨hθ (by decide), hθ (by decide)⟩, hθ (by decide)⟩
  refine false_of_crossing_spans hec hei h01.1.1 h01.1.2 h01.2 hθ'
    (hpre (hU 0 2 rfl) (union_subset (hSι 0) (hSι 2)))
    (((hSc 0).union (hSc 2)).preimage hι.continuous)
    (hpre (hU 1 3 rfl) (union_subset (hSι 1) (hSι 3)))
    (((hSc 1).union (hSc 3)).preimage hι.continuous)
    (Disjoint.preimage ι (Disjoint.union_left
      (Disjoint.union_right (hd 0 1 hne hGG) (hd 0 3 (h13 ▸ hne) hGG))
      (Disjoint.union_right (hd 2 1 (h02 ▸ hne) hGG) (hd 2 3 (h02 ▸ h13 ▸ hne) hGG))))
    (fun v hv => ⟨fun h => h.elim (hoff v hv 0) (hoff v hv 2),
      fun h => h.elim (hoff v hv 1) (hoff v hv 3)⟩)
    (Or.inl (hrim 0)) (Or.inr (hrim 2)) (Or.inl (hrim 1)) (Or.inr (hrim 3))

end SkeinStructure.Guts.DiscSystem

end

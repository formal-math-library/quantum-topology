/-
A motion of a face spread into its ball.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.CutSphere
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BandIsotopy
import Canon.Lemmas.SkeinStructure.Guts.BallCharts

/-!
# Motions of a face

A face is a disc on the sphere of its ball, so the ball is a cylinder with the face as its bottom.
A homeomorphism of the bottom fixed on the rim is undone gradually up the cylinder by the
Alexander trick.  The frontier of the ball consists of points of sides, and these meet the face on
its rim only, so the isotopy extends by the identity.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_keepsSet_face`: a motion of a face relative to its rim
  is the end of an isotopy keeping `P` that moves the open ball and the open face only.
-/

open Set Metric Function Topology BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A homeomorphism of the disc fixing its rim is the bottom of an isotopy of the cylinder fixing
the top and the side. -/
private theorem exists_cylinder_isotopy (Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hΦ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) :
    ∃ G : C(I × closedBall (0 : ℂ × ℝ) 1, closedBall (0 : ℂ × ℝ) 1),
      (∀ p, G (0, p) = p) ∧ (∀ t, IsHomeomorph fun p => G (t, p)) ∧
      (∀ t p, (G (t, p) : ℂ × ℝ).2 = (p : ℂ × ℝ).2) ∧
      (∀ t (p : closedBall (0 : ℂ × ℝ) 1),
        ‖(p : ℂ × ℝ).1‖ = 1 ∨ (p : ℂ × ℝ).2 = 1 → G (t, p) = p) ∧
      (∀ t (p : closedBall (0 : ℂ × ℝ) 1),
        ‖(p : ℂ × ℝ)‖ < 1 → ‖(G (t, p) : ℂ × ℝ)‖ < 1) ∧
      ∀ (p : closedBall (0 : ℂ × ℝ) 1) (z : closedBall (0 : ℂ) 1),
        (p : ℂ × ℝ) = ((z : ℂ), -1) → (G (1, p) : ℂ × ℝ) = ((Φ z : ℂ), -1) := by
  obtain ⟨F, hF0, hF1, hFh, hFS⟩ := Φ.exists_isotopy_of_forall_norm_eq_one hΦ
  have hp : ∀ p : closedBall (0 : ℂ × ℝ) 1,
      ‖(p : ℂ × ℝ).1‖ ≤ 1 ∧ |(p : ℂ × ℝ).2| ≤ 1 := fun p =>
    norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 p.2)
  let w : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ) 1 := fun p =>
    ⟨(p : ℂ × ℝ).1, mem_closedBall_zero_iff.2 (hp p).1⟩
  -- the stage of the trick at a height
  let r : I × closedBall (0 : ℂ × ℝ) 1 → I := fun q =>
    ⟨(q.1 : ℝ) * ((1 - (q.2 : ℂ × ℝ).2) / 2),
      mul_nonneg q.1.2.1 (by linarith [(abs_le.1 (hp q.2).2).2]),
      mul_le_one₀ q.1.2.2 (by linarith [(abs_le.1 (hp q.2).2).2])
        (by linarith [(abs_le.1 (hp q.2).2).1])⟩
  let G : C(I × closedBall (0 : ℂ × ℝ) 1, closedBall (0 : ℂ × ℝ) 1) :=
    ⟨fun q => ⟨((F (r q, w q.2) : ℂ), (q.2 : ℂ × ℝ).2), mem_closedBall_zero_iff.2
      (norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 (F _).2, (hp q.2).2⟩)⟩, by fun_prop⟩
  have hG : ∀ t p, (G (t, p) : ℂ × ℝ) = ((F (r (t, p), w p) : ℂ), (p : ℂ × ℝ).2) :=
    fun t p => rfl
  have hr0 : ∀ (t : I) (p : closedBall (0 : ℂ × ℝ) 1),
      (t : ℝ) = 0 ∨ (p : ℂ × ℝ).2 = 1 → r (t, p) = 0 := fun t p h =>
    Subtype.ext (by rcases h with h | h <;> simp [r, h])
  have hfix : ∀ t p, F (r (t, p), w p) = w p → G (t, p) = p := fun t p h =>
    Subtype.ext (by rw [hG, h])
  refine ⟨G, fun p => hfix 0 p (by rw [hr0 0 p (Or.inl rfl), hF0]), fun t => ?_, fun t p => rfl,
    fun t p h => hfix t p ?_, fun t p h => ?_, fun p z h => ?_⟩
  · have : CompactSpace (closedBall (0 : ℂ × ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine isHomeomorph_iff_continuous_bijective.2
      ⟨G.continuous.comp (continuous_const.prodMk continuous_id), fun p q h => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h :)
      have h2' : (p : ℂ × ℝ).2 = (q : ℂ × ℝ).2 := h2
      have hr : r (t, p) = r (t, q) := Subtype.ext (by simp only [r, h2'])
      have h3 : F (r (t, p), w p) = F (r (t, q), w q) := Subtype.ext h1
      rw [hr] at h3
      exact Subtype.ext (Prod.ext (congrArg Subtype.val ((hFh (r (t, q))).injective h3) :) h2')
    · obtain ⟨z, hz⟩ := (hFh (r (t, y))).surjective (w y)
      refine ⟨⟨((z : ℂ), (y : ℂ × ℝ).2), mem_closedBall_zero_iff.2
        (norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 z.2, (hp y).2⟩)⟩, Subtype.ext ?_⟩
      exact Prod.ext (congrArg Subtype.val hz :) rfl
  · rcases h with h | h
    · exact hFS _ _ h
    · rw [hr0 t p (Or.inr h), hF0]
  · rw [Prod.norm_def, max_lt_iff] at h
    rw [hG, Prod.norm_def, max_lt_iff]
    refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.1 (F _).2) fun h1 => h.1.ne ?_, h.2⟩
    have h' := (hFh (r (t, p))).injective (hFS (r (t, p)) _ h1).symm
    rwa [← h'] at h1
  · have hr : r (1, p) = 1 := Subtype.ext (by simp [r, h])
    rw [hG, hr, hF1, show w p = z from Subtype.ext (by simp [w, h]), h]

/-- **A homeomorphism of a face fixed on its rim extends to an isotopy keeping `P`**, which moves
only the ball of the face off its sphere, and the face. -/
theorem exists_keepsSet_face (hX : IsPared P) (hk : ∀ i, D.sides i ≠ 0) {x : X}
    (hx : x ∈ P ∩ D.cut) {e : closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e)
    (her : range e = D.face x)
    (heb : ∀ z (h : e z ∈ D.face x),
      (⟨e z, h⟩ : D.face x) ∈ TopManifold.boundary 2 ↥(D.face x) ↔ ‖(z : ℂ)‖ = 1)
    (Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hΦ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) :
    ∃ h, KeepsSet P h ∧ (∀ z, h 1 (e z) = e (Φ z)) ∧
      ∀ t y, (y ∈ connectedComponentIn D.cut x → y ∈ D.cutSphere ∧ y ∉ D.face x) → h t y = y := by
  classical
  have := hX.t2Space
  set B := connectedComponentIn D.cut x with hBdef
  have hFB : D.face x ⊆ B := connectedComponentIn_mono x inter_subset_right
  have hPT : P ⊆ D.cutSphere := fun y hy => Or.inr (hX.subset_boundary hy)
  have heF : ∀ z, e z ∈ D.face x := fun z => her ▸ mem_range_self z
  -- the chart with the face as its bottom
  let e' : ℂ → X := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then e ⟨z, h⟩ else x
  have he' : ∀ z : closedBall (0 : ℂ) 1, e' z = e z := fun z => dif_pos z.2
  obtain ⟨c, hcT, hce⟩ := exists_ballChart_of_disc (D.isBallPair_cutSphere hX.isManifold hx.2)
    (e := e')
    (continuousOn_iff_continuous_domRestrict.2 (he.continuous.congr fun z => (he' z).symm))
    (fun z hz z' hz' h => congrArg Subtype.val
      (he.injective (((he' ⟨z, hz⟩).symm.trans h).trans (he' ⟨z', hz'⟩))))
    fun z hz => by
      rw [show e' z = e ⟨z, hz⟩ from he' ⟨z, hz⟩]
      exact ⟨hFB (heF _), hPT (face_subset x (heF _)).1⟩
  let w : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ) 1 := fun p =>
    ⟨(p : ℂ × ℝ).1,
      mem_closedBall_zero_iff.2 (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 p.2)).1⟩
  have hcw : ∀ p : closedBall (0 : ℂ × ℝ) 1, (p : ℂ × ℝ).2 = -1 → (c p : X) = e (w p) :=
    fun p hp => (hce p hp).trans (he' (w p))
  -- the sphere off the bottom stays fixed
  have hoff : ∀ p : closedBall (0 : ℂ × ℝ) 1, (c p : X) ∈ D.cutSphere →
      (p : ℂ × ℝ).2 ≠ -1 → ‖(p : ℂ × ℝ).1‖ = 1 ∨ (p : ℂ × ℝ).2 = 1 := fun p hp h2 =>
    (mem_sphere_cylinder.1 (mem_sphere_zero_iff_norm.2 ((hcT p).1 hp))).2.2.imp_right fun h =>
      (eq_or_eq_neg_of_abs_eq h).resolve_right h2
  obtain ⟨G, hG0, hGh, hG2, hGfix, hGlt, hG1⟩ := exists_cylinder_isotopy Φ hΦ
  have : CompactSpace (closedBall (0 : ℂ × ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨h, hh, hh0, hout, heq⟩ := exists_isotopy_extend_of_frontier c.symm G hG0 hGh
    fun t y hy => by
      obtain ⟨p, rfl⟩ : ∃ p, c p = y := ⟨c.symm y, c.apply_symm_apply y⟩
      rw [c.symm_apply_apply]
      have hs : (c p : X) ∈ ⋃ i, ⋃ b, range (D.side i b) := by
        by_contra hs
        exact hy.2 (mem_interior_component hX.isManifold (c p).2 hs)
      refine hGfix t p ?_
      by_cases h2 : (p : ℂ × ℝ).2 = -1
      · obtain ⟨i, b, z, hz⟩ := mem_iUnion₂.1 hs
        have hzF : D.side i b z ∈ D.face x := by
          rw [hz, hcw p h2]
          exact heF _
        obtain ⟨j, hj⟩ :=
          exists_mem_edgeArc ((D.slab_mem_iff i _).1 (face_subset x hzF).1) (hk i)
        refine Or.inl ((heb (w p) (heF _)).1 ?_)
        rw [show (⟨e (w p), heF _⟩ : D.face x) = ⟨D.side i b z, hzF⟩ from
          Subtype.ext ((hz.trans (hcw p h2)).symm)]
        exact mem_boundary_face_of_side x hj hzF
      · exact hoff p (Or.inl hs) h2
  have hcp : ∀ t p, h t (c p) = c (G (t, p)) := fun t p => by
    rw [heq, c.symm_apply_apply, c.symm_symm]
  -- each stage keeps `P`
  have hkey : ∀ t y, (h t y ∈ P ↔ y ∈ P) := fun t y => by
    by_cases hy : y ∈ B
    · obtain ⟨p, hp⟩ : ∃ p, c p = ⟨y, hy⟩ := ⟨c.symm _, c.apply_symm_apply _⟩
      obtain rfl : (c p : X) = y := congrArg Subtype.val hp
      rw [hcp]
      by_cases h2 : (p : ℂ × ℝ).2 = -1
      · rw [hcw p h2, hcw _ ((hG2 t p).trans h2)]
        exact iff_of_true (face_subset x (heF _)).1 (face_subset x (heF _)).1
      · rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 p.2) with hlt | h1
        · exact iff_of_false (fun hP => (hGlt t p hlt).ne ((hcT _).1 (hPT hP)))
            fun hP => hlt.ne ((hcT _).1 (hPT hP))
        · rw [hGfix t p (hoff p ((hcT p).2 h1) h2)]
    · rw [hout t y hy]
  refine ⟨h, ⟨hh, hh0, fun t => Subset.antisymm ?_ fun y hy => ?_⟩, fun z => ?_, fun t y hy => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hkey t y).2 hy
  · exact ⟨(h t).symm y, (hkey t _).1 (by rwa [(h t).apply_symm_apply]), (h t).apply_symm_apply y⟩
  · have hmem : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), (-1 : ℝ)) ∈ closedBall (0 : ℂ × ℝ) 1 :=
      fun z => mem_closedBall_zero_iff.2
        (norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 z.2, by simp⟩)
    have hG' : G (1, ⟨_, hmem z⟩) = ⟨_, hmem (Φ z)⟩ := Subtype.ext (hG1 ⟨_, hmem z⟩ z rfl)
    have hb : ∀ z, (c ⟨_, hmem z⟩ : X) = e z := fun z => hcw ⟨_, hmem z⟩ rfl
    rw [← hb z, hcp, hG', hb]
  · by_cases hyB : y ∈ B
    · obtain ⟨p, hp⟩ : ∃ p, c p = ⟨y, hyB⟩ := ⟨c.symm _, c.apply_symm_apply _⟩
      obtain rfl : (c p : X) = y := congrArg Subtype.val hp
      obtain ⟨hT, hnF⟩ := hy hyB
      rw [hcp, hGfix t p (hoff p hT fun h2 => hnF (hcw p h2 ▸ heF _))]
    · exact hout t y hyB

end SkeinStructure.Guts.DiscSystem

end

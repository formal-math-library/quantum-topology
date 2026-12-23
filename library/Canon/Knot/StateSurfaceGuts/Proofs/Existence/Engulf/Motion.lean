/-
Chords and walls moved into a thin position.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Balls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.DiscMotion
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.FaceArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Basic
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Slab
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Cells

/-!
# Chords and walls are moved into a thin position

The motion of the discs sends the chords into their targets and fixes the parabolic ends of the
walls.  Then the vertical sides of each moved wall lie inside, in one region, so the faces and
after them the balls can be moved until the whole surface is inside, without moving the slabs.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_keepsSet_chords_walls`.
-/

open Set Metric Function Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P C₀ : Set X} {m : ℕ} {D : DiscSystem P m}

omit [T2Space X] in
/-- Above a point inside the submanifold the slab of height two is inside. -/
private theorem slab_interior_of_middle (T₀ : D.ThinPosition C₀) {i : Fin m}
    {v : closedBall (0 : ℂ) 1} (hv : D.slab i (v, 0) ∈ interior C₀) {t : ℝ} (ht : |t| < 2) :
    D.slab i (v, t) ∈ interior C₀ := by
  refine interior_maximal ?_ ((D.isOpenEmbedding_slab i).isOpenMap _
    ((isOpen_interior.preimage ((D.isOpenEmbedding_slab i).continuous.comp
      (Continuous.prodMk_left (0 : ℝ)))).prod isOpen_Ioo)) ⟨(v, t), ⟨hv, abs_lt.1 ht⟩, rfl⟩
  rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
  exact (T₀.slab_mem_iff i w s (abs_le.2 ⟨hs.1.le, hs.2.le⟩)).2 (interior_subset hw)

omit [T2Space X] in
/-- A self-homeomorphism fixed off a set preserves it. -/
private theorem mem_iff_of_fixed {A : Set X} (e : X ≃ₜ X) (he : ∀ y ∉ A, e y = y) (y : X) :
    e y ∈ A ↔ y ∈ A :=
  ⟨fun h => by_contra fun hn => hn (he y hn ▸ h), fun h => by_contra fun hn =>
    hn ((e.injective (he (e y) hn)).symm ▸ h)⟩

/-- **Chords and walls go into their targets.**  A motion keeping `P`, a product in the slabs,
sends each chord into the section chosen for it and the whole surface inside. -/
theorem exists_keepsSet_chords_walls (T₀ : D.ThinPosition C₀) (hX : IsPared P)
    (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m) (hD : D.IsPrime)
    {S : Set X} {K : Chords D S} (W : Walls K) (w : Fin K.count → closedBall (0 : ℂ) 1)
    (hw : ∀ k u, u = 0 ∨ u = 1 → ∀ j, K.chord k u ∈ D.edgeArc (K.disc k) j →
      j ∈ D.meetingEdges C₀ (K.disc k) (w k))
    (hord : ∀ (i : Fin m) (j : Fin (D.sides i)) (k k' : Fin K.count) (u u' : I) (θ θ' φ φ' : ℝ),
      K.disc k = i → K.disc k' = i →
      {θ, θ', φ, φ'} ⊆ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i) →
      K.chord k u = rimPoint θ → K.chord k' u' = rimPoint θ' → θ < θ' →
      rimPoint φ ∈ connectedComponentIn (D.middleTrace C₀ i) (w k) →
      rimPoint φ' ∈ connectedComponentIn (D.middleTrace C₀ i) (w k') →
      φ ≤ φ' ∨ w k' ∈ connectedComponentIn (D.middleTrace C₀ i) (w k))
    (hwall : ∀ p, ∃ y, ∀ (a : I), a = 0 ∨ a = 1 →
      (∀ l b, K.IsEnd ((W.wall p).comp ⟨fun u => (a, u), by fun_prop⟩) l b →
        D.side (K.disc l) b (w l) ∈ D.region C₀ y) ∧
      ((∀ u, W.wall p (a, u) ∈ parabolic P) →
        ∀ u, W.wall p (a, u) ∈ interior C₀ ∩ D.region C₀ y)) :
    ∃ (h : I → X ≃ₜ X) (Φ : Fin m → (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)),
      KeepsSet P h ∧
      (∀ i z (t : ℝ), |t| ≤ 1 → h 1 (D.slab i (z, t)) = D.slab i (Φ i z, t)) ∧
      (∀ i j, Φ i '' D.edgeArc i j = D.edgeArc i j ∧
        Φ i '' range (D.gapArc i j) = range (D.gapArc i j)) ∧
      (∀ k u, Φ (K.disc k) (K.chord k u) ∈
        connectedComponentIn (D.middleTrace C₀ (K.disc k)) (w k)) ∧
      h 1 '' S ⊆ interior C₀ := by
  classical
  obtain ⟨h₁, Φ, hK₁, hΦ, hout₁, hΦe, hend⟩ := T₀.exists_keepsSet_discs hX hD K w hw hord
  have hside₁ : ∀ i b z, h₁ 1 (D.side i b z) = D.side i b (Φ i z) := fun i b z =>
    hΦ i z _ (by cases b <;> simp [height])
  have hcut₁ : ∀ y, h₁ 1 y ∈ D.cut ↔ y ∈ D.cut := by
    intro y
    refine ⟨fun h i ⟨⟨z, t⟩, ht, e⟩ => h i ⟨(Φ i z, t), ht, ?_⟩, fun h i ⟨⟨z, t⟩, ht, e⟩ =>
      h i ⟨((Φ i).symm z, t), ht, (h₁ 1).injective ?_⟩⟩
    · rw [← e, hΦ i z t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
    · rw [hΦ i _ t (abs_le.2 ⟨ht.1.le, ht.2.le⟩), (Φ i).apply_symm_apply]
      exact e
  have hpar₁ : ∀ y, h₁ 1 y ∈ parabolic P ↔ y ∈ parabolic P := fun y => by
    conv_lhs => rw [← image_parabolic_homeomorph (h₁ 1) (hK₁.2.2 1)]
    exact (h₁ 1).injective.mem_set_image
  have hkeep : ∀ (h : I → X ≃ₜ X), KeepsSet P h → ∀ y, h 1 y ∈ P ↔ y ∈ P := fun h hK y => by
    conv_lhs => rw [← hK.2.2 1]
    exact (h 1).injective.mem_set_image
  -- parabolic points of the surface are off the slabs of height two
  have hfix₁ : ∀ p q, W.wall p q ∈ parabolic P → h₁ 1 (W.wall p q) = W.wall p q := by
    intro p q hq
    refine hout₁ _ fun i ⟨⟨z, t⟩, ht, e⟩ => ?_
    obtain ⟨k, rfl, u, rfl⟩ := (K.slab_mem_iff i z t (mem_ofPred_eq ▸ ht).le).1
      (e ▸ (W.iUnion_wall.subset (mem_iUnion.2 ⟨p, mem_range_self q⟩)).1)
    have hz := closure_minimal (t := {v : closedBall (0 : ℂ) 1 |
        ‖(v : ℂ)‖ = 1 ∧ ((v : ℂ) ^ D.sides (K.disc k)).im ≤ 0}) (fun v hv => ⟨hv.1, hv.2.le⟩)
      ((isClosed_eq continuous_subtype_val.norm continuous_const).inter
        (isClosed_le (Complex.continuous_im.comp (continuous_subtype_val.pow _)) continuous_const))
      (rimGaps_eq (D := D) (K.disc k) ▸
        (slab_mem_parabolic_iff (K.disc k) (K.chord k u, t)).1 (e ▸ hq))
    exact (K.im_pos k u ((K.norm_chord k u).1 hz.1)).not_ge hz.2
  -- the vertical sides are inside, in one region
  let f : Fin W.count → C(I × I, X) := fun p => (h₁ 1 : C(X, X)).comp (W.wall p)
  have hwcut : ∀ p q, W.wall p q ∈ D.cut := fun p q =>
    (W.iUnion_wall.subset (mem_iUnion.2 ⟨p, mem_range_self q⟩)).2
  have hfside : ∀ p q, (∃ i b z, f p q = D.side i b z) ∨ f p q ∈ parabolic P →
      (∃ i b z, W.wall p q = D.side i b z) ∨ W.wall p q ∈ parabolic P := by
    rintro p q (⟨i, b, z, e⟩ | h)
    · exact Or.inl ⟨i, b, (Φ i).symm z, (h₁ 1).injective (by
        rw [hside₁, (Φ i).apply_symm_apply]; exact e)⟩
    · exact Or.inr ((hpar₁ _).1 h)
  have hvert : ∀ p, ∃ y, ∀ q : I × I, q.1 = 0 ∨ q.1 = 1 →
      ((∃ i b z, f p q = D.side i b z) ∨ f p q ∈ parabolic P) ∧
        f p q ∈ interior C₀ ∧ f p q ∈ D.region C₀ y := by
    intro p
    obtain ⟨y, hy⟩ := hwall p
    refine ⟨y, fun q hq => ?_⟩
    rcases W.vertical p q.1 hq with ⟨l, b, hlb⟩ | ⟨hpar, -⟩
    · obtain ⟨u, hu⟩ : ∃ u, W.wall p q = D.side (K.disc l) b (K.chord l u) := by
        rcases hlb with e | e
        exacts [⟨_, e q.2⟩, ⟨_, e q.2⟩]
      have hfu : f p q = D.side (K.disc l) b (Φ (K.disc l) (K.chord l u)) :=
        (congrArg (h₁ 1) hu).trans (hside₁ _ _ _)
      rw [hfu]
      refine ⟨Or.inl ⟨_, _, _, rfl⟩, slab_interior_of_middle T₀ (hend l u).2
        (by cases b <;> norm_num [height]), ?_⟩
      have hyl := (hy q.1 hq).1 l b hlb
      rw [region, connectedComponentIn_eq hyl]
      have hne : w l ∈ D.middleTrace C₀ (K.disc l) :=
        connectedComponentIn_nonempty_iff.1 ⟨_, (hend l u).1⟩
      refine (isPreconnected_connectedComponentIn.image _ (continuous_side _ b).continuousOn
        ).subset_connectedComponentIn ⟨w l, mem_connectedComponentIn hne, rfl⟩ ?_
        ⟨_, (hend l u).1, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(T₀.slab_mem_iff _ v _ (by cases b <;> norm_num [height])).2
        (connectedComponentIn_subset _ _ hv :), side_mem_cut _ _ _⟩
    · have hfq : f p q = W.wall p q := hfix₁ p q (hpar q.2).1
      rw [hfq]
      exact ⟨Or.inr (hpar q.2).1, ((hy q.1 hq).2 (fun u => (hpar u).1) q.2).1,
        ((hy q.1 hq).2 (fun u => (hpar u).1) q.2).2⟩
  obtain ⟨h₂, hK₂, hfix₂, hhor⟩ := T₀.exists_keepsSet_faces hX hP hm hD f
    (fun p => (h₁ 1).isEmbedding.comp (W.isEmbedding_wall p))
    (fun p p' h => by
      show Disjoint (range (h₁ 1 ∘ W.wall p)) (range (h₁ 1 ∘ W.wall p'))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective (h₁ 1).injective (W.disjoint_wall h))
    (fun p => range_subset_iff.2 fun q => (hcut₁ _).2 (hwcut p q))
    (fun p q => (hkeep h₁ hK₁ _).trans (W.wall_mem_iff p q))
    (fun p q h => (hfside p q h).elim (fun ⟨i, b, z, e⟩ => W.side_end p q i b z e)
      (W.parabolic_end p q))
    (fun p q hq => by obtain ⟨y, hy⟩ := hvert p; exact ⟨(hy q hq).1, (hy q hq).2.1⟩)
    (fun p v => by
      obtain ⟨y, hy⟩ := hvert p
      rw [region, ← connectedComponentIn_eq (hy (0, v) (Or.inl rfl)).2.2]
      exact (hy (1, v) (Or.inr rfl)).2.2)
  -- both motions carried to the balls
  let H : X ≃ₜ X := (h₁ 1).trans (h₂ 1)
  have hcut₂ : ∀ y, H y ∈ D.cut ↔ y ∈ D.cut := fun y =>
    (mem_iff_of_fixed (h₂ 1) (fun v hv => hfix₂ v (Or.inl hv)) _).trans (hcut₁ y)
  have hback : ∀ p q, (∃ i b z, H (W.wall p q) = D.side i b z) ∨ H (W.wall p q) ∈ parabolic P →
      H (W.wall p q) = f p q := fun p q h => (h₂ 1).injective (hfix₂ _ (Or.inr h))
  obtain ⟨h₃, hK₃, hfix₃, hin⟩ := T₀.exists_keepsSet_balls hX hm
    (fun p => (H : C(X, X)).comp (W.wall p))
    (fun p p' h => by
      show Disjoint (range (H ∘ W.wall p)) (range (H ∘ W.wall p'))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective H.injective (W.disjoint_wall h))
    (fun p q => (hkeep h₂ hK₂ _).trans ((hkeep h₁ hK₁ _).trans (W.wall_mem_iff p q)))
    (fun p q h => (hfside p q (hback p q h ▸ h)).elim (fun ⟨i, b, z, e⟩ => W.side_end p q i b z e)
      (W.parabolic_end p q))
    (fun p => by
      obtain ⟨c, hc, hcsub, hcopen, hcmid⟩ := W.collar p
      refine ⟨H ∘ c, H.isEmbedding.comp hc,
        range_subset_iff.2 fun x => (hcut₂ _).2 (hcsub ⟨x, rfl⟩), ?_, ?_⟩
      · convert hcopen.preimage (H.symm.continuous.comp continuous_subtype_val |>.subtype_mk
          fun y : D.cut => (hcut₂ _).1 (by
            show H (H.symm y) ∈ D.cut
            rw [H.apply_symm_apply]
            exact y.2)) using 1
        ext ⟨y, hy⟩
        exact ⟨fun ⟨x, e⟩ => ⟨x, by
          show c x = H.symm y
          rw [← show H (c x) = y from e, H.symm_apply_apply]⟩, fun ⟨x, e⟩ => ⟨x, by
          show H (c x) = y
          rw [show c x = H.symm y from e, H.apply_symm_apply]⟩⟩
      · show range (H ∘ fun z => c (z, 0)) = range (H ∘ W.wall p)
        rw [range_comp, range_comp, hcmid])
    (fun p q h => by
      rcases (or_assoc.2 h : (q.1 = 0 ∨ q.1 = 1) ∨ q.2 = 0 ∨ q.2 = 1) with hq | hq
      · obtain ⟨y, hy⟩ := hvert p
        show h₂ 1 (f p q) ∈ _
        rw [hfix₂ _ (Or.inr (hy q hq).1)]
        exact (hy q hq).2.1
      · exact hhor p q hq)
  -- nothing after the discs moves the slabs
  refine ⟨_, Φ, (hK₁.trans hK₂).trans hK₃, fun i z t ht => ?_, hΦe, fun k u => (hend k u).1, ?_⟩
  · show h₃ 1 (h₂ 1 (h₁ 1 (D.slab i (z, t)))) = _
    rw [hΦ i z t ht]
    have h : D.slab i (Φ i z, t) ∉ D.cut ∨ ∃ b, D.slab i (Φ i z, t) = D.side i b (Φ i z) := by
      by_cases h : D.slab i (Φ i z, t) ∈ D.cut
      · obtain ⟨b, v, e⟩ := exists_side_eq_of_mem h ⟨(Φ i z, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
        obtain ⟨rfl, -⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab i).injective e)
        exact Or.inr ⟨b, e.symm⟩
      · exact Or.inl h
    rw [hfix₂ _ (h.imp_right fun ⟨b, e⟩ => Or.inl ⟨i, b, _, e⟩), hfix₃ _ (h.imp_right
      fun ⟨b, e⟩ => Or.inl (mem_iUnion₂.2 ⟨i, b, _, e.symm⟩))]
  · rintro _ ⟨y, hy, rfl⟩
    show h₃ 1 (H y) ∈ _
    by_cases hc : y ∈ D.cut
    · obtain ⟨p, q, rfl⟩ := mem_iUnion.1 (W.iUnion_wall.symm.subset ⟨hy, hc⟩)
      exact hin p ⟨_, ⟨q, rfl⟩, rfl⟩
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ : ∃ i, y ∈ D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
        by_contra h
        exact hc fun i hi => h ⟨i, hi⟩
      have hnot : D.slab i (Φ i z, t) ∉ D.cut := fun h => h i ⟨(Φ i z, t), ht, rfl⟩
      have ht' : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
      show h₃ 1 (h₂ 1 (h₁ 1 (D.slab i (z, t)))) ∈ _
      rw [hΦ i z t ht', hfix₂ _ (Or.inl hnot), hfix₃ _ (Or.inl hnot)]
      obtain ⟨k, rfl, u, rfl⟩ := (K.slab_mem_iff i z t (ht'.trans one_le_two)).1 hy
      exact slab_interior_of_middle T₀ (hend k u).2 (ht'.trans_lt one_lt_two)

end SkeinStructure.Guts.DiscSystem.ThinPosition

end

/-
The birth of a circle and its merging with a strand cancel.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture
import Canon.Lemmas.BarNatan.DiskCob3.MergeComponents
import Canon.Lemmas.BarNatan.DiskCob3.ReversedStates
import Canon.Lemmas.BarNatan.Proofs.Discs

/-!
# The birth of a circle and its merging with a strand cancel

A smoothing `T` of a picture of crossings consists of a smoothing `S` without circles and of one
circle, and both run through the same hole.  The saddle in this hole merges the circle with a strand
of `S`.  When the circle is born just before, all components of the surface are discs, so it is the
trace of an isotopy.

## Main results

* `BarNatan.DiskCob3.AddsDisc.birth_comp_stateCob`: birth and merging.
* `BarNatan.DiskCob3.AddsDisc.stateCob_comp_death`: splitting and death.
-/

open Set Metric Topology CategoryTheory
open Jordan (IsArc)

noncomputable section

namespace BarNatan

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain)

namespace DiskCob3

/-- A smoothing of a crossing consists of two arcs between the four darts. -/
theorem exists_isArc_crossing (t : Bool) : ∃ (e e' : Set ℂ) (a b c d : ℂ), IsArc e b c ∧
    IsArc e' a d ∧ e ∪ e' = (crossing true t).curve ∧ {a, b, c, d} = circlePoints 4 := by
  obtain ⟨q, hq⟩ : ∃ q : Fin 4, (q : ℕ) = (!t).toNat ∧ ((q + 2 : Fin 4) : ℕ) = (!t).toNat + 2 := by
    cases t
    exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
  refine ⟨_, _, _, _, _, _, isArc_turnedArc q, isArc_turnedArc (q + 2), ?_, ?_⟩
  · have h : {n : ℕ | n % 2 = (!t).toNat ∧ n < 4} = {(q : ℕ), ((q + 2 : Fin 4) : ℕ)} := by
      rw [hq.1, hq.2]
      ext n
      cases t <;> simp <;> omega
    rw [← sUnion_crossingPicture]
    show _ = ⋃₀ (turnedArc '' {n : ℕ | n % 2 = (!t).toNat ∧ n < 4})
    rw [h, image_pair, sUnion_pair]
  · have h : ∀ q p : Fin 4, p = q + 2 - 1 ∨ p = q - 1 ∨ p = q ∨ p = q + 2 := by decide
    refine Subset.antisymm ?_ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> exact mem_range_self _
    · rintro _ ⟨p, rfl⟩
      rcases h q p with rfl | rfl | rfl | rfl <;> simp

end DiskCob3

open DiskCob3

namespace ArcPicture

variable {ι : Type} [Finite ι] [DecidableEq ι] {k : ℕ} {P : ArcPicture ι (fun _ => 4) k}
  (hP : P.IsCollared) {t : ι → Bool} {i : ι} {S : DiskCob3 (circlePoints k)} {D : Set ℂ}

/-- All components of the surface are discs when a circle is born and merged with a strand. -/
theorem isDiscs_birth_merge (h : AddsDisc S (state hP t) D) (hS : S.IsCircleFree)
    (h₁ : (frontier D ∩ closedBall (P.centre i) (P.radius i)).Nonempty)
    (h₂ : (S.curve ∩ closedBall (P.centre i) (P.radius i)).Nonempty) :
    IsDiscs (stack (birthSurface S.curve D) (P.actSurface fun j => {p | p ∈ solidCylinder ∧
      crossingFun (ramp (crossingLevel true (Function.update t i (!t i) j))
        (crossingLevel true (t j)) p.2) p.1 = 0})) := by
  set C : ι → Set (ℂ × ℝ) := fun j => {p | p ∈ solidCylinder ∧
      crossingFun (ramp (crossingLevel true (Function.update t i (!t i) j))
        (crossingLevel true (t j)) p.2) p.1 = 0}
  set φ := P.coordHomeomorph i
  set N : Set ℂ := ⋃₀ P.arcs ∪ ⋃ j ∈ ({i}ᶜ : Set ι), P.coord j '' (crossing true (t j)).curve
  have hCi : C i = saddle (crossingLevel true (!t i)) := by
    simp only [C, saddle, Function.update_self, crossingLevel_not, neg_neg]
  have hCj : ∀ j ∈ ({i}ᶜ : Set ι), C j = (crossing true (t j)).curve ×ˢ Icc (0 : ℝ) 1 := by
    rintro j hj
    ext ⟨z, s⟩
    simp only [C, Function.update_of_ne hj, ramp_self]
    change (z, s) ∈ solidCylinder ∧ crossingFun _ z = 0 ↔
      (‖z‖ ≤ 1 ∧ crossingFun _ z = 0) ∧ 0 ≤ s ∧ s ≤ 1
    rw [EmbeddedCob3.mem_solidCylinder]
    exact and_right_comm
  have hact : P.actSurface C = N ×ˢ Icc 0 1 ∪ Prod.map φ id '' C i := by
    rw [actSurface_eq_union C i, union_comm, actRest, union_prod, iUnion₂_prod_const]
    congr 1
    · congr 1
      refine iUnion₂_congr fun j hj => ?_
      rw [hCj j hj, prodMap_image_prod, image_id]
    · exact ((φ.prodCongr (Homeomorph.refl ℝ)).image_eq_preimage_symm (C i)).symm
  have hNφ : ∀ w, ‖w‖ ≤ 1 → (φ w ∈ N ↔ w ∈ circlePoints 4) := by
    intro w hw
    obtain ⟨ε, hε, -, h'⟩ := hP.exists_collar
    have h3 : ∀ w : ℂ, ‖w‖ = 1 → (φ w ∈ ⋃₀ P.arcs ↔ w ∈ circlePoints 4) := fun w hw => by
      have := h' i w hw.ge (by linarith)
      rwa [hw, Complex.ofReal_one, div_one] at this
    constructor
    · rintro (h4 | h4)
      · refine (h3 w (hw.antisymm (not_lt.1 fun hlt => ?_))).1 h4
        exact (P.sUnion_arcs_subset h4).2 (mem_iUnion.2 ⟨i, coord_mem_ball.2 hlt⟩)
      · obtain ⟨j, hj, v, hv, e⟩ := mem_iUnion₂.1 h4
        refine (coord_notMem_closedBall (P := P) (Ne.symm hj) hw ?_).elim
        rw [← P.coordHomeomorph_apply i w, ← e, P.coord_mem_closedBall]
        exact hv.1
    · rintro ⟨q, rfl⟩
      exact .inl ((h3 _ (Circle.norm_coe _)).2 (mem_range_self q))
  have hT : (state hP t).curve = N ∪ φ '' (crossing true (t i)).curve := by
    ext z
    constructor
    · rintro (h3 | h3)
      · exact .inl (.inl h3)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h3
        by_cases hji : j = i
        · subst hji
          exact .inr hj
        · exact .inl (.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
    · rintro ((h3 | h3) | h3)
      · exact .inl h3
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h3
        exact .inr (mem_iUnion.2 ⟨j, hj⟩)
      · exact .inr (mem_iUnion.2 ⟨i, h3⟩)
  have hH : φ '' closedBall 0 1 = closedBall (P.centre i) (P.radius i) := by
    ext z
    obtain ⟨w, rfl⟩ := φ.surjective z
    rw [φ.injective.mem_set_image, mem_closedBall_zero_iff]
    exact (P.coord_mem_closedBall i).symm
  have hcob : IsCobordism (crossing true (t i)) (crossing true (!t i)) (C i) := by
    simp only [C, Function.update_self]
    exact isCobordism_crossing true (t i) (!t i)
  have htop : ∀ w, (w, 1) ∈ C i ↔ w ∈ (crossing true (t i)).curve := fun w => by
    obtain ⟨ε, hε, h3⟩ := hcob.exists_top
    exact h3 w 1 (by linarith) le_rfl
  have hrim : BallCut.IsBallPair ℂ (C i) {p | ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
    rw [hCi]
    exact isBallPair_saddle (by cases t i <;> norm_num [crossingLevel])
  have key : ∀ {e e' : Set ℂ} {a b c d : ℂ}, IsArc e b c → IsArc e' a d →
      e ∪ e' = (crossing true (t i)).curve → {a, b, c, d} = circlePoints 4 →
      φ '' e ⊆ frontier D → φ '' e' ⊆ S.curve →
      IsDiscs (stack (birthSurface S.curve D) (P.actSurface C)) := by
    intro e e' a b c d he he' hun hpts h3 h4
    rintro _ ⟨p, hp, rfl⟩
    rw [hact] at hp ⊢
    refine nonempty_component h hS he he' (hun ▸ (crossing true (t i)).subset_closedBall)
      (hun ▸ hT) (hpts ▸ hNφ) h3 h4 ?_ ?_ ?_ ?_ hp
    · exact hH ▸ P.closedBall_subset i
    · rw [hpts, hun]
      refine ⟨_, hrim, ?_⟩
      rintro ⟨w, s⟩ (⟨⟨q, rfl⟩, hs⟩ | ⟨hw, rfl⟩)
      · have hn := Circle.norm_coe (Circle.exp (markAngle 4 q))
        obtain ⟨r, hr, h5⟩ := hcob.exists_radial
        refine ⟨(h5 _ s (hn ▸ hr) hn.le hs.1 hs.2).2 ⟨_, mem_range_self q, ?_⟩, .inl hn⟩
        rw [hn, Complex.ofReal_one, one_mul]
      · exact ⟨(htop w).2 hw, .inr (.inr rfl)⟩
    · exact fun p hp => hp.1
    · exact fun w hw => hun ▸ (htop w).1 hw
  obtain ⟨e, e', a, b, c, d, he, he', hun, hpts⟩ := exists_isArc_crossing (t i)
  -- each of the two arcs lies on the circle or on the rest
  have hside : ∀ X ⊆ (crossing true (t i)).curve, IsPreconnected X →
      φ '' X ⊆ frontier D ∨ φ '' X ⊆ S.curve := fun X hX hXc => by
    refine isPreconnected_iff_subset_of_disjoint_closed.1 (hXc.image φ φ.continuous.continuousOn)
      _ _ isClosed_frontier S.isCompact.isClosed ?_ ?_
    · rw [union_comm, ← h.curve_eq, hT]
      exact (image_mono hX).trans subset_union_right
    · rw [(h.disjoint.mono_right h.frontier_subset).symm.inter_eq, inter_empty]
  have hd : ∀ z, z ∈ frontier D → z ∉ S.curve := fun z hz hz' =>
    disjoint_left.1 h.disjoint hz' (h.frontier_subset hz)
  have hpt : ∀ z ∈ closedBall (P.centre i) (P.radius i), z ∈ S.curve ∪ frontier D →
      z ∈ φ '' e ∪ φ '' e' := fun z hz hz' => by
    rw [← image_union, hun]
    rw [← h.curve_eq, hT] at hz'
    refine hz'.elim (fun h3 => ?_) id
    obtain ⟨w, hw, rfl⟩ := hH.ge hz
    have h4 := (hNφ w (mem_closedBall_zero_iff.1 hw)).1 h3
    refine mem_image_of_mem φ ?_
    rw [← hpts] at h4
    rw [← hun]
    rcases h4 with rfl | rfl | rfl | rfl
    exacts [.inr he'.left_mem, .inl he.left_mem, .inl he.right_mem, .inr he'.right_mem]
  obtain ⟨z, hz, hzi⟩ := h₁
  obtain ⟨z', hz', hzi'⟩ := h₂
  rcases hside e (hun ▸ subset_union_left) he.isPreconnected,
    hside e' (hun ▸ subset_union_right) he'.isPreconnected with ⟨h3 | h3, h4 | h4⟩
  · exact (hd z' ((hpt z' hzi' (.inl hz')).elim (h3 ·) (h4 ·)) hz').elim
  · exact key he he' hun hpts h3 h4
  · exact key he' he (union_comm e e' ▸ hun) (by rw [← hpts, insert_comm, pair_comm d]) h4 h3
  · exact (hd z hz ((hpt z hzi (.inr hz)).elim (h3 ·) (h4 ·))).elim

end ArcPicture

namespace DiskCob3.AddsDisc

open ArcPicture

variable {ι : Type} [Finite ι] [DecidableEq ι] {k : ℕ} {P : ArcPicture ι (fun _ => 4) k}
  {hP : P.IsCollared} {t : ι → Bool} {i : ι} {S : DiskCob3 (circlePoints k)} {D : Set ℂ}

/-- **Birth and merging.**  If the circle and the rest `S` of a smoothing of a picture of crossings
run through the hole `i`, then the birth of the circle and the saddle in this hole are the trace of
an isotopy that carries `S` to the other smoothing. -/
theorem birth_comp_stateCob (h : AddsDisc S (state hP t) D) (hS : S.IsCircleFree)
    (h₁ : (frontier D ∩ closedBall (P.centre i) (P.radius i)).Nonempty)
    (h₂ : (S.curve ∩ closedBall (P.centre i) (P.radius i)).Nonempty) {g : ℂ ≃ₜ ℂ}
    (hg : Carries g S (state hP (Function.update t i (!t i)))) :
    h.birth ≫ stateCob hP t (Function.update t i (!t i)) = (traceIso hg).hom := by
  have hB : (circlePoints k).Finite := finite_range _
  have hC : IsCobordism (state hP t) (state hP (Function.update t i (!t i))) _ :=
    isCobordism_actSurface hP fun c =>
      isCobordism_crossing true (t c) (Function.update t i (!t i) c)
  have h3 : stateCob hP t (Function.update t i (!t i)) = homMk _ hC := placeMap_homMk hP _
  have h4 : (traceIso hg).hom = discs hB S (state hP (Function.update t i (!t i))) := by
    rw [← discs_comp_traceIso_hom hB hg, ← id_eq_discs hB hS, Category.id_comp]
  rw [h3, h4, birth, homMk_comp_homMk, homMk_eq_discs]
  exact isDiscs_birth_merge hP h hS h₁ h₂

/-- **Splitting and death.**  If the circle and the rest `S` of a smoothing of a picture of
crossings run through the hole `i`, then the saddle in this hole that splits off the circle and the
death of the circle are the trace of an isotopy that carries the other smoothing to `S`. -/
theorem stateCob_comp_death (h : AddsDisc S (state hP t) D) (hS : S.IsCircleFree)
    (h₁ : (frontier D ∩ closedBall (P.centre i) (P.radius i)).Nonempty)
    (h₂ : (S.curve ∩ closedBall (P.centre i) (P.radius i)).Nonempty) {g : ℂ ≃ₜ ℂ}
    (hg : Carries g S (state hP (Function.update t i (!t i)))) :
    stateCob hP (Function.update t i (!t i)) t ≫ h.death = (traceIso hg).inv := by
  rw [← reverse_traceIso_hom, ← h.birth_comp_stateCob hS h₁ h₂ hg, reverse_comp, reverse_stateCob,
    reverse_birth]

end DiskCob3.AddsDisc

end BarNatan

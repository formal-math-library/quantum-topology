/-
Cutting a surface along the cylinders over the boundaries of holes.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CircleCut
import Canon.Lemmas.BarNatan.DiskCob3.Picture

/-!
# Cutting along the holes of a disc

A subset of the cylinder over a disc with holes that is radial near the boundaries of the holes is
cut along the cylinders over these circles.  Its Euler characteristic is the sum of those of the
parts, minus those of the parts over the circles.

## Main result

* `BarNatan.HoledDisc.exists_isHomologyFinite_cut`
-/

open Set Metric AlgebraicTopology

noncomputable section

namespace BarNatan.HoledDisc

variable {ι : Type} (H : HoledDisc ι)

/-- The part of `X` over the closed hole `i`. -/
def partIn (X : Set (ℂ × ℝ)) (i : ι) : Set (ℂ × ℝ) :=
  X ∩ {p | p.1 ∈ closedBall (H.centre i) (H.radius i)}

/-- The part of `X` over the boundary of the hole `i`. -/
def partOn (X : Set (ℂ × ℝ)) (i : ι) : Set (ℂ × ℝ) :=
  X ∩ {p | p.1 ∈ sphere (H.centre i) (H.radius i)}

/-- The part of `X` off the cylinders over the open holes in `s`. -/
def partOff (X : Set (ℂ × ℝ)) (s : Set ι) : Set (ℂ × ℝ) :=
  X ∩ {p | ∀ i ∈ s, p.1 ∉ ball (H.centre i) (H.radius i)}

/-- The set `X` is radial near the boundary of the hole `i`. -/
def IsRadialAt (X : Set (ℂ × ℝ)) (i : ι) : Prop :=
  ∃ ε > 0, ∀ v : ℂ, ‖v‖ = 1 → ∀ r t : ℝ, |r - 1| < ε →
    ((H.coord i (r • v), t) ∈ X ↔ (H.coord i v, t) ∈ X)

variable {H}

/-- Cutting along the boundary of one hole. -/
theorem exists_isHomologyFinite_cut_hole {X : Set (ℂ × ℝ)} {i : ι} (h : H.IsRadialAt X i)
    (h₁ : ∃ N, IsHomologyFinite ↥(H.partOff X {i}) N) (h₂ : ∃ N, IsHomologyFinite ↥(H.partIn X i) N)
    (h₃ : ∃ N, IsHomologyFinite ↥(H.partOn X i) N) :
    (∃ N, IsHomologyFinite X N) ∧ eulerCharacteristic X =
      eulerCharacteristic ↥(H.partOff X {i}) + eulerCharacteristic ↥(H.partIn X i) -
        eulerCharacteristic ↥(H.partOn X i) := by
  let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := ((H.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ)).symm
  have hg : ∀ p, H.coord i (g p).1 = p.1 ∧ (g p).2 = p.2 := fun p =>
    ⟨(H.coordHomeomorph i).apply_symm_apply p.1, rfl⟩
  have hd : ∀ p : ℂ × ℝ, dist p.1 (H.centre i) = H.radius i * ‖(g p).1‖ := fun p => by
    rw [← H.dist_coord, (hg p).1]
  have hR := H.radius_pos i
  have e1 : H.partOff X {i} = X ∩ g ⁻¹' {p | 1 ≤ ‖p.1‖} := by
    refine ext fun p => and_congr_right fun _ => ?_
    change (∀ j ∈ ({i} : Set ι), ¬dist p.1 (H.centre j) < H.radius j) ↔ 1 ≤ ‖(g p).1‖
    simp only [mem_singleton_iff, forall_eq]
    rw [hd, mul_lt_iff_lt_one_right hR, not_lt]
  have e2 : H.partIn X i = X ∩ g ⁻¹' {p | ‖p.1‖ ≤ 1} := by
    refine ext fun p => and_congr_right fun _ => ?_
    change dist p.1 (H.centre i) ≤ H.radius i ↔ ‖(g p).1‖ ≤ 1
    rw [hd, mul_le_iff_le_one_right hR]
  have e3 : H.partOn X i = X ∩ g ⁻¹' {p | ‖p.1‖ = 1} := by
    refine ext fun p => and_congr_right fun _ => ?_
    change dist p.1 (H.centre i) = H.radius i ↔ ‖(g p).1‖ = 1
    rw [hd, mul_eq_left₀ hR.ne']
  have e : ∀ S : Set (ℂ × ℝ), ↥(X ∩ g ⁻¹' S) ≃ₜ ↥(g '' X ∩ S) := fun S =>
    (g.image _).trans (Homeomorph.setCongr (image_inter_preimage g X S))
  rw [e1] at h₁ ⊢
  rw [e2] at h₂ ⊢
  rw [e3] at h₃ ⊢
  obtain ⟨ε, hε, hX⟩ := h
  have hmem : ∀ w t, (w, t) ∈ g '' X ↔ (H.coord i w, t) ∈ X := fun w t => by
    rw [g.image_eq_preimage_symm]
    rfl
  have := DiskCob3.exists_isHomologyFinite_cut_circle (X := g '' X) hε (fun v hv r t hr => by
    rw [hmem, hmem, hX v hv r t hr]) (h₁.imp fun N hN => hN.of_homeomorph (e _))
    (h₂.imp fun N hN => hN.of_homeomorph (e _)) (h₃.imp fun N hN => hN.of_homeomorph (e _))
  rw [← eulerCharacteristic_eq_of_homeomorph (e _), ← eulerCharacteristic_eq_of_homeomorph (e _),
    ← eulerCharacteristic_eq_of_homeomorph (e _),
    ← eulerCharacteristic_eq_of_homeomorph (g.image X)] at this
  exact this.imp_left fun ⟨N, hN⟩ => ⟨N, hN.of_homeomorph (g.image X).symm⟩

/-- The other holes keep away from a neighbourhood of the closed hole `a`. -/
theorem exists_forall_coord_notMem [Finite ι] (a : ι) : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < 1 + δ → ∀ i ≠ a,
    H.coord a w ∉ closedBall (H.centre i) (H.radius i) := by
  have hF : IsClosed (⋃ i ∈ ({a}ᶜ : Set ι), closedBall (H.centre i) (H.radius i)) :=
    (toFinite _).isClosed_biUnion fun _ _ => isClosed_closedBall
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hF.isOpen_compl.preimage (H.coordHomeomorph a).continuous) fun w hw hw' => by
      obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hw'
      exact disjoint_left.1 (H.pairwise_disjoint hi) hi'
        ((H.coord_mem_closedBall a).2 (mem_closedBall_zero_iff.1 hw))
  rw [thickening_closedBall hδ zero_le_one] at h
  refine ⟨δ, hδ, fun w hw i hi hi' => h (mem_ball_zero_iff.2 (by linarith)) ?_⟩
  exact mem_iUnion₂.2 ⟨i, hi, hi'⟩

/-- **Cutting along the boundaries of the holes.** -/
theorem exists_isHomologyFinite_cut [Fintype ι] {X : Set (ℂ × ℝ)} (h : ∀ i, H.IsRadialAt X i)
    (h₁ : ∃ N, IsHomologyFinite ↥(H.partOff X univ) N)
    (h₂ : ∀ i, ∃ N, IsHomologyFinite ↥(H.partIn X i) N)
    (h₃ : ∀ i, ∃ N, IsHomologyFinite ↥(H.partOn X i) N) :
    (∃ N, IsHomologyFinite X N) ∧ eulerCharacteristic X =
      eulerCharacteristic ↥(H.partOff X univ) +
        ∑ i, (eulerCharacteristic ↥(H.partIn X i) - eulerCharacteristic ↥(H.partOn X i)) := by
  classical
  have key : ∀ s : Finset ι, (∃ N, IsHomologyFinite ↥(H.partOff X (s : Set ι)ᶜ) N) ∧
      eulerCharacteristic ↥(H.partOff X (s : Set ι)ᶜ) = eulerCharacteristic ↥(H.partOff X univ) +
        ∑ i ∈ s, (eulerCharacteristic ↥(H.partIn X i) - eulerCharacteristic ↥(H.partOn X i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, compl_empty, Finset.sum_empty, add_zero]
      exact ⟨h₁, rfl⟩
    | insert a s ha ih =>
      have hdis : ∀ p : ℂ × ℝ, p.1 ∈ closedBall (H.centre a) (H.radius a) → ∀ i ≠ a,
          p.1 ∉ ball (H.centre i) (H.radius i) := fun p hp i hi hp' =>
        disjoint_left.1 (H.pairwise_disjoint hi) (ball_subset_closedBall hp') hp
      have e0 : ∀ p : ℂ × ℝ, p.1 ∈ closedBall (H.centre a) (H.radius a) →
          (p ∈ H.partOff X (↑(insert a s))ᶜ ↔ p ∈ X) := fun p hp => and_iff_left fun i hi =>
        hdis p hp i fun h => hi (h.symm ▸ Finset.mem_coe.2 (Finset.mem_insert_self a s))
      have e1 : H.partOff (H.partOff X (↑(insert a s))ᶜ) {a} = H.partOff X (s : Set ι)ᶜ := by
        ext p
        refine ⟨fun hp => ⟨hp.1.1, fun i hi => ?_⟩, fun hp => ⟨⟨hp.1, fun i hi => hp.2 i ?_⟩, ?_⟩⟩
        · by_cases hia : i = a
          · exact hp.2 i hia
          · exact hp.1.2 i (by simpa [hia] using hi)
        · exact fun h => hi (Finset.mem_insert_of_mem h)
        · rintro i rfl
          exact hp.2 i ha
      have e2 : H.partIn (H.partOff X (↑(insert a s))ᶜ) a = H.partIn X a :=
        ext fun p => and_congr_left (e0 p)
      have e3 : H.partOn (H.partOff X (↑(insert a s))ᶜ) a = H.partOn X a :=
        ext fun p => and_congr_left fun hp => e0 p (sphere_subset_closedBall hp)
      have := exists_isHomologyFinite_cut_hole (H := H) (X := H.partOff X (↑(insert a s))ᶜ) (i := a)
        ?_ (e1 ▸ ih.1) (e2 ▸ h₂ a) (e3 ▸ h₃ a)
      · rw [e1, e2, e3] at this
        refine ⟨this.1, this.2.trans ?_⟩
        rw [ih.2, Finset.sum_insert ha]
        ring
      · obtain ⟨ε, hε, hX⟩ := h a
        obtain ⟨δ, hδ, hδ'⟩ := H.exists_forall_coord_notMem a
        have e4 : ∀ w : ℂ, ‖w‖ < 1 + δ → ∀ t : ℝ,
            ((H.coord a w, t) ∈ H.partOff X (↑(insert a s))ᶜ ↔ (H.coord a w, t) ∈ X) :=
          fun w hw t => and_iff_left fun i hi hi' => hδ' w hw i
            (fun h => hi (h.symm ▸ Finset.mem_coe.2 (Finset.mem_insert_self a s)))
            (ball_subset_closedBall hi')
        refine ⟨min ε δ, lt_min hε hδ, fun v hv r t hr => ?_⟩
        rw [lt_min_iff] at hr
        have hrv : ‖r • v‖ < 1 + δ := by
          rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
          linarith [abs_sub_abs_le_abs_sub r 1, abs_one (α := ℝ)]
        rw [e4 _ hrv, e4 _ (by linarith), hX v hv r t hr.1]
  have h1 : H.partOff X ((Finset.univ : Finset ι) : Set ι)ᶜ = X := by simp [partOff]
  have := key Finset.univ
  rwa [h1] at this

end BarNatan.HoledDisc

end

/-
Standing born pictures in the cone over a tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictures
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped

/-!
# Standing born pictures

The points of a born picture forget the directions of the parallels.  A picture that stands still
at a time of the birth, its places in the closed disc, is collared in the cone over the tube: near
the inner sphere it has the parallels only, and near the outer one the arc has reached its ends.

## Main results

* `Lasagna.Shape.carrier_bornPicture_congr`: the points forget the directions.
* `Lasagna.Diagram.isTubularShell_of_bornPicture`: standing pictures are collared in the cone.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {σ : Type}
  {cmp : σ → Fin m} {dir dir' : σ → ℝ} {W : σ → ℝ → ℂ} {i : Fin m} {Γ : ℝ → ℝ → ℂ}
  {s₀ r ε c : ℝ} {φ : ℝ → ℝ}

/-- The points of an arc. -/
theorem Shape.mem_carrier_arc {M : ℝ → ℝ × ℂ} {J : Set ℝ} {y : E4} :
    y ∈ carrier T (arc i M J) ↔ ∃ u ∈ J, ∃ t, y = shellMap T i ((M u).1, t, (M u).2) := by
  constructor
  · rintro ⟨_, _, _, ⟨u, hu, s, -, e⟩, t, rfl⟩
    cases e
    exact ⟨u, hu, t, rfl⟩
  · rintro ⟨u, hu, t, rfl⟩
    exact ⟨_, _, _, ⟨u, hu, 1, one_pos, rfl⟩, t, rfl⟩

/-- The annuli of parallels have the same points for all directions. -/
theorem Shape.carrier_motionShape_congr (h : IsMotion cmp dir W) (h' : IsMotion cmp dir' W)
    (hr : r < 1) (hφ : ContDiff ℝ ∞ φ) :
    carrier T (motionShape cmp dir' W r φ) = carrier T (motionShape cmp dir W r φ) :=
  Set.ext fun _ => (mem_carrier_motionShape h' hr hφ).trans (mem_carrier_motionShape h hr hφ).symm

/-- **The points of a born picture forget the directions.** -/
theorem Shape.carrier_bornPicture_congr (h : IsBornMotion cmp dir W i Γ s₀)
    (h' : IsBornMotion cmp dir' W i Γ s₀) (hr : r < 1) (hφ : ContDiff ℝ ∞ φ) :
    carrier T (bornPicture cmp dir' W i Γ r ε c φ) =
      carrier T (bornPicture cmp dir W i Γ r ε c φ) := by
  simp only [bornPicture, carrier_union, carrier_motionShape_congr h.motion h'.motion hr hφ]

open Shape in
/-- **Standing born pictures** with places in the closed disc are collared in the cone over the
tube. -/
theorem Diagram.isTubularShell_of_bornPicture (h : IsBornMotion cmp dir W i Γ s₀) {y : ℝ}
    (hW : ∀ a, ‖W a y‖ ≤ 1) (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ y t‖ ≤ 1) (hε : 0 < ε)
    (hε' : ε < 1 / 4) {K K' : SphereLink}
    (hK : IsPlaced T K cmp (fun a => W a y) dir)
    (hK' : IsPlaced T K' (pairComp cmp i) (fun a => pairPath W Γ a y) (pairDir dir))
    {D : Diagram (fun _ : Unit => K) K'} (hb : ∀ q, (D.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hD : D.surface.HasShape T (bornPicture cmp dir W i Γ (1 / 2) ε 1 fun _ => y)) :
    D.IsTubularShell T := by
  obtain ⟨hE1, hE⟩ := bornEnd_spec one_pos le_rfl
  rw [one_mul] at hE
  have htime : ∀ w, bornTime ε w ∈ Icc (0 : ℝ) 1 := fun w => by
    rcases le_total w (1 / 2) with hw | hw
    · have := (bornTime_bounds hε hε').1 hw
      exact ⟨this.1, this.2.trans (max_le (by linarith) (by norm_num))⟩
    · have := (bornTime_bounds hε hε').2 hw
      exact ⟨le_trans (le_min (by linarith) (by norm_num)) this.1, this.2⟩
  have hmem : ∀ (u : ℝ) (p : S3), u ∈ Icc (1 / 2 : ℝ) 1 →
      (u • (p : E4) ∈ D.surface.carrier ↔ (∃ a, ∃ t : ℝ, p = T (cmp a) (t, W a y)) ∨
        ∃ v, bornHeight v = u ∧ ∃ t : ℝ, p = T i (t, Γ y (bornTime ε v))) := fun u p hu => by
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hcan : ∀ {q : S3} {ρ : ℝ}, 0 ≤ ρ → u • (p : E4) = ρ • (q : E4) → u = ρ ∧ p = q :=
      fun {q ρ} hρ e => by
        have e' := congrArg norm e
        rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
          Real.norm_of_nonneg (by linarith [hu.1]), Real.norm_of_nonneg hρ] at e'
        subst e'
        exact ⟨rfl, Subtype.ext (smul_right_injective E4 hu0 e)⟩
    rw [hD.carrier_eq, bornPicture, carrier_union, mem_union,
      mem_carrier_motionShape h.motion (by norm_num) contDiff_const, mem_carrier_arc]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨a, ρ, hρ, t, e⟩
      exact ⟨a, t, (hcan (by linarith [hρ.1]) e).2⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨a, u, hu, t, rfl⟩
    · rintro ⟨v, -, t, e⟩
      simp only [movingCurve, one_mul] at e
      obtain ⟨e₁, e₂⟩ := hcan (q := T i (t, Γ y (bornTime ε (1 - v))))
        (by linarith [le_bornHeight (1 - v)]) e
      exact ⟨1 - v, e₁.symm, t, e₂⟩
    · rintro ⟨v, rfl, t, rfl⟩
      refine ⟨1 - v, (mem_bornInterval one_pos le_rfl _).2 ?_, t, ?_⟩
      · rw [sub_sub_cancel, one_mul]; exact hu.2
      · simp only [movingCurve, one_mul, sub_sub_cancel]
        rfl
  set η := 1 - bornHeight (1 - ε) with hη
  have hη0 : 0 < η := by
    have := strictMonoOn_bornHeight (show 1 / 2 ≤ 1 - ε by linarith)
      (show 1 / 2 ≤ bornEnd 1 by linarith) (by linarith)
    linarith
  refine ⟨fun p _ => hb p, ⟨1 / 5, by norm_num, fun p u hu => ?_⟩,
    ⟨min (η / 2) (1 / 4), lt_min (by linarith) (by norm_num), fun p u hu => ?_⟩, fun z hz => ?_⟩
  · rw [hmem u p ⟨hu.1, by linarith [hu.2]⟩, hK.carrier_eq]
    refine ⟨fun h => h.resolve_right ?_, .inl⟩
    rintro ⟨v, rfl, -⟩
    linarith [le_bornHeight v, hu.2]
  · have hu' : u ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [min_le_right (η / 2) (1 / 4), hu.1], hu.2⟩
    have hlow : 1 - η < u := by linarith [min_le_left (η / 2) (1 / 4), hu.1]
    rw [hmem u p hu', hK'.carrier_eq]
    constructor
    · rintro (⟨a, t, rfl⟩ | ⟨v, rfl, t, rfl⟩)
      · exact ⟨.inl a, t, rfl⟩
      · rcases le_or_gt v ε with hv | hv
        · exact ⟨.inr true, t, by rw [bornTime_of_le hε hε' hv]; rfl⟩
        rcases le_or_gt (1 - ε) v with hv' | hv'
        · exact ⟨.inr false, t, by rw [bornTime_of_ge hε hv']; rfl⟩
        refine absurd hlow (not_lt.2 ?_)
        rw [hη, sub_sub_cancel]
        rcases le_total (1 / 2) v with h2 | h2
        · exact strictMonoOn_bornHeight.monotoneOn h2 (show 1 / 2 ≤ 1 - ε by linarith) hv'.le
        · rw [← bornHeight_one_sub v]
          exact strictMonoOn_bornHeight.monotoneOn (show 1 / 2 ≤ 1 - v by linarith)
            (show 1 / 2 ≤ 1 - ε by linarith) (by linarith)
    · rintro ⟨a | b, t, rfl⟩
      · exact .inl ⟨a, t, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (show 1 - ε ≤ bornEnd 1 by linarith)
          contDiff_bornHeight.continuous.continuousOn (show u ∈ Icc _ _ from
            ⟨by linarith, hu.2.trans hE.ge⟩)
        cases b
        · exact .inr ⟨v, rfl, t, by rw [bornTime_of_ge hε hv.1]; rfl⟩
        · refine .inr ⟨1 - v, bornHeight_one_sub v, t, ?_⟩
          rw [bornTime_of_le hε hε' (by linarith [hv.1])]
          rfl
  · rw [hD.carrier_eq, bornPicture, carrier_union, mem_union,
      mem_carrier_motionShape h.motion (by norm_num) contDiff_const, mem_carrier_arc] at hz
    obtain ⟨a, ρ, hρ, t, rfl⟩ | ⟨v, -, t, rfl⟩ := hz
    · refine ⟨cmp a, t, _, hW a, ?_⟩
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])]
    · refine ⟨i, t, _, hΓ _ (htime (1 - v)), ?_⟩
      simp only [movingCurve, one_mul]
      show bornHeight (1 - v) • (T i (t, _) : E4) = ‖bornHeight (1 - v) • (T i (t, _) : E4)‖ • _
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (by linarith [le_bornHeight (1 - v)])]

end Lasagna

end

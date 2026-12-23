/-
What a move at the cuts keeps of a front picture, and where it may act.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CutMoved
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairLevels

/-!
# Lines through a move at the cuts

A move at the cuts keeps the heights, the order across at every height and, of two points at one
place in front, which is nearer the viewer.  A diagram moved by it, with framings kept to the
viewer, shows the images of the paths of the first.  For stairs the move can rest near the turns,
the levels between the pieces and the coupons of the runs.

## Main results

* `FurtherProofs.Orbifold.cutMove_lt_iff`, `cutMove_front`: the orders that are kept.
* `FurtherProofs.Orbifold.ShowsPath.cutMoved`: the shown paths.
* `FurtherProofs.Orbifold.StairPicture.exists_cutTimes`: the times in which a move may act.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {β ξ : ℝ × ℝ → ℝ}

/-- **A move at the cuts keeps the order across** at every height. -/
theorem cutMove_lt_iff (hξ : Differentiable ℝ ξ) (hslope : ∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0))
    {p q : ℝ × ℝ × ℝ} (h : p.2.2 = q.2.2) :
    (cutMove β ξ 1 p).2.1 < (cutMove β ξ 1 q).2.1 ↔ p.2.1 < q.2.1 := by
  have e : ∀ y : ℝ × ℝ × ℝ, (cutMove β ξ 1 y).2.1 = y.2.1 + 1 * ξ (y.2.1, y.2.2) := fun _ => rfl
  rw [e, e, h]
  exact (strictMono_slide hξ hslope (right_mem_Icc.2 zero_le_one) _).lt_iff_lt

/-- **It keeps which of two points at one place is nearer the viewer.** -/
theorem cutMove_front {p q : ℝ × ℝ × ℝ} (h : p.2 = q.2) :
    (cutMove β ξ 1 p).1 < (cutMove β ξ 1 q).1 ↔ p.1 < q.1 := by
  simp [cutMove, h]

/-- Where the two functions vanish nearby a move is none. -/
theorem cutMove_eventuallyEq {p : ℝ × ℝ × ℝ} (hβ : β =ᶠ[𝓝 p.2] 0) (hξ : ξ =ᶠ[𝓝 p.2] 0) :
    cutMove β ξ 1 =ᶠ[𝓝 p] id := by
  filter_upwards [(continuous_snd.tendsto p).eventually hβ,
    (continuous_snd.tendsto p).eventually hξ] with y h₁ h₂
  simp [cutMove, h₁, h₂]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D E : Diagram A B} {F : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}

/-- **The image of a shown path is shown** by the moved diagram. -/
theorem ShowsPath.cutMoved (hE : E.shape = Shape.mk D.graph D.colouring
      (fun r s => cutMove β ξ 1 (D.strand r s)) F (fun c q => cutMove β ξ 1 (D.plaque c q)))
    (hβ : ContDiff ℝ ∞ β) (hξ : ContDiff ℝ ∞ ξ) (hslope : ∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0))
    (hview : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, IsToViewer (deriv (D.strand r) s) (D.framing r s) →
      IsToViewer (deriv ((E.ofShape _ hE).strand r) s) (F r s))
    {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : ShowsPath D.figure X d γ I) :
    ShowsPath (E.ofShape _ hE).figure X d (cutMove β ξ 1 ∘ γ) I := by
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hξd : Differentiable ℝ ξ := hξ.differentiable (by simp)
  have hΦ : ContDiff ℝ ∞ (cutMove β ξ 1) :=
    (contDiff_fst.add (contDiff_const.mul (hβ.comp contDiff_snd))).prodMk
      ((contDiff_snd.fst.add (contDiff_const.mul (hξ.comp contDiff_snd))).prodMk
        contDiff_snd.snd)
  intro t ht
  obtain ⟨hγ, hne, -⟩ := h t ht
  obtain ⟨r, s, hs, e, hX, -, hv, κ, hκ, hd⟩ := exists_strand_of_shows h ht
  have hd' : deriv (cutMove β ξ 1 ∘ γ) t = fderiv ℝ (cutMove β ξ 1) (γ t) (deriv γ t) :=
    fderiv_comp_deriv t (hΦ.differentiable (by simp) _) (hγ.differentiableAt (by simp))
  have hE' : deriv ((E.ofShape _ hE).strand r) s = κ • deriv (cutMove β ξ 1 ∘ γ) t := by
    show deriv (fun v => cutMove β ξ 1 (D.strand r v)) s = _
    rw [hd', ← map_smul, ← hd, ← e]
    exact fderiv_comp_deriv s (hΦ.differentiable (by simp) _)
      ((D.strand_contDiff r).differentiable (by simp) _)
  have hκ0 : κ ≠ 0 := fun h0 => by simp [h0] at hκ
  have hview' : IsToViewer (deriv (cutMove β ξ 1 ∘ γ) t) (F r s) := by
    have := (hview r s hs hv).combine (a := κ⁻¹) 0 (inv_ne_zero hκ0) one_pos
    rwa [hE', smul_smul, inv_mul_cancel₀ hκ0, one_smul, one_smul, zero_smul, add_zero] at this
  refine ⟨hΦ.contDiffAt.comp t hγ, ?_, F r s, hview', r, s, hs,
    (outward d * outward (D.graph.dir r) * κ)⁻¹, inv_pos.2 hκ, 1, one_pos, 0, ?_⟩
  · rw [hd']
    exact snd_ne_zero_map (keepsViewer_cutMove hβd hξd (hslope _)) hne
  · show (_, _, _, _) = ((E.ofShape _ hE).strand r s,
      ((outward d * outward (D.graph.dir r) * κ)⁻¹ * outward (D.graph.dir r)) •
        deriv ((E.ofShape _ hE).strand r) s,
      (1 : ℝ) • F r s + (0 : ℝ) • deriv ((E.ofShape _ hE).strand r) s, D.colouring.ribbon r)
    rw [hE', hX, one_smul, zero_smul, add_zero, smul_smul,
      show (E.ofShape _ hE).strand r s = cutMove β ξ 1 (γ t) from
        congrArg (cutMove β ξ 1) e]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show outward d • _ = _ • deriv (cutMove β ξ 1 ∘ γ) t
    congr 1
    have hd0 : outward (D.graph.dir r) ≠ 0 := by cases D.graph.dir r <;> simp [outward]
    have hd2 : outward d * outward d = 1 := by cases d <;> simp [outward]
    have hd1 : outward d ≠ 0 := left_ne_zero_of_mul (ne_of_eq_of_ne hd2 one_ne_zero)
    field_simp
    linear_combination hd2

/-- **The times in which a move may act**: about the cuts and the middle, off the turns, off the
levels between the pieces of the runs and off the coupons of the runs. -/
theorem StairPicture.exists_cutTimes {g : ℕ} {T : C} {sl : Fin g → C}
    {coupon : RegionIndex g → Bool → Arrow C} (P : StairPicture D.figure T sl coupon) :
    ∃ U : Set ℝ, IsOpen U ∧ (∀ m, P.cut m ∈ U) ∧ Icc (P.cut 1) (P.cut 2) ⊆ U ∧
      (∀ h i, ∀ t ∈ Icc (0 : ℝ) 1, (P.apex h i t).2.2 ∉ U) ∧
      (∀ h i m, 0 < m → m ≤ (regionOrder g).length → P.step h i m ∉ U) ∧
      ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ U →
        ∀ q' ∈ unitSquare, (D.plaque c q').2.2 ∈ Ioo (P.cut 1) (P.cut 2) := by
  set K₁ : Set ℝ := ⋃ p : Bool × Fin 2, (fun t => (P.apex p.1 p.2 t).2.2) '' Icc (0 : ℝ) 1
  set K₂ : Set ℝ := ⋃ p : Bool × Fin 2 × Fin (regionOrder g).length,
    {P.step p.1 p.2.1 (p.2.2 + 1)}
  set K₃ : Set ℝ := ⋃ c : {c // ∃ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Ioo (P.cut 1) (P.cut 2)},
    (fun q => (D.plaque c.1 q).2.2) '' unitSquare
  have hK : IsClosed (K₁ ∪ K₂ ∪ K₃) :=
    ((isClosed_iUnion_of_finite fun p => (isCompact_Icc.image_of_continuousOn
      fun t ht => ((P.apex_shows p.1 p.2 t ht).1.continuousAt.snd.snd).continuousWithinAt
        ).isClosed).union (isClosed_iUnion_of_finite fun _ => isClosed_singleton)).union
      (isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c.1).continuous.snd.snd).isClosed)
  have hlen := regionOrder_length_pos g
  have c12 := P.cut_mono (show (1 : Fin 4) < 2 by decide)
  -- beyond the nearest level of a run there is no cut and nothing of the middle
  have beyond : ∀ {z : ℝ} (h : Bool) (i : Fin 2),
      outward h * P.step h i 0 < outward h * z →
      (i = 0 → outward h * z < outward h * P.step h 1 0) →
      (∀ m, P.cut m ≠ z) ∧ z ∉ Icc (P.cut 1) (P.cut 2) := fun {z} h i h₁ h₂ => by
    refine ⟨fun m e => ?_, fun hz => ?_⟩
    · obtain ⟨h', i', em, -⟩ : ∃ h' i', P.cut m = P.step h' i' 0 ∧ True := by
        fin_cases m
        exacts [⟨false, 1, by simp [P.step_zero], trivial⟩,
          ⟨false, 0, by simp [P.step_zero], trivial⟩, ⟨true, 0, by simp [P.step_zero], trivial⟩,
          ⟨true, 1, by simp [P.step_zero], trivial⟩]
      obtain ⟨rfl, rfl⟩ := P.layer_eq (e.symm.trans em) h₁.le h₂
      rw [← em, e] at h₁
      exact lt_irrefl _ h₁
    · have := (P.inner_le h i).trans_lt h₁
      rw [P.step_zero] at this
      cases h <;> simp [outward] at this <;> linarith [hz.1, hz.2]
  have hdisj : ∀ z ∈ K₁ ∪ K₂ ∪ K₃, (∀ m, P.cut m ≠ z) ∧ z ∉ Icc (P.cut 1) (P.cut 2) := by
    rintro z ((hz | hz) | hz)
    · obtain ⟨⟨h, i⟩, t, ht, rfl⟩ := mem_iUnion.1 hz
      refine beyond h i ((P.step_lt_step h i hlen le_rfl).trans_le (P.apex_height h i ht))
        fun h0 => ?_
      subst h0
      have hb := ((P.apex_shape h 0).2.2.1 t ht).2.2.2
      rw [P.step_zero h 1]
      cases h <;> simpa using hb
    · obtain ⟨⟨h, i, m⟩, rfl⟩ := mem_iUnion.1 hz
      refine beyond h i (P.step_lt_step h i (Nat.succ_pos _) m.2) fun h0 => ?_
      subst h0
      exact (P.step_mono h 0 m.2 le_rfl).trans_lt (P.last_lt h)
    · obtain ⟨⟨c, q₀, hq₀, hnot⟩, q, hq, rfl⟩ := mem_iUnion.1 hz
      rcases P.boxes _ (show (unitSquare.domRestrict (D.plaque c),
        Arrow.mk (D.colouring.coupon c)) ∈ D.figure.2 from ⟨c, rfl⟩) with
        hmid | ⟨h, x, m, -, -, hb⟩
      · exact absurd (hmid ⟨q₀, hq₀⟩) hnot
      · have hm := (hb ⟨q, hq⟩).2.2
        change (D.plaque c q).2.2 ∈ _ at hm
        rw [(mem_band_iff (P.step_lt h (layerOf x) m m.2)).1] at hm
        refine beyond h (layerOf x)
          ((P.step_mono h (layerOf x) (Nat.zero_le _) m.2.le).trans_lt hm.1) fun h0 => ?_
        rw [h0] at hm
        exact hm.2.trans ((P.step_mono h 0 (Nat.succ_le_of_lt m.2) le_rfl).trans_lt (P.last_lt h))
  refine ⟨(K₁ ∪ K₂ ∪ K₃)ᶜ, hK.isOpen_compl, fun m hm => (hdisj _ hm).1 m rfl,
    fun z hz hm => (hdisj z hm).2 hz, fun h i t ht hU => hU (.inl (.inl ?_)),
    fun h i m hm hle hU => hU (.inl (.inr ?_)), fun c q hq hU q' hq' => ?_⟩
  · exact mem_iUnion.2 ⟨(h, i), t, ht, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact mem_iUnion.2 ⟨(h, i, ⟨m, hle⟩), rfl⟩
  · by_contra hn
    exact hU (.inr (mem_iUnion.2 ⟨⟨c, q', hq', hn⟩, q, hq, rfl⟩))

end FurtherProofs.Orbifold

end

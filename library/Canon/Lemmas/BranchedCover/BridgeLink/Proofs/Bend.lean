/-
A lower arc of bridge data pushed across a kite.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.BranchedCover.BridgeLink.Proofs.Lifts
import Canon.Lemmas.Jordan.ArcEnds
import Canon.Lemmas.Knot.SphereBridge

/-!
# Bending a lower arc

Two families of bridge data with the same upper arcs whose lower arcs differ in one only, a
segment for the one and the two sides of a tent over it for the other in some coordinates of the
plane, have links carried to each other by a homeomorphism of the sphere, when the other lower
arcs avoid a kite about the segment.

## Main results

* `BranchedCover.BridgeLink.coarseEquivalent_bend`: the links correspond.
-/

open Set Metric Diagram BranchedCover.BridgeModel

noncomputable section

namespace BranchedCover.BridgeLink

/-- The open kite between `(±1, 0)`, `(0, -w)` and `(0, c + w)`. -/
def kite (c w : ℝ) : Set ℂ :=
  {z | -(w * tentHeight z.re) < z.im ∧ z.im < (c + w) * tentHeight z.re}

/-- The coordinates of a point of the plane as a complex number. -/
abbrev ofPlane (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm p

theorem ofPlane_toPlane (z : ℂ) : ofPlane (toPlane z) = z :=
  Complex.equivRealProdCLM.symm_apply_apply z

theorem liftPlane_symm_atHeight (e : ℂ ≃ₜ ℂ) (z : ℂ) (t : ℝ) :
    (liftPlane e).symm (atHeight (toPlane z) t) = atHeight (toPlane (e.symm z)) t := by
  rw [Homeomorph.symm_apply_eq, liftPlane_atHeight, Homeomorph.apply_symm_apply]

theorem atHeight_neg_tent (u : ℝ) : (atHeight (u, 0) (-(tentHeight u / 4))) =
    atHeight (toPlane (u : ℂ)) (-(tentHeight u / 4)) := by
  simp [toPlane]

variable {n : ℕ}

/-- The link with the bridge below the arc `i` at the heights of a tent and the others unchanged. -/
def tentLink (B : BridgeData n) (i : Fin n) (φ : ℂ ≃ₜ ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun z => atHeight (toPlane z) (verticalHeight B z)) '' (⋃ j, B.upper j) ∪
    ((fun z => atHeight (toPlane z) (-verticalHeight B z)) '' (⋃ j ∈ {j | j ≠ i}, B.lower j) ∪
      (fun z => atHeight (toPlane z) (-(tentHeight (φ.symm z).re / 4))) '' B.lower i)

/-- The vertical link is carried to the one with a tent below an arc. -/
theorem exists_homeomorph_tentLink (B : BridgeData n)
    (hfin : ((⋃ j, B.upper j) ∩ ⋃ j, B.lower j).Finite) (i : Fin n) (φ : ℂ ≃ₜ ℂ)
    (hends : ∀ b, tentHeight (φ.symm (B.lowerEnd i b)).re = 0) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Φ '' verticalLink B = tentLink B i φ := by
  classical
  set h : ℂ → ℝ := verticalHeight B
  set g : ℂ → ℝ := fun z => if z ∈ B.lower i then -(tentHeight (φ.symm z).re / 4) else -h z
    with hgdef
  have htent : Continuous fun z => -(tentHeight (φ.symm z).re / 4) := by
    have := φ.symm.continuous
    unfold tentHeight
    fun_prop
  have hh : Continuous h := continuous_verticalHeight B
  have hother : ∀ j, j ≠ i → ∀ z ∈ B.lower j, g z = -h z := fun j hj z hz =>
    if_neg fun hzi => disjoint_left.1 (B.disjoint_lower hj) hz hzi
  have hg : ContinuousOn g (⋃ j, B.lower j) := by
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun j => (B.isArc_lower j).isCompact.isClosed) fun j => ?_
    by_cases hj : j = i
    · exact htent.continuousOn.congr fun z hz => if_pos (hj ▸ hz)
    · exact hh.neg.continuousOn.congr fun z hz => hother j hj z hz
  have hn : 0 < n := i.pos
  have hend : ∀ z, h z = 0 → g z = 0 := fun z hz => by
    by_cases hzi : z ∈ B.lower i
    · obtain ⟨k, b, rfl⟩ := (verticalHeight_eq_zero_iff B hn z).1 hz
      obtain ⟨⟨j, b'⟩, e⟩ := B.ends_eq.le ⟨(k, b), rfl⟩
      simp only at e
      obtain rfl : j = i := by
        by_contra hj
        refine disjoint_left.1 (B.disjoint_lower hj) ?_ hzi
        rw [← e]
        cases b'
        exacts [(B.isArc_lower j).left_mem, (B.isArc_lower j).right_mem]
      rw [hgdef]; dsimp only; rw [if_pos hzi, ← e, hends, zero_div, neg_zero]
    · simp [hgdef, if_neg hzi, hz]
  have hgle : ∀ z, g z ≤ 0 := fun z => by
    simp only [hgdef]
    split_ifs
    · linarith [show 0 ≤ tentHeight (φ.symm z).re from le_max_left _ _]
    · linarith [verticalHeight_nonneg B z]
  have hU : ∀ s : Set ℂ, IsCompact s → IsCompact (toPlane '' s) := fun s hs =>
    hs.image continuous_toPlane
  have hc : ∀ {f : ℂ → ℝ} {s : Set ℂ}, ContinuousOn f s →
      ContinuousOn (fun p => f (ofPlane p)) (toPlane '' s) := fun hf =>
    hf.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
      (by rintro _ ⟨z, hz, rfl⟩; rwa [ofPlane_toPlane])
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_sheets
    (U := fun b => toPlane '' bif b then ⋃ j, B.upper j else ⋃ j, B.lower j)
    (h := fun b p => bif b then h (ofPlane p) else -h (ofPlane p))
    (g := fun b p => bif b then h (ofPlane p) else g (ofPlane p))
    (fun b => by
      cases b
      exacts [hU _ (isCompact_iUnion fun j => (B.isArc_lower j).isCompact),
        hU _ (isCompact_iUnion fun j => (B.isArc_upper j).isCompact)])
    (fun b => by cases b; exacts [hc hh.neg.continuousOn, hc hh.continuousOn])
    (fun b => by cases b; exacts [hc hg, hc hh.continuousOn])
    ((hfin.image toPlane).subset fun p hp => by
      obtain ⟨⟨z, hz, rfl⟩, ⟨z', hz', e⟩⟩ := hp.1
      obtain rfl := Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
      exact ⟨z', ⟨hz, hz'⟩, rfl⟩)
    (by
      rintro _ ⟨⟨z, -, rfl⟩, -⟩
      simp only [cond_true, cond_false, ofPlane_toPlane]
      rcases (verticalHeight_nonneg B z).eq_or_lt with e | e
      · left
        exact ⟨by linarith, by linarith [hend z e.symm]⟩
      · exact Or.inr ⟨by linarith, by linarith [hgle z]⟩)
  refine ⟨Φ, ?_⟩
  simp only [cond_true, cond_false, image_image, ofPlane_toPlane] at hΦ
  rw [verticalLink, tentLink]
  refine hΦ.trans (congrArg₂ _ rfl ?_)
  have hsplit : (⋃ j, B.lower j) = (⋃ j ∈ {j | j ≠ i}, B.lower j) ∪ B.lower i := by
    refine Subset.antisymm (iUnion_subset fun j z hz => ?_)
      (union_subset (iUnion₂_subset fun j _ => subset_iUnion _ j) (subset_iUnion _ i))
    by_cases hj : j = i
    exacts [Or.inr (hj ▸ hz), Or.inl (mem_iUnion₂.2 ⟨j, hj, hz⟩)]
  rw [hsplit, image_union]
  refine congrArg₂ _ (image_congr fun z hz => ?_) (image_congr fun z hz => ?_)
  · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    rw [hother j hj z hz]
  · simp only [hgdef, if_pos hz]

/-- **The bend.**  Replacing a segment among the lower arcs by a tent over it keeps the link, when
the other lower arcs avoid the kite. -/
theorem coarseEquivalent_bend {B B' : BridgeData n} (hu : B'.upper = B.upper)
    (hue : B'.upperEnd = B.upperEnd) (i : Fin n) (hlow : ∀ j, j ≠ i → B'.lower j = B.lower j)
    (φ : ℂ ≃ₜ ℂ) {c w : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hi : B.lower i = (fun u : ℝ => φ u) '' Icc (-1) 1)
    (hi' : B'.lower i = (fun u : ℝ => φ ⟨u, c * tentHeight u⟩) '' Icc (-1) 1)
    (havoid : ∀ j, j ≠ i → Disjoint (B.lower j) (φ '' kite c w))
    (hfin : ((⋃ j, B.upper j) ∩ ⋃ j, B.lower j).Finite)
    (hfin' : ((⋃ j, B'.upper j) ∩ ⋃ j, B'.lower j).Finite) :
    Knot.CoarseEquivalent B.carrier B'.carrier := by
  have hzero : tentHeight 1 = 0 ∧ tentHeight (-1) = 0 := by norm_num [tentHeight]
  have key : ∀ (C : BridgeData n) (γ : ℝ → ℂ), Continuous γ → InjOn γ (Icc (-1) 1) →
      C.lower i = (fun u => φ (γ u)) '' Icc (-1) 1 → (∀ u, (γ u).re = u) →
      ∀ b, tentHeight (φ.symm (C.lowerEnd i b)).re = 0 := by
    intro C γ hγ hinj hCi hre b
    have harc : Jordan.IsArc (C.lower i) (φ (γ (-1))) (φ (γ 1)) := by
      rw [hCi]
      exact Jordan.IsArc.of_Icc (by norm_num) (φ.continuous.comp hγ).continuousOn
        (φ.injective.comp_injOn hinj)
    cases b
    · rcases (C.isArc_lower i).left_eq_or harc with e | e <;>
        simp [e, hre, hzero]
    · rcases (C.isArc_lower i).right_eq_or harc with e | e <;>
        simp [e, hre, hzero]
  have hcont : Continuous fun u : ℝ => (⟨u, c * tentHeight u⟩ : ℂ) := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk ?_)
    unfold tentHeight
    fun_prop
  obtain ⟨Φ₁, hΦ₁⟩ := exists_homeomorph_tentLink B hfin i φ (key B (fun u => (u : ℂ))
    Complex.continuous_ofReal Complex.ofReal_injective.injOn hi Complex.ofReal_re)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_homeomorph_tentLink B' hfin' i φ (key B' _ hcont
    (fun a _ b _ e => congrArg Complex.re e) hi' fun _ => rfl)
  obtain ⟨T, hT0, hTout, hT⟩ := exists_homeomorph_tent hc hw
  set Φ := ((liftPlane φ).symm.trans T).trans (liftPlane φ)
  have hΦfix : ∀ z t, 0 ≤ t ∨ φ.symm z ∉ kite c w →
      Φ (atHeight (toPlane z) t) = atHeight (toPlane z) t := by
    intro z t hzt
    show liftPlane φ (T ((liftPlane φ).symm _)) = _
    rw [liftPlane_symm_atHeight]
    have hfix : T (atHeight (toPlane (φ.symm z)) t) = atHeight (toPlane (φ.symm z)) t := by
      rcases hzt with ht | hk
      · exact hT0 _ ht
      · refine hTout _ ?_
        simp only [kite, mem_ofPred_eq, not_and_or, not_lt] at hk
        exact hk
    rw [hfix, liftPlane_atHeight, Homeomorph.apply_symm_apply]
  have hP : B'.points = B.points := by rw [BridgeData.points, BridgeData.points, hue]
  have hh : verticalHeight B' = verticalHeight B := funext fun z => by
    rw [verticalHeight, verticalHeight, hP]
  have hmid : Φ '' tentLink B i φ = tentLink B' i φ := by
    rw [tentLink, tentLink, image_union, image_union, hu, hh, image_image, image_image,
      image_image, hi, hi', image_image, image_image]
    refine congrArg₂ _ (image_congr fun z _ => hΦfix z _ (Or.inl (verticalHeight_nonneg B z)))
      (congrArg₂ _ ?_ (image_congr fun u _ => ?_))
    · rw [show (⋃ j ∈ {j | j ≠ i}, B'.lower j) = ⋃ j ∈ {j | j ≠ i}, B.lower j from
        iUnion₂_congr fun j hj => hlow j hj]
      refine image_congr fun z hz => hΦfix z _ (Or.inr fun hk => ?_)
      obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
      exact disjoint_left.1 (havoid j hj) hz ⟨_, hk, φ.apply_symm_apply z⟩
    · show liftPlane φ (T ((liftPlane φ).symm _)) = _
      rw [liftPlane_symm_atHeight, φ.symm_apply_apply, φ.symm_apply_apply, Complex.ofReal_re]
      show liftPlane φ (T _) = _
      rw [← atHeight_neg_tent, hT]
      exact liftPlane_atHeight φ ⟨u, c * tentHeight u⟩ _
  obtain ⟨Ψ, hΨ⟩ := Knot.exists_homeomorph_sphere_image_stereoInv (T := verticalLink B)
    (U := verticalLink B') ((Φ₁.trans Φ).trans Φ₂.symm) <| by
      show (fun x => Φ₂.symm (Φ (Φ₁ x))) '' _ = _
      rw [← image_image Φ₂.symm, ← image_image Φ, hΦ₁, hmid, ← hΦ₂, image_image]
      simp
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_homeomorph_verticalLink B
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_homeomorph_verticalLink B'
  refine ⟨(Ψ₀.symm.trans Ψ).trans Ψ₁, ?_⟩
  show (fun x => Ψ₁ (Ψ (Ψ₀.symm x))) '' _ = _
  rw [← image_image Ψ₁, ← image_image Ψ, ← hΨ₀, image_image Ψ₀.symm]
  simp [hΨ, hΨ₁]

end BranchedCover.BridgeLink

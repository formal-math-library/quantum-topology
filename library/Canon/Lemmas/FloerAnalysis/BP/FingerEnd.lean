/-
A straight finger diagram is joined by moves to the free stabilisation at its tip.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerSlide
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# The finger diagram and the free stabilisation

When all verticals of a straight finger lie right of its tip, the finger is pulled back by an
isotopy and leaves a free disc; the tip is then pushed to its centre.  The verticals left of the
tip are removed one at a time by handleslides over the small circle.

## Main results

* `FloerAnalysis.BP.IsStraightFinger.moveStep_pull`: the isotopy of the finger.
* `FloerAnalysis.BP.IsStraightFinger.reflTransGen_free`: the free stabilisation at the tip is
  joined by moves to the diagram of the finger.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- A disc followed by a diffeomorphism that preserves orientation. -/
theorem IsDisc.comp_diffeomorph {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {φ : ℂ → S} {O : Set ℂ} (hφ : IsDisc φ O)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) : IsDisc (e ∘ φ) O :=
  ⟨hφ.isOpen, e.contMDiff.comp_contMDiffOn hφ.contMDiffOn, fun a ha b hb h =>
    hφ.injOn ha hb (e.injective h), fun z hz => det_mfderiv_comp_pos (hφ.mdifferentiableAt hz)
      (e.contMDiff.mdifferentiable (by simp) _) (hφ.det_pos z hz) (he _)⟩

/-- Chains of moves can be run backwards. -/
theorem reflTransGen_moveStep_symm {P Q : Σ E : PointedDiagram, Set E.Surface}
    (h : Relation.ReflTransGen MoveStep P Q) : Relation.ReflTransGen MoveStep Q P := by
  induction h with
  | refl => exact .refl
  | tail _ hm ih => exact .head (MOV.isMove_symm hm) ih

namespace IsFingerDisc

variable {D : PointedDiagram} {R R' : Set D.Surface} {φ : ℂ → D.Surface} {O O' : Set ℂ}

/-- The diagram of a finger disc depends only on the map, and its points only on the map and the
further points. -/
theorem sigma_eq (h : IsFingerDisc D R φ O) (h' : IsFingerDisc D R' φ O') (hR : R = R') :
    (⟨h.stabilised, h.points⟩ : Σ E : PointedDiagram, Set E.Surface) =
      ⟨h'.stabilised, h'.points⟩ := by
  subst hR
  rfl

end IsFingerDisc

namespace IsStraightFinger

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ}

/-- The tip of a straight finger is not among the further points. -/
theorem tip_notMem (hφ : IsStraightFinger D R φ C) : φ 1 ∉ R := fun h =>
  disjoint_left.1 hφ.avoids
    (mem_image_of_mem φ (closedBall_subset_fingerBox (by simp))) (Or.inr h)

/-- **The finger is pulled back.**  If every vertical lies right of the tip, an isotopy of the
finger circle gives a free disc at the centre with the same small circle and points. -/
theorem moveStep_pull (hφ : IsStraightFinger D R φ C)
    (hR : Disjoint R ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)))
    (hC : ∀ c ∈ C, 1 < c) :
    ∃ φ' : ℂ → D.Surface, φ' 1 = φ 1 ∧
      ∃ (h' : IsFreeDisc D (insert (φ 0) R) (φ 0) φ' fingerBox),
        MoveStep ⟨hφ.isFingerDisc.stabilised, hφ.isFingerDisc.points⟩
          ⟨h'.stabilised, newPoints φ' (insert (φ 0) R) (φ 0)⟩ := by
  -- a level between the tip and the verticals
  obtain ⟨t, ht1, ht2, htC⟩ : ∃ t : ℝ, 1 < t ∧ t ≤ 2 ∧ ∀ c ∈ C, t < c := by
    have hne : (insert 3 C).Nonempty := ⟨3, Finset.mem_insert_self _ _⟩
    have hlt : 1 < (insert 3 C).min' hne :=
      (Finset.lt_min'_iff _ hne).2 fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · norm_num
        · exact hC c hc
    refine ⟨(1 + (insert 3 C).min' hne) / 2, by linarith, ?_, fun c hc => ?_⟩
    · linarith [(insert 3 C).min'_le 3 (Finset.mem_insert_self _ _)]
    · linarith [(insert 3 C).min'_le c (Finset.mem_insert_of_mem hc)]
  obtain ⟨h, hs, hh', h_aff, h_fix⟩ := exists_increasing_fix (lo := 1) (hi := 29 / 10) (a := 2)
    (b := 2) (m := 1) (d := t - 2) one_pos le_rfl (by norm_num) (by norm_num) (by linarith)
    (by linarith)
  have hm : StrictMono h := strictMono_of_deriv_pos hh'
  have hbox : ∀ z, (Complex.equivRealProdCLM z).1 ∈ Icc (1 : ℝ) (29 / 10) →
      (Complex.equivRealProdCLM z).2 ∈ Icc (-(14 / 5) : ℝ) (14 / 5) → z ∈ fingerBox := by
    intro z h1 h2
    have h3 : z.re ∈ Icc (1 : ℝ) (29 / 10) := h1
    have h4 : z.im ∈ Icc (-(14 / 5) : ℝ) (14 / 5) := h2
    exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by linarith [h4.1], by linarith [h4.2]⟩
  obtain ⟨Θ, hΘ, hΘ1, -, hΘfix⟩ := exists_supportedFamily_coordinate Complex.equivRealProdCLM hs
    hh' (lo' := -(14 / 5)) (hi' := 14 / 5) (a := -(5 / 2)) (b := 5 / 2) (by norm_num) h_fix
    (by norm_num) (by norm_num) hbox
  have hstill : ∀ s, ∀ z : ℂ, z.re ≤ 1 → Θ s z = z := fun s z hz =>
    hΘfix s z (Or.inl fun h => by
      have h1 : (1 : ℝ) < z.re := h.1
      linarith)
  have h00 : φ (Θ 1 0) = φ 0 := congrArg φ (hstill 1 0 (by simp))
  have h11 : φ (Θ 1 1) = φ 1 := congrArg φ (hstill 1 1 (by simp))
  have hm11 : φ (Θ 1 (-1)) = φ (-1) := congrArg φ (hstill 1 (-1) (by simp))
  have hφ0 : φ 0 ∉ R := fun h => disjoint_left.1 hφ.avoids
    (mem_image_of_mem φ (closedBall_subset_fingerBox (by simp))) (Or.inr h)
  have hfree : IsFreeDisc D (insert (φ 0) R) (φ 0) (φ ∘ Θ 1) fingerBox := by
    refine ⟨hφ.finite.insert _, hφ.isDisc.comp_stage hΘ 1, closedBall_subset_fingerBox, h00,
      disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hobs
    have hzb := closedBall_subset_fingerBox hz
    have himg : Θ 1 z ∈ fingerBox := hΘ.mapsTo 1 hzb
    rcases hobs with ((hl | hu) | hw) | hRm
    · have hC' := (hφ.mem_lower _ himg).1 hl
      rw [mem_closedBall_zero_iff] at hz
      have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
      have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
      have h3 : (Θ 1 z).re = h z.re :=
        congrArg Prod.fst (hΘ1 z ⟨by show _ ≤ z.im; linarith, by show z.im ≤ _; linarith⟩)
      have h4 : h z.re ≤ t := by
        have := hm.monotone h1.2
        rw [h_aff 2 ⟨le_rfl, le_rfl⟩] at this
        linarith
      linarith [htC _ hC']
    · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ himg) (Or.inl (Or.inl hu))
    · exact disjoint_left.1 hφ.avoids (mem_image_of_mem φ himg) (Or.inl (Or.inr hw))
    · refine disjoint_left.1 hφ.avoids (mem_image_of_mem φ himg) (Or.inr ?_)
      exact (hRm.1).resolve_left hRm.2
  have hset : insert (φ 0) R \ {φ 0} = R := insert_sdiff_self_of_notMem hφ0
  have hfin : IsFingerDisc D R (φ ∘ Θ 1) fingerBox := hset ▸ hfree.isFingerDisc
  refine ⟨φ ∘ Θ 1, h11, hfree, ?_⟩
  have hleft : ∀ z ∈ sphere (-(1 / 2) : ℂ) 1, z.re ≤ 1 := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans hz.le)
    simp at this
    linarith
  have hstep := hφ.isFingerDisc.moveStep_upper hfin hR ?_ h00 h11 hm11 ?_
  · exact (IsFingerDisc.sigma_eq hfree.isFingerDisc hfin hset).symm ▸ hstep
  · rw [range_discCircle, range_discCircle]
    exact EqOn.image_eq fun z hz => congrArg φ (hstill 1 z (hleft z hz))
  · have hsph : sphere (1 / 2 : ℂ) 1 ⊆ fingerBox :=
      (ball_half_subset (c := 1 / 2) (by simp)).2.1.trans closedBall_subset_fingerBox
    refine ⟨fun _ q => φ (Θ q.1 (1 / 2 + q.2)), fun _ => ?_, ?_, ?_, fun s _ => ⟨fun _ => ⟨?_, ?_⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩
    · refine hφ.isDisc.contMDiffOn.comp_contMDiff (hΘ.1.contMDiff.comp
        (contMDiff_fst.prodMk_space (contMDiff_const.add
          (Manifold.contMDiff_circle_coe.comp contMDiff_snd)))) fun q => hΘ.mapsTo _ (hsph ?_)
      simp [Circle.norm_coe]
    · exact congrArg range (funext fun _ => congrArg range (funext fun u =>
        congrArg φ (hΘ.2.1 _)))
    · rfl
    · exact (hφ.isDisc.comp_stage hΘ s).isSmoothEmbedding_discCircle hsph
    · show Disjoint (range (discCircle (φ ∘ Θ s) (1 / 2))) _
      rw [range_discCircle]
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hx
      have himg : Θ s z ∈ fingerBox := hΘ.mapsTo s (hsph hz)
      have hne : ∀ a : ℂ, a ∈ fingerBox → a.re ≤ 1 → a ∉ sphere (1 / 2 : ℂ) 1 →
          φ (Θ s z) ≠ φ a := fun a ha hre hna he => by
        have h1 := hφ.isDisc.injOn himg ha he
        exact hna ((hΘ.bijective s).1 (h1.trans (hstill s a hre).symm) ▸ hz)
      have hav : ∀ {A : Set D.Surface}, A ⊆ (⋃ j, range (D.upper j)) ∪ range D.w ∪ R →
          φ (Θ s z) ∉ A := fun hA h =>
        disjoint_left.1 hφ.avoids (mem_image_of_mem φ himg) (hA h)
      rcases hx with (hx | (hx | hx) | hx) | hx
      · rw [hφ.isFingerDisc.range_w] at hx
        rcases hx with hx | hx
        · exact hne 0 (closedBall_subset_fingerBox (by simp)) (by simp)
            (by simp) hx
        · exact hav (fun _ h => Or.inl (Or.inr h)) hx
      · exact hne 1 (closedBall_subset_fingerBox (by simp)) (by simp)
          (by simp; norm_num) hx
      · exact hne (-1) (closedBall_subset_fingerBox (by simp)) (by simp)
          (by simp; norm_num [dist_eq_norm]) hx
      · exact hav (fun _ h => Or.inr h) hx
      · exact hav (fun _ h => Or.inl (Or.inl h)) hx

/-- The pulled finger is joined to the free stabilisation at the tip. -/
theorem reflTransGen_free_of_one_lt (hφ : IsStraightFinger D R φ C)
    (hR : Disjoint R ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)))
    (hC : ∀ c ∈ C, 1 < c) {q : D.Surface} (hq : φ 1 = q) {ψ : ℂ → D.Surface} {O : Set ℂ}
    (g : IsFreeDisc D (insert q R) q ψ O) :
    Relation.ReflTransGen MoveStep ⟨hφ.isFingerDisc.stabilised, hφ.isFingerDisc.points⟩
      ⟨g.stabilised, newPoints ψ (insert q R) q⟩ := by
  obtain ⟨φ', h1, hf, hpull⟩ := hφ.moveStep_pull hR hC
  have hqR : q ∉ R := hq ▸ hφ.tip_notMem
  have h0R : φ 0 ∉ R := fun h => disjoint_left.1 hφ.avoids
    (mem_image_of_mem φ (closedBall_subset_fingerBox (by simp))) (Or.inr h)
  have hsetp : insert (φ 0) R \ {φ 0} = R := insert_sdiff_self_of_notMem h0R
  have hsetq : insert q R \ {q} = R := insert_sdiff_self_of_notMem hqR
  -- the centre is pushed to the tip inside the disc
  have hU : IsOpen (φ' '' ball 0 2) :=
    hf.isDisc.isOpen_image isOpen_ball (ball_subset_closedBall.trans hf.subset)
  have hUc : IsPreconnected (φ' '' ball 0 2) := (convex_ball _ _).isPreconnected.image _
    (hf.isDisc.contMDiffOn.continuousOn.mono (ball_subset_closedBall.trans hf.subset))
  obtain ⟨e, he, hfix, he0⟩ := exists_diffeomorph_push hU hUc
    (mem_image_of_mem φ' (mem_ball_self two_pos))
    (mem_image_of_mem φ' (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp))
  rw [h1, hq] at he0
  have hobs : ∀ x ∈ obstacles D (insert (φ 0) R) (φ 0), e x = x := fun x hx =>
    hfix x fun hm => disjoint_left.1 hf.avoids (image_mono ball_subset_closedBall hm) hx
  have hsame : obstacles D (insert q R) q = obstacles D (insert (φ 0) R) (φ 0) := by
    rw [obstacles, obstacles, hsetp, hsetq]
  have hg' : IsFreeDisc D (insert q R) q (e ∘ φ') fingerBox := by
    refine ⟨hφ.finite.insert _, hf.isDisc.comp_diffeomorph e he, hf.subset, he0,
      disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hx
    rw [hsame] at hx
    exact hf.notMem hz (e.injective ((hobs _ hx).symm) ▸ hx)
  have hf1 : IsFingerDisc D R φ' fingerBox := hsetp ▸ hf.isFingerDisc
  have hg1 : IsFingerDisc D R (e ∘ φ') fingerBox := hsetq ▸ hg'.isFingerDisc
  refine ((Relation.ReflTransGen.single hpull).tail (c := ⟨hg'.stabilised,
    newPoints (e ∘ φ') (insert q R) q⟩) ?_).tail (Or.inl (hg'.areDiffeomorphic g))
  have hd : MoveStep ⟨hf1.stabilised, hf1.points⟩ ⟨hg1.stabilised, hg1.points⟩ :=
    Or.inl (hf1.areDiffeomorphic_of_fixes hg1 e he (fun x hx => hobs x
      (by rw [obstacles, hsetp]; exact hx)) fun _ _ => rfl)
  exact (IsFingerDisc.sigma_eq hf.isFingerDisc hf1 hsetp).symm ▸
    (IsFingerDisc.sigma_eq hg'.isFingerDisc hg1 hsetq).symm ▸ hd

/-- **The finger and the free stabilisation.**  The free stabilisation at the tip of a straight
finger is joined by moves to the diagram of the finger. -/
theorem reflTransGen_free (hφ : IsStraightFinger D R φ C)
    (hR : Disjoint R ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)))
    {q : D.Surface} (hq : φ 1 = q) {ψ : ℂ → D.Surface} {O : Set ℂ}
    (g : IsFreeDisc D (insert q R) q ψ O) :
    Relation.ReflTransGen MoveStep ⟨g.stabilised, newPoints ψ (insert q R) q⟩
      ⟨hφ.isFingerDisc.stabilised, hφ.isFingerDisc.points⟩ := by
  refine reflTransGen_moveStep_symm ?_
  induction C using Finset.strongInduction generalizing φ with
  | _ C ih =>
    by_cases hC : ∀ c ∈ C, 1 < c
    · exact hφ.reflTransGen_free_of_one_lt hR hC hq g
    · push Not at hC
      obtain ⟨c₀, hc₀, hle⟩ := hC
      have hne : C.Nonempty := ⟨c₀, hc₀⟩
      have hc1 : C.min' hne < 1 := ((C.min'_le c₀ hc₀).trans hle).lt_of_ne fun e =>
        hφ.one_notMem (e ▸ C.min'_mem hne)
      obtain ⟨φ', hφ', h1, hchain⟩ :=
        hφ.exists_slide_step hR (C.min'_mem hne) hc1 fun x hx => C.min'_le x hx
      exact hchain.trans (ih _ (Finset.erase_ssubset (C.min'_mem hne)) hφ' (h1.trans hq))

end IsStraightFinger

end FloerAnalysis.BP

end

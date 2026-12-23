/-
Smooth pieces of the normal coordinates of a stage.
-/
import Canon.Lemmas.DiscEmbedding.Good.StageNormal
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered

/-!
# Smooth pieces of normal coordinates

Over each of its parameters (the kept part of the disc, the tubes, the squares of the tori) the
normal coordinates of a stage have smooth pieces, at heights which have smooth pieces.

## Main results

* `DiscEmbedding.TubedDiscs.exists_pieces_kept`, `exists_pieces_tube`, `exists_pieces_torus`.
* `DiscEmbedding.TubedDiscs.isSurfaceCovered_stageNormal_slice`: a slice is covered by surfaces.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

section Formulas

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Set V}

theorem HasSmoothPieces.clampSquare {b : ℝ} {v : V → ℂ}
    (hv : HasSmoothPieces 𝓘(ℝ, ℂ) v D) :
    HasSmoothPieces 𝓘(ℝ, ℂ) (fun x => DiscEmbedding.clampSquare b (v x)) D := by
  have hc : ∀ c : ℂ → ℝ, ContDiff ℝ ∞ c →
      HasSmoothPieces 𝓘(ℝ, ℝ) (fun x => Max.max (-b) (Min.min (c (v x)) b)) D := fun c hc =>
    (HasSmoothPieces.of_contDiff contDiff_const D).max
      ((hv.contDiff_comp hc).min (.of_contDiff contDiff_const D))
  exact ((hc re reCLM.contDiff).prodMk (hc im imCLM.contDiff)).contDiff_comp
    (φ := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I)
    ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

theorem HasSmoothPieces.radialPush {r₀ τ : ℝ} {s : V → ℝ} {a : V → ℂ}
    (hs : HasSmoothPieces 𝓘(ℝ, ℝ) s D) (ha : HasSmoothPieces 𝓘(ℝ, ℂ) a D) :
    HasSmoothPieces 𝓘(ℝ, ℂ) (fun x => DiscEmbedding.radialPush r₀ τ (s x) (a x)) D := by
  have hid : HasSmoothPieces 𝓘(ℝ, ℂ) (fun x : ℝ × ℂ => x.2) univ :=
    .of_contDiff contDiff_snd univ
  have hn := hid.norm
  have hcut : HasSmoothPieces 𝓘(ℝ, ℝ) (fun x : ℝ × ℂ => radialCut r₀ τ ‖x.2‖) univ :=
    (HasSmoothPieces.of_contDiff contDiff_const univ).max
      ((HasSmoothPieces.of_contDiff contDiff_const univ).min
        (hn.contDiff_comp ((contDiff_const.sub contDiff_id).div_const _)))
  have hdiv : HasSmoothPieces 𝓘(ℝ, ℝ) (fun x : ℝ × ℝ => x.1 / x.2) univ := by
    refine ⟨{(fun x => x.1 / x.2, {x | x.2 ≠ 0}), (fun _ => 0, univ)},
      (countable_singleton _).insert _, ?_, fun x _ => ?_⟩
    · rintro _ (rfl | rfl)
      · exact ⟨isOpen_ne_fun continuous_snd continuous_const, ContDiffOn.contMDiffOn
          (contDiffOn_fst.div contDiffOn_snd fun x hx => hx)⟩
      · exact ⟨isOpen_univ, contMDiffOn_const⟩
    · by_cases hx : x.2 = 0
      · exact ⟨_, Or.inr rfl, mem_univ _, by simp [hx]⟩
      · exact ⟨_, Or.inl rfl, hx, rfl⟩
  have hpush : HasSmoothPieces 𝓘(ℝ, ℂ) (fun x : ℝ × ℂ => DiscEmbedding.radialPush r₀ τ x.1 x.2)
      univ :=
    ((hdiv.comp ((((HasSmoothPieces.of_contDiff contDiff_fst univ).prodMk hcut).contDiff_comp
      (contDiff_fst.mul contDiff_snd)).prodMk hn) (mapsTo_univ _ _)).prodMk hid).contDiff_comp
        (φ := fun q : ℝ × ℂ => q.2 + q.1 • q.2) (contDiff_snd.add (contDiff_fst.smul contDiff_snd))
  exact hpush.comp (hs.prodMk ha) (mapsTo_univ _ _)

end Formulas

namespace TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*} (T : TubedDiscs J M ι)
  {r₀ : ℝ} (hr : r₀ ∈ Ioo 0 T.tubeRadius) {i : ι}
  {η : ↥((T.narrow hr).stage i) × ℂ → ℂ} {W : Set ℂ}

include hr in
/-- **Over the kept part** the coordinates at heights with smooth pieces have smooth pieces. -/
theorem exists_pieces_kept {ηk : ℂ × ℂ → ℂ}
    (hk : HasSmoothPieces 𝓘(ℝ, ℂ) ηk ((T.narrow hr).kept i ×ˢ W))
    (he : ∀ (y : ↥((T.narrow hr).stage i)), ∀ x ∈ (T.narrow hr).kept i,
      T.toFun i (x, 0) = (y : M) → ∀ w ∈ W, η (y, w) = ηk (x, w)) :
    ∃ F : ℂ × ℂ → M, HasSmoothPieces J F ((T.narrow hr).kept i ×ˢ W) ∧
      ∀ (y : ↥((T.narrow hr).stage i)), ∀ x ∈ (T.narrow hr).kept i,
        T.toFun i (x, 0) = (y : M) → ∀ w ∈ W, T.stageNormal hr i (y, η (y, w)) = F (x, w) := by
  classical
  set D := (T.narrow hr).kept i ×ˢ W
  set c := fun u : ℂ × ℂ => DiscEmbedding.clampSquare (T.normalBound r₀) (ηk u)
  refine ⟨fun u => T.toFun i (T.keptPush r₀ i (c u).re u.1, c u), ?_, fun y x hx hxy w hw => ?_⟩
  · have hb := T.normalBound_pos hr
    obtain ⟨-, -, hb3, hb4⟩ := T.normalBound_le (r₀ := r₀)
    have hc : HasSmoothPieces 𝓘(ℝ, ℂ) c D := hk.clampSquare
    have hfst : HasSmoothPieces 𝓘(ℝ, ℂ) (fun u : ℂ × ℂ => u.1) D := .of_contDiff contDiff_fst D
    have hterm : ∀ a : ℂ, HasSmoothPieces 𝓘(ℝ, ℂ)
        (fun u => radialPush r₀ T.tubeRadius (c u).re (u.1 - a) - (u.1 - a)) D := fun a =>
      (((hc.contDiff_comp reCLM.contDiff).radialPush
        (hfst.contDiff_comp (φ := fun x => x - a) (contDiff_id.sub contDiff_const))).prodMk
          hfst).contDiff_comp (φ := fun q : ℂ × ℂ => q.1 - (q.2 - a)) (by fun_prop)
    have hpush : HasSmoothPieces 𝓘(ℝ, ℂ) (fun u => T.keptPush r₀ i (c u).re u.1) D :=
      (hfst.prodMk (HasSmoothPieces.sum (T.pairs.filter fun pq => pq.1.1 = i)
        fun pq _ => hterm pq.1.2)).contDiff_comp (φ := fun q : ℂ × ℂ => q.1 + q.2)
          (contDiff_fst.add contDiff_snd)
    refine (HasSmoothPieces.of_contMDiffOn (isOpen_ball.prod isOpen_ball) (T.contMDiffOn i)
      subset_rfl).comp (hpush.prodMk hc) fun u hu => ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · exact closedBall_subset_ball one_lt_two
        (T.keptPush_mem hr hu.1 (abs_clampSquare hb.le _).1)
    · linarith [norm_clampSquare_le hb.le (ηk u), T.height_pos.1]
  · obtain rfl : T.paramStage hr i (.inl ⟨x, hx⟩) = y := Subtype.ext hxy
    rw [T.stageNormal_paramStage hr i, he _ x hx rfl w hw]
    rfl

variable {ηb : ℂ → ℂ}

include hr in
/-- **Over a tube** the coordinates at heights with smooth pieces have smooth pieces. -/
theorem exists_pieces_tube (hb : HasSmoothPieces 𝓘(ℝ, ℂ) ηb W)
    (he : ∀ (y : ↥((T.narrow hr).stage i)), ∀ pq ∈ T.pairs, pq.1.1 = i →
      (y : M) ∈ (T.narrow hr).tube pq ∪ (T.narrow hr).punctured pq →
        ∀ w ∈ W, η (y, w) = ηb w)
    {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) (hi : pq.1.1 = i) :
    ∃ F : (ℂ × ℝ) × ℂ → M, HasSmoothPieces J F ((T.narrow hr).tubeDomain ×ˢ W) ∧
      ∀ (y : ↥((T.narrow hr).stage i)), ∀ k ∈ (T.narrow hr).tubeDomain,
        (T.narrow hr).tubePoint pq k = (y : M) → ∀ w ∈ W,
          T.stageNormal hr i (y, η (y, w)) = F (k, w) := by
  set D := (T.narrow hr).tubeDomain ×ˢ W
  set c := fun u : (ℂ × ℝ) × ℂ => DiscEmbedding.clampSquare (T.normalBound r₀) (ηb u.2)
  refine ⟨fun u => T.toFun pq.1.1 (pq.1.2 + radialPush r₀ T.tubeRadius (c u).re u.1.1,
    T.tubeHeight u.1.2 (c u)), ?_, fun y k hk hky w hw => ?_⟩
  · have hbd := T.normalBound_pos hr
    have hc : HasSmoothPieces 𝓘(ℝ, ℂ) c D :=
      (hb.comp (HasSmoothPieces.of_contDiff contDiff_snd D) fun u hu => hu.2).clampSquare
    have hh : HasSmoothPieces 𝓘(ℝ, ℂ) (fun u => T.tubeHeight u.1.2 (c u)) D :=
      ((HasSmoothPieces.of_contDiff (contDiff_snd.comp contDiff_fst) D).prodMk hc).contDiff_comp
        (φ := fun q : ℝ × ℂ => T.tubeHeight q.1 q.2) (by
          unfold tubeHeight
          exact (ofRealCLM.contDiff.comp ((reCLM.contDiff.comp contDiff_snd).add
            ((contDiff_fst.div_const _).mul (contDiff_const.sub
              (contDiff_const.mul (reCLM.contDiff.comp contDiff_snd)))))).add
            ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul contDiff_const))
    refine (HasSmoothPieces.of_contMDiffOn (isOpen_ball.prod isOpen_ball) (T.contMDiffOn _)
      subset_rfl).comp ((((hc.contDiff_comp reCLM.contDiff).radialPush
        (HasSmoothPieces.of_contDiff (contDiff_fst.comp contDiff_fst) D)).contDiff_comp
          (φ := fun a => pq.1.2 + a) (contDiff_const.add contDiff_id)).prodMk hh) fun u hu => ?_
    refine ⟨closedBall_subset_ball one_lt_two (PlumbedDiscs.add_mem_closedBall_fst h ?_),
      mem_ball_zero_iff.2 (T.norm_tubeHeight_lt hu.1.2 (abs_clampSquare hbd.le _).1
        (abs_clampSquare hbd.le _).2 hbd)⟩
    obtain ⟨h1, h2⟩ := T.norm_push_tube hr (mem_sphere_zero_iff_norm.1 hu.1.1)
      (abs_clampSquare hbd.le (ηb u.2)).1
    rw [h1]
    exact h2.trans_lt T.tubeRadius_lt_radius
  · obtain rfl : T.paramStage hr i (.inr ⟨⟨pq, h, hi⟩, .inl ⟨k, hk⟩⟩) = y := Subtype.ext hky
    rw [T.stageNormal_paramStage hr i, he _ pq h hi (Or.inl ⟨k, hk, rfl⟩) w hw]
    rfl

include hr in
/-- **Over a torus** the coordinates at heights with smooth pieces have smooth pieces. -/
theorem exists_pieces_torus (hb : HasSmoothPieces 𝓘(ℝ, ℂ) ηb W)
    (he : ∀ (y : ↥((T.narrow hr).stage i)), ∀ pq ∈ T.pairs, pq.1.1 = i →
      (y : M) ∈ (T.narrow hr).tube pq ∪ (T.narrow hr).punctured pq →
        ∀ w ∈ W, η (y, w) = ηb w)
    {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) (hi : pq.1.1 = i) :
    ∃ F : ℂ × ℂ → M, HasSmoothPieces J F ((T.narrow hr).squareAbout 0 ×ˢ W) ∧
      ∀ (y : ↥((T.narrow hr).stage i)), ∀ z ∈ (T.narrow hr).squareAbout 0,
        T.torus pq (z, 0) = (y : M) → ∀ w ∈ W, T.stageNormal hr i (y, η (y, w)) = F (z, w) := by
  set D := (T.narrow hr).squareAbout 0 ×ˢ W
  set c := fun u : ℂ × ℂ => DiscEmbedding.clampSquare (T.normalBound r₀) (ηb u.2)
  refine ⟨fun u => T.torus pq (radialPush r₀ T.tubeRadius (c u).re u.1, negRe (c u)), ?_,
    fun y z hz hzy w hw => ?_⟩
  · have hc : HasSmoothPieces 𝓘(ℝ, ℂ) c D :=
      (hb.comp (HasSmoothPieces.of_contDiff contDiff_snd D) fun u hu => hu.2).clampSquare
    exact (HasSmoothPieces.of_contMDiffOn isOpen_univ
      (T.isTube_torus pq h).contMDiff.contMDiffOn (subset_univ _)).comp
      (((hc.contDiff_comp reCLM.contDiff).radialPush
        (HasSmoothPieces.of_contDiff contDiff_fst D)).prodMk
          (hc.contDiff_comp (φ := negRe) conjCLE.contDiff.neg)) (mapsTo_univ _ _)
  · obtain rfl : T.paramStage hr i (.inr ⟨⟨pq, h, hi⟩, .inr ⟨z, hz⟩⟩) = y := Subtype.ext hzy
    rw [T.stageNormal_paramStage hr i,
      he _ pq h hi (Or.inr ⟨z, hz.1, rfl⟩) w hw]
    rfl

include hr in
/-- **A slice of the coordinates is covered by surfaces.** -/
theorem isSurfaceCovered_stageNormal_slice {ηk : ℂ × ℂ → ℂ}
    (hk : HasSmoothPieces 𝓘(ℝ, ℂ) ηk ((T.narrow hr).kept i ×ˢ W))
    (hek : ∀ (y : ↥((T.narrow hr).stage i)), ∀ x ∈ (T.narrow hr).kept i,
      T.toFun i (x, 0) = (y : M) → ∀ w ∈ W, η (y, w) = ηk (x, w))
    (hb : HasSmoothPieces 𝓘(ℝ, ℂ) ηb W)
    (heb : ∀ (y : ↥((T.narrow hr).stage i)), ∀ pq ∈ T.pairs, pq.1.1 = i →
      (y : M) ∈ (T.narrow hr).tube pq ∪ (T.narrow hr).punctured pq →
        ∀ w ∈ W, η (y, w) = ηb w) {w : ℂ} (hw : w ∈ W) :
    IsSurfaceCovered J (range fun y => T.stageNormal hr i (y, η (y, w))) := by
  obtain ⟨F, hF, hFe⟩ := T.exists_pieces_kept hr hk hek
  have := T.finite_tubeIndex i
  choose G hG hGe using fun q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i} =>
    T.exists_pieces_tube hr hb heb q.2.1 q.2.2
  choose P hP hPe using fun q : {pq // pq ∈ T.pairs ∧ pq.1.1 = i} =>
    T.exists_pieces_torus hr hb heb q.2.1 q.2.2
  have hslice : ContDiff ℝ ∞ fun z : ℂ => (z, w) := contDiff_id.prodMk contDiff_const
  have hcyl : ContDiff ℝ ∞ fun z : ℂ =>
      ((((r₀ : ℂ) * exp ((z.re : ℂ) * I), z.im) : ℂ × ℝ), w) :=
    ((contDiff_const.mul (Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp
      reCLM.contDiff).mul contDiff_const))).prodMk imCLM.contDiff).prodMk contDiff_const
  refine ((hF.isSurfaceCovered_image hslice).union
    ((IsSurfaceCovered.iUnion fun q => (hG q).isSurfaceCovered_image hcyl).union
      (.iUnion fun q => (hP q).isSurfaceCovered_image hslice))).mono ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨q, rfl⟩ := T.surjective_paramStage hr i y
  rcases q with x | ⟨q, k | z⟩
  · exact Or.inl ⟨(x, w), ⟨⟨x, rfl⟩, x.2, hw⟩, (hFe _ x x.2 rfl w hw).symm⟩
  · refine Or.inr (Or.inl (mem_iUnion.2 ⟨q, ((k : ℂ × ℝ), w), ⟨?_, k.2, hw⟩,
      (hGe q _ k k.2 rfl w hw).symm⟩))
    refine ⟨⟨arg (k : ℂ × ℝ).1, (k : ℂ × ℝ).2⟩, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    show (r₀ : ℂ) * exp ((arg (k : ℂ × ℝ).1 : ℂ) * I) = _
    have hn : ‖(k : ℂ × ℝ).1‖ = r₀ := mem_sphere_zero_iff_norm.1 k.2.1
    simpa [hn] using norm_mul_exp_arg_mul_I (k : ℂ × ℝ).1
  · exact Or.inr (Or.inr (mem_iUnion.2 ⟨q, ((z : ℂ), w), ⟨⟨z, rfl⟩, z.2, hw⟩,
      (hPe q _ z z.2 rfl w hw).symm⟩))

end TubedDiscs

end DiscEmbedding

end

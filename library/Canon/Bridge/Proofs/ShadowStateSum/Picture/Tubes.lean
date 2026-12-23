import Canon.Bridge.Proofs.ShadowStateSum.Picture.BlockRow
import Canon.Bridge.Proofs.ShadowStateSum.Picture.SideLink
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Tubes

/-!
# The tubes of a picture with directions on each pair

The ribbons of the arcs, the tubes of the strands along the sides and those of the meridians fit
together to rigid tubes of the link of a row of blocks, with the blackboard framings.

## Main results

* `Canon.ShadowRow.exists_picturedTubes`
-/

open Set Real Metric Function Topology Filter
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link Link.IsOpenTubeFamily

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ] {L L' : List (σ × Bool)}

/-- The index of a piece: a strand along a side, a meridian, or an arc of a block. -/
private abbrev TubePiece (σ ν : Type*) := ((σ × Bool) × Fin 4) ⊕ σ ⊕ (ν × Fin 10)

variable {ν : Type*}

private def span (L' : List (σ × Bool)) : TubePiece σ ν → Set ℝ :=
  Sum.elim (fun _ => strandSpan L') (Sum.elim (fun _ => univ) fun _ => Ioo (-1) 2)

private def point (L L' : List (σ × Bool)) (dir : σ → Fin 4 → Bool) (place : ν → ℕ)
    (B : ν → BlockArcs) : TubePiece σ ν → ℝ → ℂ → E :=
  Sum.elim (fun z => strandPoint L L' dir z.1 z.2)
    (Sum.elim (fun c => ringPoint L' (L'.idxOf (c, true))) fun z => blockPoint place B z)

variable {dir : σ → Fin 4 → Bool} {place : ν → ℕ} {B : ν → BlockArcs} {side : ν → Fin 5 → σ × Bool}

section Meet

variable (h : IsPairedRow L L') (R : IsBlockRow L L' dir place B side)
include h

private theorem strand_ne_ring {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L')
    {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2) (he' : ‖e'‖ ≤ 3 / 2) (c : σ) (t : ℝ) :
    strandPoint L L' dir x m s e ≠ ringPoint L' (L'.idxOf (c, true)) t e' := fun eq => by
  obtain ⟨e1, hd, hfar, -⟩ := ringPoint_eq_sideCurve (L := L) h.perm (c, true) t he'
  have hnear := strandOffset_sq_lt (dir := dir x.1) x m s he
  rcases sideCurve_meet h.perm h.nodup (h.mem x) (h.mem (c, true))
    (strandOffset_mem (dir := dir x.1) x m hs he) hd (eq.trans e1) with
    ⟨-, ep⟩ | ⟨-, -, -, -, e0, -, e2⟩
  · rw [ep] at hnear
    nlinarith
  · rw [e0, e2, neg_sq] at hfar
    nlinarith

omit h in
private theorem low_of_strand {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L') {e : ℂ}
    (he : ‖e‖ ≤ 3 / 2) (hy : strandPoint L L' dir x m s e 1 < 47 / 2) : s < 47 / 2 := by
  have hd := strandOffset_mem (dir := dir x.1) x m hs he
  rcases le_or_gt s (stepStart L'.length) with h' | h'
  · rw [strandPoint_eq, sideCurve_of_le x (by simpa using h'), rowLeg_apply_one] at hy
    simpa using hy
  · have := stepStart_lt_sideCurve (L := L) x hd (by simpa [strandOffset] using h')
    change stepStart L'.length < strandPoint L L' dir x m s e 1 at this
    have := twentyFive_le_stepStart L'.length
    linarith

omit h in
private theorem ringPoint_high (c : σ) (t : ℝ) {e : ℂ} (he : ‖e‖ ≤ 3 / 2) (hp : L.Perm L') :
    25 < ringPoint L' (L'.idxOf (c, true)) t e 1 := by
  obtain ⟨e1, hd, -, hy⟩ := ringPoint_eq_sideCurve (L := L) hp (c, true) t he
  have := twentyFive_le_stepStart L'.length
  rw [e1]
  linarith [stepStart_lt_sideCurve (L := L) (c, true) hd (by linarith)]

include R

omit h in
/-- A point of an arc's tube is a point of a strand's or lies between the ends. -/
private theorem normalise (z : ν × Fin 10) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) :
    (∃ x m, ∃ u ∈ strandSpan L', ∀ w,
      blockPoint place B z s w = strandPoint L L' dir x m u w) ∨ s ∈ Icc (0 : ℝ) 1 := by
  have h25 := twentyFive_le_stepStart L'.length
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  rcases lt_or_ge s 0 with h0 | h0
  · exact .inl ⟨_, _, 45 / 2 - s, ⟨by linarith, by linarith [hs.1]⟩,
      fun w => (R.blockPoint_eq_strandPoint z w).1 ⟨hs.1, h0⟩⟩
  rcases le_or_gt s 1 with h1 | h1
  · exact .inr ⟨h0, h1⟩
  · exact .inl ⟨_, _, 43 / 2 + s, ⟨by linarith, by linarith [hs.2]⟩,
      fun w => (R.blockPoint_eq_strandPoint z w).2 ⟨h1, hs.2⟩⟩

omit h in
private theorem strand_ne_middle {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L')
    {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2) (he' : ‖e'‖ ≤ 3 / 2) (z : ν × Fin 10) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : strandPoint L L' dir x m s e ≠ blockPoint place B z t e' := by
  intro eq
  have hlow := blockPoint_apply_one_le (place := place) (B := B) z ht he'
  have hs' := low_of_strand hs he (by rw [eq]; linarith)
  obtain ⟨z', u, hu, hz'⟩ := R.exists_blockPoint_eq x m ⟨hs.1, hs'⟩
  have hu' : u ∈ Ioo (-1 : ℝ) 2 := by
    rcases hu with hu | hu <;> exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨-, rfl, -⟩ := R.blockPoint_meet hu' ⟨by linarith [ht.1], by linarith [ht.2]⟩ he he'
    ((hz' e).symm.trans eq)
  rcases hu with hu | hu <;> linarith [hu.1, hu.2, ht.1, ht.2]

/-- **Tubes of pieces meet only in cross sections they share.** -/
private theorem point_meet {a b : TubePiece σ ν} {s t : ℝ} (hs : s ∈ span L' a)
    (ht : t ∈ span L' b) {e e' : ℂ} (he : ‖e‖ ≤ 3 / 2) (he' : ‖e'‖ ≤ 3 / 2)
    (eq : point L L' dir place B a s e = point L L' dir place B b t e') :
    e = e' ∧ ∀ w, point L L' dir place B a s w = point L L' dir place B b t w := by
  -- the normal forms of a point of a piece
  have normal : ∀ (a : TubePiece σ ν) (s : ℝ), s ∈ span L' a →
      ∃ b : TubePiece σ ν, ∃ t, (∀ w, point L L' dir place B a s w = point L L' dir place B b t w) ∧
        match b with
        | .inl _ => t ∈ strandSpan L'
        | .inr (.inl _) => True
        | .inr (.inr _) => t ∈ Icc (0 : ℝ) 1 := by
    rintro (z | c | z) s hs
    · exact ⟨.inl z, s, fun _ => rfl, hs⟩
    · exact ⟨.inr (.inl c), s, fun _ => rfl, trivial⟩
    · rcases normalise R z hs with ⟨x, m, u, hu, hw⟩ | h'
      · exact ⟨.inl (x, m), u, hw, hu⟩
      · exact ⟨.inr (.inr z), s, fun _ => rfl, h'⟩
  obtain ⟨a', s', ea, hs'⟩ := normal a s hs
  obtain ⟨b', t', eb, ht'⟩ := normal b t ht
  rw [ea, eb] at eq
  suffices key : e = e' ∧ ∀ w, point L L' dir place B a' s' w = point L L' dir place B b' t' w from
    ⟨key.1, fun w => by rw [ea, eb, key.2]⟩
  have low : ∀ (z : ν × Fin 10) {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ {v : ℂ}, ‖v‖ ≤ 3 / 2 →
      ∀ c r {v' : ℂ},
      ‖v'‖ ≤ 3 / 2 → blockPoint place B z u v ≠ ringPoint L' (L'.idxOf (c, true)) r v' :=
    fun z u hu v hv c r v' hv' e0 => by
      have := blockPoint_apply_one_le (place := place) (B := B) z hu hv
      rw [e0] at this
      linarith [ringPoint_high c r hv' h.perm]
  rcases a' with ⟨x, m⟩ | c | z <;> rcases b' with ⟨y, n⟩ | d | z'
  · exact strandPoint_meet h hs' ht' he he' eq
  · exact absurd eq (strand_ne_ring h hs' he he' d t')
  · exact absurd eq (strand_ne_middle R hs' he he' z' ht')
  · exact absurd eq.symm (strand_ne_ring h ht' he' he c s')
  · -- two meridians
    simp only [point, Sum.elim_inr, Sum.elim_inl, ringPoint] at eq ⊢
    obtain ⟨e1, hd1, -, -⟩ := ringPoint_eq_sideCurve (L := L) h.perm (c, true) s' he
    obtain ⟨e2, hd2, -, -⟩ := ringPoint_eq_sideCurve (L := L) h.perm (d, true) t' he'
    simp only [ringPoint] at e1 e2
    obtain ⟨hcd, -⟩ | ⟨hne, hpair, -⟩ := sideCurve_meet h.perm h.nodup (h.mem _) (h.mem _) hd1 hd2
      (e1.symm.trans (eq.trans e2))
    · simp only [Prod.mk.injEq, and_true] at hcd
      subst hcd
      have hin := (isOpenEmbedding_archCoord L' _).injective eq
      simp only [Prod.mk.injEq] at hin
      obtain ⟨hz, hi⟩ := hin
      have hn := congrArg norm hz
      obtain ⟨r0, -⟩ := abs_le.1 ((Complex.abs_re_le_norm e).trans he)
      obtain ⟨r1, -⟩ := abs_le.1 ((Complex.abs_re_le_norm e').trans he')
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, unitPoint, Circle.norm_coe,
        mul_one] at hn
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hn
      obtain rfl : e = e' := Complex.ext (by linarith) (by linarith)
      have hu : unitPoint s' = unitPoint t' :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) hz
      exact ⟨rfl, fun w => by rw [hu]⟩
    · have := congrArg Prod.snd (h.eq_other hne hpair)
      simp at this
  · exact absurd eq.symm (low z' ht' he' c s' he)
  · exact absurd eq.symm (strand_ne_middle R ht' he' he z hs')
  · exact absurd eq (low z hs' he d t' he')
  · simp only [point, Sum.elim_inr] at eq ⊢
    obtain ⟨rfl, rfl, rfl⟩ := R.blockPoint_meet ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ he he' eq
    exact ⟨rfl, fun _ => rfl⟩

end Meet

theorem strandPoint_deriv (hp : L.Perm L') (x : σ × Bool) (m : Fin 4) {s : ℝ}
    (hs : s ∈ strandSpan L') {e : ℂ} (he : ‖e‖ ≤ 3 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => strandPoint L L' dir x m p.1 p.2) (s, e) ∧
      ∃ D : ℝ × ℂ →L[ℝ] E,
        HasFDerivAt (fun p : ℝ × ℂ => strandPoint L L' dir x m p.1 p.2) D (s, e) ∧ Bijective D ∧
        0 < dirSign (pairDir dir x m) *
          (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0) :=
  CraneYetter.strandPoint_deriv (dir := dir x.1) hp x m hs he

/-- Whether a piece is run with its parameter. -/
private def pointForward (dir : σ → Fin 4 → Bool) : TubePiece σ ν → Bool :=
  Sum.elim (fun z => pairDir dir z.1 z.2) fun _ => true

private theorem point_deriv (hp : L.Perm L') (a : TubePiece σ ν) {s : ℝ} (hs : s ∈ span L' a)
    {e : ℂ} (he : ‖e‖ ≤ 3 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) (s, e) ∧
      ∃ D : ℝ × ℂ →L[ℝ] E,
        HasFDerivAt (fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) D (s, e) ∧ Bijective D ∧
        (e = 0 → 0 < dirSign (pointForward dir a) *
          (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0)) := by
  rcases a with ⟨x, m⟩ | c | z
  · obtain ⟨h1, D, h2, h3, h4⟩ := strandPoint_deriv (dir := dir) hp x m hs he
    exact ⟨h1, D, h2, h3, fun _ => h4⟩
  · obtain ⟨h1, D, h2, h3, h4⟩ := ringPoint_deriv (L' := L') (L'.idxOf (c, true)) s he
    exact ⟨h1, D, h2, h3, fun _ => by simpa [pointForward, dirSign] using h4⟩
  · obtain ⟨h1, D, h2, h3, h4⟩ := ribbonTube_deriv (B z.1) z.2 s he
    exact ⟨contDiffAt_const.add h1, D, h2.const_add _, h3,
      fun h => by simpa [pointForward, dirSign] using h4 h⟩

/-- **Tubes along the picture.** A link of a row of blocks with its sides has tubes as pictured,
with the blackboard framing. -/
theorem exists_picturedTubes [Finite σ] [Finite ν] (R : IsBlockRow L L' dir place B side) :
    ∃ (K : Link) (tube : Fin K.numComponents → ℝ × ℂ → E) (ring : σ → Fin K.numComponents)
      (comp : (σ × Bool) × Fin 4 → Fin K.numComponents),
      R.rowArcs.IsRowLink K ∧ (∀ c, K.curve (ring c) =
          fun s => pairMeridian L' (L'.idxOf (c, true)) (-(2 * π * s))) ∧
      IsPicturedTubes L L' dir place B side K tube ring comp ∧
      ∃ hK : ∀ i t, deriv (K.shadow i) t ≠ 0,
        K.HasTubeFramings tube (K.blackboard hK).framingNumber := by
  have h := R.paired
  -- a link with the meridians in the given parameters
  obtain ⟨K₀, hK₀⟩ := RowArcs.exists_rowLink R.rowArcs h
  set μ : σ → ℝ → E := fun c s => pairMeridian L' (L'.idxOf (c, true)) (-(2 * π * s)) with hμ
  have hμd : ∀ c s, HasDerivAt (μ c)
      (-(2 * π) • deriv (pairMeridian L' (L'.idxOf (c, true))) (-(2 * π * s))) s := fun c s =>
    (((contDiff_pairMeridian _).differentiable (by simp) _).hasDerivAt).scomp s
      (by simpa using ((hasDerivAt_id s).const_mul (2 * π)).fun_neg)
  have hμ0 : ∀ c s, μ c s = point L L' dir place B (.inr (.inl c) : TubePiece σ ν) s 0 := fun c s =>
    (ringPoint_zero _ _ _).symm
  obtain ⟨K, himage, hcurve, hruns⟩ := K₀.exists_curves_eq μ
    (fun c => (contDiff_pairMeridian _).comp (contDiff_const.mul contDiff_id).neg)
    (fun c s => by
      simp only [μ, pairMeridian]
      rw [show -(2 * π * (s + 1)) = -(2 * π * s) - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi])
    (fun c s => by
      rw [(hμd c s).deriv]
      exact smul_ne_zero (by simp [pi_ne_zero]) (deriv_pairMeridian_ne_zero _ _))
    (fun c d s t e => by
      have e' : point L L' dir place B (.inr (.inl c) : TubePiece σ ν) s 0 =
          point L L' dir place B (.inr (.inl d) : TubePiece σ ν) t 0 := by rwa [← hμ0, ← hμ0]
      simp only [point, Sum.elim_inr, Sum.elim_inl, ringPoint_zero] at e'
      have hs := congrArg (fun p : E => (p 0, p 1)) e'
      simp only [← meridianShadow_eq] at hs
      obtain ⟨hidx, n, hn⟩ := (meridianShadow_eq_iff L').1 hs
      refine ⟨congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 hidx), -n, ?_⟩
      have : t = s - n := by
        field_simp at hn
        linarith
      push_cast
      linarith)
    (fun c => range_subset_iff.2 fun s => by
      rw [hK₀.image_eq]
      exact .inl (.inr (mem_iUnion.2 ⟨c, _, rfl⟩)))
    (fun c => by
      obtain ⟨i, u, hu⟩ : ∃ i u, K₀.curve i u = μ c 0 := by
        have : μ c 0 ∈ K₀.image := by
          rw [hK₀.image_eq]
          exact .inl (.inr (mem_iUnion.2 ⟨c, _, rfl⟩))
        exact ⟨_, (mem_iUnion.1 this).choose_spec⟩
      obtain ⟨r, hr, hv⟩ := hK₀.runsAlong_meridian c i u _ trivial hu
      simp only [Bool.false_eq_true, if_false] at hr
      refine ⟨i, u, 0, hu, r / -(2 * π), div_pos_of_neg_of_neg hr (by linarith [pi_pos]), ?_⟩
      rw [(hμd c 0).deriv, smul_smul, div_mul_cancel₀ _ (by simp [pi_ne_zero]), hv])
  have hK : R.rowArcs.IsRowLink K :=
    ⟨himage.trans hK₀.image_eq, fun x m => hruns _ _ _ (hK₀.runsAlong_leg x m),
      fun c m => hruns _ _ _ (hK₀.runsAlong_arch c m), fun c =>
        hruns _ _ _ (hK₀.runsAlong_meridian c),
      fun a => hruns _ _ _ (hK₀.runsAlong_arc a)⟩
  choose ring hring using hcurve
  -- the cores of the pieces
  set γ : TubePiece σ ν → ℝ → E := fun a s => point L L' dir place B a s 0 with hγ
  have hsub : ∀ a, γ a '' span L' a ⊆ K.image := by
    rintro (⟨x, m⟩ | c | z) q ⟨s, hs, rfl⟩
    · exact hK.sideStrand_mem h x m ⟨s, hs, (strandPoint_zero x m s).symm⟩
    · exact mem_iUnion.2 ⟨ring c, s, by rw [hring]; exact hμ0 c s⟩
    · rw [hK.image_eq]
      exact .inr (mem_iUnion.2 ⟨z, s, hs, (blockPoint_zero place B z s).symm⟩)
  have hcover : ∀ q ∈ K.image, ∃ a, ∃ s ∈ span L' a, γ a s = q := fun q hq => by
    rcases hK.pieces_sideStrand h hq with ⟨x, m, s, hs, rfl⟩ | ⟨c, θ, rfl⟩ | ⟨z, t, ht, rfl⟩
    · exact ⟨.inl (x, m), s, hs, strandPoint_zero x m s⟩
    · refine ⟨.inr (.inl c), -(θ / (2 * π)), trivial, ?_⟩
      show ringPoint L' _ _ 0 = _
      rw [ringPoint_zero]
      congr 1
      field_simp
    · exact ⟨.inr (.inr z), t, ht, blockPoint_zero place B z t⟩
  have hγd : ∀ a, ∀ s ∈ span L' a, ∃ D : ℝ × ℂ →L[ℝ] E,
      HasFDerivAt (fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) D (s, 0) ∧ Bijective D ∧
      HasDerivAt (γ a) (D (1, 0)) s ∧ 0 < dirSign (pointForward dir a) *
        (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0) := fun a s hs => by
    obtain ⟨-, D, h2, h3, h4⟩ := point_deriv (dir := dir) (place := place) (B := B) h.perm a hs
      (e := 0) (by norm_num)
    refine ⟨D, h2, h3, ?_, h4 rfl⟩
    exact h2.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))
  have hrun : ∀ a, K.RunsAlong (γ a) (span L' a) (pointForward dir a) := by
    rintro (⟨x, m⟩ | c | z)
    · rw [show γ (.inl (x, m)) = sideStrand L L' x m from funext (strandPoint_zero x m)]
      exact hK.runsAlong_sideStrand h x m
    · intro i u s hs e
      rw [show γ (.inr (.inl c)) = μ c from funext fun s => (hμ0 c s).symm] at e ⊢
      obtain ⟨r, hr, hv⟩ := hK.runsAlong_meridian c i u _ trivial e
      simp only [Bool.false_eq_true, if_false] at hr
      refine ⟨r / -(2 * π), div_pos_of_neg_of_neg hr (by linarith [pi_pos]), ?_⟩
      rw [(hμd c s).deriv, smul_smul, div_mul_cancel₀ _ (by simp [pi_ne_zero]), hv]
    · rw [show γ (.inr (.inr z)) = R.rowArcs.arc z from funext (blockPoint_zero place B z)]
      exact hK.runsAlong_arc z
  -- the tubes
  obtain ⟨q, hq, hqi, hqb, hqlt, hqid⟩ := exists_discSquash
  have hq0 : q 0 = 0 := hqid 0 (by simp)
  obtain ⟨τ, hτ, hspec⟩ := K.exists_openTubes_of_pieces (span L') γ
    (fun a p => point L L' dir place B a p.1 (q p.2))
    (by rintro (z | c | z); exacts [isOpen_Ioo, isOpen_univ, isOpen_Ioo]) hsub
    (fun p hp => by
      obtain ⟨a, s, hs, rfl⟩ := hcover p hp
      exact mem_iUnion.2 ⟨a, s, hs, rfl⟩)
    (fun a s _ => by simp [hq0, γ])
    (fun a s hs e => by
      obtain ⟨D, -, hD, hd, -⟩ := hγd a s hs
      rw [hd.deriv] at e
      simpa using hD.1 (e.trans (map_zero D).symm))
    (fun a p hp => ContDiffAt.contDiffWithinAt
      ((point_deriv h.perm a hp.1 (hqlt p.2).le).1.comp p
        (f := fun p : ℝ × ℂ => (p.1, q p.2))
        (contDiff_fst.prodMk (hq.comp contDiff_snd)).contDiffAt))
    (fun a p hp => by
      obtain ⟨-, D, h2, h3, -⟩ := point_deriv (dir := dir) (place := place) (B := B) h.perm a hp.1
        (hqlt p.2).le
      have hd := h2.comp p (f := fun p : ℝ × ℂ => (p.1, q p.2)) (hasFDerivAt_fst.prodMk
        ((hq.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd))
      erw [hd.fderiv]
      exact h3.comp ⟨fun v w e => Prod.ext (congrArg Prod.fst e :)
          ((hqb p.2).1 (congrArg Prod.snd e :)),
        fun v => ⟨(v.1, ((hqb p.2).2 v.2).choose), Prod.ext rfl ((hqb p.2).2 v.2).choose_spec⟩⟩)
    (fun a b s hs t ht e w => (point_meet h R hs ht (e := 0) (e' := 0) (by norm_num) (by norm_num)
      e).2 _)
    (fun a b s hs t ht e e' eq => by
      obtain ⟨h1, h2⟩ := point_meet h R hs ht (hqlt e).le (hqlt e').le eq
      exact ⟨h2 0, hqi h1⟩)
  -- the components
  have hon : ∀ a, ∀ s ∈ span L' a, ∀ i u, K.curve i u = γ a s → ∀ e : ℂ, ‖e‖ ≤ 1 →
      onSolidTorus (τ i) (tubeCover (u, e)) = point L L' dir place B a s e :=
    fun a s hs i u e w hw => by
    rw [onSolidTorus_tubeCover (hτ.periodic i), hspec i u a s hs e, hqid w hw]
  have hrigid : ∀ a, ∀ s ∈ span L' a, ∀ i u, K.curve i u = γ a s → ∀ e : ℂ, ‖e‖ ≤ 1 →
      τ i (u, e) = point L L' dir place B a s e := fun a s hs i u e w hw => by
    rw [hspec i u a s hs e, hqid w hw]
  have hz : ∀ z : (σ × Bool) × Fin 4, ∃ i, γ (.inl z) '' strandSpan L' ⊆ range (K.curve i) :=
    fun z => K.exists_subset_range (isPreconnected_Ioo.image _ fun s hs => by
      obtain ⟨D, -, -, hd, -⟩ := hγd (.inl z) s hs
      exact hd.continuousAt.continuousWithinAt)
      (Nonempty.image _ ⟨23, by norm_num, by
        have := twentyFive_le_stepStart L'.length
        simp only [archHeight]
        linarith⟩) (hsub (.inl z))
  choose comp hcomp using hz
  have hinj : Injective ring := fun c d e => by
    have eq : γ (.inr (.inl c)) 0 = γ (.inr (.inl d) : TubePiece σ ν) 0 := by
      simp only [γ, ← hμ0]
      rw [← hring, ← hring, e]
    simp only [γ, point, Sum.elim_inr, Sum.elim_inl, ringPoint_zero] at eq
    have hs := congrArg (fun p : E => (p 0, p 1)) eq
    simp only [← meridianShadow_eq] at hs
    exact congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 ((meridianShadow_eq_iff L').1 hs).1)
  have hnotMem : ∀ z, comp z ∉ range ring := by
    rintro ⟨x, m⟩ ⟨c, hc⟩
    have hs : (23 : ℝ) ∈ strandSpan L' := ⟨by norm_num, by
      have := twentyFive_le_stepStart L'.length
      simp only [archHeight]
      linarith⟩
    obtain ⟨u, hu⟩ := hcomp (x, m) ⟨23, hs, rfl⟩
    rw [← hc, hring] at hu
    exact strand_ne_ring h hs (e := 0) (e' := 0) (by norm_num) (by norm_num) c u
      (((hμ0 c u).symm.trans hu).symm)
  have hblock : ∀ z, ∀ s ∈ Ioo (-1 : ℝ) 2, ∃ u,
      K.curve (comp (blockEnd B side z false)) u = γ (.inr (.inr z)) s := fun z s hs => by
    obtain ⟨i, hi⟩ := K.exists_subset_range
      (isPreconnected_Ioo.image _ fun v hv => by
        obtain ⟨D, -, -, hd, -⟩ := hγd (.inr (.inr z)) v hv
        exact hd.continuousAt.continuousWithinAt)
      ((nonempty_Ioo.2 (by norm_num : (-1 : ℝ) < 2)).image _) (hsub (.inr (.inr z)))
    have h2 : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 0 := ⟨by norm_num, by norm_num⟩
    obtain ⟨u, hu⟩ := hi ⟨-1 / 2, ⟨h2.1, by norm_num⟩, rfl⟩
    obtain ⟨v, hv⟩ := hcomp (blockEnd B side z false) ⟨45 / 2 - -1 / 2, ⟨by norm_num, by
      have := twentyFive_le_stepStart L'.length
      simp only [archHeight]
      linarith⟩, rfl⟩
    have e := hu.trans (((R.blockPoint_eq_strandPoint z 0).1 h2).trans hv.symm)
    obtain ⟨rfl, -⟩ := K.eq_imp _ _ _ _ e
    exact hi ⟨s, hs, rfl⟩
  -- the framing
  have hside : ∀ i u, 0 < ⟪tubeVector τ i u, blackboardField (K.curve i) u⟫ := fun i u => by
    obtain ⟨a, s, hs, e⟩ := hcover _ (mem_iUnion.2 ⟨i, u, rfl⟩)
    obtain ⟨D, hD, -, hd, hpos⟩ := hγd a s hs
    obtain ⟨r, hr, hv⟩ := hrun a i u s hs e.symm
    rw [hd.deriv] at hv
    have hl : HasDerivAt (fun x : ℝ => ((u, (x : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h0 := ((hτ.smooth i).differentiable (by simp) (u, (0 : ℂ))).hasFDerivAt
    have h1 := h0.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hl' : HasDerivAt (fun x : ℝ => ((s, (x : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h2 := hD.comp_hasDerivAt_of_eq 0 hl' (by simp)
    have hev : (τ i ∘ fun x : ℝ => (u, (x : ℂ))) =ᶠ[𝓝 0]
        ((fun p : ℝ × ℂ => point L L' dir place B a p.1 p.2) ∘ fun x : ℝ => (s, (x : ℂ))) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      simp only [Function.comp_apply]
      rw [hspec i u a s hs e.symm, hqid]
      simpa using (mem_ball_zero_iff.1 hx).le
    have hvec : tubeVector τ i u = D (0, 1) := h1.unique (h2.congr_of_eventuallyEq hev)
    rw [hvec, PiLp.inner_apply, Fin.sum_univ_three]
    simp [blackboardField, hv]
    have hsgn : 0 < dirSign (pointForward dir a) * r := by
      cases hf : pointForward dir a <;> simp [hf, dirSign] at hr ⊢ <;> linarith
    have hprod := mul_pos hsgn hpos
    linear_combination hprod + r * (D (1, 0) 0 * D (0, 1) 1 - D (1, 0) 1 * D (0, 1) 0) *
      dirSign_mul_self (pointForward dir a)
  have hKs : ∀ i t, deriv (K.shadow i) t ≠ 0 := fun i t h0 => by
    rw [K.deriv_shadow] at h0
    have := hside i t
    rw [PiLp.inner_apply, Fin.sum_univ_three] at this
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    simp [blackboardField, h0.1, h0.2] at this
  have hfr : K.HasTubeFramings τ (K.blackboard hKs).framingNumber := by
    refine hasTubeFramings_of_hasPushOffLinking hτ fun i => ?_
    have := SpatialFramedLink.hasPushOffLinking_framingNumber
      ⟨K, tubeVector τ, hτ.isFraming_tubeVector⟩ i
    rwa [SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic (G := K)
      (w := fun i => blackboardField (K.curve i)) (hw := (K.blackboard hKs).isFraming)
      (areFramingsHomotopic_of_segment (hτ.isFraming_tubeVector i)
        ((K.blackboard hKs).isFraming i) fun s hs t c e => ?_)] at this
    have hb := congrArg (fun x => ⟪x, blackboardField (K.curve i) t⟫) e
    have horth : ⟪deriv (K.curve i) t, blackboardField (K.curve i) t⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [blackboardField]
      ring
    simp only [inner_add_left, real_inner_smul_left, horth, mul_zero] at hb
    have hpos := hside i t
    have hn : 0 < ⟪blackboardField (K.curve i) t, blackboardField (K.curve i) t⟫ :=
      real_inner_self_pos.2 fun h0 => by simp [h0] at hpos
    change (1 - s) * _ + s * ⟪blackboardField (K.curve i) t, _⟫ = 0 at hb
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hpos.le, mul_pos h0 hn]
  refine ⟨K, τ, ring, comp, hK, hring, ⟨hτ, hinj, fun c b e he => ?_, hnotMem,
    fun x m s hs e he => ?_, fun ξ a s hs e he => ?_, fun j hj b e he => ?_,
    fun x m s hs j u hu e he => hrigid (.inl (x, m)) s hs j u hu e he,
    fun ξ a s hs j u hu e he => hrigid (.inr (.inr (ξ, a))) s hs j u hu e he⟩, hKs, hfr⟩
  · set u := Complex.arg b / (2 * π) with hu
    show τ (ring c) (u, e) = _
    rw [hspec (ring c) u (.inr (.inl c)) u trivial (by rw [hring]; exact hμ0 c u), hqid e he]
    show ringPoint L' _ u e = _
    rw [ringPoint, show unitPoint u = (b : ℂ) by
      rw [unitPoint, hu, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]]
  · obtain ⟨u, hu⟩ := hcomp (x, m) ⟨s, hs, rfl⟩
    exact ⟨(tubeCover (u, e)).1, hon (.inl (x, m)) s hs _ u hu e he⟩
  · obtain ⟨u, hu⟩ := hblock (ξ, a) s hs
    exact ⟨(tubeCover (u, e)).1, hon (.inr (.inr (ξ, a))) s hs _ u hu e he⟩
  · set u := Complex.arg b / (2 * π) with hu
    obtain ⟨p, s, hs, hp⟩ := hcover _ (mem_iUnion.2 ⟨j, u, rfl⟩)
    have hτu : onSolidTorus (τ j) (b, e) = point L L' dir place B p s e := by
      show τ j (u, e) = _
      rw [hspec j u p s hs hp.symm, hqid e he]
    rcases p with ⟨x, m⟩ | c | ⟨ξ, a⟩
    · obtain ⟨v, hv⟩ := hcomp (x, m) ⟨s, hs, rfl⟩
      exact .inl ⟨x, m, (K.eq_imp _ _ _ _ (hv.trans hp)).1, s, hs, hτu⟩
    · refine absurd ⟨c, ((K.eq_imp (ring c) j s u ?_).1)⟩ hj
      rw [hring]
      exact (hμ0 c s).trans hp
    · obtain ⟨v, hv⟩ := hblock (ξ, a) s hs
      exact .inr ⟨ξ, a, (K.eq_imp _ _ _ _ (hv.trans hp)).1, s, hs, hτu⟩

end Canon.ShadowRow

end

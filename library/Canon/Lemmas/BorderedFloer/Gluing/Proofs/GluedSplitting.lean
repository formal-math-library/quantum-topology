/-
The glued surface as a Heegaard surface of a glued manifold.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallImage
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallUnion
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.PieceCuts
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SplittingOfCuts
import Canon.Lemmas.BorderedFloer.Gluing.SurfaceEmbedding
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# The splitting of a glued manifold

The first bodies of the two pieces meet in the outside region of the common boundary and the
second ones in the marked disc.  Each union is cut into a ball along the circles of the glued
diagram on the embedded glued surface, which is thus a pointed Heegaard diagram of the manifold.

## Main results

* `BorderedFloer.Gluing.IsCutPiece.exists_gluedEmbedding`: on two given splittings.
* `BorderedFloer.Gluing.exists_gluedSplitting`: for two represented manifolds.
-/

noncomputable section

open scoped Manifold Real
open Set Metric Function Topology BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

section

variable (Z : PointedMatchedCircle k)

/-- The marked disc meets its complement in the marked circle. -/
theorem markedDisc_inter_markedComplement :
    Surface.markedDisc Z ∩ Surface.markedComplement Z = range (Surface.markedCircle Z) := by
  refine subset_antisymm ?_
    (range_subset_iff.2 fun t => ⟨(markedCircle_mem t).1, (markedCircle_mem t).2⟩)
  rintro _ ⟨⟨r, t, hr, rfl⟩, r', t', hr', he⟩
  rw [Z.polar_eq_planePoint ⟨hr.1, hr.2.trans (by norm_num)⟩,
    Z.polar_eq_planePoint ⟨le_trans (by norm_num) hr'.1, hr'.2⟩] at he
  have hn : ∀ {ρ : ℝ} (s : ℝ), 0 ≤ ρ →
      ‖(ρ : ℂ) * Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I)‖ = ρ := fun s hρ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ]
  have := congrArg norm (Z.eq_of_planePoint_eq ((hn t hr.1).trans_lt (hr.2.trans_lt (by norm_num)))
    ((hn t' (le_trans (by norm_num) hr'.1)).le.trans hr'.2) he)
  rw [hn t hr.1, hn t' (le_trans (by norm_num) hr'.1)] at this
  exact ⟨t, by rw [Surface.markedCircle, show r = 1 / 2 by linarith [hr.2, hr'.1]]⟩

/-- A whole turn changes nothing in polar coordinates. -/
theorem polar_add_one (r t : ℝ) : Surface.polar Z r (t + 1) = Surface.polar Z r t := by
  unfold Surface.polar
  split_ifs
  · refine congrArg Surface.mk (Subtype.ext (congrArg ((r : ℂ) * ·) ?_))
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  · rfl

/-- Turns in the unit interval give one point of the marked circle exactly when they agree. -/
theorem markedCircle_eq_iff {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    Surface.markedCircle Z t = Surface.markedCircle Z t' ↔ SameTurn t t' := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [Surface.markedCircle, Surface.markedCircle,
      Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩,
      Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩] at h
    have hn : ∀ s : ℝ, ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I)‖ =
        1 / 2 := fun s => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by norm_num)]
    have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num))
      (Z.eq_of_planePoint_eq ((hn t).trans_lt (by norm_num)) ((hn t').le.trans (by norm_num)) h)
    refine (exp_turn_eq_iff (a := fun s => -(2 * π * s))
      (fun a _ b _ hab => by nlinarith [Real.pi_pos]) (by simp) (by simp) ht ht').1 ?_
    push_cast at h' ⊢
    rw [neg_mul, Complex.exp_neg, neg_mul, Complex.exp_neg, h']
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    exacts [(Gluing.markedCircle_one Z).symm, Gluing.markedCircle_one Z]

/-- Conjugation of the marked circle, as a turn in the unit interval. -/
theorem conj_markedCircle (t : ℝ) :
    Surface.conj Z (Surface.markedCircle Z t) = Surface.markedCircle Z.reverse (1 - t) := by
  rw [Surface.markedCircle, conj_polar, ← polar_add_one, show -t + 1 = 1 - t by ring]
  rfl

/-- The marked circle is reached by the turns in the unit interval. -/
theorem image_markedCircle :
    Surface.markedCircle Z '' Icc 0 1 = range (Surface.markedCircle Z) := by
  refine subset_antisymm (image_subset_range _ _) (range_subset_iff.2 fun t => ?_)
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  rw [Surface.markedCircle, Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩,
    Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-⌊t⌋, ?_⟩
  rw [← Int.self_sub_floor]
  push_cast
  ring

variable {Z}

/-- A core without its open seam is its points on the marked circle. -/
theorem IsOutsideDisc.core_sdiff {κ : E2 → Z.Surface} {e : Fin (2 * k) × Bool → ℝ → E2}
    (h : IsOutsideDisc Z κ e) (i : Fin (2 * k)) :
    Surface.handleCore Z i \ κ '' (e (i, true) '' Ioo 0 1) =
      Surface.markedCircle Z '' (middle '' {q | Z.matching q = i}) := by
  have hcap : Surface.handleCore Z i \ κ '' (e (i, true) '' Ioo 0 1) =
      Surface.handleCore Z i ∩ range (Surface.markedCircle Z) := by
    have hs := h.isSeamDisc
    have hin : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, e p u ∈ closedBall (0 : E2) 1 := fun p u hu =>
      sphere_subset_closedBall (hs.mapsTo_edge p hu)
    ext x
    refine and_congr_right fun hx => ⟨fun hn => ?_, fun hm hn => ?_⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (h.edge_eq i).ge hx
      rw [← h.freeRim_eq]
      refine mem_image_of_mem κ ⟨hs.mapsTo_edge _ hu, fun hm => hn ?_⟩
      obtain ⟨q, v, hv, hq⟩ := mem_iUnion.1 hm
      obtain ⟨rfl, rfl⟩ := hs.edge_injective (Ioo_subset_Icc_self hv) hu hq
      exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hn
      obtain ⟨y, hy, hyu⟩ := h.freeRim_eq.ge hm
      have hu' := Ioo_subset_Icc_self hu
      rcases hs.eq_or_of_apply_eq (sphere_subset_closedBall hy.1) (hin _ _ hu') hyu with
        rfl | ⟨s, b, v, hv, rfl, h2⟩
      · exact hy.2 (mem_iUnion.2 ⟨_, u, hu, rfl⟩)
      · obtain ⟨-, rfl⟩ := hs.edge_injective hu' hv h2
        exact hy.2 (mem_iUnion.2 ⟨_, u, hu, rfl⟩)
  rw [hcap]
  ext x
  constructor
  · rintro ⟨⟨q, r, hq, hr, rfl⟩, t, ht⟩
    refine ⟨middle q, ⟨q, hq, rfl⟩, ?_⟩
    rw [Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩,
      Z.polar_eq_side ⟨by linarith [hr.1], hr.2⟩] at ht
    have := congrArg norm (Z.eq_of_planePoint_eq
      (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num)
      (by rw [norm_smul_sidePoint (by linarith [hr.1])]; exact hr.2) ht)
    rw [norm_smul_sidePoint (by linarith [hr.1]), norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_of_nonneg (by norm_num)] at this
    rw [Surface.markedCircle, middle, this]
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨⟨q, 1 / 2, hq, ⟨le_rfl, by norm_num⟩, rfl⟩, _, rfl⟩

end

section

variable {X X' : Type*} {g : X → X'}

/-- An injective map carries a difference to the difference of the images. -/
private theorem image_sdiff_of_disjoint {A B : Set X} {C : Set X'} (h : C = g '' B)
    (hg : Injective g) (hAB : Disjoint A B) : (g '' (A ∪ B)) \ C = g '' A := by
  rw [h, ← image_sdiff hg, union_sdiff_right, hAB.sdiff_eq_left]

end

variable {W : PointedMatchedCircle k} {H₁ : AnalyticBorderedDiagram W.reverse}
  {H₂ : AnalyticBorderedDiagram W} {Y Y' M : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y]
  [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y'] [TopologicalSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : W.reverse.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : W.Surface → Y'} {j : Y → M} {j' : Y' → M}

/-- The glued surface is a pointed Heegaard diagram of a space that is the union of two bodies which
meet in the surface and are cut into balls along the glued circles. -/
theorem isPointedHeegaardDiagram_gluedSurface {θ : GluedSurface H₁ H₂ → M} (hθ : IsEmbedding θ)
    {U V : Set M} (hr : range θ = U ∩ V) (hun : U ∪ V = univ)
    (hl : ∃ G d, IsBallCut U (range θ) (fun a => θ '' range (lowerCircle H₁ H₂ a)) G d)
    (hu : ∃ G d, IsBallCut V (range θ) (fun a => θ '' range (upperCircle H₁ H₂ a)) G d) :
    Manifold3.IsPointedHeegaardDiagram (H₁.genus + H₂.genus) 1 U V
      (fun i => θ ∘ lowerCircle H₁ H₂ (lowerIndex H₁ H₂ i))
      (fun i => θ ∘ upperCircle H₁ H₂ (upperIndex H₁ H₂ i)) fun _ => θ (gluedBasepoint H₁ H₂) := by
  obtain ⟨G, d, hl⟩ := hl
  obtain ⟨G', d', hu⟩ := hu
  obtain ⟨hL, hbL⟩ := isPreconnected_compl_lowerCircle H₁ H₂
  obtain ⟨hU, hbU⟩ := isPreconnected_compl_upperCircle H₁ H₂
  rw [← circleSet_comp _ (lowerIndex H₁ H₂)] at hL hbL
  rw [← circleSet_comp _ (upperIndex H₁ H₂)] at hU hbU
  have := (isOfType_gluedSurface H₁ H₂).compactSpace
  refine isPointedHeegaardDiagram_of_isBallCut (isOfType_gluedSurface H₁ H₂)
    (fun i => ((lowerCircle_spec H₁ H₂).1 _).isEmbedding)
    (fun j => ((upperCircle_spec H₁ H₂).1 _).isEmbedding)
    (fun _ _ h => (lowerCircle_spec H₁ H₂).2 ((lowerIndex H₁ H₂).injective.ne h))
    (fun _ _ h => (upperCircle_spec H₁ H₂).2 ((upperIndex H₁ H₂).injective.ne h))
    ⟨⟨_, hbL⟩, hL⟩ ⟨⟨_, hbU⟩, hU⟩ (fun h => h.elim hbL hbU) (fun p hp => ?_) hθ hr hun
    (hl.reindex (lowerIndex H₁ H₂)) (hu.reindex (upperIndex H₁ H₂))
  obtain ⟨i, -⟩ := mem_iUnion.1 hp.1
  exact (gluedDiagram H₁ H₂ (pos_of_gt i.2)).exists_isCrossingChart hp

/-- **The glued surface on two given splittings**: it is embedded through the surfaces of the two
pieces in a space glued from them and is a pointed Heegaard diagram of it, for bodies made of those
of the pieces. -/
theorem IsCutPiece.exists_gluedEmbedding {κ μ : E2 → W.Surface}
    {ed : Fin (2 * k) × Bool → ℝ → E2} {e₁ : H₁.Surface → Y} {A B : Set Y} {t₁ : ℝ → ℝ}
    {e₂ : H₂.Surface → Y'} {A' B' : Set Y'} {t₂ : ℝ → ℝ}
    (h₁ : IsCutPiece H₁ o φ (Surface.conj W ∘ κ) (Surface.conj W ∘ μ) ed e₁ A B t₁)
    (h₂ : IsCutPiece H₂ o' φ' κ μ ed e₂ A' B' t₂) (hκ : IsOutsideDisc W κ ed)
    (hμ : IsMarkedDisc W μ) (hj₁ : IsEmbedding j) (hj₂ : IsEmbedding j')
    (hun : range j ∪ range j' = univ)
    (heq : ∀ a b, j a = j' b ↔ ∃ x, a = φ (Surface.conj W x) ∧ b = φ' x) :
    ∃ θ : GluedSurface H₁ H₂ → M,
      IsGluedEmbedding H₁ H₂ (j ∘ e₁) (j' ∘ e₂)
        (fun t => j (φ (Surface.markedCircle W.reverse t))) t₁ t₂ θ ∧
      range θ = (j '' A ∪ j' '' A') ∩ (j '' B ∪ j' '' B') ∧
      Manifold3.IsPointedHeegaardDiagram (H₁.genus + H₂.genus) 1 (j '' A ∪ j' '' A')
        (j '' B ∪ j' '' B') (fun i => θ ∘ lowerCircle H₁ H₂ (lowerIndex H₁ H₂ i))
        (fun i => θ ∘ upperCircle H₁ H₂ (upperIndex H₁ H₂ i))
        fun _ => θ (gluedBasepoint H₁ H₂) := by
  obtain ⟨hP₁, ⟨GA, dA, lA, hA, hlA⟩, GB, dB, lB, hB, hlB⟩ := h₁
  obtain ⟨hP₂, ⟨GA', dA', lA', hA', hlA'⟩, GB', dB', lB', hB', hlB'⟩ := h₂
  have hji := hj₁.injective
  have hji' := hj₂.injective
  have hφi := hP₁.bordered.isEmbedding_boundary.1.injective
  have hφi' := hP₂.bordered.isEmbedding_boundary.1.injective
  obtain ⟨cj, hcj⟩ := conj_homeomorph W
  have hglue : ∀ x, j (φ (Surface.conj W x)) = j' (φ' x) := fun x =>
    (heq _ _).2 ⟨x, rfl, rfl⟩
  have hne : ∀ x, x ≠ H₁.puncture → ∀ b, j (e₁ x) ≠ j' b := fun x hx b he => by
    obtain ⟨z, hz, -⟩ := (heq _ _).1 he
    exact hP₁.ne_boundary hx _ hz
  have hne' : ∀ y, y ≠ H₂.puncture → ∀ a, j a ≠ j' (e₂ y) := fun y hy a he => by
    obtain ⟨z, -, hz⟩ := (heq _ _).1 he
    exact hP₂.ne_boundary hy _ hz
  -- the embedding of the surface
  let bd : ℝ → M := fun t => j (φ (Surface.markedCircle W.reverse t))
  have hbd' : ∀ t, bd (1 - t) = j' (φ' (Surface.markedCircle W t)) := fun t => by
    rw [← hglue, conj_markedCircle]
  have hbdI : bd '' Icc 0 1 = j '' (φ '' range (Surface.markedCircle W.reverse)) := by
    rw [← image_markedCircle, image_image, image_image]
  obtain ⟨θ, hθ⟩ := exists_isGluedEmbedding (e₁ := j ∘ e₁) (e₂ := j' ∘ e₂) (bd := bd)
    (hj₁.comp hP₁.isEmbedding) (hj₂.comp hP₂.isEmbedding)
    (fun t ht t' ht' =>
      ⟨fun he => (markedCircle_eq_iff _ ht ht').1 (hφi (hji he)), fun hs => by
        simp only [bd]; rw [(markedCircle_eq_iff _ ht ht').2 hs]⟩)
    (fun x hx t _ he => hP₁.ne_boundary hx _ (hji he))
    (fun y hy t _ he => hne' y hy _ he.symm)
    (fun x hx y _ he => hne x hx _ he) hP₁.isTurn hP₂.isTurn
    ((hj₁.continuous.comp_continuousOn hP₁.continuousOn_end).congr fun v _ => by
      simp only [comp_apply, apply_ite j, bd])
    ((hj₂.continuous.comp_continuousOn hP₂.continuousOn_end).congr fun v _ => by
      simp only [comp_apply, apply_ite j', hbd'])
  have hrθ : range θ = j '' (e₁ '' {H₁.puncture}ᶜ) ∪ j' '' (e₂ '' {H₂.puncture}ᶜ) ∪
      j '' (φ '' range (Surface.markedCircle W.reverse)) := by
    rw [hθ.range_eq, hbdI, image_comp, image_comp]
  -- what the pieces share
  have hshare : ∀ {P : Set W.reverse.Surface} {Q : Set W.Surface}, Surface.conj W '' Q = P →
      ∀ {C : Set Y} {C' : Set Y'}, C ∩ range φ = φ '' P → C' ∩ range φ' = φ' '' Q →
      j' '' (φ' '' Q) = j '' (φ '' P) ∧ j '' C ∩ j' '' C' = j '' (φ '' P) := by
    intro P Q hPQ C C' hC hC'
    have h1 : j' '' (φ' '' Q) = j '' (φ '' P) := by
      rw [← hPQ, image_image, image_image, image_image]
      exact image_congr fun x _ => (hglue x).symm
    refine ⟨h1, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, he⟩
      obtain ⟨x, rfl, -⟩ := (heq _ _).1 he.symm
      exact mem_image_of_mem j (hC.le ⟨ha, mem_range_self _⟩)
    · exact subset_inter (image_mono (hC.ge.trans inter_subset_left))
        (h1 ▸ image_mono (hC'.ge.trans inter_subset_left))
  obtain ⟨houtQ, hout⟩ : j' '' (φ' '' Surface.markedComplement W) =
      j '' (φ '' Surface.markedComplement W.reverse) ∧
      j '' A ∩ j' '' A' = j '' (φ '' Surface.markedComplement W.reverse) :=
    hshare (image_conj_polar (Z := W) (Icc (1 / 2) 1)) hP₁.fst_boundary hP₂.fst_boundary
  obtain ⟨hdiscQ, hdisc⟩ : j' '' (φ' '' Surface.markedDisc W) =
      j '' (φ '' Surface.markedDisc W.reverse) ∧
      j '' B ∩ j' '' B' = j '' (φ '' Surface.markedDisc W.reverse) :=
    hshare (image_conj_polar (Z := W) (Icc 0 (1 / 2))) hP₁.snd_boundary hP₂.snd_boundary
  -- the shared discs seen in the glued manifold
  have hdiscs : ∀ {ν : E2 → W.Surface},
      ((j ∘ φ) ∘ (Surface.conj W ∘ ν)) = (j' ∘ φ') ∘ ν := fun {ν} => funext fun x => hglue (ν x)
  have hsurf : ∀ {P : Set W.reverse.Surface} {Q : Set W.Surface} {C : Set M},
      C = j '' (φ '' P) → j' '' (φ' '' Q) = j '' (φ '' P) →
      (j '' (e₁ '' {H₁.puncture}ᶜ ∪ φ '' P) \ C) ∪ (j' '' (e₂ '' {H₂.puncture}ᶜ ∪ φ' '' Q) \ C) ∪
          j '' (φ '' range (Surface.markedCircle W.reverse)) = range θ := by
    intro P Q C hC hQ
    rw [hrθ, image_sdiff_of_disjoint hC hji (disjoint_left.2 ?_),
      image_sdiff_of_disjoint (hC.trans hQ.symm) hji' (disjoint_left.2 ?_)]
    · rintro _ ⟨y, hy, rfl⟩ ⟨z, -, he⟩
      exact hP₂.ne_boundary hy z he.symm
    · rintro _ ⟨y, hy, rfl⟩ ⟨z, -, he⟩
      exact hP₁.ne_boundary hy z he.symm
  have hcA := hA.map hj₁.continuous.continuousOn hji.injOn
  have hcA' := hA'.map hj₂.continuous.continuousOn hji'.injOn
  have hcB := hB.map hj₁.continuous.continuousOn hji.injOn
  have hcB' := hB'.map hj₂.continuous.continuousOn hji'.injOn
  have hκM : IsSeamDisc ((j' ∘ φ') ∘ κ) ed := hκ.isSeamDisc.comp
    (hj₂.continuous.comp
      hP₂.bordered.isEmbedding_boundary.1.continuous).continuousOn (hji'.comp hφi').injOn
  have hμM : IsSeamDisc ((j' ∘ φ') ∘ μ) (fun (_ : Empty × Bool) _ =>
      (0 : E2)) :=
    hμ.isSeamDisc.comp (hj₂.continuous.comp
      hP₂.bordered.isEmbedding_boundary.1.continuous).continuousOn (hji'.comp hφi').injOn
  obtain ⟨Gl, dl, hl⟩ := exists_isBallCut_union hcA hcA' hκM
    (hdiscs (ν := κ) ▸ hlA.map hA hji.injOn) (hlA'.map hA' hji'.injOn)
    (by rw [image_comp, hκ.image_eq, image_comp, hout, houtQ])
  obtain ⟨Gu, du, hu⟩ := exists_isBallCut_union hcB hcB' hμM
    (hdiscs (ν := μ) ▸ hlB.map hB hji.injOn) (hlB'.map hB' hji'.injOn)
    (by rw [image_comp, hμ.image_eq, image_comp, hdisc, hdiscQ])
  have hrim : ∀ {ν : E2 → W.Surface} {s : Set E2},
      (Surface.conj W ∘ ν) '' s = range (Surface.markedCircle W.reverse) →
      ((j' ∘ φ') ∘ ν) '' s = j '' (φ '' range (Surface.markedCircle W.reverse)) := by
    intro ν s hs
    rw [← hdiscs, image_comp, hs, image_comp]
  rw [hrim hκ.conj.freeRim_eq, hsurf hout houtQ] at hl
  rw [hrim hμ.conj.freeRim_eq, hsurf hdisc hdiscQ] at hu
  -- the circles
  have hnd : ∀ {m : ℕ} {Z : PointedMatchedCircle m} {H : AnalyticBorderedDiagram Z} {x : H.Surface},
      x ∉ H.endChart.source → x ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    fun hx => notMem_disc _ hx (ball_subset_ball (by norm_num))
  have hcl : ∀ a, Sum.elim (Sum.elim (fun i => j '' alphaCurve H₁ e₁ φ (.inl i))
      fun i => j' '' alphaCurve H₂ e₂ φ' (.inl i))
      (fun s => (j '' alphaCurve H₁ e₁ φ (.inr s) ∪ j' '' alphaCurve H₂ e₂ φ' (.inr s)) \
        ((j' ∘ φ') ∘ κ) '' (ed (s, true) '' Ioo 0 1)) a =
      θ '' range (lowerCircle H₁ H₂ a) := by
    rintro ((i | i) | s) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, alphaCurve, lowerCircle]
    · rw [← range_comp, ← range_comp, ← range_comp]
      exact congrArg range (funext fun x => (hθ.apply_left _ (hnd (alpha_notMem H₁ i x))).symm)
    · rw [← range_comp, ← range_comp, ← range_comp]
      exact congrArg range (funext fun x => (hθ.apply_right _ (hnd (alpha_notMem H₂ i x))).symm)
    rw [range_gluedArcCircle, hθ.image_gluedArc hP₁.isTurn hP₂.isTurn]
    have hcore : j' '' (φ' '' Surface.handleCore W s) =
        j '' (φ '' Surface.handleCore W.reverse s) := by
      rw [← image_conj_handleCore, image_image, image_image, image_image]
      exact image_congr fun x _ => (hglue x).symm
    have hseam : ((j' ∘ φ') ∘ κ) '' (ed (s, true) '' Ioo 0 1) =
        j '' (φ '' ((Surface.conj W ∘ κ) '' (ed (s, true) '' Ioo 0 1))) := by
      rw [← hdiscs, image_comp, image_comp j φ]
    have hsub : (Surface.conj W ∘ κ) '' (ed (s, true) '' Ioo 0 1) ⊆
        Surface.handleCore W.reverse s := by
      rw [← hκ.conj.edge_eq s]
      exact image_mono (image_mono Ioo_subset_Icc_self)
    have hend : j '' (φ '' Surface.handleCore W.reverse s) \
        ((j' ∘ φ') ∘ κ) '' (ed (s, true) '' Ioo 0 1) =
        bd '' (middle '' {q | W.reverse.matching q = s}) := by
      rw [hseam, ← image_sdiff hji, ← image_sdiff hφi, hκ.conj.core_sdiff, image_image, image_image]
    rw [← hend, image_comp, image_comp, image_union, image_union, hcore, union_union_union_comm,
      union_self, union_sdiff_distrib, union_comm (j '' _) (j' '' _)]
    refine congrArg₂ (· ∪ ·) ((sdiff_eq_left.2 (disjoint_left.2 ?_)).trans
      (by rw [image_comp, image_comp, union_comm])) rfl
    rintro _ (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩) hm
    · rw [← image_comp j' φ', ← image_comp (j' ∘ φ') κ, hseam] at hm
      obtain ⟨a, -, ha⟩ := hm
      exact hne' y hy.2 a ha
    · rw [← image_comp j' φ', ← image_comp (j' ∘ φ') κ, hseam] at hm
      obtain ⟨_, ⟨z, -, rfl⟩, ha⟩ := hm
      exact hP₁.ne_boundary hx.2 z (hji ha).symm
  have hcu : ∀ a, Sum.elim (Sum.elim (fun i => j '' betaCurve H₁ e₁ (.inl i))
      fun i => j' '' betaCurve H₂ e₂ (.inl i))
      (fun s : Empty => (j '' betaCurve H₁ e₁ (.inr s) ∪ j' '' betaCurve H₂ e₂ (.inr s)) \
        ((j' ∘ φ') ∘ μ) '' ((fun (_ : ℝ) => (0 : E2)) '' Ioo 0 1))
      a = θ '' range (upperCircle H₁ H₂ ((Equiv.sumEmpty _ Empty) a)) := by
    rintro ((i | i) | s)
    on_goal 3 => exact s.elim
    all_goals simp only [Equiv.sumEmpty_apply_inl, Sum.elim_inl, Sum.elim_inr, betaCurve,
      upperCircle]
    all_goals rw [← range_comp, ← range_comp, ← range_comp]
    · exact congrArg range (funext fun x => (hθ.apply_left _ (hnd (beta_notMem H₁ i x))).symm)
    · exact congrArg range (funext fun x => (hθ.apply_right _ (hnd (beta_notMem H₂ i x))).symm)
  rw [funext hcl] at hl
  rw [funext hcu] at hu
  -- the two bodies meet in the surface
  have hint : range θ = (j '' A ∪ j' '' A') ∩ (j '' B ∪ j' '' B') := by
    have hx : ∀ {C : Set Y} {C' : Set Y'}, C ∩ range φ = φ '' Surface.markedComplement W.reverse ∧
          C' ∩ range φ' = φ' '' Surface.markedDisc W ∨
        C ∩ range φ = φ '' Surface.markedDisc W.reverse ∧
          C' ∩ range φ' = φ' '' Surface.markedComplement W →
        j '' C ∩ j' '' C' ⊆ j '' (φ '' range (Surface.markedCircle W.reverse)) := by
      intro C C' hCC
      rintro _ ⟨⟨a, ha, rfl⟩, b, hb, he⟩
      obtain ⟨x, rfl, rfl⟩ := (heq _ _).1 he.symm
      refine mem_image_of_mem j (mem_image_of_mem φ ?_)
      rw [← image_conj_markedCircle, ← markedDisc_inter_markedComplement W]
      have hc : ∀ {I : Set ℝ}, Surface.conj W x ∈ {y | ∃ r t, r ∈ I ∧
            y = Surface.polar W.reverse r t} → x ∈ {y | ∃ r t, r ∈ I ∧ y = Surface.polar W r t} :=
        fun {I} hm => by
          obtain ⟨z, hz, hzx⟩ := (image_conj_polar (Z := W) I).ge hm
          rw [← hcj] at hzx
          exact cj.injective hzx ▸ hz
      rcases hCC with ⟨hC, hC'⟩ | ⟨hC, hC'⟩ <;>
        obtain ⟨z, hz, hzx⟩ := hC.le ⟨ha, mem_range_self _⟩ <;>
        obtain ⟨z', hz', hzx'⟩ := hC'.le ⟨hb, mem_range_self _⟩ <;>
        rw [hφi hzx] at hz <;> rw [hφi' hzx'] at hz'
      · exact ⟨x, ⟨hz', hc hz⟩, rfl⟩
      · exact ⟨x, ⟨hc hz, hz'⟩, rfl⟩
    have hS : (range fun t => φ (Surface.markedCircle W.reverse t)) =
        φ '' range (Surface.markedCircle W.reverse) := range_comp φ _
    have hS' : (range fun t => φ' (Surface.markedCircle W t)) =
        φ' '' range (Surface.markedCircle W) := range_comp φ' _
    have hmc : j' '' (φ' '' range (Surface.markedCircle W)) =
        j '' (φ '' range (Surface.markedCircle W.reverse)) := by
      rw [← image_conj_markedCircle, image_image, image_image, image_image]
      exact image_congr fun x _ => (hglue x).symm
    rw [hrθ, union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left,
      ← image_inter hji, ← image_inter hji', hP₁.inter_eq, hP₂.inter_eq, hS, hS', image_union,
      image_union, hmc]
    refine subset_antisymm ?_ ?_
    · rintro x ((h | h) | h)
      exacts [.inl (.inl (.inl h)), .inr (.inr (.inl h)), .inl (.inl (.inr h))]
    · rintro x ((h | h) | (h | h))
      · exact h.imp_left .inl
      · exact .inr (hx (.inl ⟨hP₁.fst_boundary, hP₂.snd_boundary⟩) h)
      · exact .inr (hx (.inr ⟨hP₁.snd_boundary, hP₂.fst_boundary⟩) ⟨h.2, h.1⟩)
      · exact h.imp_left .inr
  have hU := hu.reindex (Equiv.sumEmpty _ Empty).symm
  refine ⟨θ, hθ, hint, isPointedHeegaardDiagram_gluedSurface hθ.isEmbedding hint ?_ ⟨_, _, hl⟩
    ⟨_, _, by simpa [comp_def] using hU⟩⟩
  rw [union_union_union_comm, ← image_union, ← image_union, hP₁.union_eq, hP₂.union_eq,
    image_univ, image_univ, hun]

/-- **The splitting of the glued manifold**: the embedded glued surface is a pointed Heegaard
diagram, for bodies made of those of the two pieces. -/
theorem exists_gluedSplitting [ChartedSpace E3 M] [IsManifold (𝓡 3) (⊤ : ℕ∞) M]
    {oM : Manifold.Orientation (𝓡 3) M} (hj : IsBorderedGluing o φ o' φ' oM j j')
    (h₁ : H₁.Represents o φ)
    (h₂ : H₂.Represents o' φ') (hd : 0 < H₁.genus + H₂.genus) :
    ∃ (e₁ : H₁.Surface → Y) (A B : Set Y) (t₁ : ℝ → ℝ) (A' B' : Set Y')
      (θ : (gluedDiagram H₁ H₂ hd).Surface → M),
      IsPiece H₁ o φ e₁ A B t₁ ∧
      (∃ G d, IsBallCut A (e₁ '' {H₁.puncture}ᶜ ∪ φ '' Surface.markedComplement W.reverse)
        (alphaCurve H₁ e₁ φ) G d) ∧
      IsEmbedding θ ∧
      (∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), θ (left H₁ H₂ x) = j (e₁ x)) ∧
      range θ = (j '' A ∪ j' '' A') ∩ (j '' B ∪ j' '' B') ∧
      Manifold3.IsPointedHeegaardDiagram (gluedDiagram H₁ H₂ hd).genus (gluedDiagram H₁ H₂ hd).k
        (j '' A ∪ j' '' A') (j '' B ∪ j' '' B')
        (fun i => θ ∘ (gluedDiagram H₁ H₂ hd).lower
          (Fin.cast (gluedDiagram H₁ H₂ hd).genus_add_k_sub_one i))
        (fun i => θ ∘ (gluedDiagram H₁ H₂ hd).upper
          (Fin.cast (gluedDiagram H₁ H₂ hd).genus_add_k_sub_one i))
        (θ ∘ (gluedDiagram H₁ H₂ hd).w) := by
  obtain ⟨κ, ed, hκs, hκi, hκf, hκc⟩ := exists_outsideSeamDisc W
  have hκ : IsOutsideDisc W κ ed := ⟨hκs, hκi, hκf, hκc⟩
  obtain ⟨μ, hμs, hμi, hμf⟩ := exists_markedSeamDisc W
  have hμ : IsMarkedDisc W μ := ⟨hμs, hμi, hμf⟩
  obtain ⟨e₁, A, B, t₁, hc⟩ := exists_isCutPiece h₁ hκ.conj hμ.conj
  obtain ⟨e₂, A', B', t₂, hc'⟩ := exists_isCutPiece h₂ hκ hμ
  obtain ⟨θ, hθ, hint, hD⟩ := hc.exists_gluedEmbedding hc' hκ hμ hj.isEmbedding_left
    hj.isEmbedding_right hj.union_eq_univ hj.eq_iff
  obtain ⟨G, d, _, hA, -⟩ := hc.fst_cut
  exact ⟨e₁, A, B, t₁, A', B', θ, hc.isPiece, ⟨G, d, hA⟩, hθ.isEmbedding, hθ.apply_left, hint, hD⟩

end BorderedFloer.Gluing

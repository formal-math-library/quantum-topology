/-
The tube of a tubed piece joins two normal discs and is parallel to an edge.
-/
import Canon.Lemmas.Checks.TubedPieceAnnulus

/-!
# The tube of a tubed piece

The library builds a tubed piece in a tetrahedron from a model, two flat discs and a straight tube,
which a homeomorphism may move as long as every face stays where it is.  The definition of Lackenby
does not mention a model.  This file proves that the annulus of a tubed piece has all that he asks
for: each of its ends is a part of a normal disc, and what lies between the two discs is a tube that
a strip connects with an edge.

* `Checks.TubeAttachment`: an annulus with two discs, a tube and a strip.
* `Checks.exists_tubeAttachment`: every tubed piece is such an annulus.
-/

noncomputable section

open Set NormalSurface NormalSurfaces unitInterval
open Checks.TubedPiece

namespace Checks

/-- The set `A` is an annulus.  Its first third is a part of the disc `D`, its last third a part of
the disc `E`, and in between it is a tube.  The tube is parallel to the edge `a b`: a strip joins
the edge to it, with its other two sides on the discs, and meets the annulus nowhere else. -/
structure TubeAttachment (A D E : Set (stdSimplex ℝ (Fin 4))) (a b : Fin 4) where
  /-- The annulus. -/
  annulus : AddCircle (1 : ℝ) × I ≃ₜ A
  /-- The part of the annulus in the first disc. -/
  mem_fst : ∀ p, (annulus p : stdSimplex ℝ (Fin 4)) ∈ D ↔ 3 * (p.2 : ℝ) ≤ 1
  /-- The part of the annulus in the second disc. -/
  mem_snd : ∀ p, (annulus p : stdSimplex ℝ (Fin 4)) ∈ E ↔ 2 ≤ 3 * (p.2 : ℝ)
  /-- The annulus is properly embedded. -/
  mem_boundary : ∀ p, (annulus p : stdSimplex ℝ (Fin 4)) ∈ simplexBoundary ↔ p.2 = 0 ∨ p.2 = 1
  /-- The strip between the edge and the tube. -/
  strip : I × I → stdSimplex ℝ (Fin 4)
  /-- The strip is continuous. -/
  continuous_strip : Continuous strip
  /-- The strip is embedded. -/
  injective_strip : Function.Injective strip
  /-- One side of the strip is on the edge. -/
  strip_edge : ∀ v, strip (0, v) ∈ edgeOf a b
  /-- The opposite side runs along the tube. -/
  strip_tube : ∀ v, strip (1, v) =
    annulus (0, ⟨(1 + v) / 3, by constructor <;> linarith [v.2.1, v.2.2]⟩)
  /-- The third side is on the first disc. -/
  strip_fst : ∀ t, strip (t, 0) ∈ D
  /-- The last side is on the second disc. -/
  strip_snd : ∀ t, strip (t, 1) ∈ E
  /-- Between its sides the strip does not meet the annulus. -/
  strip_mem : ∀ t v, strip (t, v) ∈ A → t = 1 ∨ v = 0 ∨ v = 1

namespace TubeAttachment

/-- A homeomorphism that preserves the faces carries the annulus, the discs and the strip. -/
def image {A D E : Set (stdSimplex ℝ (Fin 4))} {a b : Fin 4} (T : TubeAttachment A D E a b)
    {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ) :
    TubeAttachment (φ '' A) (φ '' D) (φ '' E) a b where
  annulus := T.annulus.trans (φ.image A)
  mem_fst p := φ.injective.mem_set_image.trans (T.mem_fst p)
  mem_snd p := φ.injective.mem_set_image.trans (T.mem_snd p)
  mem_boundary p := (exists_congr fun i => hφ _ i).trans (T.mem_boundary p)
  strip := φ ∘ T.strip
  continuous_strip := φ.continuous.comp T.continuous_strip
  injective_strip := φ.injective.comp T.injective_strip
  strip_edge v := (hφ.mem_edgeOf_iff a b _).2 (T.strip_edge v)
  strip_tube v := congrArg φ (T.strip_tube v)
  strip_fst t := mem_image_of_mem φ (T.strip_fst t)
  strip_snd t := mem_image_of_mem φ (T.strip_snd t)
  strip_mem t v h := T.strip_mem t v (φ.injective.mem_set_image.1 h)

end TubeAttachment

section Model

variable {π : Equiv.Perm (Fin 4)} {c d C D : Fin 4 → ℝ} {r : ℝ}

/-- The annulus is the model of the tubed piece. -/
theorem range_annulusMap (h : IsTubeData π c d r) :
    range (annulusMap (π := π) (isTube_of_isTubeData h)) = tubedModel π c d r := by
  rw [← image_tubeStrip h]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨s, u⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).superset (mem_univ s)
    exact ⟨⟨t, 3 * u⟩, ⟨by simpa using ht, three_mul_mem u⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(z.re, ⟨z.im / 3, by linarith [hz.2.1], by linarith [hz.2.2]⟩), ?_⟩
    rw [annulusMap_coe]
    exact congrArg _ (Complex.ext rfl (mul_div_cancel₀ _ (by norm_num)))

/-- The flat discs do not meet over a point of the annulus. -/
theorem flatSol_ne (hT : IsTube C D r) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) :
    flatSol C (tubeCoords C D r s u 2) (tubeCoords C D r s u 3) ≠
      flatSol D (tubeCoords C D r s u 2) (tubeCoords C D r s u 3) := by
  rw [(IsTube.tubeCoords_two_three C D r s u).1, (IsTube.tubeCoords_two_three C D r s u).2]
  have hρ : 0 ≤ tubeDist C D r s u := hT.fst.radius_pos.le.trans (hT.le_tubeDist s hu)
  obtain ⟨h1, h2, h3⟩ := hT.tubeDist_cases s hu
  rcases le_or_gt u 2 with e | e
  · refine hT.apart _ _ ((hT.fst.forall_nonneg_iff hρ).2 ?_)
    rcases lt_or_ge u 1 with e' | e'
    · exact (h1 e').2.1
    · exact (h2 e' e).trans_le (hT.fst.lt_boundaryRadius s).le
  · exact (hT.symm.apart _ _ ((hT.snd.forall_nonneg_iff hρ).2 (h3 e).2.1)).symm

/-- The position of a point of the annulus between the flat discs. -/
theorem tubeCoords_one_eq (C D : Fin 4 → ℝ) (r s u : ℝ) : tubeCoords C D r s u 1 =
    (1 - tubeShare u) * flatSol C (tubeCoords C D r s u 2) (tubeCoords C D r s u 3) +
      tubeShare u * flatSol D (tubeCoords C D r s u 2) (tubeCoords C D r s u 3) := by
  rw [(IsTube.tubeCoords_two_three C D r s u).1, (IsTube.tubeCoords_two_three C D r s u).2]
  rfl

/-- The strip of the annulus is on the first flat disc up to the height `1`. -/
theorem affineValue_fst_tubePoint (h : IsTubeData π c d r) (s : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 3) :
    affineValue c (tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, u⟩) = 0 ↔ u ≤ 1 := by
  have hT := isTube_of_isTubeData h
  have hc : c (π 1) - c (π 0) ≠ 0 := by linarith [h.2.1, h.2.2.1]
  have hx := tubePoint_apply (π := π) hT (z := ⟨s, u⟩) hu
  have hne := sub_ne_zero.2 (flatSol_ne hT s hu).symm
  rw [affineValue_eq_mul π c hc, hx, hx, hx, tubeCoords_one_eq, mul_eq_zero, or_iff_right hc,
    ← sub_eq_zero, sub_zero, show ∀ a b t : ℝ, (1 - t) * a + t * b - a = t * (b - a) by
      intros; ring, mul_eq_zero, or_iff_left hne]
  rcases tubeShare_cases u with ⟨e1, e⟩ | ⟨e1, e2, e⟩ | ⟨e2, e⟩ <;> rw [e]
  · simpa using e1
  · rw [sub_eq_zero]
    exact ⟨le_of_eq, fun h => le_antisymm h e1⟩
  · simp only [one_ne_zero, false_iff, not_le]
    linarith

/-- The strip of the annulus is on the second flat disc from the height `2` on. -/
theorem affineValue_snd_tubePoint (h : IsTubeData π c d r) (s : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 3) :
    affineValue d (tubePoint (π := π) (isTube_of_isTubeData h) ⟨s, u⟩) = 0 ↔ 2 ≤ u := by
  have hT := isTube_of_isTubeData h
  have hd : d (π 1) - d (π 0) ≠ 0 := by linarith [h.2.2.2.1, h.2.2.2.2.1]
  have hx := tubePoint_apply (π := π) hT (z := ⟨s, u⟩) hu
  have hne := sub_ne_zero.2 (flatSol_ne hT s hu)
  rw [affineValue_eq_mul π d hd, hx, hx, hx, tubeCoords_one_eq, mul_eq_zero, or_iff_right hd,
    ← sub_eq_zero, sub_zero, show ∀ a b t : ℝ, (1 - t) * a + t * b - b = (1 - t) * (a - b) by
      intros; ring, mul_eq_zero, or_iff_left hne]
  rcases tubeShare_cases u with ⟨e1, e⟩ | ⟨e1, e2, e⟩ | ⟨e2, e⟩ <;> rw [e]
  · simp only [sub_zero, one_ne_zero, false_iff, not_le]
    linarith
  · constructor <;> intro h <;> linarith
  · simpa using e2

/-- The distance from the edge to the tube, in the last two coordinates. -/
def tubeGap (r : ℝ) : ℝ := 2 * r - r * (√2 / 2)

/-- The coordinates of the strip between the edge and the tube. -/
def stripCoords (C D : Fin 4 → ℝ) (r t v : ℝ) (k : Fin 4) : ℝ :=
  (1 - v) * flatCoords C (t * tubeGap r) (t * tubeGap r) k +
    v * flatCoords D (t * tubeGap r) (t * tubeGap r) k

/-- Between the edge and the tube the flat discs are inside the tetrahedron. -/
theorem flatCoords_gap_nonneg (hC : IsTubeSide C r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin 4) :
    0 ≤ flatCoords C (t * tubeGap r) (t * tubeGap r) k := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 := (hC.inner (tubeGap r) (tubeGap r) (by
    rw [tubeGap]; nlinarith [sq_nonneg r]) k).le
  have h0 : 0 ≤ flatCoords C 0 0 k := by
    have hd : 0 < C 1 - C 0 := by linarith [hC.neg, hC.pos]
    have hsol : flatSol C 0 0 = -C 0 / (C 1 - C 0) := by simp [flatSol]
    have hs0 : 0 ≤ flatSol C 0 0 := hsol ▸ div_nonneg (by linarith [hC.neg]) hd.le
    have hs1 : flatSol C 0 0 ≤ 1 := by
      rw [hsol, div_le_one hd]
      linarith [hC.pos]
    fin_cases k <;> simp [flatCoords] <;> linarith
  have e : flatCoords C (t * tubeGap r) (t * tubeGap r) k =
      (1 - t) * flatCoords C 0 0 k + t * flatCoords C (tubeGap r) (tubeGap r) k := by
    fin_cases k <;> simp [flatCoords, flatSol] <;> ring
  rw [e]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) h0) (mul_nonneg ht.1 h1)

variable (π) in
/-- The strip between the edge and the tube. -/
def stripPoint (hT : IsTube C D r) (q : I × I) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => stripCoords C D r q.1 q.2 (π.symm i), fun _ =>
    add_nonneg (mul_nonneg (sub_nonneg.2 q.2.2.2) (flatCoords_gap_nonneg hT.fst q.1.2 _))
      (mul_nonneg q.2.2.1 (flatCoords_gap_nonneg hT.snd q.1.2 _)), by
    rw [Equiv.sum_comp π.symm (stripCoords C D r q.1 q.2)]
    simp only [stripCoords, Finset.sum_add_distrib, ← Finset.mul_sum, sum_flatCoords]
    ring⟩

/-- The coordinates of a point of the strip. -/
theorem stripPoint_apply (hT : IsTube C D r) (q : I × I) (k : Fin 4) :
    (stripPoint π hT q : Fin 4 → ℝ) (π k) = stripCoords C D r q.1 q.2 k :=
  congrArg (stripCoords C D r q.1 q.2) (π.symm_apply_apply k)

/-- The last two coordinates on the strip. -/
theorem stripCoords_two_three (C D : Fin 4 → ℝ) (r t v : ℝ) :
    stripCoords C D r t v 2 = t * tubeGap r ∧ stripCoords C D r t v 3 = t * tubeGap r := by
  constructor <;> simp [stripCoords, flatCoords] <;> ring

/-- The position of a point of the strip between the flat discs. -/
theorem stripCoords_one (C D : Fin 4 → ℝ) (r t v : ℝ) : stripCoords C D r t v 1 =
    (1 - v) * flatSol C (t * tubeGap r) (t * tubeGap r) +
      v * flatSol D (t * tubeGap r) (t * tubeGap r) :=
  rfl

/-- The gap between the edge and the tube is positive. -/
theorem tubeGap_pos (hr : 0 < r) : 0 < tubeGap r := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [tubeGap]
  nlinarith

/-- The strip is embedded. -/
theorem injective_stripPoint (hT : IsTube C D r) : Function.Injective (stripPoint π hT) := by
  rintro ⟨t, v⟩ ⟨t', v'⟩ he
  have hk (k : Fin 4) : stripCoords C D r t v k = stripCoords C D r t' v' k := by
    rw [← stripPoint_apply (π := π) hT (t, v), ← stripPoint_apply (π := π) hT (t', v'), he]
  have h2 := hk 2
  rw [(stripCoords_two_three C D r t v).1, (stripCoords_two_three C D r t' v').1] at h2
  have ht : (t : ℝ) = t' := mul_right_cancel₀ (tubeGap_pos hT.fst.radius_pos).ne' h2
  have h1 := hk 1
  rw [stripCoords_one, stripCoords_one, ← ht] at h1
  have hne := sub_ne_zero.2 (hT.apart _ _ (flatCoords_gap_nonneg hT.fst t.2))
  refine Prod.ext (Subtype.ext ht) (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right
    hne)))
  linear_combination -h1

/-- **The model of a tubed piece is an annulus with two flat discs and a tube.** -/
def tubeAttachment (h : IsTubeData π c d r) :
    TubeAttachment (tubedModel π c d r) {x | affineValue c x = 0} {x | affineValue d x = 0}
      (π 0) (π 1) :=
  have hT := isTube_of_isTubeData h
  have hc : c (π 1) - c (π 0) ≠ 0 := by linarith [h.2.1, h.2.2.1]
  have hd : d (π 1) - d (π 0) ≠ 0 := by linarith [h.2.2.2.1, h.2.2.2.2.1]
  have hfst (q : I × I) :
      affineValue c (stripPoint π hT q) = 0 ↔ q.2 = 0 := by
    have hne := hT.apart _ _ (flatCoords_gap_nonneg hT.fst q.1.2)
    rw [affineValue_eq_mul π c hc, stripPoint_apply, stripPoint_apply, stripPoint_apply,
      (stripCoords_two_three _ _ _ _ _).1, (stripCoords_two_three _ _ _ _ _).2, stripCoords_one,
      mul_eq_zero, or_iff_right hc, show ∀ a b t : ℝ, (1 - t) * a + t * b - a = t * (b - a) by
        intros; ring, mul_eq_zero, or_iff_left (sub_ne_zero.2 hne.symm)]
    exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  have hsnd (q : I × I) :
      affineValue d (stripPoint π hT q) = 0 ↔ q.2 = 1 := by
    have hne := hT.apart _ _ (flatCoords_gap_nonneg hT.fst q.1.2)
    rw [affineValue_eq_mul π d hd, stripPoint_apply, stripPoint_apply, stripPoint_apply,
      (stripCoords_two_three _ _ _ _ _).1, (stripCoords_two_three _ _ _ _ _).2, stripCoords_one,
      mul_eq_zero, or_iff_right hd, show ∀ a b t : ℝ, (1 - t) * a + t * b - b = (1 - t) * (a - b) by
        intros; ring, mul_eq_zero, or_iff_left (sub_ne_zero.2 hne), sub_eq_zero, eq_comm]
    exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  { annulus := ((continuous_annulusMap (π := π) hT).isClosedEmbedding
      (injective_annulusMap hT)).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_annulusMap h))
    mem_fst := fun ⟨x, t⟩ => by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact affineValue_fst_tubePoint h s (three_mul_mem t)
    mem_snd := fun ⟨x, t⟩ => by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact affineValue_snd_tubePoint h s (three_mul_mem t)
    mem_boundary := fun ⟨x, t⟩ => by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine (tubePoint_mem_simplexBoundary_iff hT (z := ⟨s, 3 * t⟩) (three_mul_mem t)).trans
        (or_congr ?_ ?_) <;> rw [Subtype.ext_iff]
      · simp
      · change 3 * (t : ℝ) = 3 ↔ (t : ℝ) = 1
        constructor <;> intro h <;> linarith
    strip := stripPoint π hT
    continuous_strip := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      generalize π.symm i = k
      fin_cases k <;> simp [stripCoords, flatCoords, flatSol] <;> fun_prop
    injective_strip := injective_stripPoint hT
    strip_edge := fun v i hi0 hi1 => by
      obtain ⟨k, rfl⟩ := π.surjective i
      rw [stripPoint_apply]
      obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      · exact absurd rfl hi0
      · exact absurd rfl hi1
      · simp [(stripCoords_two_three _ _ _ _ _).1]
      · simp [(stripCoords_two_three _ _ _ _ _).2]
    strip_tube := fun v => by
      have hv : 1 + (v : ℝ) ∈ Icc (0 : ℝ) 3 := by constructor <;> linarith [v.2.1, v.2.2]
      change _ = tubePoint hT ⟨0, 3 * ((1 + v) / 3)⟩
      rw [mul_div_cancel₀ _ three_ne_zero]
      refine stdSimplex.ext (funext fun i => ?_)
      obtain ⟨k, rfl⟩ := π.surjective i
      have hshare : tubeShare (1 + v) = v := by
        rcases tubeShare_cases (1 + v) with ⟨e1, e⟩ | ⟨e1, e2, e⟩ | ⟨e2, e⟩ <;>
          linarith [v.2.1, v.2.2]
      have hg : 2 * r + r * -(√2 / 2) = 1 * tubeGap r := by rw [tubeGap]; ring
      rw [stripPoint_apply, tubePoint_apply hT hv, tubeCoords, hshare,
        (hT.tubeDist_cases 0 hv).2.1 (by linarith [v.2.1]) (by linarith [v.2.2]),
        cos_sin_tubeAngle_zero.1, cos_sin_tubeAngle_zero.2, hg]
      rfl
    strip_fst := fun t => (hfst (t, 0)).2 rfl
    strip_snd := fun t => (hsnd (t, 1)).2 rfl
    strip_mem := fun t v hq => by
      rcases hq with ⟨hx | hx, -⟩ | ⟨hx, -⟩
      · exact Or.inr (Or.inl ((hfst (t, v)).1 hx))
      · exact Or.inr (Or.inr ((hsnd (t, v)).1 hx))
      · have hr := hT.fst.radius_pos
        have hg := tubeGap_pos hr
        have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        have h0 : 0 ≤ r * (√2 / 2) := by positivity
        have ht : t * tubeGap r ≤ tubeGap r := mul_le_of_le_one_left hg.le t.2.2
        rw [tubeRadiusSq, stripPoint_apply, stripPoint_apply, (stripCoords_two_three _ _ _ _ _).1,
          (stripCoords_two_three _ _ _ _ _).2] at hx
        have hgap : r * (√2 / 2) = 2 * r - tubeGap r := by rw [tubeGap]; ring
        have hsq : (2 * r - t * tubeGap r) ^ 2 = (r * (√2 / 2)) ^ 2 := by
          linear_combination hx / 2 - r ^ 2 / 4 * h2
        have he := (sq_eq_sq₀ (by linarith) h0).1 hsq
        refine Or.inl (Subtype.ext (mul_right_cancel₀ hg.ne' ?_))
        change (t : ℝ) * tubeGap r = 1 * tubeGap r
        linarith }

end Model

/-- **Every tubed piece is an annulus** with a normal disc at each boundary circle.  The discs do
not meet, and the tube between them is parallel to an edge. -/
theorem exists_tubeAttachment {A : Set (stdSimplex ℝ (Fin 4))} (hA : IsTubedPiece A) :
    ∃ (D E : Set (stdSimplex ℝ (Fin 4))) (a b : Fin 4), IsNormalDisc D ∧ IsNormalDisc E ∧
      Disjoint D E ∧ a ≠ b ∧ Nonempty (TubeAttachment A D E a b) := by
  obtain ⟨φ, π, c, d, r, hφ, h, rfl⟩ := hA
  refine ⟨φ '' {x | affineValue c x = 0}, φ '' {x | affineValue d x = 0}, π 0, π 1,
    ⟨φ, c, hφ, fun i => (h.1 i).1, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, rfl⟩,
    ⟨φ, d, hφ, fun i => (h.1 i).2, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2.1⟩, rfl⟩,
    disjoint_image_of_injective φ.injective (disjoint_left.2 h.2.2.2.2.2.1),
    π.injective.ne (by decide), ⟨(tubeAttachment h).image hφ⟩⟩

end Checks

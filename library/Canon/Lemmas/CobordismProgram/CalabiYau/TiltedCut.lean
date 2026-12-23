import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Canon.Lemmas.CobordismProgram.CalabiYau.HemisphereCut
import Canon.Lemmas.CobordismProgram.CalabiYau.PlaneDisc

/-!
# Hemispheres along every tilt

For every tilt `c ≠ 0` of length at most one the disc over the plane of the first two coordinates
has a cut of its circle into hemispheres.  The time of the point of the circle over `w` is
`c · w`, so the two sides are split by the line orthogonal to the tilt.

## Main definitions

* `CobordismProgram.tiltedCut p e hc hc₀`: the cut.

## Main results

* `CobordismProgram.exists_isCircleCut_tilt`: it is a cut into hemispheres of a round disc with
  that tilt, and the times of its circle are `c · w`.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

variable {c : Fin 2 → ℝ}

/-- Half the width of the middle of a cut along the tilt `c`. -/
def cutWidth (c : Fin 2 → ℝ) : ℝ := (c 0 ^ 2 + c 1 ^ 2) / 2

/-- The width is positive for a tilt other than zero. -/
theorem cutWidth_pos (hc₀ : c ≠ 0) : 0 < cutWidth c := by
  refine div_pos (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h => hc₀ ?_) two_pos
  obtain ⟨h₀, h₁⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
  exact funext (Fin.forall_fin_two.2 ⟨pow_eq_zero_iff two_ne_zero |>.1 h₀,
    pow_eq_zero_iff two_ne_zero |>.1 h₁⟩)

/-- Three intervals in the first direction, the middle one about `0` and narrower than the tilt,
and the interval `[-4, -2]` in the second. -/
def tiltedCutIntervals (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) (hc₀ : c ≠ 0) :
    ∀ i, IntSimplex ((appendZeroFunctor 1 1).obj (fun _ => ⦋2⦌) i).len 0
  | 0 =>
    { a := fun j _ => ![-4, -cutWidth c, 2] j
      b := fun j _ => ![-2, cutWidth c, 4] j
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun j _ => (show ∀ j : Fin 3, (![-4, -cutWidth c, 2] : Fin 3 → ℝ) j <
        ![-2, cutWidth c, 4] j by
          have := cutWidth_pos hc₀
          simp [Fin.forall_fin_succ]
          norm_num
          linarith) j
      a_mono := fun i j hij _ => by
        have : cutWidth c ≤ 1 := by simp only [cutWidth]; linarith
        have := cutWidth_pos hc₀
        refine Monotone.imp ?_ hij
        exact Fin.monotone_iff_le_succ.2
          (Fin.forall_fin_two.2 ⟨by simp; linarith, by simp; linarith⟩)
      b_mono := fun i j hij _ => by
        have : cutWidth c ≤ 1 := by simp only [cutWidth]; linarith
        have := cutWidth_pos hc₀
        refine Monotone.imp ?_ hij
        exact Fin.monotone_iff_le_succ.2
          (Fin.forall_fin_two.2 ⟨by simp; linarith, by simp; linarith⟩) }
  | 1 => IntSimplex.const 0 0 (-4) (-2) (by norm_num)

/-- The circle with this cut is a bordism: at the times of the middle the tilt and the radius are
independent. -/
theorem isCutGraph_tiltedCut (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) (hc₀ : c ≠ 0) :
    IsCutGraph (tiltedCutIntervals hc hc₀) (tiltedTimes c) := by
  refine ⟨(contDiff_tiltedTimes c).of_le le_top, fun x hx => ?_, fun i j x hx ha hb W => ?_⟩
  · have h : -4 < x.2.1 1 := (hx.2 1).1
    rw [hx.1] at h
    exact (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i =>
      (Real.norm_eq_abs _).trans_le (abs_le_two_of_tiltTimes (w := x.1) h i).le
  have h1 : -4 < x.2.1 1 := (hx.2 1).1
  have h2 : x.2.1 1 < -2 := (hx.2 1).2
  rw [hx.1] at ha hb h1 h2
  have hw : x.1 0 ^ 2 + x.1 1 ^ 2 < 4 := by simp [tiltedTimes] at h1; linarith
  have hw' : 2 < x.1 0 ^ 2 + x.1 1 ^ 2 := by simp [tiltedTimes] at h2; linarith
  obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · have ha' : (![-4, -cutWidth c, 2] : Fin 3 → ℝ) j ≤ c 0 * x.1 0 + c 1 * x.1 1 := ha
    have hb' : c 0 * x.1 0 + c 1 * x.1 1 ≤ (![-2, cutWidth c, 4] : Fin 3 → ℝ) j := hb
    have hcw : (c 0 * x.1 0 + c 1 * x.1 1) ^ 2 < 4 := by
      nlinarith [sq_nonneg (c 0 * x.1 1 - c 1 * x.1 0), sq_nonneg (c 0), sq_nonneg (c 1)]
    have hD : c 0 * x.1 1 - c 1 * x.1 0 ≠ 0 := fun hD => by
      have hpos := cutWidth_pos hc₀
      have hsq : (c 0 * x.1 0 + c 1 * x.1 1) ^ 2 =
          2 * cutWidth c * (x.1 0 ^ 2 + x.1 1 ^ 2) := by
        simp only [cutWidth]
        linear_combination -(c 0 * x.1 1 - c 1 * x.1 0) * hD
      refine (show ∀ j : Fin 3, ¬((![-4, -cutWidth c, 2] : Fin 3 → ℝ) j ≤
          c 0 * x.1 0 + c 1 * x.1 1 ∧ c 0 * x.1 0 + c 1 * x.1 1 ≤
            (![-2, cutWidth c, 4] : Fin 3 → ℝ) j) by
        have : cutWidth c ≤ 1 := by simp only [cutWidth]; linarith
        generalize c 0 * x.1 0 + c 1 * x.1 1 = t at hsq hcw ⊢
        simp [Fin.forall_fin_succ]
        refine ⟨?_, ?_, ?_⟩ <;> intros <;> nlinarith) j ⟨ha', hb'⟩
    refine ⟨![(W 0 * x.1 1 + W 1 / 2 * c 1) * (c 0 * x.1 1 - c 1 * x.1 0)⁻¹,
      -(W 0 * x.1 0 + W 1 / 2 * c 0) * (c 0 * x.1 1 - c 1 * x.1 0)⁻¹], fun m _ => ?_⟩
    rw [fderiv_tiltedTimes]
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨m, rfl⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination W 0 * mul_inv_cancel₀ hD
    · linear_combination W 1 * mul_inv_cancel₀ hD
  · refine ⟨(-W 1 / (2 * (x.1 0 ^ 2 + x.1 1 ^ 2))) • x.1, fun m hm => ?_⟩
    obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
    rw [fderiv_tiltedTimes]
    simp
    field_simp
    ring

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

/-- The circle of tilt `c` cut about the line orthogonal to the tilt, as a composable pair of
1-morphisms. -/
def tiltedCut (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) (hc₀ : c ≠ 0) :
    (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌ :=
  ⟨⟨(tiltedCutIntervals hc hc₀, fun _ : Fin 1 => (StrSimplex.graphSurface
      (tiltedCutIntervals hc hc₀) (tiltedTimes c) (isCutGraph_tiltedCut hc hc₀) p e).graphInf),
    ⟨2, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩, isNoncompactTuple_of_eq_zero rfl _⟩

/-- **A cut into hemispheres exists along every tilt other than zero.**  The round disc `k` has
the plane of the first two coordinates, the tilt `c` and the frame `e` over `p`; on its circle the
time at the point over `w` is `c · w`. -/
theorem exists_isCircleCut_tilt (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) (hc₀ : c ≠ 0) :
    ∃ k : (roundDiscs E : SSet.{0}) _⦋0⦌,
      (∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0,
        z ∈ k.1.1.1.2 (0 : Fin 1) ↔ ∃ (s : ExtSimplex 0) (w a : Fin 2 → ℝ),
          w 0 ^ 2 + w 1 ^ 2 < 4 ∧ z = roundPoint E coordPair c p e s w a) ∧
      IsCircleCut E k (tiltedCut p e hc hc₀) ∧
      ∀ q ∈ cutSide E (tiltedCut p e hc hc₀) 1, ∃ w : Fin 2 → ℝ,
        q.1 = w 0 • coordPair 0 + w 1 • coordPair 1 ∧ q.2.1 0 = c 0 * w 0 + c 1 * w 1 := by
  obtain ⟨k, hk⟩ := exists_roundDisc p e isOrthonormalPair_coordPair hc
  have hcut : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0,
      z ∈ (tiltedCut p e hc hc₀).1.1.2 (0 : Fin 1) ↔ ∃ (w a : Fin 2 → ℝ) (s : ExtSimplex 0),
        (tiltedTimes c w, s) ∈ boxFamily (tiltedCutIntervals hc hc₀) ∧
          z = roundPoint E coordPair c p e s w a := fun z => by
    refine (StrSimplex.mem_graphInf_graphSurface (isCutGraph_tiltedCut hc hc₀) p e z).trans
      (exists₃_congr fun w a s => and_congr_right fun _ => ?_)
    rw [fderiv_tiltedTimes, extendZero_two, extendZero_two]
    rfl
  refine ⟨k, hk, ⟨?_, ?_⟩, ?_⟩
  · rw [discFace_app]
    refine Subtype.ext (Subtype.ext (Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      (funext fun (β : Fin 1) => Set.ext fun z => ?_)))
    · refine IntSimplex.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
        (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · exact funext fun s => (k.2.1 0 0 s).1.symm
      · exact funext fun s => (k.2.1 0 1 s).1.symm
      · exact funext fun s => (k.2.1 0 0 s).2.symm
      · exact funext fun s => (k.2.1 0 1 s).2.symm
    · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      · exact funext fun s => (k.2.1 1 0 s).1.symm
      · exact funext fun s => (k.2.1 1 0 s).2.symm
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    constructor
    · rintro ⟨hz, hbox⟩
      obtain ⟨w, a, s, hb, rfl⟩ := (hcut _).1 hz
      have h : -4 < -(w 0 ^ 2 + w 1 ^ 2) := (hb 1).1
      refine ⟨Set.mem_iUnion.2 ⟨(0 : Fin 1), Set.mem_iUnion.2 ⟨rfl,
        (hk _).2 ⟨s, w, a, by linarith, rfl⟩⟩⟩, Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · exact (k.2.1 0 0 _).1.trans_lt (hbox 0).1
      · exact (hbox 0).2.trans_eq (k.2.1 0 1 _).2.symm
      · exact (k.2.1 1 0 _).1.trans_lt (hbox 1).1
      · exact (hbox 1).2.trans_eq (k.2.1 1 0 _).2.symm
    · rintro ⟨hz, hbox⟩
      obtain ⟨β', hz⟩ := Set.mem_iUnion.1 hz
      obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨s, w, a, -, rfl⟩ := (hk _).1 hz
      have h₀ : -4 < tiltedTimes c w 0 ∧ tiltedTimes c w 0 < 4 :=
        ⟨(k.2.1 0 0 s).1.symm.trans_lt (hbox 0).1, (hbox 0).2.trans_eq (k.2.1 0 1 s).2⟩
      have h₁ : -4 < tiltedTimes c w 1 ∧ tiltedTimes c w 1 < -2 :=
        ⟨(k.2.1 1 0 s).1.symm.trans_lt (hbox 1).1, (hbox 1).2.trans_eq (k.2.1 1 0 s).2⟩
      exact ⟨(hcut _).2 ⟨w, a, s, Fin.forall_fin_two.2 ⟨h₀, h₁⟩, rfl⟩,
        Fin.forall_fin_two.2 ⟨h₀, h₁⟩⟩
  · have := cutWidth_pos hc₀
    rintro _ ⟨g, ⟨hg, hbox⟩, rfl⟩
    refine ⟨fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨(hbox 0).1, ?_⟩, hbox 1⟩⟩, rfl⟩,
      fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨?_, (hbox 0).2⟩, hbox 1⟩⟩, rfl⟩⟩
    · show g.1.1.2.1 0 < cutWidth c
      linarith
    · show -cutWidth c < g.1.1.2.1 0
      linarith
  · rintro _ ⟨g, ⟨hg, -⟩, rfl⟩
    obtain ⟨w, a, s, -, rfl⟩ := (hcut _).1 hg
    exact ⟨w, rfl, rfl⟩

end CobordismProgram

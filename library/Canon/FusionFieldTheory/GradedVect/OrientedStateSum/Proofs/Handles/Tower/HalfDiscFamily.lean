/-
The half disc of a cut bridge as an oriented square.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Margins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.RegularLevel
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedFraming

/-!
# The square of a half disc exists

In intervals that suit a half disc of a cut bridge, the part of the level over `y > 0` is a
square of bordisms. It carries a frame continuous in the point: with `v` the derivative and `n`
its length, the vectors `(n² - e n v₀) eⱼ - vⱼ (v - e n e₀)` for the coordinates `j` of the slice
are tangent, and they are independent as `e v₀ < n` on the member. So the square is oriented by
either sign, and it is joined to the standard disc.

## Main results

* `FusionFieldTheory.Handles.Tower.IsHalfDisc.isBordismFamily`: the square of bordisms.
* `FusionFieldTheory.Handles.Tower.exists_halfDiscSquare`: **the oriented square of a half disc**,
  joined to the standard disc.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open Surface.StandardModel
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.RotationSphere (discIndex)
open scoped Topology ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ} {lam : Fin g → ℝ} {i : Fin g} {t o e x₀ y₀ η : ℝ} {l : ℕ}
  {I : IntervalGrid (fun _ : Fin 2 => 1) l}

/-- The point of space with given coordinates in the square of a half slab. -/
def spacePoint (o e : ℝ) (w : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[o + e * w.2 1, w.2 0, w.1 0]

/-- The coordinates of the square are bijective. -/
theorem spacePoint_inverse (h : e = 1 ∨ e = -1) (o : ℝ) :
    Function.LeftInverse (spacePoint o e) (squarePoint o e) ∧
      Function.RightInverse (spacePoint o e) (squarePoint o e) := by
  constructor
  · intro q
    ext j
    rcases h with rfl | rfl <;> fin_cases j <;> simp [spacePoint, squarePoint]
  · intro w
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j
      simp [spacePoint, squarePoint]
    · rcases h with rfl | rfl <;> fin_cases j <;> simp [spacePoint, squarePoint]

/-- A point of space as a point of the square at a parameter. -/
def halfDiscPoint (o e : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) × Canon.TopologicalSimplex l) : Point 2 l :=
  inclPoint 1 (squarePoint o e u.1, u.2)

/-- The points of the square move continuously with those of space. -/
theorem continuous_halfDiscPoint : Continuous (halfDiscPoint (l := l) o e) :=
  (continuous_inclPoint 1).comp (((continuous_iff_continuousAt.2 fun q =>
    (hasFDerivAt_squarePoint o e q).continuousAt).comp continuous_fst).prodMk continuous_snd)

/-- The derivative does not vanish at the points of the level in the square, and along `e x` it
is less than its length. -/
theorem IsHalfDisc.lt_length (h : IsHalfDisc g lam i t e x₀ y₀ η)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : height g lam q = t) (hq₁ : 0 < q 1)
    (h₀ : 0 ≤ e * (q 0 - centre g i)) (habs : |q 0 - centre g i| ≤ halfWidth g + η) :
    fderiv ℝ (height g lam) q ≠ 0 ∧
      e * fderiv ℝ (height g lam) q (EuclideanSpace.single 0 1) <
        √(∑ j, fderiv ℝ (height g lam) q (EuclideanSpace.single j 1) ^ 2) := by
  by_cases hd : fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0 ∧
      fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0
  · obtain rfl := h.eq_of_partial_eq_zero hq hq₁ h₀ habs hd.1 hd.2
    exact ⟨fun h0 => by simpa [h0] using h.descends, h.descends.trans_le (Real.sqrt_nonneg _)⟩
  · refine ⟨fun h0 => hd (by simp [h0]), Real.lt_sqrt_of_sq_lt ?_⟩
    have hee : e ^ 2 = 1 := by rcases h.sign with rfl | rfl <;> norm_num
    rw [mul_pow, hee, one_mul, Fin.sum_univ_three]
    rcases not_and_or.1 hd with h' | h' <;> nlinarith [sq_pos_of_ne_zero h',
      sq_nonneg (fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1)),
      sq_nonneg (fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1))]

/-- The points of the level that can lie in the square form a compact set. -/
theorem isCompact_level (hlam : ∀ j, 0 ≤ lam j) :
    IsCompact {q | height g lam q = t ∧ halfWidth g ≤ q 1} :=
  (isCompact_height_le hlam t).of_isClosed_subset
    ((isClosed_eq (contDiff_height hlam).continuous continuous_const).inter
      (isClosed_le continuous_const (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
        q 1))) fun _ hq => hq.1.le

/-- **The square of bordisms of a half disc.** -/
theorem IsHalfDisc.isBordismFamily (h : IsHalfDisc g lam i t e x₀ y₀ η)
    (hI : IsHalfDiscGrid g lam i t o e (e * (x₀ - o)) η I) :
    IsBordismFamily I (halfDiscSet g lam t o e I) := by
  have he : e ≠ 0 := fun h0 => by rcases h.sign with h' | h' <;> simp [h0] at h'
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  let C := {q | height g lam q = t ∧ halfWidth g ≤ q 1} ×ˢ
    (univ : Set (Canon.TopologicalSimplex l))
  have hC : IsCompact C := (isCompact_level h.lam_nonneg).prod isCompact_univ
  have hsub : halfDiscSet g lam t o e I ⊆ halfDiscPoint o e '' C := fun p hp => by
    obtain ⟨q, hq, -, hpq, ha, -⟩ := h.exists_point hI hp
    exact ⟨(q, p.2), ⟨⟨hq, ha.le⟩, trivial⟩, hpq⟩
  have hmem : ∀ u ∈ C, timeParam (halfDiscPoint o e u) ∈ I.box →
      halfDiscPoint o e u ∈ halfDiscSet g lam t o e I := fun u hu hb =>
    ⟨hb, u.1, hu.1.1, (halfWidth_pos i).trans_le hu.1.2, by rw [halfDiscPoint, inclPoint_eq]⟩
  refine ⟨fun p hp => hp.1, ⟨1, fun p hp => halfDiscSet_height_eq_zero hp, ?_⟩,
    fun p hp hb => ?_, fun K hK hKI => ?_, ?_, fun p hp r j hj => ?_⟩
  · -- a regular level
    let f := fun w => height g lam (spacePoint o e w)
    have hf : ContDiff ℝ ∞ f := (contDiff_height h.lam_nonneg).comp <| (contDiff_piLp 2).2
      fun j => by fin_cases j <;> simp [spacePoint] <;> fun_prop
    let O : Set (((Fin 1 → ℝ) × (Fin 2 → ℝ)) × Canon.TopologicalSimplex l) :=
      (fun w => (w.1.2, w.2)) ⁻¹' I.box ∩ {w | 0 < w.1.2 0}
    have hO : IsOpen O := (I.isOpen_box.preimage (by fun_prop)).inter
      (isOpen_lt continuous_const (by fun_prop))
    have hset : inclPoint 1 ⁻¹' halfDiscSet g lam t o e I = {w | w ∈ O ∧ f w.1 = t} := by
      ext w
      constructor
      · rintro ⟨hb, q, hq, hq₁, hwq⟩
        rw [inclPoint_eq] at hwq
        have hw : w.1 = squarePoint o e q :=
          Function.LeftInverse.injective projLinear_inclLinear hwq
        rw [inclPoint_eq] at hb
        refine ⟨⟨hb, ?_⟩, ?_⟩
        · show 0 < w.1.2 0
          rwa [hw]
        · simp [f, hw, (spacePoint_inverse h.sign o).1 q, hq]
      · rintro ⟨⟨hb, hw⟩, hft⟩
        rw [mem_preimage, inclPoint_eq]
        exact ⟨hb, _, hft, by simpa [spacePoint] using hw,
          by rw [(spacePoint_inverse h.sign o).2 w.1]⟩
    rw [hset]
    refine isFibrewiseSubmanifold_level hf hO (by simp) fun w hw hwt h0 => ?_
    have hwM : inclPoint 1 w ∈ halfDiscSet g lam t o e I := hset.symm.subset ⟨hw, hwt⟩
    obtain ⟨q, hq, hq₁, hwq, -, -, -, h₀, habs⟩ := h.exists_point hI hwM
    rw [← congrArg Prod.fst (inclPoint_injective hwq)] at h0
    change fderiv ℝ f (squarePoint o e q) = 0 at h0
    have hT : height g lam = f ∘ squarePoint o e :=
      funext fun q' => by simp [f, (spacePoint_inverse h.sign o).1 q']
    have hd : HasFDerivAt (height g lam)
        ((fderiv ℝ f (squarePoint o e q)).comp (squareLinear e)) q := by
      rw [hT]
      exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp q (hasFDerivAt_squarePoint o e q)
    exact (h.lt_length hq hq₁ h₀ habs).1 (by rw [hd.fderiv, h0, ContinuousLinearMap.zero_comp])
  · obtain ⟨u, hu, rfl⟩ := closure_minimal hsub
      (hC.image continuous_halfDiscPoint).isClosed hp
    exact hmem u hu hb
  · have heq : halfDiscSet g lam t o e I ∩ timeParam ⁻¹' K =
        halfDiscPoint o e '' (C ∩ (timeParam ∘ halfDiscPoint o e) ⁻¹' K) := by
      ext p
      constructor
      · rintro ⟨hp, hpK⟩
        obtain ⟨u, hu, rfl⟩ := hsub hp
        exact ⟨u, ⟨hu, hpK⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hK'⟩, rfl⟩
        exact ⟨hmem u hu (hKI hK'), hK'⟩
    rw [heq]
    exact (hC.inter_right (hK.isClosed.preimage
      (continuous_timeParam.comp continuous_halfDiscPoint))).image continuous_halfDiscPoint
  · exact (Bornology.forall_isBounded_image_eval_iff.1 fun j =>
      ((((hC.image continuous_halfDiscPoint).image (continuous_fst.comp continuous_fst)).image
        (continuous_apply j))).isBounded).subset (image_mono hsub)
  · obtain ⟨q, hq, hq₁, hpq, ha, h2, hlow, h₀, habs⟩ := h.exists_point hI hp
    rw [← hpq] at hj
    fin_cases r
    · change q 1 ∈ Icc _ _ at hj
      change Fin 2 at j
      exfalso
      fin_cases j
      · exact absurd (hj.2.trans (hI.low_y p.2)) ha.not_ge
      · exact absurd ((hI.high_y p.2).trans hj.1) h2.not_ge
    · change e * (q 0 - o) ∈ Icc _ _ at hj
      change Fin 2 at j
      fin_cases j
      · exact absurd hj.2 hlow.not_ge
      · rw [← hpq]
        refine surjectsOntoTimesFrom_of_partial (contDiff_height h.lam_nonneg) he
          (fun p' hp' => halfDiscSet_height_eq_zero hp') hq
          (eventually_mem_halfDiscSet hq₁ (hpq.symm ▸ hp.1)) ?_
        by_contra hd
        simp only [not_or, not_not] at hd
        obtain rfl := h.eq_of_partial_eq_zero hq hq₁ h₀ habs hd.1 hd.2
        exact absurd hj.1 (hI.high p.2).not_ge

/-- The frame of a level in the square: a tangent vector for each coordinate of the slice. -/
def levelFrame (e : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (r : Fin 2) :
    EuclideanSpace ℝ (Fin 3) :=
  let n := √(∑ j, d (EuclideanSpace.single j 1) ^ 2)
  (n ^ 2 - e * n * d (EuclideanSpace.single 0 1)) • EuclideanSpace.single r.succ 1 -
    d (EuclideanSpace.single r.succ 1) •
      (∑ j, d (EuclideanSpace.single j 1) • EuclideanSpace.single j 1 -
        (e * n) • EuclideanSpace.single 0 1)

/-- The frame is tangent to the level. -/
theorem map_levelFrame (e : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (r : Fin 2) :
    d (levelFrame e d r) = 0 := by
  simp only [levelFrame, map_sub, map_smul, map_sum, smul_eq_mul]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp only [sq]
  ring

/-- The frame is continuous in the derivative. -/
theorem continuous_levelFrame (e : ℝ) : Continuous (levelFrame e) := by
  unfold levelFrame
  fun_prop

/-- The frame is independent where the derivative along `e x` is less than its length. -/
theorem linearIndependent_levelFrame {e : ℝ} (he : e = 1 ∨ e = -1)
    {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hd : e * d (EuclideanSpace.single 0 1) < √(∑ j, d (EuclideanSpace.single j 1) ^ 2)) :
    LinearIndependent ℝ (levelFrame e d) := by
  rw [show levelFrame e d = ![levelFrame e d 0, levelFrame e d 1] from
    funext fun j => by fin_cases j <;> rfl, LinearIndependent.pair_iff]
  intro a b hab
  set n := √(∑ j, d (EuclideanSpace.single j 1) ^ 2)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  set v₀ := d (EuclideanSpace.single 0 1)
  have hn₀ : 0 < n := hn.lt_of_ne fun h0 => by
    have hle : v₀ ^ 2 ≤ ∑ j, d (EuclideanSpace.single j 1) ^ 2 :=
      Finset.single_le_sum (f := fun j => d (EuclideanSpace.single j 1) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ 0)
    have hz := Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ =>
      sq_nonneg (d (EuclideanSpace.single j 1))) |>.1 h0.symm
    have : v₀ = 0 := sq_eq_zero_iff.1 (le_antisymm (hz ▸ hle) (sq_nonneg _))
    simp [this, ← h0] at hd
  have hc : ∀ j : Fin 3, (a • levelFrame e d 0 + b • levelFrame e d 1) j = 0 := fun j => by
    rw [hab]
    rfl
  simp only [levelFrame, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.single_apply, Fin.sum_univ_three, smul_eq_mul] at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp at h0 h1 h2
  rw [← Fin.sum_univ_three (fun j : Fin 3 => d (EuclideanSpace.single j 1) ^ 2)] at h0 h1 h2
  have hne : v₀ - e * n ≠ 0 := fun h => by
    rcases he with rfl | rfl <;> linarith
  have hs : a * d (EuclideanSpace.single 1 1) + b * d (EuclideanSpace.single 2 1) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hne
    linear_combination -h0
  have hA : n ^ 2 - e * n * v₀ ≠ 0 := (by nlinarith : (0 : ℝ) < n ^ 2 - e * n * v₀).ne'
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right hA
    linear_combination h1 + d (EuclideanSpace.single 1 1) * hs
  · refine (mul_eq_zero.1 ?_).resolve_right hA
    linear_combination h2 + d (EuclideanSpace.single 2 1) * hs

/-- **The oriented square of a half disc**, joined to the standard disc. -/
theorem exists_halfDiscSquare (h : IsHalfDisc g lam i t e x₀ y₀ η)
    {J : IntervalGrid (fun _ : Fin 2 => 1) (⦋0⦌ : SimplexCategory).len}
    (hJ : IsHalfDiscGrid g lam i t o e (e * (x₀ - o)) η J) (s : Signs 2) :
    ∃ z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌,
      z.1.intervals = J ∧ z.1.total = halfDiscSet g lam t o e J ∧
      (∀ (p : z.1.total) (q : EuclideanSpace ℝ (Fin 3)),
        p.1.1 = inclLinear 2 1 (squarePoint o e q) →
          (z.2 : TangentField _ z.1.total).value p = Quotient.mk _ (s, fun r =>
            inclLinear 2 1 (squareLinear e (levelFrame e (fderiv ℝ (height g lam) q) r)))) ∧
      SSet.π₀.mk z = SSet.π₀.mk orientedDisc := by
  let σ : BordismFamily 2 1 (fun _ => 1) (⦋0⦌ : SimplexCategory).len :=
    { intervals := J
      part := fun _ => halfDiscSet g lam t o e J
      isBordismFamily := fun _ => h.isBordismFamily hJ
      disjoint := fun a b hab => absurd (Subsingleton.elim a b) hab }
  have htotal : σ.total = halfDiscSet g lam t o e J := iUnion_const _
  let back : Ambient 2 → EuclideanSpace ℝ (Fin 3) :=
    fun w => spacePoint o e (projLinear 2 1 w)
  let frame : σ.total → Fin 2 → Ambient 2 := fun p r =>
    inclLinear 2 1 (squareLinear e (levelFrame e (fderiv ℝ (height g lam) (back p.1.1)) r))
  have hback : ∀ (q : EuclideanSpace ℝ (Fin 3)), back (inclLinear 2 1 (squarePoint o e q)) = q :=
    fun q => by simp [back, projLinear_inclLinear, (spacePoint_inverse h.sign o).1 q]
  have hframe : Continuous frame := by
    have hb : Continuous back := by
      simp only [back, spacePoint]
      fun_prop
    refine continuous_pi fun r => (inclLinear 2 1).continuous.comp
      ((squareLinear e).continuous.comp (((continuous_apply r).comp (continuous_levelFrame e)).comp
        (((contDiff_height h.lam_nonneg).continuous_fderiv (by simp)).comp
          (hb.comp (continuous_fst.comp continuous_subtype_val)))))
  have hbasis : ∀ p : σ.total, LinearIndependent ℝ (frame p) ∧
      Submodule.span ℝ (range (frame p)) = verticalTangent σ.total p.1 := fun p => by
    have hp : p.1 ∈ halfDiscSet g lam t o e J := htotal.subset p.2
    obtain ⟨q, hq, hq₁, hpq, -, -, -, h₀, habs⟩ := h.exists_point hJ hp
    have hpb : back p.1.1 = q := by rw [← hpq, inclPoint_eq, hback]
    obtain ⟨hne, hlt⟩ := h.lt_length hq hq₁ h₀ habs
    have hinj : Function.Injective fun v => inclLinear 2 1 (squareLinear e v) :=
      (Function.LeftInverse.injective projLinear_inclLinear).comp fun v w hvw => by
        simp only [squareLinear_apply, Prod.mk.injEq, funext_iff, Fin.forall_fin_one,
          Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hvw
        ext j
        fin_cases j
        · exact mul_left_cancel₀ (fun h0 => by
            rcases h.sign with h' | h' <;> simp [h0] at h') hvw.2.2
        · exact hvw.2.1
        · exact hvw.1
    have hli : LinearIndependent ℝ (frame p) := by
      simp only [frame, hpb]
      exact (linearIndependent_levelFrame h.sign hlt).map' ((inclLinear 2 1).toLinearMap.comp
        (squareLinear e).toLinearMap) (LinearMap.ker_eq_bot.2 hinj)
    obtain ⟨hrank, hfin⟩ := (h.isBordismFamily hJ).finrank_verticalTangent hp
    refine ⟨hli, ?_⟩
    rw [congrArg (fun M => verticalTangent M p.1) htotal]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 fun r => ?_))
      ((finrank_span_eq_card hli).trans ((Fintype.card_fin 2).trans hrank.symm))
    simp only [frame, hpb]
    have hv := squareLinear_mem_verticalTangent (o := o) (e := e) (contDiff_height h.lam_nonneg)
      (fun p' hp' => halfDiscSet_height_eq_zero hp') hq
      (eventually_mem_halfDiscSet hq₁ (hpq.symm ▸ hp.1)) hne (map_levelFrame e _ r)
    rwa [hpq] at hv
  let φ : TangentField (structureClassType 2 (Signs 2)) σ.total :=
    { value := fun p => Quotient.mk _ (s, frame p)
      continuous_value := continuous_quotient_mk'.comp (continuous_const.prodMk hframe)
      isAdmissible := fun p u v huv => by
        obtain ⟨a, -, rfl⟩ := Quotient.exact huv
        obtain ⟨hli, hspan⟩ := hbasis p
        refine ⟨?_, (span_range_frameSMul _ _).trans hspan⟩
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
          ← Set.finrank]
        exact linearIndependent_iff_card_eq_finrank_span.1 hli }
  refine ⟨⟨σ, φ⟩, rfl, htotal, fun p q hpq => ?_, π₀_mk_eq_orientedDisc_of_halfDisc _ h hJ htotal⟩
  change Quotient.mk _ (s, frame p) = _
  simp only [frame, hpq, hback]

end FusionFieldTheory.Handles.Tower

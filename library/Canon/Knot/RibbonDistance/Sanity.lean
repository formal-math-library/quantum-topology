/-
Tests for ribbon concordances with a given number of saddles and for the ribbon distance.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.Concordance.Sanity
import Canon.Knot.RibbonConcordance
import Canon.Knot.RibbonConcordance.Sanity
import Canon.Knot.RibbonDistance
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConcordanceSurface
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.DippedAnnulus

/-!
# Tests for the ribbon distance

* A product annulus, and the track of an isotopy, are ribbon concordances without saddles, so
  isotopic knots have distance `0`; they are none with one saddle: the count is exact, while the
  distance allows fewer saddles at each step.
* The distance is symmetric, satisfies the strong triangle inequality, is finite only for
  concordant knots, and is infinite for the trefoil and the unknot.
* A dipped annulus with a saddle is a ribbon concordance with some number of saddles but not with
  none; one with a maximum and one with circles of degenerate critical points are none at all.
* A ribbon concordance in `ℝ³` gives a link cobordism that is a ribbon concordance.
-/

namespace Knot.RibbonDistanceTest

open scoped Manifold ContDiff Topology
open Set Filter Metric

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K K' K'' : Link I M 1}

/-- Property. A concordance whose height is the parameter is ribbon without saddles. -/
theorem isRibbonConcordanceWith_of_snd {F : ℝ × ℝ → M × ℝ} (h : IsConcordance K K' F)
    (hF : ∀ r, (F r).2 = r.2) : IsRibbonConcordanceWith K K' F 0 := by
  have hne : ∀ r, fderiv ℝ (fun q => (F q).2) r ≠ 0 := by
    intro r h0
    have h' := DFunLike.congr_fun h0 ((0 : ℝ), (1 : ℝ))
    rw [show (fun q => (F q).2) = fun q : ℝ × ℝ => q.2 from funext hF,
      show fderiv ℝ (fun q : ℝ × ℝ => q.2) r = ContinuousLinearMap.snd ℝ ℝ ℝ from
        hasFDerivAt_snd.fderiv] at h'
    simp at h'
  refine ⟨h, fun r hr => absurd hr (hne r), ?_⟩
  rw [show {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧ IsSaddleAt (fun q => (F q).2) r} = ∅ from
    eq_empty_iff_forall_notMem.2 fun r hr => hne r hr.2.1]
  simp

/-- Example. The product annulus is a ribbon concordance without saddles. -/
theorem isRibbonConcordanceWith_product (K : Link I M 1) :
    IsRibbonConcordanceWith K K (fun p : ℝ × ℝ => (K 0 p.1, p.2)) 0 :=
  isRibbonConcordanceWith_of_snd (isConcordance_cylinder K) fun _ => rfl

/-- Property. The number of saddles is determined by the concordance. -/
theorem isRibbonConcordanceWith_unique {F : ℝ × ℝ → M × ℝ} {k l : ℕ}
    (h : IsRibbonConcordanceWith K K' F k) (h' : IsRibbonConcordanceWith K K' F l) : k = l := by
  exact_mod_cast h.2.2.symm.trans h'.2.2

/-- Non-example. The product annulus is no ribbon concordance with one saddle. -/
theorem not_isRibbonConcordanceWith_product_one (K : Link I M 1) :
    ¬ IsRibbonConcordanceWith K K (fun p : ℝ × ℝ => (K 0 p.1, p.2)) 1 := fun h =>
  zero_ne_one (isRibbonConcordanceWith_unique (isRibbonConcordanceWith_product K) h)

/-- Property. A ribbon concordance with a saddle in one period has a positive saddle count. -/
theorem saddle_count {F : ℝ × ℝ → M × ℝ} {k : ℕ} (h : IsRibbonConcordanceWith K K' F k)
    {r : ℝ × ℝ} (h1 : r.1 ∈ Ico 0 (2 * Real.pi)) (hr : IsSaddleAt (fun q => (F q).2) r) :
    1 ≤ k := by
  have h' : (1 : ℕ∞) ≤ (k : ℕ∞) :=
    (Set.one_le_encard_iff_nonempty.2 (show Set.Nonempty {r : ℝ × ℝ |
      r.1 ∈ Ico 0 (2 * Real.pi) ∧ IsSaddleAt (fun q => (F q).2) r} from ⟨r, h1, hr⟩)).trans h.2.2.le
  exact_mod_cast h'

/-- Property. A ribbon concordance in either direction bounds the distance. -/
theorem ribbonDistance_le {F : ℝ × ℝ → M × ℝ} {k : ℕ} (h : IsRibbonConcordanceWith K K' F k) :
    ribbonDistance K K' ≤ k ∧ ribbonDistance K' K ≤ k :=
  ⟨sInf_le ⟨k, .single ⟨F, k, Set.mem_Iic.2 le_rfl, Or.inl h⟩, rfl⟩,
    sInf_le ⟨k, .single ⟨F, k, Set.mem_Iic.2 le_rfl, Or.inr h⟩, rfl⟩⟩

/-- Value. A knot is at distance `0` from itself. -/
theorem ribbonDistance_self (K : Link I M 1) : ribbonDistance K K = 0 :=
  nonpos_iff_eq_zero.1 ((ribbonDistance_le (isRibbonConcordanceWith_product K)).1.trans (by simp))

/-- Value. Isotopic knots are at distance `0`. -/
theorem ribbonDistance_of_isotopic (h : K.IsotopicB K') : ribbonDistance K K' = 0 := by
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := h
  have hφ : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hc := isConcordance_track (Φ := Φ) (hΦ 0) hφ (a := 0) (b := 1) (ε := 1 / 3) (by norm_num)
    (fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun u hu => Real.smoothTransition.one_of_one_le (by linarith))
  exact nonpos_iff_eq_zero.1
    ((ribbonDistance_le (isRibbonConcordanceWith_of_snd hc fun _ => rfl)).1.trans (by simp))

/-- Property. The distance is symmetric. -/
theorem ribbonDistance_comm (K K' : Link I M 1) : ribbonDistance K K' = ribbonDistance K' K := by
  have key : ∀ (L L' : Link I M 1) (k : ℕ), Relation.ReflTransGen
      (fun A B => ∃ F, ∃ b ∈ Iic k, IsRibbonConcordanceWith A B F b ∨
        IsRibbonConcordanceWith B A F b) L L' →
      Relation.ReflTransGen
      (fun A B => ∃ F, ∃ b ∈ Iic k, IsRibbonConcordanceWith A B F b ∨
        IsRibbonConcordanceWith B A F b) L' L := by
    intro L L' k h
    induction h with
    | refl => exact .refl
    | tail _ h₂ ih =>
      obtain ⟨F, b, hb, hF⟩ := h₂
      exact ih.head ⟨F, b, hb, hF.symm⟩
  simp only [ribbonDistance]
  congr 2
  ext k
  exact ⟨key _ _ k, key _ _ k⟩

/-- Property. The distance to `K''` is at most the larger of the two distances through `K'`. -/
theorem ribbonDistance_le_max (K K' K'' : Link I M 1) :
    ribbonDistance K K'' ≤ max (ribbonDistance K K') (ribbonDistance K' K'') := by
  rcases eq_or_ne (max (ribbonDistance K K') (ribbonDistance K' K'')) ⊤ with h | h
  · rw [h]; exact le_top
  have h1 : ribbonDistance K K' ≠ ⊤ := fun e => h (by simp [e])
  have h2 : ribbonDistance K' K'' ≠ ⊤ := fun e => h (by simp [e])
  unfold ribbonDistance at h1 h2 ⊢
  obtain ⟨k, hk, ek⟩ := csInf_mem (s := ((↑) : ℕ → ℕ∞) '' {k : ℕ | Relation.ReflTransGen
    (fun A B => ∃ F, ∃ b ∈ Iic k, IsRibbonConcordanceWith A B F b ∨
        IsRibbonConcordanceWith B A F b) K K'})
    (nonempty_iff_ne_empty.2 fun e => h1 (by rw [e, sInf_empty]))
  obtain ⟨l, hl, el⟩ := csInf_mem (s := ((↑) : ℕ → ℕ∞) '' {k : ℕ | Relation.ReflTransGen
    (fun A B => ∃ F, ∃ b ∈ Iic k, IsRibbonConcordanceWith A B F b ∨
        IsRibbonConcordanceWith B A F b) K' K''})
    (nonempty_iff_ne_empty.2 fun e => h2 (by rw [e, sInf_empty]))
  rw [← ek, ← el]
  refine sInf_le ⟨max k l, ?_, by exact_mod_cast rfl⟩
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.mono (fun A B => ?_) _ _ hk)
    (Relation.ReflTransGen.mono (fun A B => ?_) _ _ hl)
  · rintro ⟨F, b, hb, hF⟩
    exact ⟨F, b, hb.trans (le_max_left k l), hF⟩
  · rintro ⟨F, b, hb, hF⟩
    exact ⟨F, b, hb.trans (le_max_right k l), hF⟩

/-- Property. Knots at finite distance are concordant. -/
theorem concordant_of_ribbonDistance_ne_top (h : ribbonDistance K K' ≠ ⊤) : Concordant K K' := by
  unfold ribbonDistance at h
  obtain ⟨k, hk, -⟩ := csInf_mem (s := ((↑) : ℕ → ℕ∞) '' {k : ℕ | Relation.ReflTransGen
    (fun A B => ∃ F, ∃ b ∈ Iic k, IsRibbonConcordanceWith A B F b ∨
        IsRibbonConcordanceWith B A F b) K K'})
    (nonempty_iff_ne_empty.2 fun e => h (by rw [e, sInf_empty]))
  clear h
  induction hk with
  | refl => exact Concordant.refl K
  | tail _ h₂ ih =>
    obtain ⟨F, b, -, hF | hF⟩ := h₂
    · exact ih.trans ⟨F, hF.1⟩
    · exact ih.trans (Concordant.symm ⟨F, hF.1⟩)

end General

/-- Value. The trefoil is at infinite distance from the unknot. -/
theorem ribbonDistance_rightTrefoil_unknot :
    ribbonDistance rightTrefoil.toSphere unknot.toSphere = ⊤ :=
  by_contra fun h =>
    not_concordant_rightTrefoil_unknot (concordant_of_ribbonDistance_ne_top h)

/-- Example. The dip with a saddle is a ribbon concordance with finitely many saddles, but not
with none; so the two circles are at finite distance. -/
theorem exists_ribbon_with_saddle :
    ∃ F k, IsRibbonConcordanceWith unknot DippedAnnulus.wideUnknot F k ∧
      ¬ IsRibbonConcordanceWith unknot DippedAnnulus.wideUnknot F 0 ∧
      ribbonDistance unknot DippedAnnulus.wideUnknot ≠ ⊤ := by
  obtain ⟨a, ha, hreg⟩ := DippedAnnulus.exists_depth
  set F := DippedAnnulus.annulus a (-1 / 2) (-1 / 2)
  have hc : IsConcordance unknot DippedAnnulus.wideUnknot F :=
    DippedAnnulus.isConcordance ⟨by linarith [ha.1], ha.2.le⟩ (by norm_num)
  have hnd : ∀ r, fderiv ℝ (fun q => (F q).2) r = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) r) := fun r hr =>
    DippedAnnulus.nondegenerate ha hreg (Or.inr ⟨rfl, rfl⟩) hr
  have hfin : {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧
      IsSaddleAt (fun q => (F q).2) r}.Finite :=
    (hc.finite_critical hnd).subset fun r hr => ⟨hr.2.1, hr.1⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hfin.encard_lt_top.ne
  have h : IsRibbonConcordanceWith unknot DippedAnnulus.wideUnknot F k :=
    ⟨hc, fun r hr => ⟨hnd r hr, DippedAnnulus.not_isMaxAt ha r⟩, hk.symm⟩
  refine ⟨F, k, h, fun h0 => ?_, ne_top_of_le_ne_top (by simp) (ribbonDistance_le h).1⟩
  obtain ⟨q, hq1, hq⟩ := DippedAnnulus.exists_isSaddleAt ha hreg
  have := saddle_count h0 (r := q) ⟨hq1.ge, by rw [hq1]; exact Real.two_pi_pos⟩ hq
  omega

/-- Property. The height of a ribbon concordance in `ℝ³` has no local maximum. -/
theorem not_isLocalMax_height
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {k : ℕ}
    (h : IsRibbonConcordanceWith K K' F k) (r : ℝ × ℝ) :
    ¬ IsLocalMax (fun q => (F q).2) r := by
  intro hm
  obtain ⟨hnd, hmax⟩ := h.2.1 r hm.fderiv_eq_zero
  have hs : ContDiff ℝ ∞ fun q => (F q).2 :=
    contDiff_snd.comp (isConcordance_iff_fderiv.1 h.1).1
  obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ (fderiv ℝ fun q => (F q).2) r w w := by
    rcases isMinAt_or_isMaxAt_or_isSaddleAt hs hm.fderiv_eq_zero hnd with h' | h' | h'
    · exact ⟨(1, 0), h'.2 _ (by simp)⟩
    · exact absurd h' hmax
    · exact h'.2.2
  exact absurd hw (not_lt.2 (RibbonConcordanceTest.fderiv_fderiv_nonpos_of_isLocalMax
    hs.contDiffAt hm w))

/-- Property. A ribbon concordance has only finitely many critical points in one period. -/
theorem finite_critical_height
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {k : ℕ}
    (h : IsRibbonConcordanceWith K K' F k) :
    {p : ℝ × ℝ | fderiv ℝ (fun q => (F q).2) p = 0 ∧
      p.1 ∈ Ico (0 : ℝ) (2 * Real.pi)}.Finite :=
  h.1.finite_critical fun r hr => (h.2.1 r hr).1

/-- Property. The saddles may equally be counted over the period from `-π` to `π`. -/
theorem isRibbonConcordanceWith_of_symmetric_period
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {k : ℕ} (h : IsConcordance K K' F)
    (hcrit : ∀ r, fderiv ℝ (fun q => (F q).2) r = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) r) ∧
        ¬ IsMaxAt (fun q => (F q).2) r)
    (hk : {r : ℝ × ℝ | r.1 ∈ Ico (-Real.pi) Real.pi ∧
      IsSaddleAt (fun q => (F q).2) r}.encard = k) :
    IsRibbonConcordanceWith K K' F k := by
  have hg := h.isAnnulusHeight
  refine ⟨h, hcrit, le_antisymm (le_trans ?_ hk.le) (le_trans hk.ge ?_)⟩
  · set m : ℝ × ℝ → ℤ := fun r => if r.1 < Real.pi then 0 else -1
    refine Set.encard_le_encard_of_injOn (f := fun r => r + deck (m r)) ?_ ?_
    · rintro r ⟨⟨hr0, hr1⟩, hr⟩
      refine ⟨?_, ?_⟩
      · simp only [m, Prod.fst_add, deck_fst]
        split_ifs with h'
        · simp only [Int.cast_zero, zero_mul, add_zero, mem_Ico]
          constructor <;> linarith [Real.pi_pos]
        · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, mem_Ico]
          constructor <;> linarith
      · unfold IsSaddleAt
        rw [hg.fderiv_add_deck r (m r),
          fderiv_add_deck_of_forall (fun p => hg.fderiv_add_deck p 1) r (m r)]
        exact hr
    · rintro r ⟨⟨hr0, hr1⟩, -⟩ s ⟨⟨hs0, hs1⟩, -⟩ he
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      simp only [Prod.fst_add, deck_fst, Prod.snd_add, deck_snd, add_zero] at e1 e2
      refine Prod.ext ?_ e2
      simp only [m] at e1
      split_ifs at e1 <;> simp at e1 <;> linarith
  · set m : ℝ × ℝ → ℤ := fun r => if 0 ≤ r.1 then 0 else 1
    refine Set.encard_le_encard_of_injOn (f := fun r => r + deck (m r)) ?_ ?_
    · rintro r ⟨⟨hr0, hr1⟩, hr⟩
      refine ⟨?_, ?_⟩
      · simp only [m, Prod.fst_add, deck_fst]
        split_ifs with h'
        · simp only [Int.cast_zero, zero_mul, add_zero, mem_Ico]
          constructor <;> linarith [Real.pi_pos]
        · simp only [Int.cast_one, one_mul, mem_Ico]
          constructor <;> linarith
      · unfold IsSaddleAt
        rw [hg.fderiv_add_deck r (m r),
          fderiv_add_deck_of_forall (fun p => hg.fderiv_add_deck p 1) r (m r)]
        exact hr
    · rintro r ⟨⟨hr0, hr1⟩, -⟩ s ⟨⟨hs0, hs1⟩, -⟩ he
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      simp only [Prod.fst_add, deck_fst, Prod.snd_add, deck_snd, add_zero] at e1 e2
      refine Prod.ext ?_ e2
      simp only [m] at e1
      split_ifs at e1 <;> simp at e1 <;> linarith

/-- Non-example. A dip with a maximum is a concordance with non-degenerate critical points and is
no ribbon concordance, whatever the bound. -/
theorem exists_concordance_with_maximum :
    ∃ F, IsConcordance unknot DippedAnnulus.wideUnknot F ∧
      ∀ k, ¬ IsRibbonConcordanceWith unknot DippedAnnulus.wideUnknot F k := by
  obtain ⟨a, ha, hreg⟩ := DippedAnnulus.exists_depth
  obtain ⟨q, hq, -⟩ := DippedAnnulus.exists_isMaxAt ha hreg
  exact ⟨_, DippedAnnulus.isConcordance (α := 0) (β := 1) ⟨by linarith [ha.1], ha.2.le⟩
    (by norm_num), fun k h => (h.2.1 q hq.1).2 hq⟩

/-- Non-example. A dip independent of the angle has circles of degenerate critical points, so it
is no ribbon concordance. -/
theorem exists_concordance_degenerate :
    ∃ F, IsConcordance unknot DippedAnnulus.wideUnknot F ∧
      ∀ k, ¬ IsRibbonConcordanceWith unknot DippedAnnulus.wideUnknot F k := by
  obtain ⟨a, ha, -⟩ := DippedAnnulus.exists_depth
  refine ⟨_, DippedAnnulus.isConcordance (α := -1) (β := 0) ⟨by linarith [ha.1], ha.2.le⟩
    (by norm_num), fun k h => ?_⟩
  obtain ⟨u, hu⟩ := DippedAnnulus.exists_critical_circle (show 1 / 8 < a by linarith [ha.1])
  have hcrit := hu 0
  have h10 : ((1 : ℝ), (0 : ℝ)) = 0 := by
    refine (h.2.1 _ hcrit).1 ?_
    rw [map_zero]
    refine ContinuousLinearMap.ext fun w => ?_
    show fderiv ℝ (fderiv ℝ (DippedAnnulus.height a (-1) 0)) _ _ w = 0
    rw [DippedAnnulus.fderiv_fderiv_height]
    simp
  simp at h10

/-- Property. A ribbon concordance in `ℝ³` sweeps a link cobordism that is a ribbon concordance
of links. -/
theorem exists_linkCobordism_isRibbonConcordance
    {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {k : ℕ}
    (h : IsRibbonConcordanceWith K₀ K₁ F k) :
    ∃ S : LinkCobordism K₀ K₁, S.carrier = range F ∧ S.IsRibbonConcordance := by
  obtain ⟨hc, hcrit, -⟩ := h
  obtain ⟨hsm, hper, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hmem, hinj, -⟩ :=
    isConcordance_iff_fderiv.1 hc
  obtain ⟨δ, hδ, hb, ht'⟩ := hc.exists_surface_ends
  set η := min δ (min (1 / 2) (min ε₀ ε₁)) with hη
  have e1 : η ≤ δ := min_le_left _ _
  have e2 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ ε₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ ε₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
    fun p => if p.2 < η then collarCoframe (K₀.velocityAt p.1)
      else if 1 - η < p.2 then collarCoframe (K₁.velocityAt p.1)
      else ((annulusCoframe F p).2, (annulusCoframe F p).1)
  have hpos : ∀ r, 0 < wedge (c (F r)) (fderiv ℝ F r (1, 0)) (fderiv ℝ F r (0, 1)) := by
    intro r
    by_cases hl : (F r).2 < η
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((hb (F r).2 (lt_of_lt_of_le hl e1)).1 (F r).1).1
        ⟨r, rfl⟩)
      rw [Subsingleton.elim i 0] at hs
      have hlt : (F r).2 < ε₀ := lt_of_lt_of_le hl e3
      have hFs : F (s, (F r).2) = F r := by
        rw [h0 s _ hlt]
        exact Prod.ext hs rfl
      have hev : F =ᶠ[𝓝 (s, (F r).2)] fun q : ℝ × ℝ => (K₀ 0 q.1, q.2) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with q hq
        exact h0 q.1 q.2 hq
      simp only [c, if_pos hl]
      rw [← hc.fderiv_eq_of_apply_eq hFs, hev.fderiv_eq, K₀.fderiv_cylinderMap_fst,
        K₀.fderiv_cylinderMap_snd, ← hs, K₀.velocityAt_apply]
      exact wedge_collarCoframe_pos (K₀.deriv_ne_zero 0 s)
    by_cases hu : 1 - η < (F r).2
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((ht' (F r).2 (by linarith)).1 (F r).1).1 ⟨r, rfl⟩)
      rw [Subsingleton.elim i 0] at hs
      have hlt : 1 - ε₁ < (F r).2 := by linarith
      have hFs : F (s, (F r).2) = F r := by
        rw [h1 s _ hlt]
        exact Prod.ext hs rfl
      have hev : F =ᶠ[𝓝 (s, (F r).2)] fun q : ℝ × ℝ => (K₁ 0 q.1, q.2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hlt] with q hq
        exact h1 q.1 q.2 hq
      simp only [c, if_neg hl, if_pos hu]
      rw [← hc.fderiv_eq_of_apply_eq hFs, hev.fderiv_eq, K₁.fderiv_cylinderMap_fst,
        K₁.fderiv_cylinderMap_snd, ← hs, K₁.velocityAt_apply]
      exact wedge_collarCoframe_pos (K₁.deriv_ne_zero 0 s)
    simp only [c, if_neg hl, if_neg hu]
    have := hc.wedge_annulusCoframe r
    simp only [wedge] at this ⊢
    linarith
  have hchart : ∀ t₀, IsPositiveChart (range F) c
      (Ioo (t₀ - Real.pi) (t₀ + Real.pi) ×ˢ univ) F := by
    intro t₀
    refine ⟨isOpen_Ioo.prod isOpen_univ, hsm.contDiffOn, ?_,
      fun V' _ hV' => hc.exists_isOpen_image_range hV', fun q _ => hpos q⟩
    intro x hx y hy he
    have h' := (hc.isPositiveChart_annulus t₀).injOn (x₁ := x.swap) (by simpa using hx)
      (x₂ := y.swap) (by simpa using hy) (by simpa using he)
    exact Prod.swap_injective h'
  let S : LinkCobordism K₀ K₁ :=
    { carrier := range F
      coframe := c
      exists_chart' := by
        rintro _ ⟨r, rfl⟩
        exact ⟨_, _, hchart r.1, r, ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          trivial⟩, rfl⟩
      isCompact' := hc.isCompact_slab
      bottom' := ⟨η, lt_min hδ (lt_min one_half_pos (lt_min hε₀ hε₁)), fun t ht =>
        ⟨(hb t (lt_of_lt_of_le ht e1)).1, fun i s => by
          simp only [c, if_pos ht]
          rw [K₀.velocityAt_apply]⟩⟩
      top' := ⟨η, lt_min hδ (lt_min one_half_pos (lt_min hε₀ hε₁)), fun t ht =>
        ⟨(ht' t (by linarith)).1, fun i s => by
          simp only [c, if_neg (show ¬ t < η by linarith), if_pos ht]
          rw [K₁.velocityAt_apply]⟩⟩ }
  refine ⟨S, rfl, fun p hp => ?_, fun V φ hφ q hq hq0 => ?_⟩
  · obtain ⟨e⟩ := hc.nonempty_homeomorph_slab
    have hconn : IsPreconnected S.surface := by
      have : PreconnectedSpace ↥(range F ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) :=
        e.surjective.denseRange.preconnectedSpace e.continuous
      exact isPreconnected_iff_preconnectedSpace.2 this
    rw [hconn.connectedComponentIn hp]
    refine ⟨⟨e.symm⟩, ⟨(K₀ 0 0, 0), ⟨⟨((0 : ℝ), (0 : ℝ)), h0 0 0 hε₀⟩, le_rfl, zero_le_one⟩, rfl⟩,
      ⟨(K₁ 0 0, 1), ⟨⟨((0 : ℝ), (1 : ℝ)), h1 0 1 (by linarith)⟩, zero_le_one, le_rfl⟩, rfl⟩⟩
  · have hφc : ContDiffAt ℝ ∞ φ q := hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)
    have hS : ∀ᶠ x in 𝓝 q, φ x ∈ range F := by
      filter_upwards [hφ.isOpen.mem_nhds hq] with x hx
      exact hφ.mapsTo hx
    refine ⟨hc.injective_fderiv_fderiv_snd_comp (fun r hr => (hcrit r hr).1) hφc hS
      (hφ.injective_fderiv hq) hq0, ?_⟩
    obtain ⟨r, A, -, hA, hr, hH⟩ := hc.exists_hessian_eq hφc hS (hφ.injective_fderiv hq) hq0
    obtain ⟨hnd, hmax⟩ := hcrit r hr
    obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ (fderiv ℝ fun p => (F p).2) r w w := by
      rcases isMinAt_or_isMaxAt_or_isSaddleAt (contDiff_snd.comp hsm) hr hnd with hm | hm | hm
      · exact ⟨(1, 0), hm.2 _ (by simp)⟩
      · exact absurd hm hmax
      · exact hm.2.2
    obtain ⟨v, rfl⟩ := hA.2 w
    exact ⟨v, by rw [hH]; exact hw⟩

end Knot.RibbonDistanceTest

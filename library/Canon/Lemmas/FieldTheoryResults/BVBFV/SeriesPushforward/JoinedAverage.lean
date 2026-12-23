/-
Averages of series along composite frames.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FrameAverage
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Fubini
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Parameters

/-!
# Averages along composite frames

The average of an average is the average over both families of lines, with the sum of the quadratic
weights, if the exponent of the series couples the first lines to nothing else.

## Main definitions

* `FieldTheoryResults.BVBFV.joinedMatrix`: the sum of the weights.

## Main results

* `FieldTheoryResults.BVBFV.IsFrameAverage.joined`: averages in stages.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open QuantisationTheory.BVBFV
open BVBFV hiding compositeDegree

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

section Lines

variable {G : GradedSpace.{0}} {m m' : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
  {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ}

/-- The quadratic weight of two families of lines. -/
def joinedMatrix (q : Matrix (Fin m) (Fin m) ℝ) (q' : Matrix (Fin m') (Fin m') ℝ) :
    Matrix (Fin (m + m')) (Fin (m + m')) ℝ :=
  (Matrix.fromBlocks q 0 0 q').submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem joinedMatrix_submatrix : (joinedMatrix q q').submatrix finSumFinEquiv finSumFinEquiv =
    Matrix.fromBlocks q 0 0 q' := by
  simp [joinedMatrix]

/-- The joined weight is graded symmetric of degree zero. -/
theorem joinedMatrix_symm
    (h : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (h' : ∀ r s, q' r s = koszulSign ℝ (de' r) (de' s) * q' s r ∧ (de' r + de' s ≠ 0 → q' r s = 0))
    (r s : Fin (m + m')) :
    joinedMatrix q q' r s = koszulSign ℝ (compositeDegree de de' r) (compositeDegree de de' s) *
        joinedMatrix q q' s r ∧
      (compositeDegree de de' r + compositeDegree de de' s ≠ 0 → joinedMatrix q q' r s = 0) := by
  rw [joinedMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply, compositeDegree,
    compositeDegree]
  obtain r | r := finSumFinEquiv.symm r <;> obtain s | s := finSumFinEquiv.symm s
  · exact h r s
  · exact ⟨(mul_zero _).symm, fun _ => rfl⟩
  · exact ⟨(mul_zero _).symm, fun _ => rfl⟩
  · exact h' r s

/-- The quadratic function of two families of lines is the sum of both. -/
theorem seriesQuadratic_joinLines (l : List ((G.prod (lineSpace de')).prod (lineSpace de)).Point) :
    seriesQuadratic (compositeDegree de de') (joinedMatrix q q') G (l.map (joinLines de de')) =
      seriesQuadratic de q (G.prod (lineSpace de')) l +
        comap (forgetLines de _) (seriesQuadratic de' q' G) l := by
  by_cases hl : l.length = 2
  swap
  · rw [comap_eq_zero_of_length _ (seriesQuadratic_eq_zero de' G q') l hl,
      seriesQuadratic_eq_zero de _ q l hl, seriesQuadratic_eq_zero _ G _ _ (by simpa using hl),
      add_zero]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
  have hQ : ∀ (a b : Fin m ⊕ Fin m') (u v : ℝ), constantCoefficient (Complex.I *
      ((u * v * joinedMatrix q q' (finSumFinEquiv a) (finSumFinEquiv b) : ℝ) : ℂ)) (-1) =
      constantCoefficient (Complex.I * ((u * v * Matrix.fromBlocks q 0 0 q' a b : ℝ) : ℂ)) (-1) :=
    fun a b u v => by simp [joinedMatrix]
  have h0 : ∀ u v : ℝ, constantCoefficient (Complex.I * ((u * v * 0 : ℝ) : ℂ)) (-1) = 0 :=
    fun u v => by simp [constantCoefficient, hbarMonomial]
  have e1 : (0 : StateRing) = 0 + (0 + 0) := by simp
  have e2 : (0 : StateRing) = 0 + (0 + 0 + 0) := by simp
  have e3 : ∀ x : StateRing, x = 0 + (x + 0 + 0) := fun x => by simp
  rw [comap_pair]
  obtain ⟨(i | s) | r, u⟩ := x <;> obtain ⟨(j | s') | r', v⟩ := y
  · exact e2
  · exact e2
  · exact e1
  · exact e2
  · exact (hQ (Sum.inr s) (Sum.inr s') u v).trans (e3 _)
  · exact (hQ (Sum.inr s) (Sum.inl r') u v).trans ((h0 u v).trans e1)
  · exact (add_zero _).symm
  · exact (hQ (Sum.inl r) (Sum.inr s') u v).trans ((h0 u v).trans (add_zero _).symm)
  · exact (hQ (Sum.inl r) (Sum.inl r') u v).trans (add_zero _).symm

theorem degree_joinLines (x : ((G.prod (lineSpace de')).prod (lineSpace de)).Point) :
    (G.prod (lineSpace (compositeDegree de de'))).degree (joinLines de de' x).1 =
      ((G.prod (lineSpace de')).prod (lineSpace de)).degree x.1 := by
  obtain ⟨(i | s) | r, t⟩ := x
  exacts [rfl, congrArg (Sum.elim de de') (finSumFinEquiv.symm_apply_apply _),
    congrArg (Sum.elim de de') (finSumFinEquiv.symm_apply_apply _)]

/-- The exponential of the negative of the sum. -/
theorem exp_neg_seriesQuadratic_joinLines
    (h : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (h' : ∀ r s, q' r s = koszulSign ℝ (de' r) (de' s) * q' s r ∧ (de' r + de' s ≠ 0 → q' r s = 0))
    (l : List ((G.prod (lineSpace de')).prod (lineSpace de)).Point) :
    exp (-seriesQuadratic (compositeDegree de de') (joinedMatrix q q') G)
        (l.map (joinLines de de')) =
      mul (comap (forgetLines de _) (exp (-seriesQuadratic de' q' G)))
        (exp (-seriesQuadratic de q _)) l := by
  have hq' := fun r s => (h' r s).2
  rw [exp_comp_map _ degree_joinLines (twist_neg_seriesQuadratic fun r s =>
    (joinedMatrix_symm h h' r s).2), comap_exp _ (twist_neg_seriesQuadratic hq'), ← exp_add
    (fun b => by rw [← comap_twist, twist_neg_seriesQuadratic hq'])
    (twist_neg_seriesQuadratic fun r s => (h r s).2)]
  refine congrFun (congrArg exp (funext fun x => ?_)) l
  rw [Pi.neg_apply, seriesQuadratic_joinLines, Pi.add_apply, Pi.neg_apply, neg_add_rev]
  exact congrArg (· + _) (congrFun (AddMonoidHom.map_neg
    (AddMonoidHom.mk' (comap (forgetLines de _)) (comap_add _)) (seriesQuadratic de' q' _)) x).symm

end Lines

section Frame

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  [Fintype ρ''] {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ}
  {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {M' : Bool × ι × ρ'' → Bool × ι × ρ' → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {L' : Submodule ℝ (Bool × ι × ρ' → ℝ)} {m m' : ℕ}
  {de : Fin m → ℤ} {de' : Fin m' → ℤ} {e f : Fin m → Bool × ι × ρ → ℝ}
  {e' f' : Fin m' → Bool × ι × ρ' → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
  {q' : Matrix (Fin m') (Fin m') ℝ}
  {A F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
  {Ψ : List (compositeSpace n N ι ρ'' aPart deg'').Point → StateRing}

omit [Fintype ρ''] in
/-- The derivatives along the images of the multiples of the coordinates of one degree. -/
theorem sum_imageDerivative_coordinates (hF : F ∈ formalFunctions _ StateRing)
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    {v : Bool × ι × ρ' → ℝ} {k : ℤ} (hv : ∀ y, coordinateDegree deg' y ≠ k → v y = 0) (t : ℝ) :
    (((Finset.univ.filter fun y => coordinateDegree deg' y = k).toList).map fun y =>
      imageDerivative (fibreMap n aPart deg deg' de e M) ⟨Sum.inl (Sum.inl y), v y * t⟩ F).sum =
        residualDerivative F (t • Fintype.linearCombination ℝ M v) := by
  rw [Fintype.linearCombination_apply, Finset.smul_sum, map_sum, Finset.sum_map_toList]
  refine (Finset.sum_congr rfl fun y _ => imageDerivative_coordinate hF (hM y) (v y * t)).trans
    ((Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).trans
      (Finset.sum_congr rfl fun y _ => by rw [smul_smul, mul_comm]))
  rw [hv y fun h => hy (by simp [h]), zero_mul, zero_smul, map_zero]

omit [Fintype ρ''] in
/-- **A restriction of a restriction** is the restriction along the composite frame. -/
theorem comap_parameterMap_fibreMap (hF : F ∈ formalFunctions _ StateRing)
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (he : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0)
    (hM' : ∀ x y, coordinateDegree deg' y ≠ coordinateDegree deg'' x → M' x y = 0)
    (he' : ∀ r y, coordinateDegree deg' y ≠ de' r → e' r y = 0)
    (l : List (((compositeSpace n N ι ρ'' aPart deg'').prod (lineSpace de')).prod
      (lineSpace de)).Point) :
    comap (parameterMap de (fibreMap n aPart deg' deg'' de' e' M'))
        (comap (fibreMap n aPart deg deg' de e M) F) l =
      comap (fibreMap n aPart deg deg'' (compositeDegree de de')
        (joinedFrame M e e') fun x => Fintype.linearCombination ℝ M (M' x)) F
          (l.map (joinLines de de')) := by
  have hsum : ∀ {v : Bool × ι × ρ' → ℝ} {k : ℤ}, (∀ y, coordinateDegree deg' y ≠ k → v y = 0) →
      ∀ (t : ℝ), ∀ F ∈ formalFunctions _ StateRing,
      ((((((Finset.univ.filter fun y => coordinateDegree deg' y = k).toList).map fun y =>
        (⟨Sum.inl y, v y • LinearMap.id (R := ℝ) (M := ℝ)⟩ :
          Σ j, ℝ →ₗ[ℝ] (compositeSpace n N ι ρ' aPart deg').space j)).map fun c =>
        (⟨Sum.inl c.1, c.2⟩ : Σ j, ℝ →ₗ[ℝ]
          ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).space j)).map fun c =>
        (⟨c.1, c.2 t⟩ : ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point)).map
          fun z => imageDerivative (fibreMap n aPart deg deg' de e M) z F).sum =
      residualDerivative F (t • Fintype.linearCombination ℝ M v) := fun hv t F hF => by
    rw [← sum_imageDerivative_coordinates (e := e) hF hM hv t]
    exact congrArg List.sum ((List.map_map ..).trans ((List.map_map ..).trans (List.map_map ..)))
  have hline : ∀ (r : Fin m ⊕ Fin m') (t : ℝ), ∀ F ∈ formalFunctions _ StateRing,
      imageDerivative (fibreMap n aPart deg deg'' (compositeDegree de de')
        (joinedFrame M e e') fun x => Fintype.linearCombination ℝ M (M' x))
          ⟨Sum.inr (finSumFinEquiv r), t⟩ F =
        residualDerivative F
          (t • Sum.elim e (fun s => Fintype.linearCombination ℝ M (e' s)) r) := by
    intro r t F hF
    refine (imageDerivative_line hF (fun y hy => ?_) t).trans ?_
    · rw [joinedFrame, Equiv.symm_apply_apply]
      rw [compositeDegree, Equiv.symm_apply_apply] at hy
      rcases r with r | s
      exacts [he r y hy, linearCombination_eq_zero hM (he' s) y hy]
    · rw [joinedFrame, Equiv.symm_apply_apply]
  refine comap_comap_eq_map ?_ hF l
  rintro ⟨((x | a) | s) | r, t⟩ F hF
  · exact (hsum (hM' x) t F hF).trans
      (imageDerivative_coordinate (M := fun x => Fintype.linearCombination ℝ M (M' x)) hF
        (fun y hy => linearCombination_eq_zero hM (hM' x) y hy) t).symm
  · exact List.sum_singleton
  · exact (hsum (he' s) t F hF).trans (hline (Sum.inr s) t F hF).symm
  · exact List.sum_singleton.trans ((imageDerivative_line hF (he r) t).trans
      (hline (Sum.inl r) t F hF).symm)

/-- An entry of a list has an image in every choice of images. -/
theorem exists_mem_of_mem_choices {V V' : GradedSpace.{0}} {K : GradedMap V' V 0}
    {a : List V'.Point} {k : List V.Point} (hk : k ∈ K.choices a) {x : V'.Point} (hx : x ∈ a) :
    ∃ y ∈ k, y ∈ K.apply x := by
  induction a generalizing k with
  | nil => cases hx
  | cons z a ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨w, hw, hw'⟩ := ih hk' hx
      exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩

omit [Fintype ρ''] in
/-- At order zero a factor without lines and one that vanishes on lists with lines, restricted to
the second frame, have a product that does so. -/
theorem coeff_zero_mul_comap_parameterMap
    {g : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point → StateRing}
    (hg : ∀ l, (∀ x ∈ l, IsMarked IsResidual x) → (∃ x ∈ l, IsLine x) →
      PowerSeries.coeff 0 (g l) = 0)
    (B : List ((compositeSpace n N ι ρ'' aPart deg'').prod (lineSpace de')).Point → StateRing)
    {k : List (((compositeSpace n N ι ρ'' aPart deg'').prod (lineSpace de')).prod
      (lineSpace de)).Point}
    (hk : ∀ x ∈ k, IsMarked (IsMarked IsResidual) x) (hk' : ∃ x ∈ k, IsLine x) :
    PowerSeries.coeff 0 (mul (comap (forgetLines de _) B)
      (comap (parameterMap de (fibreMap n aPart deg' deg'' de' e' M')) g) k) = 0 := by
  rw [mul, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  simp only [Function.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  obtain ⟨x, hx, hx'⟩ := hk'
  rcases mem_or_mem_of_mem_splits hs hx with h1 | h1
  · rw [comap_forgetLines_eq_zero _ _ _ _ ⟨x, h1, hx'⟩, map_zero, zero_mul, mul_zero]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  rw [comap, map_list_sum, List.map_map, List.sum_eq_zero fun a ha => ?_]
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, hy'⟩ := exists_mem_of_mem_choices hc h1
  refine (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans (hg c ?_ ⟨y, hy, ?_⟩)
  · refine (marked_of_mem_choices (p' := IsMarked (IsMarked IsResidual)) _ ?_
      (fun x hx => hk x (mem_of_mem_splits_snd hs x hx)) hc).2
    rintro ⟨((x | a) | s) | r, t⟩ hx y hy
    · obtain ⟨c, hc₁, rfl⟩ := List.mem_map.1 hy
      obtain ⟨c, hc₂, rfl⟩ := List.mem_map.1 hc₁
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc₂
      rfl
    · cases hx
    · obtain ⟨c, hc₁, rfl⟩ := List.mem_map.1 hy
      obtain ⟨c, hc₂, rfl⟩ := List.mem_map.1 hc₁
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc₂
      rfl
    · obtain rfl := List.mem_singleton.1 hy
      trivial
  · obtain ⟨i | r, t⟩ := x
    · cases hx'
    · obtain rfl := List.mem_singleton.1 hy'
      rfl

variable (hF : F ∈ formalFunctions _ StateRing) (hM : IsSymplecticEmbedding n deg deg' M)
  (hM' : IsSymplecticEmbedding n deg' deg'' M') (h : IsFrameAverage M L F Φ de e f q)
  (h' : IsFrameAverage M' L' Φ Ψ de' e' f' q')

include hF hM hM' h h'

/-- The factor along the composite frame. -/
theorem frameFactor_joinLines (l : List (((compositeSpace n N ι ρ'' aPart deg'').prod
      (lineSpace de')).prod (lineSpace de)).Point) :
    frameFactor deg'' (compositeDegree de de') F (fun x => Fintype.linearCombination ℝ M (M' x))
        (joinedFrame M e e') (joinedMatrix q q') (l.map (joinLines de de')) =
      mul (comap (forgetLines de _) (exp (-seriesQuadratic de' q' _)))
        (comap (parameterMap de (fibreMap n aPart deg' deg'' de' e' M'))
          (frameFactor deg' de F M e q)) l := by
  have hq := fun r s => (h.symm r s).2
  rw [frameFactor, mul_comp_map _ degree_joinLines]
  simp only [exp_neg_seriesQuadratic_joinLines h.symm h'.symm,
    ← comap_parameterMap_fibreMap hF hM.1 (fun r y => (h.frame.2.1 r y).1) hM'.1
      fun r y => (h'.frame.2.1 r y).1]
  rw [← mul_exp_frameFactor (M := M) hq, comap_mul, comap_exp _ (twist_seriesQuadratic _ _ _ hq),
    comap_parameterMap_seriesQuadratic, mul_assoc', mul_exp_neg_mul_exp hq]

/-- **Averages in stages**, if the exponent couples the first lines to nothing else. -/
theorem IsFrameAverage.joined (hA : HasExponent IsResidual A F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (hu : ∀ x y, IsLine x → (comap (fibreMap n aPart deg deg' de e M) A -
      seriesQuadratic de q (compositeSpace n N ι ρ' aPart deg')) [x, y] = 0) :
    IsFrameAverage (fun x => Fintype.linearCombination ℝ M (M' x))
      (L ⊔ L'.map (Fintype.linearCombination ℝ M)) F Ψ (compositeDegree de de')
      (joinedFrame M e e') (joinedFrame M f f') (joinedMatrix q q') := by
  have hq' := fun r s => (h'.symm r s).2
  have hQ := joinedMatrix_symm h.symm h'.symm
  let g := frameFactor deg'' (compositeDegree de de') F
    (fun x => Fintype.linearCombination ℝ M (M' x)) (joinedFrame M e e') (joinedMatrix q q')
  have hg : (fun l => g (List.map (joinLines de de') l)) = _ :=
    funext (frameFactor_joinLines hF hM hM' h h')
  -- the average over the first lines
  have hinner : IsSeriesExpectation de q
      ((compositeSpace n N ι ρ'' aPart deg'').prod (lineSpace de'))
      (fun l => g (l.map (joinLines de de'))) (frameFactor deg'' de' Φ M' e' q') := by
    rw [hg]
    exact isSeriesExpectation_mul (twist_exp (twist_neg_seriesQuadratic hq'))
      (isSeriesExpectation_comap (fibreMap n aPart deg' deg'' de' e' M') h.average)
  -- lists with lines count for nothing at order zero
  have hzero : ∀ k : List (((compositeSpace n N ι ρ'' aPart deg'').prod (lineSpace de')).prod
      (lineSpace de)).Point, (∀ x ∈ k, IsMarked (IsMarked IsResidual) x) → (∃ x ∈ k, IsLine x) →
      PowerSeries.coeff 0 (g (k.map (joinLines de de'))) = 0 := fun k hk hk' =>
    (congrArg _ (congrFun hg k)).trans (coeff_zero_mul_comap_parameterMap (fun l =>
      hA.restrict.coeff_zero_eq_zero h.symm (mul_exp_frameFactor fun r s => (h.symm r s).2).symm hu)
        _ hk hk')
  have hcoeff : ∀ r s, PowerSeries.coeff 0 (g [unitLine _ _ r, unitLine _ _ s]) = 0 := fun r s => by
    let x : Fin m ⊕ Fin m' → (((compositeSpace n N ι ρ'' aPart deg'').prod (lineSpace de')).prod
      (lineSpace de)).Point := Sum.elim (unitLine de _) fun s => parameter de _ (unitLine de' _ s)
    have hx : ∀ a, IsMarked (IsMarked IsResidual) (x a) := by rintro (r | r) <;> trivial
    have hx' : ∀ a b, ∀ y ∈ [x a, x b], IsMarked (IsMarked IsResidual) y := fun a b => by
      simp [hx]
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
    obtain r | r := r
    · obtain s | s := s
      exacts [hzero _ (hx' (Sum.inl r) (Sum.inl s)) ⟨_, List.mem_cons_self, rfl⟩,
        hzero _ (hx' (Sum.inl r) (Sum.inr s)) ⟨_, List.mem_cons_self, rfl⟩]
    obtain s | s := s
    · exact hzero _ (hx' (Sum.inr r) (Sum.inl s)) ⟨x (Sum.inl s), by simp, rfl⟩
    refine Eq.trans ?_ ((hinner [unitLine de' _ r, unitLine de' _ s] 0).2.symm.trans
      (h'.coeff_zero r s))
    refine Eq.trans ?_ (finsum_eq_single _ 0 fun j hj => mul_eq_zero_of_right _
      (coeff_iterate_seriesContraction_eq_zero de q _ _ 0 j fun rs hrs =>
        hzero _ (fun y hy => ?_) ?_)).symm
    · simp [hbarMonomial]
      rfl
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
        trivial
      · exact hx' (Sum.inr r) (Sum.inr s) y hy
    · obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_pos (l := rs) (by omega)
      exact ⟨_, List.mem_cons_self, rfl⟩
  refine ⟨isLagrangianFrame_joinedFrame hM h.frame h'.frame, hQ, ?_, hcoeff,
    isSeriesExpectation_of_joinLines joinedMatrix_submatrix h.det_ne_zero h'.det_ne_zero
      (fun r s => (h.symm r s).2) (frameFactor_mem hF fun r s => (hQ r s).1) (fun l K => ?_) hinner
      h'.average⟩
  · rw [joinedMatrix, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero h.det_ne_zero h'.det_ne_zero
  · obtain ⟨B, hB⟩ := hA.restrict.hasShortLists_lines (fun _ => isMarked_of_isLine)
      (by rwa [comap_nil]) hQ hcoeff (mul_exp_frameFactor fun r s => (hQ r s).2).symm K
        (l.map (parameter _ _))
    refine ⟨B, fun t ht => hB _ (fun x hx => ?_) (by rwa [List.length_map])⟩
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    rfl

end Frame

end FieldTheoryResults.BVBFV

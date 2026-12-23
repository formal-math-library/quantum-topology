import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Widen
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismLow.Structured.Proofs.Stage.Deformations

/-!
# Translations in the first position, and bordisms on one side of the hyperplane

Bordisms with fields can be translated in the first coordinate of `ℝ^∞`, by amounts depending
continuously on the parameter; the fields are kept.  A translation by a constant is an automorphism
of bordisms with fields.  A family is bounded in positions, so a large translation puts it on one
side of the hyperplane on which the first coordinate vanishes, keeping what is there already.  So
the bordisms on one side include by a weak equivalence at every index in all bordisms.

## Main definitions

* `CobordismProgram.Walls.translate ρ c`: a translated family with fields.
* `CobordismProgram.Walls.translateBord D c`: translation by a constant.
* `CobordismProgram.Walls.sideOf D ε`: the bordisms on the side of the sign of `ε`.

## Main results

* `CobordismProgram.Walls.isIso_translateBord`.
* `CobordismProgram.Walls.isWeakEquivalence_sideOf_ι_app`, `isLocal_sideOf_ι`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Generic (Move IsChartBound exists_isChartBound)
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n m m' N : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- The vector with first coordinate `r`. -/
def firstVec (n : ℕ) (r : ℝ) : Ambient n := (Pi.single 0 r, 0)

/-- The translation in the first position by amounts depending on the parameter, as a move of the
first `N + 1` coordinates. -/
def translationMove (N : ℕ) (c : C(TopologicalSimplex a.len, ℝ)) :
    Move n (N + 1) (TopologicalSimplex a.len) where
  change q := (Pi.single 0 (c q.2), 0)
  isSmoothAlongFibres :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) × ℝ ↦
        ((Pi.single 0 z.2 : Fin (N + 1) → ℝ), (0 : Fin n → ℝ)))
      (((ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) ↦ ℝ) 0).contDiff.comp
        contDiff_snd).prodMk contDiff_const) c.continuous _
  injective _ _ _ h := add_right_cancel h
  injective_fibreDeriv q := by
    simp [fibreDeriv, Function.Injective]
  bounded := by
    obtain ⟨C, hC⟩ := (isCompact_range
      ((continuous_single (A := fun _ : Fin (N + 1) ↦ ℝ) 0).comp c.continuous)).isBounded
        |>.exists_norm_le
    exact ⟨C, fun q ↦ by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hC _ (mem_range_self q.2)⟩

/-- The derivative of a translation is the identity. -/
theorem tangentMap_translationMove (c : C(TopologicalSimplex a.len, ℝ))
    (p : Ambient n × TopologicalSimplex a.len) :
    (translationMove N c).tangentMap p = ContinuousLinearMap.id ℝ _ := by
  simp [Move.tangentMap, translationMove, fibreDeriv]

/-- A translated point. -/
theorem apply_translationMove (c : C(TopologicalSimplex a.len, ℝ))
    (p : Ambient n × TopologicalSimplex a.len) :
    (translationMove N c).apply p = (p.1 + firstVec n (c p.2), p.2) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) rfl
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [Move.apply, translationMove, inclLinear, firstVec]
    · simp only [Move.apply, translationMove, inclLinear, firstVec]
      by_cases h : j < N + 1
      · simp [Nat.lt_succ_iff.1 h, hj, Fin.ext_iff]
      · have h' : ¬j ≤ N := fun e ↦ h (Nat.lt_succ_iff.2 e)
        simp [h', hj]
  · simp [Move.apply, translationMove, inclLinear, firstVec]

/-- Translations fit every family with the chart bound. -/
theorem fits_translationMove (ρ : BordismFamily n m k a.len) (hN : IsChartBound ρ (N + 1))
    (c : C(TopologicalSimplex a.len, ℝ)) : (translationMove N c).Fits ρ where
  exists_support := ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ Or.inl rfl⟩
  submersive β p hp i j hj := by
    rw [tangentMap_translationMove, ContinuousLinearMap.coe_id, Submodule.map_id]
    refine (ρ.isBordismFamily β).submersive p hp i j ?_
    simpa [apply_translationMove, firstVec] using hj
  chart := hN

/-- A chart bound of a family which is not zero. -/
theorem isChartBound_succ (ρ : BordismFamily n m k a.len) :
    IsChartBound ρ ((exists_isChartBound ρ).choose + 1) :=
  (exists_isChartBound ρ).choose_spec.mono (Nat.le_succ _)

/-- **A family with fields translated in the first position.** -/
def translate (ρ : StructuredFamily (fieldStructure D) m k a)
    (c : C(TopologicalSimplex a.len, ℝ)) : StructuredFamily (fieldStructure D) m k a :=
  Move.moveField ρ (fits_translationMove ρ.family (isChartBound_succ ρ.family) c)

/-- The parts of a translated family are the translated parts. -/
theorem mem_part_translate {ρ : StructuredFamily (fieldStructure D) m k a}
    {c : C(TopologicalSimplex a.len, ℝ)} {β : Fin m} {p : Point n a.len} :
    p ∈ (translate ρ c).family.part β ↔
      (p.1 - firstVec n (c p.2), p.2) ∈ ρ.family.part β := by
  change p ∈ Move.apply _ '' ρ.family.part β ↔ _
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [apply_translationMove] using hq
  · exact fun h ↦ ⟨_, h, by simp [apply_translationMove]⟩

/-- The points of a translated family are the translated points. -/
theorem mem_total_translate {ρ : StructuredFamily (fieldStructure D) m k a}
    {c : C(TopologicalSimplex a.len, ℝ)} {p : Point n a.len} :
    p ∈ (translate ρ c).family.total ↔
      (p.1 - firstVec n (c p.2), p.2) ∈ ρ.family.total := by
  simp only [BordismFamily.total, mem_iUnion, mem_part_translate]

/-- The values of a translated family are the old ones. -/
theorem value_translate (ρ : StructuredFamily (fieldStructure D) m k a)
    (c : C(TopologicalSimplex a.len, ℝ)) (p : (translate ρ c).family.total) :
    value (translate ρ c) p = value ρ ⟨_, mem_total_translate.1 p.2⟩ := by
  let h := fits_translationMove ρ.family (isChartBound_succ ρ.family) c
  change D.map ((translationMove _ c).tangentMap _).toLinearMap (value ρ (h.oldPoint p)) = _
  rw [tangentMap_translationMove, ContinuousLinearMap.coe_id, D.map_id]
  refine congrArg (value ρ) (Subtype.ext ?_)
  refine (Homeomorph.symm_apply_eq _).2 ?_
  exact (Prod.ext (by simp) rfl : p.1 = (p.1.1 - firstVec n (c p.1.2) + firstVec n (c p.1.2),
    p.1.2)).trans (apply_translationMove c (p.1.1 - firstVec n (c p.1.2), p.1.2)).symm

/-- Translated families with equal amounts of translation of equal families are equal. -/
theorem translate_translate (ρ : StructuredFamily (fieldStructure D) m k a)
    (c c' : C(TopologicalSimplex a.len, ℝ)) :
    translate (translate ρ c) c' = translate ρ (c + c') := by
  have e : ∀ p : Point n a.len, p.1 - firstVec n (c' p.2) - firstVec n (c p.2) =
      p.1 - firstVec n ((c + c') p.2) := fun p ↦ by
    refine Prod.ext ?_ (by simp [firstVec])
    simp only [firstVec, Prod.fst_sub, ContinuousMap.add_apply, Pi.single_add]
    abel
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    by simp only [mem_part_translate, e])) fun p hp hp' ↦ ?_
  change value (translate (translate ρ c) c') ⟨p, hp⟩ = value (translate ρ (c + c')) ⟨p, hp'⟩
  rw [value_translate, value_translate, value_translate]
  exact congrArg (value ρ) (Subtype.ext (Prod.ext (e p) rfl))

/-- A translation by zero changes nothing. -/
theorem translate_eq_self (ρ : StructuredFamily (fieldStructure D) m k a)
    (c : C(TopologicalSimplex a.len, ℝ)) (hc : ∀ s, c s = 0) : translate ρ c = ρ := by
  have e : ∀ p : Point n a.len, p.1 - firstVec n (c p.2) = p.1 := fun p ↦ by
    simp [hc, firstVec]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    by simp only [mem_part_translate, e])) fun p hp hp' ↦ ?_
  change value (translate ρ c) ⟨p, hp⟩ = value ρ ⟨p, hp'⟩
  rw [value_translate]
  exact congrArg (value ρ) (Subtype.ext (Prod.ext (e p) rfl))

/-- Translations commute with reindexing. -/
theorem translate_reindex (ρ : StructuredFamily (fieldStructure D) m k b)
    (c : C(TopologicalSimplex b.len, ℝ)) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (translate ρ c).reindex φ g f =
      translate (ρ.reindex φ g f) (c.comp (TopologicalSimplex.map f)) := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    ?_)) fun p hp hp' ↦ ?_
  · rw [mem_part_translate]
    refine and_congr (Iff.of_eq (congrArg (· ∈ _) (Prod.ext (by simp [firstVec, timeParam]) rfl)))
      (exists_congr fun β' ↦ and_congr_right fun _ ↦ ?_)
    exact mem_part_translate
  · change value ((translate ρ c).reindex φ g f) ⟨p, hp⟩ =
      value (translate (ρ.reindex φ g f) _) ⟨p, hp'⟩
    rw [value_translate]
    exact value_translate ρ c (CobordismLow.Opens.basePoint (translate ρ c) φ g f ⟨p, hp⟩)

/-- Translations commute with pullbacks. -/
theorem pullField_translate (ρ : StructuredFamily (fieldStructure D) m k b)
    (c : C(TopologicalSimplex b.len, ℝ))
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    pullField u (translate ρ c) = translate (pullField u ρ) (c.comp u) := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    ?_)) fun p hp hp' ↦ ?_
  · rw [mem_part_translate]
    exact mem_part_translate
  · change value (pullField u (translate ρ c)) ⟨p, hp⟩ =
      value (translate (pullField u ρ) _) ⟨p, hp'⟩
    rw [value_translate]
    exact value_translate ρ c (CobordismLow.DimensionOne.pullPoint u _ ⟨p, hp⟩)

section Constant

variable (D) in
/-- **Translation by a constant**, as a map of bordisms with fields. -/
def translateBord (r : ℝ) : fieldBord D ⟶ fieldBord D where
  app _ :=
    { app := fun L ↦ ↾fun ρ ↦ translate (a := L.unop)
        (ρ : StructuredFamily (fieldStructure D) _ _ _) (ContinuousMap.const _ r)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun ρ ↦
        (translate_reindex (ρ : StructuredFamily (fieldStructure D) _ _ _)
          (ContinuousMap.const _ r) some (fun _ ↦ OrderHom.id) f.unop).symm }
  naturality _ _ u := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ρ ↦ by
    refine (congrArg (fun z : StructuredFamily (fieldStructure D) _ _ _ ↦
      translate (a := L.unop) z (ContinuousMap.const _ r))
        (CobordismLow.Opens.fieldBord_map_apply u ρ)).trans ?_
    refine Eq.trans ?_ (CobordismLow.Opens.fieldBord_map_apply u _).symm
    exact (translate_reindex (ρ : StructuredFamily (fieldStructure D) _ _ _)
      (ContinuousMap.const _ r) _ _ _).symm

/-- Translations by constants are invertible. -/
theorem isIso_translateBord (r : ℝ) : IsIso (translateBord D r) := by
  have h : ∀ r s : ℝ, r + s = 0 → translateBord D r ≫ translateBord D s = 𝟙 _ :=
    fun r s hrs ↦ by
      refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
        fun ρ ↦ ?_)
      refine (translate_translate (a := L.unop)
        (ρ : StructuredFamily (fieldStructure D) _ _ _) _ _).trans ?_
      exact translate_eq_self _ _ fun _ ↦ hrs
  exact ⟨translateBord D (-r), h r (-r) (add_neg_cancel r), h (-r) r (neg_add_cancel r)⟩

end Constant

section Sides

variable (D) in
/-- On the side of the sign of `ε`. -/
def onSideOf (ε : ℝ) : PointProperty D :=
  fun _ _ _ _ p ↦ 0 < ε * p.1.1.1 0

/-- Being on a side is a condition at the points. -/
theorem isPointProperty_onSideOf (ε : ℝ) : IsPointProperty (onSideOf D ε) where
  congr h := by simp only [onSideOf, h.fst_eq]
  isOpen _ := isOpen_lt continuous_const (by fun_prop)

variable (D) in
/-- **The bordisms on the side of the sign of `ε`.** -/
abbrev sideOf (ε : ℝ) : CobordismLow.Local.Sub (fieldBord D) :=
  pointSub (isPointProperty_onSideOf (D := D) ε)

/-- The positions of a family are bounded in the first coordinate. -/
theorem exists_abs_fst_le (ρ : BordismFamily n m k a.len) :
    ∃ R : ℝ, ∀ p ∈ ρ.total, |p.1.1 0| ≤ R := by
  obtain ⟨R, hR⟩ := (Bornology.forall_isBounded_image_eval_iff.2
    ρ.isBordismFamily_total.bounded 0).exists_norm_le
  exact ⟨R, fun p hp ↦ hR _ ⟨p.1.1, ⟨p, hp, rfl⟩, rfl⟩⟩

/-- **One side includes by a weak equivalence at every index.** -/
theorem isWeakEquivalence_sideOf_ι_app {ε : ℝ} (hε : ε ≠ 0) (d : CobordismLow.Local.Index n) :
    HigherCat.IsWeakEquivalence ((sideOf D ε).ι.app d) := by
  let P := CobordismLow.Stage.fieldPullbacks D
  have : SSet.KanComplex ((fieldBord D).obj d) :=
    Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
  have hA : ∀ {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), (sideOf D ε).Mem x ↔
      ∀ s : TopologicalSimplex l,
        (sideOf D ε).Mem (P.pull (ContinuousMap.const (TopologicalSimplex 0) s) x) := fun {l} x ↦
    ⟨fun h s q ↦ h (CobordismLow.DimensionOne.pullPoint (ContinuousMap.const _ s)
        (x : StructuredFamily (fieldStructure D) _ _ _).family q),
      fun h p ↦ h p.1.2 ⟨(p.1.1, stdSimplex.vertex 0), by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        exact mem_iUnion.2 ⟨β, hβ⟩⟩⟩
  have := P.kanComplex_of_pointwise (sideOf D ε) hA
  refine P.isWeakEquivalence_ι_of_deformations (sideOf D ε) fun {l} x hx ↦ ?_
  let τ : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
  obtain ⟨R, hR⟩ := exists_abs_fst_le τ.family
  let C := ε / |ε| * (|R| + 1)
  have hC : ε * C = |ε| * (|R| + 1) := by
    have e : ε * (ε / |ε|) = |ε| := by
      rw [← mul_div_assoc, ← abs_mul_abs_self ε, mul_div_assoc, div_self (abs_ne_zero.2 hε),
        mul_one]
    rw [← mul_assoc, e]
  refine ⟨fun {a} w ↦ translate (pullField (a := ⦋a⦌) (ContinuousMap.snd.comp w) τ)
      ⟨fun s ↦ ((w s).1 : ℝ) * C, by fun_prop⟩, fun {a a'} α w ↦ ?_, fun {a} u ↦ ?_,
    fun {a} w hw p ↦ ?_⟩
  · refine (CobordismLow.DimensionOne.pullField_map α _).symm.trans ?_
    rw [pullField_translate]
    rfl
  · exact translate_eq_self _ _ fun s ↦ zero_mul _
  · let s := w p.1.2
    have hp := mem_total_translate.1 p.2
    let q := CobordismLow.DimensionOne.pullPoint (ContinuousMap.snd.comp w) τ.family ⟨_, hp⟩
    have hx0 : p.1.1.1 0 = q.1.1.1 0 + (s.1 : ℝ) * C := by
      simp [q, s, CobordismLow.DimensionOne.pullPoint, firstVec]
    change 0 < ε * p.1.1.1 0
    rw [hx0, mul_add, mul_left_comm, hC]
    have hb : |q.1.1.1 0| ≤ |R| := (hR q.1 q.2).trans (le_abs_self R)
    rcases hw p.1.2 with h1 | ⟨j, hj⟩
    · have e : |ε * q.1.1.1 0| ≤ |ε| * |R| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      simp only [s, h1, Set.Icc.coe_one, one_mul]
      linarith [neg_abs_le (ε * q.1.1.1 0), abs_pos.2 hε]
    · have hpos : 0 < ε * q.1.1.1 0 := by
        cases l with
        | zero =>
          have h₁ := (w p.1.2).2.2.2
          rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 j] at h₁
          exact absurd (hj.symm.trans h₁) zero_ne_one
        | succ l =>
          obtain ⟨t, ht⟩ := Canon.TopologicalSimplex.exists_map_δ_eq j (w p.1.2).2 hj
          have hmem := hx (SimplexCategory.δ j) fun hs ↦ by
            obtain ⟨i, hi⟩ := hs j
            exact Fin.succAbove_ne j i hi
          rw [← P.pull_map (a := l) (b := l + 1) (SimplexCategory.δ j)] at hmem
          exact hmem ⟨(q.1.1, t), by
            have := q.2
            rw [show q.1 = (q.1.1, TopologicalSimplex.map (SimplexCategory.δ j) t) from
              Prod.ext rfl ht.symm] at this
            simp only [BordismFamily.total, mem_iUnion] at this ⊢
            exact this⟩
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg s.1.2.1 (by positivity))

/-- **One side includes locally.** -/
theorem isLocal_sideOf_ι {ε : ℝ} (hε : ε ≠ 0) : CobordismLow.Local.IsLocal (sideOf D ε).ι :=
  CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_sideOf_ι_app hε)

end Sides

end CobordismProgram.Walls

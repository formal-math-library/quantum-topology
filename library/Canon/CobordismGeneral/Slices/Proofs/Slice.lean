import Canon.CobordismGeneral.Slices.Proofs.Suspension
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Slice

/-!
# Cuts of framed bordisms without critical points

A framed family without critical points of the last time is cut at the middle of the span of the
last intervals.  A frame `w` with last times `b` gives the sliced value with vectors
`w a - (b a / |b|²) • ∑ c, b c • w c`, which keep the level.

## Main definitions

* `CobordismGeneral.Slices.sliceValue`: the sliced value of a frame.
* `CobordismGeneral.Slices.ofRegular`: the slices, at an index.
* `CobordismGeneral.Slices.slice`: the cut with its sliced values.

## Main results

* `CobordismGeneral.Slices.slice_reindex`: cuts commute with maps of parameters.
* `CobordismGeneral.Slices.slice_suspFamily`: the cut of a product is the family.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon Canon.Bordism
open CobordismLow (Opens.value Opens.fieldBord)
open CobordismLow.Slices (IsRegular regularSub levelPoint levelVector middle initGrid sliceFamily
  continuous_levelPoint continuous_middle levelPoint_mem_box_iff mem_total_sliceFamily
  verticalTangent_sliceFamily unitIntervals)

open Matrix

noncomputable section

namespace CobordismGeneral.Slices

variable {n m m' : ℕ} {k k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- The last times of a tuple of vectors. -/
def lastTimes (w : Fin (n + 1) → Ambient (n + 1)) (i : Fin (n + 1)) : ℝ := (w i).2 (Fin.last n)

/-- A vector of the tuple less its part along the combination with the last times as
coefficients. -/
def levelPart (w : Fin (n + 1) → Ambient (n + 1)) (i : Fin (n + 1)) : Ambient (n + 1) :=
  w i - (lastTimes w i / (lastTimes w ⬝ᵥ lastTimes w)) • ∑ c, lastTimes w c • w c

/-- The sliced value of a frame: the parts along the level and the last times. -/
def sliceValue (w : Fin (n + 1) → Ambient (n + 1)) (h : lastTimes w ≠ 0) : (slicedType n).Value :=
  (fun i ↦ dropVec (levelPart w i), ⟨lastTimes w, h⟩)

/-- For two vectors the parts along the level are multiples of the slice vector of
`CobordismLow.Slices`. -/
theorem fst_sliceValue_one (w : Fin 2 → Ambient 2) (h : lastTimes w ≠ 0) (i : Fin 2) :
    (sliceValue w h).1 i =
      (![lastTimes w 1, -lastTimes w 0] i / (lastTimes w 0 ^ 2 + lastTimes w 1 ^ 2)) •
        CobordismLow.Slices.sliceVector w := by
  have hd : 0 < lastTimes w 0 ^ 2 + lastTimes w 1 ^ 2 :=
    CobordismLow.Slices.sq_add_sq_pos ⟨lastTimes w, h⟩
  have hd' : lastTimes w 0 * lastTimes w 0 + lastTimes w 1 * lastTimes w 1 ≠ 0 := by
    nlinarith
  refine Prod.ext (funext fun q ↦ ?_)
      (funext (Fin.forall_fin_one.2 ?_)) <;> fin_cases i <;>
    simp [sliceValue, levelPart, dropVec, CobordismLow.Slices.sliceVector, lastTimes, dotProduct,
      Fin.sum_univ_two] at hd hd' ⊢ <;> field_simp <;> ring

/-- The last time of the combination with the last times as coefficients. -/
theorem sum_smul_last (w : Fin (n + 1) → Ambient (n + 1)) :
    (∑ c, lastTimes w c • w c).2 (Fin.last n) = (lastTimes w ⬝ᵥ lastTimes w) := by
  simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, dotProduct,
    lastTimes]

/-- The parts along the level have no last time. -/
theorem levelPart_last {w : Fin (n + 1) → Ambient (n + 1)} (h : lastTimes w ≠ 0)
    (i : Fin (n + 1)) : (levelPart w i).2 (Fin.last n) = 0 := by
  simp only [levelPart, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, sum_smul_last,
    smul_eq_mul]
  rw [div_mul_cancel₀ _ fun h0 ↦ h (dotProduct_self_eq_zero.1 h0)]
  exact sub_self _

/-- A vector without last time is the level vector of its part along the level. -/
theorem levelVector_dropVec {e : Ambient (n + 1)} (h : e.2 (Fin.last n) = 0) :
    levelVector (dropVec e) = e := by
  refine Prod.ext rfl (funext (Fin.lastCases ?_ fun j ↦ ?_))
  · simpa [levelVector] using h.symm
  · simp [levelVector, dropVec]

/-- Level vectors lie over their vectors. -/
theorem dropVec_levelVector (e : Ambient n) : dropVec (levelVector e) = e :=
  Prod.ext rfl (funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) 0 e.2 j)

/-- The parts along the level of a combination with coefficients orthogonal to the last times. -/
theorem sum_smul_levelPart (w : Fin (n + 1) → Ambient (n + 1)) (c : Fin (n + 1) → ℝ) :
    ∑ i, c i • levelPart w i = ∑ i, c i • w i -
      ((c ⬝ᵥ lastTimes w) / (lastTimes w ⬝ᵥ lastTimes w)) • ∑ j, lastTimes w j • w j := by
  simp only [levelPart, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul,
    ← mul_div_assoc, ← Finset.sum_div, dotProduct]

/-- The sliced value of a frame is admissible on the vectors of its span keeping the level. -/
theorem isAdmissible_sliceValue {T : Submodule ℝ (Ambient (n + 1))}
    {w : Fin (n + 1) → Ambient (n + 1)} (h : lastTimes w ≠ 0) (hli : LinearIndependent ℝ w)
    (hw : Submodule.span ℝ (range w) = T) :
    (slicedType n).IsAdmissible (T.comap levelVector) (sliceValue w h) := by
  have hS : lastTimes w ⬝ᵥ lastTimes w ≠ 0 := fun h0 ↦ h (dotProduct_self_eq_zero.1 h0)
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_, ?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    change levelVector (dropVec (levelPart w i)) ∈ T
    rw [levelVector_dropVec (levelPart_last h i), ← hw]
    exact sub_mem (Submodule.subset_span (mem_range_self i)) (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self c))))
  · have hx' : levelVector x ∈ T := hx
    rw [← hw, Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, hc⟩ := hx'
    have h0 : c ⬝ᵥ lastTimes w = 0 := by
      have := congrFun (congrArg Prod.snd hc) (Fin.last n)
      simpa [Prod.snd_sum, levelVector, lastTimes, dotProduct] using this
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    change ∑ i, c i • dropVec (levelPart w i) = x
    simp only [← map_smul, ← map_sum, sum_smul_levelPart, h0, zero_div, zero_smul, sub_zero, hc]
    exact dropVec_levelVector x
  · change ∑ i, lastTimes w i • dropVec (levelPart w i) = 0
    simp only [← map_smul, ← map_sum, sum_smul_levelPart, div_self hS, one_smul, sub_self,
      map_zero]
  · set r := (c ⬝ᵥ lastTimes w) / (lastTimes w ⬝ᵥ lastTimes w)
    have h0 : ∑ i, c i • levelPart w i = 0 := by
      have e : (∑ i, c i • levelPart w i).2 (Fin.last n) = 0 := by
        simp [Prod.snd_sum, levelPart_last h]
      rw [← levelVector_dropVec e, map_sum]
      simp only [map_smul]
      rw [show ∑ i, c i • dropVec (levelPart w i) = 0 from hc, map_zero]
    refine ⟨r, funext fun i ↦ sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli
      (fun i ↦ c i - r * lastTimes w i) ?_ i)⟩
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [← h0, sum_smul_levelPart]

/-- Sliced values vary continuously where the last times do not all vanish. -/
theorem continuous_sliceValue_comp {X : Type} [TopologicalSpace X]
    {w : X → Fin (n + 1) → Ambient (n + 1)} (hw : Continuous w)
    (h : ∀ x, lastTimes (w x) ≠ 0) : Continuous fun x ↦ sliceValue (w x) (h x) := by
  have hwi : ∀ i, Continuous fun x ↦ w x i := fun i ↦ (continuous_apply i).comp hw
  have hb : ∀ i, Continuous fun x ↦ lastTimes (w x) i := fun i ↦
    (continuous_apply (Fin.last n)).comp (continuous_snd.comp (hwi i))
  have hS : Continuous fun x ↦ (lastTimes (w x) ⬝ᵥ lastTimes (w x)) :=
    (continuous_pi hb).dotProduct (continuous_pi hb)
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) ((continuous_pi hb).subtype_mk _)
  have hp : Continuous fun x ↦ levelPart (w x) i := (hwi i).sub
    (((hb i).div hS fun x h0 ↦ h x (dotProduct_self_eq_zero.1 h0)).smul
      (continuous_finsetSum _ fun c _ ↦ (hb c).smul (hwi c)))
  exact hp.fst.prodMk (continuous_pi fun j ↦ (continuous_apply j.castSucc).comp hp.snd)

section Cut

variable {σ : BordismFamily (n + 1) m k a.len}

/-- A point of the cut as a point of the family on the middle level. -/
def levelBase (h : IsRegular σ) (p : (sliceFamily σ h).total) : σ.total :=
  ⟨levelPoint (middle σ.intervals) p.1, (mem_total_sliceFamily σ).1 p.2⟩

/-- The point of the family under a point of the cut depends continuously on it. -/
theorem continuous_levelBase (h : IsRegular σ) : Continuous (levelBase h) :=
  ((continuous_levelPoint (continuous_middle σ.intervals)).comp continuous_subtype_val).subtype_mk
    _

/-- The last times of the vectors of a framing at a regular point do not all vanish. -/
theorem lastTimes_ne_zero (h : IsRegular σ) (φ : Framing σ.total) (q : σ.total) :
    lastTimes (φ.vec q) ≠ 0 := fun h0 ↦ by
  obtain ⟨e, he, hew⟩ := h q.1 q.2 fun _ ↦ 1
  rw [← φ.span_eq q] at he
  let T : Ambient (n + 1) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
      (LinearMap.snd ℝ (ℕ → ℝ) _)
  have : Submodule.span ℝ (range (φ.vec q)) ≤ LinearMap.ker T :=
    Submodule.span_le.2 (range_subset_iff.2 fun i ↦ congrFun h0 i)
  have h1 : e.2 (Fin.last n) = 1 := hew _ le_rfl
  have h2 : e.2 (Fin.last n) = 0 := this he
  linarith

/-- The sliced values of a framing on the cut. -/
def sliceField (h : IsRegular σ) (φ : Framing σ.total) :
    TangentField (slicedType n) (sliceFamily σ h).total where
  value p := sliceValue (φ.vec (levelBase h p)) (lastTimes_ne_zero h φ _)
  continuous_value := continuous_sliceValue_comp
    (φ.continuous_vec.comp (continuous_levelBase h)) fun p ↦ lastTimes_ne_zero h φ _
  isAdmissible p := by
    rw [verticalTangent_sliceFamily σ p.2]
    exact isAdmissible_sliceValue _ (φ.linearIndependent _) (φ.span_eq (levelBase h p))

end Cut

/-- **The cut** of a framed family without critical points of the last time, with its sliced
values. -/
def slice (σ : StructuredFamily (framingStructure (n + 1)) m k a) (h : IsRegular σ.family) :
    StructuredFamily (fieldStructure (slicedType n)) m (fun i : Fin n ↦ k i.castSucc) a :=
  ⟨sliceFamily σ.family h, sliceField h σ.str⟩

/-- Cuts commute with reindexings which keep the middle level. -/
theorem slice_reindex_of_middle (σ : StructuredFamily (framingStructure (n + 1)) m k b)
    (h : IsRegular σ.family) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (hg : ∀ s, middle (σ.family.intervals.reindex g f) s =
      middle σ.family.intervals (Canon.TopologicalSimplex.map f s)) :
    (slice σ h).reindex φ (fun i ↦ g i.castSucc) f = slice (σ.reindex φ g f) (h.reindex _ _ _) := by
  have hp : ∀ p : Point n a.len,
      (((levelPoint (middle (σ.family.intervals.reindex g f)) p).1,
        Canon.TopologicalSimplex.map f p.2) : Point (n + 1) b.len) =
      levelPoint (middle σ.family.intervals) (p.1, Canon.TopologicalSimplex.map f p.2) := fun p ↦ by
    simp only [levelPoint, hg]
  have hbox := fun p : Point n a.len ↦
    levelPoint_mem_box_iff (σ.family.intervals.reindex g f) p
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p h₁ h₂ ↦ ?_
  · change timeParam p ∈ (initGrid (σ.family.intervals.reindex g f)).box ∧ (∃ β', φ β' = some β ∧
        levelPoint (middle σ.family.intervals) (p.1, Canon.TopologicalSimplex.map f p.2) ∈
          σ.family.part β') ↔
      timeParam (levelPoint (middle (σ.family.intervals.reindex g f)) p) ∈
        (σ.family.intervals.reindex g f).box ∧ ∃ β', φ β' = some β ∧
          ((levelPoint (middle (σ.family.intervals.reindex g f)) p).1,
            Canon.TopologicalSimplex.map f p.2) ∈ σ.family.part β'
    rw [hp, hbox]
  · exact congrArg (fun q : σ.family.total ↦ sliceValue ((σ.str : Framing σ.family.total).vec q)
      (lastTimes_ne_zero h σ.str q)) (Subtype.ext (hp p).symm)

/-- **Cuts commute with maps of parameters.** -/
theorem slice_reindex (σ : StructuredFamily (framingStructure (n + 1)) m k b)
    (h : IsRegular σ.family) (f : a ⟶ b) :
    (slice σ h).reindex some (fun _ ↦ OrderHom.id) f =
      slice (σ.reindex some (fun _ ↦ OrderHom.id) f) (h.reindex _ _ _) :=
  slice_reindex_of_middle σ h some (fun _ ↦ OrderHom.id) f fun _ ↦ rfl

/-- A point on a level lies over itself. -/
theorem dropPoint_levelPoint {l : ℕ} (c : Canon.TopologicalSimplex l → ℝ) (p : Point n l) :
    dropPoint (levelPoint c p) = p :=
  Prod.ext (Prod.ext rfl (funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ j)) rfl

/-- The sliced value of the frame of a product is the given one. -/
theorem sliceValue_suspFrame (x : (slicedType n).Value) (hrel : ∑ i, x.2.1 i • x.1 i = 0)
    (h : lastTimes (suspFrame x) ≠ 0) : sliceValue (suspFrame x) h = x := by
  have hb : lastTimes (suspFrame x) = x.2.1 := funext (suspFrame_last x)
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext hb)
  change dropVec (levelPart (suspFrame x) i) = x.1 i
  simp only [levelPart, map_sub, map_smul, map_sum, hb, dropVec_suspFrame, hrel, smul_zero,
    sub_zero]

/-- **The cut of a product is the family.** -/
theorem slice_suspFamily
    (τ : StructuredFamily (fieldStructure (slicedType n)) m
      (fun j : Fin n ↦ k j.castSucc) a) :
    slice (suspFamily τ : StructuredFamily (framingStructure (n + 1)) m k a)
      (isRegular_suspFamily τ) = τ := by
  have hI : initGrid (suspGrid τ.family.intervals : IntervalGrid k a.len) =
      τ.family.intervals := funext fun j ↦ suspGrid_castSucc _ j
  have hmid : ∀ s, middle (suspGrid τ.family.intervals : IntervalGrid k a.len) s = (1 / 2 : ℝ) :=
    fun s ↦ by
      simp only [middle, suspGrid_last]
      norm_num [unitIntervals]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · change (levelPoint (middle (suspGrid τ.family.intervals : IntervalGrid k a.len)) p).1.2
        (Fin.last n) ∈ Ioo (0 : ℝ) 1 ∧ dropPoint (levelPoint _ p) ∈ τ.family.part β ↔ _
    rw [dropPoint_levelPoint]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rw [show (levelPoint (middle (suspGrid τ.family.intervals : IntervalGrid k a.len)) p).1.2
      (Fin.last n) = middle (suspGrid τ.family.intervals : IntervalGrid k a.len) p.2 from
        Fin.snoc_last (α := fun _ ↦ ℝ) _ _, hmid]
    norm_num
  · have hq : suspBase τ.family (levelBase (isRegular_suspFamily τ) ⟨p, hp⟩) =
        (⟨p, hp'⟩ : τ.family.total) := Subtype.ext (dropPoint_levelPoint _ p)
    exact (sliceValue_suspFrame _ ((τ.str : TangentField _ τ.family.total).isAdmissible _).2.1
      _).trans (congrArg (Opens.value τ) hq)

/-- The slices of the bordisms without critical points at an index. -/
def ofRegular (d : CobordismLow.Local.Index (n + 1)) :
    (regularSub (framingStructure (n + 1))).toDiagram.obj d ⟶
      (Opens.fieldBord (slicedType n)).obj ((forgetLast n).obj d) where
  app L := ↾fun x ↦ slice
    (x.1 : StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len) L.unop) x.2
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ (slice_reindex
    (x.1 : StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len) _) x.2
      f.unop).symm

/-- Slicing inverts the products. -/
theorem toRegular_app_comp_ofRegular (d : CobordismLow.Local.Index (n + 1)) :
    (toRegular (n := n)).app d ≫ ofRegular d = 𝟙 _ :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    slice_suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) x

end CobordismGeneral.Slices

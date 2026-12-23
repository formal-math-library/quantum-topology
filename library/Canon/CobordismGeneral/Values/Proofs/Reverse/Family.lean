import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Reflecting one time of a family of bordisms

The reflection of the ambient space in one time carries a family of bordisms to one over the grid
whose intervals in that direction are negated and listed backwards, and a field to one by its
linear action on values.  Reindexing commutes with this once the maps of interval indices are
conjugated by order reversal in that direction.

## Main definitions

* `CobordismGeneral.Values.reflectTimes i`: the reflection of the ambient space.
* `CobordismGeneral.Values.reverseFamily i`, `reverseStructured i`: the reflected families.

## Main results

* `CobordismGeneral.Values.reverseFamily_reverseFamily`, `reverseStructured_reverseStructured`:
  reflecting twice gives back a family.
* `CobordismGeneral.Values.reverseFamily_reindex`, `reverseStructured_reindex`: reindexing.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value basePoint)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Values

variable {n m m' l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} (i : Fin n)

/-- The coefficient of the reflection in one time: `-1` there and `1` elsewhere. -/
def timeSign (j : Fin n) : ℝ := if j = i then -1 else 1

/-- The coefficient squares to one. -/
theorem timeSign_mul_self (j : Fin n) : timeSign i j * timeSign i j = 1 := by
  unfold timeSign
  split_ifs <;> norm_num

/-- The coefficient in the reflected time. -/
@[simp]
theorem timeSign_self : timeSign i i = -1 := if_pos rfl

/-- The coefficient in another time. -/
theorem timeSign_of_ne {j : Fin n} (h : j ≠ i) : timeSign i j = 1 := if_neg h

/-- The reflection of the ambient space in one time. -/
def reflectTimes : Ambient n →L[ℝ] Ambient n :=
  (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)).prod
    (ContinuousLinearMap.pi fun j ↦ timeSign i j •
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)))

/-- The reflection keeps the spatial coordinates. -/
@[simp]
theorem reflectTimes_fst (e : Ambient n) : (reflectTimes i e).1 = e.1 := rfl

/-- The times of a reflected vector. -/
@[simp]
theorem reflectTimes_snd (e : Ambient n) (j : Fin n) :
    (reflectTimes i e).2 j = timeSign i j * e.2 j := rfl

/-- Reflecting twice is the identity. -/
@[simp]
theorem reflectTimes_reflectTimes (e : Ambient n) : reflectTimes i (reflectTimes i e) = e := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  simp [← mul_assoc, timeSign_mul_self]

/-- The reflection of points, keeping the parameter. -/
def reversePoint (p : Point n l) : Point n l := (reflectTimes i p.1, p.2)

/-- Reflecting a point twice is the identity. -/
@[simp]
theorem reversePoint_reversePoint (p : Point n l) : reversePoint i (reversePoint i p) = p :=
  Prod.ext (reflectTimes_reflectTimes i p.1) rfl

/-- The reflection of points is continuous. -/
theorem continuous_reversePoint : Continuous (reversePoint (l := l) i) :=
  ((reflectTimes i).continuous.comp continuous_fst).prodMk continuous_snd

/-- A sequence of intervals negated and listed backwards. -/
def reverseIntervals {r : ℕ} (I : IntervalFamily r l) : IntervalFamily r l where
  lo j s := -I.hi j.rev s
  hi j s := -I.lo j.rev s
  continuous_lo j := (I.continuous_hi j.rev).neg
  continuous_hi j := (I.continuous_lo j.rev).neg
  lo_lt_hi j s := neg_lt_neg (I.lo_lt_hi j.rev s)
  monotone_lo s _ _ h := neg_le_neg (I.monotone_hi s (Fin.rev_le_rev.2 h))
  monotone_hi s _ _ h := neg_le_neg (I.monotone_lo s (Fin.rev_le_rev.2 h))

/-- Negating twice gives back the intervals. -/
@[simp]
theorem reverseIntervals_reverseIntervals {r : ℕ} (I : IntervalFamily r l) :
    reverseIntervals (reverseIntervals I) = I :=
  IntervalFamily.ext (funext fun j ↦ funext fun s ↦ by simp [reverseIntervals])
    (funext fun j ↦ funext fun s ↦ by simp [reverseIntervals])

/-- A grid with the intervals of one direction negated. -/
def reverseGrid (I : IntervalGrid k l) : IntervalGrid k l :=
  Function.update I i (reverseIntervals (I i))

/-- The intervals in the reflected direction. -/
@[simp]
theorem reverseGrid_self (I : IntervalGrid k l) : reverseGrid i I i = reverseIntervals (I i) :=
  Function.update_self ..

/-- The intervals in another direction. -/
theorem reverseGrid_of_ne (I : IntervalGrid k l) {j : Fin n} (h : j ≠ i) :
    reverseGrid i I j = I j :=
  Function.update_of_ne h ..

/-- Reflecting a grid twice gives it back. -/
@[simp]
theorem reverseGrid_reverseGrid (I : IntervalGrid k l) : reverseGrid i (reverseGrid i I) = I := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · rw [reverseGrid_of_ne i _ h, reverseGrid_of_ne i _ h]

/-- A time lies in a negated interval when its negative lies in the interval. -/
theorem mem_Icc_reverseIntervals {r : ℕ} (I : IntervalFamily r l) (j : Fin (r + 1))
    (s : TopologicalSimplex l) (t : ℝ) :
    t ∈ Icc ((reverseIntervals I).lo j s) ((reverseIntervals I).hi j s) ↔
      -t ∈ Icc (I.lo j.rev s) (I.hi j.rev s) := by
  simp [reverseIntervals, mem_Icc, neg_le, le_neg, and_comm]

/-- A point lies over the box of a reflected grid when its reflection lies over the box. -/
theorem timeParam_mem_box_reverseGrid (I : IntervalGrid k l) (p : Point n l) :
    timeParam p ∈ (reverseGrid i I).box ↔ timeParam (reversePoint i p) ∈ I.box := by
  refine forall_congr' fun j ↦ ?_
  rcases eq_or_ne j i with rfl | h
  · simp [reverseIntervals, timeParam, reversePoint, Fin.rev_last, mem_Ioo, neg_lt, lt_neg,
      and_comm]
  · rw [reverseGrid_of_ne i I h]
    simp [timeParam, reversePoint, timeSign_of_ne i h]

/-- Vertical tangent spaces of reflected sets are reflected. -/
theorem verticalTangent_reversePoint (M : Set (Point n l)) (p : Point n l) :
    verticalTangent (reversePoint i ⁻¹' M) p =
      (verticalTangent M (reversePoint i p)).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) := by
  have key : ∀ (M : Set (Point n l)) (p : Point n l),
      (verticalTangent (reversePoint i ⁻¹' M) p).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) ≤
        verticalTangent M (reversePoint i p) := fun M p ↦ by
    rw [verticalTangent, Submodule.map_span, Submodule.span_le, image_subset_iff]
    intro v hv
    refine Submodule.subset_span ?_
    have himage : reflectTimes i '' fibre (reversePoint i ⁻¹' M) p.2 ⊆
        fibre M (reversePoint i p).2 := image_subset_iff.2 fun e he ↦ he
    obtain ⟨α, Fl, hFl, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hFl
    refine mem_tangentConeAt_of_seq Fl c (fun r ↦ reflectTimes i (d r)) ?_
      (hmem.mono fun r hr ↦ himage ⟨_, hr, map_add _ _ _⟩) ?_
    · simpa [Function.comp_def] using ((reflectTimes i).continuous.tendsto 0).comp hd
    · simpa [Function.comp_def, map_smul] using ((reflectTimes i).continuous.tendsto v).comp hlim
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · exact ⟨_, key M p ⟨v, hv, rfl⟩, reflectTimes_reflectTimes i v⟩
  · have h := key (reversePoint i ⁻¹' M) (reversePoint i p)
    rwa [← preimage_comp, show reversePoint i ∘ reversePoint i = id from
      funext (reversePoint_reversePoint i), preimage_id, reversePoint_reversePoint] at h

/-- The reflection of the finite-dimensional coordinates. -/
def reflectChart (N : ℕ) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (ContinuousLinearMap.pi fun j ↦ timeSign i j •
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)))

/-- Reflecting the coordinates twice is the identity. -/
theorem reflectChart_reflectChart (N : ℕ) (e : (Fin N → ℝ) × (Fin n → ℝ)) :
    reflectChart i N (reflectChart i N e) = e := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  simp [reflectChart, ← mul_assoc, timeSign_mul_self]

/-- The inclusion of finitely many coordinates commutes with the reflection. -/
theorem reversePoint_inclPoint (N : ℕ) (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    reversePoint i (inclPoint N q) = inclPoint N (Prod.map (reflectChart i N) id q) :=
  rfl

/-- A reflected family is a family of bordisms over the reflected grid. -/
theorem isBordismFamily_reversePoint {I : IntervalGrid k l} {M : Set (Point n l)}
    (h : IsBordismFamily I M) : IsBordismFamily (reverseGrid i I) (reversePoint i ⁻¹' M) where
  mem_box p hp := (timeParam_mem_box_reverseGrid i I p).2 (h.mem_box _ hp)
  exists_chart := by
    obtain ⟨N, hN, hsub⟩ := h.exists_chart
    refine ⟨N, fun p hp ↦ hN (reversePoint i p) hp, ?_⟩
    convert hsub.image_of_retraction (reflectChart i N) (reflectChart i N)
      (reflectChart_reflectChart i N) using 1
    ext q
    refine ⟨fun hq ↦ ⟨Prod.map (reflectChart i N) id q, ?_, ?_⟩, ?_⟩
    · change inclPoint N _ ∈ M
      rw [← reversePoint_inclPoint]
      exact hq
    · exact Prod.ext (reflectChart_reflectChart i N q.1) rfl
    · rintro ⟨q, hq, rfl⟩
      change reversePoint i _ ∈ M
      rw [← reversePoint_inclPoint, reversePoint_reversePoint]
      exact hq
  isClosed p hp hbox :=
    h.isClosed _ ((continuous_reversePoint i).closure_preimage_subset M hp)
      ((timeParam_mem_box_reverseGrid i I p).1 hbox)
  proper K hK hKI := by
    let R : (Fin n → ℝ) × TopologicalSimplex l → (Fin n → ℝ) × TopologicalSimplex l := fun q ↦
      (fun j ↦ timeSign i j * q.1 j, q.2)
    have hR : ∀ p : Point n l, timeParam (reversePoint i p) = R (timeParam p) := fun _ ↦ rfl
    have hRR : ∀ q, R (R q) = q := fun q ↦
      Prod.ext (funext fun j ↦ by simp [R, ← mul_assoc, timeSign_mul_self]) rfl
    have hRc : Continuous R := by fun_prop
    have hsub : R '' K ⊆ I.box := by
      rintro _ ⟨q, hq, rfl⟩
      exact (timeParam_mem_box_reverseGrid i I (((0 : ℕ → ℝ), q.1), q.2)).1 (hKI hq)
    convert (h.proper _ (hK.image hRc) hsub).image (continuous_reversePoint i) using 1
    ext p
    constructor
    · rintro ⟨hp, hpK⟩
      exact ⟨reversePoint i p, ⟨hp, _, hpK, (hR p).symm⟩, reversePoint_reversePoint i p⟩
    · rintro ⟨q, ⟨hq, r, hr, hrq⟩, rfl⟩
      refine ⟨by simpa using hq, ?_⟩
      change timeParam (reversePoint i q) ∈ K
      rw [hR, ← hrq, hRR]
      exact hr
  bounded := h.bounded.subset <| by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp, rfl⟩
  submersive p hp j r hr w := by
    rw [verticalTangent_reversePoint]
    obtain ⟨r', hr'⟩ : ∃ r', (reversePoint i p).1.2 j ∈
        Icc ((I j).lo r' p.2) ((I j).hi r' p.2) := by
      rcases eq_or_ne j i with rfl | hj
      · rw [reverseGrid_self, mem_Icc_reverseIntervals] at hr
        exact ⟨_, by simpa [reversePoint] using hr⟩
      · rw [reverseGrid_of_ne i I hj] at hr
        exact ⟨r, by simpa [reversePoint, timeSign_of_ne i hj] using hr⟩
    obtain ⟨v, hv, hvw⟩ :=
      h.submersive _ hp j r' hr' (fun j' ↦ timeSign i j' * w j')
    exact ⟨reflectTimes i v, ⟨v, hv, rfl⟩, fun j' hj' ↦ by
      simp [hvw j' hj', ← mul_assoc, timeSign_mul_self]⟩

/-- **A family of bordisms with one time reflected.** -/
def reverseFamily (σ : BordismFamily n m k l) : BordismFamily n m k l where
  intervals := reverseGrid i σ.intervals
  part β := reversePoint i ⁻¹' σ.part β
  isBordismFamily β := isBordismFamily_reversePoint i (σ.isBordismFamily β)
  disjoint _ _ h := (σ.disjoint h).preimage _

/-- Reflecting twice gives back the family. -/
@[simp]
theorem reverseFamily_reverseFamily (σ : BordismFamily n m k l) :
    reverseFamily i (reverseFamily i σ) = σ :=
  BordismFamily.ext (reverseGrid_reverseGrid i σ.intervals)
    (funext fun β ↦ Set.ext fun p ↦ by simp [reverseFamily])

/-- The points of a reflected family. -/
theorem mem_total_reverseFamily {σ : BordismFamily n m k l} {p : Point n l} :
    p ∈ (reverseFamily i σ).total ↔ reversePoint i p ∈ σ.total := by
  simp [BordismFamily.total, reverseFamily]

/-- The points of a reflected family form the preimage of those of the family. -/
theorem total_reverseFamily (σ : BordismFamily n m k l) :
    (reverseFamily i σ).total = reversePoint i ⁻¹' σ.total :=
  Set.ext fun _ ↦ mem_total_reverseFamily i

variable {i} in
/-- Monotone maps of interval indices conjugated by order reversal in one direction. -/
structure IsReversedIndex (g g' : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)) : Prop where
  /-- The reflected direction is conjugated. -/
  self : ∀ r, g' i r = (g i r.rev).rev
  /-- The other directions are unchanged. -/
  of_ne : ∀ j, j ≠ i → g' j = g j

/-- Reflection of grids commutes with reindexing. -/
theorem reverseGrid_reindex (I : IntervalGrid k b.len)
    {g g' : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)} (hg : IsReversedIndex (i := i) g g')
    (f : a ⟶ b) : reverseGrid i (I.reindex g f) = (reverseGrid i I).reindex g' f := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · refine IntervalFamily.ext (funext fun r ↦ funext fun s ↦ ?_)
      (funext fun r ↦ funext fun s ↦ ?_) <;>
    simp [IntervalGrid.reindex, IntervalFamily.reindex, reverseIntervals, hg.self]
  · rw [reverseGrid_of_ne i _ hj]
    change _ = (reverseGrid i I j).reindex (g' j) f
    rw [reverseGrid_of_ne i _ hj, hg.of_ne j hj]
    rfl

/-- Reflection of families commutes with reindexing. -/
theorem reverseFamily_reindex (σ : BordismFamily n m k b.len) (φ : Fin m → Option (Fin m'))
    {g g' : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)} (hg : IsReversedIndex (i := i) g g')
    (f : a ⟶ b) :
    reverseFamily i (σ.reindex φ g f) = (reverseFamily i σ).reindex φ g' f := by
  refine BordismFamily.ext (reverseGrid_reindex i σ.intervals hg f)
    (funext fun β ↦ Set.ext fun p ↦ ?_)
  refine and_congr ?_ Iff.rfl
  rw [← timeParam_mem_box_reverseGrid, reverseGrid_reindex i σ.intervals hg f]
  rfl

variable {D : FieldType n}

/-- A family with a field, with one time reflected and the values moved by the reflection. -/
def reverseStructured (σ : StructuredFamily (fieldStructure D) m k a) :
    StructuredFamily (fieldStructure D) m k a :=
  ⟨reverseFamily i σ.family, ({
    value := fun p ↦ D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      (value σ ⟨reversePoint i p.1, (mem_total_reverseFamily i).1 p.2⟩)
    continuous_value := D.continuous_map
      ((reflectTimes i).continuous.comp continuous_snd)
      ((σ.str : TangentField D σ.family.total).continuous_value.comp
        (((continuous_reversePoint i).comp continuous_subtype_val).subtype_mk _))
    isAdmissible := fun p ↦ by
      have e := (congrArg (verticalTangent · p.1) (total_reverseFamily i σ.family)).trans
        (verticalTangent_reversePoint i σ.family.total p.1)
      rw [e]
      exact D.isAdmissible_map ((σ.str : TangentField D σ.family.total).isAdmissible
          ⟨_, (mem_total_reverseFamily i).1 p.2⟩)
        (Function.LeftInverse.injective (reflectTimes_reflectTimes i)).injOn } :
      TangentField D (reverseFamily i σ.family).total)⟩

/-- Reflection of families with fields commutes with reindexing. -/
theorem reverseStructured_reindex (σ : StructuredFamily (fieldStructure D) m k b)
    (φ : Fin m → Option (Fin m')) {g g' : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)}
    (hg : IsReversedIndex (i := i) g g') (f : a ⟶ b) :
    reverseStructured i (σ.reindex φ g f) = (reverseStructured i σ).reindex φ g' f :=
  StructuredFamily.eq_of_value_eq (reverseFamily_reindex i σ.family φ hg f)
    fun _ _ _ ↦ congrArg (fun q ↦ D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      (value σ q)) (Subtype.ext rfl)

/-- Reflecting twice gives back a family with a field, when it does so on values. -/
theorem reverseStructured_reverseStructured
    (hD : ∀ x : D.Value, D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      (D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) = x)
    (σ : StructuredFamily (fieldStructure D) m k a) :
    reverseStructured i (reverseStructured i σ) = σ :=
  StructuredFamily.eq_of_value_eq (reverseFamily_reverseFamily i σ.family) fun p _ _ ↦
    (hD _).trans ((σ.str : TangentField D σ.family.total).value_congr
      (reversePoint_reversePoint i p) _ _)

end CobordismGeneral.Values

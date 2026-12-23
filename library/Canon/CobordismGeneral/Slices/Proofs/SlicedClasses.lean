import Canon.CobordismGeneral.Slices.Proofs.SphereBundle
import Canon.CobordismLow.Structured.Proofs.Assembly.Over
import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Classes of stable frames as values on slices

A stable frame and `n` vectors give `n + 1` vectors with the relation of its direction, and
conversely such vectors are pulled back along any frame with their direction.  So the bordisms
with fields of classes of stable frames model the sliced ones, whose last times are any nonzero
vectors: scaling these to length one is a deformation.  The same holds over a set of directions.

## Main definitions

* `CobordismGeneral.Slices.classOf`: the class of a value on slices.
* `CobordismGeneral.Slices.slicedMap n`: classes as values on slices, as a map of diagrams.
* `CobordismGeneral.Slices.slicedOver S`: the sliced bordisms with directions in `S`.
* `CobordismGeneral.Slices.slicedMapOver S`: the map over a set of directions.

## Main results

* `CobordismGeneral.Slices.isWeakEquivalence_slicedMapOver_app`: the map over a set of
  directions is a weak equivalence at every index.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix HigherCat Canon Canon.Bordism
open CobordismLow CobordismLow.Opens
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

/-- A combination of the tangential parts is the combination of the vectors by the first rows. -/
theorem sum_smul_slicedVectors (A : StableFrames n) (v : Fin n → Ambient n)
    (c : Fin (n + 1) → ℝ) :
    ∑ j, c j • slicedVectors A v j = ∑ i : Fin n, (A.matrix *ᵥ c) i.castSucc • v i := by
  simp only [slicedVectors, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- A frame takes its own row to a unit vector. -/
theorem matrix_mulVec_row (A : StableFrames n) (i : Fin (n + 1)) :
    A.matrix *ᵥ A.matrix i = Pi.single i 1 := by
  funext j
  rw [Pi.single_apply, ← Matrix.one_apply, ← A.matrix_mul_transpose]
  rfl

/-- The vectors of the first rows of a frame made from `n + 1` vectors. -/
def pullVectors (A : StableFrames n) (e : Fin (n + 1) → Ambient n) : Fin n → Ambient n :=
  fun i ↦ ∑ j, A.matrix i.castSucc j • e j

/-- Pulling back undoes taking tangential parts. -/
theorem pullVectors_slicedVectors (A : StableFrames n) (v : Fin n → Ambient n) :
    pullVectors A (slicedVectors A v) = v := by
  funext i
  rw [pullVectors, sum_smul_slicedVectors, matrix_mulVec_row,
    Finset.sum_eq_single i (fun l _ hl ↦ by
      rw [Pi.single_eq_of_ne (fun h ↦ hl (Fin.castSucc_injective _ h)), zero_smul])
      fun h ↦ absurd (Finset.mem_univ i) h, Pi.single_eq_same, one_smul]

/-- Taking tangential parts undoes pulling back when the direction gives a relation. -/
theorem slicedVectors_pullVectors (A : StableFrames n) (e : Fin (n + 1) → Ambient n)
    (h : ∑ j, (StableFrames.direction A).1 j • e j = 0) :
    slicedVectors A (pullVectors A e) = e := by
  funext j
  have hT : ∀ k, (∑ i : Fin n, A.matrix i.castSucc j * A.matrix i.castSucc k) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j k -
        A.matrix (Fin.last n) j * A.matrix (Fin.last n) k := fun k ↦ by
    rw [eq_sub_iff_add_eq, ← A.transpose_mul_matrix, ← Fin.sum_univ_castSucc
      (f := fun i ↦ A.matrix i j * A.matrix i k)]
    rfl
  simp only [slicedVectors, pullVectors, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hT, sub_smul, Finset.sum_sub_distrib]
  rw [show (∑ k, (A.matrix (Fin.last n) j * A.matrix (Fin.last n) k) • e k) =
      A.matrix (Fin.last n) j • ∑ k, (StableFrames.direction A).1 k • e k by
    simp only [Finset.smul_sum, smul_smul]; rfl, h, smul_zero, sub_zero]
  simp [Matrix.one_apply, ite_smul]

/-- Pulled back vectors move with the frame. -/
theorem frameSMul_pullVectors (g : Matrix.orthogonalGroup (Fin n) ℝ) (A : StableFrames n)
    (e : Fin (n + 1) → Ambient n) :
    frameSMul g (pullVectors A e) = pullVectors (g • A) e := by
  funext l
  simp only [frameSMul, pullVectors, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [StableFrames.matrix_smul, Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- The values on slices of admissible classes are admissible. -/
theorem isAdmissible_classToSliced (W : Submodule ℝ (Ambient n))
    (c : (structureClassType n (StableFrames n)).Value)
    (hc : (structureClassType n (StableFrames n)).IsAdmissible W c) :
    (slicedType n).IsAdmissible W (classToSliced c) := by
  induction c using Quotient.inductionOn with | _ z =>
  obtain ⟨A, v⟩ := z
  obtain ⟨hli, hspan⟩ := hc A v rfl
  refine ⟨?_, ?_, fun c hcsum ↦ ⟨(A.matrix *ᵥ c) (Fin.last n), ?_⟩⟩
  · change Submodule.span ℝ (range (slicedVectors A v)) = W
    refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_)) ?_
    · exact sum_mem fun i _ ↦ W.smul_mem _ (hspan ▸ Submodule.subset_span (mem_range_self i))
    · rw [← hspan, Submodule.span_le, range_subset_iff]
      intro i
      rw [← congrFun (pullVectors_slicedVectors A v) i]
      exact sum_mem fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  · change ∑ j, A.matrix (Fin.last n) j • slicedVectors A v j = 0
    rw [sum_smul_slicedVectors, matrix_mulVec_row]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), zero_smul]
  · have hcsum' : ∑ j, c j • slicedVectors A v j = 0 := hcsum
    rw [sum_smul_slicedVectors] at hcsum'
    have h0 : ∀ i : Fin n, (A.matrix *ᵥ c) i.castSucc = 0 :=
      Fintype.linearIndependent_iff.1 hli _ hcsum'
    have hback : A.matrixᵀ *ᵥ (A.matrix *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, A.transpose_mul_matrix, Matrix.one_mulVec]
    change c = (A.matrix *ᵥ c) (Fin.last n) • A.matrix (Fin.last n)
    refine funext fun j ↦ ?_
    conv_lhs => rw [← hback]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [h0, mul_comm]

/-- A frame with the direction of a value on slices, and the class of the pulled back vectors. -/
def classFun (x : (slicedType n).Value) : (structureClassType n (StableFrames n)).Value :=
  Quotient.mk _
    (Function.surjInv StableFrames.direction_surjective (LastTimes.toDirections x.2),
      pullVectors (Function.surjInv StableFrames.direction_surjective
        (LastTimes.toDirections x.2)) x.1)

/-- The class is that of any frame with the direction. -/
theorem classFun_eq (x : (slicedType n).Value) (A : StableFrames n)
    (hA : StableFrames.direction A = LastTimes.toDirections x.2) :
    classFun x = Quotient.mk _ (A, pullVectors A x.1) := by
  obtain ⟨g, hg⟩ := isPrincipalBundle_direction.exists_smul_eq
    ((Function.surjInv_eq StableFrames.direction_surjective
      (LastTimes.toDirections x.2)).trans hA.symm)
  exact Quotient.sound ⟨g, hg, (frameSMul_pullVectors g _ x.1).trans (by rw [hg])⟩

/-- The class of a value on slices. -/
def classOf : C((slicedType n).Value, (structureClassType n (StableFrames n)).Value) :=
  ⟨classFun, continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨e, hx, -⟩ := isPrincipalBundle_direction (LastTimes.toDirections x.2)
    let u : (slicedType n).Value → Directions n := fun y ↦ LastTimes.toDirections y.2
    let s : (slicedType n).Value → StableFrames n := fun y ↦
      e.toOpenPartialHomeomorph.symm (u y, 1)
    have hu : Continuous u := LastTimes.toDirections.continuous.comp continuous_snd
    have hmem : ∀ᶠ y in nhds x, u y ∈ e.baseSet :=
      hu.continuousAt.eventually (e.open_baseSet.mem_nhds hx)
    have hs : ContinuousAt s x := by
      refine ContinuousAt.comp (f := fun y ↦ (u y, (1 : Matrix.orthogonalGroup (Fin n) ℝ)))
        (e.toOpenPartialHomeomorph.continuousAt_symm ?_) (hu.prodMk continuous_const).continuousAt
      exact e.mem_target.2 hx
    have hp : ContinuousAt (fun y ↦ (s y, pullVectors (s y) y.1)) x := by
      refine hs.prodMk (continuousAt_pi.2 fun i ↦ tendsto_finsetSum _ fun j _ ↦ ?_)
      exact (((continuous_apply j).comp
        ((continuous_apply i.castSucc).comp StableFrames.continuous_matrix)).continuousAt.comp
          hs).smul ((continuous_apply j).comp continuous_fst).continuousAt
    refine (continuous_quotient_mk'.continuousAt.comp hp).congr (hmem.mono fun y hy ↦ ?_)
    exact (classFun_eq y (s y) (e.proj_symm_apply' hy)).symm⟩

/-- Classes come back from their values on slices. -/
theorem classOf_classToSliced (c : (structureClassType n (StableFrames n)).Value) :
    classOf (classToSliced c) = c := by
  induction c using Quotient.inductionOn with | _ z =>
  let x : (slicedType n).Value :=
    (slicedVectors z.1 z.2, (StableFrames.direction z.1).toLastTimes)
  refine (classFun_eq x z.1 (toDirections_toLastTimes _).symm).trans ?_
  change Quotient.mk _ (z.1, pullVectors z.1 (slicedVectors z.1 z.2)) = _
  rw [pullVectors_slicedVectors]

/-- The relation of an admissible value holds for its direction too. -/
theorem sum_toDirections_smul {W : Submodule ℝ (Ambient n)} {x : (slicedType n).Value}
    (hx : (slicedType n).IsAdmissible W x) :
    ∑ j, (LastTimes.toDirections x.2).1 j • x.1 j = 0 := by
  change ∑ j, ((Real.sqrt (x.2.1 ⬝ᵥ x.2.1))⁻¹ * x.2.1 j) • x.1 j = 0
  simp only [← smul_smul, ← Finset.smul_sum, hx.2.1, smul_zero]

/-- A value on slices is that of its class, with last times scaled to a unit vector. -/
theorem classToSliced_classOf {W : Submodule ℝ (Ambient n)} {x : (slicedType n).Value}
    (hx : (slicedType n).IsAdmissible W x) :
    classToSliced (classOf x) = (x.1, (LastTimes.toDirections x.2).toLastTimes) := by
  obtain ⟨A, hA⟩ := StableFrames.direction_surjective (LastTimes.toDirections x.2)
  change classToSliced (classFun x) = _
  rw [classFun_eq x A hA]
  refine Prod.ext (slicedVectors_pullVectors A x.1 ?_) (congrArg Directions.toLastTimes hA)
  rw [hA]
  exact sum_toDirections_smul hx

/-- The classes of admissible values on slices are admissible. -/
theorem isAdmissible_classOf (W : Submodule ℝ (Ambient n)) (x : (slicedType n).Value)
    (hx : (slicedType n).IsAdmissible W x) :
    (structureClassType n (StableFrames n)).IsAdmissible W (classOf x) := by
  intro A v hAv
  have h := classToSliced_classOf hx
  rw [hAv] at h
  have he : slicedVectors A v = x.1 := congrArg Prod.fst h
  have hb : StableFrames.direction A = LastTimes.toDirections x.2 := by
    rw [← toDirections_toLastTimes (StableFrames.direction A),
      ← toDirections_toLastTimes (LastTimes.toDirections x.2)]
    exact congrArg LastTimes.toDirections (congrArg Prod.snd h :)
  obtain ⟨hspan, hsum, hker⟩ := hx
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_, le_antisymm ?_ ?_⟩
  · let d : Fin (n + 1) → ℝ := A.matrixᵀ *ᵥ Fin.snoc c 0
    have hd : A.matrix *ᵥ d = Fin.snoc c 0 := by
      rw [Matrix.mulVec_mulVec, A.matrix_mul_transpose, Matrix.one_mulVec]
    have hd0 : ∑ j, d j • x.1 j = 0 := by
      rw [← he, sum_smul_slicedVectors, hd]
      simpa using hc
    obtain ⟨r, hr⟩ := hker d hd0
    have hb' : A.matrix (Fin.last n) = (Real.sqrt (x.2.1 ⬝ᵥ x.2.1))⁻¹ • x.2.1 :=
      congrArg Subtype.val hb
    have hpos := Real.sqrt_pos.2 (dotProduct_self_pos_of_ne_zero x.2.2)
    have hx2 : x.2.1 = Real.sqrt (x.2.1 ⬝ᵥ x.2.1) • A.matrix (Fin.last n) := by
      rw [hb', smul_inv_smul₀ hpos.ne']
    have : (Fin.snoc c (0 : ℝ) : Fin (n + 1) → ℝ) =
        (r * Real.sqrt (x.2.1 ⬝ᵥ x.2.1)) • Pi.single (Fin.last n) 1 := by
      rw [← hd, hr, hx2, smul_smul, Matrix.mulVec_smul, matrix_mulVec_row, ← hx2]
    simpa [Fin.castSucc_ne_last] using congrFun this i.castSucc
  · rw [Submodule.span_le, range_subset_iff]
    intro i
    rw [← pullVectors_slicedVectors A v, he, ← hspan]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  · rw [← hspan, Submodule.span_le, range_subset_iff, ← he]
    exact fun j ↦ sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

/-- Classes of stable frames as values on slices, on bordisms. -/
def slicedMap (n : ℕ) :
    fieldBord (structureClassType n (StableFrames n)) ⟶ fieldBord (slicedType n) :=
  fieldBordMap classToSliced isAdmissible_classToSliced

/-- Sliced bordisms as bordisms with fields of classes of stable frames. -/
def classesMap (n : ℕ) :
    fieldBord (slicedType n) ⟶ fieldBord (structureClassType n (StableFrames n)) :=
  fieldBordMap classOf isAdmissible_classOf

/-- The classes come back. -/
theorem slicedMap_comp_classesMap (n : ℕ) : slicedMap n ≫ classesMap n = 𝟙 _ := by
  ext d L z
  exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ classOf_classToSliced _

/-- The factor of a value at a time of the scaling to unit last times. -/
def scaleFactor (t : I) (b : LastTimes n) : ℝ :=
  (1 - (t : ℝ)) + t * (Real.sqrt (b.1 ⬝ᵥ b.1))⁻¹

/-- The factor is positive. -/
theorem scaleFactor_pos (t : I) (b : LastTimes n) : 0 < scaleFactor t b := by
  have h : 0 < (Real.sqrt (b.1 ⬝ᵥ b.1))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos_of_ne_zero b.2))
  obtain ⟨h₀, h₁⟩ := t.2
  unfold scaleFactor
  rcases h₀.eq_or_lt with h' | h'
  · rw [← h']; norm_num
  · have := mul_pos h' h
    linarith

/-- The values on slices with last times on their way to unit length. -/
def scaleTimes : C(I × (slicedType n).Value, (slicedType n).Value) where
  toFun y := (y.2.1, ⟨scaleFactor y.1 y.2.2 • y.2.2.1,
    smul_ne_zero (scaleFactor_pos y.1 y.2.2).ne' y.2.2.2⟩)
  continuous_toFun := by
    have hb : Continuous fun y : I × (slicedType n).Value ↦ y.2.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have ht : Continuous fun y : I × (slicedType n).Value ↦ (y.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hs : Continuous fun y : I × (slicedType n).Value ↦
        (Real.sqrt (y.2.2.1 ⬝ᵥ y.2.2.1))⁻¹ :=
      (Real.continuous_sqrt.comp (hb.dotProduct hb)).inv₀ fun y ↦
        (Real.sqrt_pos.2 (dotProduct_self_pos_of_ne_zero y.2.2.2)).ne'
    exact (continuous_fst.comp continuous_snd).prodMk
      ((((continuous_const.sub ht).add (ht.mul hs)).smul hb).subtype_mk _)

/-- Scaling keeps admissibility. -/
theorem isAdmissible_scaleTimes (t : I) (W : Submodule ℝ (Ambient n)) (x : (slicedType n).Value)
    (hx : (slicedType n).IsAdmissible W x) :
    (slicedType n).IsAdmissible W (atTime scaleTimes t x) := by
  obtain ⟨hspan, hsum, hker⟩ := hx
  refine ⟨hspan, ?_, fun c hc ↦ ?_⟩
  · change ∑ j, (scaleFactor t x.2 * x.2.1 j) • x.1 j = 0
    simp only [← smul_smul, ← Finset.smul_sum, hsum, smul_zero]
  · obtain ⟨r, rfl⟩ := hker c hc
    refine ⟨r / scaleFactor t x.2, ?_⟩
    change r • x.2.1 = (r / scaleFactor t x.2) • (scaleFactor t x.2 • x.2.1)
    rw [smul_smul, div_mul_cancel₀ _ (scaleFactor_pos t x.2).ne']

/-- Scaling keeps the direction. -/
theorem toDirections_scaleTimes (t : I) (x : (slicedType n).Value) :
    LastTimes.toDirections (atTime scaleTimes t x).2 = LastTimes.toDirections x.2 := by
  have hc := scaleFactor_pos t x.2
  refine Subtype.ext ?_
  change (Real.sqrt ((scaleFactor t x.2 • x.2.1) ⬝ᵥ (scaleFactor t x.2 • x.2.1)))⁻¹ •
    scaleFactor t x.2 • x.2.1 = (Real.sqrt (x.2.1 ⬝ᵥ x.2.1))⁻¹ • x.2.1
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hc.le, smul_smul, mul_inv, mul_comm
    (scaleFactor t x.2)⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- At the start nothing is scaled. -/
theorem fieldBordMap_scaleTimes_zero :
    fieldBordMap (atTime (scaleTimes (n := n)) 0) (isAdmissible_scaleTimes 0) = 𝟙 _ := by
  ext d L z
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  refine Prod.ext rfl (Subtype.ext ?_)
  change scaleFactor 0 _ • _ = _
  simp [scaleFactor]
  rfl

/-- At the end the values are those of their classes. -/
theorem fieldBordMap_scaleTimes_one :
    fieldBordMap (atTime (scaleTimes (n := n)) 1) (isAdmissible_scaleTimes 1) =
      classesMap n ≫ slicedMap n := by
  ext d L z
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  refine Eq.trans ?_ (classToSliced_classOf
    ((z.2 : TangentField (slicedType n) _).isAdmissible ⟨p, hp⟩)).symm
  refine Prod.ext rfl (Subtype.ext ?_)
  change scaleFactor 1 _ • _ = (Real.sqrt _)⁻¹ • _
  simp [scaleFactor]
  rfl

section Over

variable (S : Set (Directions n))

/-- The sliced bordisms all of whose values have their direction in a set. -/
def slicedOver : Local.Sub (fieldBord (slicedType n)) :=
  valueSub (slicedType n) fun x ↦ LastTimes.toDirections x.2 ∈ S

/-- The direction of the value of a class is its point of the base. -/
theorem toDirections_classToSliced (c : (structureClassType n (StableFrames n)).Value) :
    LastTimes.toDirections (classToSliced c).2 =
      classBase StableFrames.direction StableFrames.direction_smul c := by
  induction c using Quotient.inductionOn with | _ z => exact toDirections_toLastTimes _

/-- The classes over a set of directions as sliced bordisms with directions in it. -/
def slicedMapOver :
    (valuesOver (n := n) StableFrames.direction StableFrames.direction_smul S).toDiagram ⟶
      (slicedOver S).toDiagram :=
  Local.Sub.lift (Local.Sub.ι _ ≫ slicedMap n) _ fun z p ↦
    Set.mem_of_eq_of_mem (toDirections_classToSliced _) (z.2 p)

/-- The sliced bordisms with directions in a set as classes over it. -/
def classesMapOver :
    (slicedOver S).toDiagram ⟶
      (valuesOver (n := n) StableFrames.direction StableFrames.direction_smul S).toDiagram :=
  Local.Sub.lift (Local.Sub.ι _ ≫ classesMap n) _ fun z p ↦ by
    refine Set.mem_of_eq_of_mem ?_ (z.2 p)
    obtain ⟨A, hA⟩ := StableFrames.direction_surjective
      (LastTimes.toDirections (value (D := slicedType n) z.1 p).2)
    change classBase _ _ (classFun (value (D := slicedType n) z.1 p)) = _
    rw [classFun_eq _ A hA]
    exact hA

/-- **Classes over a set of directions model the sliced bordisms with directions in it** at every
index. -/
theorem isWeakEquivalence_slicedMapOver_app (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((slicedMapOver S).app d) := by
  let T := (slicedOver S).set d
  let H : (T : SSet.{0}) ⊗ Δ[1] ⟶ (T : SSet.{0}) :=
    Subfunctor.lift (T.ι ▷ _ ≫ deformMap scaleTimes isAdmissible_scaleTimes d) (by
      rintro L - ⟨z, rfl⟩
      exact deformMap_mem scaleTimes isAdmissible_scaleTimes
        (P := fun x ↦ LastTimes.toDirections x.2 ∈ S)
        (Q := fun x ↦ LastTimes.toDirections x.2 ∈ S)
        (fun t x hx ↦ Set.mem_of_eq_of_mem (toDirections_scaleTimes t x) hx) _ z.1.2)
  refine isWeakEquivalence_of_homotopyInverse ((slicedMapOver S).app d)
    ((classesMapOver S).app d) ?_ ?_
  · exact congrArg HomotopyClass.mk (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Subtype.ext (congrArg (fun t : fieldBord (structureClassType n (StableFrames n)) ⟶ _ ↦
        (t.app d).app L z.1) (slicedMap_comp_classesMap n)))
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _)
      (g := (classesMapOver S).app d ≫ (slicedMapOver S).app d)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact (congrArg (fun t : (fieldBord (slicedType n)).obj d ⟶ _ ↦ t.app L z.1)
        (ι₀_deformMap scaleTimes isAdmissible_scaleTimes d)).trans
          (congrArg (fun t : fieldBord (slicedType n) ⟶ _ ↦ (t.app d).app L z.1)
            fieldBordMap_scaleTimes_zero)
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact (congrArg (fun t : (fieldBord (slicedType n)).obj d ⟶ _ ↦ t.app L z.1)
        (ι₁_deformMap scaleTimes isAdmissible_scaleTimes d)).trans
          (congrArg (fun t : fieldBord (slicedType n) ⟶ _ ↦ (t.app d).app L z.1)
            fieldBordMap_scaleTimes_one)
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

end Over

end CobordismGeneral.Slices

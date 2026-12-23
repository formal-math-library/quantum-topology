import Canon.BarNatan.BoundedAboveOperation
import Canon.BarNatan.ComplexOperation.Sanity
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Tests for the operation on complexes bounded above

* `BarNatan.boundedAbove` holds for semi-infinite complexes that end in degree `0` and for
  complexes of finite length, fails for a complex without upper end, and is invariant under
  isomorphisms.
* On complexes of finite length the operation is the operation `BarNatan.complexOperation`.
* The tensor product of two semi-infinite complexes of free abelian groups of rank one: in each
  degree it has finitely many summands, one for each bidegree, and all entries of its
  differential are computed, for differentials raising and lowering the degree.
* Homotopy equivalent complexes in the slots have homotopy equivalent results.
-/

namespace BarNatan

namespace BoundedAboveOperationSanity

open CategoryTheory

universe v v' u u'

/-! ### Rays: semi-infinite complexes -/

section Rays

/-- The functor of two slots on the one-object category of the integers that multiplies the two
components of a morphism. -/
def mulSlots : (∀ _ : Fin 2, SingleObj ℤ) ⥤ SingleObj ℤ where
  obj _ := SingleObj.star ℤ
  map f := @HMul.hMul ℤ ℤ ℤ _ (f 0) (f 1)
  map_id _ := mul_one (1 : ℤ)
  map_comp f g := mul_mul_mul_comm (G := ℤ) (g 0) (f 0) (g 1) (f 1)

theorem mulSlots_map {X Y : ∀ _ : Fin 2, SingleObj ℤ} (f : ∀ i, X i ⟶ Y i) :
    mulSlots.map (f : X ⟶ Y) = @HMul.hMul ℤ ℤ ℤ _ (f 0) (f 1) :=
  rfl

/-- Multiplication is additive in each of the two slots. -/
theorem isSlotAdditive_mulSlots : IsSlotAdditive mulSlots := by
  intro X Y f i g h
  rw [mulSlots_map, mulSlots_map, mulSlots_map]
  fin_cases i
  · exact add_mul (R := ℤ) g h (f 1)
  · exact mul_add (R := ℤ) (f 0) g h

theorem operationSign_pair (r : Fin 2 → ℤ) :
    operationSign r 0 = 1 ∧ operationSign r 1 = (-1) ^ (r 0).natAbs := by
  unfold operationSign
  have h0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
  have h1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
  rw [h0, h1, Finset.sum_empty, Finset.sum_singleton]
  exact ⟨rfl, rfl⟩

/-- The chain object of a ray: one summand in every degree up to `0`, none above. -/
def rayObj (n : ℤ) : Mat_ (SingleObj ℤ) :=
  ⟨{_u : Unit // n ≤ 0}, fun _ => SingleObj.star ℤ⟩

/-- The complex with one summand in every degree up to `0`, whose differential out of an even
degree is `m` and out of an odd degree is `0`; it raises the degree by one. -/
def ray (m : ℤ) : CochainComplex (Mat_ (SingleObj ℤ)) ℤ where
  X := rayObj
  d i j := fun _ _ => (if i + 1 = j ∧ Even i then m else 0 : ℤ)
  shape i j h := by
    ext a b
    exact if_neg fun h' => h h'.1
  d_comp_d' i j k hij hjk := by
    ext a c
    change ∑ _b : {_u : Unit // j ≤ 0},
      (if j + 1 = k ∧ Even j then m else 0 : ℤ) * (if i + 1 = j ∧ Even i then m else 0) = 0
    refine Finset.sum_eq_zero fun _ _ => ?_
    by_cases hi : Even i
    · obtain ⟨t, rfl⟩ := hi
      have hj : ¬ Even j := by
        rintro ⟨s, rfl⟩
        simp only [ComplexShape.up_Rel] at hij
        omega
      rw [if_neg (fun h' : j + 1 = k ∧ Even j => hj h'.2), zero_mul]
    · rw [if_neg (fun h' : i + 1 = j ∧ Even i => hi h'.2), mul_zero]

/-- The complex with one summand in every degree up to `0`, whose differential out of an even
degree is `m` and out of an odd degree is `0`; it lowers the degree by one. -/
def downRay (m : ℤ) : ChainComplex (Mat_ (SingleObj ℤ)) ℤ where
  X := rayObj
  d i j := fun _ _ => (if j + 1 = i ∧ Even i then m else 0 : ℤ)
  shape i j h := by
    ext a b
    exact if_neg fun h' => h h'.1
  d_comp_d' i j k hij hjk := by
    ext a c
    change ∑ _b : {_u : Unit // j ≤ 0},
      (if k + 1 = j ∧ Even j then m else 0 : ℤ) * (if j + 1 = i ∧ Even i then m else 0) = 0
    refine Finset.sum_eq_zero fun _ _ => ?_
    by_cases hi : Even i
    · obtain ⟨t, rfl⟩ := hi
      have hj : ¬ Even j := by
        rintro ⟨s, rfl⟩
        simp only [ComplexShape.down_Rel] at hij
        omega
      rw [if_neg (fun h' : k + 1 = j ∧ Even j => hj h'.2), zero_mul]
    · rw [if_neg (fun h' : j + 1 = i ∧ Even i => hi h'.2), mul_zero]

theorem isZero_rayObj_iff (n : ℤ) : Limits.IsZero (rayObj n) ↔ 0 < n := by
  constructor
  · intro hz
    by_contra hn
    have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
    have h1 := congrFun (congrFun h ⟨(), not_lt.1 hn⟩) ⟨(), not_lt.1 hn⟩
    have h2 := Mat_.id_apply_self (rayObj n) ⟨(), not_lt.1 hn⟩
    exact one_ne_zero (α := ℤ) (h2.symm.trans h1)
  · intro hn
    have hempty : IsEmpty (rayObj n).ι := ⟨fun x => absurd x.2 (not_le.2 hn)⟩
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i

/-- A complex that ends in degree `0` is bounded above, for either direction of the
differential. -/
theorem boundedAbove_ray (m : ℤ) : boundedAbove (ray m) ∧ boundedAbove (downRay m) :=
  ⟨⟨0, fun i hi => (isZero_rayObj_iff i).2 hi⟩, ⟨0, fun i hi => (isZero_rayObj_iff i).2 hi⟩⟩

/-- The ray is not zero in arbitrarily low degrees: bounded above is weaker than finite
length. -/
theorem not_finiteLength_ray (m : ℤ) : ¬ finiteLength _ (ray m) := by
  rintro ⟨a, b, h⟩
  have := (isZero_rayObj_iff (min a 0 - 1)).1 (h (min a 0 - 1) (Or.inl (by omega)))
  omega

/-- The complex with one summand in every degree and zero differentials. -/
noncomputable def line : CochainComplex (Mat_ (SingleObj ℤ)) ℤ where
  X _ := ⟨Unit, fun _ => SingleObj.star ℤ⟩
  d _ _ := 0

/-- A complex with a summand in every degree is not bounded above. -/
theorem not_boundedAbove_line : ¬ boundedAbove line := by
  rintro ⟨a, h⟩
  have h0 := (Limits.IsZero.iff_id_eq_zero _).1 (h (a + 1) (by omega))
  have h1 := congrFun (congrFun h0 ()) ()
  exact one_ne_zero (α := ℤ) ((Mat_.id_apply_self (line.X (a + 1)) ()).symm.trans h1)

/-- A complex with a summand in every degree from `0` on and none below is not bounded above:
the condition is on the large degrees. -/
theorem not_boundedAbove_of_all_large {V : Type u} [Category.{v} V] [Limits.HasZeroMorphisms V]
    {c : ComplexShape ℤ} (K : HomologicalComplex V c) (h : ∀ i, 0 ≤ i → ¬ Limits.IsZero (K.X i)) :
    ¬ boundedAbove K := by
  rintro ⟨a, ha⟩
  exact h (max a 0 + 1) (by omega) (ha _ (by omega))

/-- Bounded above only looks at the large degrees: vanishing above any degree suffices. -/
theorem boundedAbove_of_isZero {V : Type u} [Category.{v} V] [Limits.HasZeroMorphisms V]
    {c : ComplexShape ℤ} (K : HomologicalComplex V c) (a : ℤ)
    (h : ∀ i, a < i → Limits.IsZero (K.X i)) : boundedAbove K :=
  ⟨a, h⟩

/-- For differentials raising the degree, bounded above is Mathlib's being strictly at most some
bound. -/
theorem boundedAbove_iff_exists_isStrictlyLE {V : Type u} [Category.{v} V]
    [Limits.HasZeroMorphisms V] (K : CochainComplex V ℤ) :
    boundedAbove K ↔ ∃ a : ℤ, K.IsStrictlyLE a :=
  exists_congr fun a => (K.isStrictlyLE_iff a).symm

/-- The chain object of a ray, moved up by one. -/
noncomputable def raisedRay : CochainComplex (Mat_ (SingleObj ℤ)) ℤ where
  X i := rayObj (i - 1)
  d _ _ := 0

/-- A complex that ends in degree `1` is bounded above: the bound is not fixed. -/
theorem boundedAbove_raisedRay : boundedAbove raisedRay :=
  ⟨1, fun i hi => (isZero_rayObj_iff (i - 1)).2 (by omega)⟩

/-- Being bounded above passes along isomorphisms. -/
theorem boundedAbove_of_iso {V : Type u} [Category.{v} V] [Limits.HasZeroMorphisms V]
    {c : ComplexShape ℤ} {K L : HomologicalComplex V c} (e : K ≅ L) (h : boundedAbove K) :
    boundedAbove L := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun i hi => (ha i hi).of_iso ((HomologicalComplex.eval V c i).mapIso e).symm⟩

end Rays

/-! ### Two semi-infinite factors -/

section TwoRays

/-- The tensor product of two rays. -/
noncomputable def rays (w : Fin 2 → ℤ) : CochainComplex (Mat_ (SingleObj ℤ)) ℤ :=
  boundedAboveOperation mulSlots isSlotAdditive_mulSlots (Or.inl rfl) (fun i => ray (w i))
    fun i => (boundedAbove_ray (w i)).1

/-- The tensor product of two rays with differentials lowering the degree. -/
noncomputable def downRays (w : Fin 2 → ℤ) : ChainComplex (Mat_ (SingleObj ℤ)) ℤ :=
  boundedAboveOperation mulSlots isSlotAdditive_mulSlots (Or.inr rfl)
    (fun i => downRay (w i)) fun i => (boundedAbove_ray (w i)).2

/-- The summand of bidegree `(p, q)`. -/
def pick (w : Fin 2 → ℤ) (p q r : ℤ) (hp : p ≤ 0) (hq : q ≤ 0) (hr : p + q = r) :
    AboveIndex (fun i => ray (w i)) r :=
  ⟨fun i => ⟨⟨![p, q] i, fun h => by
      have := (isZero_rayObj_iff _).1 h
      fin_cases i <;> simp at this <;> omega⟩, ⟨(), by fin_cases i <;> assumption⟩⟩, by
    rw [Fin.sum_univ_two]
    exact hr⟩

/-- The summand of bidegree `(p, q)`, for differentials lowering the degree. -/
def pickDown (w : Fin 2 → ℤ) (p q r : ℤ) (hp : p ≤ 0) (hq : q ≤ 0) (hr : p + q = r) :
    AboveIndex (fun i => downRay (w i)) r :=
  ⟨fun i => ⟨⟨![p, q] i, fun h => by
      have := (isZero_rayObj_iff _).1 h
      fin_cases i <;> simp at this <;> omega⟩, ⟨(), by fin_cases i <;> assumption⟩⟩, by
    rw [Fin.sum_univ_two]
    exact hr⟩

/-- In degree `r` the product of two rays has exactly one summand for every bidegree `(p, q)`
with `p + q = r` and both at most `0`: for `r = -2` these are `(-2, 0)`, `(-1, -1)`, `(0, -2)`. -/
theorem rays_summands (w : Fin 2 → ℤ) (r : ℤ) :
    Function.Bijective (fun p : {p : ℤ // r ≤ p ∧ p ≤ 0} =>
      (pick w p.1 (r - p.1) r p.2.2 (by omega) (by omega) : ((rays w).X r).ι)) := by
  constructor
  · intro p q h
    have h0 := congrArg
      (fun x : AboveIndex (fun i => ray (w i)) r => ((x.1 0).1 : ℤ)) h
    exact Subtype.ext h0
  · intro x
    have hx : ((x.1 0).1 : ℤ) + (x.1 1).1 = r := (Fin.sum_univ_two _).symm.trans x.2
    have h0 : ((x.1 0).1 : ℤ) ≤ 0 := (x.1 0).2.2
    have h1 : ((x.1 1).1 : ℤ) ≤ 0 := (x.1 1).2.2
    refine ⟨⟨(x.1 0).1, by omega, h0⟩, Subtype.ext (funext fun i => ?_)⟩
    have hd : ∀ a b : ComplexSummand (ray (w i)), (a.1 : ℤ) = b.1 → a = b := by
      rintro ⟨⟨p, hp⟩, ⟨⟨⟩, hp'⟩⟩ ⟨⟨q, hq⟩, ⟨⟨⟩, hq'⟩⟩ h
      obtain rfl : p = q := h
      rfl
    refine hd _ _ ?_
    fin_cases i
    · rfl
    · change r - ((x.1 0).1 : ℤ) = (x.1 1).1
      omega

/-- There is no summand in positive degrees. -/
theorem rays_isEmpty (w : Fin 2 → ℤ) (r : ℤ) (hr : 0 < r) : IsEmpty ((rays w).X r).ι := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨p, h1, h2⟩, -⟩ := (rays_summands w r).2 x
  omega

/-- The entries of the identity on the summands of a ray. -/
theorem summandId_ray (m : ℤ) (x y : ComplexSummand (ray m)) :
    summandId (ray m) x y = (if (x.1 : ℤ) = y.1 then 1 else 0 : ℤ) := by
  by_cases h : (x.1 : ℤ) = y.1
  · obtain ⟨⟨p, hp⟩, ⟨⟨⟩, hp'⟩⟩ := x
    obtain ⟨⟨q, hq⟩, ⟨⟨⟩, hq'⟩⟩ := y
    obtain rfl : p = q := h
    rw [if_pos rfl]
    exact dif_pos rfl
  · rw [if_neg h]
    exact dif_neg fun h' => h (congrArg (fun z : ComplexSummand (ray m) => (z.1 : ℤ)) h')

/-- The entries of the identity on the summands of a ray with lowering differential. -/
theorem summandId_downRay (m : ℤ) (x y : ComplexSummand (downRay m)) :
    summandId (downRay m) x y = (if (x.1 : ℤ) = y.1 then 1 else 0 : ℤ) := by
  by_cases h : (x.1 : ℤ) = y.1
  · obtain ⟨⟨p, hp⟩, ⟨⟨⟩, hp'⟩⟩ := x
    obtain ⟨⟨q, hq⟩, ⟨⟨⟩, hq'⟩⟩ := y
    obtain rfl : p = q := h
    rw [if_pos rfl]
    exact dif_pos rfl
  · rw [if_neg h]
    exact dif_neg fun h' => h (congrArg (fun z : ComplexSummand (downRay m) => (z.1 : ℤ)) h')

/-- All entries of the differential of the product of two rays: the differential of the first
factor, plus `(-1)` to the first degree times the differential of the second. -/
theorem rays_d_apply (w : Fin 2 → ℤ) (p q r p' q' : ℤ) (hp : p ≤ 0) (hq : q ≤ 0)
    (hr : p + q = r) (hp' : p' ≤ 0) (hq' : q' ≤ 0) (hr' : p' + q' = r + 1) :
    ((rays w).d r (r + 1) : Mat_.Hom _ _) (pick w p q r hp hq hr)
        (pick w p' q' (r + 1) hp' hq' hr') =
      ((if p + 1 = p' ∧ Even p then w 0 else 0) * (if q = q' then 1 else 0) +
        (-1) ^ p.natAbs *
          ((if p = p' then 1 else 0) * (if q + 1 = q' ∧ Even q then w 1 else 0)) : ℤ) := by
  have hd : (rays w).d r (r + 1) =
      aboveD mulSlots (fun i => ray (w i)) (fun i => (boundedAbove_ray (w i)).1) r (r + 1) :=
    if_pos rfl
  rw [hd]
  change aboveEntry mulSlots (fun i => ray (w i)) (pick w p q r hp hq hr).1
    (pick w p' q' (r + 1) hp' hq' hr').1 = _
  unfold aboveEntry
  rw [Fin.sum_univ_two, mulSlots_map, mulSlots_map, (operationSign_pair _).1,
    (operationSign_pair _).2, one_smul]
  rw [if_pos rfl, if_pos rfl, if_neg (by decide : ¬ (1 : Fin 2) = 0),
    if_neg (by decide : ¬ (0 : Fin 2) = 1), summandId_ray, summandId_ray]
  rfl

/-- All entries of the differential of the product of two rays with lowering differentials. -/
theorem downRays_d_apply (w : Fin 2 → ℤ) (p q r p' q' : ℤ) (hp : p ≤ 0) (hq : q ≤ 0)
    (hr : p + q = r) (hp' : p' ≤ 0) (hq' : q' ≤ 0) (hr' : p' + q' = r - 1) :
    ((downRays w).d r (r - 1) : Mat_.Hom _ _) (pickDown w p q r hp hq hr)
        (pickDown w p' q' (r - 1) hp' hq' hr') =
      ((if p' + 1 = p ∧ Even p then w 0 else 0) * (if q = q' then 1 else 0) +
        (-1) ^ p.natAbs *
          ((if p = p' then 1 else 0) * (if q' + 1 = q ∧ Even q then w 1 else 0)) : ℤ) := by
  have hrel : (ComplexShape.down ℤ).Rel r (r - 1) := sub_add_cancel r 1
  have hd : (downRays w).d r (r - 1) = aboveD mulSlots (fun i => downRay (w i))
      (fun i => (boundedAbove_ray (w i)).2) r (r - 1) :=
    if_pos hrel
  rw [hd]
  change aboveEntry mulSlots (fun i => downRay (w i)) (pickDown w p q r hp hq hr).1
    (pickDown w p' q' (r - 1) hp' hq' hr').1 = _
  unfold aboveEntry
  rw [Fin.sum_univ_two, mulSlots_map, mulSlots_map, (operationSign_pair _).1,
    (operationSign_pair _).2, one_smul]
  rw [if_pos rfl, if_pos rfl, if_neg (by decide : ¬ (1 : Fin 2) = 0),
    if_neg (by decide : ¬ (0 : Fin 2) = 1), summandId_downRay, summandId_downRay]
  rfl

/-- From bidegree `(-1, -2)` the entry to `(-1, -1)` is minus the second differential, from
`(-2, -1)` the entry to `(-1, -1)` is the first one, and from `(0, -2)` the entry to `(0, -1)` is
plus the second one. -/
theorem rays_d_values (w : Fin 2 → ℤ) :
    ((rays w).d (-3) (-3 + 1) : Mat_.Hom _ _)
        (pick w (-1) (-2) (-3) (by omega) (by omega) rfl)
        (pick w (-1) (-1) (-3 + 1) (by omega) (by omega) rfl) = (-w 1 : ℤ) ∧
      ((rays w).d (-3) (-3 + 1) : Mat_.Hom _ _)
        (pick w (-2) (-1) (-3) (by omega) (by omega) rfl)
        (pick w (-1) (-1) (-3 + 1) (by omega) (by omega) rfl) = (w 0 : ℤ) ∧
      ((rays w).d (-2) (-2 + 1) : Mat_.Hom _ _)
        (pick w 0 (-2) (-2) (by omega) (by omega) rfl)
        (pick w 0 (-1) (-2 + 1) (by omega) (by omega) rfl) = (w 1 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [rays_d_apply]
  all_goals norm_num [Int.even_iff]

/-- With lowering differentials the entry from bidegree `(-1, -2)` to `(-1, -3)` is minus the
second differential. -/
theorem downRays_d_value (w : Fin 2 → ℤ) :
    ((downRays w).d (-3) (-3 - 1) : Mat_.Hom _ _)
        (pickDown w (-1) (-2) (-3) (by omega) (by omega) rfl)
        (pickDown w (-1) (-3) (-3 - 1) (by omega) (by omega) rfl) = (-w 1 : ℤ) := by
  rw [downRays_d_apply]
  norm_num [Int.even_iff]

/-- The product of two rays is bounded above. -/
theorem boundedAbove_rays (w : Fin 2 → ℤ) : boundedAbove (rays w) :=
  boundedAbove_boundedAboveOperation _ _ _ _ _

end TwoRays

/-! ### Agreement with the operation on complexes of finite length -/

section FiniteLength

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

omit [Fintype ι] [LinearOrder ι] in
/-- A complex of finite length is bounded above. -/
theorem boundedAbove_kom (Ω : ∀ i, Kom (Mat_ (C i))) (i : ι) : boundedAbove (Ω i).obj := by
  obtain ⟨a, b, h⟩ := (Ω i).property
  exact ⟨b, fun j hj => h j (Or.inr hj)⟩

/-- The operation of complexes bounded above is bounded above. -/
theorem boundedAbove_operation {c : ComplexShape ℤ} (hc : StepsByOne c) {F : (∀ i, C i) ⥤ C'}
    (hF : IsSlotAdditive F) (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) : boundedAbove (boundedAboveOperation F hF hc Ω hΩ) :=
  boundedAbove_boundedAboveOperation F hF hc Ω hΩ

omit [Fintype ι] [LinearOrder ι] in
/-- The degrees of the summands are the nonzero degrees. -/
theorem mem_nonzeroDegrees_iff {V : Type u} [Category.{v} V] [Preadditive V]
    [Limits.HasZeroObject V] (K : Kom V) (p : ℤ) :
    p ∈ nonzeroDegrees K ↔ ¬ Limits.IsZero (K.obj.X p) := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset]
  rfl

/-- The summands of the two operations correspond. -/
noncomputable def indexEquiv (Ω : ∀ i, Kom (Mat_ (C i))) (F : (∀ i, C i) ⥤ C') (r : ℤ) :
    AboveIndex (fun i => (Ω i).obj) r ≃
      (operationObj F (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r).ι where
  toFun x := ⟨fun i => ⟨⟨(x.1 i).1, (mem_nonzeroDegrees_iff _ _).2 (x.1 i).1.2⟩, (x.1 i).2⟩, x.2⟩
  invFun x := ⟨fun i => ⟨⟨(x.1 i).1, (mem_nonzeroDegrees_iff _ _).1 (x.1 i).1.2⟩, (x.1 i).2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **On complexes of finite length the operation is the operation on formal complexes.** -/
theorem nonempty_iso_complexOperation {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (Ω : ∀ i, Kom (Mat_ (C i))) :
    Nonempty (boundedAboveOperation F hF (Or.inl rfl) (fun i => (Ω i).obj) (boundedAbove_kom Ω) ≅
      (complexOperation F Ω).obj) := by
  classical
  refine ⟨complexIsoOfEquiv
    (K := boundedAboveOperation F hF (Or.inl rfl) (fun i => (Ω i).obj) (boundedAbove_kom Ω))
    (L := (complexOperation F Ω).obj) (fun r => indexEquiv Ω F r)
    (fun r x => Iso.refl _) fun r a b => ?_⟩
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have hd : (boundedAboveOperation F hF (Or.inl rfl) (fun i => (Ω i).obj)
      (boundedAbove_kom Ω)).d r (r + 1) =
      aboveD F (fun i => (Ω i).obj) (boundedAbove_kom Ω) r (r + 1) := if_pos rfl
  rw [hd]
  refine Eq.trans ?_ (ComplexOperationSanity.complexOperation_d_apply hF Ω r (indexEquiv Ω F r a)
    (indexEquiv Ω F (r + 1) b)).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg₂ (· • ·) rfl (congrArg F.map (funext fun l => ?_))
  split_ifs
  · rfl
  · have hid : ∀ x y : ComplexSummand (Ω l).obj, summandId (Ω l).obj x y =
        (𝟙 (flatObj (Ω l).obj (nonzeroDegrees (Ω l))) : Mat_.Hom _ _)
          ⟨⟨x.1, (mem_nonzeroDegrees_iff _ _).2 x.1.2⟩, x.2⟩
          ⟨⟨y.1, (mem_nonzeroDegrees_iff _ _).2 y.1.2⟩, y.2⟩ := by
      intro x y
      let u : ComplexSummand (Ω l).obj → (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).ι :=
        fun x => ⟨⟨x.1, (mem_nonzeroDegrees_iff _ _).2 x.1.2⟩, x.2⟩
      have hu : Function.Injective u := fun a b h => by
        obtain ⟨⟨p, hp⟩, j⟩ := a
        obtain ⟨⟨q, hq⟩, j'⟩ := b
        have h1 : p = q := congrArg (fun z => (z.1 : ℤ)) h
        subst h1
        simp only [u, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        rw [h]
      by_cases h : x = y
      · subst h
        exact (dif_pos rfl).trans
          (Mat_.id_apply_self (flatObj (Ω l).obj (nonzeroDegrees (Ω l))) (u x)).symm
      · exact (dif_neg h).trans (Mat_.id_apply_of_ne (flatObj (Ω l).obj (nonzeroDegrees (Ω l)))
          (u x) (u y) fun h' => h (hu h')).symm
    exact hid _ _

end FiniteLength

/-! ### Homotopy invariance -/

/-- **The operation sends homotopy equivalent complexes to homotopy equivalent complexes.** -/
theorem nonempty_homotopyEquiv {ι : Type} [Fintype ι] [LinearOrder ι] {C : ι → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] {C' : Type u'} [Category.{v'} C']
    [Preadditive C'] {c : ComplexShape ℤ} (hc : StepsByOne c) {F : (∀ i, C i) ⥤ C'}
    (hF : IsSlotAdditive F) {Ω Ω' : ∀ i, HomologicalComplex (Mat_ (C i)) c}
    (hΩ : ∀ i, boundedAbove (Ω i)) (hΩ' : ∀ i, boundedAbove (Ω' i))
    (h : ∀ i, Nonempty (HomotopyEquiv (Ω i) (Ω' i))) :
    Nonempty (HomotopyEquiv (boundedAboveOperation F hF hc Ω hΩ)
      (boundedAboveOperation F hF hc Ω' hΩ')) :=
  nonempty_homotopyEquiv_boundedAboveOperation hΩ hΩ' hF hc h

end BoundedAboveOperationSanity

end BarNatan

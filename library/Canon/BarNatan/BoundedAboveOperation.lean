/-
The operation of a multi-slot functor on complexes of formal direct sums that are bounded above.
-/
import Canon.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.ComplexOperation

/-!
# Tensor-type operations on complexes bounded above

Bar-Natan's planar algebra acts on complexes of cobordisms in the manner of a tensor product.
For complexes of finite length this is `BarNatan.complexOperation`.  The same formula makes sense
when every factor is only bounded above: in a fixed total degree only finitely many multidegrees
have nonzero chain objects, so every chain object of the result is again a finite formal sum.
This is how tangle complexes are composed with the semi-infinite complexes that categorify
Jones–Wenzl projectors.

The differentials may raise the degree by one or lower it by one.

## Main definitions

* `BarNatan.boundedAbove`: the complexes whose chain objects vanish in all large degrees.
* `BarNatan.boundedAboveOperation`: the total complex, with the Koszul signs, of a functor
  additive in each slot applied to complexes bounded above.
-/

open CategoryTheory

namespace BarNatan

universe v v' u u'

/-- A complex indexed by the integers, over a category with zero morphisms, is **bounded above**
when its chain object in degree `i` is a zero object for all large enough `i`.

See more: rozansky-infinite-torus-braid p.6
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.8
Convention: zero means a zero object, here the formal sum without summands or one isomorphic to it; for differentials that lower the degree this is the bounded below condition of the second source after negating the degrees. -/
def boundedAbove {V : Type u} [Category.{v} V] [Limits.HasZeroMorphisms V] {c : ComplexShape ℤ} :
    ObjectProperty (HomologicalComplex V c) :=
  fun K => ∃ a : ℤ, ∀ i : ℤ, a < i → Limits.IsZero (K.X i)

/-- The differentials of the shape `c` raise the degree by one, or they lower it by one. -/
def StepsByOne (c : ComplexShape ℤ) : Prop :=
  c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ

theorem StepsByOne.exists_step {c : ComplexShape ℤ} (hc : StepsByOne c) :
    ∃ e : ℤ, Odd e ∧ ∀ i j, c.Rel i j → j = i + e := by
  rcases hc with rfl | rfl
  · exact ⟨1, odd_one, fun i j h => h.symm⟩
  · exact ⟨-1, odd_neg_one, fun i j h => by
      have h' : j + 1 = i := h
      omega⟩

section Slots

variable {A : Type u} [Category.{v} A] [Preadditive A] {c : ComplexShape ℤ}

/-- A summand of one of the nonzero chain objects of a complex of formal direct sums, with its
degree. -/
abbrev ComplexSummand (K : HomologicalComplex (Mat_ A) c) : Type :=
  Σ p : {p : ℤ // ¬ Limits.IsZero (K.X p)}, (K.X p).ι

/-- The entry of the differential between two summands. -/
def summandD (K : HomologicalComplex (Mat_ A) c) (x y : ComplexSummand K) :
    (K.X x.1).X x.2 ⟶ (K.X y.1).X y.2 :=
  K.d x.1 y.1 x.2 y.2

open Classical in
/-- The entry of the identity between two summands: the identity or zero. -/
noncomputable def summandId (K : HomologicalComplex (Mat_ A) c) (x y : ComplexSummand K) :
    (K.X x.1).X x.2 ⟶ (K.X y.1).X y.2 :=
  if h : x = y then eqToHom (congrArg (fun w : ComplexSummand K => (K.X w.1).X w.2) h) else 0

end Slots

section Operation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {c : ComplexShape ℤ}

/-- The choices of one summand in every slot with total degree `r`. -/
abbrev AboveIndex (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c) (r : ℤ) : Type :=
  {x : ∀ i, ComplexSummand (Ω i) // ∑ i, ((x i).1 : ℤ) = r}

omit [LinearOrder ι] in
/-- Complexes bounded above have only finitely many choices of summands in each total degree. -/
theorem finite_aboveIndex (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) (r : ℤ) : Finite (AboveIndex Ω r) := by
  classical
  choose a ha using hΩ
  have hle : ∀ i (w : ComplexSummand (Ω i)), (w.1 : ℤ) ≤ a i := fun i w => by
    by_contra h
    exact w.1.2 (ha i _ (not_le.1 h))
  let W : ι → Set ℤ := fun i => Set.Icc (r - ∑ l ∈ Finset.univ.erase i, a l) (a i)
  have hW : ∀ (x : AboveIndex Ω r) (i : ι), ((x.1 i).1 : ℤ) ∈ W i := fun x i => by
    refine ⟨?_, hle i _⟩
    have h1 := x.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : ∑ l ∈ Finset.univ.erase i, ((x.1 l).1 : ℤ) ≤ ∑ l ∈ Finset.univ.erase i, a l :=
      Finset.sum_le_sum fun l _ => hle l _
    omega
  have hfin : ∀ i, Finite {p : {p : ℤ // ¬ Limits.IsZero ((Ω i).X p)} // (p : ℤ) ∈ W i} :=
    fun i => Finite.of_injective
      (fun p => (⟨p.1.1, p.2⟩ : W i)) fun p q h => Subtype.ext (Subtype.ext (congrArg (·.1) h))
  refine Finite.of_injective
    (β := ∀ i, Σ p : {p : {p : ℤ // ¬ Limits.IsZero ((Ω i).X p)} // (p : ℤ) ∈ W i},
      ((Ω i).X p.1).ι)
    (fun x i => ⟨⟨(x.1 i).1, hW x i⟩, (x.1 i).2⟩) ?_
  intro x y h
  refine Subtype.ext (funext fun i => ?_)
  have hi := congrFun h i
  simp only [Sigma.mk.injEq, Subtype.mk.injEq] at hi
  exact Sigma.ext hi.1 hi.2

/-- The chain object in total degree `r`: the finite formal sum, over the choices of one summand
in every slot with total degree `r`, of the values of `F`. -/
noncomputable def aboveObj (F : (∀ i, C i) ⥤ C') (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) (r : ℤ) : Mat_ C' :=
  haveI := finite_aboveIndex Ω hΩ r
  haveI := Fintype.ofFinite (AboveIndex Ω r)
  ⟨AboveIndex Ω r, fun x => F.obj fun i => ((Ω i).X (x.1 i).1).X (x.1 i).2⟩

/-- The entry between two choices of summands: the sum over the slots of the sign of the slot
times `F` at the differential in this slot and identities in the others. -/
noncomputable def aboveEntry (F : (∀ i, C i) ⥤ C') (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (x y : ∀ i, ComplexSummand (Ω i)) :
    F.obj (fun i => ((Ω i).X (x i).1).X (x i).2) ⟶
      F.obj (fun i => ((Ω i).X (y i).1).X (y i).2) :=
  ∑ i, operationSign (fun l => ((x l).1 : ℤ)) i •
    F.map ((fun l => if l = i then summandD (Ω l) (x l) (y l) else summandId (Ω l) (x l) (y l) :
        ∀ l, ((Ω l).X (x l).1).X (x l).2 ⟶ ((Ω l).X (y l).1).X (y l).2) :
      (fun l => ((Ω l).X (x l).1).X (x l).2) ⟶ (fun l => ((Ω l).X (y l).1).X (y l).2))

/-- The matrix of all entries between two total degrees. -/
noncomputable def aboveD (F : (∀ i, C i) ⥤ C') (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) (r s : ℤ) : aboveObj F Ω hΩ r ⟶ aboveObj F Ω hΩ s :=
  fun x y => aboveEntry F Ω x.1 y.1

/-- A nonzero entry shifts the total degree as one differential does. -/
theorem aboveEntry_ne_zero {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F) {e : ℤ}
    (he : ∀ i j, c.Rel i j → j = i + e) {Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c}
    {x y : ∀ i, ComplexSummand (Ω i)} (h : aboveEntry F Ω x y ≠ 0) :
    ∑ i, ((y i).1 : ℤ) = ∑ i, ((x i).1 : ℤ) + e := by
  classical
  by_contra hne
  apply h
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show ∀ (n : ℤ) (f : F.obj _ ⟶ F.obj _), f = 0 → n • f = 0 from
    fun n f hf => by rw [hf, smul_zero]]
  by_contra hmap
  apply hne
  have hi : ((y i).1 : ℤ) = (x i).1 + e := by
    refine he _ _ (by_contra fun hr => hmap (hF.map_eq_zero _ i ?_))
    rw [if_pos rfl, summandD, (Ω i).shape _ _ hr]
    rfl
  have hl : ∀ l, l ≠ i → x l = y l := by
    intro l hli
    by_contra hxy
    refine hmap (hF.map_eq_zero _ l ?_)
    rw [if_neg hli]
    exact dif_neg hxy
  have hsum : ∑ l, (((y l).1 : ℤ) - (x l).1) = e := by
    rw [Finset.sum_eq_single i]
    · omega
    · intro l _ hli
      rw [hl l hli, sub_self]
    · exact fun hi' => absurd (Finset.mem_univ i) hi'
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add'] at hsum
  exact hsum

/-- Two consecutive matrices of entries compose to zero. -/
theorem sum_aboveEntry_comp {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F) {e : ℤ} (ho : Odd e)
    (he : ∀ i j, c.Rel i j → j = i + e) {Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c}
    {r s t : ℤ} [Fintype (AboveIndex Ω s)] (hs : s = r + e)
    (x : AboveIndex Ω r) (z : AboveIndex Ω t) :
    ∑ y : AboveIndex Ω s, aboveEntry F Ω x.1 y.1 ≫ aboveEntry F Ω y.1 z.1 = 0 := by
  classical
  let S : ∀ i, Finset {p : ℤ // ¬ Limits.IsZero ((Ω i).X p)} := fun i =>
    insert (x.1 i).1 (insert (z.1 i).1 (Finset.univ.image fun y : AboveIndex Ω s => (y.1 i).1))
  let T : ∀ i, Mat_ (C i) := fun i =>
    ⟨Σ p : S i, ((Ω i).X p.1).ι, fun w => ((Ω i).X w.1.1).X w.2⟩
  let up : ∀ i, (T i).ι → ComplexSummand (Ω i) := fun i w => ⟨w.1.1, w.2⟩
  have up_inj : ∀ i, Function.Injective (up i) := fun i a b h => by
    obtain ⟨⟨p, hp⟩, j⟩ := a
    obtain ⟨⟨q, hq⟩, j'⟩ := b
    simp only [up, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  let x' : ∀ i, (T i).ι := fun i => ⟨⟨(x.1 i).1, Finset.mem_insert_self _ _⟩, (x.1 i).2⟩
  let z' : ∀ i, (T i).ι := fun i =>
    ⟨⟨(z.1 i).1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, (z.1 i).2⟩
  let D : ∀ i, T i ⟶ T i := fun i a b => summandD (Ω i) (up i a) (up i b)
  let sgn : ∀ i, (T i).ι → ℤ := fun i a => (-1) ^ ((up i a).1 : ℤ).natAbs
  have hD : ∀ i, D i ≫ D i = 0 := fun i => by
    ext a b
    change ∑ w : (Σ p : S i, ((Ω i).X p.1).ι), D i a w ≫ D i w b = 0
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun p _ => ?_
    exact congrFun (congrFun ((Ω i).d_comp_d a.1.1 p.1 b.1.1) a.2) b.2
  have hsgn : ∀ i a b, D i a b ≠ 0 → sgn i b = -sgn i a := fun i a b h => by
    have hr : c.Rel a.1.1 b.1.1 := by_contra fun hr => h (by
      change (Ω i).d a.1.1 b.1.1 a.2 b.2 = 0
      rw [(Ω i).shape _ _ hr]
      rfl)
    change (-1 : ℤ) ^ (b.1.1 : ℤ).natAbs = -((-1) ^ (a.1.1 : ℤ).natAbs)
    rw [he _ _ hr, neg_one_pow_natAbs, neg_one_pow_natAbs, Int.negOnePow_add,
      Int.negOnePow_odd e ho]
    simp
  have key := entry_koszul_comp hF T sgn D hD hsgn x' z'
  let E : ∀ a b : ∀ i, (T i).ι, (F.obj fun l => (T l).X (a l)) ⟶ F.obj fun l => (T l).X (b l) :=
    fun a b => aboveEntry F Ω (fun i => up i (a i)) (fun i => up i (b i))
  have hE : ∀ a b, E a b = ∑ i, (∏ l ∈ Finset.univ.filter (· < i), sgn l (a l)) •
      F.map ((fun l => if l = i then D l (a l) (b l)
        else (𝟙 (T l) : Mat_.Hom (T l) (T l)) (a l) (b l) :
        ∀ l, (T l).X (a l) ⟶ (T l).X (b l)) :
        (fun l => (T l).X (a l)) ⟶ (fun l => (T l).X (b l))) := by
    intro a b
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· • ·) (operationSign_eq_prod _ i) (congrArg F.map (funext fun l => ?_))
    split_ifs
    · rfl
    · have hid : ∀ p q : (T l).ι,
          summandId (Ω l) (up l p) (up l q) = (𝟙 (T l) : Mat_.Hom (T l) (T l)) p q := fun p q => by
        by_cases h : p = q
        · subst h
          exact (dif_pos rfl).trans (Mat_.id_apply_self (T l) p).symm
        · exact (dif_neg fun h' => h (up_inj l h')).trans (Mat_.id_apply_of_ne (T l) _ _ h).symm
      exact hid (a l) (b l)
  simp only [← hE] at key
  refine Eq.trans ?_ key
  let lift : AboveIndex Ω s → ∀ i, (T i).ι := fun y i =>
    ⟨⟨(y.1 i).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ y)))⟩, (y.1 i).2⟩
  refine Fintype.sum_of_injective lift (fun a b h => Subtype.ext (funext fun i => ?_)) _
    (fun w => E x' w ≫ E w z') (fun w hw => ?_) (fun y => rfl)
  · exact congrArg (up i) (congrFun h i)
  · by_contra h0
    have h1 : E x' w ≠ 0 := fun h => h0 (by rw [h, Limits.zero_comp])
    have h2 := aboveEntry_ne_zero hF he h1
    refine hw ⟨⟨fun i => up i (w i), ?_⟩, funext fun i => rfl⟩
    rw [h2, hs]
    exact congrArg (· + e) x.2

open Classical in
/-- The **tensor-type operation on complexes bounded above**.  For a functor `F` of several slots
that is additive in each, and complexes `Ω i` of formal direct sums that are bounded above, with
differentials all raising or all lowering the degree by one:

* the chain object in degree `r` is the formal direct sum of the values of `F` at all choices of
  one summand of a nonzero chain object in every slot whose degrees add up to `r`; there are
  only finitely many, because the complexes are bounded above;
* the differential is the sum over the slots `i` of `(-1)` to the sum of the degrees in the slots
  before `i`, times `F` at the differential in slot `i` and identities in all other slots.

With the operation of a planar arc diagram on cobordisms for `F` this is the planar composition
of complexes; with two stacked boxes it is the tensor product `⊗` of complexes of tangles.

Convention: the sign of a slot counts the degrees of the earlier slots, as in Bar-Natan's Section 5.

See more: bar-natan-tangles-cobordisms p.24
See more: rozansky-infinite-torus-braid p.6
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.8 -/
noncomputable def boundedAboveOperation (F : (∀ i, C i) ⥤ C') (hF : IsSlotAdditive F)
    (hc : StepsByOne c) (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) : HomologicalComplex (Mat_ C') c where
  X r := aboveObj F Ω hΩ r
  d r s := if c.Rel r s then aboveD F Ω hΩ r s else 0
  shape _ _ h := if_neg h
  d_comp_d' r s t hrs hst := by
    simp only [if_pos hrs, if_pos hst]
    obtain ⟨e, ho, he⟩ := hc.exists_step
    have := finite_aboveIndex Ω hΩ s
    let := Fintype.ofFinite (AboveIndex Ω s)
    ext x z
    change ∑ y : AboveIndex Ω s, aboveEntry F Ω x.1 y.1 ≫ aboveEntry F Ω y.1 z.1 = 0
    exact sum_aboveEntry_comp hF ho he (he r s hrs) x z

/-- The operation of complexes bounded above is bounded above, by the sum of their bounds. -/
theorem boundedAbove_boundedAboveOperation (F : (∀ i, C i) ⥤ C') (hF : IsSlotAdditive F)
    (hc : StepsByOne c) (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) : boundedAbove (boundedAboveOperation F hF hc Ω hΩ) := by
  choose a ha using id hΩ
  refine ⟨∑ i, a i, fun r hr => ?_⟩
  have hempty : IsEmpty (AboveIndex Ω r) := ⟨fun x => by
    have : ∑ i, ((x.1 i).1 : ℤ) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => by
      by_contra h
      exact (x.1 i).1.2 (ha i _ (not_le.1 h))
    omega⟩
  have : IsEmpty ((boundedAboveOperation F hF hc Ω hΩ).X r).ι := hempty
  exact ⟨fun _ => ⟨⟨⟨fun i => isEmptyElim i⟩, fun _ => by ext i; exact isEmptyElim i⟩⟩,
    fun _ => ⟨⟨⟨fun _ j => isEmptyElim j⟩, fun _ => by ext _ j; exact isEmptyElim j⟩⟩⟩

end Operation

end BarNatan

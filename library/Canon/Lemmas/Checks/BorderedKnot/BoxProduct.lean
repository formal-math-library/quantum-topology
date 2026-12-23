/-
The box tensor product of type DA bimodules, by its maps on all elements.
-/
import Canon.Lemmas.Checks.BorderedKnot.TypeDABimodule
import Canon.Lemmas.FurtherTheory.BorderedKnot.BoxMorphisms

/-!
# The maps of a box tensor product

Ozsváth and Szabó define the box tensor product of type DA bimodules `X` and `Y` by its map `δ¹`:
the outputs of the iterated map of `Y` are fed to the map of `X`.  The product of this library is
given by its operations on pure elements.  Its maps on all elements are those of the source.

## Main definitions

* `Checks.BorderedKnot.onIterate`: a function of elements on an iterate of the map of a bimodule.

## Main results

* `Checks.BorderedKnot.eventually_inputMaps_box`: the map of the product is that of `X` after the
  iterated map of `Y`.

## See more

* P. Ozsváth, Z. Szabó, *Kauffman states, bordered algebras, and a bigraded knot invariant*,
  section 2
-/

open BorderedKnot SliceAlgebra Filter
open BorderedKnot.Coefficients (iterate splitSum_eq_sum spread)
open FurtherTheory (feedAt feedAt_single iterate_apply)

namespace Checks.BorderedKnot

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}

open Classical in
/-- The value of `F` on the part from `y` to `y'` of the `n`-th iterate of the map `δ¹` of `Y` on
the elements `cs`.  The first application reads some of the first elements and puts out the first
argument of `F`, and the other applications do the rest. -/
noncomputable def onIterate {V : Type*} [AddCommMonoid V] (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (y' : Y.Gen) :
    ℕ → (List (SliceAlgebra m₂ k₂ S₂) → V) → Y.Gen → List (SliceAlgebra m₁ k₁ S₁) → V
  | 0, F, y, cs => if cs = [] ∧ y = y' then F [] else 0
  | n + 1, F, y, cs => ∑ j ∈ Finset.range (cs.length + 1), ∑ z,
      onIterate Y y' n (fun bs => F (inputMaps Y y (cs.take j) z :: bs)) z (cs.drop j)

section Extensions

variable {m k m' k' : ℕ} {S S' : Finset ℕ} {V : Type*} [AddCommGroup V] [Module SliceField V]

/-- Extensions in one entry agree if the functions do on the terms. -/
theorem extend_congr {f g : PureElement m k S → V} {b : SliceAlgebra m k S}
    (h : ∀ p, coeff b p ≠ 0 → f p = g p) : extend f b = extend g b := by
  refine (Finsupp.linearCombination_apply _ _).trans
    (Eq.trans ?_ (Finsupp.linearCombination_apply _ _).symm)
  exact Finsupp.sum_congr fun p hp => by rw [h p (Finsupp.mem_support_iff.1 hp)]

/-- If a sequence of functions is eventually constant on each list, so are the extensions. -/
theorem eventually_extendList {f : ℕ → List (PureElement m k S) → V}
    {g : List (PureElement m k S) → V} (h : ∀ as, ∀ᶠ N in atTop, f N as = g as)
    (bs : List (SliceAlgebra m k S)) : ∀ᶠ N in atTop, extendList (f N) bs = extendList g bs := by
  induction bs generalizing f g with
  | nil => exact h []
  | cons b bs ih =>
    filter_upwards [(Finsupp.support b).eventually_all.2 fun p _ => ih fun as => h (p :: as)]
      with N hN
    exact extend_congr fun p hp => hN p (Finsupp.mem_support_iff.2 hp)

/-- Extensions in two entries may be exchanged. -/
theorem extend_exchange (f : PureElement m' k' S' → PureElement m k S → V)
    (c : SliceAlgebra m' k' S') (b : SliceAlgebra m k S) :
    extend (fun q => extend (f q) b) c = extend (fun p => extend (fun q => f q p) c) b :=
  (extendList_extend (fun q l => l.head?.elim 0 (f q)) c [b]).symm

/-- A linear extension of one extension on the first elements and another on the rest. -/
theorem sum_extend_extendList_take
    (g : PureElement m' k' S' → List (PureElement m k S) → V)
    (f : List (PureElement m k S) → SliceAlgebra m' k' S') (cs : List (SliceAlgebra m k S)) :
    ∑ j ∈ Finset.range (cs.length + 1),
        extend (fun q => extendList (g q) (cs.drop j)) (extendList f (cs.take j)) =
      extendList (fun as => ∑ j ∈ Finset.range (as.length + 1),
        extend (fun q => g q (as.drop j)) (f (as.take j))) cs := by
  induction cs generalizing f with
  | nil => simp [extendList]
  | cons c cs ih =>
    have hR : (fun p => extendList (fun ps => ∑ j ∈ Finset.range ((p :: ps).length + 1),
          extend (fun q => g q ((p :: ps).drop j)) (f ((p :: ps).take j))) cs) =
        fun p => (∑ j ∈ Finset.range (cs.length + 1), extend (fun q => extendList (g q)
          (cs.drop j)) (extendList (fun ps => f (p :: ps)) (cs.take j))) +
            extend (fun q => extendList (fun ps => g q (p :: ps)) cs) (f []) := funext fun p => by
      rw [ih, ← extendList_extend, ← extendList_add]
      exact congrArg (extendList · cs) (funext fun ps => Finset.sum_range_succ' _ _)
    refine Eq.trans ?_ (congrArg (extend · c) hR).symm
    rw [extend_add, extend_sum]
    refine (Finset.sum_range_succ' _ _).trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ => ?_) ?_)
    · exact (extend_comp (extend fun q => extendList (g q) (cs.drop j))
        (fun p => extendList (fun ps => f (p :: ps)) (cs.take j)) c).symm
    · exact extend_exchange (fun q p => extendList (fun ps => g q (p :: ps)) cs) (f []) c

end Extensions

section Iterates

variable {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (y' : Y.Gen)

/-- The value of a linear extension in the first entry. -/
theorem feedAt_extend_cons (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (d : SliceAlgebra m₂ k₂ S₂) (L : List (PureElement m₂ k₂ S₂) × Y.Gen →₀ ZMod 2) :
    feedAt y' (fun bs => extend (fun b => f (b :: bs)) d) L =
      extend (fun b => feedAt y' (fun bs => f (b :: bs)) L) d := by
  induction L using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    exact (extend_comp (0 : SliceAlgebra m₃ k₃ S₃ →ₗ[SliceField] _) (fun _ => 0) d).symm
  | add v w hv hw => simp only [map_add, hv, hw, extend_add]
  | single r c =>
    simp only [feedAt_single]
    split_ifs
    · exact (extend_comp (LinearMap.lsmul SliceField _ c) (fun b => f (b :: r.1)) d).symm
    · simp only [smul_zero]
      exact (extend_comp (0 : SliceAlgebra m₃ k₃ S₃ →ₗ[SliceField] _) (fun _ => 0) d).symm

/-- The value on the next iterate: its first application puts out the first entry. -/
theorem feedAt_iterate_succ (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃) (n : ℕ)
    (y : Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    feedAt y' f (iterate Y.opSum (n + 1) y as) = ∑ j ∈ Finset.range (as.length + 1), ∑ z,
      extend (fun b => feedAt y' (fun bs => f (b :: bs)) (iterate Y.opSum n z (as.drop j)))
        (Y.op y (as.take j) z) := by
  rw [Coefficients.iterate_succ, splitSum_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DAOperations.spread_opSum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine (Finsupp.apply_linearCombination _ _ _ _).trans ?_
  refine congrArg (extend · (Y.op y (as.take j) z)) (funext fun b => ?_)
  exact Finsupp.linearCombination_mapDomain _ _ _

open Classical in
/-- The value of an extension on an iterate is the extension of its value on pure elements. -/
theorem onIterate_extendList (n : ℕ) (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (y : Y.Gen) (cs : List (SliceAlgebra m₁ k₁ S₁)) :
    onIterate Y y' n (extendList f) y cs =
      extendList (fun as => feedAt y' f (iterate Y.opSum n y as)) cs := by
  induction n generalizing f y cs with
  | zero =>
    cases cs with
    | nil =>
      have h : feedAt y' f (iterate Y.opSum 0 y []) = if y = y' then f [] else 0 :=
        (congrArg _ (if_pos rfl)).trans ((feedAt_single y' f ([], y) 1).trans (one_smul _ _))
      exact (if_congr (and_iff_right rfl) rfl rfl).trans h.symm
    | cons c cs =>
      rw [onIterate, if_neg (by simp)]
      simp only [extendList_cons, iterate, reduceCtorEq, if_false, map_zero, extendList_zero]
      exact (extendList_zero [c]).symm
  | succ n ih =>
    have h : ∀ z d l, onIterate Y y' n (fun bs => extendList f (d :: bs)) z l =
        extend (fun b => extendList (fun as =>
          feedAt y' (fun bs => f (b :: bs)) (iterate Y.opSum n z as)) l) d := fun z d l => by
      rw [← extendList_extend]
      refine Eq.trans (congrArg (onIterate Y y' n · z l) (funext fun bs =>
        (extendList_extend (fun b bs => f (b :: bs)) d bs).symm)) ((ih _ z l).trans ?_)
      exact congrArg (extendList · l) (funext fun as => feedAt_extend_cons y' f d _)
    rw [onIterate, Finset.sum_comm]
    simp only [h, inputMaps, sum_extend_extendList_take, feedAt_iterate_succ]
    rw [← extendList_sum]
    exact congrArg (extendList · cs) (funext fun as => Finset.sum_comm)

open Classical in
/-- The value at the lists that end at one generator, as a sum over all lists. -/
theorem feedAt_eq_finsum (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (L : List (PureElement m₂ k₂ S₂) × Y.Gen →₀ ZMod 2) :
    feedAt y' f L = ∑ᶠ bs, L (bs, y') • f bs := by
  have h : feedAt y' f L = ∑ᶠ r, L r • if r.2 = y' then f r.1 else 0 :=
    (Finsupp.linearCombination_apply _ _).trans (finsum_eq_sum_of_support_subset _ fun r hr =>
      Finsupp.mem_support_iff.2 (left_ne_zero_of_smul hr)).symm
  have hs : (Function.support fun r : List (PureElement m₂ k₂ S₂) × Y.Gen =>
      L r • if r.2 = y' then f r.1 else 0) ⊆ Set.range fun bs => (bs, y') := fun r hr =>
    ⟨r.1, Prod.ext rfl (by_contra fun hne => hr (by simp [Ne.symm hne]))⟩
  rw [h, ← Set.indicator_eq_self.2 hs, ← finsum_mem_def,
    finsum_mem_range (Prod.mk_left_injective y')]
  simp

end Iterates

/-- **The map of a box tensor product** is that of the source.  For compatible bimodules `X` and `Y`
the map `δ¹` of the product, on all elements of the incoming algebra, is the map of `X` on the
iterated map of `Y`: the sum of its values on the iterates, of which only finitely many count. -/
theorem eventually_inputMaps_box {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (h : X.IsBoxDefined Y) (p q : (X.box Y).Gen)
    (cs : List (SliceAlgebra m₁ k₁ S₁)) : ∀ᶠ N in atTop, inputMaps (X.box Y) p cs q =
      ∑ n ∈ Finset.range N,
        onIterate Y q.1.2 n (fun bs => inputMaps X p.1.1 bs q.1.1) p.1.2 cs := by
  have hN := eventually_extendList (f := fun N as => ∑ n ∈ Finset.range N,
    feedAt q.1.2 (fun bs => X.op p.1.1 bs q.1.1) (iterate Y.opSum n p.1.2 as))
    (g := fun as => (X.box Y).op p as q) (fun as => ?_) cs
  · filter_upwards [hN] with N hN
    refine hN.symm.trans ?_
    rw [extendList_sum]
    exact Finset.sum_congr rfl fun n _ => (onIterate_extendList _ n _ _ cs).symm
  · obtain ⟨N, hN⟩ := h p as
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [← map_sum, feedAt_eq_finsum]
    refine finsum_congr fun bs => ?_
    simp only [Finsupp.finsetSum_apply, iterate_apply, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hb
    · rfl
    · rw [zero_smul]
      by_cases hz : Y.multiplicity p.1.2 as bs q.1.2 = 0
      · rw [hz, zero_smul]
      · rw [hN bs (by omega) _ hz, smul_zero]

end Checks.BorderedKnot

/-
The homomorphism from the integral idempotented quantum group to the classes of `U` is bijective.
-/
import Canon.Bridge.Proofs.KacMoody.AtoU
import Canon.Bridge.Proofs.KacMoody.CoverClasses
import Canon.Bridge.Proofs.QuantumGroup.CoverUdot
import Canon.KacMoody.DividedPower
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.QuantumGroup.IdempotentedLift
import Canon.Other.Proofs.Lemmas.Category.Mat.Additive

/-!
# The classes of `U` are the integral idempotented quantum group

A linear map from the weight space of the integral form to the classes of the 1-morphisms of
`U` that sends the words without higher exponents to their classes is bijective, for any set of
colours and any weights. Classes come from finitely many colours and split over the weights of
a covering lattice, and there the theorem of Khovanov and Lauda for finitely many colours
applies.

## Main statements

* `KacMoody.bijective_of_divClass_eq`: the bijectivity.
-/

universe u u' v w

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents PresentedBicategory
open Filter

namespace QuantumGroup

variable {I : Type*} {X : Type*} [AddCommGroup X] (C : CartanDatum I) (α : I → X)
  (h : I → X →+ ℤ)

/-- The letters of a sequence with divided powers, one by one. -/
def plainPowers (w : List (ℤˣ × I × ℕ)) : List (ℤˣ × I × ℕ) :=
  w.flatMap fun s => List.replicate s.2.2 (s.1, s.2.1, 1)

/-- The factorials of the exponents of a sequence. -/
def powersFactor (w : List (ℤˣ × I × ℕ)) : LaurentPolynomial ℤ :=
  (w.map fun s => qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d s.2.1) s.2.2).prod

/-- The same exponents with the colours renamed. -/
abbrev recolour {J : Type*} (σ : J → I) (w : List (ℤˣ × J × ℕ)) : List (ℤˣ × I × ℕ) :=
  w.map fun s => (s.1, (σ s.2.1, s.2.2))

omit [AddCommGroup X] in
/-- The letters one by one have exponents at most one. -/
theorem le_one_of_mem_plainPowers {w : List (ℤˣ × I × ℕ)} {s : ℤˣ × I × ℕ}
    (hs : s ∈ plainPowers w) : s.2.2 ≤ 1 := by
  simp only [plainPowers, List.mem_flatMap, List.mem_replicate] at hs
  obtain ⟨t, -, -, rfl⟩ := hs
  exact le_rfl

omit [AddCommGroup X] in
/-- Renaming commutes with taking the letters one by one. -/
theorem plainPowers_recolour {J : Type*} (σ : J → I) (w : List (ℤˣ × J × ℕ)) :
    plainPowers (recolour σ w) = recolour σ (plainPowers w) := by
  simp [plainPowers, recolour, List.map_flatMap, List.flatMap_map]

omit [AddCommGroup X] in
/-- The factorials do not see names of colours. -/
theorem powersFactor_recolour {J : Type*} (σ : J → I) (C' : CartanDatum J)
    (hd : ∀ j, C'.d j = C.d (σ j)) (w : List (ℤˣ × J × ℕ)) :
    powersFactor C (recolour σ w) = powersFactor C' w := by
  simp [powersFactor, recolour, Function.comp_def, hd]

/-- The weight of the letters one by one. -/
theorem wtDiv_plainPowers (w : List (ℤˣ × I × ℕ)) :
    Udot.wtDiv α (plainPowers w) = Udot.wtDiv α w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [show plainPowers (s :: w) = List.replicate s.2.2 (s.1, s.2.1, 1) ++ plainPowers w by
        simp [plainPowers], UdotOver.wtDiv_append, ih, UdotOver.wtDiv_replicate,
      UdotOver.wtDiv_cons]
    simp [Udot.wtDiv]

/-- A product of divided powers times the factorials is the product of its letters. -/
theorem powersFactor_smul_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) (hw' : lam + Udot.wtDiv α (plainPowers w) = mu) :
    powersFactor C w • AUdot.divWord C α h w lam mu hw =
      AUdot.divWord C α h (plainPowers w) lam mu hw' := by
  refine Subtype.ext (Subtype.ext ?_)
  show UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate (powersFactor C w) •
      UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
        (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w) =
    UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
      (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate (plainPowers w))
  rw [← UdotOver.mkFrom_smul]
  congr 1
  clear hw hw'
  induction w with
  | nil => simp [powersFactor, plainPowers, UdotOver.divWordFree]
  | cons s w ih =>
    rw [show powersFactor C (s :: w) = qFactorial
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d s.2.1) s.2.2 * powersFactor C w by
        simp [powersFactor],
      show plainPowers (s :: w) = List.replicate s.2.2 (s.1, s.2.1, 1) ++ plainPowers w by
        simp [plainPowers],
      show UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate (s :: w) =
        UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate [s] *
          UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w from
        UdotOver.divWordFree_append C (RatFunc ℚ) Udot.indeterminate [s] w,
      map_mul, UdotOver.divWordFree_append, ← smul_mul_smul_comm, ih,
      UdotOver.divWordFree_singleton, UdotOver.divWordFree_replicate,
      UdotOver.laurentEval_qFactorial, qFactorial_smul_dividedPower _ _
        (AUdot.qFactorial_indeterminate_pow_ne_zero (C.d_pos _).ne' _)]

/-- The factorials do not vanish. -/
theorem powersFactor_ne_zero (w : List (ℤˣ × I × ℕ)) : powersFactor C w ≠ 0 := by
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨s, -, hs⟩ := List.mem_map.1 h0
  refine AUdot.qFactorial_indeterminate_pow_ne_zero (C.d_pos s.2.1).ne' s.2.2 ?_
  rw [← UdotOver.laurentEval_qFactorial, hs, map_zero]

/-- The weight spaces of the integral form have no torsion. -/
theorem AUdot.eq_zero_of_smul_eq_zero {lam mu : X} {p : LaurentPolynomial ℤ} (hp : p ≠ 0)
    {x : AUdot.Hom C α h lam mu} (hx : p • x = 0) : x = 0 := by
  refine Subtype.ext ?_
  have hx' : UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p • x.1 = 0 :=
    congrArg Subtype.val hx
  refine (smul_eq_zero.1 hx').resolve_left fun h0 => hp ?_
  exact UdotOver.ratFunc_laurentEval_injective (h0.trans (map_zero _).symm)

end QuantumGroup

namespace KacMoody

/-- Two sums over finite sets of indices as one sum over their union. -/
theorem sum_union_add {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    {N : Type*} [AddCommGroup N] {F : ι → Type*} [∀ i, FunLike (F i) (M i) N]
    [∀ i, AddMonoidHomClass (F i) (M i) N] (f : ∀ i, F i) (S T : Finset ι) (b c : ∀ i, M i) :
    ∑ i ∈ S ∪ T, f i ((if i ∈ S then b i else 0) + if i ∈ T then c i else 0) =
      ∑ i ∈ S, f i (b i) + ∑ i ∈ T, f i (c i) := by
  simp only [map_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine ((Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_).symm).trans
      (Finset.sum_congr rfl fun i hi => by rw [if_pos hi])
    rw [if_neg hi, map_zero]
  · refine ((Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_).symm).trans
      (Finset.sum_congr rfl fun i hi => by rw [if_pos hi])
    rw [if_neg hi, map_zero]

open QuantumGroup

section Colour

variable {I : Type u} {J : Type u'} {X : Type v} [AddCommGroup X] (σ : J → I)
  {C : CartanDatum I} {C' : CartanDatum J} {α : I → X} {h : I → X →+ ℤ} {k : Type w}
  [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} (hd : ∀ j, C'.d j = C.d (σ j))
  (hcar : ∀ i j, C'.cartan i j = C.cartan (σ i) (σ j)) (hσ : Function.Injective σ)
  (H : IsGradedDatum C α h k Q)
  (H' : IsGradedDatum C' (fun j => α (σ j)) (fun j => h (σ j)) k (fun i j => Q (σ i) (σ j)))
  (lam mu : X)

/-- The functor of a map of colours commutes with shifts. -/
theorem commutesWithShift_colourFunctor :
    letI := H.grading
    letI := H'.grading
    SplitGrothendieck.CommutesWithShift (colourFunctor σ hd hcar hσ H H' lam mu) :=
  fun _ _ => rfl

/-- The map of classes of a map of colours. -/
def colourClass : ClassHom H' lam mu →ₗ[LaurentPolynomial ℤ] ClassHom H lam mu :=
  letI := H.grading
  letI := H'.grading
  SplitGrothendieck.classMap (commutesWithShift_colourFunctor σ hd hcar hσ H H' lam mu)

/-- The class of a word goes to the class of the word with the colours renamed. -/
theorem colourClass_wordClass (w : List (ℤˣ × J × ℕ))
    (hw : lam + Udot.wtDiv (fun j => α (σ j)) w = mu)
    (hw' : lam + Udot.wtDiv α (recolour σ w) = mu) :
    colourClass σ hd hcar hσ H H' lam mu (wordClass H' w lam mu hw) =
      wordClass H (recolour σ w) lam mu hw' := by
  let := H.grading
  let := H'.grading
  refine (SplitGrothendieck.classMap_classOf
    (commutesWithShift_colourFunctor σ hd hcar hσ H H' lam mu) _).trans
      (congrArg SplitGrothendieck.classOf (Shifted.Hom.ext (Subtype.ext ?_) rfl))
  show (plainWord w).map (colourLetter σ) = plainWord (recolour σ w)
  simp [plainWord, recolour, List.map_flatMap, List.flatMap_map, colourLetter]

end Colour

variable {I : Type u} {X : Type v} [AddCommGroup X] {C : CartanDatum I} {α : I → X}
  {h : I → X →+ ℤ} {k : Type w} [Field k]

/-- The restricted matrix of Khovanov and Lauda is that of the restricted datum. -/
theorem standardDatum_restrict (s : Finset I) :
    (fun i j : s => standardDatum k C i j) = standardDatum k (C.restrict s) := by
  classical
  funext i j
  simp only [standardDatum, Subtype.ext_iff, CartanDatum.restrict_cartan]

/-- Products of divided powers of a cover go to those with the colours of `I`. -/
theorem exists_coverPush (hα : ∀ i j, h i (α j) = C.cartan i j) (s : Finset I) (lam : X)
    (x y : Cover.Lattice s) {a b : X} (hx : Cover.proj α s lam x = a)
    (hy : Cover.proj α s lam y = b) :
    ∃ P : AUdot.Hom (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) x y
        →ₗ[LaurentPolynomial ℤ] AUdot.Hom C α h a b,
      ∀ (w : List (ℤˣ × s × ℕ)) (hw : x + Udot.wtDiv (Cover.root s) w = y)
        (hw' : a + Udot.wtDiv α (recolour Subtype.val w) = b),
        P (AUdot.divWord (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) w x y hw) =
          AUdot.divWord C α h (recolour Subtype.val w) a b hw' := by
  subst hx hy
  exact ⟨AUdot.push C α h hα s lam x y, fun w hw _ => AUdot.push_divWord C α h hα s lam x y w hw⟩

section Stages

variable (H : IsGradedDatum C α h k (standardDatum k C)) (lam mu : X)

/-- The classes of a finite set of colours among all classes. -/
abbrev stageClass (s : Finset I) :
    ClassHom (H.restrict s) lam mu →ₗ[LaurentPolynomial ℤ] ClassHom H lam mu :=
  colourClass Subtype.val (fun _ => rfl) (fun _ _ => rfl) Subtype.val_injective H (H.restrict s)
    lam mu

/-- The classes of a finite set of colours among those of a larger one. -/
abbrev stageTransition {s t : Finset I} (hst : s ≤ t) :
    ClassHom (H.restrict s) lam mu →ₗ[LaurentPolynomial ℤ] ClassHom (H.restrict t) lam mu :=
  colourClass (colourIncl hst) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ e => Subtype.ext (congrArg (fun i : t => (i : I)) e)) (H.restrict t) (H.restrict s)
    lam mu

/-- The weights of a cover above the target. -/
abbrev StageWeight (s : Finset I) : Type u :=
  {ν : Cover.Lattice s // Cover.proj α s lam ν = mu}

/-- The integral form from the base of a cover to a weight above the target. -/
abbrev StageHom (s : Finset I) (ν : StageWeight (α := α) lam mu s) :=
  AUdot.Hom (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) (Cover.base s) ν.1

/-- The property of the maps of a stage that fixes them on words. -/
abbrev IsWordMap (s : Finset I) (e : ∀ ν : StageWeight (α := α) lam mu s,
    StageHom (C := C) (h := h) lam mu s ν →ₗ[LaurentPolynomial ℤ]
      ClassHom (H.restrict s) lam mu) : Prop :=
  ∀ (w : List (ℤˣ × s × ℕ)), (∀ p ∈ w, p.2.2 ≤ 1) → ∀ (ν : StageWeight (α := α) lam mu s)
    (hw : Cover.base s + Udot.wtDiv (Cover.root s) w = ν.1)
    (hw' : lam + Udot.wtDiv (fun i : s => α i) w = mu),
    e ν (AUdot.divWord (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) w (Cover.base s) ν.1
      hw) = wordClass (H.restrict s) w lam mu hw'

variable {lam mu}

/-- A word of a cover above the target, in the weights. -/
theorem wtDiv_recolour {s : Finset I} {w : List (ℤˣ × s × ℕ)} {ν : StageWeight (α := α) lam mu s}
    (hw : Cover.base s + Udot.wtDiv (Cover.root s) w = ν.1) :
    lam + Udot.wtDiv α (recolour Subtype.val w) = mu := by
  rw [← ν.2, ← hw, map_add, Cover.proj_base, Cover.proj_wtDiv]

/-- The same weight, with the colours of the finite set. -/
theorem wtDiv_restrict {s : Finset I} {w : List (ℤˣ × s × ℕ)} {ν : StageWeight (α := α) lam mu s}
    (hw : Cover.base s + Udot.wtDiv (Cover.root s) w = ν.1) :
    lam + Udot.wtDiv (fun i : s => α i) w = mu := by
  rw [← wtDiv_recolour hw]
  simp [Udot.wtDiv, Function.comp_def]

/-- On a cover a map that sends words to their classes is the map of the stage. -/
theorem map_coverPush_eq {s : Finset I} (γ : AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      ClassHom H lam mu)
    (htf : ∀ (p : LaurentPolynomial ℤ) (x : ClassHom H lam mu), p ≠ 0 → p • x = 0 → x = 0)
    (hγ : ∀ (w : List (ℤˣ × I × ℕ)), (∀ p ∈ w, p.2.2 ≤ 1) → ∀ hw : lam + Udot.wtDiv α w = mu,
      γ (AUdot.divWord C α h w lam mu hw) = wordClass H w lam mu hw)
    (e : ∀ ν : StageWeight (α := α) lam mu s, StageHom (C := C) (h := h) lam mu s ν
      →ₗ[LaurentPolynomial ℤ] ClassHom (H.restrict s) lam mu)
    (he : IsWordMap H lam mu s e)
    (ν : StageWeight (α := α) lam mu s)
    (P : StageHom (C := C) (h := h) lam mu s ν →ₗ[LaurentPolynomial ℤ] AUdot.Hom C α h lam mu)
    (hP : ∀ (w : List (ℤˣ × s × ℕ)) (hw : Cover.base s + Udot.wtDiv (Cover.root s) w = ν.1)
      (hw' : lam + Udot.wtDiv α (recolour Subtype.val w) = mu),
      P (AUdot.divWord (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) w (Cover.base s) ν.1
        hw) = AUdot.divWord C α h (recolour Subtype.val w) lam mu hw')
    (a : StageHom (C := C) (h := h) lam mu s ν) :
    γ (P a) = stageClass H lam mu s (e ν a) := by
  induction a using AUdot.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | divWord w hw =>
    have hw₁ := hw
    rw [← wtDiv_plainPowers] at hw₁
    refine sub_eq_zero.1 (htf _ _ (powersFactor_ne_zero (C.restrict s) w) ?_)
    rw [smul_sub, sub_eq_zero, ← map_smul γ, ← map_smul P, ← map_smul (stageClass H lam mu s),
      ← map_smul (e ν), powersFactor_smul_divWord _ _ _ _ _ _ hw hw₁,
      hP _ hw₁ (wtDiv_recolour hw₁),
      hγ _ (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact le_one_of_mem_plainPowers (s := q) hq),
      he _ (fun q hq => le_one_of_mem_plainPowers hq) ν hw₁ (wtDiv_restrict hw₁)]
    exact (colourClass_wordClass Subtype.val _ _ _ H (H.restrict s) lam mu _ _ _).symm

/-- The stages of a larger and a smaller set of colours agree on products of divided powers. -/
theorem stageTransition_divWord {s t : Finset I} (hst : s ≤ t)
    (e : ∀ ν : StageWeight (α := α) lam mu s, StageHom (C := C) (h := h) lam mu s ν
      →ₗ[LaurentPolynomial ℤ] ClassHom (H.restrict s) lam mu)
    (he : IsWordMap H lam mu s e)
    (e' : ∀ ν : StageWeight (α := α) lam mu t, StageHom (C := C) (h := h) lam mu t ν
      →ₗ[LaurentPolynomial ℤ] ClassHom (H.restrict t) lam mu)
    (he' : IsWordMap H lam mu t e')
    (htt : ∀ (p : LaurentPolynomial ℤ) (x : ClassHom (H.restrict t) lam mu),
      p ≠ 0 → p • x = 0 → x = 0)
    (w : List (ℤˣ × s × ℕ)) (ν : StageWeight (α := α) lam mu s)
    (ν' : StageWeight (α := α) lam mu t)
    (hw : Cover.base s + Udot.wtDiv (Cover.root s) w = ν.1)
    (hw' : Cover.base t + Udot.wtDiv (Cover.root t) (recolour (colourIncl hst) w) = ν'.1) :
    stageTransition H lam mu hst (e ν (AUdot.divWord (C.restrict s) (Cover.root s)
        (Cover.coroot α h s lam) w (Cover.base s) ν.1 hw)) =
      e' ν' (AUdot.divWord (C.restrict t) (Cover.root t) (Cover.coroot α h t lam)
        (recolour (colourIncl hst) w) (Cover.base t) ν'.1 hw') := by
  have hw₁ := hw
  have hw₁' := hw'
  rw [← wtDiv_plainPowers] at hw₁ hw₁'
  refine sub_eq_zero.1 (htt _ _ (powersFactor_ne_zero (C.restrict s) w) ?_)
  rw [smul_sub, sub_eq_zero, ← map_smul (stageTransition H lam mu hst), ← map_smul (e ν),
    ← map_smul (e' ν'), powersFactor_smul_divWord _ _ _ _ _ _ hw hw₁,
    ← powersFactor_recolour (C.restrict t) (colourIncl hst) (C.restrict s) (fun _ => rfl),
    powersFactor_smul_divWord _ _ _ _ _ _ hw' hw₁',
    he _ (fun q hq => le_one_of_mem_plainPowers hq) ν hw₁ (wtDiv_restrict hw₁),
    he' _ (fun q hq => le_one_of_mem_plainPowers hq) ν' hw₁' (wtDiv_restrict hw₁')]
  have ht : lam + Udot.wtDiv (fun i : t => α i) (recolour (colourIncl hst) (plainPowers w)) =
      mu := by
    rw [← wtDiv_restrict hw₁]
    simp [Udot.wtDiv, Function.comp_def]
  refine (colourClass_wordClass (colourIncl hst) _ _ _ (H.restrict t) (H.restrict s) lam mu
    _ (wtDiv_restrict hw₁) ht).trans ?_
  simp only [plainPowers_recolour]

/-- A linear map that sends the words without higher exponents to their classes is bijective
from the integral form. -/
theorem bijective_of_wordClass (hα : ∀ i j, h i (α j) = C.cartan i j)
    (γ : AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ] ClassHom H lam mu)
    (htf : ∀ (p : LaurentPolynomial ℤ) (x : ClassHom H lam mu), p ≠ 0 → p • x = 0 → x = 0)
    (hγ : ∀ (w : List (ℤˣ × I × ℕ)), (∀ p ∈ w, p.2.2 ≤ 1) → ∀ hw : lam + Udot.wtDiv α w = mu,
      γ (AUdot.divWord C α h w lam mu hw) = wordClass H w lam mu hw) :
    Function.Bijective γ := by
  classical
  choose e he₁ he₂ he₃ using fun s : Finset I =>
    exists_coverClasses (k := k) (C := C.restrict s) (Cover.coroot_root α h s lam C hα)
      (Cover.proj α s lam) (Cover.proj_root α s lam) (fun _ _ => rfl) (standardDatum_restrict s)
      (H.restrict s) (Cover.proj_base α s lam) mu
  choose P hP using fun (s : Finset I) (ν : StageWeight (α := α) lam mu s) =>
    exists_coverPush hα s lam (Cover.base s) ν.1 (Cover.proj_base α s lam) ν.2
  have hcomp : ∀ s ν a, γ (P s ν a) = stageClass H lam mu s (e s ν a) := fun s ν a =>
    map_coverPush_eq H γ htf hγ (e s) (he₃ s) ν (P s ν) (hP s ν) a
  have htt : ∀ (t : Finset I) (p : LaurentPolynomial ℤ) (x : ClassHom (H.restrict t) lam mu),
      p ≠ 0 → p • x = 0 → x = 0 := fun t p x hp hx => by
    obtain ⟨S, a, rfl⟩ := he₁ t x
    rw [Finset.smul_sum] at hx
    simp only [← map_smul] at hx
    exact Finset.sum_eq_zero fun ν hν => by
      rw [AUdot.eq_zero_of_smul_eq_zero _ _ _ hp (he₂ t S _ hx ν hν), map_zero]
  have : ∀ s, (finiteColourFunctor H lam mu s).Additive := fun s =>
    colourFunctor_additive Subtype.val _ _ _ H (H.restrict s) lam mu
  have : ∀ {s t : Finset I} (hst : s ⊆ t), (colourTransition H lam mu hst).Additive :=
    fun {s t} hst => colourFunctor_additive (colourIncl hst) _ _ _ (H.restrict t) (H.restrict s) lam
      mu
  have hψ : ∀ s x, stageClass H lam mu s x = KTheory.SplitK0.map ((functorExtension₂ _ _).obj
      (finiteColourFunctor H lam mu s).mapMat_) x := fun s =>
    DFunLike.congr_fun (f := (stageClass H lam mu s).toAddMonoidHom)
      (KTheory.SplitK0.hom_ext fun A => by erw [KTheory.SplitK0.map_of])
  have hτ : ∀ {s t : Finset I} (hst : s ≤ t) x, stageTransition H lam mu hst x =
      KTheory.SplitK0.map ((functorExtension₂ _ _).obj (colourTransition H lam mu hst).mapMat_) x :=
    fun {s t} hst => DFunLike.congr_fun (f := (stageTransition H lam mu hst).toAddMonoidHom)
      (KTheory.SplitK0.hom_ext fun A => by erw [KTheory.SplitK0.map_of])
  have hex := (homExhausted_colourFunctor H lam mu).mapMat
  have hobj := KTheory.exists_karoubi hex
    (KTheory.eventually_exists_mat (eventually_exists_colourFunctor_obj H lam mu))
  have hcompT : ∀ {i j l : Finset I} (h₁ : i ≤ j) (h₂ : j ≤ l),
      Nonempty ((functorExtension₂ _ _).obj (colourTransition H lam mu h₁).mapMat_ ⋙
        (functorExtension₂ _ _).obj (colourTransition H lam mu h₂).mapMat_ ≅
          (functorExtension₂ _ _).obj (colourTransition H lam mu (h₁.trans h₂)).mapMat_) :=
    fun h₁ h₂ => (nonempty_colourTransition_comp H lam mu h₁ h₂).map fun i =>
      (Functor.mapKaroubiMatCompIso _ _).symm ≪≫ (functorExtension₂ _ _).mapIso
        (Functor.mapMatIso i)
  refine ⟨(injective_iff_map_eq_zero γ).2 fun a ha => ?_, fun x => ?_⟩
  · have hev : ∀ a : AUdot.Hom C α h lam mu, ∀ᶠ s in atTop,
        ∃ (S : Finset (StageWeight (α := α) lam mu s))
          (b : ∀ ν, StageHom (C := C) (h := h) lam mu s ν), a = ∑ ν ∈ S, P s ν (b ν) ∧
          ∀ (t : Finset I) (hst : s ≤ t), ∃ (S' : Finset (StageWeight (α := α) lam mu t))
            (b' : ∀ ν, StageHom (C := C) (h := h) lam mu t ν), a = ∑ ν ∈ S', P t ν (b' ν) ∧
            stageTransition H lam mu hst (∑ ν ∈ S, e s ν (b ν)) = ∑ ν ∈ S', e t ν (b' ν) := by
      intro a
      induction a using AUdot.induction_on with
      | zero =>
        exact Eventually.of_forall fun s => ⟨∅, 0, by simp, fun t hst => ⟨∅, 0, by simp⟩⟩
      | smul c a ih =>
        filter_upwards [ih] with s hs
        obtain ⟨S, b, hb, hs⟩ := hs
        refine ⟨S, fun ν => c • b ν, by simp [hb, Finset.smul_sum], fun t hst => ?_⟩
        obtain ⟨S', b', hb', hbb⟩ := hs t hst
        exact ⟨S', fun ν => c • b' ν, by simp [hb', Finset.smul_sum],
          by simp [← Finset.smul_sum, hbb]⟩
      | add a₁ a₂ ih₁ ih₂ =>
        filter_upwards [ih₁, ih₂] with s hs₁ hs₂
        obtain ⟨S, b, hb, hs₁⟩ := hs₁
        obtain ⟨T, c, hc, hs₂⟩ := hs₂
        refine ⟨S ∪ T, fun ν => (if ν ∈ S then b ν else 0) + (if ν ∈ T then c ν else 0),
          by rw [sum_union_add (fun ν => P s ν), ← hb, ← hc], fun t hst => ?_⟩
        obtain ⟨S', b', hb', hbb⟩ := hs₁ t hst
        obtain ⟨T', c', hc', hcc⟩ := hs₂ t hst
        refine ⟨S' ∪ T', fun ν => (if ν ∈ S' then b' ν else 0) + (if ν ∈ T' then c' ν else 0),
          by rw [sum_union_add (fun ν => P t ν), ← hb', ← hc'], ?_⟩
        rw [sum_union_add (fun ν => e s ν), sum_union_add (fun ν => e t ν), map_add, hbb, hcc]
      | divWord w hw =>
        filter_upwards [eventually_ge_atTop (w.map fun p => p.2.1).toFinset] with s hs
        obtain ⟨w', rfl⟩ := Cover.exists_map_eq s w fun p hp =>
          hs (List.mem_toFinset.2 (List.mem_map_of_mem hp))
        have hν : ∀ (r : Finset I) (v : List (ℤˣ × r × ℕ)), recolour Subtype.val v =
            recolour Subtype.val w' → Cover.proj α r lam
              (Cover.base r + Udot.wtDiv (Cover.root r) v) = mu := fun r v hv => by
          rw [map_add, Cover.proj_base, Cover.proj_wtDiv]
          exact (congrArg (fun v => lam + Udot.wtDiv α v) hv).trans hw
        let ν₀ : StageWeight (α := α) lam mu s := ⟨_, hν s w' rfl⟩
        refine ⟨{ν₀}, Pi.single ν₀ (AUdot.divWord (C.restrict s) (Cover.root s)
            (Cover.coroot α h s lam) w' (Cover.base s) _ rfl), ?_, fun t hst => ?_⟩
        · rw [Finset.sum_singleton, Pi.single_eq_same]
          exact (hP s ν₀ w' rfl hw).symm
        have hv : recolour Subtype.val (recolour (colourIncl hst) w') =
            recolour Subtype.val w' := by simp [recolour, Function.comp_def]
        let ν₁ : StageWeight (α := α) lam mu t := ⟨_, hν t _ hv⟩
        refine ⟨{ν₁}, Pi.single ν₁ (AUdot.divWord (C.restrict t) (Cover.root t)
            (Cover.coroot α h t lam) (recolour (colourIncl hst) w') (Cover.base t) _ rfl), ?_, ?_⟩
        · rw [Finset.sum_singleton, Pi.single_eq_same,
            hP t ν₁ _ rfl (by rw [hv]; exact hw)]
          simp only [hv]
        · rw [Finset.sum_singleton, Finset.sum_singleton, Pi.single_eq_same, Pi.single_eq_same]
          exact stageTransition_divWord H hst (e s) (he₃ s) (e t) (he₃ t) (htt t) w' ν₀ ν₁ rfl rfl
    obtain ⟨s, S, b, hab, hs⟩ := (hev a).exists
    have hy : stageClass H lam mu s (∑ ν ∈ S, e s ν (b ν)) = 0 := by
      rw [map_sum, ← ha, hab, map_sum]
      exact Finset.sum_congr rfl fun ν _ => (hcomp s ν (b ν)).symm
    rw [hψ] at hy
    obtain ⟨t, hst, ht⟩ := KTheory.exists_map_eq_zero_of_exhausted hex.karoubi hobj hcompT hy
    rw [← hτ] at ht
    obtain ⟨S', b', hab', hbb⟩ := hs t hst
    rw [hab']
    exact Finset.sum_eq_zero fun ν hν => by
      rw [he₂ t S' b' (hbb.symm.trans ht) ν hν, map_zero]
  · obtain ⟨s, y, hy⟩ := KTheory.exists_map_eq_of_exhausted (e := fun hst =>
      KTheory.karoubiIso (KTheory.matIso fun {i j} h => colourTransitionIso H lam mu h) hst) hobj x
    obtain ⟨S, b, rfl⟩ := he₁ s y
    refine ⟨∑ ν ∈ S, P s ν (b ν), ?_⟩
    rw [map_sum, ← hy, ← hψ, map_sum]
    exact Finset.sum_congr rfl fun ν _ => hcomp s ν (b ν)

end Stages

/-- A linear map that sends the words without higher exponents to their classes in `U` is
bijective from the integral form. -/
theorem bijective_of_divClass_eq (hα : ∀ i j, h i (α j) = C.cartan i j)
    [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)] (lam mu : X) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
    ∀ (γ : AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      ((SplitGrothendieck.mk (Shifted.mk
          (U.obj k α h (standardDatum k C) (fun _ _ => 1) lam)) :
        SplitGrothendieck (Shifted (U k α h (standardDatum k C) (fun _ _ => 1)))) ⟶
          SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (standardDatum k C) (fun _ _ => 1) mu)))),
      (∀ (p : LaurentPolynomial ℤ)
        (x : (SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (standardDatum k C) (fun _ _ => 1) lam)) :
          SplitGrothendieck (Shifted (U k α h (standardDatum k C) (fun _ _ => 1)))) ⟶
            SplitGrothendieck.mk (Shifted.mk
              (U.obj k α h (standardDatum k C) (fun _ _ => 1) mu))),
        p ≠ 0 → p • x = 0 → x = 0) →
      (∀ (w : List (ℤˣ × I × ℕ)), (∀ s ∈ w, s.2.2 ≤ 1) → ∀ hw : lam + Udot.wtDiv α w = mu,
        γ (AUdot.divWord C α h w lam mu hw) =
          U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
            w lam mu hw) →
      Function.Bijective γ := by
  let := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
  intro γ htf hγ
  let H := isGradedDatum_standardDatum (k := k) (C := C) (α := α) (h := h) hα
  let := H.grading
  obtain ⟨K, hK, hKe, hKs, hKobj⟩ := exists_shiftedHom_equivalence_U (c := fun _ _ => 1) H
    (fun i j => standardDatum_swap k C j i) (fun _ _ hij => isUnit_coeff_standardDatum k C hij)
    lam mu
  let κ : ClassHom H lam mu ≃ₗ[LaurentPolynomial ℤ] _ :=
    LinearEquiv.ofBijective (SplitGrothendieck.classMap hKs)
      (SplitGrothendieck.classMap_bijective hKs)
  have hbij : Function.Bijective (κ.symm.toLinearMap.comp γ) := by
    refine bijective_of_wordClass H hα _ (fun p x hp hx => κ.injective ?_) fun w hw1 hw => ?_
    · rw [map_zero]
      exact htf p _ hp (by rw [← map_smul, hx, map_zero])
    · show κ.symm (γ _) = _
      rw [LinearEquiv.symm_apply_eq, hγ w hw1 hw,
        U.divClass_eq_classOf k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
          Fact.out w hw1]
      exact (congrArg SplitGrothendieck.classOf
        (hKobj (plainWord w) ((wordAct_plainWord α w lam).trans hw) 0).symm).trans
          (SplitGrothendieck.classMap_classOf hKs _).symm
  exact (EquivLike.comp_bijective γ κ.symm).1 hbij

end KacMoody

end

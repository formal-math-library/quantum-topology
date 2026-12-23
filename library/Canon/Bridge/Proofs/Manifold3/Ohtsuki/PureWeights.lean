import Canon.Bridge.Proofs.Manifold3.Ohtsuki.BracketDoubling
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.InsertionFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitWeight
import Mathlib.Algebra.Algebra.Operations

/-!
# Weights of pure braids with marked strands

The weight filtration of the group algebra of the pure braids by products of `x - 1` with `x` a
product of commutators, its generation by products of brackets of bands, and the alternating class
of an element over forgotten strands.

## Main definitions

* `Canon.BraidGroup.pureWeight`: the weight filtration.
* `Canon.BraidGroup.markedClass`: the alternating sum over the marked strands, after a base braid.

## Main results

* `Canon.BraidGroup.pureWeight_le_span_bracketProducts`.
* `Canon.BraidGroup.markedClass_mem_yGraphFiltration`.
-/

noncomputable section

open MonoidAlgebra Canon.OhtsukiBrunnian
open scoped commutatorElement

namespace Canon.BraidGroup

variable {m n r s w : ℕ}

/-- The span of the products of `x - 1` with weights at least one and sum at least `w`. -/
def pureWeight (n w : ℕ) : Submodule ℚ (MonoidAlgebra ℚ (pureBraidGroup n)) :=
  weightSubmodule ℚ (fun r => Subgroup.lowerCentralSeries ⊤ (max r 1)) w

/-- The weight filtration decreases. -/
theorem pureWeight_antitone (n : ℕ) : Antitone (pureWeight n) := fun _ _ hab =>
  Submodule.span_mono fun _ ⟨l, hl, hw, h⟩ => ⟨l, hl, hab.trans hw, h⟩

/-- For `x` in the `r`-th term of the lower central series, `x - 1` has weight `r`. -/
theorem of_sub_one_mem_pureWeight {x : pureBraidGroup n} (hr : 1 ≤ r)
    (hx : x ∈ Subgroup.lowerCentralSeries ⊤ r) : of ℚ _ x - 1 ∈ pureWeight n r :=
  Submodule.subset_span ⟨[(r, x)], fun p hp => by
    rw [List.mem_singleton.1 hp]; simpa [hr] using hx, by simp, by simp [augmentationProd]⟩

/-- The element `1` has weight `0`. -/
theorem one_mem_pureWeight (n : ℕ) :
    (1 : MonoidAlgebra ℚ (pureBraidGroup n)) ∈ pureWeight n 0 :=
  Submodule.subset_span ⟨[], by simp, Nat.zero_le _, by simp [augmentationProd]⟩

/-- A pure braid in the term `1` of the lower central series has weight `0` as a group element.
-/
theorem of_mem_pureWeight {x : pureBraidGroup n} (hx : x ∈ Subgroup.lowerCentralSeries ⊤ 1) :
    of ℚ _ x ∈ pureWeight n 0 := by
  have := add_mem (pureWeight_antitone n (Nat.zero_le 1) (of_sub_one_mem_pureWeight le_rfl hx))
    (one_mem_pureWeight n)
  rwa [sub_add_cancel] at this

/-- Weights add under multiplication. -/
theorem mul_mem_pureWeight {a b : MonoidAlgebra ℚ (pureBraidGroup n)} (ha : a ∈ pureWeight n r)
    (hb : b ∈ pureWeight n s) : a * b ∈ pureWeight n (r + s) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, hw, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨l', hl', hw', rfl⟩ := hb
      rw [← augmentationProd_append, ← List.map_append]
      exact augmentationProd_mem _ (fun p hp => (List.mem_append.1 hp).elim (hl p) (hl' p))
        (by simp; omega)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- Homomorphisms of pure braid groups keep the weights. -/
theorem mapDomain_mem_pureWeight (f : pureBraidGroup n →* pureBraidGroup m)
    {a : MonoidAlgebra ℚ (pureBraidGroup n)} (ha : a ∈ pureWeight n w) :
    mapDomainAlgHom ℚ ℚ f a ∈ pureWeight m w := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, hw, rfl⟩ := ha
    refine Submodule.subset_span ⟨l.map fun p => (p.1, f p.2), fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact map_mem_series f (hl q hq)
    · simpa [List.map_map, Function.comp_def] using hw
    · rw [augmentationProd, augmentationProd, map_list_prod, List.map_map, List.map_map,
        List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun q _ => by
        simp only [Function.comp_apply, map_sub, map_one, mapDomainAlgHom_of])
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Products are congruent when their factors are. -/
theorem mul_sub_mul_mem_pureWeight {a a' b b' : MonoidAlgebra ℚ (pureBraidGroup n)}
    (ha : a ∈ pureWeight n r) (hb' : b' ∈ pureWeight n s) (haa : a' - a ∈ pureWeight n (r + 1))
    (hbb : b' - b ∈ pureWeight n (s + 1)) : a' * b' - a * b ∈ pureWeight n (r + s + 1) := by
  rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by noncomm_ring]
  have h₁ := mul_mem_pureWeight haa hb'
  have h₂ := mul_mem_pureWeight ha hbb
  rw [show r + 1 + s = r + s + 1 by omega] at h₁
  rw [← add_assoc] at h₂
  exact add_mem h₁ h₂

/-- Congruent factors `x - 1`. -/
theorem of_sub_of_mem_pureWeight {x y : pureBraidGroup n}
    (hx : x ∈ Subgroup.lowerCentralSeries ⊤ 1)
    (h : y * x⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (r + 1)) :
    (of ℚ _ y - 1) - (of ℚ _ x - 1) ∈ pureWeight n (r + 1) := by
  rw [show (of ℚ _ y - 1) - (of ℚ _ x - 1) = (of ℚ _ (y * x⁻¹) - 1) * of ℚ _ x by
    rw [sub_mul, one_mul, ← map_mul, inv_mul_cancel_right, sub_sub_sub_cancel_right]]
  exact mul_mem_pureWeight (r := r + 1) (s := 0)
    (of_sub_one_mem_pureWeight (Nat.le_add_left 1 r) h) (of_mem_pureWeight hx)

/-- A weight, the positions used and a pure braid. -/
abbrev BracketEntry (n : ℕ) : Type := ℕ × Finset (Fin n) × pureBraidGroup n

/-- A bracket of bands in which no two bands have the same positions. -/
def IsBracketEntry (e : BracketEntry n) : Prop :=
  1 ≤ e.1 ∧ IsBandBracket e.1 e.2.1 e.2.2 ∧ (3 ≤ e.2.1.card ∨ 2 ≤ e.1)

/-- A bracket of bands lies in the term of the lower central series given by its weight. -/
theorem IsBracketEntry.mem_series {e : BracketEntry n} (h : IsBracketEntry e) :
    e.2.2 ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup n)) e.1 :=
  IsBracket.mem_series h.2.1

/-- The product of `x - 1` along a list of entries. -/
def entryProd (l : List (BracketEntry n)) : MonoidAlgebra ℚ (pureBraidGroup n) :=
  augmentationProd ℚ (l.map fun e => e.2.2)

/-- The products of brackets of bands of total weight `w`. -/
def bracketProducts (n w : ℕ) : Set (MonoidAlgebra ℚ (pureBraidGroup n)) :=
  {a | ∃ l : List (BracketEntry n), (∀ e ∈ l, IsBracketEntry e) ∧ (l.map Prod.fst).sum = w ∧
    entryProd l = a}

/-- A product of brackets has the sum of their weights. -/
theorem entryProd_mem_pureWeight (l : List (BracketEntry n)) (hl : ∀ e ∈ l, IsBracketEntry e) :
    entryProd l ∈ pureWeight n (l.map Prod.fst).sum := by
  induction l with
  | nil => simpa [entryProd, augmentationProd] using one_mem_pureWeight n
  | cons e l ih =>
    rw [List.forall_mem_cons] at hl
    rw [entryProd, List.map_cons, List.map_cons, augmentationProd_cons, List.sum_cons]
    exact mul_mem_pureWeight (of_sub_one_mem_pureWeight hl.1.1 hl.1.mem_series) (ih hl.2)

/-- The products of brackets of total weight `w` have weight `w`. -/
theorem span_bracketProducts_le (n w : ℕ) :
    Submodule.span ℚ (bracketProducts n w) ≤ pureWeight n w :=
  Submodule.span_le.2 fun _ ⟨l, hl, hw, h⟩ => h ▸ hw ▸ entryProd_mem_pureWeight l hl

/-- Equal unordered pairs agree in the same or in the opposite order. -/
theorem pair_eq_pair_cases {a b c d : Fin n} (h : ({a, b} : Finset (Fin n)) = {c, d}) :
    a = c ∧ b = d ∨ a = d ∧ b = c :=
  Set.pair_eq_pair_iff.1 (by simpa using congrArg (fun S : Finset (Fin n) => (S : Set (Fin n))) h)

/-- For `x` in the span of brackets of weight `r`, `x - 1` lies in every subspace that holds the
brackets of weight `r`, the deeper elements and the products of two of weight `r`. -/
theorem bracketSpan_sub_one_mem (hr : 1 ≤ r)
    {V : Submodule ℚ (MonoidAlgebra ℚ (pureBraidGroup n))}
    (hV : ∀ e : BracketEntry n, IsBracketEntry e → e.1 = r → of ℚ _ e.2.2 - 1 ∈ V)
    (hser : ∀ y ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup n)) (r + 1),
      of ℚ _ y - 1 ∈ V)
    (hprod : ∀ a ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup n)) r,
      ∀ b ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup n)) r,
        (of ℚ _ a - 1) * (of ℚ _ b - 1) ∈ V)
    {x : pureBraidGroup n} (hx : x ∈ bracketSpan bandValue bandSupport r ∅) :
    of ℚ _ x - 1 ∈ V := by
  have hmul : ∀ a b : pureBraidGroup n, a ∈ Subgroup.lowerCentralSeries ⊤ r →
      b ∈ Subgroup.lowerCentralSeries ⊤ r → of ℚ _ a - 1 ∈ V → of ℚ _ b - 1 ∈ V →
      of ℚ _ (a * b) - 1 ∈ V := fun a b ha hb hA hB => by
    rw [show of ℚ _ (a * b) - 1 = (of ℚ _ a - 1) + (of ℚ _ b - 1) +
      (of ℚ _ a - 1) * (of ℚ _ b - 1) by rw [map_mul]; noncomm_ring]
    exact add_mem (add_mem hA hB) (hprod a ha b hb)
  let U : Subgroup (pureBraidGroup n) :=
    { carrier := {x | x ∈ Subgroup.lowerCentralSeries ⊤ r ∧ of ℚ _ x - 1 ∈ V}
      one_mem' := ⟨one_mem _, by rw [map_one, sub_self]; exact zero_mem _⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, hmul a b ha.1 hb.1 ha.2 hb.2⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have h : of ℚ _ a⁻¹ - 1 = -(of ℚ _ a - 1) - (of ℚ _ a - 1) * (of ℚ _ a⁻¹ - 1) := by
          rw [sub_mul, mul_sub, mul_sub, ← map_mul, mul_inv_cancel, map_one]
          noncomm_ring
        rw [h]
        exact sub_mem (neg_mem ha.2) (hprod a ha.1 a⁻¹ (inv_mem ha.1))⟩ }
  have hdeep : ∀ y ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup n)) (r + 1),
      y ∈ U := fun y hy => ⟨Subgroup.lowerCentralSeries_antitone _ r.le_succ hy, hser y hy⟩
  refine ((sup_le ((Subgroup.closure_le U).2 ?_) hdeep :
    bracketSpan bandValue bandSupport r ∅ ≤ U) hx).2
  rintro y ⟨F, hy, -⟩
  by_cases hF : 3 ≤ F.card ∨ 2 ≤ r
  · exact ⟨IsBracket.mem_series hy, hV (r, F, y) ⟨hr, hy, hF⟩ rfl⟩
  -- two bands at the same positions commute one term deeper
  obtain rfl : r = 1 := by omega
  refine hdeep y ?_
  cases hy with
  | @comm p _ G z hz hp =>
    cases hz with
    | of q =>
      have hi := Finset.card_union_add_card_inter (bandSupport p) (bandSupport q)
      have hsub : ({q.1.1, q.1.2.1} : Finset (Fin n)) = {p.1.1, p.1.2.1} := by
        show bandSupport q = bandSupport p
        have h1 := card_bandSupport p
        have h2 := card_bandSupport q
        have h3 : (bandSupport p ∩ bandSupport q).card = 2 := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := bandSupport p)
            (s₂ := bandSupport q))
          omega
        rw [← Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := bandSupport p)
          (s₂ := bandSupport q)) (by omega),
          Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := bandSupport p)
          (s₂ := bandSupport q)) (by omega)]
      have hband : IsBand p.1.1 p.1.2.1 (bandValue q) := by
        rcases pair_eq_pair_cases hsub with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact e₁ ▸ e₂ ▸ q.2
        · exact e₁ ▸ e₂ ▸ q.2.symm
      have := commutatorElement_congr_lowerCentralSeries (Subgroup.mem_top (bandValue p))
        (Subgroup.mem_top (bandValue p)) (i := 0) (j := 0) (a' := bandValue p) (b' := bandValue q)
        (by rw [mul_inv_cancel]; exact one_mem _) (band_mul_inv_mem p.2 hband)
      simpa using this

/-- Modulo higher weight the weight filtration is spanned by products of brackets of bands. -/
theorem pureWeight_le_span_bracketProducts (n w : ℕ) :
    pureWeight n w ≤ Submodule.span ℚ (bracketProducts n w) ⊔ pureWeight n (w + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, hw, rfl⟩
  have key : ∀ l : List (ℕ × pureBraidGroup n),
      (∀ p ∈ l, 1 ≤ p.1 ∧ p.2 ∈ Subgroup.lowerCentralSeries ⊤ p.1) →
      augmentationProd ℚ (l.map Prod.snd) ∈
        Submodule.span ℚ (bracketProducts n (l.map Prod.fst).sum) ⊔
          pureWeight n ((l.map Prod.fst).sum + 1) := by
    intro l hl
    induction l with
    | nil =>
      exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨[], by simp, by simp, by simp [entryProd, augmentationProd]⟩)
    | cons p l ih =>
      rw [List.forall_mem_cons] at hl
      simp only [List.map_cons, List.sum_cons, augmentationProd_cons]
      obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 (bracketSpan_sub_one_mem hl.1.1
        (V := Submodule.span ℚ (bracketProducts n p.1) ⊔ pureWeight n (p.1 + 1))
        (fun e he hr => Submodule.mem_sup_left (Submodule.subset_span
          ⟨[e], by simpa using he, by simpa using hr, by simp [entryProd, augmentationProd]⟩))
        (fun y hy => Submodule.mem_sup_right (of_sub_one_mem_pureWeight (by omega) hy))
        (fun a ha b hb => Submodule.mem_sup_right (pureWeight_antitone n (by omega)
          (mul_mem_pureWeight (of_sub_one_mem_pureWeight hl.1.1 ha)
            (of_sub_one_mem_pureWeight hl.1.1 hb))))
        (series_le_bracketSpan closure_range_bandValue commutator_bandValue_mem p.1 hl.1.2))
      obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 (ih hl.2)
      rw [← e, ← e', add_mul, mul_add]
      refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
        (Submodule.mem_sup_right ?_)
      · refine Submodule.span_le.2 ?_ (Submodule.span_mul_span (R := ℚ) (S := bracketProducts n _)
          (T := bracketProducts n _) ▸ Submodule.mul_mem_mul ha hb)
        rintro _ ⟨_, ⟨l₁, h₁, w₁, rfl⟩, _, ⟨l₂, h₂, w₂, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨l₁ ++ l₂, fun e he =>
            (List.mem_append.1 he).elim (h₁ e) (h₂ e),
          by simp [w₁, w₂], by simp [entryProd, augmentationProd_append]⟩
      · rw [add_assoc]
        exact mul_mem_pureWeight (span_bracketProducts_le n _ ha) hb'
      · refine pureWeight_antitone n ?_ (mul_mem_pureWeight ha' (b := b + b') (s :=
          (l.map Prod.fst).sum) (add_mem (span_bracketProducts_le n _ hb)
            (pureWeight_antitone n (Nat.le_succ _) hb')))
        omega
  have h := key (l.map fun p => (max p.1 1, p.2)) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨le_max_right _ _, hl q hq⟩
  simp only [List.map_map, Function.comp_def] at h
  have hsum : w ≤ (l.map fun p => max p.1 1).sum :=
    hw.trans (List.sum_le_sum fun p _ => le_max_left _ _)
  rcases hsum.eq_or_lt with e | hlt
  · rw [e]; exact h
  · refine Submodule.mem_sup_right ?_
    exact sup_le ((span_bracketProducts_le n _).trans (pureWeight_antitone n hlt))
      (pureWeight_antitone n (by omega)) h

/-- The alternating class over the forgotten subsets of the marked strands, after the base. -/
def markedClass (φ : Fin n → ℤ) (K : BraidGroup n) (S : Finset (Fin n)) :
    MonoidAlgebra ℚ (pureBraidGroup n) →ₗ[ℚ] HomologySphereClass →₀ ℚ :=
  ∑ U ∈ S.powerset, (-1 : ℚ) ^ U.card • (classMap n φ ∘ₗ LinearMap.mulLeft ℚ (of ℚ _ K) ∘ₗ
    (mapDomainAlgHom ℚ ℚ ((pureBraidGroup n).subtype.comp (forgetStrands U))).toLinearMap)

/-- The alternating class of an element as a signed sum over the forgotten subsets. -/
theorem markedClass_apply (φ : Fin n → ℤ) (K : BraidGroup n) (S : Finset (Fin n))
    (x : MonoidAlgebra ℚ (pureBraidGroup n)) :
    markedClass φ K S x = ∑ U ∈ S.powerset, (-1 : ℚ) ^ U.card • classMap n φ (of ℚ _ K *
      mapDomainAlgHom ℚ ℚ ((pureBraidGroup n).subtype.comp (forgetStrands U)) x) := by
  simp [markedClass]

/-- The alternating class of a pure braid is the signed sum of the classes of its closures after
forgetting. -/
theorem markedClass_of (φ : Fin n → ℤ) (K : BraidGroup n) (S : Finset (Fin n))
    (g : pureBraidGroup n) :
    markedClass φ K S (of ℚ _ g) = ∑ U ∈ S.powerset,
      (-1 : ℚ) ^ U.card • closureClass (K * (forgetStrands U g : BraidGroup n)) φ := by
  rw [markedClass_apply]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [mapDomainAlgHom_of, ← map_mul, classMap_of]
  rfl

/-- Marking one more strand subtracts the class with that strand forgotten. -/
theorem markedClass_insert (φ : Fin n → ℤ) (K : BraidGroup n) {p : Fin n} {S : Finset (Fin n)}
    (hp : p ∉ S) (x : MonoidAlgebra ℚ (pureBraidGroup n)) :
    markedClass φ K (insert p S) x = markedClass φ K S x -
      markedClass φ K S (mapDomainAlgHom ℚ ℚ (forgetStrand p) x) := by
  refine LinearMap.congr_fun (g := markedClass φ K S -
    markedClass φ K S ∘ₗ (mapDomainAlgHom ℚ ℚ (forgetStrand p)).toLinearMap) ?_ x
  refine LinearMap.ext fun x => ?_
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      mapDomainAlgHom_of, markedClass_of]
    have h := congrArg (fun y => classMap n φ (of ℚ _ K * y)) (forgetSum_insert hp g)
    simp only [forgetSum, Finset.mul_sum, mul_sub, map_sub, map_sum, mul_smul_comm, map_smul,
      ← map_mul, classMap_of] at h
    exact h
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]

/-- Forgetting a strand twice is forgetting it once. -/
theorem forgetStrand_self (p : Fin n) :
    (forgetStrand p).comp (forgetStrand p) = forgetStrand p := by
  refine pureBraidGroup_hom_ext fun l k => ?_
  simp only [MonoidHom.comp_apply, forgetStrand_standardBand]
  split_ifs <;> simp_all [forgetStrand_standardBand]

/-- A marked strand already forgotten gives zero. -/
theorem markedClass_forget (φ : Fin n → ℤ) (K : BraidGroup n) {p : Fin n} {S : Finset (Fin n)}
    (hp : p ∈ S) (x : MonoidAlgebra ℚ (pureBraidGroup n)) :
    markedClass φ K S (mapDomainAlgHom ℚ ℚ (forgetStrand p) x) = 0 := by
  rw [← Finset.insert_erase hp, markedClass_insert φ K (Finset.notMem_erase p S), sub_eq_zero,
    ← AlgHom.comp_apply, ← mapDomainAlgHom_comp, forgetStrand_self]

/-- A mark at a strand that kills the element is no mark. -/
theorem markedClass_insert_of_forget_eq_zero (φ : Fin n → ℤ) (K : BraidGroup n) {p : Fin n}
    {S : Finset (Fin n)} (hp : p ∉ S) {x : MonoidAlgebra ℚ (pureBraidGroup n)}
    (hx : mapDomainAlgHom ℚ ℚ (forgetStrand p) x = 0) :
    markedClass φ K (insert p S) x = markedClass φ K S x := by
  rw [markedClass_insert φ K hp, hx, map_zero, sub_zero]

/-- Elements of weight `w` give classes in the step `w` of the Y-graph filtration. -/
theorem markedClass_mem_yGraphFiltration (φ : Fin n → ℤ) (K : BraidGroup n) (S : Finset (Fin n))
    {x : MonoidAlgebra ℚ (pureBraidGroup n)} (hx : x ∈ pureWeight n w) :
    markedClass φ K S x ∈ yGraphFiltration ℚ w := by
  rw [markedClass_apply]
  refine Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _ ?_
  refine respectsWeight YGraphModel.insertionBrackets_subset_yGraphFiltration n φ K w _ ?_
  rw [mapDomainAlgHom_comp, AlgHom.comp_apply]
  have hy := mapDomain_mem_pureWeight (forgetStrands U) hx
  generalize mapDomainAlgHom ℚ ℚ (forgetStrands U) x = y at hy ⊢
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, hw, rfl⟩ := ha
    refine Submodule.subset_span
      ⟨l.map fun p => (p.1, (p.2 : BraidGroup n)), fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact pureSeries_antitone n (le_max_left q.1 1) (coe_mem_pureSeries (hl q hq))
    · simpa [List.map_map, Function.comp_def] using hw
    · rw [augmentationProd, augmentationProd, map_list_prod, List.map_map, List.map_map,
        List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun q _ => by
        simp only [Function.comp_apply, map_sub, map_one, mapDomainAlgHom_of]
        rfl)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Forgetting a strand of a band. -/
theorem forgetStrand_band {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g) (i : Fin n) :
    (i = a ∨ i = b → forgetStrand i g = 1) ∧ (i ≠ a → i ≠ b →
      forgetStrand i g * g⁻¹ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup n)) 1) :=
          by
  wlog hab : a < b generalizing a b
  · obtain ⟨h₁, h₂⟩ := this h.symm (lt_of_le_of_ne (le_of_not_gt hab) h.ne.symm)
    exact ⟨fun hi => h₁ hi.symm, fun ha hb => h₂ hb ha⟩
  obtain ⟨p, rfl⟩ := (isBand_standardBand b ⟨a, hab⟩).exists_conj h
  refine ⟨fun hi => ?_, fun ha hb => ?_⟩
  · rw [map_mul, map_mul, map_inv, forgetStrand_standardBand,
      if_pos (by simpa [Fin.ext_iff, or_comm] using hi)]
    group
  · rw [map_mul, map_mul, map_inv, forgetStrand_standardBand,
      if_neg (by simp [Fin.ext_iff] at ha hb ⊢; omega),
      show ∀ u v x : pureBraidGroup n, u * x * u⁻¹ * (v * x * v⁻¹)⁻¹ = ⁅u, x⁆ * ⁅v, x⁆⁻¹ from
        fun u v x => by simp only [commutatorElement_def]; group]
    exact mul_mem
      (commutator_mem_lowerCentralSeries (Subgroup.mem_top _) (Subgroup.mem_top _)
        (i := 0) (j := 0) le_rfl)
      (inv_mem (commutator_mem_lowerCentralSeries (Subgroup.mem_top _) (Subgroup.mem_top _)
        (i := 0) (j := 0) le_rfl))

/-- Forgetting a strand that a bracket does not use. -/
theorem forgetStrand_bracket_mul_inv_mem {F : Finset (Fin n)} {x : pureBraidGroup n}
    (h : IsBandBracket r F x) {i : Fin n} (hi : i ∉ F) :
    forgetStrand i x * x⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (r + 1) := by
  refine IsBracket.map_mul_inv_mem (fun p hp => ?_) h hi
  simp only [bandSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  exact (forgetStrand_band p.2 i).2 hp.1 hp.2

/-- Forgetting a strand that a bracket uses. -/
theorem forgetStrand_bracket_mem {F : Finset (Fin n)} {x : pureBraidGroup n}
    (h : IsBandBracket r F x) {i : Fin n} (hi : i ∈ F) :
    forgetStrand i x ∈ Subgroup.lowerCentralSeries ⊤ (r + 1) := by
  refine IsBracket.map_mem (fun p hp => ?_) h hi
  simp only [bandSupport, Finset.mem_insert, Finset.mem_singleton] at hp
  show forgetStrand i p.1.2.2 ∈ _
  rw [(forgetStrand_band p.2 i).1 hp]
  exact one_mem _

end Canon.BraidGroup

end

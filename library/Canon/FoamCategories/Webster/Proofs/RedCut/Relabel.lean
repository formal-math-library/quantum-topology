/-
The diagrams of fewer colours as those of all colours in the weights of these colours.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Strands
import Canon.FoamCategories.Webster.Proofs.RedKLR.Order

/-!
# Forgetting the colours outside an injective map

For an injective map of colours that keeps the polynomials, reading off the weights in its range
maps the diagrams of all colours onto those of the smaller set. It carries the cut ideal onto the
cut ideal and is one to one on the corner of lists with letters in the range.

## Main definitions

* `FloerLinks.Webster.RedCut.rangeMap`: the map.

## Main statements

* `FloerLinks.Webster.RedCut.rangeMap_addLast`: it commutes with adding a strand in the range.
* `FloerLinks.Webster.RedCut.mem_cutIdeal_of_rangeMap`: it reflects the cut ideal on corners.
-/

noncomputable section

universe u v w

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster.RedCut

attribute [local instance high] instBEqOfDecidableEq

/-- An injective map keeps the first place of a letter. -/
theorem idxOf_map_of_injective {α β : Type*} (f : α → β) (hf : Function.Injective f) (a : α) :
    ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    rcases eq_or_ne b a with rfl | h
    · simp
    · simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ (hf.ne h),
        idxOf_map_of_injective f hf a l]

variable {I : Type u} {J : Type w} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {D' : Canon.CartanDatum J} {P : Canon.KLRParameters D k} {P' : Canon.KLRParameters D' k}
  {e : J ↪ I} (hQ : ∀ a b, P'.Q a b = P.Q (e a) (e b)) {n : ℕ}

/-- The weight of all colours of a weight of the smaller set. -/
def rangeWeight (e : J ↪ I) (ν : SizeWeight J n) : SizeWeight I n :=
  ⟨ν.1.mapDomain e, (size_eq_of_mapDomain_eq e rfl).symm.trans ν.2⟩

theorem mapDomain_rangeWeight (e : J ↪ I) (ν : SizeWeight J n) :
    ν.1.mapDomain e = (rangeWeight e ν).1 :=
  rfl

theorem rangeWeight_injective : Function.Injective (rangeWeight (n := n) e) := fun _ _ h =>
  Subtype.ext (Finsupp.mapDomain_injective e.injective (congrArg Subtype.val h))

/-- The diagrams of one weight of the smaller set among all colours. -/
def weightEquiv (ν : SizeWeight J n) :
    KLRAlgebra P' ν.1 ≃ₐ[k] KLRAlgebra P (rangeWeight e ν).1 :=
  (RedKLR.valueEquiv (P' := P.comap e) hQ ν.1).trans (relabel P e (mapDomain_rangeWeight e ν))

theorem weightEquiv_e (ν : SizeWeight J n) (s : Seq ν.1) :
    weightEquiv hQ ν (Canon.KLR.e P' s) =
      Canon.KLR.e P (seqEquiv e (mapDomain_rangeWeight e ν) s) := by
  rw [weightEquiv, AlgEquiv.trans_apply]
  exact (congrArg (relabel P e _) (RedKLR.valueEquiv_mk _ (.e s))).trans (relabel_e _ _ _ s)

theorem weightEquiv_x (ν : SizeWeight J n) (a : ℕ) :
    weightEquiv hQ ν (x P' ν.1 a) = x P (rangeWeight e ν).1 a := by
  rw [weightEquiv, AlgEquiv.trans_apply]
  exact (congrArg (relabel P e _) (RedKLR.valueEquiv_mk _ (.x a))).trans (relabel_x _ _ _ a)

theorem weightEquiv_tau (ν : SizeWeight J n) (a : ℕ) :
    weightEquiv hQ ν (tau P' ν.1 a) = tau P (rangeWeight e ν).1 a := by
  rw [weightEquiv, AlgEquiv.trans_apply]
  exact (congrArg (relabel P e _) (RedKLR.valueEquiv_mk _ (.tau a))).trans (relabel_tau _ _ _ a)

variable (n) in
/-- The weights in the range, read over the smaller set. -/
def rangeMap : SizeAlgebra P n →ₐ[k] SizeAlgebra P' n :=
  AlgHom.pi fun ν => (weightEquiv hQ ν).symm.toAlgHom.comp
    (Pi.evalAlgHom k (fun μ : SizeWeight I n => KLRAlgebra P μ.1) (rangeWeight e ν))

theorem weightEquiv_rangeMap (r : SizeAlgebra P n) (ν : SizeWeight J n) :
    weightEquiv hQ ν (rangeMap hQ n r ν) = r (rangeWeight e ν) :=
  AlgEquiv.apply_symm_apply _ _

theorem rangeMap_surjective : Function.Surjective (rangeMap hQ n) := fun r => by
  refine ⟨fun μ => if h : ∃ ν, rangeWeight e ν = μ then
      h.choose_spec ▸ weightEquiv hQ _ (r h.choose)
      else 0, funext fun ν => (weightEquiv hQ ν).injective ?_⟩
  rw [weightEquiv_rangeMap]
  have h : ∃ ν', rangeWeight e ν' = rangeWeight e ν := ⟨ν, rfl⟩
  rw [dif_pos h]
  have key : ∀ ν' (he : rangeWeight e ν' = rangeWeight e ν),
      he ▸ weightEquiv hQ ν' (r ν') = weightEquiv hQ ν (r ν) := fun ν' he => by
    obtain rfl := rangeWeight_injective he
    rfl
  exact key _ _

theorem rangeMap_X (a : ℕ) : rangeMap hQ n (X P a) = X P' a :=
  funext fun ν => (weightEquiv hQ ν).injective (by
    rw [weightEquiv_rangeMap, X, X, weightEquiv_x])

theorem rangeMap_T (a : ℕ) : rangeMap hQ n (T P a) = T P' a :=
  funext fun ν => (weightEquiv hQ ν).injective (by
    rw [weightEquiv_rangeMap, T, T, weightEquiv_tau])

theorem rangeMap_cornerIdem (O : Set (List I)) :
    rangeMap hQ n (cornerIdem P n O) = cornerIdem P' n {l | l.map e ∈ O} :=
  funext fun ν => (weightEquiv hQ ν).injective (by
    rw [weightEquiv_rangeMap, cornerIdem, cornerIdem, map_sum,
      ← (seqEquiv e (mapDomain_rangeWeight e ν)).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [apply_ite (weightEquiv hQ ν), map_zero, weightEquiv_e, seqEquiv_val]
    rfl)

theorem rangeMap_E (l : List I) :
    rangeMap hQ n (E P l) = cornerIdem P' n {l' | l'.map e = l} := by
  have h : E (n := n) P l = cornerIdem P n {l} := ext_e fun ν s => by
    rw [cornerIdem_mul_e]
    by_cases hs : s.1 = l
    · subst hs
      rw [E_apply, e_mul_self, if_pos (Set.mem_singleton _)]
    · rw [if_neg (show s.1 ∉ ({l} : Set (List I)) from hs)]
      by_cases hm : (l : Multiset I) = Finsupp.toMultiset ν.1
      · rw [show E (n := n) P l ν = Canon.KLR.e P ⟨l, hm⟩ from dif_pos hm,
          e_mul_of_ne P fun h => hs (congrArg Seq.val h).symm]
      · rw [E_apply_of_ne _ hm, zero_mul]
  rw [h, rangeMap_cornerIdem]
  rfl

theorem rangeMap_colour (a : ℕ) (i : I) :
    rangeMap hQ n (colour P a i) = cornerIdem P' n {l | (l.map e)[a]? = some i} := by
  rw [colour_eq_cornerIdem, rangeMap_cornerIdem]
  rfl

theorem rangeMap_colour_apply (a : ℕ) (j : J) :
    rangeMap hQ n (colour P a (e j)) = colour P' a j := by
  rw [rangeMap_colour, colour_eq_cornerIdem]
  congr 1
  ext l
  simp [List.getElem?_map, Option.map_eq_some_iff, e.injective.eq_iff]

theorem rangeMap_colour_of_notMem (a : ℕ) {i : I} (hi : i ∉ Set.range e) :
    rangeMap hQ n (colour P a i) = 0 := by
  rw [rangeMap_colour]
  refine funext fun ν => Finset.sum_eq_zero fun s _ => if_neg ?_
  simp only [Set.mem_ofPred_eq, List.getElem?_map, Option.map_eq_some_iff, not_exists, not_and]
  exact fun j _ hj => hi ⟨j, hj⟩

theorem rangeMap_redDots_apply (j : J) :
    rangeMap hQ n (redDots P n (e j)) = redDots P' n j :=
  funext fun ν => (weightEquiv hQ ν).injective (by
    rw [weightEquiv_rangeMap, redDots, redDots, map_sum,
      ← (seqEquiv e (mapDomain_rangeWeight e ν)).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, weightEquiv_x, weightEquiv_e, seqEquiv_val,
      idxOf_map_of_injective e e.injective])

theorem rangeMap_redDots_of_notMem {i : I} (hi : i ∉ Set.range e) :
    rangeMap hQ n (redDots P n i) = 0 :=
  funext fun ν => (weightEquiv hQ ν).injective (by
    rw [weightEquiv_rangeMap, Pi.zero_apply, map_zero, redDots,
      ← (seqEquiv e (mapDomain_rangeWeight e ν)).sum_comp]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hnot : i ∉ s.1.map e := fun h => by
      obtain ⟨j, -, hj⟩ := List.mem_map.1 h
      exact hi ⟨j, hj⟩
    rw [seqEquiv_val, List.idxOf_eq_length hnot, List.length_map, s.length_eq, x_out, zero_mul]
    rw [ν.2, (rangeWeight e ν).2])

variable [Fintype I] [Fintype J]

/-- Adding a strand in the range commutes with the map. -/
theorem rangeMap_addLast (j : J) (r : SizeAlgebra P n) :
    rangeMap hQ (n + 1) (addLast P n (e j) r) = addLast P' n j (rangeMap hQ n r) := by
  rw [addLast_apply, addLast_apply, map_mul, rangeMap_colour_apply]
  induction r using SizeAlgebra.induction with
  | algebraMap c => simp
  | E l =>
    rw [addStrand_E, rangeMap_E, addStrand_cornerIdem, colour_eq_cornerIdem,
      cornerIdem_mul_cornerIdem]
    split_ifs with hl
    · rw [map_sum, Finset.sum_mul]
      have hsum : ∀ i : I, rangeMap hQ (n + 1) (E P (l ++ [i])) *
          cornerIdem P' (n + 1) {L | L[n]? = some j} =
            if i = e j then cornerIdem P' (n + 1) {L | L.map e = l ++ [e j]} else 0 := by
        intro i
        rw [rangeMap_E, cornerIdem_mul_cornerIdem]
        split_ifs with hi
        · subst hi
          refine cornerIdem_congr fun L hL => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          have := congrArg (fun z => z[n]?) h
          simpa [List.getElem?_map, hl, Option.map_eq_some_iff, e.injective.eq_iff] using this
        · refine funext fun ν => Finset.sum_eq_zero fun s _ => if_neg fun h => hi ?_
          have h1 := congrArg (fun z => z[n]?) (show s.1.map e = l ++ [i] from h.1)
          rw [List.getElem?_map, show s.1[n]? = some j from h.2,
            List.getElem?_append_right hl.le] at h1
          simpa [hl] using h1.symm
      rw [Finset.sum_congr rfl fun i _ => hsum i, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      refine cornerIdem_congr fun L hL => ?_
      obtain ⟨L', d, rfl⟩ : ∃ L' d, L = L' ++ [d] :=
        ⟨L.dropLast, L.getLast (by rintro rfl; simp at hL),
          (List.dropLast_append_getLast _).symm⟩
      have hL' : L'.length = n := by simpa using hL
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.dropLast_concat, List.map_append,
        List.map_cons, List.map_nil, List.getElem?_append_right hL'.le, hL', Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, List.append_singleton_inj,
        e.injective.eq_iff]
    · rw [map_zero, zero_mul]
      refine (funext fun ν => Finset.sum_eq_zero fun s _ => if_neg fun h => hl ?_).symm
      rw [← show s.1.dropLast.map e = l from h.1, List.length_map, List.length_dropLast,
        s.length_eq, ν.2, Nat.add_sub_cancel]
  | X a h => rw [addStrand_X h, rangeMap_X, rangeMap_X, addStrand_X h]
  | T a h => rw [addStrand_T h, rangeMap_T, rangeMap_T, addStrand_T h]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, map_mul, mul_assoc, hb, ← mul_assoc, mul_assoc,
      (commute_addStrand_colour _ _).eq, ← mul_assoc, ha, mul_assoc,
      ← (commute_addStrand_colour _ _).eq, mul_assoc]

variable {red : Set I}

omit [Fintype I] [Fintype J] in
/-- A colour of the smaller set has the polynomial of its image. -/
theorem cutPoly_preimage (j : J) : cutPoly k (e ⁻¹' red) j = cutPoly k red (e j) := rfl

theorem rangeMap_bottom :
    rangeMap hQ n (bottom P (cutPoly k red)) = bottom P' (cutPoly k (e ⁻¹' red)) := by
  rw [bottom, bottom, map_sum]
  refine (Finset.sum_of_injOn e e.injective.injOn (fun j _ => Finset.mem_univ _)
    (fun i _ hi => ?_) fun j _ => ?_).symm
  · rw [map_mul, rangeMap_colour_of_notMem hQ 0 fun ⟨j, hj⟩ => hi ⟨j, by simp, hj⟩, mul_zero]
  · rw [map_mul, rangeMap_colour_apply, ← Polynomial.aeval_algHom_apply, rangeMap_X,
      cutPoly_preimage]

theorem rangeMap_mem_cutIdeal {r : SizeAlgebra P n} (hr : r ∈ cutIdeal P red n) :
    rangeMap hQ n r ∈ cutIdeal P' (e ⁻¹' red) n := by
  refine cutIdeal_induction (motive := fun r => rangeMap hQ n r ∈ cutIdeal P' (e ⁻¹' red) n)
    ?_ ?_ ?_ hr
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy
  · intro u g hg s
    rw [map_mul, map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    obtain rfl | ⟨i, hi, rfl⟩ := hg
    · rw [rangeMap_bottom]
      exact mem_cutIdeal_of_generator (Set.mem_insert _ _)
    · by_cases h : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := h
        rw [rangeMap_redDots_apply]
        exact mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨j, hi, rfl⟩)
      · rw [rangeMap_redDots_of_notMem hQ h]
        exact zero_mem _

theorem exists_rangeMap_eq {r : SizeAlgebra P' n} (hr : r ∈ cutIdeal P' (e ⁻¹' red) n) :
    ∃ z ∈ cutIdeal P red n, rangeMap hQ n z = r := by
  refine cutIdeal_induction (motive := fun r => ∃ z ∈ cutIdeal P red n, rangeMap hQ n z = r)
    ⟨0, zero_mem _, map_zero _⟩ ?_ ?_ hr
  · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  · intro u g hg s
    obtain ⟨u, rfl⟩ := rangeMap_surjective hQ u
    obtain ⟨s, rfl⟩ := rangeMap_surjective hQ s
    obtain rfl | ⟨j, hj, rfl⟩ := hg
    · exact ⟨u * bottom P (cutPoly k red) * s,
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (mem_cutIdeal_of_generator (Set.mem_insert _ _))),
        by rw [map_mul, map_mul, rangeMap_bottom]⟩
    · exact ⟨u * redDots P n (e j) * s,
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨e j, hj, rfl⟩))),
        by rw [map_mul, map_mul, rangeMap_redDots_apply]⟩

/-- **In a corner of lists with letters in the range the map reflects the cut ideal.** -/
theorem mem_cutIdeal_of_rangeMap {O : Set (List I)} (hO : ∀ l ∈ O, ∀ c ∈ l, c ∈ Set.range e)
    {r : SizeAlgebra P n} (hr : cornerIdem P n O * r = r)
    (h : rangeMap hQ n r ∈ cutIdeal P' (e ⁻¹' red) n) : r ∈ cutIdeal P red n := by
  obtain ⟨z, hz, hzr⟩ := exists_rangeMap_eq hQ h
  have key : cornerIdem P n O * (r - z) = 0 := funext fun μ => by
    by_cases hμ : ∃ ν, rangeWeight e ν = μ
    · obtain ⟨ν, rfl⟩ := hμ
      rw [Pi.mul_apply, Pi.sub_apply, ← weightEquiv_rangeMap hQ r ν,
        ← weightEquiv_rangeMap hQ z ν, hzr, sub_self, mul_zero, Pi.zero_apply]
    · rw [Pi.mul_apply, show cornerIdem P n O μ = 0 from Finset.sum_eq_zero fun s _ =>
        if_neg fun hs => hμ ?_, zero_mul, Pi.zero_apply]
      obtain ⟨l, hl⟩ : s.1 ∈ Set.range (List.map e) := by
        rw [Set.range_list_map]; exact hO s.1 hs
      have hν : (Multiset.toFinsupp (l : Multiset J)).mapDomain e = μ.1 := by
        refine Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp ?_
        rw [← Finsupp.toMultiset_map, Multiset.toFinsupp_toMultiset, Multiset.map_coe, hl, s.2]
      exact ⟨⟨_, (size_eq_of_mapDomain_eq e hν).trans μ.2⟩, Subtype.ext hν⟩
  rw [mul_sub, hr, sub_eq_zero] at key
  rw [key]
  exact Ideal.mul_mem_left _ _ hz

end FloerLinks.Webster.RedCut

end

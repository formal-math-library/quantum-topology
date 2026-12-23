import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingBrackets
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitLift

/-!
# Expansion over the killed strands

The class of a braid is the sum over the sets of marked strands of the cut sums with the other
marks deleted. In the alternating sum of a ring state a cut sum that misses a killed set vanishes,
so only those that meet every killed set remain.

## Main results

* `Canon.BraidGroup.RingState.value_mem`: the criterion.
* `Canon.BraidGroup.RingState.value_mem_algebraicallySplitFiltration`
-/

noncomputable section

open Finset MonoidAlgebra

namespace Canon.BraidGroup

/-- Möbius inversion over the subsets of a finite set. -/
theorem sum_powerset_sdiff_union {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℚ M]
    (S : Finset ι) (g : Finset ι → M) :
    ∑ W ∈ S.powerset, ∑ X ∈ W.powerset, (-1 : ℚ) ^ X.card • g (X ∪ S \ W) = g ∅ := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_powerset_insert hp, ← ih g, ← sum_add_distrib]
    refine sum_congr rfl fun W hW => ?_
    have hpW : p ∉ W := fun h => hp (mem_powerset.1 hW h)
    rw [sum_powerset_insert hpW, show insert p S \ insert p W = S \ W by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hp], ← add_assoc, add_comm _ (∑ X ∈ W.powerset, (-1 : ℚ) ^ X.card • g (X ∪ S \ W)),
      add_assoc, add_eq_left, ← sum_add_distrib]
    refine sum_eq_zero fun X hX => ?_
    rw [card_insert_of_notMem fun h => hpW (mem_powerset.1 hX h), insert_sdiff_of_notMem _ hpW,
      union_insert, insert_union, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- A product of differences is a combination of products of choices. -/
theorem prod_sub_mem_span {G : Type*} [Monoid G] : ∀ {K : ℕ} (c : Fin K → Bool → G),
    (List.ofFn fun k => of ℚ G (c k true) - of ℚ G (c k false)).prod ∈
      Submodule.span ℚ (Set.range fun U : Fin K → Bool =>
        of ℚ G (List.ofFn fun k => c k (U k)).prod)
  | 0, _ => Submodule.subset_span ⟨fun k => k.elim0, by simp [MonoidAlgebra.one_def]⟩
  | K + 1, c => by
    rw [List.ofFn_succ, List.prod_cons]
    generalize hy : (List.ofFn fun k : Fin K => of ℚ G (c k.succ true) -
      of ℚ G (c k.succ false)).prod = y
    have h := hy ▸ prod_sub_mem_span fun k => c k.succ
    clear hy
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨U, rfl⟩ := hz
      rw [sub_mul, ← map_mul, ← map_mul]
      refine sub_mem ?_ ?_
      · exact Submodule.subset_span ⟨Fin.cons true U, by simp [List.ofFn_succ]⟩
      · exact Submodule.subset_span ⟨Fin.cons false U, by simp [List.ofFn_succ]⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

namespace RingState

variable {K : ℕ} (s : RingState K)

/-- The family as an element of the group algebra of the pure braids. -/
def element : MonoidAlgebra ℚ (pureBraidGroup s.size) :=
  of ℚ _ s.base *
    (List.ofFn fun k => of ℚ _ (s.packet k true) - of ℚ _ (s.packet k false)).prod

/-- The value of a ring state is the class map applied to its element in the pure braids. -/
theorem value_eq : s.value = classMap s.size s.φ
    (mapDomainAlgHom ℚ ℚ (pureBraidGroup s.size).subtype s.element) := by
  rw [value, element, map_mul (mapDomainAlgHom ℚ ℚ (pureBraidGroup s.size).subtype),
    mapDomainAlgHom_of, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_sub, mapDomainAlgHom_of, Subgroup.coe_subtype]

/-- The element is a combination of the words of the choices. -/
theorem element_mem_span : s.element ∈ Submodule.span ℚ (Set.range fun U : Fin K → Bool =>
    of ℚ (pureBraidGroup s.size) (s.word U)) := by
  refine (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft ℚ (of ℚ _ s.base))
    (Submodule.span ℚ (Set.range fun U : Fin K → Bool =>
      of ℚ (pureBraidGroup s.size) (s.word U))))).2 ?_ (prod_sub_mem_span s.packet)
  rintro _ ⟨U, rfl⟩
  exact Submodule.subset_span ⟨U, by simp [word, map_mul]⟩

/-- Without a unimodular matrix every member is zero. -/
theorem value_eq_zero (hdet : ¬ IsUnit s.lk.det) : s.value = 0 := by
  rw [value_eq]
  refine (Submodule.span_le (p := LinearMap.ker ((classMap s.size s.φ).comp
    (mapDomainAlgHom ℚ ℚ (pureBraidGroup s.size).subtype).toLinearMap))).2 ?_ s.element_mem_span
  rintro _ ⟨U, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    mapDomainAlgHom_of, classMap_of]
  have hπ : toPerm (s.word U : BraidGroup s.size) = 1 := MonoidHom.mem_ker.1 (s.word U).2
  refine closureClass_of_not fun h => hdet ?_
  exact (exists_isClosureClass_iff (f := id) ⟨fun p => DFunLike.congr_fun hπ p,
    fun S _ a b (h : a = b) => by rw [h]⟩ Function.surjective_id (A := s.lk) (fun p => s.lk_diag p)
    fun p q hpq => (s.crossingCount_eq U p q hpq).symm).1 h

/-- **The criterion.** The value lies in a submodule as soon as the cut sums of the sets of marks
that meet every killed set do. -/
theorem value_mem {J : Submodule ℚ (HomologySphereClass →₀ ℚ)}
    (h : ∀ (U : Fin K → Bool) (W : Finset (Fin s.size)), W ⊆ s.marks →
      (∀ k, ∃ p ∈ W, p ∈ s.kill k) →
      cutSum (cutFraming s.φ (s.marks \ W)) W (forgetStrands (s.marks \ W) (s.word U)) ∈ J) :
    s.value ∈ J := by
  classical
  let T : Finset (Fin s.size) →
      MonoidAlgebra ℚ (pureBraidGroup s.size) →ₗ[ℚ] HomologySphereClass →₀ ℚ := fun W =>
    ∑ X ∈ W.powerset, (-1 : ℚ) ^ X.card •
      (classMap s.size (cutFraming s.φ (X ∪ s.marks \ W))).comp
        ((mapDomainAlgHom ℚ ℚ (pureBraidGroup s.size).subtype).toLinearMap.comp
          (mapDomainAlgHom ℚ ℚ (forgetStrands (X ∪ s.marks \ W))).toLinearMap)
  have hT : ∀ a, classMap s.size s.φ (mapDomainAlgHom ℚ ℚ (pureBraidGroup s.size).subtype a) =
      ∑ W ∈ s.marks.powerset, T W a := fun a => by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    rw [sum_powerset_sdiff_union s.marks fun V => classMap s.size (cutFraming s.φ V)
      (mapDomainAlgHom ℚ ℚ (pureBraidGroup s.size).subtype
        (mapDomainAlgHom ℚ ℚ (forgetStrands V) a))]
    have h1 : cutFraming s.φ ∅ = s.φ := funext fun p => by simp [cutFraming]
    rw [h1]
    induction a using MonoidAlgebra.induction_on with
    | of g => simp
    | add a b ha hb => simp only [map_add, ← ha, ← hb]
    | smul c a ha => simp only [map_smul, ← ha]
  rw [value_eq, hT]
  refine sum_mem fun W hW => ?_
  by_cases hhit : ∀ k, ∃ p ∈ W, p ∈ s.kill k
  · refine (Submodule.span_le (p := J.comap (T W))).2 ?_ s.element_mem_span
    rintro _ ⟨U, rfl⟩
    show T W (of ℚ _ (s.word U)) ∈ J
    convert h U W (mem_powerset.1 hW) hhit using 1
    simp only [T, cutSum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, mapDomainAlgHom_of, classMap_of, Subgroup.coe_subtype,
      cutFraming_cutFraming, forgetStrands_union, MonoidHom.comp_apply]
  · push Not at hhit
    obtain ⟨k, hk⟩ := hhit
    have hkill : ∀ X, s.kill k ⊆ X ∪ s.marks \ W := fun X p hp => mem_union_right X (mem_sdiff.2
      ⟨(mem_insert.1 (s.kill_subset k hp)).elim
        (fun e => mem_union_left _ (e ▸ mem_map_of_mem _ (mem_univ k))) (mem_union_right _),
        fun hpW => hk p hpW hp⟩)
    have hzero : ∀ X, mapDomainAlgHom ℚ ℚ (forgetStrands (X ∪ s.marks \ W)) s.element = 0 :=
      fun X => by
      rw [element, map_mul, map_list_prod, List.map_ofFn]
      refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_ofFn.2 ⟨k, ?_⟩))
      rw [← union_eq_left.2 (hkill X), forgetStrands_union]
      simp only [Function.comp_apply, map_sub, mapDomainAlgHom_of, MonoidHom.comp_apply,
        s.forget_kill k, sub_self]
    simp [T, hzero]

/-- A state whose meridians have the unit matrix has its value in the step of half its packets. -/
theorem value_mem_algebraicallySplitFiltration (hG : s.meridianLinking = 1)
    (hdet : IsUnit s.lk.det) :
    s.value ∈ algebraicallySplitFiltration ℚ ((K + 1) / 2) :=
  s.value_mem fun U W hW hhit => antitone_algebraicallySplitFiltration
    (by have := s.le_two_mul_card hhit; omega) (s.cutSum_word_mem hG hdet U hW)

end RingState

end Canon.BraidGroup

end

/-
A finite family of Weyl modules as a sum of highest weight modules of this library.
-/
import Canon.Bridge.Proofs.QuantumLie.DualModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.LowestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.PiRMatrix

/-!
# Weyl modules as highest weight modules of this library

At a transcendental parameter the Weyl module of a dominant weight `λ` is simple, its weights are
above `w₀ λ` and this is one of them, so its dual is the highest weight module of `-w₀ λ`.

## Main statements

* `QuantumGroup.CartanDatum.weightWord_toOther_apply`
* `QuantumGroup.exists_eq_weightWord_add_rootHom`: the weights of a Weyl module.
* `QuantumGroup.exists_basis_isHighestWeightSum_weylModule`: the dual of a finite family of Weyl
  modules is a sum of highest weight modules.
-/

noncomputable section

open Canon (evalLaurent LusztigSpecialisation)
open Canon.LusztigSpecialisation

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [Fintype I] [DecidableEq I] in
/-- The actions of a word on the weight lattice agree. -/
theorem CartanDatum.weightWord_toOther_apply (w : List I) (μ : I → ℤ) :
    C.toOther.weightWord w μ = C.weightWord w μ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Canon.CartanDatum.weightWord_cons, ih, CartanDatum.weightWord_cons,
      Canon.RootDatum.reflection_apply]
    rfl

variable {K : Type*} [Field K] [CharZero K] (s : Kˣ)
  (hs : Function.Injective (evalLaurent (s ^ C.index)))
  {w₀ : List I} (hw₀ : C.IsLongestWord w₀)

include hw₀ in
omit [DecidableEq I] in
/-- Every weight of a Weyl module is `w₀ λ` plus a sum of simple roots, and `w₀ λ` is a weight. -/
theorem exists_eq_weightWord_add_rootHom {v : Kˣ} (g : I → ℕ) :
    Canon.LusztigSpecialisation.weightSpace C.toOther v (WeylModule C.toOther v g)
        (C.weightWord w₀ fun i => (g i : ℤ)) ≠ ⊥ ∧
      ∀ μ, Canon.LusztigSpecialisation.weightSpace C.toOther v (WeylModule C.toOther v g) μ ≠ ⊥ →
        ∃ y : I →₀ ℤ, 0 ≤ y ∧
          μ = C.weightWord w₀ (fun i => (g i : ℤ)) + C.toOther.weightLattice.rootHom y := by
  classical
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hw₀)
  have := finiteDimensional_weylModule (ζ := v) (n := g) hD
  obtain ⟨-, htop, hweights⟩ := isGreatestWeight_weylModule (k := K) (ζ := v) (n := g) hD
  rw [← C.weightWord_toOther_apply]
  refine ⟨weightSpace_weylGroup_ne_bot (C.toOther.weightWord_mem_weylGroup w₀) htop, fun μ hμ => ?_⟩
  obtain ⟨x, hx, e⟩ := hweights _
    (weightSpace_weylGroup_ne_bot (C.toOther.weightWord_mem_weylGroup w₀.reverse) hμ)
  have hle : C.toOther.wordProd w₀ x ≤ 0 := by
    rw [C.wordProd_toOther_apply]
    exact CartanDatum.IsLongestWord.wordProd_nonpos C hw₀ hx
  refine ⟨-C.toOther.wordProd w₀ x, neg_nonneg.2 hle, ?_⟩
  have e' := congrArg (C.toOther.weightWord w₀) e
  rw [map_add, Canon.CartanDatum.weightWord_reverse_apply, ← Canon.CartanDatum.rootHom_wordProd]
    at e'
  rw [e', map_neg, add_neg_cancel_right]

open QuantumInvariant.IsLinkValue in
include hs hw₀ in
/-- The dual of a finite family of Weyl modules of distinct weights `g j` has a basis of weight
vectors, each in one summand, in which it is a sum of highest weight modules of this library, of
highest weights `-w₀ (g j)`. -/
theorem exists_basis_isHighestWeightSum_weylModule {J : Type*} [Fintype J] [DecidableEq J]
    (g : J → I → ℕ) :
    ∃ (N : ℕ)
      (b : Module.Basis (Fin N) K (∀ j, WeylModule C.toOther (s ^ C.index) (g j)))
      (part : Fin N → J) (wt : Fin N → I → ℤ),
      (∀ a l, l ≠ part a → b a l = 0) ∧ Function.Surjective part ∧
      (∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index)
        (∀ j, WeylModule C.toOther (s ^ C.index) (g j)) (wt a)) ∧
      (Function.Injective g → IsHighestWeightSum C s (dualRep C s hs b)
        fun a => -C.weightWord w₀ fun i => (g (part a) i : ℤ)) := by
  classical
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hD := C.isFiniteType_toOther hC
  have := fun j => finiteDimensional_weylModule (ζ := s ^ C.index) (n := g j) hD
  choose S hS bas wtj hbas using fun j =>
    exists_weightBasis C.toOther (s ^ C.index) (WeylModule C.toOther (s ^ C.index) (g j))
      (isTypeOne_weylModule C.toOther (s ^ C.index) (g j))
  let e := Fintype.equivFin (Σ j, S j)
  let b := (Pi.basis bas).reindex e
  set part : Fin (Fintype.card (Σ j, S j)) → J := fun a => (e.symm a).1 with hpartdef
  set wt : Fin (Fintype.card (Σ j, S j)) → I → ℤ :=
    fun a => wtj (e.symm a).1 (e.symm a).2 with hwtdef
  have hba : ∀ a, b a = Pi.single (part a) (bas (part a) (e.symm a).2) := fun a => by
    show (Pi.basis bas).reindex e a = _
    rw [Module.Basis.reindex_apply, Pi.basis_apply]
  have hoff : ∀ a l, l ≠ part a → b a l = 0 := fun a l h => by
    rw [hba, Pi.single_eq_of_ne h]
  have hrepr : ∀ (v : ∀ j, WeylModule C.toOther (s ^ C.index) (g j)) a,
      b.repr v a = (bas (part a)).repr (v (part a)) (e.symm a).2 := fun v a => by
    show ((Pi.basis bas).reindex e).repr v a = _
    rw [Module.Basis.repr_reindex_apply, Pi.basis_repr]
  have hb : ∀ a, b a ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index)
      (∀ j, WeylModule C.toOther (s ^ C.index) (g j)) (wt a) := fun a => by
    rw [mem_weightSpace_pi]
    intro l
    rcases eq_or_ne l (part a) with rfl | h
    · rw [hba, Pi.single_eq_same]; exact hbas _ _
    · rw [hoff a l h]; exact zero_mem _
  have hlow : ∀ j, ∃ a, part a = j ∧ wt a = C.weightWord w₀ fun i => (g j i : ℤ) := by
    intro j
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (exists_eq_weightWord_add_rootHom C hw₀ (v := s ^ C.index) (g j)).1
    obtain ⟨c, hc⟩ : ∃ c, (bas j).repr v c ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 ((bas j).repr.injective (Finsupp.ext fun c => by simp [h c]))
    refine ⟨e ⟨j, c⟩, by simp [part], ?_⟩
    exact (congrArg (fun x : Σ j, S j => wtj x.1 x.2) (e.symm_apply_apply ⟨j, c⟩)).trans
      (eq_of_repr_ne_zero hs (bas j) (hbas j) (mem_weightSpace.1 hv).1 hc)
  have hzero : ∀ (v : ∀ j, WeylModule C.toOther (s ^ C.index) (g j)) l,
      (∀ a, part a = l → b.repr v a = 0) → v l = 0 := fun v l h => by
    refine (bas l).repr.injective (Finsupp.ext fun d => ?_)
    rw [map_zero, Finsupp.zero_apply]
    exact (congrArg (fun x : Σ j, S j => (bas x.1).repr (v x.1) x.2)
      (e.symm_apply_apply ⟨l, d⟩)).symm.trans
        ((hrepr v _).symm.trans (h _ (by simp [part])))
  refine ⟨_, b, part, wt, hoff, fun j => (hlow j).imp fun a h => h.1, hb, fun hg => ?_⟩
  have hcol : ∀ a c : Fin (Fintype.card (Σ j, S j)),
      (-C.weightWord w₀ fun i => (g (part a) i : ℤ)) =
        (-C.weightWord w₀ fun i => (g (part c) i : ℤ)) ↔ part a = part c := fun a c =>
    ⟨fun h => by
      have h' := congrArg (C.weightWord w₀.reverse) (neg_inj.1 h)
      rw [C.weightWord_reverse_weightWord, C.weightWord_reverse_weightWord] at h'
      exact hg (funext fun i => Int.ofNat_inj.1 (congrFun h' i)), fun h => by rw [h]⟩
  refine isHighestWeightSum_dualRep C s hs hb (fun x a c h => ?_) (fun a => ?_)
    fun a v hv hv0 c hc => ?_
  · rw [hrepr, Pi.smul_apply, hoff c _ fun h' => h (by simp only [h']), smul_zero, map_zero,
      Finsupp.zero_apply]
  · obtain ⟨a', hpa, hwa⟩ := hlow (part a)
    refine ⟨a', by rw [hpa], by rw [neg_neg, hwa], fun i c => ?_⟩
    by_contra h
    have hE : wt a' = wt c + C.toOther.weightLattice.rootHom (Finsupp.single i 1) :=
      weight_of_repr_E_ne_zero C s hs hb h
    have hpc : part a' = part c := by
      by_contra hne
      refine h ?_
      rw [hrepr, genericAction_apply, Pi.smul_apply, hoff c _ hne, smul_zero, map_zero,
        Finsupp.zero_apply]
    obtain ⟨y, hy, ey⟩ := (exists_eq_weightWord_add_rootHom C hw₀ (v := s ^ C.index)
      (g (part c))).2 (wt c) fun h0 => (bas (part c)).ne_zero (e.symm c).2
        ((Submodule.mem_bot K).1 (h0 ▸ hbas (part c) (e.symm c).2))
    rw [hwa, ey, ← hpa, hpc, add_assoc, left_eq_add, ← map_add] at hE
    have := DFunLike.congr_fun (hD.eq_zero_of_rootHom_eq_zero hE) i
    have hyi := hy i
    simp at this hyi
    omega
  · have hpart : ∀ d, part d = part a → ∃ x : LusztigSpecialisation C.toOther (s ^ C.index),
        x • v (part a) = (b d) (part a) := by
      intro d hd
      obtain ⟨φ, hφ, -⟩ := exists_equiv_dominantModule hs (g (part a)) hD
      have hq : ∀ m : ℕ, 0 < m → (s ^ C.index) ^ m ≠ 1 := fun m hm h => hm.ne' (Int.ofNat_inj.1
        (Canon.zpow_injective_of_evalLaurent hs (a₁ := (m : ℤ)) (a₂ := 0) (by simpa using h)))
      have hl : C.toOther.weightLattice.IsDominant fun i => (g (part a) i : ℤ) :=
        fun i => Int.natCast_nonneg _
      have := Canon.QuantumGroup.isSimpleModule_dominantModule hl hq hD
      have hva : φ.symm (v (part a)) ≠ 0 := by
        rw [ne_eq, LinearEquiv.map_eq_zero_iff]
        refine fun h0 => hv (funext fun l => ?_)
        by_cases hl : l = part a
        · subst hl; exact h0
        · exact hzero v l fun c' hc' => hv0 c' fun h' => hl (hc' ▸ (hcol c' a).1 h')
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1
        (IsSimpleModule.span_singleton_eq_top
          (Canon.QuantumGroup C.toOther.rootLattice (s ^ C.index)) hva ▸ Submodule.mem_top :
          φ.symm ((b d) (part a)) ∈ Submodule.span
            (Canon.QuantumGroup C.toOther.rootLattice (s ^ C.index)) {φ.symm (v (part a))})
      exact ⟨fieldHom C.toOther hs z, by
        rw [← φ.apply_symm_apply (v (part a)), ← hφ, hz, φ.apply_symm_apply]⟩
    have hc' : part c = part a := (hcol c a).1 hc
    obtain ⟨x, hx⟩ := hpart c hc'
    refine ⟨x, funext fun l => ?_⟩
    rcases eq_or_ne l (part a) with rfl | hl
    · exact hx
    · rw [Pi.smul_apply, hoff c l (hc' ▸ hl)]
      have hvl : v l = 0 :=
        hzero v l fun c' hc'' => hv0 c' fun h' => hl (hc'' ▸ (hcol c' a).1 h')
      rw [hvl, smul_zero]

end QuantumGroup

/-
The box tensor product when every counted curve has at most one chord.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.Matched
import Canon.Lemmas.BorderedFloer.CountModule.Levels

/-!
# The box product of short modules

Let the counted curves of the type A side carry at most one set of chords, a single chord, and
those of the type D side at most one chord, as they do in nice diagrams.  Then the differential of
the box tensor product pairs provincial counts with constant curves on the other side, and a
chord of the first diagram with the corresponding reversed chord of the second.

## Main results

* `BorderedFloer.boxDifferential_apply_of_short`: the coefficients of the differential.
-/

open scoped Manifold
open Finset

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ} {W : PointedMatchedCircle k} {H₁ : AnalyticBorderedDiagram W.reverse}
  {H₂ : AnalyticBorderedDiagram W} {J₁ : H₁.StructureFamily} {J₂ : H₂.StructureFamily}

open Classical in
/-- The type D coefficient of a diagram whose counted curves have at most one chord. -/
theorem typeDCoefficient_of_short
    (h₂ : ∀ y y' (cs : List (Fin (4 * k) × Fin (4 * k))),
      H₂.curveCount J₂ y y' (cs.map fun c => {c}) ≠ 0 → cs.length ≤ 1)
    (y y' : H₂.Generator) :
    H₂.typeDCoefficient J₂ y y' = idempotent W.reverse (H₂.occupied y)ᶜ *
      (H₂.curveCount J₂ y y' [] • (1 : MatchedAlgebra W.reverse) +
        ∑ c, H₂.curveCount J₂ y y' [{c}] • chordElement W.reverse {(c.2.rev, c.1.rev)}) *
      idempotent W.reverse (H₂.occupied y')ᶜ := by
  rw [typeDCoefficient, finsum_eq_sum_of_support_subset (s :=
    insert [] ((univ : Finset (Fin (4 * k) × Fin (4 * k))).image fun c => [c]))]
  · rw [Finset.sum_insert (by simp), Finset.sum_image fun c _ d _ e => (List.cons.inj e).1]
    simp [reversedChordProduct]
  · intro cs hcs
    have hne : H₂.curveCount J₂ y y' (cs.map fun c => {c}) ≠ 0 := fun e =>
      hcs (by simp only [e, zero_smul])
    rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩
    · simp
    · simp
    · simpa using h₂ y y' _ hne

/-- The coefficients of the differential if `M` has finitely many generators. -/
theorem boxDifferential_single_apply {A I : Type*} [Ring A] [Algebra (ZMod 2) A] [Fintype I]
    [DecidableEq I] {D : GroundedDGA A I} (M : AInfinityModule D) (N : TypeDStructure D)
    [Finite M.Gen] (p q : {p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2}) :
    boxDifferential M N (Finsupp.single p 1) q = ∑ᶠ k : ℕ, boxTerm M N k p.1 q.1 := by
  rw [boxDifferential, Finsupp.linearCombination_single, one_smul]
  exact DFunLike.congr_fun (finsum_single (Finsupp.equivFunOnFinite.symm fun q =>
    ∑ᶠ k : ℕ, boxTerm M N k p.1 q.1)) q

open Classical in
/-- **The box product of short modules.** -/
theorem boxDifferential_apply_of_short {M : AInfinityModule (borderedDGA W.reverse)}
    {N : TypeDStructure (borderedDGA W.reverse)} (hM : J₁ ∈ H₁.admissibleStructures)
    (eM : M.Gen ≃ H₁.Generator) (hMi : ∀ a, M.idem a = H₁.occupied (eM a))
    (hMo : ∀ as a b, M.op as a b = H₁.typeAOperation J₁ (eM a) as (eM b))
    (eN : N.Gen ≃ H₂.Generator) (hNi : ∀ a, N.idem a = (H₂.occupied (eN a))ᶜ)
    (hNδ : ∀ a b, N.δ a b = H₂.typeDCoefficient J₂ (eN a) (eN b))
    (h₁ : ∀ x x' ρs, H₁.curveCount J₁ x x' ρs ≠ 0 → ρs = [] ∨ ∃ c, ρs = [{c}])
    (h₂ : ∀ y y' (cs : List (Fin (4 * k) × Fin (4 * k))),
      H₂.curveCount J₂ y y' (cs.map fun c => {c}) ≠ 0 → cs.length ≤ 1)
    (p q : {p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2}) :
    boxDifferential M N (Finsupp.single p 1) q =
      (if p.1.2 = q.1.2 then H₁.curveCount J₁ (eM p.1.1) (eM q.1.1) [] else 0) +
      (if p.1.1 = q.1.1 then H₂.curveCount J₂ (eN p.1.2) (eN q.1.2) [] else 0) +
      ∑ c, H₁.curveCount J₁ (eM p.1.1) (eM q.1.1) [{c}] *
        H₂.curveCount J₂ (eN p.1.2) (eN q.1.2) [{(c.2.rev, c.1.rev)}] := by
  obtain ⟨⟨a, y⟩, hp⟩ := p
  obtain ⟨⟨a', y'⟩, hq⟩ := q
  dsimp only at hp hq ⊢
  have := finite_generators H₁
  have := Finite.of_equiv _ eM.symm
  rw [boxDifferential_single_apply]
  have hlong : ∀ n, 2 ≤ n → boxTerm M N n (a, y) (a', y') = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs
    · rw [hMo, typeAOperation, dif_neg (fun e => by simp at e; omega), zero_add]
      refine Finset.sum_eq_zero fun ρ _ => ?_
      by_contra hne
      rcases h₁ _ _ _ (left_ne_zero_of_mul hne) with e | ⟨c, e⟩ <;>
        · have := congrArg List.length e
          simp only [List.length_ofFn, List.length_nil, List.length_singleton] at this
          omega
    · rfl
  rw [finsum_eq_sum_of_support_subset _ (s := range 2) (fun n hn => by
    simp only [coe_range, Set.mem_Iio]
    by_contra h
    exact hn (hlong n (by omega))), Finset.sum_range_succ, Finset.sum_range_one, add_assoc]
  congr 1
  · -- no chords
    rw [boxTerm, ← (Equiv.funUnique (Fin 1) N.Gen).symm.sum_comp]
    by_cases hy : y = y'
    · subst hy
      rw [if_pos rfl, Finset.sum_eq_single y (fun b _ hb => if_neg fun e => hb e.1) (by simp),
        if_pos ⟨rfl, rfl⟩, List.ofFn_zero, hMo, typeAOperation, dif_neg (by simp), zero_add]
      simp [inputCoefficient]
    · rw [if_neg hy]
      exact Finset.sum_eq_zero fun b _ => if_neg fun e => hy (e.1.symm.trans e.2)
  · -- one coefficient of the type D structure
    rw [boxTerm, Finset.sum_eq_single ![y, y'] (fun w _ hw => if_neg fun e => hw (funext fun i => by
      fin_cases i <;> [exact e.1; exact e.2])) (by simp), if_pos (by simp)]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.castSucc_zero, Matrix.cons_val_zero,
      Fin.succ_zero_eq_one, Matrix.cons_val_one]
    rw [hMo, typeAOperation_eq, hNδ, typeDCoefficient_of_short h₂]
    simp only [List.length_singleton, true_and, List.getElem_cons_zero]
    set s := H₁.occupied (eM a) with hs
    have hsy : s = (H₂.occupied (eN y))ᶜ := by rw [hs, ← hMi, hp, hNi]
    have hsy' : H₁.occupied (eM a') = (H₂.occupied (eN y'))ᶜ := by rw [← hMi, hq, hNi]
    have hcoeff : ∀ ρ, (idempotent W.reverse (H₂.occupied (eN y))ᶜ *
        (H₂.curveCount J₂ (eN y) (eN y') [] • (1 : MatchedAlgebra W.reverse) +
          ∑ c, H₂.curveCount J₂ (eN y) (eN y') [{c}] •
            chordElement W.reverse {(c.2.rev, c.1.rev)}) *
        idempotent W.reverse (H₂.occupied (eN y'))ᶜ).coeffAt s ρ =
        if pairsAfter W.reverse s ρ = H₁.occupied (eM a') then
          (if ρ = ∅ then H₂.curveCount J₂ (eN y) (eN y') [] else 0) +
            ∑ c, H₂.curveCount J₂ (eN y) (eN y') [{c}] *
              (chordElement W.reverse {(c.2.rev, c.1.rev)}).coeffAt s ρ else 0 := by
      intro ρ
      rw [coeffAt_mul_idempotent, coeffAt_idempotent_mul, if_pos hsy, hsy']
      refine if_congr Iff.rfl ?_ rfl
      change coeffHom s ρ _ = _
      rw [map_add, map_sum]
      simp only [coeffHom, AddMonoidHom.mk'_apply, coeffAt_smul, coeffAt_one, mul_ite, mul_one,
        mul_zero]
    congr 1
    · by_cases ha : a = a'
      · subst ha
        rw [if_pos rfl, dif_pos rfl, hcoeff, pairsAfter_empty, if_pos rfl, if_pos rfl,
          Finset.sum_eq_zero, add_zero]
        intro c _
        refine mul_eq_zero_of_right _ ?_
        unfold coeffAt
        split_ifs with h
        · change (if W.reverse.IsSection h.choose ∧
            h.choose.moving = {(c.2.rev, c.1.rev)} then (1 : ZMod 2) else 0) = 0
          rw [if_neg]
          rintro ⟨-, e⟩
          exact Finset.singleton_ne_empty _ (e.symm.trans h.choose_spec.2.1)
        · rfl
      · rw [if_neg ha, dif_neg fun e => ha (eM.injective e)]
    · rw [chordSum_succ]
      simp only [chordSum, univ_unique, Finset.sum_filter, Finset.sum_singleton, IsEmpty.forall_iff,
        if_true, List.ofFn_zero, inputProduct, mul_one]
      rw [← Finset.sum_subset (s₁ := (univ : Finset (Fin (4 * k) × Fin (4 * k))).image
        fun c => ({c} : Finset _)) (Finset.subset_univ _), Finset.sum_image fun c _ d _ e =>
          Finset.singleton_injective e]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [if_pos (Finset.singleton_nonempty c)]
        by_cases hc : H₁.curveCount J₁ (eM a) (eM a') [{c}] = 0
        · simp [hc]
        · obtain ⟨V, hV, hpV, hJ⟩ := exists_isOpen_split hM
          have hend := endsOccupied_of_split hV hpV hJ _ _ _ hc
          obtain ⟨⟨f, hf, hfm, hfs⟩, -⟩ := isChordChain_of_curveCount hV hpV hJ hc
          have hval : ∀ σ : Finset (Fin (4 * k) × Fin (4 * k)),
              (chordElement W.reverse σ).coeffAt s {c} = if σ = {c} then 1 else 0 := by
            intro σ
            rw [show s = f.source.image W.reverse.matching from hfs.symm, ← hfm,
              coeffAt_eq _ hf]
            exact if_congr ⟨fun e => e.2.symm, fun e => ⟨hf, e.symm⟩⟩ rfl rfl
          rw [hcoeff, if_pos (show pairsAfter W.reverse s {c} = _ from hend),
            if_neg (Finset.singleton_ne_empty c), zero_add]
          simp only [hval, Finset.singleton_inj]
          rw [Finset.sum_eq_single (c.2.rev, c.1.rev)]
          · simp
          · intro d _ hd
            rw [if_neg, mul_zero]
            rintro rfl
            simp at hd
          · simp
      · intro ρ _ hρ
        split_ifs
        · by_contra hne
          rcases h₁ _ _ _ (left_ne_zero_of_mul hne) with e | ⟨c, e⟩
          · simp at e
          · exact hρ (Finset.mem_image.2 ⟨c, mem_univ c, (List.cons.inj e).1.symm⟩)
        · rfl

/-- Differentials with the same coefficients under a bijection of bases are homotopy
equivalent. -/
theorem isChainHomotopyEquivalent_of_apply_eq {α β : Type*} (e : α ≃ β)
    {dα : (α →₀ ZMod 2) →ₗ[ZMod 2] α →₀ ZMod 2} {dβ : (β →₀ ZMod 2) →ₗ[ZMod 2] β →₀ ZMod 2}
    (h : ∀ p q, dβ (Finsupp.single (e p) 1) (e q) = dα (Finsupp.single p 1) q) :
    IsChainHomotopyEquivalent dβ dα := by
  let L : (α →₀ ZMod 2) ≃ₗ[ZMod 2] β →₀ ZMod 2 := Finsupp.domLCongr e
  have hL : dβ ∘ₗ L.toLinearMap = L.toLinearMap ∘ₗ dα := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun b => ?_)
    obtain ⟨q, rfl⟩ := e.surjective b
    simp [L, h]
  refine ⟨L.symm.toLinearMap, L.toLinearMap, 0, 0, ?_, hL, ?_, ?_⟩
  · refine LinearMap.ext fun v => L.injective ?_
    simpa using (LinearMap.congr_fun hL (L.symm v)).symm
  all_goals exact LinearMap.ext fun v => by simp

end BorderedFloer

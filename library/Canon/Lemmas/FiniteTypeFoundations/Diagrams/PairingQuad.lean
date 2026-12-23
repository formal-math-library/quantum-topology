import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickSubstantial

/-!
# Pairing with an exponential of struts times a series

In a pairing, the exponential of struts between glued colours of one factor can be moved into the
weights: the other factor gets some of its legs glued in pairs first.

## Main definitions and results

* `DiagramSpace.pairing_recolour_right`: the adjunction of renaming and linear change of colours.
* `DiagramSpace.quadWeight Q`: the cross weight plus a weight on the first copy.
* `DiagramSpace.pairing_expQuad_mul`, `JacobiSeries.pairing_expQuad_mul`: the absorption.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' S S' : Type}

namespace DiagramSpace

/-- A change of colours by a linear map keeps the truncations. -/
theorem degreeTrunc_mix [Fintype S] (M : C → S → k) (N : ℕ) (x : DiagramSpace k C) :
    degreeTrunc k S N (mix M x) = mix M (degreeTrunc k C N x) := by
  classical
  refine LinearMap.congr_fun (f := (degreeTrunc k S N).comp (mix M).toLinearMap)
    (g := (mix M).toLinearMap.comp (degreeTrunc k C N)) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, degreeTrunc_of]
  change degreeTrunc k S N (mixHom M (of k G col)) = _
  simp only [mixHom_of, map_sum, map_smul, degreeTrunc_of]
  split_ifs with h
  · exact (mixHom_of M G col).symm
  · simp

open Classical in
/-- The matrix of the adjoint of a renaming. -/
def adjointColours (f : S' → S) : S → S' → k :=
  fun s a => if f a = s then 1 else 0

/-- **A renaming of the glued colours of the second factor** is the adjoint linear change of
those of the first. -/
theorem pairing_recolour_right [Fintype C] [Fintype C'] [Fintype S'] (f : S' → S)
    (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (C' ⊕ S')) :
    pairing k C C' S x (recolour k (Sum.map id f) y) =
      pairing k C C' S' (mix (blockColours (adjointColours f)) x) y := by
  classical
  let Z := recolour k (Sum.map Sum.inl Sum.inl : C ⊕ S → (C ⊕ C') ⊕ (S ⊕ S')) x *
    recolour k (Sum.map Sum.inr Sum.inr : C' ⊕ S' → (C ⊕ C') ⊕ (S ⊕ S')) y
  let U : S ⊕ S' → S' ⊕ S' → k := Sum.elim (fun s => Sum.elim (adjointColours f s) 0)
    fun a => Pi.single (Sum.inr a) 1
  have h1 : pairing k C C' S x (recolour k (Sum.map id f) y) =
      wick 0 (fun z => crossWeight k S (z.map (Sum.map id f))) Z := by
    rw [pairing_eq_wick, ← wick_recolour_right]
    simp only [Z, map_mul, recolour_recolour_apply]
    congr 3 <;> exact congrArg (recolour k) (funext fun z => by rcases z with z | z <;> rfl)
  have h2 : pairing k C C' S' (mix (blockColours (adjointColours f)) x) y =
      wick 0 (mixWeight U (crossWeight k S')) Z := by
    rw [pairing_eq_wick, ← wick_mix_blockColours]
    simp only [Z, map_mul, mix_recolour]
    congr 2
    · have hrec : ∀ {D : Type} [Fintype D] (v : C ⊕ S' → D) (hv : Function.Injective v)
          (M : C ⊕ S → C ⊕ S' → k) (M' : C ⊕ S → D → k)
          (hM : ∀ c d, M' c (v d) = M c d) (h0 : ∀ c d, d ∉ Set.range v → M' c d = 0),
          recolour k v (mix M x) = mix M' x := by
        intro D _ v hv M M' hM h0
        refine LinearMap.congr_fun (f := (recolour k v).toLinearMap.comp (mix M).toLinearMap)
          (g := (mix M').toLinearMap) (hom_ext fun n L _ _ G col => ?_) x
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        change recolour k v (mixHom M (of k G col)) = mixHom M' (of k G col)
        simp only [mixHom_of, map_sum, map_smul, recolour_of]
        refine Fintype.sum_of_injective (v ∘ ·) (hv.comp_left) _ _ (fun g hg => ?_) fun g => ?_
        · obtain ⟨l, hl⟩ : ∃ l, g l ∉ Set.range v := by
            by_contra hne
            push Not at hne
            choose g' hg' using hne
            exact hg ⟨g', funext hg'⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ l) (h0 _ _ hl), zero_smul]
        · simp [hM]
      refine hrec pairingInl (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩) _ _
        (fun c d => ?_) fun c d hd => ?_
      · rcases c with c | s <;> rcases d with d | a <;>
          simp [pairingInl, blockColours, U, Pi.single_apply]
      · rcases c with c | s <;> rcases d with (d | d) | (a | a) <;>
          simp [pairingInl, blockColours, U] at hd ⊢
    · refine Eq.symm (Eq.trans (congrArg (fun M => mix M y) (funext fun c => funext fun d => ?_))
        (mix_single (k := k) pairingInr y))
      rcases c with c | a <;> rcases d with (d | d) | (b | b) <;>
        simp [pairingInr, blockColours, U, Pi.single_apply]
  rw [h1, h2]
  refine congrArg (wick 0 · Z) (funext fun z => ?_)
  induction z using Sym2.ind with
  | _ a b =>
    rw [mixWeight_mk, Fintype.sum_prod_type]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [U, crossWeight_mk, adjointColours, Pi.single_apply, Fintype.sum_sum_type, eq_comm]

/-- The cross weight plus a weight on the first copy. -/
def quadWeight (Q : Sym2 S → k) : Sym2 (S ⊕ S) → k :=
  rightWeight Q ∘ Sym2.map Sum.swap + crossWeight k S

/-- Some legs of the first factor glued in pairs first: the weights add. -/
theorem pairing_glueExp (Q : Sym2 S → k) (x : DiagramSpace k (C ⊕ S))
    (y : DiagramSpace k (C' ⊕ S)) :
    pairing k C C' S (glueExp 0 (rightWeight Q) x) y =
      wick 0 (quadWeight Q) (recolour k pairingInl x * recolour k pairingInr y) := by
  let v : Sym2 ((C ⊕ C') ⊕ (S ⊕ S)) → k :=
    rightWeight (rightWeight Q ∘ Sym2.map Sum.swap)
  have hx : (fun z : Sym2 (C ⊕ S) => v (z.map pairingInl)) = rightWeight Q := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp [v, pairingInl]
  have hy : (fun z : Sym2 (C' ⊕ S) => v (z.map pairingInr)) = 0 := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp [v, pairingInr]
  have h := glueExp_mul (0 : k) v pairingInl pairingInr
    (fun a b => by rcases a with a | a <;> rcases b with b | b <;> simp [v, pairingInl, pairingInr])
    x y
  rw [hx, hy, glueExp_zero] at h
  rw [pairing_eq_wick, ← h, wick_apply, glueExp_glueExp, wick_apply]
  refine congrArg (keepLeft k) (congrArg (glueExp 0 · _) (funext fun z => ?_))
  induction z using Sym2.ind with
  | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp [v, quadWeight]

variable [Algebra ℚ k] [Fintype C] [Fintype C'] [Fintype S]

/-- **An exponential of struts times the second factor** glues legs of the first in pairs. -/
theorem pairing_expQuad_mul (Q : Sym2 S → k) {K M : ℕ} (hM : K ≤ M) (x : DiagramSpace k (C ⊕ S))
    (y : DiagramSpace k (C' ⊕ S)) :
    pairing k C C' S (degreeTrunc k _ K x) (recolour k Sum.inr (expQuad Q M) * y) =
      wick 0 (quadWeight Q)
        (recolour k pairingInl (degreeTrunc k _ K x) * recolour k pairingInr y) := by
  classical
  rw [← pairing_glueExp]
  set x' := degreeTrunc k _ K x with hx'
  let fold : S ⊕ S → S := Sum.elim id id
  have hfold : recolour k Sum.inr (expQuad Q M) * y = recolour k (Sum.map id fold)
      (recolour k (Sum.map id Sum.inl) y * recolour k (Sum.inr ∘ Sum.inr) (expQuad Q M) :
        DiagramSpace k (C' ⊕ (S ⊕ S))) := by
    simp only [map_mul, recolour_recolour_apply]
    rw [mul_comm, show (Sum.map id fold ∘ Sum.map id Sum.inl : C' ⊕ S → C' ⊕ S) = id from
      funext fun z => by rcases z with z | z <;> rfl, recolour_id_apply]
    rfl
  rw [hfold, pairing_recolour_right]
  set xm := mix (blockColours (adjointColours fold)) x' with hxm
  let e : (S ⊕ S) ⊕ (S ⊕ S) ≃ (S ⊕ S) ⊕ (S ⊕ S) := Equiv.sumSumSumComm S S S S
  have hw : (fun z => crossWeight k (S ⊕ S) (z.map e)) =
      blockWeight (crossWeight k S) (crossWeight k S) := by
    funext z
    induction z using Sym2.ind with
    | _ a b =>
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        simp [e, Equiv.sumSumSumComm, blockWeight, crossWeight_mk]
  set xv : DiagramSpace k ((C ⊕ S) ⊕ S) := recolour k (Equiv.sumAssoc C S S).symm xm with hxv
  set E : DiagramSpace k (Empty ⊕ S) := recolour k Sum.inr (expQuad Q M) with hE
  have h1 : pairing k C C' (S ⊕ S) xm
      (recolour k (Sum.map id Sum.inl) y * recolour k (Sum.inr ∘ Sum.inr) (expQuad Q M)) =
      pairing k C C' S (recolour k (Sum.elim id Empty.elim) (pairing k (C ⊕ S) Empty S xv E))
        y := by
    conv_rhs => rw [pairing_eq_wick, pairing_eq_wick, recolour_recolour_apply,
      ← wick_recolour_left, ← wick_mul_inl, wick_wick_block, ← hw, ← wick_recolour_right]
    rw [pairing_eq_wick]
    simp only [hxv, hE, map_mul, recolour_recolour_apply]
    rw [mul_assoc _ (recolour k _ (expQuad Q M)), mul_comm (recolour k _ (expQuad Q M))]
    congr 3 <;> first
      | (refine congrArg (recolour k) (funext fun z => ?_); rcases z with z | z <;> rfl)
      | (refine congrArg (recolour k) (funext fun z => ?_); rcases z with z | z | z <;> rfl)
      | (refine congrArg (fun u => recolour k u _) (funext fun z => ?_)
         rcases z with z | z <;> rfl)
  have hxv' : xv = degreeTrunc k _ K (recolour k (Equiv.sumAssoc C S S).symm
      (mix (blockColours (adjointColours fold)) x)) := by
    rw [degreeTrunc_recolour, degreeTrunc_mix]
  have h2 : recolour k (Sum.elim id Empty.elim) (pairing k (C ⊕ S) Empty S xv E) =
      glueExp 0 (rightWeight Q) x' := by
    rw [hxv', pairing_expQuad Q hM, ← hxv', hxv, hxm, recolour_mix, wick_apply, glueExp_mix]
    have hpull : mixWeight (fun c => blockColours (adjointColours (k := k) fold) c ∘
        (Equiv.sumAssoc C S S).symm.symm) (rightWeight Q) = rightWeight Q := by
      funext z
      induction z using Sym2.ind with
      | _ a b =>
        rw [mixWeight_mk, Fintype.sum_prod_type]
        simp only [Fintype.sum_sum_type]
        rcases a with a | a <;> rcases b with b | b <;>
          simp [blockColours, adjointColours, fold, Pi.single_apply]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp +contextual
    rw [hpull]
    refine LinearMap.congr_fun
      (f := (keepLeft k).toLinearMap.comp (mix fun c => blockColours (adjointColours (k := k) fold) c
        ∘ (Equiv.sumAssoc C S S).symm.symm).toLinearMap) (g := LinearMap.id)
      (hom_ext fun n L _ _ G col => ?_) _
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
    rw [show mix _ (of k G col) = mixHom _ (of k G col) from rfl, mixHom_of, map_sum,
      Finset.sum_eq_single fun l => Sum.inl (col l)]
    · rw [map_smul, keepLeft_of, Finset.prod_eq_one, one_smul]
      intro l _
      rcases hc : col l with c | s <;>
        simp [blockColours, adjointColours, fold, Equiv.sumAssoc, hc]
    · intro g _ hg
      rcases colours_left_or_right g with ⟨g', rfl⟩ | ⟨l, s, hl⟩
      · obtain ⟨l, hl⟩ : ∃ l, g' l ≠ col l := by
          by_contra h
          push Not at h
          exact hg (funext fun l => congrArg Sum.inl (h l))
        rw [Finset.prod_eq_zero (Finset.mem_univ l) ?_, zero_smul, map_zero]
        rcases hc : col l with c | s <;> rcases hg' : g' l with c' | s' <;>
          simp [blockColours, adjointColours, fold, Equiv.sumAssoc, Pi.single_apply, hc, hg'] at hl ⊢
        all_goals first
          | exact fun h => absurd h hl
          | exact fun h => absurd h.symm hl
          | exact fun h => absurd h (Ne.symm hl)
          | exact if_neg hl
      · rw [map_smul, keepLeft_of_inr G g hl, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h1, h2]

end DiagramSpace

namespace JacobiSeries

variable [Algebra ℚ k] [Fintype C] [Fintype C'] [Fintype S]

/-- **An exponential of struts times a substantial series in a pairing.** -/
theorem pairing_expQuad_mul (Q : Sym2 S → k) {x : JacobiSeries k (C ⊕ S)}
    {y : JacobiSeries k (C' ⊕ S)} (hx : x ∈ substantial k (Set.range Sum.inr))
    (hy : y ∈ substantial k (Set.range Sum.inr)) :
    pairing k C C' S x (recolour k Sum.inr (expStruts k (halfWeight Q)) * y) =
      wick (DiagramSpace.quadWeight Q)
        (recolour k DiagramSpace.pairingInl x * recolour k DiagramSpace.pairingInr y) := by
  have hX : recolour k DiagramSpace.pairingInl x ∈
      substantial k (Set.range (Sum.inr : S ⊕ S → (C ⊕ C') ⊕ (S ⊕ S))) :=
    recolour_mem_substantial _ (by rintro (c | s) ⟨a, ha⟩ <;>
      simp [DiagramSpace.pairingInl] at ha ⊢) hx
  have hY : recolour k DiagramSpace.pairingInr y ∈
      substantial k (Set.range (Sum.inr : S ⊕ S → (C ⊕ C') ⊕ (S ⊕ S))) :=
    recolour_mem_substantial _ (by rintro (c | s) ⟨a, ha⟩ <;>
      simp [DiagramSpace.pairingInr] at ha ⊢) hy
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairing_of_lt _ hx (Nat.lt_succ_self (4 * n)), truncation_mul,
    truncation_recolour, truncation_expStruts_halfWeight,
    DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hx _),
    ← degreeTrunc_truncation x le_rfl, DiagramSpace.pairing_expQuad_mul Q le_rfl,
    degreeTrunc_truncation x le_rfl,
    component_wick_mul _ hX hY (Nat.lt_succ_self (4 * n)) le_rfl, truncation_recolour,
    truncation_recolour]

end JacobiSeries

end FiniteTypeFoundations

end

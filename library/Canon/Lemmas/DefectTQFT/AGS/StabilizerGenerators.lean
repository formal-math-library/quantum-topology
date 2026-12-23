/-
The automorphisms that fix the word around the cilium are products of handle twists.
-/
import Canon.Lemmas.DefectTQFT.AGS.StandardPattern
import Canon.Lemmas.GroupTheory.FreeGroup.WhiteheadGeneration

/-!
# Generators of the stabiliser of the word around the cilium

An automorphism that fixes the word around the cilium is joined to the identity by Whitehead
generators that never lengthen the word. Along such a path the standard pattern stays a pattern
with one face whose tuples are similar to the standard one, and at the end this says that the
automorphism is a product of twists about the loops of the handles and the loops that join
neighbouring handles.

## Main results

* `DefectTQFT.twistGroup_eq`: the three kinds of twists generate the stabiliser.
-/

open FreeGroup FreeGroup.ChordPattern

namespace DefectTQFT

variable {g : ℕ}

theorem mk_standardLetters (g : ℕ) : mk (standardLetters g) = AGS.boundaryWord g := by
  rw [← wordValue_of, wordValue_standardLetters]

theorem card_ends (g : ℕ) :
    (standardLetters g).length = Fintype.card (Fin (2 * g) × Bool) := by
  rw [(isFace_standardEnds g).perm.length_eq,
    length_eq_card (isFace_standardEnds g).nodup mem_standardEnds]

/-- An automorphism whose inverse marks the standard pattern with similar tuples is a product of
twists. -/
theorem mem_twistGroup_of_similarTo {ψ : MulAut (FreeGroup (Fin (2 * g)))}
    (h : SimilarTo (standardEnds g) (autMarking ψ) (standardTuple g)) : ψ ∈ twistGroup g := by
  obtain ⟨ρ, hρ, e⟩ := exists_twistGroup_of_similar (h _ (isTuple_standardEnds _))
  simp only [standardTuple, List.map_map, Function.comp_def, List.map_inj_left, List.mem_finRange,
    forall_const, Prod.mk.injEq] at e
  have hψ : ψ⁻¹ = ρ := mulAut_ext_letters fun l => by
    have key : ∀ x, ψ⁻¹ (FreeGroup.of x) = ρ (FreeGroup.of x) := fun x => by
      rcases exists_indexA_or_indexB x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(e i).1, (e i).2]
    rcases l with ⟨x, _ | _⟩
    · rw [show letterVal (x, false) = (FreeGroup.of x)⁻¹ from rfl, _root_.map_inv, _root_.map_inv,
        key]
    · exact key x
  have : ψ⁻¹ ∈ twistGroup g := hψ ▸ hρ
  exact inv_mem_iff.1 this

theorem similarTo_standard (g : ℕ) :
    SimilarTo (standardEnds g) (autMarking (1 : MulAut (FreeGroup (Fin (2 * g)))))
      (standardTuple g) := fun _ ht =>
  (isFace_standardEnds g).similar ht (isTuple_standardEnds _)

/-- The conjugation by the word around the cilium is a product of twists. -/
theorem conj_boundaryWord_mem (g : ℕ) : MulAut.conj (AGS.boundaryWord g) ∈ twistGroup g := by
  obtain ⟨τ, hτ, -, hI⟩ := exists_rotation (P := standardLetters g) (Q := [])
    (by simpa using isFace_standardEnds g) (similarTo_standard g)
  rw [List.nil_append] at hτ
  obtain rfl := hτ.pattern_unique (isFace_standardEnds g)
  rw [← autMarking_mul_conj, one_mul, wordValue_autMarking, mk_standardLetters] at hI
  have := mem_twistGroup_of_similarTo hI
  rw [_root_.map_inv, inv_mem_iff] at this
  exact this

/-- **The three kinds of twists generate the stabiliser of the word around the cilium.** -/
theorem twistGroup_eq (g : ℕ) : ∀ ρ : MulAut (FreeGroup (Fin (2 * g))),
    ρ (AGS.boundaryWord g) = AGS.boundaryWord g → ρ ∈ twistGroup g := by
  intro ρ hρ
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [show ρ = 1 from mulAut_ext_letters fun l => l.1.elim0]
    exact one_mem _
  set R := AGS.boundaryWord g with hR
  have hface := isFace_standardEnds g
  have hcyc := hface.isCyclicallyReduced
  have hne : standardLetters g ≠ [] := by
    intro e
    have := e ▸ (hface.perm.mem_iff.2 (mem_standardEnds (indexA ⟨0, hg⟩, true)))
    simp at this
  have hweight : weight [R] 1 = Fintype.card (Fin (2 * g) × Bool) := by
    rw [← _root_.map_one toOuter, weight_toOuter]
    simp [autWeight, cyclicLength, hR, ← mk_standardLetters, cyclicWord_mk hcyc, card_ends]
  -- a path that never lengthens the word
  obtain ⟨L, hL⟩ := exists_pathOuter_eq (toOuter ρ)
  obtain ⟨b, hb⟩ := exists_within_bound [R] 1 L
  have hend : weight [R] (pathOuter L * 1) ≤ Fintype.card (Fin (2 * g) × Bool) := by
    rw [mul_one, hL, weight_toOuter, ← hweight, ← _root_.map_one toOuter, weight_toOuter]
    simp [autWeight, hρ]
  obtain ⟨L', hL', hswap⟩ := exists_lowered L hb hweight.le hend
  have hL'ρ : pathOuter L' * 1 = toOuter ρ := by
    rw [mul_one, ← pathOuter_eq_of_swaps hswap, hL]
  have hadapt := adapted_pathOuter (R := R) (T₀ := standardTuple g) L' hL'
    ⟨1, standardEnds g, standardLetters g, _root_.map_one _, hface, mem_standardEnds,
      by rw [wordValue_autMarking, mk_standardLetters]; rfl, similarTo_standard g⟩
  obtain ⟨ψ, σ, w, hψ, hσ, -, hval, hI⟩ := hL'ρ ▸ hadapt
  obtain ⟨d, hd⟩ := QuotientGroup.eq.1 hψ.symm
  have hψ' : ψ = ρ * MulAut.conj d := by rw [hd, mul_inv_cancel_left]
  have hw : mk w = ρ d * R * (ρ d)⁻¹ := by
    rw [wordValue_autMarking, MulEquiv.symm_apply_eq] at hval
    rw [hval, hψ', MulAut.mul_apply, MulAut.conj_apply, _root_.map_mul, _root_.map_mul,
      _root_.map_inv, hρ]
  -- move the cilium to the standard place
  obtain ⟨A, B, -, eAB, ewBA, -⟩ := exists_rotation_of_conj hcyc hne hσ.isCyclicallyReduced
    (c := (ρ d)⁻¹) (by rw [hw, mk_standardLetters, ← hR]; group)
  subst ewBA
  obtain ⟨τ, hτ, -, hIτ⟩ := exists_rotation (P := B) (Q := A) hσ hI
  rw [← eAB] at hτ
  obtain rfl := hτ.pattern_unique hface
  rw [← autMarking_mul_conj] at hIτ
  set e := wordValue (autMarking ψ) B with he
  have hmem := mem_twistGroup_of_similarTo hIτ
  set ψ' := ψ * MulAut.conj e⁻¹ with hψ''
  have hψR : ψ' R = R := by
    have hval' : wordValue (autMarking ψ') (standardLetters g) = R := by
      rw [hψ'', autMarking_mul_conj, wordValue_conjMarking, eAB, wordValue_append, ← he, ← hval,
        wordValue_append, ← he]
      group
    rw [wordValue_autMarking, mk_standardLetters, ← hR, MulEquiv.symm_apply_eq] at hval'
    exact hval'.symm
  have hc : (d * e⁻¹) * R * (d * e⁻¹)⁻¹ = R := by
    apply ρ.injective
    rw [hρ]
    conv_rhs => rw [← hψR, hψ'', hψ']
    simp [MulAut.mul_apply, MulAut.conj_apply, mul_assoc]
  obtain ⟨A', B', k, eA, eB, ec⟩ := exists_rotation_of_conj hcyc hne hcyc (c := d * e⁻¹)
    (by rw [mk_standardLetters]; exact hc)
  have hcmem : d * e⁻¹ ∈ Subgroup.zpowers R := by
    rw [ec, mk_standardLetters]
    refine mul_mem (Subgroup.zpow_mem_zpowers R k) ?_
    have hn : (A' ++ B').Nodup := eA ▸ hface.perm.nodup_iff.2 hface.nodup
    rcases A' with _ | ⟨a, A'⟩
    · exact (one_eq_mk (α := Fin (2 * g))).symm ▸ one_mem _
    rcases B' with _ | ⟨b, B'⟩
    · rw [show mk (a :: A') = R by rw [hR, ← mk_standardLetters, eA, List.append_nil]]
      exact Subgroup.mem_zpowers R
    · exfalso
      have := eA.symm.trans eB
      simp only [List.cons_append, List.cons.injEq] at this
      exact (List.nodup_append.1 hn).2.2 a List.mem_cons_self b List.mem_cons_self this.1
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hcmem
  have : MulAut.conj (d * e⁻¹) ∈ twistGroup g := by
    rw [← hj, map_zpow]
    exact zpow_mem (conj_boundaryWord_mem g) j
  have hρψ : ρ = ψ' * (MulAut.conj (d * e⁻¹))⁻¹ := by
    rw [hψ'', hψ', _root_.map_mul MulAut.conj d]
    group
  rw [hρψ]
  exact mul_mem hmem (inv_mem this)

end DefectTQFT

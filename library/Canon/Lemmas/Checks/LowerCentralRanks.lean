import Canon.Lemmas.Braid.Magnus.LowerCentralGraded
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The ranks of the lower central series of the pure braid group

Lima-Filho and Schenck (*Holonomy Lie algebras and the LCS formula for subarrangements of `A_n`*,
introduction) recall the graded Lie algebra of the lower central series `G_k = ⁅G_{k-1}, G_1⁆` and
Kohno's formula `∏ (1 - t ^ k) ^ φ_k = ∏_{i < n} (1 - i t)` for the ranks `φ_k` of `G_k / G_{k+1}`
when `G` is the pure braid group; there `φ_k` is the dimension of the part of degree `k` of the
holonomy Lie algebra.

* `Checks.LowerCentralRanks.finrank_degreePart`: the dimension of the part of degree `k` is `φ_k`.
* `Checks.LowerCentralRanks.degreePart_add_one`: brackets with the part of degree one span the next
  part.
* `Checks.LowerCentralRanks.finrank_pureBraidGroup`: `φ_k` is the dimension of the part of degree
  `k` of the Drinfeld–Kohno Lie algebra.
* `Checks.LowerCentralRanks.finrank_pureBraidGroup_one`, `finrank_pureBraidGroup_two`: the first
  two ranks, `φ_1 = n (n - 1) / 2` and `φ_2 = n (n - 1) (n - 2) / 6`, as in Kohno's formula.
-/

namespace Checks.LowerCentralRanks

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra Group Group.LowerCentralGraded
open scoped TensorProduct nonZeroDivisors commutatorElement

attribute [local instance] commGroupQuot

section Graded

/-- The dimension of the part of degree `k` is the rank of the abelian group `Γ_k / Γ_{k+1}`. -/
theorem finrank_degreePart (G : Type*) [Group G] (k : ℕ+) :
    Module.finrank ℚ (degreePart ℚ G k) = Module.finrank ℤ (Piece G k) := by
  have h : Function.Injective (incl ℚ G k) :=
    DirectSum.of_injective (β := fun k : ℕ+ => ℚ ⊗[ℤ] Piece G k) k
  rw [degreePart, LinearMap.finrank_range_of_inj h,
    ← IsLocalizedModule.finrank_eq ℤ⁰ (TensorProduct.mk ℤ ℚ (Piece G k) 1) le_rfl]
  exact IsFractionRing.finrank_right_eq ..

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The part of degree `k` is spanned by the classes. -/
theorem degreePart_eq_span (k : ℕ+) :
    degreePart R G k = Submodule.span R (Set.range fun g : term G k => classOf R k g.1 g.2) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul r q =>
      induction q using Additive.rec with | _ q => ?_
      induction q using QuotientGroup.induction_on with | H g => ?_
      have e : r ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot G k) =
          r • ((1 : R) ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot G k)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨g, rfl⟩)
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, rfl⟩

/-- As `Γ_{k+1} = ⁅Γ_k, Γ_1⁆`, the brackets with the part of degree one span the next part. -/
theorem degreePart_add_one (k : ℕ+) :
    degreePart R G (k + 1) = Submodule.span R
      {z | ∃ x ∈ degreePart R G k, ∃ y ∈ degreePart R G 1, lieBracket R G x y = z} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [degreePart_eq_span, Submodule.span_le]
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    have hm : term G (k + 1) = (⊤ : Subgroup G).lowerCentralSeries (k.natPred + 1) :=
      congrArg _ (natPred_add k 1)
    refine Subgroup.closure_induction (p := fun x hx => classOf R (k + 1) x (hm.ge hx) ∈ _)
      ?_ ?_ ?_ ?_ (hm.le hg)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.subset_span ⟨cls R k ⟨a, ha⟩, ⟨_, rfl⟩, cls R 1 ⟨b, hb⟩, ⟨_, rfl⟩,
        bracketHom_cls R k 1 ⟨a, ha⟩ ⟨b, hb⟩⟩
    · rw [classOf, cls_eq_zero R (one_mem _)]
      exact zero_mem _
    · intro a b ha hb h1 h2
      exact Set.mem_of_eq_of_mem (cls_mul R (k := k + 1) ⟨a, hm.ge ha⟩ ⟨b, hm.ge hb⟩)
        (add_mem h1 h2)
    · intro a ha h1
      have h2 := cls_mul R (k := k + 1) ⟨a, hm.ge ha⟩ ⟨a, hm.ge ha⟩⁻¹
      rw [mul_inv_cancel, cls_eq_zero R (one_mem _)] at h2
      exact Set.mem_of_eq_of_mem (neg_eq_of_add_eq_zero_right h2.symm).symm (neg_mem h1)
  · rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, (bracketHom_incl R k 1 x y).symm⟩

end Graded

section Braids

/-- The rank of `Γ_k / Γ_{k+1}` for the pure braid group is the dimension of the part of degree `k`
of the Drinfeld–Kohno Lie algebra. -/
theorem finrank_pureBraidGroup (n : ℕ) (k : ℕ+) :
    Module.finrank ℤ (Piece (Braid.PureBraidGroup n) k) =
      Module.finrank ℚ (gradedPart ℚ n k) := by
  obtain ⟨e, he, -⟩ := Braid.exists_lieEquiv_lowerCentralGradedAux ℚ n
  rw [← finrank_degreePart, ← he]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm ▸ rfl

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The generators are linearly independent. -/
theorem linearIndependent_genChord : LinearIndependent ℚ (genChord ℚ : Chord n → _) := by
  choose φ hφ using fun c : Chord n => exists_lieHom ℚ (L := ℚ)
    (fun i j : Fin n => if s(i, j) = c.1 then 1 else 0) (fun i j _ => by rw [Sym2.eq_swap])
    (fun _ _ _ _ _ _ _ _ _ _ => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
    (fun _ _ _ _ _ _ => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
  have hc : ∀ c d : Chord n, φ c (genChord ℚ d) = if d = c then 1 else 0 := by
    rintro c ⟨d, hd⟩
    induction d using Sym2.ind with | _ i j => ?_
    exact (hφ c i j fun h => hd (Sym2.mk_isDiag_iff.2 h)).trans (by simp only [Subtype.ext_iff])
  exact .of_pairwise_dual_eq_zero_one _ (fun c => (φ c).toLinearMap)
    (fun c d h => (hc c d).trans (if_neg h.symm)) fun c => (hc c c).trans (if_pos rfl)

/-- The part of degree one has the chords as a basis. -/
theorem finrank_gradedPart_one : Module.finrank ℚ (gradedPart ℚ n 1) = n.choose 2 := by
  rw [gradedPart, FreeLieAlgebra.gradedPart_one, Submodule.map_span, ← Set.range_comp]
  refine (finrank_span_eq_card linearIndependent_genChord).trans ?_
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Three elements with sum zero are the values of the generators of three strands, the generators
at all the other strands going to zero. -/
theorem exists_lieHom_triple {L : Type*} [LieRing L] [LieAlgebra ℚ L] (s : Finset (Fin n))
    (hs : s.card = 3) (w : Fin n → L) (hw : ∑ k ∈ s, w k = 0) :
    ∃ φ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ L, ∀ i j : Fin n, i ≠ j →
      φ (genFamily ℚ i j) = if i ∈ s ∧ j ∈ s then w i + w j else 0 := by
  suffices h : ∃ φ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ L, ∀ (i j : Fin n) (h : i ≠ j),
      φ (gen ℚ i j h) = if i ∈ s ∧ j ∈ s then w i + w j else 0 by
    obtain ⟨φ, hφ⟩ := h
    exact ⟨φ, fun i j h => (congrArg φ (genFamily_of_ne ℚ h)).trans (hφ i j h)⟩
  refine exists_lieHom ℚ (fun i j => if i ∈ s ∧ j ∈ s then w i + w j else 0)
    (fun i j _ => by simp only [and_comm, add_comm]) (fun i j l m hij hlm hil him hjl hjm => ?_)
    (fun i j l hij hil hjl => ?_)
  · by_cases h : i ∈ s ∧ j ∈ s
    · rw [if_neg (c := l ∈ s ∧ m ∈ s), lie_zero]
      intro h'
      have h4 : ({i, j, l, m} : Finset (Fin n)).card ≤ 3 := hs ▸ Finset.card_le_card (by
        simp [Finset.insert_subset_iff, h.1, h.2, h'.1, h'.2])
      rw [Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]),
        Finset.card_pair hlm] at h4
      omega
    · rw [if_neg h, zero_lie]
  · by_cases h : i ∈ s ∧ j ∈ s
    · by_cases hl : l ∈ s
      · have hs3 : ({i, j, l} : Finset (Fin n)) = s := Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, h.1, h.2, hl])
          (by rw [hs, Finset.card_eq_three.2 ⟨i, j, l, hij, hil, hjl, rfl⟩])
        rw [← hs3, Finset.sum_insert (by simp [*]), Finset.sum_pair hjl, ← add_assoc] at hw
        have h1 : w i + w l + (w j + w l) = w l := by
          rw [← add_assoc, add_right_comm (w i), hw, zero_add]
        rw [if_pos h, if_pos ⟨h.1, hl⟩, if_pos ⟨h.2, hl⟩, h1, eq_neg_of_add_eq_zero_left hw,
          neg_lie, lie_self, neg_zero]
      · rw [if_neg (c := i ∈ s ∧ l ∈ s) fun h => hl h.2, if_neg (c := j ∈ s ∧ l ∈ s)
          fun h => hl h.2, add_zero, lie_zero]
    · rw [if_neg h, zero_lie]

/-- The bracket of the chords of three strands, taken in their order. -/
noncomputable def tripleLie (s : {s : Finset (Fin n) // s.card = 3}) :
    DrinfeldKohnoLieAlgebra ℚ n :=
  ⁅genFamily ℚ (s.1.orderEmbOfFin s.2 0) (s.1.orderEmbOfFin s.2 1),
    genFamily ℚ (s.1.orderEmbOfFin s.2 1) (s.1.orderEmbOfFin s.2 2)⁆

/-- The brackets of the triples are linearly independent. -/
theorem linearIndependent_tripleLie : LinearIndependent ℚ (tripleLie (n := n)) := by
  let x : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let y : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
  have H : ∀ s : {s : Finset (Fin n) // s.card = 3}, ∃ φ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆
      Matrix (Fin 2) (Fin 2) ℚ, φ (tripleLie s) 0 0 = 1 ∧ ∀ t, s ≠ t → φ (tripleLie t) = 0 := by
    intro s
    let e := s.1.orderEmbOfFin s.2
    have he : ∀ {a b : Fin 3}, a ≠ b → e a ≠ e b := fun h => e.injective.ne h
    obtain ⟨φ, hφ⟩ := exists_lieHom_triple s.1 s.2
      (fun k => if k = e 0 then x else if k = e 1 then y else -x - y) (by
        rw [← Finset.map_orderEmbOfFin_univ s.1 s.2, Finset.sum_map, Fin.sum_univ_three]
        simp [e])
    refine ⟨φ, ?_, fun t hst => ?_⟩
    · rw [tripleLie, LieHom.map_lie, hφ _ _ (he (by decide)), hφ _ _ (he (by decide))]
      simp [e, x, y, LieRing.of_associative_ring_bracket]
    · rw [tripleLie, LieHom.map_lie, hφ _ _ ((t.1.orderEmbOfFin t.2).injective.ne (by decide)),
        hφ _ _ ((t.1.orderEmbOfFin t.2).injective.ne (by decide))]
      by_cases h1 : t.1.orderEmbOfFin t.2 0 ∈ s.1 ∧ t.1.orderEmbOfFin t.2 1 ∈ s.1
      · rw [if_neg (c := _ ∧ t.1.orderEmbOfFin t.2 2 ∈ s.1), lie_zero]
        refine fun h2 => hst
          (Subtype.ext (Finset.eq_of_subset_of_card_le ?_ (by rw [s.2, t.2])).symm)
        rw [← Finset.map_orderEmbOfFin_univ t.1 t.2]
        intro k hk
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
        fin_cases i
        exacts [h1.1, h1.2, h2.2]
      · rw [if_neg h1, zero_lie]
  choose φ h1 h2 using H
  exact .of_pairwise_dual_eq_zero_one _
    (fun s => (Matrix.entryLinearMap ℚ ℚ 0 0).comp (φ s).toLinearMap)
    (fun s t h => congrFun₂ (h2 s t h) 0 0) h1

/-- The bracket of two chords with a common strand lies in the span of the brackets of triples. -/
theorem lie_mem_span {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ⁅genFamily ℚ i j, genFamily ℚ j l⁆ ∈ Submodule.span ℚ (Set.range (tripleLie (n := n))) := by
  let S := Submodule.span ℚ (Set.range (tripleLie (n := n)))
  let B (i j l : Fin n) : DrinfeldKohnoLieAlgebra ℚ n := ⁅genFamily ℚ i j, genFamily ℚ j l⁆
  have h1 : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l → B j i l ∈ S → B i j l ∈ S := by
    intro i j l hij hil hjl h
    have h4 := lie_genFamily_add ℚ i j l hij hil hjl
    rw [lie_add, genFamily_comm ℚ i j] at h4
    rw [show B i j l = -B j i l by
      simpa only [B, genFamily_comm ℚ i j] using (neg_eq_of_add_eq_zero_right h4).symm]
    exact neg_mem h
  have h2 : ∀ {i j l}, B l j i ∈ S → B i j l ∈ S := by
    intro i j l h
    rw [show B i j l = -B l j i by
      simp only [B]
      rw [lie_skew, genFamily_comm ℚ i j, genFamily_comm ℚ j l]]
    exact neg_mem h
  have h3 : ∀ {i j l}, i < j → j < l → B i j l ∈ S := by
    intro i j l hij hjl
    have hs : ({i, j, l} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.2 ⟨i, j, l, hij.ne, (hij.trans hjl).ne, hjl.ne, rfl⟩
    have he := Finset.orderEmbOfFin_unique hs (f := ![i, j, l])
      (by intro a; fin_cases a <;> simp) (by simp [hij, hjl])
    refine Submodule.subset_span ⟨⟨_, hs⟩, ?_⟩
    simp only [tripleLie, ← he]
    rfl
  have h4 : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l → B i l j ∈ S → B i j l ∈ S :=
    fun hij hil hjl h => h2 (h1 hjl.symm hil.symm hij.symm (h2 h))
  rcases hij.lt_or_gt with a | a <;> rcases hjl.lt_or_gt with b | b
  · exact h3 a b
  · rcases hil.lt_or_gt with c | c
    · exact h4 hij hil hjl (h3 c b)
    · exact h2 (h4 hjl.symm hil.symm hij.symm (h3 c a))
  · rcases hil.lt_or_gt with c | c
    · exact h1 hij hil hjl (h3 a c)
    · exact h1 hij hil hjl (h4 hij.symm hjl hil (h3 b c))
  · exact h2 (h3 b a)

/-- The part of degree two has a basis of one bracket for each triple of strands. -/
theorem finrank_gradedPart_two : Module.finrank ℚ (gradedPart ℚ n 2) = n.choose 3 := by
  have h : gradedPart ℚ n 2 = Submodule.span ℚ (Set.range (tripleLie (n := n))) := by
    rw [gradedPart, FreeLieAlgebra.gradedPart_two, Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, rfl⟩
      induction c using Sym2.ind with | _ i j => ?_
      induction d using Sym2.ind with | _ l m => ?_
      have hij : i ≠ j := fun h => hc (Sym2.mk_isDiag_iff.2 h)
      have hlm : l ≠ m := fun h => hd (Sym2.mk_isDiag_iff.2 h)
      change ⁅gen ℚ i j hij, gen ℚ l m hlm⁆ ∈ Submodule.span ℚ (Set.range (tripleLie (n := n)))
      rw [← genFamily_of_ne, ← genFamily_of_ne]
      by_cases h1 : j = l
      · subst h1
        by_cases h2 : i = m
        · rw [h2, genFamily_comm, lie_self]
          exact zero_mem _
        · exact lie_mem_span hij h2 hlm
      by_cases h2 : j = m
      · subst h2
        rw [genFamily_comm ℚ l]
        by_cases h3 : i = l
        · rw [h3, genFamily_comm, lie_self]
          exact zero_mem _
        · exact lie_mem_span hij h3 h1
      rw [genFamily_comm ℚ i]
      by_cases h3 : i = l
      · exact h3 ▸ lie_mem_span hij.symm h2 (h3 ▸ hlm)
      by_cases h4 : i = m
      · rw [genFamily_comm ℚ l]
        exact h4 ▸ lie_mem_span hij.symm h1 h3
      rw [lie_genFamily_of_disjoint ℚ j i l m hij.symm hlm h1 h2 h3 h4]
      exact zero_mem _
    · rintro _ ⟨s, rfl⟩
      have he : ∀ {a b : Fin 3}, a ≠ b → s.1.orderEmbOfFin s.2 a ≠ s.1.orderEmbOfFin s.2 b :=
        fun h => (s.1.orderEmbOfFin s.2).injective.ne h
      rw [tripleLie, genFamily_of_ne ℚ (he (by decide)), genFamily_of_ne ℚ (he (by decide))]
      exact Submodule.subset_span
        ⟨(Chord.mk _ _ (he (by decide)), Chord.mk _ _ (he (by decide))), rfl⟩
  rw [h, finrank_span_eq_card linearIndependent_tripleLie, Fintype.card_finset_len,
    Fintype.card_fin]

/-- The abelianisation of the pure braid group on `n` strands has rank `n (n - 1) / 2`. -/
theorem finrank_pureBraidGroup_one :
    Module.finrank ℤ (Piece (Braid.PureBraidGroup n) 1) = n.choose 2 :=
  (finrank_pureBraidGroup n 1).trans finrank_gradedPart_one

/-- The second quotient of the lower central series of the pure braid group on `n` strands has rank
`n (n - 1) (n - 2) / 6`. -/
theorem finrank_pureBraidGroup_two :
    Module.finrank ℤ (Piece (Braid.PureBraidGroup n) 2) = n.choose 3 :=
  (finrank_pureBraidGroup n 2).trans finrank_gradedPart_two

end Braids

end Checks.LowerCentralRanks

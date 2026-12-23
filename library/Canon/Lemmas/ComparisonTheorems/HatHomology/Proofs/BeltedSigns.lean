/-
The signs of a diagram with belts over a grid, recognised by the rank of its homology.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.FreeDegrees
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.Ungraded

/-!
# Copies of the rectangles of a grid

When belts are added to the torus diagram of a grid, its generators are the grid states with a
choice `ε` of a point on every belt.  The disks that avoid the `O`s are the rectangles of the grid,
with the same choice, and disks that lower the choice.  The signs of the rectangles may depend on
the choice.  If the homology has the greatest possible rank, then they are those of a sign
assignment for every choice.

## Main definitions

* `ComparisonTheorems.HatHomology.blockMap`: an endomorphism of copies of a free module.
* `ComparisonTheorems.HatHomology.IsBeltedCount`: the counts of such a diagram.

## Main results

* `ComparisonTheorems.HatHomology.IsBeltedCount.finrank_eq`: the greatest possible ranks.
* `ComparisonTheorems.HatHomology.IsBeltedCount.exists_regauge`: the signs from the total rank.
-/

open Equiv Finsupp Grid Grid.Diagram Module

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {X E α : Type}

section Blocks

variable (gen : X × E ≃ α) (d : E → (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ))

/-- The endomorphism that is `d ε` on the copy `ε` of a basis. -/
def blockMap : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) :=
  linearCombination ℤ fun p =>
    lmapDomain ℤ ℤ (fun x => gen (x, (gen.symm p).2)) (d (gen.symm p).2 (single (gen.symm p).1 1))

/-- The endomorphism of the copies commutes with the inclusion of a copy. -/
theorem blockMap_lmapDomain (ε : E) (v : X →₀ ℤ) :
    blockMap gen d (lmapDomain ℤ ℤ (fun x => gen (x, ε)) v) =
      lmapDomain ℤ ℤ (fun x => gen (x, ε)) (d ε v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x c =>
    rw [← smul_single_one x c, map_smul, map_smul, map_smul, map_smul, lmapDomain_apply,
      mapDomain_single, blockMap, linearCombination_single, one_smul, Equiv.symm_apply_apply]

/-- The entries inside a copy. -/
theorem blockMap_single_apply (x y : X) (ε : E) :
    blockMap gen d (single (gen (x, ε)) 1) (gen (y, ε)) = d ε (single x 1) y := by
  rw [← mapDomain_single (f := fun x => gen (x, ε)), ← lmapDomain_apply ℤ ℤ, blockMap_lmapDomain]
  exact mapDomain_apply (fun x y h => congrArg Prod.fst (gen.injective h)) _ y

/-- There are no entries between the copies. -/
theorem blockMap_single_mem (p : α) : blockMap gen d (single p 1) ∈
    supported ℤ ℤ {q | (gen.symm q).2 = (gen.symm p).2} := by
  obtain ⟨⟨x, ε⟩, rfl⟩ := gen.surjective p
  rw [← mapDomain_single (f := fun x => gen (x, ε)), ← lmapDomain_apply ℤ ℤ, blockMap_lmapDomain]
  have h := Submodule.mem_map_of_mem (f := lmapDomain ℤ ℤ fun x => gen (x, ε))
    (show d ε (single x 1) ∈ supported ℤ ℤ Set.univ by simp)
  rw [lmapDomain_supported] at h
  exact supported_mono (by rintro _ ⟨y, -, rfl⟩; simp) h

/-- The homology of the copies is the product of the homologies. -/
theorem nonempty_pi_addEquiv_blockMap [Finite X] [Fintype E] {s t : Set α} {P Q : E → Set X}
    (hP : ∀ x ε, gen (x, ε) ∈ s ↔ x ∈ P ε) (hQ : ∀ x ε, gen (x, ε) ∈ t ↔ x ∈ Q ε) :
    Nonempty ((∀ ε, supportedHomology (d ε) (P ε) (Q ε)) ≃+
      supportedHomology (blockMap gen d) s t) := by
  have := Finite.of_equiv _ gen
  have hmap : ∀ {s : Set α} {P : E → Set X}, (∀ x ε, gen (x, ε) ∈ s ↔ x ∈ P ε) → ∀ ε,
      (supported ℤ ℤ (P ε)).map (lmapDomain ℤ ℤ fun x => gen (x, ε)) =
        supported ℤ ℤ {p | p ∈ s ∧ (gen.symm p).2 = id ε} := fun {s P} hP ε => by
    rw [lmapDomain_supported]
    congr 1
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hP x ε).2 hx, by simp⟩
    · rintro ⟨hp, rfl : (gen.symm p).2 = ε⟩
      exact ⟨(gen.symm p).1, (hP _ _).1 (by simpa using hp), by simp⟩
  obtain ⟨g⟩ := nonempty_directSum_supportedHomology_addEquiv (blockMap_single_mem gen d)
    (φ := id) Function.injective_id (s := s) (fun p _ => ⟨_, rfl⟩) t
  have e : ∀ ε : E, Nonempty (supportedHomology (d ε) (P ε) (Q ε) ≃+
      supportedHomology (blockMap gen d) {p | p ∈ s ∧ (gen.symm p).2 = id ε}
        {p | p ∈ t ∧ (gen.symm p).2 = id ε}) := fun ε => by
    obtain ⟨f⟩ := nonempty_cyclesModBoundaries_map_equiv (d ε) (blockMap gen d)
      (lmapDomain ℤ ℤ fun x => gen (x, ε))
      (mapDomain_injective fun x y h => congrArg Prod.fst (gen.injective h))
      (blockMap_lmapDomain gen d ε) (supported ℤ ℤ (P ε)) (supported ℤ ℤ (Q ε))
    rw [hmap hP, hmap hQ] at f
    exact ⟨f.toAddEquiv⟩
  exact ⟨(AddEquiv.piCongrRight fun ε => (e ε).some).trans
    ((DirectSum.addEquivProd _).symm.trans g)⟩

end Blocks

variable {n : ℕ} {G : Diagram n} {gen : Perm (Fin n) × E ≃ α} {h : E → ℕ} {κ : E → ℤ × ℤ}
  {σ : E → EmptyRectB n → ℤˣ} {D : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)}

/-- The endomorphism `D` *counts the rectangles* of the grid diagram `G` without an `O` in copies
that are numbered by `E`: its basis vectors `gen (x, ε)` are the states `x` in the copy `ε`, and in
this copy the rectangles have the signs `σ ε`, for which the squares without an `O` anticommute.
The gradings of the states are moved by `κ ε`.  All other entries of `D` lower the height `h` of the
copy, the Maslov grading by one and the Alexander grading. -/
structure IsBeltedCount (G : Diagram n) (gen : Perm (Fin n) × E ≃ α) (h : E → ℕ) (κ : E → ℤ × ℤ)
    (σ : E → EmptyRectB n → ℤˣ) (D : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) : Prop where
  comp_self : ∀ v, D (D v) = 0
  apply_same : ∀ x y ε, D (single (gen (x, ε)) 1) (gen (y, ε)) =
    avoidingBoundary ℤ (σ ε) (oCells G) (single x 1) y
  lt_of_ne : ∀ x y ε ε', ε' ≠ ε → D (single (gen (x, ε)) 1) (gen (y, ε')) ≠ 0 → h ε' < h ε ∧
    G.maslov y + (κ ε').1 = G.maslov x + (κ ε).1 - 1 ∧
    G.totalAlexander y + (κ ε').2 < G.totalAlexander x + (κ ε).2
  square : ∀ (ε) (r₁ r₂ r₁' r₂' : EmptyRectB n),
    r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
    juxt r₁ r₂ = juxt r₁' r₂' → (∀ i, juxt r₁ r₂ (i, G.O i) = 0) → [r₁, r₂, r₁', r₂'].Nodup →
    σ ε r₁ * σ ε r₂ = -(σ ε r₁' * σ ε r₂')

/-- **Two kinds of copies.**  Signs for which the squares without an `O` anticommute are those of a
sign assignment on the rectangles without an `O`, or the homology of these rectangles has rank
zero. -/
theorem exists_regauge_or_finrank_eq_zero (S : SignAssignment n) {σ : EmptyRectB n → ℤˣ}
    (hσ : ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
      r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
      juxt r₁ r₂ = juxt r₁' r₂' → (∀ i, juxt r₁ r₂ (i, G.O i) = 0) → [r₁, r₂, r₁', r₂'].Nodup →
      σ r₁ * σ r₂ = -(σ r₁' * σ r₂')) :
    (∃ f, ∀ r : EmptyRectB n, r.rect.Avoids (oCells G) → σ r = (regauge S f).sign r) ∨
      ∀ d, finrank ℤ (supportedHomology (avoidingBoundary ℤ σ (oCells G)) {x | G.maslov x = d}
        {x | G.maslov x = d + 1}) = 0 := by
  refine (exists_gauge_or_two_smul_mem_range G S hσ).imp
    (fun ⟨f, hf⟩ => ⟨f, fun r hr => hf r ((avoids_oCells G).1 hr)⟩)
    fun h d => finrank_eq_zero_iff.2 fun z => ⟨2, two_ne_zero, ?_⟩
  obtain ⟨⟨v, hv, hvd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨w, hw⟩ := h v hv
  have h1 := FarFloer.Signs.supportedPart_boundary (D := avoidingBoundary ℤ σ (oCells G))
    (deg := G.maslov) (C := Set.univ) (fun x _ => by
      simpa using avoidingBoundary_oCells_mem (G := G) (σ := σ) (d := G.maslov x - 1)
        (single_mem_supported ℤ (1 : ℤ) (show x ∈ {x | _} from (sub_add_cancel _ _).symm)))
    (v := w) (by simp) d
  simp only [Set.mem_univ, true_and] at h1
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.mem_map]
  exact ⟨_, supportedPart_mem _ w, by
    rw [h1, hw, map_smul, supportedPart_eq_self hvd]
    rfl⟩

/-- The differential depends on the signs of its rectangles only. -/
theorem avoidingBoundary_congr {σ τ : EmptyRectB n → ℤˣ} {Q : Set (Fin n × Fin n)}
    (h : ∀ r : EmptyRectB n, r.rect.Avoids Q → σ r = τ r) :
    avoidingBoundary ℤ σ Q = avoidingBoundary ℤ τ Q := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, avoidingBoundary_single]
  exact Finset.sum_congr rfl fun r hr => by rw [h r (Finset.mem_filter.1 hr).2.2]

namespace IsBeltedCount

/-- The boundary lowers the Maslov grading by one. -/
theorem apply_mem (hD : IsBeltedCount G gen h κ σ D) {M : α → ℤ}
    (hM : ∀ x ε, M (gen (x, ε)) = G.maslov x + (κ ε).1) {m : ℤ} {v : α →₀ ℤ}
    (hv : v ∈ supported ℤ ℤ {p | M p = m + 1}) : D v ∈ supported ℤ ℤ {p | M p = m} := by
  refine map_mem_of_single_mem D _ _ (fun p hp => ?_) hv
  intro q hq
  obtain ⟨⟨x, ε⟩, rfl⟩ := gen.surjective p
  obtain ⟨⟨y, ε'⟩, rfl⟩ := gen.surjective q
  rw [Finset.mem_coe, mem_support_iff] at hq
  have h1 : G.maslov x + (κ ε).1 = m + 1 := (hM x ε).symm.trans hp
  show M (gen (y, ε')) = m
  rw [hM]
  rcases eq_or_ne ε' ε with rfl | hne
  · rw [hD.apply_same] at hq
    have h2 := avoidingBoundary_oCells_mem (G := G) (σ := σ ε') (d := G.maslov x - 1)
      (single_mem_supported ℤ (1 : ℤ) (show x ∈ {x | _} from (sub_add_cancel _ _).symm))
      (mem_support_iff.2 hq)
    have h3 : G.maslov y = G.maslov x - 1 := h2
    omega
  · have h2 := (hD.lt_of_ne x y ε ε' hne hq).2.1
    omega

/-- **The rank in one Maslov grading** is at most the sum of those of the copies. -/
theorem finrank_le [Fintype E] (hD : IsBeltedCount G gen h κ σ D) {M : α → ℤ}
    (hM : ∀ x ε, M (gen (x, ε)) = G.maslov x + (κ ε).1) (m : ℤ) :
    finrank ℤ (supportedHomology D {p | M p = m} {p | M p = m + 1}) ≤
      ∑ ε, finrank ℤ (supportedHomology (avoidingBoundary ℤ (σ ε) (oCells G))
        {x | G.maslov x = m - (κ ε).1} {x | G.maslov x = m - (κ ε).1 + 1}) := by
  have := Finite.of_equiv _ gen
  obtain ⟨g⟩ := nonempty_pi_addEquiv_blockMap gen (fun ε => avoidingBoundary ℤ (σ ε) (oCells G))
    (s := {p | M p = m}) (t := {p | M p = m + 1}) (P := fun ε => {x | G.maslov x = m - (κ ε).1})
    (Q := fun ε => {x | G.maslov x = m - (κ ε).1 + 1})
    (fun x ε => (congrArg (· = m) (hM x ε)).to_iff.trans eq_sub_iff_add_eq.symm) fun x ε =>
      (congrArg (· = m + 1) (hM x ε)).to_iff.trans (by
        rw [Set.mem_ofPred_eq, ← add_sub_right_comm, eq_sub_iff_add_eq])
  refine (finrank_supportedHomology_le (h := fun p => h (gen.symm p).2)
    (D₀ := blockMap gen fun ε => avoidingBoundary ℤ (σ ε) (oCells G))
    (fun p => supported_mono (fun q hq => congrArg h hq) (blockMap_single_mem gen _ p))
    (fun p q hq => ?_) hD.comp_self fun v hv => hD.apply_mem hM hv).trans (le_of_eq ?_)
  · obtain ⟨⟨x, ε⟩, rfl⟩ := gen.surjective p
    obtain ⟨⟨y, ε'⟩, rfl⟩ := gen.surjective q
    rw [Finset.mem_coe, mem_support_iff, LinearMap.sub_apply, Finsupp.sub_apply] at hq
    show h (gen.symm (gen (y, ε'))).2 < h (gen.symm (gen (x, ε))).2
    rw [gen.symm_apply_apply, gen.symm_apply_apply]
    rcases eq_or_ne ε' ε with rfl | hne
    · exact absurd (by rw [hD.apply_same, blockMap_single_apply, sub_self]) hq
    · refine (hD.lt_of_ne x y ε ε' hne fun h0 => hq ?_).1
      rw [h0, zero_sub, neg_eq_zero]
      by_contra h1
      have := blockMap_single_mem gen _ (gen (x, ε)) (mem_support_iff.2 h1)
      exact hne (by simpa using this)
  · rw [← g.toIntLinearEquiv.finrank_eq, finrank_pi_of_finite]

section Rank

variable {k : ℕ} {G : Diagram (k + 2)} {gen : Perm (Fin (k + 2)) × E ≃ α}
  {σ : E → EmptyRectB (k + 2) → ℤˣ} {M : α → ℤ}

/-- The rank of a copy. -/
theorem finrank_copy_le (hD : IsBeltedCount G gen h κ σ D) (ε : E) (d : ℤ) :
    finrank ℤ (supportedHomology (avoidingBoundary ℤ (σ ε) (oCells G))
      {x | G.maslov x = d} {x | G.maslov x = d + 1}) ≤ freeRank k d := by
  obtain ⟨S⟩ := nonempty_signAssignment (k + 2)
  rcases exists_regauge_or_finrank_eq_zero S (hD.square ε) with ⟨f, hf⟩ | h1
  · rw [avoidingBoundary_congr hf]
    exact finrank_oCells_le G _ d
  · exact (h1 d).le.trans (Nat.zero_le _)

variable [Fintype E]

/-- **The ranks.**  If the total rank is as great as possible, so is the rank in every Maslov
grading. -/
theorem finrank_eq (hD : IsBeltedCount G gen h κ σ D)
    (hM : ∀ x ε, M (gen (x, ε)) = G.maslov x + (κ ε).1)
    (hr : Fintype.card E * 2 ^ (k + 1) ≤
      ∑ᶠ m, finrank ℤ (supportedHomology D {p | M p = m} {p | M p = m + 1})) (m : ℤ) :
    finrank ℤ (supportedHomology D {p | M p = m} {p | M p = m + 1}) =
      ∑ ε, freeRank k (m - (κ ε).1) := by
  have hle := fun m => (hD.finrank_le hM m).trans
    (Finset.sum_le_sum fun ε _ => hD.finrank_copy_le ε _)
  set f := fun m => finrank ℤ (supportedHomology D {p | M p = m} {p | M p = m + 1}) with hf
  refine (hle m).antisymm (not_lt.1 fun hlt => absurd hr (not_le.2 ?_))
  rcases (Function.support f).finite_or_infinite with hs | hs
  · rw [finsum_eq_sum_of_support_subset f (s := insert m hs.toFinset) (by simp)]
    refine (Finset.sum_lt_sum (fun i _ => hle i) ⟨m, Finset.mem_insert_self _ _, hlt⟩).trans_le ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun ε _ => ?_).trans_eq (by rw [Finset.card_univ]; rfl)
    refine le_trans (Eq.le ?_) (sum_freeRank_le k ((insert m hs.toFinset).image (· - (κ ε).1)))
    exact (Finset.sum_image fun a _ b _ => sub_left_injective.eq_iff.1).symm
  · rw [finsum_of_infinite_support hs]
    obtain ⟨ε, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Nat.zero_le _).trans_lt hlt).ne'
    exact Nat.mul_pos (Fintype.card_pos_iff.2 ⟨ε⟩) (by positivity)

/-- **The signs from the rank.**  If the total rank is as great as possible, the signs of every copy
are those of a sign assignment. -/
theorem exists_regauge (hD : IsBeltedCount G gen h κ σ D)
    (hM : ∀ x ε, M (gen (x, ε)) = G.maslov x + (κ ε).1)
    (hr : Fintype.card E * 2 ^ (k + 1) ≤
      ∑ᶠ m, finrank ℤ (supportedHomology D {p | M p = m} {p | M p = m + 1}))
    (S : SignAssignment (k + 2)) (ε : E) :
    ∃ f, ∀ r : EmptyRectB (k + 2), r.rect.Avoids (oCells G) → σ ε r = (regauge S f).sign r := by
  refine (exists_regauge_or_finrank_eq_zero S (hD.square ε)).resolve_right fun h0 => ?_
  refine absurd (hD.finrank_le hM (κ ε).1) (not_le.2 ?_)
  rw [hD.finrank_eq hM hr]
  refine Finset.sum_lt_sum (fun ε' _ => hD.finrank_copy_le ε' _) ⟨ε, Finset.mem_univ ε, ?_⟩
  rw [h0, sub_self]
  exact freeRank_zero_pos k

end Rank

end IsBeltedCount

end ComparisonTheorems.HatHomology

end

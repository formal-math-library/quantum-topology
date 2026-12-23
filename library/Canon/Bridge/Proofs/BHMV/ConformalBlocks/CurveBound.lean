import Canon.Bridge.Proofs.BHMV.ConformalBlocks.RegionEuler

/-!
# The number of curves of a primitive diagram

On a closed connected oriented surface of Euler characteristic `χ` the Euler characteristics of
the components off a primitive diagram with `n ≥ 2` curves add up to `χ`, and they hold `2 n`
sides of the curves. As each is at most `-1` and at most `2` minus its number of sides, it is at
most a third of minus that number: so `2 n ≤ -3 χ`, that is `n ≤ 3 g - 3` in genus `g`.

## Main results

* `Canon.SimpleDiagram.IsPrimitive.two_mul_numComponents_le`
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- The Euler characteristics of finitely many disjoint open sets add up. -/
private theorem HasEulerChar.biUnion_finset {X : Type} [TopologicalSpace X] {ι : Type*} {A : ι → Set X}
    {a : ι → ℤ} (s : Finset ι) (hA : ∀ i ∈ s, IsOpen (A i))
    (hd : (s : Set ι).PairwiseDisjoint A) (ha : ∀ i ∈ s, HasEulerChar (A i) (a i)) :
    HasEulerChar ↥(⋃ i ∈ s, A i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), A i) := (isEmpty_subtype _).2 (by simp)
    simpa using hasEulerChar_of_isEmpty
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.set_biUnion_insert]
    refine (ha j (Finset.mem_insert_self j t)).union_of_disjoint
      (hA j (Finset.mem_insert_self j t))
      (isOpen_biUnion fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (disjoint_iUnion₂_right.2 fun i hi => hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (hd.subset (by simp)) fun i hi => ha i (Finset.mem_insert_of_mem hi))

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]

/-- **The number of curves of a primitive diagram** with at least two curves is at most three
halves of minus the Euler characteristic of the surface. -/
theorem SimpleDiagram.IsPrimitive.two_mul_numComponents_le {P : SimpleDiagram (𝓡 2) F}
    (hprim : P.IsPrimitive) (o : ManifoldOrientation (𝓡 2) F) (hn : 1 < P.numComponents)
    {χ : ℤ} (hχ : HasEulerChar F χ) : 2 * (P.numComponents : ℤ) ≤ -(3 * χ) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨b, hb, hbd⟩ := P.exists_bands o
  set σ := P.sideRegion b
  let Regs : Finset (Set F) := Finset.univ.image σ
  have hpt : ∀ p : Fin P.numComponents × Bool,
      b p.1 (0, bif p.2 then 1 else -1) ∉ P.support := fun p =>
    SimpleDiagram.band_notMem_support hb hbd p.1 (by cases p.2 <;> simp)
  have hcapped : ∀ {x : F}, x ∉ P.support →
      ∃ χ : ℤ, HasEulerChar ↥(connectedComponentIn P.supportᶜ x) χ ∧ χ ≤ -1 ∧
        χ + (Finset.univ.filter fun p => σ p = connectedComponentIn P.supportᶜ x).card ≤ 2 ∧
        0 < (Finset.univ.filter fun p => σ p = connectedComponentIn P.supportᶜ x).card := by
    intro x hx
    obtain ⟨C⟩ := P.nonempty_cappedRegion o (by omega) hx
    obtain ⟨τ, hτ, hr⟩ := C.exists_sides hb hbd
    obtain ⟨χ, h1, h2, h3⟩ := C.exists_hasEulerChar hprim hn hx
    have hk : (Finset.univ.filter fun p => σ p = connectedComponentIn P.supportᶜ x).card =
        C.numEnds := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_fin C.numEnds,
        ← Nat.card_range_of_injective hτ, hr]
      exact Nat.card_congr (Equiv.refl _)
    exact ⟨χ, h1, h2, hk.symm ▸ h3, hk.symm ▸ Nat.pos_of_ne_zero (C.numEnds_ne_zero hn hx)⟩
  have hreg : ∀ R ∈ Regs, ∃ x, x ∉ P.support ∧ R = connectedComponentIn P.supportᶜ x :=
    fun R hR => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨_, hpt p, rfl⟩
  choose! cR hcR using fun R (hR : R ∈ Regs) => hreg R hR
  choose! a ha hale hasum hapos using fun R (hR : R ∈ Regs) => hcapped (hcR R hR).1
  -- the complement of the curves is the union of the regions
  have hcover : P.supportᶜ = ⋃ R ∈ Regs, R := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun R hR => ?_)
    · obtain ⟨χ, -, -, -, hpos⟩ := hcapped hx
      obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos
      refine mem_biUnion (x := σ p) (Finset.mem_image_of_mem σ (Finset.mem_univ p)) ?_
      rw [(Finset.mem_filter.1 hp).2]
      exact mem_connectedComponentIn hx
    · rw [(hcR R hR).2]
      exact connectedComponentIn_subset _ _
  have hsupp : HasEulerChar ↥(P.supportᶜ) (∑ R ∈ Regs, a R) := by
    rw [hcover]
    refine HasEulerChar.biUnion_finset (A := id) Regs (fun R hR => ?_) (fun R hR R' hR' hne => ?_)
      fun R hR => ?_
    · rw [id, (hcR R hR).2]
      exact P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn
    · refine disjoint_left.2 fun y hy hy' => hne ?_
      rw [id, (hcR R hR).2] at hy
      rw [id, (hcR R' hR').2] at hy'
      rw [(hcR R hR).2, (hcR R' hR').2, connectedComponentIn_eq hy, connectedComponentIn_eq hy']
    · have := ha R hR
      rw [← (hcR R hR).2] at this
      exact this
  -- the bands and their sides have Euler characteristic zero
  choose β hβ hβe using fun i => (hb i).1.exists_isOpenEmbedding_circle
  have hrange : ∀ i, Set.range (β i) ⊆ Set.range (b i) := fun i => by
    rintro _ ⟨⟨u, s⟩, rfl⟩
    exact ⟨(Complex.arg (u : ℂ) / (2 * Real.pi), s), by
      rw [← hβe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  let side : Fin P.numComponents × Bool → Circle × ℝ → F := fun p z =>
    β p.1 (z.1, (bif p.2 then 1 else -1) * Real.exp z.2)
  have hside : ∀ p, IsOpenEmbedding (side p) := fun p =>
    (hβ p.1).comp (IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ _
      (by cases p.2 <;> simp : (bif p.2 then (1 : ℝ) else -1) ≠ 0)).isOpenEmbedding.comp
        Real.isOpenEmbedding_exp))
  have hsd : ∀ p q, p ≠ q → Disjoint (Set.range (side p)) (Set.range (side q)) := by
    rintro ⟨i, s⟩ ⟨j, s'⟩ hne
    refine disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => hne ?_
    have h := hz.trans hw.symm
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hbd hij) (hrange i ⟨_, h⟩) (hrange j ⟨_, rfl⟩)
    have h2 := congrArg Prod.snd ((hβ i).injective h)
    cases s <;> cases s' <;> first | rfl |
        (simp at h2; linarith [Real.exp_pos z.2, Real.exp_pos w.2])
  have hband := HasEulerChar.iUnion_finset (fun i => Set.range (β i))
    (fun i => (hβ i).isOpen_range)
    (fun i j hij => (hbd hij).mono (hrange i) (hrange j))
    (fun i => hasEulerChar_range_annulus (hβ i).isEmbedding) Finset.univ
  have hsides := HasEulerChar.iUnion_finset (fun p => Set.range (side p))
    (fun p => (hside p).isOpen_range) hsd
    (fun p => hasEulerChar_range_annulus (hside p).isEmbedding) Finset.univ
  have hcore : ∀ i u, β i (u, (0 : ℝ)) ∈ (P.component i).range := fun i u =>
    ⟨Complex.arg (u : ℂ) / (2 * Real.pi), by
      rw [← (hb i).2, ← hβe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hinter : P.supportᶜ ∩ (⋃ i ∈ (Finset.univ : Finset _), Set.range (β i)) =
      ⋃ p ∈ (Finset.univ : Finset _), Set.range (side p) := by
    ext y
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_univ, exists_const]
    constructor
    · rintro ⟨hy, i, ⟨u, s⟩, rfl⟩
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact ⟨(i, false), (u, Real.log (-s)), congrArg (fun r => β i (u, r))
          (by rw [Real.exp_log (neg_pos.2 h)]; simp)⟩
      · exact absurd (mem_iUnion.2 ⟨i, hcore i u⟩) hy
      · exact ⟨(i, true), (u, Real.log s), by simp [side, Real.exp_log h]⟩
    · rintro ⟨⟨i, s⟩, ⟨u, v⟩, rfl⟩
      refine ⟨?_, i, _, rfl⟩
      show β i (u, _) ∉ P.support
      rw [← Circle.exp_arg u, ← mul_div_cancel₀ (Complex.arg (u : ℂ)) Real.two_pi_pos.ne', hβe]
      exact SimpleDiagram.band_notMem_support hb hbd i
        (mul_ne_zero (by cases s <;> simp) (Real.exp_pos v).ne')
  have htot : P.supportᶜ ∪ (⋃ i ∈ (Finset.univ : Finset _), Set.range (β i)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ P.support
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
      exact .inr (mem_biUnion (Finset.mem_univ i) ⟨_, (hβe i t 0).trans (((hb i).2 t).trans ht)⟩)
    · exact .inl hy
  have hF := hsupp.of_cover P.isCompact_support.isClosed.isOpen_compl
    (show IsOpen (⋃ i ∈ (Finset.univ : Finset _), Set.range (β i)) from
      isOpen_biUnion fun i _ => (hβ i).isOpen_range) htot hband (c := 0) (by
      rw [hinter]
      simpa using hsides)
  have heq := hχ.unique hF
  have hcount : ∑ R ∈ Regs, ((Finset.univ.filter fun p => σ p = R).card : ℤ) =
      2 * P.numComponents := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
    simp [mul_comm]
  have hbound : ∀ R ∈ Regs, 3 * a R + (Finset.univ.filter fun p => σ p = R).card ≤ 0 := by
    intro R hR
    have h1 := hale R hR
    have h2 := hasum R hR
    rw [← (hcR R hR).2] at h2
    omega
  have := Finset.sum_nonpos hbound
  rw [Finset.sum_add_distrib, hcount, ← Finset.mul_sum] at this
  simp only [mul_zero, add_zero, sub_zero] at heq
  linarith

end Canon

end

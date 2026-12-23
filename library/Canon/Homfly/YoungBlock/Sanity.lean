/-
Tests for the block of a Young diagram.
-/
import Canon.Homfly.YoungBlock
import Canon.Homfly.AistonMorton.Sanity
import Canon.Homfly.AnnulusClosureMap
import Canon.Homfly.YoungBlock.Witnesses.Semisimple
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.Satellite.BlockIdempotent
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.Homfly.SkeinOfHecke
import Canon.RepresentationTheory.Modular.GAlgebra

/-!
# Tests for the block of a Young diagram

The block holds the quasi-idempotent, every non-zero idempotent of it generates it, and its
primitive idempotents have the closure of the normalised quasi-idempotent. On two strands the row
is killed by the character `σ ↦ -x s⁻¹`, so its block is not the whole algebra; on one strand the
block is the whole algebra. For `s` transcendental the normalised element is a non-zero idempotent
of the block, and the ideal is a block of a semisimple algebra: it is minimal, and its unit is a
primitive central idempotent. The blocks of different diagrams with as many cells multiply to zero.
On two strands the blocks of the row and of the column are the two eigenspaces of the crossing, and
the block of the hook is not zero. For `s² = -1` the ideal of the row of two cells is no block,
since its square is zero.
-/

namespace Homfly.YoungBlockSanity

noncomputable section

open YoungDiagram Equiv Finset
open scoped Classical

variable {R : Type*} [CommRing R]

/-- The quasi-idempotent lies in its block. -/
theorem aistonMortonElement_mem (x s : Rˣ) (μ : YoungDiagram) :
    aistonMortonElement x s μ ∈ youngBlock x s μ :=
  TwoSidedIdeal.subset_span rfl

/-- The block is the least two-sided ideal with the quasi-idempotent. -/
theorem youngBlock_le_iff (x s : Rˣ) (μ : YoungDiagram)
    (I : TwoSidedIdeal (SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card)) :
    youngBlock x s μ ≤ I ↔ aistonMortonElement x s μ ∈ I :=
  TwoSidedIdeal.span_le.trans Set.singleton_subset_iff

section Simple

variable {K : Type*} [Field K] (x s : Kˣ) (hs : Transcendental ℤ (s : K)) (μ : YoungDiagram)

include hs in
/-- The corner of the quasi-idempotent is a line. -/
theorem corner_line (y : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card) :
    ∃ c : K, aistonMortonElement x s μ * y * aistonMortonElement x s μ =
      c • aistonMortonElement x s μ := by
  rw [aistonMortonElement_eq_skeinClass, ← aistonMortonAt_self]
  exact exists_mul_mul_eq_smul x s rfl (admissible_and_injective_eval₂ hs).1 μ rfl y

include hs in
/-- Every non-zero idempotent of the block generates all of it. -/
theorem mem_span_of_idempotent_mem {u : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card}
    (hu : u * u = u) (hu0 : u ≠ 0) (hmem : u ∈ youngBlock x s μ) :
    TwoSidedIdeal.span {u} = youngBlock x s μ := by
  refine le_antisymm (TwoSidedIdeal.span_le.2 (by simpa using hmem)) ?_
  rw [youngBlock_le_iff]
  by_contra hne
  have h0 : ∀ y ∈ TwoSidedIdeal.span {u}, ∀ a b,
      aistonMortonElement x s μ * a * y * b * aistonMortonElement x s μ = 0 := by
    intro y hy a b
    obtain ⟨c, hc⟩ := corner_line x s hs μ (a * y * b)
    simp only [← mul_assoc] at hc
    rw [hc, smul_eq_zero]
    by_contra hcon
    obtain ⟨hc0, he0⟩ := not_or.1 hcon
    have hmem' : c • aistonMortonElement x s μ ∈ TwoSidedIdeal.span {u} :=
      hc ▸ TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ hy))
    apply hne
    have := TwoSidedIdeal.mul_mem_left _ (algebraMap K _ c⁻¹) _ hmem'
    rwa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have hu' := TwoSidedIdeal.subset_span (s := {u}) rfl
  have h1 : ∀ y ∈ youngBlock x s μ, ∀ a b, aistonMortonElement x s μ * a * u * b * y = 0 := by
    intro y hy
    induction hy using TwoSidedIdeal.span_induction with
    | mem y hy => cases hy; exact h0 u hu'
    | zero => intros; rw [mul_zero]
    | add y y' _ _ hy hy' => intros a b; rw [mul_add, hy, hy', add_zero]
    | neg y _ hy => intros a b; rw [mul_neg, hy, neg_zero]
    | left_absorb c y _ hy => intros a b; rw [← mul_assoc, mul_assoc _ b c, hy]
    | right_absorb c y _ hy => intros a b; rw [← mul_assoc, hy, zero_mul]
  have h2 : ∀ y ∈ youngBlock x s μ, ∀ a b, y * a * u * b * u = 0 := by
    intro y hy
    induction hy using TwoSidedIdeal.span_induction with
    | mem y hy => cases hy; exact h1 u hmem
    | zero => intros; simp
    | add y y' _ _ hy hy' => intros a b; simp only [add_mul, hy, hy', add_zero]
    | neg y _ hy => intros a b; simp only [neg_mul, hy, neg_zero]
    | left_absorb c y _ hy =>
      intros a b
      have := hy a b
      simp only [mul_assoc] at this ⊢
      rw [this, mul_zero]
    | right_absorb c y _ hy =>
      intros a b
      have := hy (c * a) b
      simp only [mul_assoc] at this ⊢
      exact this
  exact hu0 (by simpa [hu] using h2 u hmem 1 1)

include hs in
/-- A primitive idempotent of the block has the closure of the normalised quasi-idempotent. -/
theorem closure_eq_of_primitive (v : Kˣ) {α : K}
    (u : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card) (hα : α ≠ 0)
    (he : aistonMortonElement x s μ * aistonMortonElement x s μ =
      α • aistonMortonElement x s μ)
    (hu : IsPrimitiveIdempotentElem u) (hmem : u ∈ youngBlock x s μ) :
    Annulus.closure x v _ μ.cells.card u =
      Annulus.closure x v _ μ.cells.card (α⁻¹ • aistonMortonElement x s μ) :=
  map_eq_of_primitive_of_mem_span _ (Annulus.closure_mul_comm x v _) hα he
    (corner_line x s hs μ) hu.ne_zero hu.isIdempotentElem hu.eq_zero_or_eq_zero hmem

end Simple

/-- An algebra map that kills the quasi-idempotent kills its block. -/
theorem map_eq_zero_of_mem {A : Type*} [Ring A] [Algebra R A] {x s : Rˣ} {μ : YoungDiagram}
    (χ : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card →ₐ[R] A)
    (h : χ (aistonMortonElement x s μ) = 0)
    {u : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card}
    (hu : u ∈ youngBlock x s μ) : χ u = 0 := by
  induction hu using TwoSidedIdeal.span_induction with
  | mem y hy => cases hy; exact h
  | zero => exact map_zero _
  | add y y' _ _ hy hy' => rw [map_add, hy, hy', add_zero]
  | neg y _ hy => rw [map_neg, hy, neg_zero]
  | left_absorb c y _ hy => rw [map_mul, hy, mul_zero]
  | right_absorb c y _ hy => rw [map_mul, hy, zero_mul]

/-- A scalar that satisfies the skein relation gives a character of the skein algebra. -/
theorem exists_character {K : Type*} [CommRing K] (x s c : Kˣ) (n : ℕ)
    (hc : (↑x⁻¹ : K) * c - (x : K) * ↑c⁻¹ = (s : K) - ↑s⁻¹) :
    ∃ χ : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) n →ₐ[K] K,
      ∀ i, χ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := n) i)) = c := by
  let g : Braid.BraidGroup n →* K :=
    (Units.coeHom K).comp (Braid.BraidGroup.lift (n := n) (fun _ => c)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl))
  have hg : ∀ i, g (Braid.BraidGroup.σ (n := n) i) = c := fun i => by simp [g]
  refine ⟨RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K _ _ g, ?_⟩, fun i =>
    ((RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (MonoidAlgebra.lift_of _ _)).trans (hg i)⟩
  rintro _ _ ⟨i, rfl, rfl⟩
  simp only [map_sub, map_smul, MonoidAlgebra.lift_of, Ring.inverse_unit, inv_inv, map_one,
    smul_eq_mul, mul_one]
  rw [show g (Braid.BraidGroup.σ (n := n) i)⁻¹ = ((c⁻¹ : Kˣ) : K) by simp [g], hg]
  exact hc

/-- The value of an algebra map of braids on the sum over the row permutations. -/
theorem map_rowSum {K : Type*} [CommRing K] {n : ℕ}
    (Φ : MonoidAlgebra K (Braid.BraidGroup n) →ₐ[K] K) (r : K) (μ : YoungDiagram)
    (h : μ.cells.card = n) :
    Φ (rowSum r μ h) =
      ∑ π ∈ univ.filter (fun π => π ∈ μ.rowStabilizer h), r ^ Garside.Perm.invCount π *
        Φ (MonoidAlgebra.of K _ (Hecke.positivePermBraid π)) := by
  rw [rowSum, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [show MonoidAlgebra.single (Hecke.positivePermBraid π) (r ^ Garside.Perm.invCount π) =
    (r ^ Garside.Perm.invCount π) • MonoidAlgebra.of K _ (Hecke.positivePermBraid π) by simp,
    map_smul, smul_eq_mul]

/-- The sum over the two permutations of two strands. -/
theorem sum_two_strands {K : Type*} [CommRing K] (f : Braid.BraidGroup 2 →* K) (r : K) :
    ∑ π : Perm (Fin 2), r ^ Garside.Perm.invCount π * f (Hecke.positivePermBraid π) =
      1 + r * f (Braid.BraidGroup.σ (n := 2) 0) := by
  rw [show (univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide), Garside.Perm.invCount_one, pow_zero, one_mul,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, pow_one,
    show Hecke.positivePermBraid (1 : Perm (Fin 2)) = 1 from
      Garside.Perm.permBraid_one (Braid.braidRel_σ 1), map_one,
    show Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1) = Braid.BraidGroup.σ (n := 2) 0 from
      Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1) 0]

/-- On two strands the block of the row is killed by the character `σ ↦ -x s⁻¹`. -/
theorem exists_character_row_two (x s : ℚˣ) :
    ∃ χ : SkeinAlgebra ℚ (↑x⁻¹ : ℚ) ((s : ℚ) - ↑s⁻¹)
        (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card →ₐ[ℚ] ℚ,
      (∀ i, χ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) = -↑(x * s⁻¹)) ∧
        ∀ u ∈ youngBlock x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE), χ u = 0 := by
  have h1 := x.ne_zero
  have h2 := s.ne_zero
  obtain ⟨χ, hχ⟩ := exists_character x s (-(x * s⁻¹))
    (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card (by simp; field_simp; ring)
  refine ⟨χ, fun i => (hχ i).trans (by simp), fun u hu => map_eq_zero_of_mem χ ?_ hu⟩
  have hr : (univ.filter fun π => π ∈ (ofRowLens [2]
      (List.pairwise_singleton _ 2).sortedGE).rowStabilizer rfl) = univ :=
    filter_true_of_mem fun π _ a => by
      have : ∀ b, (ofLex ((ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).readingEquiv rfl b :
          ℕ ×ₗ ℕ)).1 = 0 := fun b => by
        have := ((ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).readingEquiv rfl b).2
        simp [mem_ofRowLens] at this
        omega
      exact (this _).trans (this _).symm
  let Φ : MonoidAlgebra ℚ
      (Braid.BraidGroup (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card) →ₐ[ℚ] ℚ :=
    χ.comp (RingQuot.mkAlgHom ℚ _)
  show Φ (aistonMortonSum x s _) = 0
  rw [aistonMortonSum, map_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [map_rowSum, hr]
  refine (sum_two_strands (K := ℚ) ((Φ.toMonoidHom).comp
    (MonoidAlgebra.of ℚ _)) _).trans ?_
  show 1 + (↑(x⁻¹ * s) : ℚ) * χ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ _)) = 0
  erw [hχ]
  simp
  field_simp
  ring

/-- The block of the row of two cells is not the whole algebra. -/
theorem one_notMem_youngBlock_row_two (x s : ℚˣ) :
    (1 : SkeinAlgebra ℚ (↑x⁻¹ : ℚ) ((s : ℚ) - ↑s⁻¹)
        (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card) ∉
      youngBlock x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE) := fun h => by
  obtain ⟨χ, -, hχ⟩ := exists_character_row_two x s
  simpa using hχ 1 h

/-- On one strand the block is the whole algebra. -/
theorem youngBlock_of_card_eq_one {K : Type*} [Field K] (x s : Kˣ) (μ : YoungDiagram)
    (h : μ.cells.card = 1) : youngBlock x s μ = ⊤ := by
  refine top_unique fun u _ => ?_
  have := TwoSidedIdeal.mul_mem_left (youngBlock x s μ) u _ (aistonMortonElement_mem x s μ)
  rwa [aistonMortonElement_of_card_eq_one x s μ h, mul_one] at this

/-- Over a field with `s` transcendental the element, normalised, is a non-zero idempotent of its
block, so the block is not zero. -/
theorem exists_normalised_idempotent {K : Type*} [Field K] [CharZero K] (x s : Kˣ)
    (hs : Transcendental ℤ (s : K)) (μ : YoungDiagram) :
    ∃ α : K, α ≠ 0 ∧ aistonMortonElement x s μ * aistonMortonElement x s μ =
        α • aistonMortonElement x s μ ∧
      IsIdempotentElem (α⁻¹ • aistonMortonElement x s μ) ∧
      α⁻¹ • aistonMortonElement x s μ ≠ 0 ∧
      α⁻¹ • aistonMortonElement x s μ ∈ youngBlock x s μ := by
  obtain ⟨he, α, hα, hee⟩ := AistonMortonSanity.aistonMortonElement_mul_self x s hs μ
  refine ⟨α, hα, hee, ?_, smul_ne_zero (inv_ne_zero hα) he, ?_⟩
  · rw [IsIdempotentElem, smul_mul_smul_comm, hee, smul_smul]
    congr 1
    field_simp
  · rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (aistonMortonElement_mem x s μ)

/-- Where `s` is transcendental the algebra is semisimple and the ideal is one of its blocks: it is
not zero and has no smaller two-sided ideal but zero. -/
theorem eq_bot_or_eq_of_le {K : Type*} [Field K] [CharZero K] (x s : Kˣ)
    (hs : Transcendental ℤ (s : K)) (μ : YoungDiagram) :
    IsSemisimpleRing (SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card) ∧
      youngBlock x s μ ≠ ⊥ ∧ ∀ J ≤ youngBlock x s μ, J = ⊥ ∨ J = youngBlock x s μ := by
  have := isSemisimpleRing_skeinAlgebra x s hs μ.cells.card
  obtain ⟨α, -, -, -, h0, hmem⟩ := exists_normalised_idempotent x s hs μ
  refine ⟨this, fun h => h0 ((TwoSidedIdeal.mem_bot _).1 (h ▸ hmem)), fun J hJ => ?_⟩
  obtain ⟨f, hf, hff, -, hfJ⟩ := exists_central_idempotent J
  by_cases hf0 : f = 0
  · refine Or.inl (le_antisymm (fun a ha => ?_) bot_le)
    rw [TwoSidedIdeal.mem_bot, ← hfJ a ha, hf0, zero_mul]
  · refine Or.inr (le_antisymm hJ ?_)
    rw [← mem_span_of_idempotent_mem x s hs μ hff hf0 (hJ hf)]
    exact TwoSidedIdeal.span_le.2 (by simpa using hf)

/-- The block then has a unit, a central idempotent, which is primitive: the block contains no
other central idempotent but zero. -/
theorem exists_unit {K : Type*} [Field K] [CharZero K] (x s : Kˣ) (hs : Transcendental ℤ (s : K))
    (μ : YoungDiagram) :
    ∃ e ∈ youngBlock x s μ, e ≠ 0 ∧ IsIdempotentElem e ∧ (∀ a, Commute e a) ∧
      TwoSidedIdeal.span {e} = youngBlock x s μ ∧
      ∀ c ∈ youngBlock x s μ, IsIdempotentElem c → (∀ a, Commute c a) → c = 0 ∨ c = e := by
  obtain ⟨hss, hne, hmin⟩ := eq_bot_or_eq_of_le x s hs μ
  obtain ⟨e, he, hee, hcomm, hunit⟩ := exists_central_idempotent (youngBlock x s μ)
  have he0 : e ≠ 0 := fun h => hne (le_antisymm (fun a ha => by
    rw [TwoSidedIdeal.mem_bot, ← hunit a ha, h, zero_mul]) bot_le)
  refine ⟨e, he, he0, hee, hcomm, mem_span_of_idempotent_mem x s hs μ hee he0 he,
    fun c hc hcc hca => or_iff_not_imp_left.2 fun hc0 => ?_⟩
  have hce : ∀ y ∈ TwoSidedIdeal.span {c}, c * y = y := fun y hy => by
    induction hy using TwoSidedIdeal.span_induction with
    | mem y hy => cases hy; exact hcc
    | zero => rw [mul_zero]
    | add y y' _ _ hy hy' => rw [mul_add, hy, hy']
    | neg y _ hy => rw [mul_neg, hy]
    | left_absorb a y _ hy => rw [← mul_assoc, (hca a).eq, mul_assoc, hy]
    | right_absorb a y _ hy => rw [← mul_assoc, hy]
  rw [← hce e (by rw [mem_span_of_idempotent_mem x s hs μ hcc hc0 hc]; exact he), (hca e).eq,
    hunit c hc]

open HeckeAlgebraB HeckeAlgebraB.ContentRep AistonMortonSanity in
/-- The elements of two different diagrams with as many cells lie in different blocks. -/
theorem elementAt_mul_mul_eq_zero {K : Type*} [Field K] (x s : Kˣ) (hs : Transcendental ℤ (s : K))
    {μ ν : YoungDiagram} (hne : μ ≠ ν) {n : ℕ} (hμ : μ.cells.card = n) (hν : ν.cells.card = n)
    (a : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) n) :
    elementAt x s μ hμ * a * elementAt x s ν hν = 0 := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨P, E, hP, hE, sE⟩ := exists_support x s ht μ hμ
  obtain ⟨Q, F, hQ, hF, sF⟩ := exists_support x s ht ν hν
  obtain ⟨b, rfl⟩ := (heckeToSkein x s (rfl : (s : K) - ↑s⁻¹ = _) _).surjective a
  suffices h0 : F * rev _ _ b * E = 0 by
    rw [← hE, ← hF, ← map_mul, ← map_mul, ← rev_rev _ _ b, ← rev_mul, ← rev_mul, ← mul_assoc, h0,
      map_zero, map_zero]
  refine seminormalRep_injective ht _ ?_
  rw [map_mul, map_zero]
  ext U V
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun W _ => ?_
  by_cases hW : W = P
  · by_cases hU : U = Q
    · rw [hW, hU, seminormalRep_apply_of_shape_ne ht _ Q P (hQ.symm ▸ hP.symm ▸ hne.symm), zero_mul]
    · rw [map_mul, Matrix.mul_apply, Finset.sum_eq_zero fun Z _ => by rw [sF U Z hU, zero_mul],
        zero_mul]
  · rw [sE W V hW, mul_zero]

open AistonMortonSanity in
/-- **The blocks of different diagrams** with as many cells multiply to zero, so these diagrams
label different blocks. -/
theorem mul_eq_zero_of_ne {K : Type*} [Field K] (x s : Kˣ) (hs : Transcendental ℤ (s : K))
    {μ ν : YoungDiagram} (hne : μ ≠ ν) (h : ν.cells.card = μ.cells.card)
    {u : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card} (hu : u ∈ youngBlock x s μ)
    {w : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) ν.cells.card} (hw : w ∈ youngBlock x s ν) :
    u * (h ▸ w) = 0 := by
  have hw' : ∀ {n : ℕ} (h : ν.cells.card = n),
      (h ▸ w) ∈ TwoSidedIdeal.span {elementAt x s ν h} := by
    rintro _ rfl
    rwa [elementAt_self]
  have hspan : ∀ y ∈ TwoSidedIdeal.span {elementAt x s ν h}, ∀ a,
      aistonMortonElement x s μ * a * y = 0 := fun y hy => by
    induction hy using TwoSidedIdeal.span_induction with
    | mem y hy =>
      cases hy
      intro a
      rw [← elementAt_self]
      exact elementAt_mul_mul_eq_zero x s hs hne _ h a
    | zero => intro a; rw [mul_zero]
    | add y y' _ _ hy hy' => intro a; rw [mul_add, hy, hy', add_zero]
    | neg y _ hy => intro a; rw [mul_neg, hy, neg_zero]
    | left_absorb c y _ hy => intro a; rw [← mul_assoc, mul_assoc _ a c, hy]
    | right_absorb c y _ hy => intro a; rw [← mul_assoc, hy, zero_mul]
  have hall : ∀ a, u * a * (h ▸ w) = 0 := by
    induction hu using TwoSidedIdeal.span_induction with
    | mem y hy => cases hy; exact hspan _ (hw' h)
    | zero => intro a; rw [zero_mul, zero_mul]
    | add y y' _ _ hy hy' => intro a; rw [add_mul, add_mul, hy, hy', add_zero]
    | neg y _ hy => intro a; rw [neg_mul, neg_mul, hy, neg_zero]
    | left_absorb c y _ hy => intro a; rw [mul_assoc, mul_assoc, ← mul_assoc y, hy, mul_zero]
    | right_absorb c y _ hy => intro a; rw [mul_assoc y, hy]
  simpa using hall 1

/-- The sum over the two permutations of two strands in the skein algebra. -/
theorem sum_two_smul {t z : R} (c : R)  :
    ∑ π : Perm (Fin 2), (c ^ Garside.Perm.invCount π) •
        SkeinAlgebra.ofBraid t z (Hecke.positivePermBraid π) =
      1 + c • SkeinAlgebra.ofBraid t z (Braid.BraidGroup.σ (n := 2) 0) := by
  rw [show (univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide), AistonMortonSanity.positivePermBraid_one,
    Garside.Perm.invCount_one, pow_zero, one_smul, map_one,
    show Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1) = Braid.BraidGroup.σ (n := 2) 0 from
      Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1) 0,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, pow_one]

/-- On two strands the crossing commutes with everything. -/
theorem commute_crossing (t z : R) (u : SkeinAlgebra R t z 2) :
    Commute (SkeinAlgebra.ofBraid t z (Braid.BraidGroup.σ (n := 2) 0)) u := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (skeinRel R t z 2) u
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    refine Commute.map ?_ (SkeinAlgebra.ofBraid t z)
    have h : g ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := 2))) := by
      rw [Braid.BraidGroup.closure_range_σ]; exact Subgroup.mem_top g
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      rw [show i = 0 from Fin.ext (by omega)]
    | one => exact Commute.one_right _
    | mul a b _ _ ha hb => exact ha.mul_right hb
    | inv a _ ha => exact ha.inv_right
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | smul r a ha => rw [map_smul]; exact ha.smul_right r

/-- A sum of the unit and a multiple of the crossing acts by a scalar on an eigenvector. -/
theorem one_add_smul_mul {t z : R} {u : SkeinAlgebra R t z 2} (c k : R)
    (h : SkeinAlgebra.ofBraid t z (Braid.BraidGroup.σ (n := 2) 0) * u = k • u) :
    (1 + c • SkeinAlgebra.ofBraid t z (Braid.BraidGroup.σ (n := 2) 0)) * u = (1 + c * k) • u := by
  rw [add_mul, one_mul, smul_mul_assoc, h, smul_smul, add_smul, one_smul]

/-- An element on which the crossing acts by a scalar stays one under multiplication by any
element on either side. -/
theorem crossing_eigen_of_mem {x s : Rˣ} {μ : YoungDiagram} {c : R} (h2 : μ.cells.card = 2)
    (i : Fin (μ.cells.card - 1))
    (he : SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i) * aistonMortonElement x s μ =
      c • aistonMortonElement x s μ)
    {u : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card}
    (hu : u ∈ youngBlock x s μ) :
    SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i) * u = c • u := by
  have hcomm : ∀ w : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card,
      Commute (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) w := by
    clear he hu u
    revert i
    rw [h2]
    intro i w
    rw [show i = 0 from Fin.ext (by omega)]
    exact commute_crossing _ _ w
  induction hu using TwoSidedIdeal.span_induction with
  | mem y hy => cases hy; exact he
  | zero => rw [mul_zero, smul_zero]
  | add y y' _ _ hy hy' => rw [mul_add, hy, hy', smul_add]
  | neg y _ hy => rw [mul_neg, hy, smul_neg]
  | left_absorb a y _ hy => rw [← mul_assoc, (hcomm a).eq, mul_assoc, hy, mul_smul_comm]
  | right_absorb a y _ hy => rw [← mul_assoc, hy, smul_mul_assoc]

/-- On two strands the block of the row is exactly the eigenspace `x s` of the crossing, on which
`x⁻¹σ` acts as `s`. -/
theorem mem_youngBlock_row_two_iff (x s : ℚˣ)
    (u : SkeinAlgebra ℚ (↑x⁻¹ : ℚ) ((s : ℚ) - ↑s⁻¹)
      (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card)
    (i : Fin ((ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card - 1)) :
    u ∈ youngBlock x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE) ↔
      SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i) * u = (↑(x * s) : ℚ) • u := by
  obtain rfl : i = (0 : Fin 1) := Fin.ext (by have h : i.val < 1 := i.isLt; show i.val = 0; omega)
  refine ⟨crossing_eigen_of_mem
    (μ := ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE) (x := x) (s := s) (c := ((x * s : ℚˣ) : ℚ)) (by decide +kernel) _
    (AistonMortonSanity.σ_mul_aistonMortonElement_two x s),
    fun h => ?_⟩
  have hl : (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).rowLen 1 = 0 := by
    by_contra hne
    have := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    simp [mem_ofRowLens] at this
  have he : aistonMortonElement x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE) * u =
      (1 + (s : ℚ) * s) • u := by
    rw [AistonMortonSanity.aistonMortonElement_row x s _ hl]
    exact ((congrArg (fun a => a * u) (sum_two_smul _)).trans (one_add_smul_mul _ _ h)).trans
      (congrArg (fun r : ℚ => r • u) (by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp))
  have hs : (1 + (s : ℚ) * s) ≠ 0 := fun h0 => by
    nlinarith [mul_self_nonneg (s : ℚ), mul_self_nonneg ((s⁻¹ : ℚˣ) : ℚ)]
  have := TwoSidedIdeal.mul_mem_left _ (algebraMap ℚ _ (1 + (s : ℚ) * s)⁻¹) _
    (TwoSidedIdeal.mul_mem_right _ _ u
      (aistonMortonElement_mem x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE)))
  rwa [← Algebra.smul_def, he, smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-- On two strands the block of the column is exactly the eigenspace `-x s⁻¹` of the crossing, on
which `x⁻¹σ` acts as `-s⁻¹`. -/
theorem mem_youngBlock_column_two_iff (x s : ℚˣ)
    (u : SkeinAlgebra ℚ (↑x⁻¹ : ℚ) ((s : ℚ) - ↑s⁻¹)
      (ofRowLens [1, 1] (List.pairwise_cons.2 ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE).cells.card)
    (i : Fin ((ofRowLens [1, 1] (List.pairwise_cons.2
      ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE).cells.card - 1)) :
    u ∈ youngBlock x s (ofRowLens [1, 1] (List.pairwise_cons.2 ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE) ↔
      SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i) * u = (-↑(x * s⁻¹) : ℚ) • u := by
  obtain rfl : i = (0 : Fin 1) := Fin.ext (by have h : i.val < 1 := i.isLt; show i.val = 0; omega)
  refine ⟨crossing_eigen_of_mem
    (μ := ofRowLens [1, 1] (List.pairwise_cons.2 ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE)
    (x := x) (s := s) (c := -((x * s⁻¹ : ℚˣ) : ℚ)) (by decide +kernel) _
    (AistonMortonSanity.σ_mul_aistonMortonElement_one_one x s),
    fun h => ?_⟩
  have hl : (ofRowLens [1, 1] (List.pairwise_cons.2 ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE).colLen 1 = 0 := by
    by_contra hne
    have := mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
    simp [mem_ofRowLens] at this
  have he : aistonMortonElement x s (ofRowLens [1, 1] (List.pairwise_cons.2 ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE) * u =
      (1 + (↑s⁻¹ : ℚ) * ↑s⁻¹) • u := by
    rw [AistonMortonSanity.aistonMortonElement_column x s _ hl]
    exact ((congrArg (fun a => a * u) (sum_two_smul _)).trans (one_add_smul_mul _ _ h)).trans
      (congrArg (fun r : ℚ => r • u) (by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp))
  have hs : (1 + (↑s⁻¹ : ℚ) * ↑s⁻¹) ≠ 0 := fun h0 => by
    nlinarith [mul_self_nonneg (s : ℚ), mul_self_nonneg ((s⁻¹ : ℚˣ) : ℚ)]
  have := TwoSidedIdeal.mul_mem_left _ (algebraMap ℚ _ (1 + (↑s⁻¹ : ℚ) * ↑s⁻¹)⁻¹) _
    (TwoSidedIdeal.mul_mem_right _ _ u
      (aistonMortonElement_mem x s (ofRowLens [1, 1] (List.pairwise_cons.2 ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE)))
  rwa [← Algebra.smul_def, he, smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-- The block of the row of two cells is not zero, whatever the parameters. -/
theorem exists_character_ne_zero_row_two (x s : ℚˣ) :
    ∃ u ∈ youngBlock x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE), u ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_character x s (x * s)
    (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card (by
      have := x.ne_zero; have := s.ne_zero; simp; field_simp)
  have hl : (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).rowLen 1 = 0 := by
    by_contra hne
    have := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    simp [mem_ofRowLens] at this
  refine ⟨_, aistonMortonElement_mem x s _, fun h => ?_⟩
  have := congrArg χ ((sum_two_smul _).symm.trans
    ((AistonMortonSanity.aistonMortonElement_row x s _ hl).symm.trans h))
  erw [map_add, map_one, map_smul, hχ, map_zero] at this
  have hs : (1 + (s : ℚ) * s) ≠ 0 := fun h0 => by nlinarith [mul_self_nonneg (s : ℚ)]
  refine hs (Eq.trans ?_ this)
  simp only [smul_eq_mul, Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- A unit of an algebra that satisfies the skein relation gives a representation in which all
crossings act as this unit. -/
theorem exists_representation {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (x s : Kˣ) (c : Aˣ)
    (n : ℕ) (hc : (↑x⁻¹ : K) • (c : A) - (x : K) • (↑c⁻¹ : A) = ((s : K) - ↑s⁻¹) • 1) :
    ∃ Φ : SkeinAlgebra K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) n →ₐ[K] A,
      ∀ i, Φ (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := n) i)) = c := by
  let g : Braid.BraidGroup n →* A :=
    (Units.coeHom A).comp (Braid.BraidGroup.lift (n := n) (fun _ => c)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl))
  have hg : ∀ i, g (Braid.BraidGroup.σ (n := n) i) = c := fun i => by simp [g]
  refine ⟨RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K _ _ g, ?_⟩, fun i =>
    ((RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (MonoidAlgebra.lift_of _ _)).trans (hg i)⟩
  rintro _ _ ⟨i, rfl, rfl⟩
  simp only [map_sub, map_smul, MonoidAlgebra.lift_of, Ring.inverse_unit, inv_inv, map_one]
  rw [show g (Braid.BraidGroup.σ (n := n) i)⁻¹ = ((c⁻¹ : Aˣ) : A) by simp [g], hg]
  exact hc

/-- Failing example: where the algebra is not semisimple the ideal need not be a block. On two
strands and for `s² = -1` the ideal of the row is not zero, but all products in it are. -/
theorem youngBlock_row_two_mul_eq_zero {K : Type*} [Field K] (x s : Kˣ) (hs : (s : K) * s = -1) :
    youngBlock x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE) ≠ ⊥ ∧
      ∀ u ∈ youngBlock x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE),
        ∀ w ∈ youngBlock x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE), u * w = 0 := by
  have h1 := x.ne_zero
  have h2 := s.ne_zero
  have hinv : ((s⁻¹ : Kˣ) : K) = -s := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, hs, neg_neg])
  have hl : (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).rowLen 1 = 0 := by
    by_contra hne
    have := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    simp [mem_ofRowLens] at this
  have hrow := (AistonMortonSanity.aistonMortonElement_row x s _ hl).trans (sum_two_smul _)
  refine ⟨fun h => ?_, fun u hu => ?_⟩
  · let M : (Matrix (Fin 2) (Fin 2) K)ˣ :=
      ⟨(x : K) • !![(s : K), 1; 0, (s : K)], (x : K)⁻¹ • !![-(s : K), 1; 0, -(s : K)],
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ h1, one_smul, Matrix.one_fin_two]; simp [hs],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ h1, one_smul, Matrix.one_fin_two]; simp [hs]⟩
    obtain ⟨Φ, hΦ⟩ := exists_representation x s M
      (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE).cells.card (by
        rw [hinv]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [M, h1])
    have h0 : aistonMortonElement x s (ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE) = 0 :=
      (TwoSidedIdeal.mem_bot _).1 (h ▸ aistonMortonElement_mem x s _)
    have := congrArg Φ (hrow.symm.trans h0)
    erw [map_add, map_one, map_smul, hΦ, map_zero] at this
    have := congrFun (congrFun this 0) 1
    simp [M, h1, h2] at this
  · induction hu using TwoSidedIdeal.span_induction with
    | mem y hy =>
      cases hy
      intro w hw
      have hw' := crossing_eigen_of_mem
        (μ := ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE) (x := x) (s := s)
        (c := ((x * s : Kˣ) : K)) (by decide +kernel) (0 : Fin 1)
        (AistonMortonSanity.σ_mul_aistonMortonElement_two x s) hw
      refine ((congrArg (fun a => a * w) hrow).trans (one_add_smul_mul _ _ hw')).trans
        ((congrArg (fun r : K => r • w) ?_).trans (zero_smul K w))
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination hs
    | zero => intro w _; rw [zero_mul]
    | add y y' _ _ hy hy' => intro w hw; rw [add_mul, hy w hw, hy' w hw, add_zero]
    | neg y _ hy => intro w hw; rw [neg_mul, hy w hw, neg_zero]
    | left_absorb a y _ hy => intro w hw; rw [mul_assoc, hy w hw, mul_zero]
    | right_absorb a y _ hy =>
      intro w hw
      rw [mul_assoc]
      exact hy _ (TwoSidedIdeal.mul_mem_left _ _ _ hw)

/-- The block of the hook `(2, 1)` is not zero: the braid between the two orders of reading keeps
the symmetriser and the antisymmetriser from cancelling. -/
theorem youngBlock_hook_ne_bot (x s : ℚˣ) :
    ∃ u : SkeinAlgebra ℚ (↑x⁻¹ : ℚ) ((s : ℚ) - ↑s⁻¹) (ofRowLens [2, 1] (List.pairwise_cons.2
      ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE).cells.card,
      u ∈ youngBlock x s (ofRowLens [2, 1] (List.pairwise_cons.2
        ⟨by decide, List.pairwise_singleton _ 1⟩).sortedGE) ∧ u ≠ 0 := by
  refine ⟨_, aistonMortonElement_mem x s _, fun h => ?_⟩
  obtain ⟨Φ, hΦ⟩ := AistonMortonSanity.exists_hook_rep x s
  rw [h] at hΦ
  erw [map_zero] at hΦ
  have := congrFun (congrFun hΦ 1) 1
  simp at this
  have h2 : (0 : ℚ) < (s : ℚ) ^ 2 + 1 + ((s : ℚ)⁻¹) ^ 2 := by positivity
  linarith [inv_pow (s : ℚ) 2]

end

end Homfly.YoungBlockSanity

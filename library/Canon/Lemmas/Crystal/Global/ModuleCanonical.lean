/-
The canonical basis of an integrable highest weight module, from the global bases.
-/
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.RootFormGlobal
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The canonical basis of `V(λ)` from the global bases

Let `G(b)`, `b ∈ B(∞)`, be the members of Kashiwara's lower global basis of the negative part `f`,
and `v_λ` the highest weight vector of `V(λ)`.  Once Kashiwara's theorem on the global bases is
known, the vectors `G(b) • v_λ` are understood: each of them is zero or a member of the global
basis of `V(λ)`, every member of the global basis of `V(λ)` arises in this way, and from exactly
one `G(b)`.

This file draws the consequences, taking the clauses of Kashiwara's theorem as hypotheses:

* `QuantumGroup.IntegrableModule.RootForm.canonicalBasis_eq_globalBasis_of`: if Lusztig's canonical basis
  of `f` is the global basis of `f`, then the canonical basis of `V(λ)` is the global basis of
  `V(λ)`;
* `QuantumGroup.IntegrableModule.RootForm.canonical_basis_of`: Lusztig's theorem on the canonical basis
  of `V(λ)`, if moreover the global basis of `f` spans Lusztig's integral form over `ℤ[q, q⁻¹]`.
-/

namespace QuantumGroup

open scoped Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- A member `G` of the global basis of `f` acts on the highest weight vector by a member of
the global basis of `V(λ)`, or by zero. -/
theorem smul_vector_mem_globalBasis_or_eq_zero
    (hbal : Crystal.IsBalanced (rationalForm C n).toAddSubgroup (crystalLattice C n)
      (AddSubgroup.map (bar C n) (crystalLattice C n).toAddSubgroup))
    {G : LusztigAlgebraB C} (hG : G ∈ LusztigAlgebraB.globalBasis C) :
    G • vector C n ∈ globalBasis C n ∨ G • vector C n = 0 := by
  obtain ⟨hGr, hGL, hGbar, hGB⟩ := (LusztigAlgebraB.mem_globalBasis_iff C).mp hG
  have hr : G • vector C n ∈ rationalForm C n :=
    smul_vector_mem_dividedPowerSpan C n (laurentSubalgebra ℚ ℚ) hGr
  have hL : G • vector C n ∈ crystalLattice C n := (loopOutput C).smul_vector_mem hGL n
  have hbar : bar C n (G • vector C n) = G • vector C n := by
    rw [bar_smul_vector, hGbar]
  rcases (loopOutput C).mk_smul_vector_mem_or n hGB with hB | h0
  · exact Or.inl ((mem_globalBasis_iff C n).mpr ⟨hr, hL, hbar, hB⟩)
  · right
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨x, -, hx⟩ := hbal.existsUnique 0 (zero_mem _)
    have h1 := hx (G • vector C n) ⟨hr, hL, ⟨_, hL, hbar⟩, by rwa [sub_zero]⟩
    have h2 := hx 0 ⟨zero_mem _, zero_mem _, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
    rw [h1, h2]

/-- Every member of the global basis of `V(λ)` is `G • v_λ` for a member `G` of the global
basis of `f`. -/
theorem exists_smul_vector_eq_of_mem_globalBasis
    (hex : ∀ b ∈ LusztigAlgebraB.crystalImage C,
      ∃! G, G ∈ LusztigAlgebraB.globalBasis C ∧ Submodule.Quotient.mk G = b)
    (hbal : Crystal.IsBalanced (rationalForm C n).toAddSubgroup (crystalLattice C n)
      (AddSubgroup.map (bar C n) (crystalLattice C n).toAddSubgroup))
    {x : IntegrableModule.RootForm C n} (hx : x ∈ globalBasis C n) :
    ∃ G ∈ LusztigAlgebraB.globalBasis C, G • vector C n = x := by
  obtain ⟨hxr, hxL, hxbar, hxB⟩ := (mem_globalBasis_iff C n).mp hx
  obtain ⟨P, -, hPB, hPx⟩ := (loopOutput C).exists_mk_smul_vector_eq n hxB
  obtain ⟨G, ⟨hG, hGP⟩, -⟩ := hex _ hPB
  refine ⟨G, hG, ?_⟩
  have h1 : G • vector C n - x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    have h2 := (loopOutput C).smul_vector_mem_X_smul ((Submodule.Quotient.eq _).mp hGP) n
    rw [sub_smul] at h2
    have h3 := add_mem h2 ((Submodule.Quotient.eq _).mp hPx)
    rwa [sub_add_sub_cancel] at h3
  have hx0 := (mk_mem_crystalImage_iff.mp hxB).1
  rcases smul_vector_mem_globalBasis_or_eq_zero C n hbal hG with hm | h0
  · obtain ⟨y, -, hy⟩ := hbal.existsUnique x hxL
    have h2 := hy (G • vector C n) ⟨hm.1, hm.2.1, ⟨_, hm.2.1, hm.2.2.1⟩, h1⟩
    have h3 := hy x ⟨hxr, hxL, ⟨_, hxL, hxbar⟩, by rw [sub_self]; exact zero_mem _⟩
    rw [h2, h3]
  · exfalso
    apply hx0
    rw [h0, zero_sub] at h1
    have h2 := neg_mem h1
    rwa [neg_neg] at h2

/-- Two members of the global basis of `f` that act on the highest weight vector by the same
nonzero vector are equal. -/
theorem eq_of_smul_vector_eq
    (hex : ∀ b ∈ LusztigAlgebraB.crystalImage C,
      ∃! G, G ∈ LusztigAlgebraB.globalBasis C ∧ Submodule.Quotient.mk G = b)
    (hbal : Crystal.IsBalanced (rationalForm C n).toAddSubgroup (crystalLattice C n)
      (AddSubgroup.map (bar C n) (crystalLattice C n).toAddSubgroup))
    {G G' : LusztigAlgebraB C} (hG : G ∈ LusztigAlgebraB.globalBasis C)
    (hG' : G' ∈ LusztigAlgebraB.globalBasis C) (h0 : G • vector C n ≠ 0)
    (he : G • vector C n = G' • vector C n) : G = G' := by
  rcases smul_vector_mem_globalBasis_or_eq_zero C n hbal hG with hm | hz
  · have h1 : (Submodule.Quotient.mk (G • vector C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ≠ 0 := by
      rw [Ne, Submodule.Quotient.mk_eq_zero]
      exact (mk_mem_crystalImage_iff.mp (mk_mem_crystalImage_of_mem_globalBasis hm)).1
    have h2 := (loopOutput C).mk_eq_of_mk_smul_vector_eq n
      (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis hG)
      (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis hG') h1 (by rw [he])
    obtain ⟨G₀, -, hu⟩ := hex _ (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis hG)
    rw [hu G ⟨hG, rfl⟩, hu G' ⟨hG', h2.symm⟩]
  · exact absurd hz h0

/-- **The comparison for `V(λ)`.**  If Lusztig's canonical basis of `f` is Kashiwara's global
basis of `f`, then the canonical basis of `V(λ)` is the global basis of `V(λ)`. -/
theorem canonicalBasis_eq_globalBasis_of
    (hex : ∀ b ∈ LusztigAlgebraB.crystalImage C,
      ∃! G, G ∈ LusztigAlgebraB.globalBasis C ∧ Submodule.Quotient.mk G = b)
    (hbal : Crystal.IsBalanced (rationalForm C n).toAddSubgroup (crystalLattice C n)
      (AddSubgroup.map (bar C n) (crystalLattice C n).toAddSubgroup))
    (hcan : LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.globalBasis C) :
    canonicalBasis C n = globalBasis C n := by
  ext x
  constructor
  · rintro ⟨hx0, b, hb, rfl⟩
    rw [hcan] at hb
    rcases smul_vector_mem_globalBasis_or_eq_zero C n hbal hb with hm | hz
    · exact hm
    · exact absurd hz hx0
  · intro hx
    obtain ⟨G, hG, rfl⟩ := exists_smul_vector_eq_of_mem_globalBasis C n hex hbal hx
    refine ⟨?_, G, hcan ▸ hG, rfl⟩
    intro hz
    apply (mk_mem_crystalImage_iff.mp (mk_mem_crystalImage_of_mem_globalBasis hx)).1
    rw [hz]
    exact zero_mem _

/-- **Lusztig's theorem on the canonical basis of `V(λ)`**, from Kashiwara's theorem on the
global bases of `f` and of `V(λ)`, the comparison of the canonical basis `B` of `f` with the
global basis, and the fact that the global basis of `f` spans Lusztig's integral form over
`ℤ[q, q⁻¹]`: the nonzero vectors `b • v_λ`, `b ∈ B`, form a basis of `V(λ)` over `ℚ(q)` and of
the integral form of `V(λ)` over `ℤ[q, q⁻¹]`, they are fixed by the bar involution, and the
members `b` of `B` with `b • v_λ = 0` form a basis of the kernel of `u ↦ u • v_λ`. -/
theorem canonical_basis_of
    (hex : ∀ b ∈ LusztigAlgebraB.crystalImage C,
      ∃! G, G ∈ LusztigAlgebraB.globalBasis C ∧ Submodule.Quotient.mk G = b)
    (hLI : LinearIndependent (RatFunc ℚ)
      (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)))
    (hspan : Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C) = ⊤)
    (hbal : Crystal.IsBalanced (rationalForm C n).toAddSubgroup (crystalLattice C n)
      (AddSubgroup.map (bar C n) (crystalLattice C n).toAddSubgroup))
    (hLIn : LinearIndependent (RatFunc ℚ)
      (fun G : globalBasis C n => (G : IntegrableModule.RootForm C n)))
    (hspann : Submodule.span (RatFunc ℚ) (globalBasis C n) = ⊤)
    (hcan : LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.globalBasis C)
    (hZ : Submodule.span (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB.globalBasis C) =
      Subalgebra.toSubmodule (LusztigAlgebraB.integralForm C)) :
    LinearIndependent (RatFunc ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • vector C n) ∧
      Submodule.span (RatFunc ℚ)
          {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
            b • vector C n ≠ 0 ∧ x = b • vector C n} = ⊤ ∧
      LinearIndependent (laurentSubalgebra ℤ ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • vector C n) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ)
          {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
            b • vector C n ≠ 0 ∧ x = b • vector C n} = integralForm C n ∧
      (∀ b ∈ LusztigAlgebraB.canonicalBasis C, b • vector C n ≠ 0 →
        bar C n (b • vector C n) = b • vector C n) ∧
      LinearIndependent (RatFunc ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n = 0} =>
          (b : LusztigAlgebraB C)) ∧
      ∀ u : LusztigAlgebraB C, u • vector C n = 0 ↔
        u ∈ Submodule.span (RatFunc ℚ)
          {b | b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n = 0} := by
  have hset : {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
      b • vector C n ≠ 0 ∧ x = b • vector C n} = globalBasis C n := by
    rw [← canonicalBasis_eq_globalBasis_of C n hex hbal hcan]
    ext x
    constructor
    · rintro ⟨b, hb, h0, rfl⟩
      exact ⟨h0, b, hb, rfl⟩
    · rintro ⟨h0, b, hb, rfl⟩
      exact ⟨b, hb, h0, rfl⟩
  have hsub : ∀ b ∈ LusztigAlgebraB.canonicalBasis C, b ∈ LusztigAlgebraB.globalBasis C := by
    intro b hb
    rwa [← hcan]
  have hmem : ∀ b : {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0},
      (b : LusztigAlgebraB C) • vector C n ∈ globalBasis C n := by
    intro b
    rcases smul_vector_mem_globalBasis_or_eq_zero C n hbal (hsub _ b.2.1) with hm | hz
    · exact hm
    · exact absurd hz b.2.2
  have hinj : Function.Injective (fun b : {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
      (⟨(b : LusztigAlgebraB C) • vector C n, hmem b⟩ : globalBasis C n)) := by
    intro b b' hbb'
    have h1 : (b : LusztigAlgebraB C) • vector C n = (b' : LusztigAlgebraB C) • vector C n :=
      congrArg Subtype.val hbb'
    exact Subtype.ext
      (eq_of_smul_vector_eq C n hex hbal (hsub _ b.2.1) (hsub _ b'.2.1) b.2.2 h1)
  have hLI1 : LinearIndependent (RatFunc ℚ)
      (fun b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
        (b : LusztigAlgebraB C) • vector C n) := hLIn.comp _ hinj
  have hker : ∀ u ∈ Submodule.span (RatFunc ℚ)
      {b | b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n = 0}, u • vector C n = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem b hb => exact hb.2
    | zero => exact zero_smul _ _
    | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_assoc, hb, smul_zero]
  refine ⟨hLI1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hset, hspann]
  · refine hLI1.restrict_scalars ?_
    intro a b hab
    simpa [Subalgebra.smul_def] using hab
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, hb, -, rfl⟩
      have h1 : b ∈ Subalgebra.toSubmodule (LusztigAlgebraB.integralForm C) := by
        rw [← hZ]
        exact Submodule.subset_span (hsub b hb)
      exact Submodule.subset_span ⟨b, h1, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨P, hP, rfl⟩
      have hP' : P ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB.globalBasis C) := by
        rw [hZ]
        exact hP
      clear hP
      induction hP' using Submodule.span_induction with
      | mem G hG =>
        by_cases h0 : G • vector C n = 0
        · rw [h0]
          exact zero_mem _
        · exact Submodule.subset_span ⟨G, hcan.symm ▸ hG, h0, rfl⟩
      | zero =>
        rw [zero_smul]
        exact zero_mem _
      | add P Q _ _ hP hQ =>
        rw [add_smul]
        exact add_mem hP hQ
      | smul a P _ hP =>
        rw [smul_assoc]
        exact Submodule.smul_mem _ a hP
  · intro b hb _
    rw [bar_smul_vector, (hsub b hb).2.2.1]
  · refine hLI.comp (fun b : {b : LusztigAlgebraB C //
        b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n = 0} =>
      (⟨(b : LusztigAlgebraB C), hsub _ b.2.1⟩ : LusztigAlgebraB.globalBasis C)) ?_
    intro b b' hbb'
    have h1 : (b : LusztigAlgebraB C) = b' :=
      congrArg (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) hbb'
    exact Subtype.ext h1
  · intro u
    refine ⟨fun hu => ?_, hker u⟩
    have hle : Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C) ≤
        Submodule.span (RatFunc ℚ)
            {b | b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n = 0} ⊔
          Submodule.span (RatFunc ℚ) (Set.range (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
            (b : LusztigAlgebraB C))) := by
      refine Submodule.span_le.mpr ?_
      intro G hG
      by_cases h0 : G • vector C n = 0
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨hcan.symm ▸ hG, h0⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨G, hcan.symm ▸ hG, h0⟩, rfl⟩)
    have hu' : u ∈ Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp (hle hu')
    have h2 : u₂ • vector C n = 0 := by
      rw [add_smul, hker u₁ hu₁, zero_add] at hu
      exact hu
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu₂
    have h3 : Finsupp.linearCombination (RatFunc ℚ)
        (fun b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • vector C n) c = 0 := by
      have h4 : (c.sum fun b a => a • (b : LusztigAlgebraB C)) • vector C n =
          c.sum fun b a => a • ((b : LusztigAlgebraB C) • vector C n) := by
        rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun b _ => smul_assoc _ _ _
      rw [Finsupp.linearCombination_apply, ← h4]
      exact h2
    rw [linearIndependent_iff.mp hLI1 c h3, Finsupp.sum_zero_index, add_zero]
    exact hu₁

end IntegrableModule.RootForm

end QuantumGroup

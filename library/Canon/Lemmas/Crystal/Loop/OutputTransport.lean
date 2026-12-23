/-
Kashiwara's theorem on the crystal basis of `V(λ)`, for operators and a lattice given by
equations.
-/
import Canon.Lemmas.Crystal.ModuleCrystalBasis
import Canon.Lemmas.Crystal.Loop.NegativeBasis
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.Residues
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# Kashiwara's theorem on `V(λ)`, transported

The grand loop is run on the space of `V(λ)` with the operators `ẽ_i`, `f̃_i` of the quantum group
of the root lattice datum.  The statement of Kashiwara's theorem names the operators of a module
structure on the same space, and a lattice and a crystal that are defined through them.  The
theorem of this file states the conclusions of the loop for any operators `e`, `f`, any lattice
`L₀` and any set `B₀` of classes that are equal to those of the loop, and for any family of
subspaces that is coarser than the parts `V(λ)_{λ - ν}`; the equations are then proved once,
for the data of the statement.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.crystal_theorem_of_eq`: the crystal basis
  `(L(λ), B(λ))` of `V(λ)`, its normalisation, its uniqueness and the map from `B(∞)`, for
  operators, a lattice and a set of classes given by equations.
-/

namespace QuantumGroup

open scoped Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- The statements of Kashiwara's theorem on the module `V(λ)`, from the output of the grand
loop: for operators `e`, `f` equal to Kashiwara's operators `ẽ_i`, `f̃_i` of `V(λ)`, a lattice `L₀`
equal to the span of the vectors `f_{i₁} ⋯ f_{iᵣ} v_λ`, the set `B₀` of their nonzero classes in
`L₀ / q L₀`, and any family of subspaces `W'` such that every part `V(λ)_{λ - ν}` lies in one of
them.  The pair `(L₀, B₀)` is a crystal basis for `e`, `f` and `W'`; `L₀` and `B₀` decompose
along the parts `V(λ)_{λ - ν}`; `c v_λ` lies in `L₀` exactly when `c` has no pole at `0`, and the
class of `v_λ` is in `B₀`; a crystal basis `(L, B)` for `e`, `f`, `W'` with the class of `v_λ` in
`B` is `(L₀, B₀)`; `L₀` is the image of `L(∞)` under `P ↦ P • v_λ`, this map commutes with the
operators `f̃_i` modulo `q L₀`, and the map that it induces from `L(∞) / q L(∞)` to `L₀ / q L₀`
carries `B(∞)` onto `B₀ ∪ {0}`, bijectively on the members with nonzero image, and commutes with
the operators `f̃_i`, and with `ẽ_i` on the members of `B(∞)` with nonzero image. -/
theorem LoopOutput.crystal_theorem_of_eq [Nonempty I] (h : LoopOutput C) (n : I → ℕ)
    {e f : I → Module.End (RatFunc ℚ) (RootForm C n)}
    (he : e = kashiwaraE C n) (hf : f = kashiwaraF C n)
    {ω' : Type*} {W' : ω' → Submodule (RatFunc ℚ) (RootForm C n)}
    (hW : ∀ ν, ∃ μ', weightSpace C n ν ≤ W' μ')
    (L₀ : Submodule Crystal.regularAtZero (RootForm C n))
    (hL₀ : L₀ = Submodule.span Crystal.regularAtZero
      (Set.range fun l : List I => (l.map f).prod (vector C n)))
    (B₀ : Set (↥L₀ ⧸ Submodule.comap L₀.subtype ((RatFunc.X : RatFunc ℚ) • L₀)))
    (hB₀ : B₀ = {b | b ≠ 0 ∧ ∃ l : List I, ∃ x : L₀,
      (x : RootForm C n) = (l.map f).prod (vector C n) ∧ Submodule.Quotient.mk x = b}) :
    Crystal.IsCrystalBasis W' e f L₀ (Crystal.toAmbient L₀ '' B₀) ∧
      (∀ x ∈ L₀, ∃ (s : Finset (I →₀ ℕ)) (P : (I →₀ ℕ) → LusztigAlgebraB C),
        (∀ ν ∈ s, P ν ∈ LusztigAlgebraB.weightSpace C ν ∧ P ν • vector C n ∈ L₀) ∧
          x = ∑ ν ∈ s, P ν • vector C n) ∧
      (∀ b ∈ B₀, ∃ ν, ∃ P ∈ LusztigAlgebraB.weightSpace C ν, ∃ y : L₀,
        (y : RootForm C n) = P • vector C n ∧ Submodule.Quotient.mk y = b) ∧
      (∀ c : RatFunc ℚ, c • vector C n ∈ L₀ ↔ c ∈ Crystal.regularAtZero) ∧
      (∃ u : L₀, (u : RootForm C n) = vector C n ∧ Submodule.Quotient.mk u ∈ B₀) ∧
      (∀ (L : Submodule Crystal.regularAtZero (RootForm C n))
          (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))),
        Crystal.IsCrystalBasis W' e f L (Crystal.toAmbient L '' B) →
          (∃ u : L, (u : RootForm C n) = vector C n ∧ Submodule.Quotient.mk u ∈ B) →
          L = L₀ ∧ ∀ (x : L) (y : L₀), (x : RootForm C n) = y →
            (Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ B₀)) ∧
      (∀ y : RootForm C n, y ∈ L₀ ↔
        ∃ P ∈ LusztigAlgebraB.crystalLattice C, P • vector C n = y) ∧
      (∀ (i : I), ∀ P ∈ LusztigAlgebraB.crystalLattice C,
        LusztigAlgebraB.kashiwaraF C i P • vector C n - f i (P • vector C n) ∈
          (RatFunc.X : RatFunc ℚ) • L₀) ∧
      ∃ π : (↥(LusztigAlgebraB.crystalLattice C) ⧸
          Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
            ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) →
          (↥L₀ ⧸ Submodule.comap L₀.subtype ((RatFunc.X : RatFunc ℚ) • L₀)),
        (∀ (P : LusztigAlgebraB.crystalLattice C) (y : L₀),
          (y : RootForm C n) = (P : LusztigAlgebraB C) • vector C n →
            π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y) ∧
        π '' LusztigAlgebraB.crystal C = B₀ ∪ {0} ∧
        Set.BijOn π {b | b ∈ LusztigAlgebraB.crystal C ∧ π b ≠ 0} B₀ ∧
        (∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C) (y y' : L₀),
          (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraF C i P →
          (y' : RootForm C n) = f i y →
          π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
          π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y') ∧
        ∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C) (y y' : L₀),
          Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystal C →
          π (Submodule.Quotient.mk P) ≠ 0 →
          (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraE C i P →
          (y' : RootForm C n) = e i y →
          π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
          π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y' := by
  subst he hf hL₀ hB₀
  have hold := h.crystal_basis_existence_uniqueness
  refine ⟨?_, fun _ hx => h.exists_sum_smul_vector n hx,
      fun _ hb => h.exists_smul_vector_of_mem_crystal n hb,
      ratFunc_smul_vector_mem_crystalLattice_iff C n,
      ⟨⟨vector C n, vector_mem_crystalLattice C n⟩, rfl,
        (mk_mem_crystal_iff C n _).mpr (mk_vector_mem_crystalImage C n)⟩,
      fun _ _ hLB hB => eq_crystalLattice_of_image_toAmbient n (h.basis n) hLB hB,
      (hold.2.2 n).2.2.1, (hold.2.2 n).2.2.2.1, ?_⟩
  · have := (h.basis n).mono_weight hW
    rwa [← image_toAmbient_crystal] at this
  obtain ⟨π, hπ, hinto, honto, hzero, hinj, hf, he⟩ := h.exists_inducedMap n
  refine ⟨π, hπ, Set.ext fun y => ⟨?_, ?_⟩, ⟨fun b hb => (hinto b hb.1).resolve_right hb.2,
    fun b hb b' hb' hbb' => hinj b hb.1 b' hb'.1 hb.2 hbb', fun y hy => ?_⟩, hf, he⟩
  · rintro ⟨b, hb, rfl⟩
    exact hinto b hb
  · rintro (hy | hy)
    · exact honto y hy
    · obtain ⟨b, hb, hb0⟩ := hzero.mpr ‹_›
      exact ⟨b, hb, hb0.trans hy.symm⟩
  · obtain ⟨b, hb, rfl⟩ := honto y hy
    exact ⟨b, ⟨hb, hy.1⟩, rfl⟩

end IntegrableModule.RootForm

end QuantumGroup

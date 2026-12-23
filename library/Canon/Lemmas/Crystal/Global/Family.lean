/-
Global bases as families indexed by the crystals.
-/
import Canon.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.TorusGlobal

/-!
# Global bases as families indexed by the crystals

Kashiwara's theorem on global bases is first obtained for the global bases as sets
(`QuantumGroup.global_basis_sets`).  A set `S` of elements of a lattice `L`, cut out by a
condition on the elements of `L` and by the condition that the class in `L / q L` belongs to `B`,
in which every member of `B` is the class of exactly one member, is the set of the values of a
family indexed by `B` (`Crystal.exists_family_of_existsUnique`).
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- Let `S` be the set of the elements `G` of a lattice `L` that satisfy a condition `p` and have
their class in `L / q L` in a set `B`.  If every `b` in `B` is the class of exactly one member of
`S`, then the members of `S` form a family `G b`, `b ∈ B`, without repetition, in which `G b` is
the only element of `L` with the condition `p` and the class `b`. -/
theorem exists_family_of_existsUnique {L : Submodule regularAtZero V}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    {S : Set V} {p : L → Prop}
    (hS : ∀ x, x ∈ S ↔ ∃ G : L, (G : V) = x ∧ p G ∧ Submodule.Quotient.mk G ∈ B)
    (hex : ∀ b ∈ B, ∃! G : L, (G : V) ∈ S ∧ Submodule.Quotient.mk G = b) :
    ∃ G : B → L,
      (∀ b : B, (p (G b) ∧ Submodule.Quotient.mk (G b) = b.1) ∧
        ∀ G' : L, p G' → Submodule.Quotient.mk G' = b.1 → G' = G b) ∧
      Set.range (fun b => (G b : V)) = S ∧ Function.Injective fun b => (G b : V) := by
  choose G hG huniq using fun b : B => hex b.1 b.2
  refine ⟨G, fun b => ⟨⟨?_, (hG b).2⟩, fun G' hp hb => ?_⟩, ?_, fun b b' hbb' => ?_⟩
  · obtain ⟨G₀, hG₀, hp, -⟩ := (hS _).mp (hG b).1
    rwa [Subtype.ext hG₀] at hp
  · exact huniq b G' ⟨(hS _).mpr ⟨G', rfl, hp, hb ▸ b.2⟩, hb⟩
  · ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact (hG b).1
    · intro hx
      obtain ⟨G₀, rfl, hp, hb⟩ := (hS x).mp hx
      exact ⟨⟨_, hb⟩, congrArg Subtype.val (huniq ⟨_, hb⟩ G₀ ⟨hx, rfl⟩).symm⟩
  · have h := congrArg (Submodule.Quotient.mk (p := Submodule.comap L.subtype
      ((RatFunc.X : RatFunc ℚ) • L))) (Subtype.ext hbb' : G b = G b')
    rw [(hG b).2, (hG b').2] at h
    exact Subtype.ext h

end Crystal

namespace QuantumGroup

open scoped Pointwise

/-- Kashiwara's theorem on global bases, for the global bases as sets: the triples of the negative
part and of every integrable highest weight module `V(lam)` are balanced; every member of `B(∞)`
and of `B(lam)` is the class of exactly one member of the global basis; and the global bases are
bases of the forms over `ℚ[q, q⁻¹]` and of the negative part and of `V(lam)` over `ℚ(q)`. -/
theorem global_basis_sets {I : Type*} (C : CartanDatum I) :
    Crystal.IsBalanced
        (Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C)).toAddSubgroup
        (LusztigAlgebraB.crystalLattice C)
        (AddSubgroup.map (LusztigAlgebraB.bar C).toAddMonoidHom
          (LusztigAlgebraB.crystalLattice C).toAddSubgroup) ∧
      (∀ b ∈ LusztigAlgebraB.crystal C, ∃! G : LusztigAlgebraB.crystalLattice C,
        (G : LusztigAlgebraB C) ∈ LusztigAlgebraB.globalBasis C ∧ Submodule.Quotient.mk G = b) ∧
      LinearIndependent
        (laurentSubalgebra ℚ ℚ)
        (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ)
          (LusztigAlgebraB.globalBasis C) =
        Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ∧
      LinearIndependent (RatFunc ℚ)
        (fun G : LusztigAlgebraB.globalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C) = ⊤ ∧
      ∀ (P : Type*) [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam),
        Crystal.IsBalanced
            (IntegrableModule.rationalForm W lam hlam).toAddSubgroup
            (IntegrableModule.crystalLattice W lam hlam)
            (AddSubgroup.map (IntegrableModule.bar W lam hlam)
              (IntegrableModule.crystalLattice W lam hlam).toAddSubgroup) ∧
          (∀ b ∈ IntegrableModule.crystal W lam hlam,
            ∃! G : IntegrableModule.crystalLattice W lam hlam,
              (G : IntegrableModule W lam hlam) ∈ IntegrableModule.globalBasis W lam hlam ∧
                Submodule.Quotient.mk G = b) ∧
          LinearIndependent
            (laurentSubalgebra ℚ ℚ)
            (fun G : IntegrableModule.globalBasis W lam hlam => (G : IntegrableModule W lam hlam)) ∧
          Submodule.span
              (laurentSubalgebra ℚ ℚ)
              (IntegrableModule.globalBasis W lam hlam) =
            IntegrableModule.rationalForm W lam hlam ∧
          LinearIndependent (RatFunc ℚ)
            (fun G : IntegrableModule.globalBasis W lam hlam => (G : IntegrableModule W lam hlam)) ∧
          Submodule.span (RatFunc ℚ) (IntegrableModule.globalBasis W lam hlam) = ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
      (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
      (IntegrableModule.RootForm.globalInv C)
  refine ⟨h1, fun b hb => ?_, h3, h4, h5, h6, fun P _ W lam hlam => ?_⟩
  · refine Crystal.existsUnique_mk_eq_of_image_toAmbient (fun G hG => hG.2.1) ?_ hb
    rw [LusztigAlgebraB.image_toAmbient_crystal]
    exact h2
  · obtain ⟨k1, k2, k3⟩ := h7 (IntegrableModule.labels W lam)
    have k2' : ∀ b ∈ IntegrableModule.RootForm.crystal C (IntegrableModule.labels W lam),
        ∃! G : IntegrableModule.RootForm.crystalLattice C (IntegrableModule.labels W lam),
          (G : IntegrableModule.RootForm C (IntegrableModule.labels W lam)) ∈
              IntegrableModule.RootForm.globalBasis C (IntegrableModule.labels W lam) ∧
            Submodule.Quotient.mk G = b := fun b hb => by
      refine Crystal.existsUnique_mk_eq_of_image_toAmbient (fun G hG => hG.2.1) ?_ hb
      rw [IntegrableModule.RootForm.image_toAmbient_crystal]
      exact k2
    rw [IntegrableModule.globalBasis_eq]
    refine ⟨?_, ?_, k3⟩
    · rw [IntegrableModule.crystalLattice_eq]
      exact k1
    · exact IntegrableModule.crystal_induction W lam hlam
        (motive := fun L B => ∀ b ∈ B, ∃! G : L,
          (G : IntegrableModule W lam hlam) ∈
              IntegrableModule.RootForm.globalBasis C (IntegrableModule.labels W lam) ∧
            Submodule.Quotient.mk G = b) k2'

end QuantumGroup

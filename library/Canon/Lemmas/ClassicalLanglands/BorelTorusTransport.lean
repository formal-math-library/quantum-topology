/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BorelTorus

/-!
# Renaming the characters of a torus

An isomorphism `f : X' ≃ X` of lattices turns a Borel subgroup and a torus with character lattice
`X` into the same subgroups with character lattice `X'`.

## Main definitions

* `HopfAlgebra.BorelTorus.comapLattice`: the renamed Borel subgroup and torus.
-/

noncomputable section

universe u

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ X']
  [Module.Finite ℤ X'] in
/-- Renaming characters along an isomorphism and back does nothing. -/
theorem mapDomain_mapDomain_symm (f : X' ≃ₗ[ℤ] X) (z : AddMonoidAlgebra k X) :
    AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom
      (AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom z) = z := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single x c => simp

variable (P : BorelTorus k H X) (f : X' ≃ₗ[ℤ] X)

omit [Module.Free ℤ X'] [Module.Finite ℤ X'] in
/-- Renaming the characters does not change the torus as a subgroup. -/
theorem ker_comp_torus :
    RingHom.ker (((AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom).comp P.torus :
        H →ₐc[k] AddMonoidAlgebra k X') : H →ₐ[k] AddMonoidAlgebra k X') =
      RingHom.ker (P.torus : H →ₐ[k] AddMonoidAlgebra k X) := by
  ext a
  rw [RingHom.mem_ker, RingHom.mem_ker]
  show AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom (P.torus a) = 0 ↔ P.torus a = 0
  constructor
  · intro h
    rw [← mapDomain_mapDomain_symm f (P.torus a), h, map_zero]
  · intro h
    rw [h, map_zero]

/-- The same Borel subgroup and torus, with the characters renamed along `f`. -/
def comapLattice : BorelTorus k H X' where
  borel := P.borel
  torus := (AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom).comp P.torus
  radical := P.radical
  torus_surjective y := by
    obtain ⟨a, ha⟩ := P.torus_surjective (AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom y)
    refine ⟨a, ?_⟩
    show AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom (P.torus a) = y
    rw [ha]
    simpa using mapDomain_mapDomain_symm f.symm y
  borel_le_ker_torus := by
    rw [ker_comp_torus]
    exact P.borel_le_ker_torus
  isBorel := P.isBorel
  isMaximalTorus := by
    rw [ker_comp_torus]
    exact P.isMaximalTorus
  isUnipotentRadical := P.isUnipotentRadical

/-- The points of the renamed torus. -/
theorem comapLattice_torusPoint (s : Multiplicative X' →* k) :
    (P.comapLattice f).torusPoint s =
      P.torusPoint (s.comp f.symm.toAddMonoidHom.toMultiplicative) := by
  ext a
  show AddMonoidAlgebra.lift k k X' s
      (AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom (P.torus a)) =
    AddMonoidAlgebra.lift k k X _ (P.torus a)
  induction P.torus a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x c => simp

/-- The weight spaces of the renamed torus. -/
theorem comapLattice_weightSpace (χ : X') :
    (P.comapLattice f).weightSpace χ = P.weightSpace (f χ) := by
  ext ξ
  rw [mem_weightSpace, mem_weightSpace]
  constructor
  · intro h s
    have := h (s.comp f.toAddMonoidHom.toMultiplicative)
    rw [comapLattice_torusPoint] at this
    have e : (s.comp f.toAddMonoidHom.toMultiplicative).comp
        f.symm.toAddMonoidHom.toMultiplicative = s := by
      ext x
      simp
    rw [e] at this
    simpa using this
  · intro h s
    rw [comapLattice_torusPoint]
    simpa using h (s.comp f.symm.toAddMonoidHom.toMultiplicative)

/-- The positive roots of the renamed torus. -/
theorem comapLattice_positiveRoots :
    (P.comapLattice f).positiveRoots = f ⁻¹' P.positiveRoots := by
  ext χ
  simp only [positiveRoots, Set.mem_preimage, Set.mem_ofPred_eq, comapLattice_weightSpace,
    ne_eq, EmbeddingLike.map_eq_zero_iff]
  rfl

/-- The roots of the renamed torus. -/
theorem comapLattice_roots : (P.comapLattice f).roots = f ⁻¹' P.roots := by
  ext χ
  simp only [roots, Set.mem_preimage, Set.mem_ofPred_eq, comapLattice_weightSpace, ne_eq,
    EmbeddingLike.map_eq_zero_iff]

end HopfAlgebra.BorelTorus

end

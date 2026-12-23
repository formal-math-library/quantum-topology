/-
Torsions of based complexes given by matrices and of complexes of vector spaces with bases.
-/
import Canon.Lemmas.Torsion.Unique
import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Canon.Torsion.Acyclic
import Canon.Torsion.SignRefined

/-!
# Torsions of based complexes given by matrices

A based chain complex of the other part of the library is a family of matrices. For a chain complex `C` of
vector spaces with bases `c i` in which the differentials have these matrices, the homology and
the torsions of the two complexes agree.

## Main definitions

In the namespace `Canon.BasedChainComplex.Coordinates`:

* `cyclesEquiv`: cycles in coordinates are cycles of `C`.
* `homologyEquiv`: homology in coordinates is the homology of `C`.

## Main results

* `acyclic_iff`: both are acyclic, or neither is.
* `torsion_map`: the torsions agree for corresponding bases of the
  homology.
* `acyclicTorsion_eq`: the torsions of acyclic complexes agree.
-/

open CategoryTheory Module

noncomputable section

namespace Canon.BasedChainComplex.Coordinates

universe u v

variable {F : Type u} [Field F] {B : BasedChainComplex F} {C : ChainComplex (ModuleCat.{v} F) ℕ}
  {c : ∀ i, Module.Basis (Fin (B.rank i)) F (C.X i)}
  (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, B.differential i k j • c i k)

include hd

/-- The differential of `C` in coordinates is given by the matrices. -/
theorem d_equivFun_symm (i : ℕ) (x : B.Chains (i + 1)) :
    (C.d (i + 1) i).hom ((c (i + 1)).equivFun.symm x) = (c i).equivFun.symm (B.d i x) := by
  rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, hd, Finset.smul_sum, smul_smul, d, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- The vectors with coordinates in the cycles are the cycles of `C`. -/
theorem map_cycles (i : ℕ) :
    (B.cycles i).map ((c i).equivFun.symm : B.Chains i →ₗ[F] C.X i) =
      LinearMap.range (C.iCycles i).hom := by
  cases i with
  | zero =>
    rw [Torsion.range_iCycles_zero]
    change Submodule.map _ ⊤ = ⊤
    rw [Submodule.map_top, LinearEquiv.range]
  | succ i =>
    rw [Torsion.range_iCycles_succ]
    ext x
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearMap.mem_ker]
    change B.d i ((c (i + 1)).equivFun x) = 0 ↔ _
    conv_rhs => rw [← (c (i + 1)).equivFun.symm_apply_apply x, d_equivFun_symm hd i]
    rw [LinearEquiv.map_eq_zero_iff]

/-- Cycles in coordinates are the cycles of `C`. -/
def cyclesEquiv (i : ℕ) : B.cycles i ≃ₗ[F] C.cycles i :=
  ((c i).equivFun.symm.submoduleMap (B.cycles i)).trans
    ((LinearEquiv.ofEq _ _ (map_cycles hd i)).trans
      (LinearEquiv.ofInjective (C.iCycles i).hom (Torsion.iCycles_injective C i)).symm)

/-- A cycle in coordinates goes to the vector with these coordinates. -/
theorem iCycles_cyclesEquiv (i : ℕ) (z : B.cycles i) :
    (C.iCycles i).hom (cyclesEquiv hd i z) = (c i).equivFun.symm (z : B.Chains i) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (C.iCycles i).hom (Torsion.iCycles_injective C i)).apply_symm_apply
      (LinearEquiv.ofEq _ _ (map_cycles hd i) ((c i).equivFun.symm.submoduleMap (B.cycles i) z)))

/-- The class of a cycle vanishes exactly when its coordinates form a boundary. -/
theorem homologyπ_cyclesEquiv_eq_zero_iff (i : ℕ) (z : B.cycles i) :
    (C.homologyπ i).hom (cyclesEquiv hd i z) = 0 ↔ (z : B.Chains i) ∈ B.boundaries i := by
  rw [Torsion.homologyπ_eq_zero_iff, iCycles_cyclesEquiv]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := (c (i + 1)).equivFun.symm.surjective x
    rw [d_equivFun_symm hd] at hx
    exact ⟨y, (c i).equivFun.symm.injective hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨(c (i + 1)).equivFun.symm y, by rw [d_equivFun_symm hd, hy]⟩

/-- Homology in coordinates is the homology of `C`. -/
def homologyEquiv (i : ℕ) : B.Homology i ≃ₗ[F] C.homology i :=
  (Submodule.quotEquivOfEq _
      (LinearMap.ker ((C.homologyπ i).hom ∘ₗ (cyclesEquiv hd i).toLinearMap))
      (by
        ext z
        exact (homologyπ_cyclesEquiv_eq_zero_iff hd i z).symm)).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((Torsion.homologyπ_surjective C i).comp (cyclesEquiv hd i).surjective))

/-- The class of a cycle in coordinates goes to the class of the cycle. -/
theorem homologyEquiv_homologyMk (i : ℕ) (z : B.cycles i) :
    homologyEquiv hd i (B.homologyMk i z) = (C.homologyπ i).hom (cyclesEquiv hd i z) :=
  rfl

/-- The complex is acyclic exactly when the complex of coordinates is. -/
theorem acyclic_iff : C.Acyclic ↔ B.IsAcyclic :=
  ⟨fun h i =>
    haveI := Torsion.subsingleton_homology_of_acyclic C h i
    (homologyEquiv hd i).injective.subsingleton,
    fun h => Torsion.acyclic_of_subsingleton_homology C fun i =>
      haveI := h i
      (homologyEquiv hd i).symm.injective.subsingleton⟩

/-- For corresponding bases of the homology the torsions agree. -/
theorem torsion_map (hb : B.HomologyBasis) :
    Torsion.torsion C c (fun i => (hb i).map (homologyEquiv hd i)) = B.torsion hb := by
  let A := (B.nonempty_adaptedLifts hb).some
  let b : ∀ i, Fin (B.prevRank i) → C.X i := fun i x => (c i).equivFun.symm (A.prevLift i x)
  let z : ∀ i, Fin (B.betti i) → C.cycles i := fun i j => cyclesEquiv hd i (A.cycle i j)
  have hbd : ∀ i, Torsion.boundarySeq C b (i + 1) i =
      ((c i).equivFun.symm : B.Chains i →ₗ[F] C.X i) ∘ fun x => B.d i (A.lift i x) :=
    fun i => funext fun x => d_equivFun_symm hd i _
  have hs : Torsion.IsSplitting C (fun i => (hb i).map (homologyEquiv hd i)) b z := by
    refine ⟨rfl, fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · rw [hbd i]
      have hli : LinearIndependent F fun x => B.d i (A.lift i x) := by
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, A.span_lift i,
          Fintype.card_fin]
        rfl
      exact hli.map' _ (LinearEquiv.ker _)
    · have hle : LinearMap.range (C.d (i + 1) i).hom ≤
          (Submodule.span F (Set.range fun x => B.d i (A.lift i x))).map
            ((c i).equivFun.symm : B.Chains i →ₗ[F] C.X i) := by
        rw [A.span_lift i]
        rintro _ ⟨y, rfl⟩
        obtain ⟨y, rfl⟩ := (c (i + 1)).equivFun.symm.surjective y
        exact ⟨B.d i y, LinearMap.mem_range_self _ y, (d_equivFun_symm hd i y).symm⟩
      rw [Submodule.map_span, ← Set.range_comp] at hle
      rw [hbd i]
      exact hle
    · rw [Basis.map_apply, ← A.homologyMk_cycle i j, homologyEquiv_homologyMk]
  have hvec : ∀ i (p : Fin (B.boundaryRank i + B.betti i + B.prevRank i)),
      Torsion.juxtaposed C b z (i + 1) i p = (c i).equivFun.symm (A.vec i
        (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _) (finSumFinEquiv.symm p))) := by
    intro i p
    have hjux : Torsion.juxtaposed C b z (i + 1) i = Fin.append
        (Fin.append (fun x => (c i).equivFun.symm (B.d i (A.lift i x)))
          fun j => (c i).equivFun.symm (A.cycle i j : B.Chains i))
        fun x => (c i).equivFun.symm (A.prevLift i x) :=
      congrArg₂ Fin.append (congrArg₂ Fin.append (hbd i)
        (funext fun j => iCycles_cyclesEquiv hd i (A.cycle i j))) rfl
    refine (congrFun hjux p).trans ?_
    induction p using Fin.addCases with
    | left p => induction p using Fin.addCases <;> simp [AdaptedLifts.vec]
    | right p => simp [AdaptedLifts.vec]
  have hdet : ∀ i,
      Torsion.bracket (c i) (Torsion.juxtaposed C b z (i + 1) i) = (A.matrix i).det := by
    intro i
    have hcard : B.rank i = B.prevRank (i + 1) + B.betti i + B.prevRank i := B.rank_eq i
    rw [Torsion.bracket, dif_pos hcard, Basis.det_apply, ← Matrix.det_transpose (A.matrix i)]
    congr 1
    ext k j
    rw [Basis.toMatrix_apply, ← Basis.equivFun_apply, Function.comp_apply]
    refine (congrArg (fun v => (c i).equivFun v k) (hvec i (Fin.cast (B.rank_eq i) j))).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [Torsion.torsion_eq_prod hs c B.length B.rank_eq_zero]
  exact Finset.prod_congr rfl fun i _ => by rw [hdet i]

/-- The torsions of acyclic complexes agree. -/
theorem acyclicTorsion_eq (h : B.IsAcyclic) : Torsion.acyclicTorsion C c = h.torsion := by
  have hC := (acyclic_iff hd).2 h
  have key : ∀ {k : ℕ → ℕ}, (∀ i, k i = B.betti i) →
      ∀ h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i),
        Torsion.torsion C c h' = h.torsion := by
    intro k hk h'
    obtain rfl : k = B.betti := funext hk
    have heq : h' = fun i => (h.homologyBasis i).map (homologyEquiv hd i) := funext fun i =>
      Basis.eq_of_apply_eq fun j => absurd j.pos (by simp [betti_eq_zero h i])
    rw [heq, torsion_map hd]
    rfl
  rw [Torsion.acyclicTorsion, dif_pos hC]
  exact key (fun i => (betti_eq_zero h i).symm) _

end Canon.BasedChainComplex.Coordinates

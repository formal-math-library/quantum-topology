import Canon.Bridge.Proofs.Hyperbolic.FillingVolumes
import Canon.Lemmas.Manifold3.FillingInterior
import Canon.Manifold3.BoundarySlope

/-!
# Dehn surgery from a truncation

Let the fillings of a manifold `M` along curves on its boundary tori be, up to their boundaries,
fillings of a horoball truncation of a complete hyperbolic structure with the same coefficients.
Then all but finitely many coefficients on each torus give hyperbolic fillings and, for one
torus, the volumes of the fillings are smaller than, and tend to, the volume of the structure.

## Main results

* `Hyperbolic.exists_finite_exceptional_slopes_of_truncation`
* `Hyperbolic.dehnFilling_oneCusp_of_truncation`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups Manifold

universe u

namespace Hyperbolic

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}
  (T : Manifold3.BoundaryTori M k) {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {M₀ : Type} [TopologicalSpace M₀] {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ}
  {j : M₀ → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : Fin k → Canon.Torus → M₀}
  (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
  (hlift : ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ),
    Canon.UpperHalfSpace3.toIsometryEquiv A = γ.1)
  (hfill : ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ), (∀ i ∈ J, IsCoprime (d i).1 (d i).2) →
    ∀ (Y : Type u) [TopologicalSpace Y],
      Manifold3.IsDehnFilling M (fun i : J => range (T.torus i))
        (fun i => T.curve i (d i).1 (d i).2) Y →
      ∃ (d' : Fin k → Canon.PrimitiveSurgeryCoefficient) (N : Type) (_ : TopologicalSpace N),
        (∀ i ∈ J, ∃ pq, d' i = some pq) ∧ (∀ i pq, d' i = some pq → i ∈ J ∧ pq.1 = d i) ∧
        Canon.IsDehnFillingWithPrimitiveCoefficients e d' N ∧
        Nonempty (↥(TopManifold.boundary 3 Y)ᶜ ≃ₜ Canon.manifoldInterior 3 N))

include H hlift hfill

/-- All but finitely many coefficients on each torus give fillings with complete structures of
finite volume, when the fillings are fillings of a truncation. -/
theorem exists_finite_exceptional_slopes_of_truncation :
    ∃ E : Fin k → Finset (ℤ × ℤ),
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ),
        (∀ i ∈ J, IsCoprime (d i).1 (d i).2 ∧ d i ∉ E i) →
        ∀ (Y : Type u) [TopologicalSpace Y],
          Manifold3.IsDehnFilling M (fun i : J => range (T.torus i))
            (fun i => T.curve i (d i).1 (d i).2) Y →
          ∃ S' : CompleteStructure ↥(TopManifold.boundary 3 Y)ᶜ, S'.volume < ⊤ := by
  obtain ⟨E, hE⟩ := CompleteStructure.exists_finset_filling H hlift one_pos
  refine ⟨E, fun J d hd Y _ hY => ?_⟩
  obtain ⟨d', N, _, -, hd', hN, ⟨φ⟩⟩ := hfill J d (fun i hi => (hd i hi).1) Y hY
  obtain ⟨⟨S'⟩, hS'⟩ := hE d' (fun i pq hi => by
    obtain ⟨hiJ, heq⟩ := hd' i pq hi
    exact heq ▸ (hd i hiJ).2) N hN φ
  exact ⟨S', (hS' S').1⟩

end Hyperbolic

namespace Hyperbolic

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : Manifold3.BoundaryTori M 1) {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {M₀ : Type} [TopologicalSpace M₀] {g : Fin 1 → SL(2, ℂ)} {h : Fin 1 → ℝ} {a b : Fin 1 → ℂ}
  {j : M₀ → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : Fin 1 → Canon.Torus → M₀}
  (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
  (hlift : ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ),
    Canon.UpperHalfSpace3.toIsometryEquiv A = γ.1)
  (hfill : ∀ (J : Set (Fin 1)) (d : Fin 1 → ℤ × ℤ), (∀ i ∈ J, IsCoprime (d i).1 (d i).2) →
    ∀ (Y : Type u) [TopologicalSpace Y],
      Manifold3.IsDehnFilling M (fun i : J => range (T.torus i))
        (fun i => T.curve i (d i).1 (d i).2) Y →
      ∃ (d' : Fin 1 → Canon.PrimitiveSurgeryCoefficient) (N : Type) (_ : TopologicalSpace N),
        (∀ i ∈ J, ∃ pq, d' i = some pq) ∧ (∀ i pq, d' i = some pq → i ∈ J ∧ pq.1 = d i) ∧
        Canon.IsDehnFillingWithPrimitiveCoefficients e d' N ∧
        Nonempty (↥(TopManifold.boundary 3 Y)ᶜ ≃ₜ Canon.manifoldInterior 3 N))

include hfill

/-- A filling of the only torus, with the data that it gets from the truncation. -/
theorem exists_coefficients_of_filling {p q : ℤ} (hpq : IsCoprime p q) {Y : Type u}
    [TopologicalSpace Y]
    (hY : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 p q) Y) :
    CompactSpace Y ∧ ∃ (d : Fin 1 → Canon.PrimitiveSurgeryCoefficient) (N : Type)
      (_ : TopologicalSpace N), (∀ i, (d i).isSome) ∧ (∀ i pq, d i = some pq → pq.1 = (p, q)) ∧
        Canon.IsDehnFillingWithPrimitiveCoefficients e d N ∧
        Nonempty (Y ≃ₜ Canon.manifoldInterior 3 N) := by
  have hJ : Manifold3.IsDehnFilling M (fun i : (univ : Set (Fin 1)) => range (T.torus i))
      (fun i => T.curve i p q) Y := by
    have h1 := (Manifold3.isDehnFilling_comp_equiv_iff (N := M) (M := Y)
      (T := fun _ : Unit => range (T.torus 0)) (c := fun _ => T.curve 0 p q)
      ((Equiv.Set.univ (Fin 1)).trans finOneEquiv)).2 hY
    convert h1 using 2 with i i <;> rw [Subsingleton.elim (i : Fin 1) 0]
  obtain ⟨d, N, _, hd, hd', hN, ⟨φ⟩⟩ := hfill univ (fun _ => (p, q)) (fun _ _ => hpq) Y hJ
  obtain ⟨ψ⟩ := hY.nonempty_homeomorph_compl_boundary (by
    rw [iUnion_const, ← T.iUnion_range_eq_boundary]
    exact (ciSup_unique (s := fun i => range (T.torus i))).symm)
  obtain ⟨-, -, f, g, hf, hg, -, hcov, -⟩ := hY
  refine ⟨⟨hcov ▸ (isCompact_range hf.continuous).union
      (isCompact_iUnion fun i => isCompact_range (hg i).continuous)⟩,
    d, N, _, fun i => ?_, fun i pq hi => (hd' i pq hi).2, hN, ⟨ψ.trans φ⟩⟩
  obtain ⟨pq, hi⟩ := hd i (mem_univ i)
  rw [hi, Option.isSome_some]

include H hlift

/-- All but finitely many fillings of the only torus are hyperbolic, and the volumes of the
fillings are smaller than the volume of the structure and tend to it, when the fillings are
fillings of a truncation. -/
theorem dehnFilling_oneCusp_of_truncation :
    (∃ F : Finset (ℤ × ℤ), ∀ p q : ℤ, IsCoprime p q → (p, q) ∉ F →
      ∀ (Y : Type u) [TopologicalSpace Y],
        Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
          (fun _ => T.curve 0 p q) Y →
        Nonempty (CompleteStructure Y)) ∧
    (∀ p q : ℤ, IsCoprime p q → ∀ (Y : Type u) [TopologicalSpace Y],
      Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
        (fun _ => T.curve 0 p q) Y →
      ∀ S' : CompleteStructure Y, S'.volume < S.volume) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p q : ℤ, IsCoprime p q → R < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 →
      ∀ (Y : Type u) [TopologicalSpace Y],
        Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
          (fun _ => T.curve 0 p q) Y →
        ∀ S' : CompleteStructure Y, S'.volume < S.volume + ENNReal.ofReal ε ∧
          S.volume < S'.volume + ENNReal.ofReal ε) := by
  have hS := (CompleteStructure.hasHyperbolicVolume_interior H hlift).1
  have hlt : ∀ p q : ℤ, IsCoprime p q → ∀ (Y : Type u) [TopologicalSpace Y],
      Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
        (fun _ => T.curve 0 p q) Y →
      ∀ S' : CompleteStructure Y, S'.volume < S.volume := fun p q hpq Y _ hY S' => by
    obtain ⟨_, d, N, _, hd, -, hN, ⟨φ⟩⟩ := exists_coefficients_of_filling T hfill hpq hY
    exact CompleteStructure.volume_lt_filling H hS hd hN φ S'
  refine ⟨?_, hlt, fun ε hε => ?_⟩
  · obtain ⟨E, hE⟩ := CompleteStructure.exists_finset_filling H hlift one_pos
    refine ⟨E 0, fun p q hpq hF Y _ hY => ?_⟩
    obtain ⟨-, d, N, _, -, hd, hN, ⟨φ⟩⟩ := exists_coefficients_of_filling T hfill hpq hY
    exact (hE d (fun i pq hi => by rwa [hd i pq hi, Fin.eq_zero i]) N hN φ).1
  · obtain ⟨E, hE⟩ := CompleteStructure.exists_finset_filling H hlift hε
    obtain ⟨R, hR⟩ :=
      ((E 0).finite_toSet.image fun x : ℤ × ℤ => (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2).bddAbove
    refine ⟨R, fun p q hpq hRpq Y _ hY S' => ?_⟩
    have hv := hlt p q hpq Y hY S'
    obtain ⟨-, d, N, _, -, hd, hN, ⟨φ⟩⟩ := exists_coefficients_of_filling T hfill hpq hY
    have hE0 : (p, q) ∉ E 0 := fun hmem =>
      hRpq.not_ge (hR (mem_image_of_mem _ (Finset.mem_coe.2 hmem)))
    have habs := ((hE d (fun i pq hi => by rwa [hd i pq hi, Fin.eq_zero i]) N hN φ).2 S').2
    refine ⟨hv.trans_le le_self_add, ?_⟩
    rw [← ENNReal.toReal_lt_toReal hS.ne (ENNReal.add_ne_top.2 ⟨hv.ne_top, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add hv.ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
    linarith [(abs_lt.1 habs).1]

end Hyperbolic

end

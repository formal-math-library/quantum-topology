import Canon.Bridge.Proofs.Hyperbolic.FillingAssembly
import Canon.Bridge.Proofs.Hyperbolic.GeometricFillings
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Hyperbolic.CurveLength
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption

/-!
# Fillings along long slopes

A compact manifold deforms into its interior along a collar of its boundary, so a curve has at
most one length on the boundary of a cusp neighbourhood of a structure on the interior. Hence
there are finitely many lengths of slopes with the excluded coefficients of a truncation, and the
fillings along longer slopes are hyperbolic, of volume near that of the cusped structure. As the
lengths tend to infinity these fillings converge geometrically to the cusped manifold.

## Main results

* `Hyperbolic.CompleteStructure.isSlopeLength_interior_unique`
* `Hyperbolic.exists_length_forall_volume_near_of_truncation`
* `Hyperbolic.exists_convergesGeometrically_of_truncation`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups Manifold

universe u

namespace Hyperbolic

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A compact manifold deforms into its interior: the inclusion of the interior has a left
inverse up to homotopy. -/
theorem exists_homotopy_leftInverse_interior :
    ∃ (r : C(M, (𝓡∂ 3).interior M)) (K : C((𝓡∂ 3).interior M × unitInterval, (𝓡∂ 3).interior M)),
      (∀ x, K (x, 0) = r x) ∧ ∀ x, K (x, 1) = x := by
  obtain ⟨c, hc, hc0, hcA⟩ :=
    (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
      (M := M)).exists_boundaryCollar
  obtain ⟨h, hh, -, h0, hmiss⟩ :=
    Canon.exists_pushOff_collar Canon.isClosed_manifoldBoundary hc hc0 hcA
  have hint : ∀ s, s ≠ 0 → ∀ x, h s x ∈ (𝓡∂ 3).interior M := fun s hs x => by
    rw [← TopManifold.other_manifoldInterior_eq_modelInterior]
    exact not_not.1 (hmiss s hs x)
  have hK : ∀ p : (𝓡∂ 3).interior M × unitInterval,
      h (unitInterval.symm p.2) p.1 ∈ (𝓡∂ 3).interior M := fun p => by
    by_cases hp : unitInterval.symm p.2 = 0
    · rw [hp, h0]
      exact p.1.2
    · exact hint _ hp _
  let r : C(M, (𝓡∂ 3).interior M) := ⟨fun x => ⟨h 1 x, hint 1 one_ne_zero x⟩,
    (hh.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  let K : C((𝓡∂ 3).interior M × unitInterval, (𝓡∂ 3).interior M) :=
    ⟨fun p => ⟨h (unitInterval.symm p.2) p.1, hK p⟩,
      (hh.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩
  refine ⟨r, K, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩
  · show h (unitInterval.symm 0) x = h 1 x
    rw [unitInterval.symm_zero]
  · show h (unitInterval.symm 1) x = x
    rw [unitInterval.symm_one, h0]

namespace CompleteStructure

/-- A curve of a compact manifold has at most one length on the boundary of a cusp neighbourhood
of a structure on the interior. -/
theorem isSlopeLength_interior_unique {S : CompleteStructure ((𝓡∂ 3).interior M)}
    {C : Set ((𝓡∂ 3).interior M)} {c : Circle → M} {ℓ ℓ' : ℝ}
    (hℓ : S.IsSlopeLength C Subtype.val c ℓ) (hℓ' : S.IsSlopeLength C Subtype.val c ℓ') :
    ℓ = ℓ' := by
  obtain ⟨r, K, hK0, hK1⟩ := exists_homotopy_leftInverse_interior (M := M)
  exact isCurveLength_unique_of_homotopy_leftInverse S hℓ.2.2.2 hℓ'.2.2.2 r K hK0 hK1

end CompleteStructure

variable {k : ℕ} (T : Manifold3.BoundaryTori M k) {S : CompleteStructure ((𝓡∂ 3).interior M)}

/-- Slopes that are long enough on the cusp neighbourhoods avoid given finite sets of
coefficients. -/
theorem exists_length_forall_notMem (C : Fin k → Set ((𝓡∂ 3).interior M))
    (E : Fin k → Finset (ℤ × ℤ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ i (x : ℤ × ℤ) (ℓ : ℝ), L < ℓ →
      S.IsSlopeLength (C i) Subtype.val (T.curve i x.1 x.2) ℓ → x ∉ E i := by
  let A : Fin k → ℤ × ℤ → Set ℝ := fun i x =>
    {ℓ | S.IsSlopeLength (C i) Subtype.val (T.curve i x.1 x.2) ℓ}
  have hA : ∀ i x, (A i x).Finite := fun i x =>
    Set.Subsingleton.finite fun ℓ hℓ ℓ' hℓ' =>
      CompleteStructure.isSlopeLength_interior_unique hℓ hℓ'
  obtain ⟨R, hR⟩ : BddAbove (⋃ i, ⋃ x ∈ (↑(E i) : Set (ℤ × ℤ)), A i x) :=
    (finite_iUnion fun i => (E i).finite_toSet.biUnion fun x _ => hA i x).bddAbove
  refine ⟨max R 0 + 1, lt_of_lt_of_le one_pos (le_add_of_nonneg_left (le_max_right _ _)),
    fun i x ℓ hℓ hlen hmem => ?_⟩
  have hle : ℓ ≤ R := hR (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨x, Finset.mem_coe.2 hmem, hlen⟩⟩)
  linarith [le_max_left R 0]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
/-- The interior of a manifold charted over the half-space is the complement of its boundary. -/
theorem interior_eq_compl_boundary : (𝓡∂ 3).interior M = (TopManifold.boundary 3 M)ᶜ := by
  rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]

section

variable {M₀ : Type} [TopologicalSpace M₀] {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ}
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

/-- Fillings along slopes that are long enough on the cusp neighbourhoods have complete
structures, and each of them has volume near that of the cusped structure, when the fillings are
fillings of a truncation. -/
theorem exists_length_forall_volume_near_of_truncation
    (C : Fin k → Set ((𝓡∂ 3).interior M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ),
      (∀ i ∈ J, IsCoprime (d i).1 (d i).2 ∧ ∃ ℓ : ℝ, L < ℓ ∧
        S.IsSlopeLength (C i) Subtype.val (T.curve i (d i).1 (d i).2) ℓ) →
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X],
        Manifold3.IsDehnFilling M (fun i : J => range (T.torus i))
          (fun i : J => T.curve i (d i).1 (d i).2) X →
        Nonempty (CompleteStructure ((𝓡∂ 3).interior X)) ∧
          ∀ S' : CompleteStructure ((𝓡∂ 3).interior X),
            S'.volume < S.volume + ENNReal.ofReal ε ∧
              S.volume < S'.volume + ENNReal.ofReal ε := by
  obtain ⟨E, hE⟩ := CompleteStructure.exists_finset_filling H hlift hε
  obtain ⟨L, hL0, hL⟩ := exists_length_forall_notMem T (S := S) C E
  refine ⟨L, hL0, fun J d hd X _ _ hX => ?_⟩
  obtain ⟨d', N, _, -, hd', hN, ⟨φ⟩⟩ := hfill J d (fun i hi => (hd i hi).1) X hX
  have hexc : ∀ i pq, d' i = some pq → pq.1 ∉ E i := fun i pq hi => by
    obtain ⟨hiJ, heq⟩ := hd' i pq hi
    obtain ⟨-, ℓ, hℓ, hlen⟩ := hd i hiJ
    exact heq ▸ hL i (d i) ℓ hℓ hlen
  obtain ⟨hne, hvol⟩ :=
    hE d' hexc N hN ((Homeomorph.setCongr (interior_eq_compl_boundary (M := X))).trans φ)
  refine ⟨hne, fun S' => ?_⟩
  obtain ⟨hfin, habs⟩ := hvol S'
  have hS := (CompleteStructure.hasHyperbolicVolume_interior H hlift).1
  rw [← ENNReal.toReal_lt_toReal hfin.ne (ENNReal.add_ne_top.2 ⟨hS.ne, ENNReal.ofReal_ne_top⟩),
    ← ENNReal.toReal_lt_toReal hS.ne (ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add hS.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 habs
  exact ⟨by linarith, by linarith⟩

/-- Fillings along slopes whose lengths tend to infinity have complete structures from some index
on and converge geometrically to the cusped structure, when the fillings are fillings of a
truncation. -/
theorem exists_convergesGeometrically_of_truncation (C : Fin k → Set ((𝓡∂ 3).interior M))
    (J : ℕ → Set (Fin k)) (d : ℕ → Fin k → ℤ × ℤ)
    (hd : ∀ n, ∀ i ∈ J n, IsCoprime (d n i).1 (d n i).2)
    (hlong : ∀ L : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ i ∈ J n, ∃ ℓ : ℝ, L < ℓ ∧
      S.IsSlopeLength (C i) Subtype.val (T.curve i (d n i).1 (d n i).2) ℓ)
    (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 3) (X n)]
    (hX : ∀ n, Manifold3.IsDehnFilling M (fun i : J n => range (T.torus i))
      (fun i : J n => T.curve i (d n i).1 (d n i).2) (X n)) :
    ∃ N : ℕ, (∀ n, Nonempty (CompleteStructure ((𝓡∂ 3).interior (X (N + n))))) ∧
      ∀ (S' : ∀ n, CompleteStructure ((𝓡∂ 3).interior (X (N + n))))
        (x : (𝓡∂ 3).interior M), ∃ x' : ∀ n, (𝓡∂ 3).interior (X (N + n)),
          CompleteStructure.ConvergesGeometrically S' x' S x := by
  choose d' N _ _ hd' hN hφ using fun n => hfill (J n) (d n) (hd n) (X n) (hX n)
  refine CompleteStructure.exists_convergesGeometrically_filling H hlift (d := d') (fun E => ?_)
    N hN fun n => (Homeomorph.setCongr (interior_eq_compl_boundary (M := X n))).trans (hφ n).some
  obtain ⟨L, -, hL⟩ := exists_length_forall_notMem T (S := S) C E
  obtain ⟨n₀, hn₀⟩ := hlong L
  refine Filter.eventually_atTop.2 ⟨n₀, fun n hn i pq hi => ?_⟩
  obtain ⟨hiJ, heq⟩ := hd' n i pq hi
  obtain ⟨ℓ, hℓ, hlen⟩ := hn₀ n hn i hiJ
  exact heq ▸ hL i (d n i) ℓ hℓ hlen

end

end Hyperbolic

end

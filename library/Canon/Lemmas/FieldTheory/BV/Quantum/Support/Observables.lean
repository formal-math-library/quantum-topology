/-
Supports of interactions and observables for parametrices small over a compact set.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Propagation

/-!
# Supports at parametrices small over a compact set

The support condition speaks of parametrices inside a neighbourhood of the diagonal.
It holds for parametrices small over a large compact set only, in particular along sequences that
tend to zero: such a parametrix is reached by the flow from one inside the neighbourhood, and the
kernel of that flow is small over the compact set.  The hypotheses are that propagator differences
are smooth with supports in those of the parametrices, and that parametrices exist near the
diagonal.

## Main results

* `BVTheory.QuantisationOf.exists_scale_observables`: common supports of a set of observables.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The support of a symmetric functional is invariant under permutations of the points. -/
theorem IsSymmetric.comp_mem_distSupport {E : FieldBundle n M} {k : ℕ} {F : Functional E k}
    (h : IsSymmetric F) (π : Equiv.Perm (Fin k)) {x : Fin k → M} (hx : x ∈ distSupport F) :
    x ∘ π ∈ distSupport F := by
  intro W hW hxW
  obtain ⟨s, hs, hsW, hne⟩ := hx ((fun y : Fin k → M => y ∘ π) ⁻¹' W)
    (hW.preimage (continuous_pi fun j => continuous_apply (π j))) hxW
  have hc : IsCompact (tsupport (reindex π⁻¹ s)) := by
    refine (hs.2.image (f := fun y : Fin k → M => y ∘ π)
      (continuous_pi fun j => continuous_apply (π j))).of_isClosed_subset (isClosed_tsupport _)
      fun z hz => ⟨z ∘ (π⁻¹ : Equiv.Perm (Fin k)), tsupport_reindex_subset π⁻¹ s hz, ?_⟩
    funext j
    simp
  refine ⟨reindex π⁻¹ s, ⟨hs.1.reindex π⁻¹, hc⟩, fun z hz => ?_, by rw [h π⁻¹ s hs]; exact hne⟩
  have h' : (z ∘ (π⁻¹ : Equiv.Perm (Fin k))) ∘ π ∈ W := hsW (tsupport_reindex_subset π⁻¹ s hz)
  rwa [show (z ∘ (π⁻¹ : Equiv.Perm (Fin k))) ∘ π = z from funext fun j => by simp] at h'

variable [MeasurableSpace M]

/-- A parametrix with support in a neighbourhood of the diagonal over a compact set is small over
it. -/
theorem Parametrix.isSmallOver {T : ClassicalTheory n M} {G : GaugeFixing T} (Φ : Parametrix G)
    {K : Set M} {W : Set (Fin 2 → M)} (h : distSupport Φ.1 ∩ {x | x 0 ∈ K} ⊆ W) :
    IsSmallOver (distSupport Φ.1) K W := by
  rintro a b (hab | hab) ha
  · exact Or.inl (h ⟨hab, ha⟩)
  · refine Or.inl (h ⟨?_, ha⟩)
    have := Φ.2.isSymmetric.comp_mem_distSupport (Equiv.swap 0 1) hab
    convert this using 1
    funext j
    fin_cases j <;> rfl

omit [MeasurableSpace M] in
/-- Near every point of the small diagonal the tuples are clustered. -/
theorem isDiagonalNhd_setOf_linked {k : ℕ} {V : Set (Fin 2 → M)} (hV : IsDiagonalNhd V) :
    IsDiagonalNhd {x : Fin k → M | ∀ i j, IsLinked V (x i) (x j)} := by
  refine ⟨?_, fun a i j => Or.inl (mem_isDiagonalNhd_pair hV a)⟩
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_setOf_isLinked hV.1 i j

variable [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

omit [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] in
/-- A parametrix inside any neighbourhood of the diagonal at which the interactions of bounded
weight are clustered everywhere, and which lies in a further one. -/
theorem QuantisationOf.exists_isWithin_clustered
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (N : ℕ) {V W : Set (Fin 2 → M)} (hV : IsDiagonalNhd V) (hW : IsDiagonalNhd W) :
    ∃ Ψ : Parametrix G, Ψ.IsWithin W ∧ Ψ.IsWithin V ∧ ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ N →
      ∀ K, IsClusteredOver (distSupport (I.interaction Ψ b.1 b.2)) K V := by
  obtain ⟨s, hs⟩ := exists_finset_weight_le N
  choose W' hW' hloc using fun b : {b : ℕ × ℕ // b ∈ s} =>
    I.locality b.1.1 b.1.2 _ (isDiagonalNhd_setOf_linked hV)
  obtain ⟨Ψ, hΨ⟩ := hwithin (W ∩ (V ∩ ⋂ b, W' b))
    (hW.inter (hV.inter (IsDiagonalNhd.iInter hW')))
  exact ⟨Ψ, fun x hx => (hΨ hx).1, fun x hx => (hΨ hx).2.1, fun b hb K x hx p _ =>
    hloc ⟨b, hs b hb⟩ Ψ (fun y hy => mem_iInter.1 (hΨ hy).2.2 _) hx⟩

variable
  (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
    tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)

omit [LocallyCompactSpace M] [SecondCountableTopology M] [T2Space M] in
/-- A kernel supported in two parametrices is small where both are. -/
theorem isSmallOver_of_subset_union {Φ Ψ : Parametrix G} {P : Kernel T.bundle 2}
    (hPs : tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1) {K : Set M} {V : Set (Fin 2 → M)}
    (hΦ : IsSmallOver (distSupport Φ.1) K V) (hΨ : IsSmallOver (distSupport Ψ.1) K V) :
    IsSmallOver (tsupport P) K V :=
  fun a b hab ha => hab.elim
    (fun h => (hPs h).elim (fun h => hΦ a b (Or.inl h) ha) fun h => hΨ a b (Or.inl h) ha)
    fun h => (hPs h).elim (fun h => hΦ a b (Or.inr h) ha) fun h => hΨ a b (Or.inr h) ha

include hP hwithin

/-- **Interactions stay near the diagonal over a compact set** at the parametrices that are small
over a larger one. -/
theorem QuantisationOf.exists_scale_interaction (b : ℕ × ℕ) {K : Set M} (hK : IsCompact K)
    {W : Set (Fin 2 → M)} (hW : IsDiagonalNhd W) :
    ∃ V, IsDiagonalNhd V ∧ ∃ K', IsCompact K' ∧ ∀ Φ : Parametrix G,
      IsSmallOver (distSupport Φ.1) K' V →
        IsClusteredOver (distSupport (I.interaction Φ b.1 b.2)) K W := by
  obtain ⟨V, hV, -, K', hK', -, -, h⟩ :=
    exists_scale_clustered (E := T.bundle) b hK isOpen_univ (subset_univ K) hW
  obtain ⟨Ψ, -, hΨV, hclu⟩ := I.exists_isWithin_clustered hwithin (2 * b.1 + b.2) hV hV
  refine ⟨V, hV, K', hK', fun Φ hΦ => ?_⟩
  obtain ⟨P, hPd, hPs⟩ := hP Ψ Φ
  obtain ⟨γ, hγ0, hγ1, hγ, hd⟩ := I.isRGFlow Ψ Φ P hPd
  have := h P γ hγ hd (isSmallOver_of_subset_union hPs (IsSmallOver.of_subset hΨV _) hΦ)
    (fun c hc => hγ0 ▸ hclu c hc K') 1
  rwa [hγ1] at this

/-- **Supports of observables from one scale.**  An observable whose coefficients of at most the
weight of `a` at one small parametrix are supported in `C` has its coefficient of index `a` in one
compact subset of `U` at all small parametrices; small means over one compact set. -/
theorem QuantisationOf.exists_support_of_scale {U C : Set M} (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C ⊆ U) (a : ℕ × ℕ) :
    ∃ C' ⊆ U, IsCompact C' ∧ ∃ V, IsDiagonalNhd V ∧ ∃ K', IsCompact K' ∧
      ∀ (U' : Set M) (p : ℤ) (O : I.Family), I.IsObservable U' p O → ∀ Ψ Φ : Parametrix G,
        IsSmallOver (distSupport Ψ.1) K' V → IsSmallOver (distSupport Φ.1) K' V →
          (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
            distSupport (O Ψ b.1 b.2) ⊆ univ.pi fun _ => C) →
              distSupport (O Φ a.1 a.2) ⊆ univ.pi fun _ => C' := by
  obtain ⟨C', hC', -, hCU', V, hV, K, hK, h⟩ :=
    exists_scale_support (E := T.bundle) a hU hC hCU
  obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * a.1 + a.2 + 1)
  choose Vb hVb Kb hKb hclu using fun b : s => I.exists_scale_interaction hP hwithin b.1 hK hV
  refine ⟨C', hCU', hC', V ∩ ⋂ b, Vb b, hV.inter (IsDiagonalNhd.iInter hVb), K ∪ ⋃ b, Kb b,
    hK.union (isCompact_iUnion hKb), fun U' p O hO Ψ Φ hΨ hΦ hsupp => ?_⟩
  obtain ⟨P, hPd, hPs⟩ := hP Ψ Φ
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hηd, hdγ, hdη⟩ := hO.isObservableFlow Ψ Φ P hPd
  have := h P γ η hγ hdγ (fun t i k => (hηd t i k).1) hdη
    ((isSmallOver_of_subset_union hPs hΨ hΦ).mono subset_union_left inter_subset_left)
    (fun b hb => by
      rw [hγ0]
      exact hclu ⟨b, hs b hb⟩ Ψ (hΨ.mono ((subset_iUnion Kb _).trans subset_union_right)
        (inter_subset_right.trans (iInter_subset Vb _))))
    (fun b hb => by
      rw [distSupport_congr (hη0 b.1 b.2)]
      exact hsupp b hb) 1
  rwa [hη1] at this

/-- **Supports of observables over a compact set.**  If a set of observables has common supports
in `U` for all small parametrices in each index of at most the weight of `a`, then it has one in
the index `a` for all parametrices small over one compact set. -/
theorem QuantisationOf.exists_scale_observables {U : Set M} (hU : IsOpen U) {p : ℤ}
    {B : Set I.Family} (hB : ∀ O ∈ B, I.IsObservable U p O) (a : ℕ × ℕ)
    (hcommon : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → ∃ C ⊆ U, IsCompact C ∧
      ∃ W, IsDiagonalNhd W ∧ ∀ O ∈ B, ∀ Φ : Parametrix G, Φ.IsWithin W →
        distSupport (O Φ b.1 b.2) ⊆ univ.pi fun _ => C) :
    ∃ C ⊆ U, IsCompact C ∧ ∃ V, IsDiagonalNhd V ∧ ∃ K', IsCompact K' ∧
      ∀ O ∈ B, ∀ Φ : Parametrix G, IsSmallOver (distSupport Φ.1) K' V →
        distSupport (O Φ a.1 a.2) ⊆ univ.pi fun _ => C := by
  obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  choose Cb hCbU hCb Wb hWb hsupp using
    fun b : {b : ℕ × ℕ // b ∈ s ∧ 2 * b.1 + b.2 ≤ 2 * a.1 + a.2} => hcommon b.1 b.2.2
  have : Finite {b : ℕ × ℕ // b ∈ s ∧ 2 * b.1 + b.2 ≤ 2 * a.1 + a.2} :=
    Set.Finite.to_subtype (s.finite_toSet.subset fun _ hb => hb.1)
  obtain ⟨C, hCU, hC, V, hV, K', hK', h⟩ := I.exists_support_of_scale hP hwithin hU
    (isCompact_iUnion hCb) (iUnion_subset hCbU) a
  obtain ⟨Ψ, hΨ⟩ := hwithin _ (hV.inter (IsDiagonalNhd.iInter hWb))
  refine ⟨C, hCU, hC, V, hV, K', hK', fun O hO Φ hΦ => h U p O (hB O hO) Ψ Φ
    (IsSmallOver.of_subset (hΨ.trans inter_subset_left) _) hΦ fun b hb => ?_⟩
  exact (hsupp ⟨b, hs b hb, hb⟩ O hO Ψ fun x hx => mem_iInter.1 (hΨ hx).2 _).trans
    (pi_mono fun _ _ => subset_iUnion Cb _)

/-- The support condition of one observable at parametrices small over a compact set. -/
theorem QuantisationOf.IsObservable.exists_scale_support {U : Set M} (hU : IsOpen U) {p : ℤ}
    {O : I.Family} (hO : I.IsObservable U p O) (a : ℕ × ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∃ V, IsDiagonalNhd V ∧ ∃ K', IsCompact K' ∧
      ∀ Φ : Parametrix G, IsSmallOver (distSupport Φ.1) K' V →
        distSupport (O Φ a.1 a.2) ⊆ univ.pi fun _ => C := by
  obtain ⟨C, hCU, hC, V, hV, K', hK', h⟩ := I.exists_scale_observables hP hwithin hU
    (B := {O}) (fun _ h => h ▸ hO) a fun b _ =>
      let ⟨C, hCU, hC, W, hW, h⟩ := hO.support b.1 b.2
      ⟨C, hCU, hC, W, hW, fun O' hO' => hO' ▸ h⟩
  exact ⟨C, hCU, hC, V, hV, K', hK', h O rfl⟩

end BVTheory

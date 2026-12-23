/-
Paths of a set pushed off the places where it will be pushed.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.PushOff
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Paths off the centres

When the translate of a set `Q` by an element is a plane in a chart, `Q` is a plane near the
matching point, the centre.  So a path of `Q` with ends off finitely many centres is homotopic in
`Q` to one which avoids them all.

## Main results

* `DiscEmbedding.exists_homotopic_avoiding_centres`: the path.
-/

open scoped Pointwise Topology
open Set Function Topology

namespace DiscEmbedding

variable {E G : Type*} [TopologicalSpace E] [T2Space E] [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- **Paths avoid the centres.** -/
theorem exists_homotopic_avoiding_centres {κ : Type*} [Finite κ] {Q : Set E} (a : κ → G)
    (e : κ → ℂ × ℂ → E) (he : ∀ i, IsOpenEmbedding (e i))
    (hmem : ∀ i q, e i q ∈ a i • Q ↔ q.1 = 0) {b b' : Q}
    (hb : ∀ i, (b : E) ≠ (a i)⁻¹ • e i 0) (hb' : ∀ i, (b' : E) ≠ (a i)⁻¹ • e i 0)
    (δ : Path b b') :
    ∃ δ' : Path b b', (∀ i t, (δ' t : E) ≠ (a i)⁻¹ • e i 0) ∧ δ.Homotopic δ' := by
  have hQ : ∀ i v, (a i)⁻¹ • e i (0, v) ∈ Q := fun i v =>
    mem_smul_set_iff_inv_smul_mem.1 ((hmem i (0, v)).2 rfl)
  let φ : κ → ℂ → Q := fun i v => ⟨(a i)⁻¹ • e i (0, v), hQ i v⟩
  have hφ : ∀ i, IsOpenEmbedding (φ i) := fun i => by
    refine ⟨((Homeomorph.smul (a i)⁻¹).isEmbedding.comp ((he i).isEmbedding.comp
      (isEmbedding_prodMkRight 0))).codRestrict Q (hQ i), ?_⟩
    rw [show range (φ i) = (Subtype.val : Q → E) ⁻¹' ((fun x => a i • x) ⁻¹' range (e i)) from ?_]
    · exact ((he i).isOpen_range.preimage (continuous_const_smul _)).preimage continuous_subtype_val
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(0, v), (smul_inv_smul _ _).symm⟩
    · rintro ⟨q, hq⟩
      have h0 : q.1 = 0 := (hmem i q).1 (hq ▸ smul_mem_smul_set y.2)
      refine ⟨q.2, Subtype.ext ?_⟩
      show (a i)⁻¹ • e i (0, q.2) = y
      rw [← h0, hq, inv_smul_smul]
  set S : Set Q := range fun i => φ i 0
  have hS : S.Finite := finite_range _
  have hmem' : ∀ {x : Q}, x ∈ S ↔ ∃ i, (x : E) = (a i)⁻¹ • e i 0 := fun {x} =>
    ⟨fun ⟨i, hi⟩ => ⟨i, hi ▸ rfl⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi.symm⟩⟩
  suffices hthin : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∃ B ⊆ V, IsOpen B ∧ x ∈ B ∧ IsSimplyConnected B ∧
      IsPathConnected (B \ S) by
    obtain ⟨δ', hδ', hh⟩ := exists_homotopic_forall_notMem hS.isClosed hthin
      (fun h => (hmem'.1 h).elim hb) (fun h => (hmem'.1 h).elim hb') δ
    exact ⟨δ', fun i t h => hδ' t (hmem'.2 ⟨i, h⟩), hh⟩
  rintro _ ⟨i, rfl⟩ V hV
  have hnhd : (φ i ⁻¹' (interior V \ (S \ {φ i 0}))) ∈ 𝓝 (0 : ℂ) := by
    refine IsOpen.mem_nhds ((isOpen_interior.sdiff (hS.subset sdiff_subset).isClosed).preimage
      (hφ i).continuous) ⟨?_, fun h => h.2 rfl⟩
    exact mem_interior_iff_mem_nhds.2 hV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhd
  let ψ : ℂ → Q := φ i ∘ OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hψ : IsOpenEmbedding ψ :=
    (hφ i).comp ((OpenPartialHomeomorph.univBall (0 : ℂ) r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source 0 r))
  have hsub : range ψ ⊆ interior V \ (S \ {φ i 0}) := by
    rintro _ ⟨v, rfl⟩
    refine hball ?_
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  refine ⟨range ψ, hsub.trans (sdiff_subset.trans interior_subset), hψ.isOpen_range,
    ⟨0, by simp [ψ]⟩, ?_, ?_⟩
  · rw [← image_univ, hψ.isEmbedding.isSimplyConnected_image]
    have : ContractibleSpace ↥(univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  · have : range ψ \ S = ψ '' {0}ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨v, rfl⟩, hx⟩
        exact ⟨v, fun h => hx ⟨i, by simp [ψ, mem_singleton_iff.1 h]⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨mem_range_self v, fun hx => ?_⟩
        by_cases h : ψ v = φ i 0
        · exact hv (hψ.injective (h.trans (by simp [ψ])))
        · exact (hsub (mem_range_self v)).2 ⟨hx, h⟩
    rw [this]
    exact (isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (0 : ℂ)).image hψ.continuous

end DiscEmbedding

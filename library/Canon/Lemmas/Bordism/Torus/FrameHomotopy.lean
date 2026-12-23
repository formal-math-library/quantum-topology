/-
Paths of frames of the bundle of a tangential structure.
-/
import Canon.Lemmas.Bordism.Torus.HandleConstant
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.VectorBundle.Basic

/-!
# Paths of frames

A frame of the bundle over a path can be continued along the whole path.  Two structures on a
vector space whose values at `0` are the ends of a path of frames give cells in one path
component.

## Main results

* `HigherBord.exists_frames_of_path`: frames along paths.
* `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_frames`: structures joined at `0`.
-/

noncomputable section

open Bundle Set Function HigherCat HigherCat.TwoFold
open scoped ContDiff unitInterval

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- Over an interval of the path that lies in the domain of a trivialization `e`, frames that are
constant in `e` are continuous. -/
theorem continuousOn_frames_of_trivialization {γ : I → X} (hγ : Continuous γ)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {J : Set I} (hJ : ∀ s ∈ J, γ s ∈ e.baseSet)
    (φ : V →ₗ[ℝ] F) :
    ContinuousOn (fun q : I × V => TotalSpace.mk' F (γ q.1) (e.symm (γ q.1) (φ q.2)))
      (J ×ˢ univ) :=
  e.continuousOn_symm.comp (f := fun q : I × V => (γ q.1, φ q.2))
    ((hγ.comp continuous_fst).prodMk
      (φ.continuous_of_finiteDimensional.comp continuous_snd)).continuousOn
    fun q hq => ⟨hJ q.1 hq.1, mem_univ _⟩

/-- **Frames along paths**: a frame at the start of a path continues to frames along it. -/
theorem exists_frames_of_path {γ : I → X} (hγ : Continuous γ) (ℓ₀ : V ≃ₗ[ℝ] E (γ 0)) :
    ∃ ℓ : ∀ s, V ≃ₗ[ℝ] E (γ s), ℓ 0 = ℓ₀ ∧
      Continuous fun q : I × V => TotalSpace.mk' F (γ q.1) (ℓ q.1 q.2) := by
  classical
  let eq : ∀ (b : X), E b ≃ₗ[ℝ] F := fun b =>
    (trivializationAt F E b).linearEquivAt ℝ b (mem_baseSet_trivializationAt F E b)
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun b : X => γ ⁻¹' (trivializationAt F E b).baseSet)
    (fun b => (trivializationAt F E b).open_baseSet.preimage hγ)
    fun s _ => mem_iUnion.2 ⟨γ s, mem_baseSet_trivializationAt F E (γ s)⟩
  suffices key : ∀ k, ∃ ℓ : ∀ s, V ≃ₗ[ℝ] E (γ s), ℓ 0 = ℓ₀ ∧
      ContinuousOn (fun q : I × V => TotalSpace.mk' F (γ q.1) (ℓ q.1 q.2))
        (Icc 0 (t k) ×ˢ univ) by
    obtain ⟨ℓ, h0, hc⟩ := key m
    refine ⟨ℓ, h0, continuousOn_univ.1 (hc.mono fun q _ => ⟨⟨?_, ?_⟩, mem_univ _⟩)⟩
    · exact unitInterval.nonneg'
    · rw [hm m le_rfl]
      exact unitInterval.le_one'
  intro k
  induction k with
  | zero =>
    refine ⟨fun s => (ℓ₀.trans (eq (γ 0))).trans (eq (γ s)).symm,
      LinearEquiv.ext fun v => by simp, ?_⟩
    refine (continuousOn_frames_of_trivialization hγ (trivializationAt F E (γ 0))
      (J := {0}) (fun s hs => hs ▸ mem_baseSet_trivializationAt F E (γ 0))
      (ℓ₀.trans (eq (γ 0))).toLinearMap).mono (fun q hq => ⟨?_, mem_univ _⟩) |>.congr
        fun q hq => ?_
    · exact le_antisymm (hq.1.2.trans_eq ht0) hq.1.1
    · obtain ⟨s, v⟩ := q
      obtain rfl : s = 0 := le_antisymm (hq.1.2.trans_eq ht0) hq.1.1
      rfl
  | succ k ih =>
    obtain ⟨ℓ, h0, hc⟩ := ih
    obtain ⟨b, hb⟩ := htc k
    set e := trivializationAt F E b
    have hk : t k ≤ t (k + 1) := htm k.le_succ
    let ψ : V ≃ₗ[ℝ] F := (ℓ (t k)).trans (e.linearEquivAt ℝ _ (hb ⟨le_rfl, hk⟩))
    let ℓ' : ∀ s, V ≃ₗ[ℝ] E (γ s) := fun s =>
      if h : t k < s ∧ s ≤ t (k + 1) then
        ψ.trans (e.linearEquivAt ℝ _ (hb ⟨h.1.le, h.2⟩)).symm
      else ℓ s
    have hlo : ∀ s, s ≤ t k → ℓ' s = ℓ s := fun s hs => dif_neg fun h => absurd hs (not_le.2 h.1)
    have hhi : ∀ s (h : s ∈ Icc (t k) (t (k + 1))) (v : V),
        ℓ' s v = e.symm (γ s) (ψ v) := fun s h v => by
      by_cases hs : t k < s
      · simp [ℓ', hs, h.2]
      · obtain rfl : s = t k := le_antisymm (not_lt.1 hs) h.1
        rw [hlo _ le_rfl]
        show _ = e.symm (γ (t k)) (e.linearEquivAt ℝ _ (hb ⟨le_rfl, hk⟩) (ℓ (t k) v))
        rw [← e.linearEquivAt_symm_apply (R := ℝ) _ (hb ⟨le_rfl, hk⟩),
          LinearEquiv.symm_apply_apply]
    refine ⟨ℓ', (hlo 0 unitInterval.nonneg').trans h0, ?_⟩
    have hsplit : Icc 0 (t (k + 1)) ×ˢ (univ : Set V) =
        Icc 0 (t k) ×ˢ univ ∪ Icc (t k) (t (k + 1)) ×ˢ univ := by
      rw [← union_prod, Icc_union_Icc_eq_Icc unitInterval.nonneg' hk]
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed (hc.congr fun q hq => by rw [hlo _ hq.1.2]) ?_
      (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
    exact (continuousOn_frames_of_trivialization hγ e (fun s hs => hb hs) ψ.toLinearMap).congr
      fun q hq => by rw [hhi _ hq.1]; rfl

namespace StructuredSubset

variable {n a b : ℕ}

/-- **Structures on the whole space whose values at `0` are the ends of a path of frames give
cells in one path component.** -/
theorem piZero_mk_cell_eq_of_frames (M M' : StructuredSubset F E n V) (hM : M.carrier = univ)
    (hM' : M'.carrier = univ) {γ : I → X} (hγ : Continuous γ) (ℓ : ∀ s, V ≃ₗ[ℝ] E (γ s))
    (hℓ : Continuous fun q : I × V => TotalSpace.mk' F (γ q.1) (ℓ q.1 q.2))
    (h0 : ∀ u, M.total ⟨0, mem_carrier hM 0⟩ ⟨u, mem_tangentSpace_carrier hM 0 u⟩ =
      TotalSpace.mk' F (γ 0) (ℓ 0 u))
    (h1 : ∀ u, M'.total ⟨0, mem_carrier hM' 0⟩ ⟨u, mem_tangentSpace_carrier hM' 0 u⟩ =
      TotalSpace.mk' F (γ 1) (ℓ 1 u))
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {J : Cuts a b} (h : M.Fits f J)
    (h' : M'.Fits f J) :
    SSet.π₀.mk (M.cell f hf J h) = SSet.π₀.mk (M'.cell f hf J h') := by
  let S : StructuredFamily F E n V :=
    { carrier := M.carrier
      isSubmanifold := M.isSubmanifold
      base := fun z => γ z.2
      continuous_base := hγ.comp continuous_snd
      triv := fun z =>
        (LinearEquiv.ofTop _ (tangentSpace_carrier_eq_top hM (z.1 : V))).trans (ℓ z.2)
      continuous_triv := hℓ.comp (continuous_snd.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))) }
  have k : ∀ p, (S.at' p).Fits f J := fun p => h
  exact (M.piZero_mk_cell_eq_of_total_zero (S.at' 0) hM hM
      (fun u _ _ _ _ => (h0 u).symm) hf h (k 0)).trans
    ((S.piZero_mk_cell_at_eq_of_homotopy (f := fun z => f z.1) (hf.comp contDiff_fst)
      (k 0).toHomotopy).trans
      ((S.at' 1).piZero_mk_cell_eq_of_total_zero M' hM hM' (fun u _ _ _ _ => h1 u) hf (k 1) h'))

end StructuredSubset

end HigherBord

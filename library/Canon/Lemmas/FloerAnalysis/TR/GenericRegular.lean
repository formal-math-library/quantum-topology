/-
Regular parameters are generic: the abstract argument by compact pieces and finite families.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

/-!
# Regularity for a generic parameter

Let `𝒥` be a space of parameters and, for every parameter `J`, let the solutions be covered by
countably many pieces `piece k J`, sequentially compact over convergent sequences of parameters.
Suppose that regularity persists near a regular solution and that near every solution finitely
many directions of perturbation make the singular parameters of a finite-dimensional family null.
Then the parameters for which every solution in every piece is regular form a dense countable
intersection of open sets.  No Banach space of parameters enters.

## Main results

* `FloerAnalysis.TR.isOpen_setOf_forall_regular`: one piece gives an open set.
* `FloerAnalysis.TR.exists_frequently_forall_regular`: near one parameter there are regular ones.
* `FloerAnalysis.TR.dense_setOf_forall_regular`: one piece gives a dense set.
* `FloerAnalysis.TR.exists_isGδ_dense_regular`: the conclusion for countably many pieces.
-/

open Filter MeasureTheory Set Topology

namespace FloerAnalysis.TR

variable {𝒥 M : Type*} [TopologicalSpace 𝒥] [TopologicalSpace M]

/-- The pieces of solutions form a sequentially compact family over the parameters. -/
def IsSeqCompactFamily (piece : 𝒥 → Set M) : Prop :=
  ∀ (J : ℕ → 𝒥) (J₀ : 𝒥), Tendsto J atTop (𝓝 J₀) → ∀ u : ℕ → M, (∀ n, u n ∈ piece (J n)) →
    ∃ (φ : ℕ → ℕ) (u₀ : M), StrictMono φ ∧ u₀ ∈ piece J₀ ∧ Tendsto (u ∘ φ) atTop (𝓝 u₀)

/-- Regularity persists along convergent sequences in the pieces. -/
def IsRegularityOpen (piece : 𝒥 → Set M) (Reg : 𝒥 → M → Prop) : Prop :=
  ∀ (J : ℕ → 𝒥) (J₀ : 𝒥), Tendsto J atTop (𝓝 J₀) → ∀ (u : ℕ → M) (u₀ : M),
    (∀ n, u n ∈ piece (J n)) → u₀ ∈ piece J₀ → Tendsto u atTop (𝓝 u₀) → Reg J₀ u₀ →
      ∀ᶠ n in atTop, Reg (J n) (u n)

/-- Near the solution `v` the small singular parameters of the family `F` form a null set. -/
def IsNullSingularAt {m : ℕ} (piece : 𝒥 → Set M) (Reg : 𝒥 → M → Prop)
    (F : EuclideanSpace ℝ (Fin m) → 𝒥) (v : M) : Prop :=
  ∃ N ∈ 𝓝 v, ∃ δ > 0, volume {c | ‖c‖ < δ ∧ ∃ w ∈ piece (F c) ∩ N, ¬ Reg (F c) w} = 0

variable [FirstCountableTopology 𝒥] {piece : 𝒥 → Set M} {Reg : 𝒥 → M → Prop}

omit [FirstCountableTopology 𝒥] in
/-- One piece at one parameter is sequentially compact. -/
theorem IsSeqCompactFamily.isSeqCompact (h : IsSeqCompactFamily piece) (J : 𝒥) :
    IsSeqCompact (piece J) := fun u hu => by
  obtain ⟨φ, u₀, hφ, hu₀, hlim⟩ := h (fun _ => J) J tendsto_const_nhds u hu
  exact ⟨u₀, hu₀, φ, hφ, hlim⟩

omit [FirstCountableTopology 𝒥] in
/-- One piece at one parameter is compact, when the space of solutions is second countable. -/
theorem IsSeqCompactFamily.isCompact [SecondCountableTopology M] [RegularSpace M]
    [T0Space M] (h : IsSeqCompactFamily piece) (J : 𝒥) : IsCompact (piece J) := by
  let := TopologicalSpace.metrizableSpaceMetric M
  exact IsSeqCompact.isCompact (h.isSeqCompact J)

/-- The parameters all of whose solutions in one piece are regular form an open set. -/
theorem isOpen_setOf_forall_regular (h : IsSeqCompactFamily piece)
    (hreg : IsRegularityOpen piece Reg) : IsOpen {J | ∀ u ∈ piece J, Reg J u} := by
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun J J₀ hJ hlim => ?_
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hJ
  choose u hu hnot using hJ
  intro hgood
  obtain ⟨φ, u₀, hφ, hu₀, hlimu⟩ := h J J₀ hlim u hu
  obtain ⟨n, hn⟩ := (hreg (J ∘ φ) J₀ (hlim.comp hφ.tendsto_atTop) (u ∘ φ) u₀ (fun n => hu _) hu₀
    hlimu (hgood u₀ hu₀)).exists
  exact hnot _ hn

omit [FirstCountableTopology 𝒥] in
/-- For small parameters of a family, the solutions in a piece lie in any neighbourhood of the
piece at the centre. -/
theorem exists_forall_piece_subset {P : Type*} [NormedAddCommGroup P] (h : IsSeqCompactFamily piece)
    {F : P → 𝒥} (hF : ContinuousAt F 0) {O : Set M} (hO : IsOpen O) (hsub : piece (F 0) ⊆ O) :
    ∃ δ > 0, ∀ c, ‖c‖ < δ → piece (F c) ⊆ O := by
  by_contra hne
  push Not at hne
  have hseq : ∀ n : ℕ, ∃ c : P, ‖c‖ < 1 / (n + 1) ∧ ∃ u ∈ piece (F c), u ∉ O := fun n => by
    obtain ⟨c, hc, hu⟩ := hne (1 / (n + 1)) Nat.one_div_pos_of_nat
    exact ⟨c, hc, Set.not_subset.1 hu⟩
  choose c hc u hu hnot using hseq
  have hc0 : Tendsto c atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hc n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, u₀, -, hu₀, hlim⟩ := h (F ∘ c) (F 0) (hF.tendsto.comp hc0) u hu
  obtain ⟨n, hn⟩ := (hlim.eventually (hO.mem_nhds (hsub hu₀))).exists
  exact hnot _ hn

omit [FirstCountableTopology 𝒥] in
/-- In a family with enough directions some parameters near the centre are regular, if near every
solution finitely many directions make the singular parameters null for all larger families. -/
theorem exists_frequently_forall_regular [SecondCountableTopology M] [RegularSpace M] [T0Space M]
    (h : IsSeqCompactFamily piece) {Y : Type*} {J : 𝒥}
    (family : ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → 𝒥)
    (hzero : ∀ {m : ℕ} (y : Fin m → Y), family y 0 = J)
    (hcont : ∀ {m : ℕ} (y : Fin m → Y), ContinuousAt (family y) 0)
    (hpert : ∀ u ∈ piece J, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 u, ∀ {m : ℕ} (y : Fin m → Y),
      (↑Ys ⊆ range y) → ∀ v ∈ piece J ∩ N, IsNullSingularAt piece Reg (family y) v) :
    ∃ (m : ℕ) (y : Fin m → Y), ∃ᶠ c in 𝓝 0, ∀ u ∈ piece (family y c), Reg (family y c) u := by
  classical
  choose! Ys N hN hY using hpert
  obtain ⟨T, hT, hcover⟩ := (h.isCompact J).elim_nhds_subcover N hN
  let Z : Finset Y := T.biUnion Ys
  let y : Fin Z.card → Y := fun i => (Z.equivFin.symm i : Y)
  have hy : ∀ u ∈ T, (Ys u : Set Y) ⊆ range y := fun u hu z hz =>
    ⟨Z.equivFin ⟨z, Finset.mem_biUnion.2 ⟨u, hu, hz⟩⟩, by simp [y]⟩
  have hnull : ∀ v ∈ piece J, IsNullSingularAt piece Reg (family y) v := fun v hv => by
    obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 (hcover hv)
    exact hY u (hT u hu) y (hy u hu) v ⟨hv, hvu⟩
  choose! N' hN' δ hδ hμ using hnull
  obtain ⟨T', hT', hcover'⟩ := (h.isCompact J).elim_nhds_subcover (fun v => interior (N' v))
    fun v hv => interior_mem_nhds.2 (hN' v hv)
  obtain ⟨δ₀, hδ₀, hsub⟩ := exists_forall_piece_subset h (hcont y)
    (O := ⋃ v ∈ T', interior (N' v)) (isOpen_biUnion fun _ _ => isOpen_interior)
    (by rw [hzero y]; exact hcover')
  set bad : Set (EuclideanSpace ℝ (Fin Z.card)) :=
    ⋃ v ∈ T', {c | ‖c‖ < δ v ∧ ∃ w ∈ piece (family y c) ∩ N' v, ¬ Reg (family y c) w}
  have hbad : volume bad = 0 :=
    (measure_biUnion_null_iff T'.countable_toSet).2 fun v hv => hμ v (hT' v hv)
  refine ⟨_, y, frequently_iff.2 fun hO => ?_⟩
  have hsmall : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin Z.card)), ‖c‖ < δ₀ ∧ ∀ v ∈ T', ‖c‖ < δ v :=
    .and (continuous_norm.continuousAt.eventually (Iio_mem_nhds (by simpa using hδ₀)))
      ((Finset.eventually_all T').2 fun v hv =>
        continuous_norm.continuousAt.eventually (Iio_mem_nhds (by simpa using hδ v (hT' v hv))))
  obtain ⟨V, hV, hVo, h0⟩ := mem_nhds_iff.1 (inter_mem hO hsmall)
  obtain ⟨c, hcV, hc⟩ : ∃ c ∈ V, c ∉ bad := by
    by_contra hne
    push Not at hne
    exact (hVo.measure_pos volume ⟨0, h0⟩).ne' (measure_mono_null hne hbad)
  obtain ⟨hcO, hcδ, hcT⟩ := hV hcV
  refine ⟨c, hcO, fun w hw => ?_⟩
  obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (hsub c hcδ hw)
  by_contra hreg
  exact hc (mem_iUnion₂.2 ⟨v, hv, hcT v hv, w, ⟨hw, interior_subset hwv⟩, hreg⟩)

omit [FirstCountableTopology 𝒥] in
/-- The parameters all of whose solutions in one piece are regular are dense, if near every
solution finitely many directions make the singular parameters null for all larger families. -/
theorem dense_setOf_forall_regular [SecondCountableTopology M] [RegularSpace M] [T0Space M]
    (h : IsSeqCompactFamily piece) {Y : Type*}
    (family : 𝒥 → ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → 𝒥)
    (hzero : ∀ J {m : ℕ} (y : Fin m → Y), family J y 0 = J)
    (hcont : ∀ J {m : ℕ} (y : Fin m → Y), ContinuousAt (family J y) 0)
    (hpert : ∀ J, ∀ u ∈ piece J, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 u, ∀ {m : ℕ} (y : Fin m → Y),
      (↑Ys ⊆ range y) → ∀ v ∈ piece J ∩ N, IsNullSingularAt piece Reg (family J y) v) :
    Dense {J | ∀ u ∈ piece J, Reg J u} := fun J => by
  obtain ⟨m, y, hy⟩ := exists_frequently_forall_regular h (family J) (hzero J) (hcont J) (hpert J)
  refine mem_closure_iff_frequently.2 ((hcont J y).tendsto.frequently hy |>.filter_mono ?_)
  rw [hzero]

/-- **Regular parameters are generic.**  Countably many pieces give a dense countable intersection
of open sets of parameters at which every solution in every piece is regular. -/
theorem exists_isGδ_dense_regular [BaireSpace 𝒥] [SecondCountableTopology M] [RegularSpace M]
    [T0Space M] {pieces : ℕ → 𝒥 → Set M} {Y : Type*}
    (family : 𝒥 → ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → 𝒥)
    (hzero : ∀ J {m : ℕ} (y : Fin m → Y), family J y 0 = J)
    (hcont : ∀ J {m : ℕ} (y : Fin m → Y), ContinuousAt (family J y) 0)
    (hcpt : ∀ k, IsSeqCompactFamily (pieces k)) (hreg : ∀ k, IsRegularityOpen (pieces k) Reg)
    (hpert : ∀ k J, ∀ u ∈ pieces k J, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 u, ∀ {m : ℕ} (y : Fin m → Y),
      (↑Ys ⊆ range y) → ∀ v ∈ pieces k J ∩ N,
        IsNullSingularAt (pieces k) Reg (family J y) v) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ k, ∀ u ∈ pieces k J, Reg J u :=
  ⟨⋂ k, {J | ∀ u ∈ pieces k J, Reg J u},
    IsGδ.iInter_of_isOpen fun k => isOpen_setOf_forall_regular (hcpt k) (hreg k),
    dense_iInter_of_isOpen (fun k => isOpen_setOf_forall_regular (hcpt k) (hreg k))
      fun k => dense_setOf_forall_regular (hcpt k) family hzero hcont (hpert k),
    fun _ hJ k => mem_iInter.1 hJ k⟩

end FloerAnalysis.TR

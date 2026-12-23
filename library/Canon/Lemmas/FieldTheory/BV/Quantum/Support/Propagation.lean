/-
Propagation of supports along the flows.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Rank
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Scale
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Vanishing
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Propagation of supports along the flows

Along a solution of the flow of interactions or of its linearisation with a kernel that is small
over a compact set, the supports of one coefficient are governed by those at time zero of finitely
many: on a test kernel that avoids the allowed points the derivative vanishes, so the value is
constant.  Only the differential equations enter, not the existence or uniqueness of solutions.

## Main results

* `BVTheory.exists_scale_clustered`: interactions stay near the diagonal over a compact set.
* `BVTheory.exists_scale_support`: observables stay in a compact subset of an open set.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k m : ℕ}

/-- A function with derivative zero everywhere is constant. -/
theorem eq_apply_zero_of_hasDerivAt_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

/-- The weights are at most twice the power of `ħ` plus the degree. -/
theorem exists_finset_weight_le (N : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ N → b ∈ s :=
  ⟨Finset.range (N + 1) ×ˢ Finset.range (N + 1), fun b hb => Finset.mem_product.2
    ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩⟩

/-- A lower rank has at most the weight. -/
theorem weight_le_of_seriesRank_lt {a b : ℕ × ℕ} (h : seriesRank b < seriesRank a) :
    2 * b.1 + b.2 ≤ 2 * a.1 + a.2 := by
  rcases seriesRank_lt_iff.1 h with h | h
  · exact h.le
  · exact h.1.le

/-- Cross terms of series vanish when those of the coefficients do. -/
theorem seriesCross_apply_eq_zero {K : Kernel E 2} {A B : Series E} {i m : ℕ} {w : Kernel E m}
    (h : ∀ i₁ i₂ k l, i₁ + i₂ = i → ∀ hkl : k + l = m,
      crossContract K (A i₁ (1 + k)) (B i₂ (1 + l)) (castKernel hkl.symm w) = 0) :
    seriesCross K A B i m w = 0 := by
  simp only [seriesCross, jetCross, Finset.sum_apply]
  exact Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ =>
    h q.1 q.2 p.1.1 p.1.2 (Finset.mem_antidiagonal.1 hq) (Finset.mem_antidiagonal.1 p.2)

/-- A set of tuples whose supports avoid a functional off a clustered set. -/
theorem IsClusteredOver.of_eq_zero {F : Functional E k} {K K₁ K' : Set M}
    {W S : Set (Fin 2 → M)} (hK : K ⊆ interior K₁) (hK' : IsClosed K') (hS : IsClosed S)
    (hW : ∀ a b, a ∈ K' → b ∈ K' → ![a, b] ∈ S → IsLinked W a b)
    (h : ∀ w, IsTestKernel w → ∀ p i j,
      (∀ z ∈ tsupport w, z p ∈ K₁ ∧ ¬(z i ∈ K' ∧ z j ∈ K' ∧ ![z i, z j] ∈ S)) → F w = 0) :
    IsClusteredOver (distSupport F) K W := by
  intro x hx p hp i j
  by_contra hn
  refine notMem_distSupport (W := (fun z : Fin k → M => z p) ⁻¹' interior K₁ ∩
      {z : Fin k → M | z i ∈ K' ∧ z j ∈ K' ∧ ![z i, z j] ∈ S}ᶜ) ?_
    ⟨hK hp, fun hc => hn (hW _ _ hc.1 hc.2.1 hc.2.2)⟩
    (fun w hw hws => h w hw p i j fun z hz => ⟨interior_subset (hws hz).1, (hws hz).2⟩) hx
  refine (isOpen_interior.preimage (continuous_apply p)).inter (isOpen_compl_iff.2 ?_)
  refine (hK'.preimage (continuous_apply i)).inter ((hK'.preimage (continuous_apply j)).inter
    (hS.preimage (f := fun z : Fin k → M => ![z i, z j]) (continuous_pi fun a => ?_)))
  fin_cases a <;> simpa using continuous_apply _

omit [TopologicalSpace M] in
/-- From a coordinate of one of two clustered, linked tuples there are chains to all their
coordinates. -/
theorem exists_chain_of_linked {l : ℕ} {x : Fin k → M} {y : Fin l → M} {K₁ K' : Set M}
    {S V : Set (Fin 2 → M)} (hS : IsSmallOver S K' V) (hK : K₁ ⊆ K')
    (hrefl : ∀ a, IsLinked V a a)
    (hchain : ∀ a b c e, a ∈ K₁ → IsLinked V a b → IsLinked V b c → IsLinked V c e →
      b ∈ K' ∧ c ∈ K' ∧ e ∈ K')
    (hx : ∀ p, x p ∈ K' → ∀ i j, IsLinked V (x i) (x j))
    (hy : ∀ p, y p ∈ K' → ∀ i j, IsLinked V (y i) (y j))
    {i : Fin k} {j : Fin l} (hij : IsLinked S (x i) (y j)) {p : Fin k} (hp : x p ∈ K₁) {c : M}
    (hc : c ∈ range x ∪ range y) :
    ∃ b e, IsLinked V (x p) b ∧ IsLinked V b e ∧ IsLinked V e c := by
  rcases hc with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨x q, x q, hx p (hK hp) p q, hrefl _, hrefl _⟩
  · have hpi := hx p (hK hp) p i
    have hi : x i ∈ K' := (hchain _ _ _ _ hp hpi (hrefl _) (hrefl _)).1
    have hxy := hS _ _ hij hi
    have hj : y j ∈ K' := (hchain _ _ _ _ hp hpi hxy (hrefl _)).2.1
    exact ⟨x i, y j, hpi, hxy, hy j hj j q⟩

variable [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

/-- **Interactions stay near the diagonal over a compact set.**  Along a solution of the flow whose
kernel is small over a large enough compact set, a coefficient is clustered over `K` at every
time if the coefficients of at most its weight are clustered enough at time zero.  The larger
compact set can be found in any given neighbourhood of `K`. -/
theorem exists_scale_clustered (a : ℕ × ℕ) {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {W : Set (Fin 2 → M)} (hW : IsDiagonalNhd W) :
    ∃ V, IsDiagonalNhd V ∧ V ⊆ W ∧ ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧
      ∀ (P : Kernel E 2) (γ : ℝ → Series E), (∀ t, IsInteraction (γ t)) →
        (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
            (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
        IsSmallOver (tsupport P) K' V →
        (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
          IsClusteredOver (distSupport (γ 0 b.1 b.2)) K' V) →
        ∀ t, IsClusteredOver (distSupport (γ t a.1 a.2)) K W := by
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r → ∀ {K : Set M}, IsCompact K → K ⊆ U →
      ∀ {W : Set (Fin 2 → M)}, IsDiagonalNhd W →
      ∃ V, IsDiagonalNhd V ∧ V ⊆ W ∧ ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧
        ∀ (P : Kernel E 2) (γ : ℝ → Series E), (∀ t, IsInteraction (γ t)) →
          (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
            HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
              (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
          IsSmallOver (tsupport P) K' V →
          (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
            IsClusteredOver (distSupport (γ 0 b.1 b.2)) K' V) →
          ∀ t, IsClusteredOver (distSupport (γ t a.1 a.2)) K W from this _ a rfl hK hKU hW
  clear! a K W
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr K hK hKU W hW
  obtain ⟨V₀, S, hV₀, hS, K₁, K₂, hK₁, hK₂, hKK₁, hK₁₂, hK₂U, hchain, hpairs, hlinked⟩ :=
    exists_scale hK hU hKU hW
  classical
  obtain ⟨s₀, hs₀⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  choose Vb hVb _ Kb hKb _ hKbU hclu using
    fun b : {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} =>
      ih (seriesRank b.1) (hr ▸ b.2.2) b.1 rfl hK₂ hK₂U hV₀
  have : Finite {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} :=
    Set.Finite.to_subtype (s₀.finite_toSet.subset fun _ hb => hb.1)
  refine ⟨W ∩ (V₀ ∩ ⋂ b, Vb b), hW.inter (hV₀.inter (IsDiagonalNhd.iInter hVb)), inter_subset_left,
    K₂ ∪ ⋃ b, Kb b, hK₂.union (isCompact_iUnion hKb),
    (hKK₁.trans (interior_subset.trans hK₁₂)).trans subset_union_left,
    union_subset hK₂U (iUnion_subset hKbU), fun P γ hγ hd hP h₀ t => ?_⟩
  set V := W ∩ (V₀ ∩ ⋂ b, Vb b) with hV
  have hVV₀ : V ⊆ V₀ := fun x hx => hx.2.1
  have hP₀ : IsSmallOver (tsupport P) K₂ V₀ := hP.mono subset_union_left hVV₀
  have hlow : ∀ b : ℕ × ℕ, seriesRank b < seriesRank a → ∀ t,
      IsClusteredOver (distSupport (γ t b.1 b.2)) K₂ V₀ := fun b hb =>
    have hw := weight_le_of_seriesRank_lt hb
    hclu ⟨b, hs₀ b hw, hb⟩ P γ hγ hd
      (hP.mono ((subset_iUnion Kb _).trans subset_union_right)
        fun x hx => mem_iInter.1 hx.2.2 _)
      fun b' hb' => (h₀ b' (hb'.trans hw)).mono
        ((subset_iUnion Kb _).trans subset_union_right) fun x hx => mem_iInter.1 hx.2.2 _
  have hrefl : ∀ c, IsLinked V₀ c c := fun c => Or.inl (mem_isDiagonalNhd_pair hV₀ c)
  obtain ⟨i, m⟩ := a
  refine IsClusteredOver.of_eq_zero hKK₁ hK₂.isClosed hS hlinked fun w hw p i' j' hsupp => ?_
  have hm : 0 < m := Fin.pos p
  have h0 : γ 0 i m w = 0 := by
    refine ((hγ 0).isDistribution i m).apply_eq_zero_of_disjoint
      (disjoint_left.2 fun z hz hzF => (hsupp z hz).2 ?_)
    have hzp : z p ∈ K₂ := hK₁₂ (hsupp z hz).1
    have hl : ∀ i' j', IsLinked V₀ (z i') (z j') := fun i' j' =>
      ((h₀ (i, m) le_rfl).mono subset_union_left hVV₀) z hzF p hzp i' j'
    exact ⟨(hchain _ _ _ _ (hsupp z hz).1 (hl p i') (hrefl _) (hrefl _)).1,
      (hchain _ _ _ _ (hsupp z hz).1 (hl p j') (hrefl _) (hrefl _)).1,
      hpairs _ (z i') (z i') _ (z j') (z j') _ (hsupp z hz).1 (hl p i') (hrefl _) (hrefl _)
        (hl p j') (hrefl _) (hrefl _)⟩
  rw [← h0]
  refine eq_apply_zero_of_hasDerivAt_zero (f := fun t => γ t i m w) (fun t => ?_) t
  convert hd i m hm w hw t using 1
  have hc : hbarShift (fun _ => contract P) (γ t) i m w = 0 := by
    rcases i with _ | i
    · rfl
    · refine contract_eq_zero ((hγ t).isDistribution i (2 + m)) P fun x hx _ hxw => ?_
      have hlt : seriesRank (i, 2 + m) < seriesRank (i + 1, m) :=
        seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, Nat.lt_succ_self i⟩)
      have hp₁ := (hsupp _ hxw).1
      have hl : ∀ i' j', IsLinked V₀ (x i') (x j') := hlow (i, 2 + m) hlt t x hx _ (hK₁₂ hp₁)
      exact (hsupp _ hxw).2
        ⟨(hchain _ _ _ _ hp₁ (hl _ _) (hrefl _) (hrefl _)).1,
          (hchain _ _ _ _ hp₁ (hl _ _) (hrefl _) (hrefl _)).1,
          hpairs _ _ _ _ _ _ _ hp₁ (hl _ _) (hrefl _) (hrefl _) (hl _ _) (hrefl _) (hrefl _)⟩
  have hx' : seriesCross P (γ t) (γ t) i m w = 0 := by
    refine seriesCross_apply_eq_zero fun i₁ i₂ k l hi hkl => ?_
    rcases (hγ t).eq_zero_or_weight i₁ (1 + k) with h1 | h1
    · rw [h1, crossContract_zero_left, Pi.zero_apply]
    rcases (hγ t).eq_zero_or_weight i₂ (1 + l) with h2 | h2
    · rw [h2, crossContract_zero_right P ((hγ t).isDistribution _ _), Pi.zero_apply]
    have hlt₁ : seriesRank (i₁, 1 + k) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    have hlt₂ : seriesRank (i₂, 1 + l) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    subst hkl
    refine crossContract_eq_zero ((hγ t).isDistribution _ _) ((hγ t).isDistribution _ _) P
      (isOpen_setOf_clustered hV₀.1 hK₂.isClosed) (fun x hx => hlow (i₁, 1 + k) hlt₁ t x hx)
      fun x hx y hy q q' hqq z hz hmem => ?_
    have hz' : z ∈ tsupport w := tsupport_castKernel_subset _ _ hz
    have hp₁ := (hsupp z hz').1
    have hy' := hlow (i₂, 1 + l) hlt₂ t y hy
    have key : ∀ c ∈ range x ∪ range y,
        ∃ b e, IsLinked V₀ (z p) b ∧ IsLinked V₀ b e ∧ IsLinked V₀ e c := by
      intro c hc
      rcases hmem p with ⟨q₀, hq₀⟩ | ⟨q₀, hq₀⟩
      · rw [← hq₀] at hp₁ ⊢
        exact exists_chain_of_linked hP₀ hK₁₂ hrefl hchain hx hy' hqq hp₁ hc
      · rw [← hq₀] at hp₁ ⊢
        exact exists_chain_of_linked hP₀ hK₁₂ hrefl hchain hy' hx (IsLinked.symm hqq) hp₁
          (union_comm (range x) (range y) ▸ hc)
    obtain ⟨b, e, hb, he, hei⟩ := key _ (hmem i')
    obtain ⟨b', e', hb', he', hej⟩ := key _ (hmem j')
    exact (hsupp z hz').2 ⟨(hchain _ _ _ _ hp₁ hb he hei).2.2, (hchain _ _ _ _ hp₁ hb' he' hej).2.2,
      hpairs _ _ _ _ _ _ _ hp₁ hb he hei hb' he' hej⟩
  rw [hc, hx', mul_zero, add_zero]

/-- **Observables stay in a compact subset of an open set.**  Along a solution of the linearised
flow whose kernel is small over a large enough compact set, a coefficient is supported in one
compact subset of `U` at every time if at time zero the coefficients of at most its weight are
supported in `C` and the interaction is clustered enough. -/
theorem exists_scale_support (a : ℕ × ℕ) {U C : Set M} (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C ⊆ U) :
    ∃ C', IsCompact C' ∧ C ⊆ C' ∧ C' ⊆ U ∧ ∃ V : Set (Fin 2 → M), IsDiagonalNhd V ∧
      ∃ K', IsCompact K' ∧
      ∀ (P : Kernel E 2) (γ η : ℝ → Series E), (∀ t, IsInteraction (γ t)) →
        (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
            (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
        (∀ t i k, IsDistribution (η t i k)) →
        (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => η t i m w)
            (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
        IsSmallOver (tsupport P) K' V →
        (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 + 1 →
          IsClusteredOver (distSupport (γ 0 b.1 b.2)) K' V) →
        (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
          distSupport (η 0 b.1 b.2) ⊆ univ.pi fun _ => C) →
        ∀ t, distSupport (η t a.1 a.2) ⊆ univ.pi fun _ => C' := by
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r →
      ∃ C', IsCompact C' ∧ C ⊆ C' ∧ C' ⊆ U ∧ ∃ V : Set (Fin 2 → M), IsDiagonalNhd V ∧
        ∃ K', IsCompact K' ∧
        ∀ (P : Kernel E 2) (γ η : ℝ → Series E), (∀ t, IsInteraction (γ t)) →
          (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
            HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
              (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
          (∀ t i k, IsDistribution (η t i k)) →
          (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
            HasDerivAt (fun t => η t i m w)
              (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
          IsSmallOver (tsupport P) K' V →
          (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 + 1 →
            IsClusteredOver (distSupport (γ 0 b.1 b.2)) K' V) →
          (∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
            distSupport (η 0 b.1 b.2) ⊆ univ.pi fun _ => C) →
          ∀ t, distSupport (η t a.1 a.2) ⊆ univ.pi fun _ => C' from this _ a rfl
  clear a
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr
  classical
  obtain ⟨s₀, hs₀⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  choose Cb hCb _ hCbU Vb hVb Kb hKb hsup using
    fun b : {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} =>
      ih (seriesRank b.1) (hr ▸ b.2.2) b.1 rfl
  have : Finite {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} :=
    Set.Finite.to_subtype (s₀.finite_toSet.subset fun _ hb => hb.1)
  obtain ⟨C₁, hC₁, hC₀₁, hC₁U, V₁, hV₁, hstep₁⟩ :=
    exists_link_compact (hC.union (isCompact_iUnion hCb)) hU (union_subset hCU (iUnion_subset hCbU))
  obtain ⟨C₂, hC₂, hC₁₂, hC₂U, V₂, hV₂, hstep₂⟩ := exists_link_compact hC₁ hU hC₁U
  obtain ⟨s₁, hs₁⟩ := exists_finset_weight_le (2 * a.1 + a.2 + 1)
  choose Vg hVg _ Kg hKg _ _ hclu using fun b : {b : ℕ × ℕ // b ∈ s₁} =>
    exists_scale_clustered (E := E) b.1 hC₁ hU hC₁U hV₂
  refine ⟨C₂, hC₂, subset_union_left.trans (hC₀₁.trans hC₁₂), hC₂U,
    V₁ ∩ ((⋂ b, Vb b) ∩ ⋂ b, Vg b),
    hV₁.inter ((IsDiagonalNhd.iInter hVb).inter (IsDiagonalNhd.iInter hVg)),
    (C ∪ ⋃ b, Cb b) ∪ ((⋃ b, Kb b) ∪ ⋃ b, Kg b),
    (hC.union (isCompact_iUnion hCb)).union ((isCompact_iUnion hKb).union (isCompact_iUnion hKg)),
    fun P γ η hγ hdγ hη hdη hP hγ₀ hη₀ t => ?_⟩
  have hlow : ∀ b : ℕ × ℕ, seriesRank b < seriesRank a → ∀ t,
      distSupport (η t b.1 b.2) ⊆ univ.pi fun _ => C ∪ ⋃ b, Cb b := fun b hb t =>
    have hw := weight_le_of_seriesRank_lt hb
    have hsub : Kb ⟨b, hs₀ b hw, hb⟩ ⊆ (C ∪ ⋃ b, Cb b) ∪ ((⋃ b, Kb b) ∪ ⋃ b, Kg b) :=
      (subset_iUnion Kb _).trans (subset_union_left.trans subset_union_right)
    (hsup ⟨b, hs₀ b hw, hb⟩ P γ η hγ hdγ hη hdη
      (hP.mono hsub fun x hx => mem_iInter.1 hx.2.1 _)
      (fun b' hb' => (hγ₀ b' (hb'.trans (Nat.add_le_add_right hw 1))).mono hsub
        fun x hx => mem_iInter.1 hx.2.1 _)
      (fun b' hb' => hη₀ b' (hb'.trans hw)) t).trans
      (pi_mono fun _ _ => (subset_iUnion Cb _).trans subset_union_right)
  have hglow : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 + 1 → ∀ t,
      IsClusteredOver (distSupport (γ t b.1 b.2)) C₁ V₂ := fun b hb =>
    have hsub : Kg ⟨b, hs₁ b hb⟩ ⊆ (C ∪ ⋃ b, Cb b) ∪ ((⋃ b, Kb b) ∪ ⋃ b, Kg b) :=
      (subset_iUnion Kg _).trans (subset_union_right.trans subset_union_right)
    hclu ⟨b, hs₁ b hb⟩ P γ hγ hdγ (hP.mono hsub fun x hx => mem_iInter.1 hx.2.2 _)
      fun b' hb' => (hγ₀ b' (hb'.trans hb)).mono hsub fun x hx => mem_iInter.1 hx.2.2 _
  obtain ⟨i, m⟩ := a
  intro z hz p _
  by_contra hzp
  refine notMem_distSupport (W := (fun z : Fin m → M => z p) ⁻¹' C₂ᶜ)
    (hC₂.isClosed.isOpen_compl.preimage (continuous_apply p)) hzp (fun w hw hsupp => ?_) hz
  have h0 : η 0 i m w = 0 := (hη 0 i m).apply_eq_zero_of_disjoint
    (disjoint_left.2 fun z' hz' hzF => hsupp hz'
      (hC₁₂ (hC₀₁ (Or.inl (hη₀ (i, m) le_rfl hzF p trivial)))))
  rw [← h0]
  refine eq_apply_zero_of_hasDerivAt_zero (f := fun t => η t i m w) (fun t => ?_) t
  convert hdη i m w hw t using 1
  have hc : hbarShift (fun _ => contract P) (η t) i m w = 0 := by
    rcases i with _ | i
    · rfl
    · have hlt : seriesRank (i, 2 + m) < seriesRank (i + 1, m) :=
        seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, Nat.lt_succ_self i⟩)
      exact contract_eq_zero (hη t i (2 + m)) P fun x hx _ hxw =>
        hsupp hxw (hC₁₂ (hC₀₁ (hlow (i, 2 + m) hlt t hx _ trivial)))
  have hx' : seriesCross P (γ t) (η t) i m w = 0 := by
    refine seriesCross_apply_eq_zero fun i₁ i₂ k l hi hkl => ?_
    rcases (hγ t).eq_zero_or_weight i₁ (1 + k) with h1 | h1
    · rw [h1, crossContract_zero_left, Pi.zero_apply]
    have hlt₂ : seriesRank (i₂, 1 + l) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    subst hkl
    refine crossContract_eq_zero ((hγ t).isDistribution _ _) (hη t _ _) P
      (isOpen_setOf_clustered hV₂.1 hC₁.isClosed)
      (fun x hx => hglow (i₁, 1 + k) (by simp only; omega) t x hx)
      fun x hx y hy q q' hqq z hz' hmem => ?_
    refine hsupp (tsupport_castKernel_subset _ _ hz') (?_ : z p ∈ C₂)
    have hy' : ∀ q, y q ∈ C ∪ ⋃ b, Cb b := fun q => hlow (i₂, 1 + l) hlt₂ t hy q trivial
    have hxq : x q ∈ C₁ := hstep₁ _ _ (hy' q')
      ((hP _ _ (IsLinked.symm hqq) (Or.inl (hy' q'))).mono fun x hx => hx.1)
    rcases hmem p with ⟨q₀, hq₀⟩ | ⟨q₀, hq₀⟩
    · rw [← hq₀]
      exact hstep₂ _ _ hxq (hx q hxq q q₀)
    · rw [← hq₀]
      exact hC₁₂ (hC₀₁ (hy' q₀))
  rw [hc, hx', add_zero]

end BVTheory

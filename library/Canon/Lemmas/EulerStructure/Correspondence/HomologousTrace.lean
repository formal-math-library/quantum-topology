/-
Homologous vector fields have the same traces.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Smoothing

/-!
# The traces of homologous vector fields

A homotopy of relative vector fields off a point is cut off near the point and divided into small
steps, and the fields of two consecutive steps are nowhere opposite.  So the chains traced by the
zeros differ, for two homologous fields, by a boundary.

## Main definitions

* `VectorFieldTrace.Differ`: the chains of two fields differ by a given chain, up to a boundary.
* `VectorFieldTrace.Tied`: they differ by a boundary.

## Main results

* `VectorFieldTrace.tied_of_homologous`: homologous fields.
-/

universe u

open Set Filter Bundle AlgebraicTopology SmoothEulerStructure
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A relative vector field has no zeros to be traced. -/
theorem IsTraceable.of_isRelativeVectorField {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) : IsTraceable I u :=
  ⟨hu.1, hu.2.2, fun x hx => (hu.2.1 x hx).elim, fun x hx => (hu.2.1 x hx).elim⟩

theorem zeroChain_eq_zero {u : ∀ x : M, TangentSpace I x} (hu : ∀ x, u x ≠ 0) :
    zeroChain I u = 0 := by
  rw [zeroChain, finsum_eq_zero_of_forall_eq_zero fun x => by rw [index_eq_zero (hu x), zero_zsmul]]

/-- No chain is carried by the empty set. -/
theorem carriedChains_empty : carriedChains (∅ : Set M) 1 = ⊥ :=
  le_bot_iff.1 (carriedChains_le fun _ hσ => (hσ ⟨stdSimplex.vertex 0, rfl⟩).elim)

/-- The continuous fields `u` and `u'` differ by the one-chain `z`: for some finitely many pairs of
fields which are nowhere opposite off given open sets, whenever chains are chosen for these pairs as
in `VectorFieldTrace.exists_chains`, the chains of `u` and `u'` differ by the sum of `z` and a
boundary. -/
def Differ (u u' : ∀ x : M, TangentSpace I x) (z : (intChains M).X 1) : Prop :=
  ∃ P : Set ((∀ x : M, TangentSpace I x) × (∀ x : M, TangentSpace I x) × Set M), P.Finite ∧
    (∀ p ∈ P, IsTraceable I p.1 ∧ IsTraceable I p.2.1 ∧ IsOpen p.2.2 ∧
      ∀ x ∉ p.2.2, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p.1 x + t • p.2.1 x ≠ 0) ∧
    ∀ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1),
      (∀ p ∈ P, ((intChains M).d 1 0).hom (c p.1) = R - zeroChain I p.1 ∧
        ((intChains M).d 1 0).hom (c p.2.1) = R - zeroChain I p.2.1 ∧
        c p.1 - c p.2.1 ∈ LinearMap.range ((intChains M).d 2 1).hom ⊔ carriedChains p.2.2 1) →
      c u - c u' - z ∈ LinearMap.range ((intChains M).d 2 1).hom

/-- The continuous fields `u` and `u'` are tied: they differ by a boundary. -/
def Tied (u u' : ∀ x : M, TangentSpace I x) : Prop := Differ u u' 0

variable {u u' u'' : ∀ x : M, TangentSpace I x} {z z' : (intChains M).X 1}

namespace Differ

/-- The chain may be changed by a boundary. -/
theorem congr (h : Differ u u' z) (hz : z - z' ∈ LinearMap.range ((intChains M).d 2 1).hom) :
    Differ u u' z' := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, h2, fun R c hc => ?_⟩
  have := add_mem (h3 R c hc) hz
  rwa [sub_add_sub_cancel] at this

theorem refl (u : ∀ x : M, TangentSpace I x) : Differ u u 0 :=
  ⟨∅, finite_empty, by simp, fun R c _ => by rw [sub_self, sub_zero]; exact zero_mem _⟩

theorem symm (h : Differ u u' z) : Differ u' u (-z) := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, h2, fun R c hc => ?_⟩
  have h4 : c u' - c u - -z = -(c u - c u' - z) := by abel
  rw [h4]
  exact neg_mem (h3 R c hc)

/-- The chains are added. -/
theorem trans (h : Differ u u' z) (h' : Differ u' u'' z') : Differ u u'' (z + z') := by
  obtain ⟨P, h1, h2, h3⟩ := h
  obtain ⟨P', h1', h2', h3'⟩ := h'
  refine ⟨P ∪ P', h1.union h1', fun p hp => hp.elim (h2 p) (h2' p), fun R c hc => ?_⟩
  have := add_mem (h3 R c fun p hp => hc p (Or.inl hp)) (h3' R c fun p hp => hc p (Or.inr hp))
  rwa [sub_add_sub_comm, sub_add_sub_cancel] at this

/-- Fields which are nowhere opposite off a contractible open set differ by the chains of this set
which join their zeros. -/
theorem of_contractibleSpace (hu : IsTraceable I u) (hu' : IsTraceable I u') {V : Set M}
    (hV : IsOpen V) [ContractibleSpace V]
    (h : ∀ x ∉ V, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • u' x ≠ 0) (hz : z ∈ carriedChains V 1)
    (hdz : ((intChains M).d 1 0).hom z = zeroChain I u' - zeroChain I u) : Differ u u' z := by
  refine ⟨{(u, u', V)}, finite_singleton _, ?_, fun R c hc => ?_⟩
  · rintro _ rfl
    exact ⟨hu, hu', hV, h⟩
  · obtain ⟨h1, h2, h3⟩ := hc _ rfl
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h3
    have h4 : c u - c u' - z = a + (b - z) := by
      rw [← hab]
      abel
    rw [h4]
    refine add_mem ha (mem_range_of_mem_carriedChains (sub_mem hb hz) ?_)
    obtain ⟨a', rfl⟩ := ha
    have h5 := congrArg ((intChains M).d 1 0).hom hab
    have h6 : ((intChains M).d 1 0).hom (((intChains M).d 2 1).hom a') = 0 :=
      congrArg (fun f => f.hom a') ((intChains M).d_comp_d 2 1 0)
    rw [map_add, h6, zero_add, map_sub, h1, h2, sub_sub_sub_cancel_left] at h5
    rw [map_sub, h5, hdz, sub_self]

/-- **The chain is unique** modulo boundaries. -/
theorem sub_mem [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    (h : Differ u u' z) (h' : Differ u u' z') :
    z - z' ∈ LinearMap.range ((intChains M).d 2 1).hom := by
  obtain ⟨P, h1, h2, h3⟩ := h
  obtain ⟨P', h1', h2', h3'⟩ := h'
  have hP : ∀ p ∈ P ∪ P', _ := fun p hp => hp.elim (h2 p) (h2' p)
  have : Finite ↥(P ∪ P') := h1.union h1'
  obtain ⟨R, c, hc⟩ := exists_chains (fun i : ↥(P ∪ P') => (hP i i.2).1)
    (fun i => (hP i i.2).2.1) (fun i => (hP i i.2).2.2.1) fun i => (hP i i.2).2.2.2
  have := Submodule.sub_mem _ (h3' R c fun p hp => hc ⟨p, Or.inr hp⟩)
    (h3 R c fun p hp => hc ⟨p, Or.inl hp⟩)
  rwa [sub_sub_sub_cancel_left] at this

end Differ

theorem Tied.refl (u : ∀ x : M, TangentSpace I x) : Tied u u := Differ.refl u

theorem Tied.trans (h : Tied u u') (h' : Tied u' u'') : Tied u u'' := by
  have := Differ.trans h h'
  rwa [add_zero] at this

/-- Relative fields which are nowhere opposite are tied. -/
theorem tied_of_segment_ne_zero (hu : IsRelativeVectorField I u) (hu' : IsRelativeVectorField I u')
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • u' x ≠ 0) : Tied u u' := by
  refine ⟨{(u, u', ∅)}, finite_singleton _, ?_, fun R c hc => ?_⟩
  · rintro _ rfl
    exact ⟨.of_isRelativeVectorField hu, .of_isRelativeVectorField hu', isOpen_empty,
      fun x _ => h x⟩
  · have h1 := (hc _ rfl).2.2
    rwa [carriedChains_empty, sup_bot_eq, ← sub_zero (c u - c u')] at h1

/-- Relative fields which agree off a contractible open set are tied. -/
theorem tied_of_eq (hu : IsRelativeVectorField I u) (hu' : IsRelativeVectorField I u') {V : Set M}
    (hV : IsOpen V) [ContractibleSpace V] (h : ∀ x ∉ V, u x = u' x) : Tied u u' := by
  refine Differ.of_contractibleSpace (.of_isRelativeVectorField hu) (.of_isRelativeVectorField hu')
    hV (fun x hx t _ => ?_) (zero_mem _) ?_
  · rw [h x hx, ← add_smul, sub_add_cancel, one_smul]
    exact hu'.2.1 x
  · rw [map_zero, zeroChain_eq_zero hu.2.1, zeroChain_eq_zero hu'.2.1, sub_self]

/-- **Homotopic relative fields are tied.** -/
theorem tied_of_homotopy [CompactSpace M] {G : ℝ → ∀ x : M, TangentSpace I x}
    (hG : Continuous fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle I M))
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, IsRelativeVectorField I (G t)) : Tied (G 0) (G 1) := by
  -- times at which the fields are nowhere opposite
  let T : Set (ℝ × ℝ) := {a | ∀ z ∈ (univ : Set M) ×ˢ Icc (0 : ℝ) 1,
    (1 - z.2) • G a.1 z.1 + z.2 • G a.2 z.1 ≠ 0}
  have hT : IsOpen T := by
    refine isOpen_iff_eventually.2 fun a ha => ?_
    refine (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun z hz => ?_
    have h1 : IsOpen {w : (ℝ × ℝ) × (M × ℝ) |
        (1 - w.2.2) • G w.1.1 w.2.1 + w.2.2 • G w.1.2 w.2.1 ≠ 0} :=
      Manifold.isOpen_setOf_tangent_ne_zero (p := fun w : (ℝ × ℝ) × (M × ℝ) => w.2.1)
        (Manifold.continuous_tangent_smul_add_smul (p := fun w : (ℝ × ℝ) × (M × ℝ) => w.2.1)
          (hG.comp (f := fun w : (ℝ × ℝ) × (M × ℝ) => (w.1.1, w.2.1)) (by fun_prop))
          (hG.comp (f := fun w : (ℝ × ℝ) × (M × ℝ) => (w.1.2, w.2.1)) (by fun_prop))
          (by fun_prop) (by fun_prop))
    exact h1.mem_nhds (ha z hz)
  have hdiag : (fun t : ℝ => (t, t)) '' Icc 0 1 ⊆ T := by
    rintro _ ⟨t, ht, rfl⟩ z -
    show (1 - z.2) • G t z.1 + z.2 • G t z.1 ≠ 0
    rw [← add_smul, sub_add_cancel, one_smul]
    exact (hrel t ht).2.1 z.1
  obtain ⟨δ, hδ, hδT⟩ := (isCompact_Icc.image (f := fun t : ℝ => (t, t))
    (by fun_prop)).exists_thickening_subset_open hT hdiag
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hstep : ∀ k : ℕ, k ≤ m + 1 → Tied (G 0) (G (k / (m + 1 : ℕ))) := by
    intro k
    induction k with
    | zero => intro _; simpa using Tied.refl (G 0)
    | succ k ih =>
      intro hk
      have hmem : ∀ j : ℕ, j ≤ m + 1 → (j : ℝ) / (m + 1 : ℕ) ∈ Icc (0 : ℝ) 1 := fun j hj =>
        ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hj)⟩
      have hkT : ((k : ℝ) / (m + 1 : ℕ), ((k + 1 : ℕ) : ℝ) / (m + 1 : ℕ)) ∈ T := ?_
      · exact (ih (by omega)).trans (tied_of_segment_ne_zero (hrel _ (hmem k (by omega)))
          (hrel _ (hmem _ hk)) fun x t ht => hkT (x, t) ⟨mem_univ x, ht⟩)
      refine hδT (Metric.mem_thickening_iff.2 ⟨_, ⟨(k : ℝ) / (m + 1 : ℕ), hmem k (by omega), rfl⟩,
        ?_⟩)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, ← sub_div]
      push_cast
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      exact_mod_cast hm
  have := hstep (m + 1) le_rfl
  rwa [div_self (by positivity)] at this

section Homologous

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- Relative fields which agree off one component, and are homotopic on this component with a point
removed, are tied. -/
theorem tied_of_homotopy_off_point (hu : IsRelativeVectorField I u)
    (hu' : IsRelativeVectorField I u') {x : M} (hoff : ∀ y ∉ connectedComponent x, u y = u' y)
    {F : ℝ → ∀ y : M, TangentSpace I y}
    (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ (connectedComponent x \ {x})))
    (hF' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x},
      F t y ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y (F t y)))
    (hF'' : ∀ y ∈ connectedComponent x \ {x}, F 0 y = u y ∧ F 1 y = u' y) : Tied u u' := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  set U := connectedComponent x \ {x} with hUdef
  have hU : IsOpen U := isOpen_connectedComponent.sdiff isClosed_singleton
  obtain ⟨V, hV, hxV, -, hVc⟩ := exists_isOpen_contractibleSpace (I := I) (x := x) univ_mem
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    (isClosed_singleton (x := x)) hV.isClosed_compl (disjoint_left.2 fun y hy hy' => hy' (hy ▸ hxV))
  rw [nhdsSet_singleton] at hχ0
  have hclamp : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmem : ∀ (t : ℝ) (y : M), max 0 (min 1 t) * χ y ∈ Icc (0 : ℝ) 1 := fun t y =>
    ⟨mul_nonneg (hclamp t).1 (hχI y).1, mul_le_one₀ (hclamp t).2 (hχI y).1 (hχI y).2⟩
  -- the homotopy cut off near the point
  let G : ℝ → ∀ y : M, TangentSpace I y := fun t y =>
    if y ∈ U then F (max 0 (min 1 t) * χ y) y else u y
  have hG : Continuous fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle I M) := by
    have hu2 : Continuous fun z : ℝ × M => (⟨z.2, u z.2⟩ : TangentBundle I M) :=
      hu.1.comp continuous_snd
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.2 ∈ U
    · have h1 : ContinuousOn (fun z : ℝ × M =>
          (⟨z.2, F (max 0 (min 1 z.1) * χ z.2) z.2⟩ : TangentBundle I M)) (univ ×ˢ U) :=
        hF.comp (f := fun z : ℝ × M => (max 0 (min 1 z.1) * χ z.2, z.2))
          (by have := χ.contMDiff.continuous; fun_prop) fun w hw => ⟨hmem w.1 w.2, hw.2⟩
      refine (h1.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz⟩)).congr ?_
      filter_upwards [continuous_snd.continuousAt (hU.mem_nhds hz)] with w hw
      exact congrArg (TotalSpace.mk w.2) (if_pos hw).symm
    · refine hu2.continuousAt.congr ?_
      by_cases hzx : z.2 = x
      · filter_upwards [continuous_snd.continuousAt (hzx ▸ hχ0 : ∀ᶠ y in 𝓝 z.2, χ y = 0)] with w hw
        refine congrArg (TotalSpace.mk w.2) ?_
        by_cases hwU : w.2 ∈ U
        · have hw0 : χ w.2 = 0 := hw
          simp only [G, if_pos hwU]
          rw [hw0, mul_zero]
          exact (hF'' _ hwU).1.symm
        · simp only [G, if_neg hwU]
      · have hzc : z.2 ∉ connectedComponent x := fun h => hz ⟨h, hzx⟩
        filter_upwards [continuous_snd.continuousAt
          (isClosed_connectedComponent.isOpen_compl.mem_nhds hzc)] with w hw
        exact congrArg (TotalSpace.mk w.2) (if_neg fun h => hw h.1).symm
  have hrel : ∀ t, IsRelativeVectorField I (G t) := fun t => by
    refine ⟨hG.comp (f := fun y => (t, y)) (by fun_prop), fun y => ?_, fun y hy => ?_⟩
    · by_cases hy : y ∈ U
      · simp only [G, if_pos hy]
        exact (hF' _ (hmem t y) y hy).1
      · simp only [G, if_neg hy]
        exact hu.2.1 y
    · by_cases hyU : y ∈ U
      · simp only [G, if_pos hyU]
        exact (hF' _ (hmem t y) y hyU).2 hy
      · simp only [G, if_neg hyU]
        exact hu.2.2 y hy
  have h0 : G 0 = u := funext fun y => by
    by_cases hy : y ∈ U
    · simpa [G, hy] using (hF'' y hy).1
    · simp [G, hy]
  have h1 := tied_of_homotopy hG fun t _ => hrel t
  rw [h0] at h1
  refine h1.trans (tied_of_eq (hrel 1) hu' hV fun y hy => ?_)
  have hχy : χ y = 1 := hχ1.self_of_nhdsSet y hy
  by_cases hyU : y ∈ U
  · simpa [G, hyU, hχy] using (hF'' y hyU).2
  · simp only [G, if_neg hyU]
    refine hoff y fun hyc => hyU ⟨hyc, fun h => hy (h ▸ hxV)⟩

/-- **Homologous relative fields are tied.** -/
theorem tied_of_homologous (hu : IsRelativeVectorField I u) (hu' : IsRelativeVectorField I u')
    (h : Homologous I u u') : Tied u u' := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M)
  -- the field `u'` on some components, `u` on the other ones
  let w : Finset (ConnectedComponents M) → ∀ y : M, TangentSpace I y := fun s y =>
    if (y : ConnectedComponents M) ∈ s then u' y else u y
  have hw : ∀ s, IsRelativeVectorField I (w s) := fun s => by
    refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y => ?_, fun y hy => ?_⟩
    · have hy : ∀ᶠ z : M in 𝓝 y, (z : ConnectedComponents M) = y :=
        ConnectedComponents.continuous_coe.continuousAt
          ((isOpen_discrete {(y : ConnectedComponents M)}).mem_nhds rfl)
      by_cases h1 : (y : ConnectedComponents M) ∈ s
      · refine hu'.1.continuousAt.congr ?_
        filter_upwards [hy] with z hz
        exact congrArg (TotalSpace.mk z) (if_pos (hz ▸ h1)).symm
      · refine hu.1.continuousAt.congr ?_
        filter_upwards [hy] with z hz
        exact congrArg (TotalSpace.mk z) (if_neg (hz ▸ h1)).symm
    · by_cases h1 : (y : ConnectedComponents M) ∈ s
      · simpa only [w, if_pos h1] using hu'.2.1 y
      · simpa only [w, if_neg h1] using hu.2.1 y
    · by_cases h1 : (y : ConnectedComponents M) ∈ s
      · simpa only [w, if_pos h1] using hu'.2.2 y hy
      · simpa only [w, if_neg h1] using hu.2.2 y hy
  have hstep : ∀ s, Tied u (w s) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact Tied.refl u
    | insert a s ha ih =>
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨F, hF, hF', hF''⟩ := h x
      refine ih.trans (tied_of_homotopy_off_point (hw _) (hw _) (x := x) (fun y hy => ?_) hF hF'
        fun y hy => ?_)
      · have h1 : (y : ConnectedComponents M) ≠ x := fun h2 =>
          hy (ConnectedComponents.coe_eq_coe'.1 h2)
        simp only [w, Finset.mem_insert, h1, false_or]
      · have h1 : (y : ConnectedComponents M) = x := ConnectedComponents.coe_eq_coe'.2 hy.1
        refine ⟨(hF'' y hy).1.trans ?_, (hF'' y hy).2.trans ?_⟩
        · simp only [w, h1, if_neg ha]
        · simp only [w, h1, Finset.mem_insert_self, if_true]
  have := hstep Finset.univ
  simpa only [w, Finset.mem_univ, if_true] using this

end Homologous

end VectorFieldTrace

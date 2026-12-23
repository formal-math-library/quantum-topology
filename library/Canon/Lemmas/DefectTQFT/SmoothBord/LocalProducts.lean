/-
Decorated manifolds are products along their strata.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Decorated
import Canon.Lemmas.OrientedStratified.ProductFiltration
import Canon.Lemmas.OrientedStratified.Topological

/-!
# Decorated manifolds along their strata

The neighbourhoods that adjacency maps allow are products of a stratum with a cone.  So decorated
closed manifolds, and decorated bordisms away from their ends, are products along their strata.  The
labels are constant along the strata.

## Main results

* `DefectTQFT.isProductFiltrationAt_of_mem_models`
* `DefectTQFT.DecoratedClosed.isProductAt`, `DefectTQFT.DecoratedBord.isProductAt`
* `DefectTQFT.DecoratedClosed.eventually_label_eq`, `DefectTQFT.DecoratedBord.eventually_label_eq`
-/

open Set Topology Filter

noncomputable section

universe u v

namespace DefectTQFT

open OrientedStratified Stratification SignedModel

variable {n : ℕ}

/-- The points off the origin as the product of the sphere with a line. -/
theorem isOpenEmbedding_exp_smul : IsOpenEmbedding fun p : UnitSphere n × (univ : Set ℝ) =>
    Real.exp p.2.1 • (p.1 : Euc (n + 1)) :=
  ((isOpen_compl_singleton (x := (0 : Euc (n + 1)))).isOpenEmbedding_subtypeVal.comp
    (homeomorphUnitSphereProd (Euc (n + 1))).symm.isOpenEmbedding).comp
      ((Homeomorph.refl _).prodCongr ((Homeomorph.Set.univ ℝ).trans
        Real.expOrderIso.toHomeomorph)).isOpenEmbedding

/-- The decorated neighbourhoods that adjacency maps allow are products along their strata. -/
theorem isProductFiltrationAt_of_mem_models {L : Fin (n + 1) → Type v}
    {F : (adjacencyLevel n).Maps L} {T : Decorated fullSpace L (Euc n)}
    (hT : T ∈ (adjacencyLevel n).models F) (x : Euc n) : IsProductFiltrationAt T.skeleton x := by
  induction n with
  | zero =>
    refine isProductFiltrationAt_of_eq_singleton ?_
    rw [T.skeleton_top]
    exact (eq_univ_of_forall fun y => Subsingleton.elim y x).symm
  | succ n ih =>
    rcases hT with ⟨T', hT', rfl⟩ | ⟨a, ε, S, hS, rfl⟩
    · have h := ((ih hT' (eucProdHomeomorph n x).1).prod (eucProdHomeomorph n x).2).map
        (eucProdHomeomorph n).symm.isOpenEmbedding (G := T'.lineCylinder.skeleton) fun j y =>
          iff_of_eq (congrArg (· ∈ prodSkeleton T'.skeleton univ j)
            ((eucProdHomeomorph n).apply_symm_apply y))
      simpa using h
    · rcases eq_or_ne x 0 with rfl | h0
      · exact isProductFiltrationAt_of_eq_singleton rfl
      · obtain ⟨T', hT', f, hf, ⟨y, hy⟩, h⟩ := S.2.2.2.2 (direction x h0)
        have h1 := (((ih hT' y).map hf fun j z => (h z).1.2.1.self_of_nhds j).prod
          (K := univ) ⟨Real.log ‖x‖, trivial⟩).map isOpenEmbedding_exp_smul
            (G := (S.1.cone a ε).skeleton) fun j y => by
              cases j with
              | zero => exact iff_of_false (exp_smul_ne_zero _ _) id
              | succ j =>
                refine ⟨fun h => ?_, fun h _ => ?_⟩
                · have := h (exp_smul_ne_zero _ _)
                  rwa [direction_exp_smul] at this
                · rwa [direction_exp_smul]
        rw [hy] at h1
        simpa [direction, smul_smul, Real.exp_log (norm_pos_iff.2 h0), h0] using h1

variable {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}

/-- Labels that are constant along a subset near a point stay so under open embeddings. -/
theorem eventually_label_eq {X Y Λ : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsOpenEmbedding f) {A : Set X} {B : Set Y} (hAB : ∀ x, f x ∈ B ↔ x ∈ A) {k : X → Λ}
    {l : Y → Λ} {x : X} (hl : ∀ x, l (f x) = k x) (h : ∀ᶠ y in 𝓝[A] x, k y = k x) :
    ∀ᶠ y in 𝓝[B] f x, l y = l (f x) := by
  rw [← hf.map_nhdsWithin_preimage_eq, eventually_map, show f ⁻¹' B = A from Set.ext hAB]
  exact h.mono fun y hy => by rw [hl, hl, hy]

theorem _root_.OrientedStratified.Decorated.eventually_label_eq {C : ∀ j, Set (Fin j → ℝ)}
    {L : Fin (n + 1) → Type v} {X : Type*} [TopologicalSpace X] (T : Decorated C L X) {j : ℕ}
    {x : X} (hx : x ∈ T.stratum j) : ∀ᶠ y in 𝓝[T.stratum j] x, T.label y = T.label x := by
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact (IsLocallyConstant.iff_eventually_eq _).1 (T.isLocallyConstant j) ⟨x, hx⟩

namespace DecoratedClosed

variable (M : DecoratedClosed F)

/-- The labels are constant along the strata. -/
theorem eventually_label_eq {j : ℕ} {x : M.carrier} (hx : x ∈ M.strat.stratum j) :
    ∀ᶠ y in 𝓝[M.strat.stratum j] x, M.label y = M.label x := by
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := M.isLabelledAt x
  have hs : ∀ z, f z ∈ M.strat.stratum j ↔ z ∈ T.stratum j := fun z =>
    mem_stratum_iff (h z).1.2.1.self_of_nhds _
  exact DefectTQFT.eventually_label_eq hf hs (fun z => (h z).2)
    ((T.eventually_label_eq ((hs y).1 hx)).mono fun z hz => congrArg Decorated.raise hz)

/-- The labels are constant along the strata of the product with the half line. -/
theorem eventually_label_fst_eq {j : ℕ} {p : M.carrier × (Ici 0 : Set ℝ)}
    (hp : p ∈ M.strat.prodHalf.stratum j) :
    ∀ᶠ q in 𝓝[M.strat.prodHalf.stratum j] p, M.label q.1 = M.label p.1 := by
  cases j with
  | zero => exact absurd hp.1 id
  | succ j =>
    refine Tendsto.eventually ?_ (M.eventually_label_eq (mem_stratumOf_prodSkeleton.1 hp))
    exact tendsto_nhdsWithin_iff.2 ⟨continuous_fst.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun q hq => mem_stratumOf_prodSkeleton.1 hq⟩

/-- A decorated manifold is a product along its strata. -/
theorem isProductAt (x : M.carrier) : M.strat.IsProductAt x := fun j hx => by
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := M.isLabelledAt x
  refine ⟨?_, (isProductFiltrationAt_of_mem_models hT y).map hf
    (fun j z => (h z).1.2.1.self_of_nhds j) j hx⟩
  obtain ⟨c, hc, hxc⟩ := (M.strat.strataAtlas j).exists_mem_source ⟨f y, hx⟩
  exact ⟨c, hc, hxc, by simp [fullSpace]⟩

end DecoratedClosed

namespace DecoratedBord

variable {M N : DecoratedClosed F} (B : DecoratedBord M N)

/-- The labels are constant along the strata. -/
theorem eventually_label_eq {j : ℕ} {x : B.carrier} (hx : x ∈ B.strat.stratum j) :
    ∀ᶠ y in 𝓝[B.strat.stratum j] x, B.label y = B.label x := by
  by_cases hi : x ∈ B.strat.interior
  · obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := B.isLabelledAt x hi
    have hs : ∀ z, f z ∈ B.strat.stratum j ↔ z ∈ T.stratum j := fun z =>
      mem_stratum_iff (h z).1.2.1.self_of_nhds _
    exact DefectTQFT.eventually_label_eq hf hs (fun z => (h z).2)
      (T.eventually_label_eq ((hs y).1 hx))
  · rcases B.boundary_eq.subset hi with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hs : ∀ p, B.inCollar.toFun p ∈ B.strat.stratum j ↔ p ∈ M.strat.prodHalf.stratum j :=
        fun p => mem_stratum_iff (B.inCollar.isOrientedIsoAt p).2.1.self_of_nhds _
      exact DefectTQFT.eventually_label_eq B.inCollar.isOpenEmbedding hs B.label_in
        (M.eventually_label_fst_eq ((hs _).1 hx))
    · have hs : ∀ p, B.outCollar.toFun p ∈ B.strat.stratum j ↔ p ∈ N.strat.prodHalf.stratum j :=
        fun p => mem_stratum_iff (B.outCollar.isOrientedIsoAt p).2.1.self_of_nhds _
      exact DefectTQFT.eventually_label_eq B.outCollar.isOpenEmbedding hs B.label_out
        (N.eventually_label_fst_eq ((hs _).1 hx))

/-- Inside, a decorated bordism is a product along its strata. -/
theorem isProductAt {x : B.carrier} (hx : x ∈ B.strat.interior) : B.strat.IsProductAt x :=
  fun j hxj => by
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := B.isLabelledAt x hx
  exact ⟨(B.neat j ⟨_, hxj⟩).2 hx, (isProductFiltrationAt_of_mem_models hT y).map hf
    (fun j z => (h z).1.2.1.self_of_nhds j) j hxj⟩

end DecoratedBord

end DefectTQFT

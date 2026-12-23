/-
Newman's theorem on periodic homeomorphisms of manifolds.
-/
import Canon.Lemmas.ComplementaryLemmas.Newman.Prime

/-!
# Newman's theorem

Let `M` be a Hausdorff space with charts in `ℝⁿ` and `f : M → M` a continuous map with `f^m = id`
for some `m > 0`.  The set of points near which `f` is the identity is open and closed; so if `M` is
connected and `f` is the identity on a non-empty open set, then `f` is the identity.  The same holds
for the elements of a finite group that acts on `M` by continuous maps.

## Main results

* `ComplementaryLemmas.Newman.isClopen_interior_fixed`: **Newman's theorem**.
* `ComplementaryLemmas.Newman.isClopen_interior_fixedBy`: finite groups.
-/

open Function Set Topology

namespace ComplementaryLemmas.Newman

variable {n m : ℕ}

/-- Newman's theorem for connected open pieces of `ℝⁿ`. -/
theorem eq_self_of_isOpenEmbedding {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {j : C(X, EuclideanSpace ℝ (Fin n))} (hj : IsOpenEmbedding j) {f : C(X, X)} (hm : 0 < m)
    (hper : ∀ x, f^[m] x = x) (hfix : (interior {x | f x = x}).Nonempty) (x : X) : f x = x := by
  cases n with
  | zero => exact hj.injective (Subsingleton.elim _ _)
  | succ d =>
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | h1
      · have := hper x
        rwa [← h1] at this
      · have : Fact m.minFac.Prime := ⟨Nat.minFac_prime (ne_of_gt h1)⟩
        obtain ⟨l, hl⟩ := m.minFac_dvd
        have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hl
          exact hm.ne' hl
        have hlm : l < m := by
          have h2 := (Fact.out : m.minFac.Prime).one_lt
          calc l = 1 * l := (one_mul l).symm
            _ < m.minFac * l := Nat.mul_lt_mul_of_pos_right h2 hl0
            _ = m := hl.symm
        refine ih l hlm hl0 fun y => eq_self_of_prime (p := m.minFac) hj
          (f := ⟨f^[l], f.continuous.iterate l⟩) (fun y => ?_) ?_ y
        · change (f^[l])^[m.minFac] y = y
          rw [← iterate_mul, mul_comm, ← hl, hper]
        · exact hfix.mono (interior_mono fun y hy => iterate_fixed hy l)

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- **Newman's theorem.**  The points near which a periodic map of a manifold is the identity form
an open and closed set. -/
theorem isClopen_interior_fixed
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {f : M → M} (hf : Continuous f) (hm : 0 < m) (hper : ∀ x, f^[m] x = x) :
    IsClopen (interior {x | f x = x}) := by
  refine ⟨isClosed_of_closure_subset fun z hz => ?_, isOpen_interior⟩
  have hfz : f z = z := (isClosed_eq hf continuous_id).closure_interior_subset hz
  obtain ⟨e, he⟩ := hM z
  -- a connected open neighbourhood inside the domain of the chart that the map keeps
  let V₀ : Set M := ⋂ i ∈ Finset.range m, f^[i] ⁻¹' e.source
  have hV₀ : IsOpen V₀ := isOpen_biInter_finset fun i _ => e.open_source.preimage (hf.iterate i)
  have hzV₀ : z ∈ V₀ := mem_iInter₂.2 fun i _ => by rwa [mem_preimage, iterate_fixed hfz]
  have hfV₀ : MapsTo f V₀ V₀ := fun x hx => mem_iInter₂.2 fun i _ => by
    have h1 := mem_iInter₂.1 hx ((i + 1) % m) (Finset.mem_range.2 (Nat.mod_lt _ hm))
    rw [mem_preimage, IsPeriodicPt.iterate_mod_apply (hper x)] at h1
    exact h1
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := univ
      chartAt := fun x => (hM x).choose
      mem_chart_source := fun x => (hM x).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let V : Set M := connectedComponentIn V₀ z
  have hV : IsOpen V := hV₀.connectedComponentIn
  have hzV : z ∈ V := mem_connectedComponentIn hzV₀
  have hVe : V ⊆ e.source := fun x hx =>
    mem_iInter₂.1 (connectedComponentIn_subset V₀ z hx) 0 (Finset.mem_range.2 hm)
  have hfV : MapsTo f V V := mapsTo_iff_image_subset.2
    ((isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
      ⟨z, hzV, hfz⟩ (image_subset_iff.2 fun x hx => hfV₀ (connectedComponentIn_subset V₀ z hx)))
  have : PreconnectedSpace V := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  -- the map is the identity there
  let j : C(V, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => e x, e.continuousOn.comp_continuous continuous_subtype_val fun x => hVe x.2⟩
  have hj : IsOpenEmbedding j :=
    e.isOpenEmbedding_restrict.comp (.inclusion hVe (hV.preimage continuous_subtype_val))
  let fV : C(V, V) := ⟨hfV.restrict f V V, hf.restrict hfV⟩
  have hiter : ∀ i (y : V), ((fV^[i] y : V) : M) = f^[i] y := fun i y => by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  have hfix : (interior {x | fV x = x}).Nonempty := by
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 hz V (hV.mem_nhds hzV)
    refine ⟨⟨y, hyV⟩, mem_interior.2 ⟨Subtype.val ⁻¹' interior {x | f x = x}, fun x hx => ?_,
      isOpen_interior.preimage continuous_subtype_val, hy⟩⟩
    exact Subtype.ext (interior_subset hx : (x : M) ∈ {x | f x = x})
  refine mem_interior.2 ⟨V, fun x hx => ?_, hV, hzV⟩
  exact congrArg Subtype.val (eq_self_of_isOpenEmbedding hj hm
    (fun y => Subtype.ext ((hiter m y).trans (hper y))) hfix ⟨x, hx⟩)

variable {G : Type*} [Group G] [Finite G] [MulAction G M] [ContinuousConstSMul G M]

/-- **Newman's theorem for finite groups.**  The points near which an element of a finite group
acts as the identity form an open and closed set. -/
theorem isClopen_interior_fixedBy
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) (g : G) :
    IsClopen (interior (MulAction.fixedBy M g)) :=
  isClopen_interior_fixed hM (continuous_const_smul g) (orderOf_pos g) fun x => by
    rw [smul_iterate, pow_orderOf_eq_one]
    exact one_smul G x

end ComplementaryLemmas.Newman

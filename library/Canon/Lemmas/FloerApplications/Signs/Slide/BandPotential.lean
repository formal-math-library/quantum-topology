/-
Functions on the regions cut along the arc of a band differ from the regions' by one potential.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows

/-!
# The potential of a band arc

Cut the regions along a closed set `A` that near itself has two sides `O₊`, `O₋`, as an arc
between two circles has in a band about it.  A component of a cut region is the whole region or
holds one of the sides.  So for one indicator `σ` a function that is constant on the cut regions
changes within every region by the change of `σ` times its change between the two sides.

## Main results

* `FarFloer.Signs.exists_side`: the indicator.
* `FarFloer.Signs.exists_bandPotential`: the change of the values at far points.
-/

open Set HeegaardFloer Manifold3

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S]

/-- Cut the regions of an open set `T` along a closed `A` whose neighbourhood `O` in `T` falls,
off `A`, into connected parts `O₊` and `O₋` through `p` and `m`: a component of the cut regions is
a whole region of `T` or that of `p` or that of `m`. -/
theorem connectedComponentIn_sdiff_cases [LocallyConnectedSpace S] {T A O Op Om : Set S}
    (hT : IsOpen T) (hA : IsClosed A) (hO : IsOpen O) (hAO : A ∩ T ⊆ O)
    (hsplit : O \ A ⊆ Op ∪ Om) (hp : IsPreconnected Op) (hm : IsPreconnected Om)
    (hpA : Op ⊆ T \ A) (hmA : Om ⊆ T \ A) {p m : S} (hpp : p ∈ Op) (hmm : m ∈ Om) {u : S}
    (hu : u ∈ T \ A) :
    connectedComponentIn (T \ A) u = connectedComponentIn T u ∨
      connectedComponentIn (T \ A) u = connectedComponentIn (T \ A) p ∨
      connectedComponentIn (T \ A) u = connectedComponentIn (T \ A) m := by
  set C := connectedComponentIn (T \ A) u with hC
  set R := connectedComponentIn T u with hR
  by_cases hmeet : (C ∩ O).Nonempty
  · obtain ⟨x, hxC, hxO⟩ := hmeet
    rcases hsplit ⟨hxO, (connectedComponentIn_subset _ _ hxC).2⟩ with hx | hx
    · refine Or.inr (Or.inl ((connectedComponentIn_eq hxC).trans ?_))
      exact (connectedComponentIn_eq (hp.subset_connectedComponentIn hpp hpA hx)).symm
    · refine Or.inr (Or.inr ((connectedComponentIn_eq hxC).trans ?_))
      exact (connectedComponentIn_eq (hm.subset_connectedComponentIn hmm hmA hx)).symm
  · -- no point of the region is on the frontier of the component
    refine Or.inl (Subset.antisymm (connectedComponentIn_mono _ sdiff_subset) fun y hy => ?_)
    have hCo : IsOpen C := (hT.sdiff hA).connectedComponentIn
    have hcl : ∀ x ∈ R, x ∈ closure C → x ∈ C := fun x hxR hx => by
      have hxT : x ∈ T := connectedComponentIn_subset _ _ hxR
      by_cases hxA : x ∈ A
      · obtain ⟨z, hzO, hzC⟩ := mem_closure_iff.1 hx O hO (hAO ⟨hxA, hxT⟩)
        exact absurd ⟨z, hzC, hzO⟩ hmeet
      · obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 hx _ (hT.sdiff hA).connectedComponentIn
          (mem_connectedComponentIn (show x ∈ T \ A from ⟨hxT, hxA⟩))
        rw [hC, connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn ⟨hxT, hxA⟩
    by_contra hyC
    obtain ⟨x, hxR, hxC, hxC'⟩ := isPreconnected_connectedComponentIn C (closure C)ᶜ hCo
      isClosed_closure.isOpen_compl (fun x hx => (em (x ∈ closure C)).imp (hcl x hx) id)
      ⟨u, mem_connectedComponentIn hu.1, mem_connectedComponentIn hu⟩
      ⟨y, hy, fun h => hyC (hcl y hy h)⟩
    exact hxC' (subset_closure hxC)

/-- **The indicator of one side.**  One function `σ` gives, for every function `g` on a set `Q`
through `p` and `m` that takes one value on each component of the cut regions, its change within
a region of `T` from that between the sides. -/
theorem exists_side [LocallyConnectedSpace S] {T A O Op Om Q : Set S}
    (hT : IsOpen T) (hA : IsClosed A) (hO : IsOpen O) (hAO : A ∩ T ⊆ O)
    (hsplit : O \ A ⊆ Op ∪ Om) (hp : IsPreconnected Op) (hm : IsPreconnected Om)
    (hpA : Op ⊆ T \ A) (hmA : Om ⊆ T \ A) {p m : S} (hpp : p ∈ Op) (hmm : m ∈ Om)
    (hQ : Q ⊆ T \ A) (hpQ : p ∈ Q) (hmQ : m ∈ Q) :
    ∃ σ : S → ℤ, ∀ g : S → ℤ,
      (∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (T \ A) u → g v = g u) →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn T u →
        g v - g u = (σ v - σ u) * (g p - g m) := by
  classical
  set P := connectedComponentIn (T \ A) p with hP
  set M := connectedComponentIn (T \ A) m with hM
  refine ⟨fun x => if x ∈ P \ M then 1 else 0, fun g hg u hu v hv huv => ?_⟩
  have hcase := fun x (hx : x ∈ Q) => connectedComponentIn_sdiff_cases hT hA hO hAO hsplit hp
    hm hpA hmA hpp hmm (hQ hx)
  have hself : ∀ x ∈ Q, x ∈ connectedComponentIn (T \ A) x := fun x hx =>
    mem_connectedComponentIn (hQ hx)
  -- far points in one component of a cut region
  have hsame : v ∈ connectedComponentIn (T \ A) u →
      g v - g u = ((if v ∈ P \ M then 1 else 0) - if u ∈ P \ M then 1 else 0) * (g p - g m) := by
    intro h
    have e := connectedComponentIn_eq h
    have hiff : ∀ x, (v ∈ connectedComponentIn (T \ A) x ↔ u ∈ connectedComponentIn (T \ A) x) :=
      fun x => ⟨fun hx => connectedComponentIn_eq hx ▸ e ▸ hself u hu,
        fun hx => connectedComponentIn_eq hx ▸ h⟩
    rw [hg u hu v hv h, if_congr (show v ∈ P \ M ↔ u ∈ P \ M by
      rw [mem_sdiff, mem_sdiff, hiff p, hiff m]) rfl rfl]
    ring
  rcases hcase u hu with h | h | h <;> rcases hcase v hv with h' | h' | h'
  case inl.inl | inl.inr.inl | inl.inr.inr => exact hsame (h.symm ▸ huv)
  case inr.inl.inl | inr.inr.inl =>
    refine hsame ?_
    have := h'.symm ▸ (connectedComponentIn_eq huv ▸ mem_connectedComponentIn (hQ hu).1)
    exact connectedComponentIn_eq this ▸ hself v hv
  case inr.inl.inr.inl => exact hsame (by rw [h, ← h']; exact hself v hv)
  case inr.inr.inr.inr => exact hsame (by rw [h, ← h']; exact hself v hv)
  case inr.inl.inr.inr =>
    by_cases he : P = M
    · exact hsame (by rw [h, ← hP, he, hM, ← h']; exact hself v hv)
    · have hu' : u ∈ P := hP ▸ h ▸ hself u hu
      have hv' : v ∈ M := hM ▸ h' ▸ hself v hv
      have hu'' : u ∉ M := fun hx => he ((connectedComponentIn_eq hu').trans
        (connectedComponentIn_eq hx).symm)
      have e1 : g u = g p := hg p hpQ u hu hu'
      have e2 : g v = g m := hg m hmQ v hv hv'
      beta_reduce
      rw [if_neg fun hx => hx.2 hv', if_pos ⟨hu', hu''⟩, e1, e2]
      ring
  case inr.inr.inr.inl =>
    by_cases he : P = M
    · exact hsame (by rw [h, ← hM, ← he, hP, ← h']; exact hself v hv)
    · have hu' : u ∈ M := hM ▸ h ▸ hself u hu
      have hv' : v ∈ P := hP ▸ h' ▸ hself v hv
      have hv'' : v ∉ M := fun hx => he ((connectedComponentIn_eq hv').trans
        (connectedComponentIn_eq hx).symm)
      have e1 : g u = g m := hg m hmQ u hu hu'
      have e2 : g v = g p := hg p hpQ v hv hv'
      beta_reduce
      rw [if_pos ⟨hv', hv''⟩, if_neg fun hx => hx.2 hu', e1, e2]
      ring

variable [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Circle → S}

/-- **The band potential.**  Let far points be joined within the cut regions past whatever misses
`K`.  Then one `σ` gives, for every function constant on the regions of the curves and such a set
`D`, its change within a region of `a` and `b` as that of `σ` times its change across the band. -/
theorem exists_bandPotential (hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet b))
    {A O Op Om Q K : Set S} (hA : IsClosed A) (hO : IsOpen O)
    (hAO : A ∩ (univ \ (circleSet a ∪ circleSet b)) ⊆ O)
    (hsplit : O \ A ⊆ Op ∪ Om) (hp : IsPreconnected Op) (hm : IsPreconnected Om)
    (hpA : Op ⊆ (univ \ (circleSet a ∪ circleSet b)) \ A)
    (hmA : Om ⊆ (univ \ (circleSet a ∪ circleSet b)) \ A) {p m : S} (hpp : p ∈ Op) (hmm : m ∈ Om)
    (hQ : Q ⊆ (univ \ (circleSet a ∪ circleSet b)) \ A) (hpQ : p ∈ Q) (hmQ : m ∈ Q)
    (hjoin : ∀ D, Disjoint D K → ∀ u ∈ Q, ∀ v ∈ Q,
      v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ A) u →
        v ∈ connectedComponentIn (((univ \ (circleSet a ∪ circleSet b)) \ A) \ D) u) :
    ∃ σ : S → ℤ, ∀ D, Disjoint D K → ∀ f : S → ℤ,
      (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D,
        ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u) →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (σ v - σ u) * (f p - f m) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨σ, hσ⟩ := exists_side (isOpen_univ.sdiff (hclosed.1.union hclosed.2)) hA hO hAO
    hsplit hp hm hpA hmA hpp hmm hQ hpQ hmQ
  refine ⟨σ, fun D hD f hf => hσ f fun u hu v hv huv => ?_⟩
  have h := hjoin D hD u hu v hv huv
  have hsub : ((univ \ (circleSet a ∪ circleSet b)) \ A) \ D ⊆
      (univ \ (circleSet a ∪ circleSet b)) \ D := sdiff_subset_sdiff_left sdiff_subset
  exact hf u (hsub (connectedComponentIn_nonempty_iff.1 ⟨v, h⟩)) v
    (connectedComponentIn_mono _ hsub h)

end FarFloer.Signs

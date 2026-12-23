/-
Diagrams that agree away from the regions of their basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Lemmas.Sutured.Decomposition.SheetEuler

/-!
# Diagrams that agree away from the regions of the basepoints

A region of a pointed diagram is blocked when it has a basepoint.  A homeomorphism of open pieces of
two surfaces matches the unblocked parts of two diagrams when it takes the circles of the one to
those of the other, and the complement of each piece lies in the blocked regions and meets each of
them.  Then unblocked regions go to unblocked regions.

## Main definitions and results

* `FloerAnalysis.MatchesUnblocked`: the matched diagrams.
* `FloerAnalysis.IsHolomorphicMatch`: the same for a biholomorphism and families of curves.
* `FloerAnalysis.IsHolomorphicMatch.image_region`: unblocked regions go to such regions.
-/

noncomputable section

open Set Metric Topology Function SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

section Topology

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d d' k k' : ℕ}

/-- The homeomorphism `e` of open pieces of two surfaces *matches the unblocked parts* of two
diagrams, a region being blocked when it has a basepoint: it takes the circles of the one to
those of the other, and the points outside its source, or its target, lie in the regions of the
basepoints, some in each. -/
structure MatchesUnblocked (e : OpenPartialHomeomorph S S') (α β : Fin d → Circle → S)
    (w : Fin k → S) (α' β' : Fin d' → Circle → S') (w' : Fin k' → S') : Prop where
  lower_subset : ∀ i, range (α i) ⊆ e.source
  upper_subset : ∀ i, range (β i) ⊆ e.source
  lower_eq : range (fun i => range (e ∘ α i)) = range (range ∘ α')
  upper_eq : range (fun i => range (e ∘ β i)) = range (range ∘ β')
  region : ∀ p ∉ e.source, ∃ i, p ∈ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ (w i)
  region' : ∀ p ∉ e.target,
    ∃ i, p ∈ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (w' i)
  exists_notMem : ∀ i, ∃ p ∉ e.source,
    p ∈ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ (w i)
  exists_notMem' : ∀ i, ∃ p ∉ e.target,
    p ∈ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (w' i)

namespace MatchesUnblocked

variable {e : OpenPartialHomeomorph S S'} {α β : Fin d → Circle → S} {w : Fin k → S}
  {α' β' : Fin d' → Circle → S'} {w' : Fin k' → S'}

/-- The images of circles lie in the target, and the inverse takes them back. -/
theorem symm_aux {γ : Fin d → Circle → S} {γ' : Fin d' → Circle → S'}
    (hγ : ∀ i, range (γ i) ⊆ e.source)
    (h : range (fun i => range (e ∘ γ i)) = range (range ∘ γ')) :
    (∀ i, range (γ' i) ⊆ e.target) ∧
      range (fun i => range (e.symm ∘ γ' i)) = range (range ∘ γ) := by
  have hback : ∀ i, e.symm '' range (e ∘ γ i) = range (γ i) := fun i => by
    rw [range_comp, image_image]
    exact (image_congr fun x hx => e.left_inv (hγ i hx)).trans (image_id' _)
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ : range (γ' i) ∈ range fun i => range (e ∘ γ i) := h ▸ mem_range_self i
    rw [← show e '' range (γ j) = range (γ' i) from (range_comp _ _).symm.trans hj]
    exact image_subset_iff.2 fun x hx => e.map_source (hγ j hx)
  · have h1 := congrArg (fun F : Set (Set S') => (e.symm '' ·) '' F) h
    rw [← range_comp, ← range_comp] at h1
    rw [show range ∘ γ = (e.symm '' ·) ∘ fun i => range (e ∘ γ i) from
      funext fun i => (hback i).symm, h1]
    exact congrArg range (funext fun i => range_comp _ _)

/-- The inverse matches the unblocked parts backwards. -/
theorem symm (h : MatchesUnblocked e α β w α' β' w') : MatchesUnblocked e.symm α' β' w' α β w where
  lower_subset := (symm_aux h.lower_subset h.lower_eq).1
  upper_subset := (symm_aux h.upper_subset h.upper_eq).1
  lower_eq := (symm_aux h.lower_subset h.lower_eq).2
  upper_eq := (symm_aux h.upper_subset h.upper_eq).2
  region := h.region'
  region' := h.region
  exists_notMem := h.exists_notMem'
  exists_notMem' := h.exists_notMem

/-- On the source the points of circles go to those of their images. -/
theorem mem_circleSet_iff {γ : Fin d → Circle → S} {γ' : Fin d' → Circle → S'}
    (hγ : ∀ i, range (γ i) ⊆ e.source)
    (h : range (fun i => range (e ∘ γ i)) = range (range ∘ γ')) {q : S} (hq : q ∈ e.source) :
    q ∈ Manifold3.circleSet γ ↔ e q ∈ Manifold3.circleSet γ' := by
  rw [Transport.circleSet_eq_image h]
  refine ⟨mem_image_of_mem e, ?_⟩
  rintro ⟨x, hx, hxq⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact e.injOn (hγ i hi) hq hxq ▸ hx

/-- On the source the points of the lower circles are those that go to lower circles. -/
theorem mem_lower_iff (h : MatchesUnblocked e α β w α' β' w') {q : S} (hq : q ∈ e.source) :
    q ∈ Manifold3.circleSet α ↔ e q ∈ Manifold3.circleSet α' :=
  mem_circleSet_iff h.lower_subset h.lower_eq hq

/-- On the source the points of the upper circles are those that go to upper circles. -/
theorem mem_upper_iff (h : MatchesUnblocked e α β w α' β' w') {q : S} (hq : q ∈ e.source) :
    q ∈ Manifold3.circleSet β ↔ e q ∈ Manifold3.circleSet β' :=
  mem_circleSet_iff h.upper_subset h.upper_eq hq

/-- On the source the points of the circles are those that go to circles. -/
theorem mem_circles_iff (h : MatchesUnblocked e α β w α' β' w') {q : S} (hq : q ∈ e.source) :
    (q ∈ ⋃ j, range (α j) ∪ range (β j)) ↔ e q ∈ ⋃ j, range (α' j) ∪ range (β' j) := by
  rw [iUnion_union_distrib, iUnion_union_distrib]
  exact or_congr (h.mem_lower_iff hq) (h.mem_upper_iff hq)

/-- Disjoint circles and their images are numbered by one another. -/
theorem exists_equiv {γ : Fin d → Circle → S} {γ' : Fin d' → Circle → S'}
    (hγ : ∀ i, range (γ i) ⊆ e.source)
    (h : range (fun i => range (e ∘ γ i)) = range (range ∘ γ'))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hd' : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j))) :
    ∃ τ : Fin d ≃ Fin d', ∀ i, range (γ' (τ i)) = e '' range (γ i) := by
  have hinj : Injective fun i => range (e ∘ γ i) := fun i j hij =>
    Transport.injective_range_of_disjoint hd <| (e.injOn.image_eq_image_iff (hγ i) (hγ j)).1 <| by
      rw [← range_comp, ← range_comp]
      exact hij
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint hd') hinj h.symm
  exact ⟨τ, fun i => (hτ i).symm.trans (range_comp _ _)⟩

/-- **A match on a smaller piece of a homeomorphic surface.**  It is enough that the open piece `U`
contains all points outside the blocked regions of the first diagram, and the points that go outside
those of the second. -/
theorem trans_homeomorph {T : Type*} [TopologicalSpace T] (h : MatchesUnblocked e α β w α' β' w')
    (f : S ≃ₜ T) {U : Set S} (hU : IsOpen U)
    (hcore : ∀ p, (∀ i, p ∉ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ (w i)) → p ∈ U)
    (hcore' : ∀ y, (∀ i, y ∉ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (w' i)) →
      e.symm y ∈ U) :
    MatchesUnblocked (f.symm.toOpenPartialHomeomorph.trans (e.restrOpen U hU)) (fun i => f ∘ α i)
      (fun i => f ∘ β i) (f ∘ w) α' β' w' := by
  have hcirc : ∀ p ∈ ⋃ j, range (α j) ∪ range (β j), p ∈ U := fun p hp =>
    hcore p fun i hi => connectedComponentIn_subset _ _ hi hp
  have hset : (⋃ j, range (f ∘ α j) ∪ range (f ∘ β j))ᶜ =
      f '' (⋃ j, range (α j) ∪ range (β j))ᶜ := by
    rw [image_compl_eq f.bijective, image_iUnion]
    simp only [range_comp, image_union]
  have hreg : ∀ {p : S} {i : Fin k},
      p ∈ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ (w i) →
      f p ∈ connectedComponentIn (⋃ j, range (f ∘ α j) ∪ range (f ∘ β j))ᶜ ((f ∘ w) i) :=
    fun {p i} hp => by
    rw [hset]
    refine (f.image_connectedComponentIn ?_).subset (mem_image_of_mem f hp)
    exact connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩
  have hreg' : ∀ {p : T} {i : Fin k},
      f.symm p ∈ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ (w i) →
      p ∈ connectedComponentIn (⋃ j, range (f ∘ α j) ∪ range (f ∘ β j))ᶜ ((f ∘ w) i) := fun hp => by
    have := hreg hp
    rwa [f.apply_symm_apply] at this
  have hsub : ∀ p ∈ e.source, p ∈ U →
      f p ∈ (f.symm.toOpenPartialHomeomorph.trans (e.restrOpen U hU)).source := fun p hp hpU => by
    refine ⟨mem_univ _, ?_⟩
    show f.symm (f p) ∈ e.source ∩ U
    rw [f.symm_apply_apply]
    exact ⟨hp, hpU⟩
  have hcomp : ∀ γ : Circle → S,
      (f.symm.toOpenPartialHomeomorph.trans (e.restrOpen U hU)) ∘ f ∘ γ = e ∘ γ := fun γ =>
    funext fun s => congrArg e (f.symm_apply_apply _)
  refine ⟨?_, ?_, ?_, ?_, fun p hp => ?_, fun y hy => ?_, fun i => ?_, fun i => ?_⟩
  · rintro i _ ⟨s, rfl⟩
    exact hsub _ (h.lower_subset i (mem_range_self s))
      (hcirc _ (mem_iUnion.2 ⟨i, Or.inl (mem_range_self s)⟩))
  · rintro i _ ⟨s, rfl⟩
    exact hsub _ (h.upper_subset i (mem_range_self s))
      (hcirc _ (mem_iUnion.2 ⟨i, Or.inr (mem_range_self s)⟩))
  · simpa only [hcomp] using h.lower_eq
  · simpa only [hcomp] using h.upper_eq
  · by_cases hs : f.symm p ∈ e.source
    · by_contra! hne
      exact hp ⟨mem_univ _, hs, hcore _ fun i hi => hne i (hreg' hi)⟩
    · exact (h.region _ hs).imp fun i => hreg'
  · by_cases ht : y ∈ e.target
    · by_contra! hne
      exact hy ⟨⟨ht, hcore' y hne⟩, mem_univ _⟩
    · exact h.region' y ht
  · obtain ⟨p, hp, hpw⟩ := h.exists_notMem i
    refine ⟨f p, fun h' => hp ?_, hreg hpw⟩
    have h1 : f.symm (f p) ∈ e.source := h'.2.1
    rwa [f.symm_apply_apply] at h1
  · obtain ⟨y, hy, hyw⟩ := h.exists_notMem' i
    exact ⟨y, fun h' => hy h'.1.1, hyw⟩

end MatchesUnblocked

end Topology

section Holomorphic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d d' k k' : ℕ}

/-- The biholomorphism `e` of open pieces of two surfaces matches the unblocked parts of two
diagrams, given by crossing families of curves and basepoints. -/
structure IsHolomorphicMatch (e : OpenPartialHomeomorph S S') (α β : Fin d → Circle → S)
    (w : Fin k → S) (α' β' : Fin d' → Circle → S') (w' : Fin k' → S') : Prop
    extends MatchesUnblocked e α β w α' β' w' where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  lower : CurveFamily.IsCurveFamily α
  upper : CurveFamily.IsCurveFamily β
  crosses : CurveFamily.Crosses α β
  lower' : CurveFamily.IsCurveFamily α'
  upper' : CurveFamily.IsCurveFamily β'
  crosses' : CurveFamily.Crosses α' β'

namespace IsHolomorphicMatch

variable {e : OpenPartialHomeomorph S S'} {α β : Fin d → Circle → S} {w : Fin k → S}
  {α' β' : Fin d' → Circle → S'} {w' : Fin k' → S'}

/-- The inverse is a match backwards. -/
theorem symm (h : IsHolomorphicMatch e α β w α' β' w') :
    IsHolomorphicMatch e.symm α' β' w' α β w where
  __ := h.toMatchesUnblocked.symm
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := h.contMDiffOn
  lower := h.lower'
  upper := h.upper'
  crosses := h.crosses'
  lower' := h.lower
  upper' := h.upper
  crosses' := h.crosses

/-- The two families of circles go to the two others up to a numbering. -/
theorem exists_perm {α' β' : Fin d → Circle → S'} (h : IsHolomorphicMatch e α β w α' β' w') :
    (∃ π : Equiv.Perm (Fin d), ∀ i, range (α' (π i)) = e '' range (α i)) ∧
      ∃ π : Equiv.Perm (Fin d), ∀ i, range (β' (π i)) = e '' range (β i) :=
  ⟨MatchesUnblocked.exists_equiv h.lower_subset h.lower_eq h.lower.disjoint h.lower'.disjoint,
    MatchesUnblocked.exists_equiv h.upper_subset h.upper_eq h.upper.disjoint h.upper'.disjoint⟩

/-- The tori lie in the domain and go to tori. -/
theorem mapsTo_torus {α' β' : Fin d → Circle → S'} (h : IsHolomorphicMatch e α β w α' β' w') :
    (MapsTo (Stab.mapPoints d e) (torus (range ∘ α)) (torus (range ∘ α')) ∧
      torus (range ∘ α) ⊆ (Stab.mapPoints d e).source) ∧
    MapsTo (Stab.mapPoints d e) (torus (range ∘ β)) (torus (range ∘ β')) ∧
      torus (range ∘ β) ⊆ (Stab.mapPoints d e).source := by
  have key : ∀ {γ : Fin d → Circle → S} {γ' : Fin d → Circle → S'},
      (∀ i, range (γ i) ⊆ e.source) →
      (∃ π : Equiv.Perm (Fin d), ∀ i, range (γ' (π i)) = e '' range (γ i)) →
      MapsTo (Stab.mapPoints d e) (torus (range ∘ γ)) (torus (range ∘ γ')) ∧
        torus (range ∘ γ) ⊆ (Stab.mapPoints d e).source := by
    rintro γ γ' hγ ⟨π, hπ⟩
    have h1 := Stab.mapsTo_mapPoints_torus (a := range ∘ γ) (a' := (range ∘ γ') ∘ π) hγ hπ
    rw [torus_comp_perm] at h1
    exact ⟨h1.1, h1.2.2.1⟩
  exact ⟨key h.lower_subset h.exists_perm.1, key h.upper_subset h.exists_perm.2⟩

end IsHolomorphicMatch

end Holomorphic

universe u

variable {S S' : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d d' k k' : ℕ}
  {e : OpenPartialHomeomorph S S'} {α β : Fin d → Circle → S} {w : Fin k → S}
  {α' β' : Fin d' → Circle → S'} {w' : Fin k' → S'}

/-- **The closure of an unblocked region lies in the source, and its image is such a region.** -/
theorem IsHolomorphicMatch.image_region (h : IsHolomorphicMatch e α β w α' β' w') {p : S}
    (hp : p ∉ ⋃ j, range (α j) ∪ range (β j))
    (hw : ∀ i, w i ∉ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ p) :
    closure (connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ p) ⊆ e.source ∧
      e '' connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ p =
        connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (e p) ∧
      ∀ i, w' i ∉ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (e p) := by
  have hoff : (⋃ j, range (α j) ∪ range (β j))ᶜ = offCurves (range ∘ α) (range ∘ β) :=
    congrArg compl (iUnion_union_distrib _ _)
  have hoff' : (⋃ j, range (α' j) ∪ range (β' j))ᶜ = offCurves (range ∘ α') (range ∘ β') :=
    congrArg compl (iUnion_union_distrib _ _)
  have hC : IsClosed (⋃ j, range (α j) ∪ range (β j)) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (h.lower.continuous j)).isClosed.union
      (isCompact_range (h.upper.continuous j)).isClosed
  set C := ⋃ j, range (α j) ∪ range (β j)
  set R := connectedComponentIn Cᶜ p
  have hpR : p ∈ R := mem_connectedComponentIn hp
  have hR : R ⊆ e.source := fun q hq => by
    by_contra hqs
    obtain ⟨i, hi⟩ := h.region q hqs
    refine hw i ?_
    have hwi : w i ∈ Cᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, hi⟩
    rw [show R = connectedComponentIn Cᶜ q from connectedComponentIn_eq hq,
      ← connectedComponentIn_eq hi]
    exact mem_connectedComponentIn hwi
  have hcl : closure R ⊆ e.source := fun q hq => by
    by_cases hqC : q ∈ C
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hqC
      exact hj.elim (fun h' => h.lower_subset j h') fun h' => h.upper_subset j h'
    · have hpre : IsPreconnected (insert q R) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hq subset_closure)
      exact hR (hpre.subset_connectedComponentIn (mem_insert_of_mem _ hpR)
        (insert_subset hqC (connectedComponentIn_subset _ _)) (mem_insert _ _))
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hreg : R ∈ regions (range ∘ α) (range ∘ β) := ⟨p, hoff ▸ hp, hoff ▸ rfl⟩
  have hcarry : Sheet.CarriesCurves e (range ∘ α') (range ∘ β') (range ∘ α) (range ∘ β) :=
    ⟨fun _ hq => h.mem_lower_iff hq, fun _ hq => h.mem_upper_iff hq⟩
  obtain ⟨q', hq', hq'R⟩ := Sheet.image_mem_regions hcarry hreg hcl
    hC.isOpen_compl.connectedComponentIn
  have himage : e '' R = connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (e p) := by
    have h1 : e p ∈ connectedComponentIn (offCurves (range ∘ α') (range ∘ β')) q' :=
      hq'R ▸ mem_image_of_mem e hpR
    rw [← hq'R, hoff', connectedComponentIn_eq h1]
  refine ⟨hcl, himage, fun i hi => ?_⟩
  obtain ⟨q, hq, hqw⟩ := h.exists_notMem' i
  rw [← connectedComponentIn_eq hi, ← himage] at hqw
  obtain ⟨x, hx, rfl⟩ := hqw
  exact hq (e.map_source (hR hx))

omit [CompactSpace S] in
/-- A function that vanishes on the blocked regions of the second diagram, carried back and
continued by zero, vanishes on those of the first. -/
theorem IsHolomorphicMatch.indicator_eq_zero [CompactSpace S']
    (h : IsHolomorphicMatch e α β w α' β' w') {ψ : S' → ℤ}
    (hψ : ∀ i, ∀ y ∈ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (w' i), ψ y = 0)
    {i : Fin k} {x : S} (hx : x ∈ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ (w i)) :
    e.source.indicator (ψ ∘ e) x = 0 := by
  by_cases hxs : x ∈ e.source
  · rw [indicator_of_mem hxs]
    have hx' := (h.mem_circles_iff hxs).not.1 (connectedComponentIn_subset _ _ hx)
    by_cases hw : ∃ i, w' i ∈ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (e x)
    · obtain ⟨j, hj⟩ := hw
      refine hψ j _ ?_
      rw [← connectedComponentIn_eq hj]
      exact mem_connectedComponentIn hx'
    · push Not at hw
      have := (h.symm.image_region hx' hw).2.2 i
      rw [e.left_inv hxs, ← connectedComponentIn_eq hx] at this
      exact absurd (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩)) this
  · exact indicator_of_notMem hxs _

end FloerAnalysis

import Canon.Lemmas.Disproofs.FactorizationHomology.Germs

/-!
# Germs at infinity of a disjoint union

A pointed germ at infinity of a finite disjoint union of spaces is the same as a family of pointed
germs at infinity of its members, and likewise for homotopies.

## Main results

* `Disproofs.continuousOn_of_infty`: continuity of a homotopy near infinity.
* `Disproofs.bijective_pull_union`: the classes of germs at infinity of a finite disjoint
  union are the families of classes of germs of the members.
-/

open Set Topology OnePoint unitInterval

namespace Disproofs

variable {Y : Type*} [TopologicalSpace Y] {q : Y}

/-- A map on the product of a one-point compactification with the interval that takes one value
over infinity is continuous near infinity when it is continuous at the finite points and its
values over the points close to infinity are close to that value. -/
theorem continuousOn_of_infty {M : Type*} [TopologicalSpace M] {H : OnePoint M × I → Y}
    {U : Set (OnePoint M)} (hp : ∀ t, H (∞, t) = q)
    (hq : ∀ W ∈ 𝓝 q, ∃ V ∈ 𝓝 (∞ : OnePoint M), ∀ x ∈ V, ∀ t, H (x, t) ∈ W)
    (hfin : ∀ x : M, (x : OnePoint M) ∈ U → ∀ t,
      ContinuousAt (fun y : M × I => H (y.1, y.2)) (x, t)) :
    ContinuousOn H (U ×ˢ univ) := by
  rintro ⟨x, t⟩ ⟨hx, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  induction x using OnePoint.rec with
  | infty =>
    intro W hW
    rw [hp t] at hW
    obtain ⟨V, hV, h⟩ := hq W hW
    exact Filter.mem_map.2 (Filter.mem_of_superset (prod_mem_nhds hV Filter.univ_mem)
      fun y hy => h y.1 hy.1 y.2)
  | coe x =>
    have he : IsOpenEmbedding (Prod.map ((↑) : M → OnePoint M) (id : I → I)) :=
      isOpenEmbedding_coe.prodMap .id
    exact (he.continuousAt_iff (g := H) (x := (x, t))).1 (hfin x hx t)

section Union

variable {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]

/-- A set that contains infinity is a neighbourhood of infinity in the one-point compactification
of a finite disjoint union when it is one for each member. -/
theorem mem_nhds_infty_sigma {s : Set (OnePoint (Σ i, M i))} (hs : ∞ ∈ s)
    (h : ∀ i, ∃ V ∈ 𝓝 (∞ : OnePoint (M i)), ∀ x : M i, (x : OnePoint (M i)) ∈ V →
      ((⟨i, x⟩ : Σ i, M i) : OnePoint (Σ i, M i)) ∈ s) : s ∈ 𝓝 ∞ := by
  choose V hV hVs using h
  choose K hK hKV using fun i => hasBasis_nhds_infty.mem_iff.1 (hV i)
  refine hasBasis_nhds_infty.mem_iff.2 ⟨⋃ i, Sigma.mk i '' K i, ⟨isClosed_iUnion_of_finite
    fun i => IsClosedEmbedding.sigmaMk.isClosedMap _ (hK i).1, isCompact_iUnion fun i =>
      (hK i).2.image continuous_sigmaMk⟩, ?_⟩
  rintro y (⟨⟨i, x⟩, hx, rfl⟩ | rfl)
  · exact hVs i x (hKV i (Or.inl ⟨x, fun hxK => hx (mem_iUnion.2 ⟨i, x, hxK, rfl⟩), rfl⟩))
  · exact hs

/-- Homotopies near infinity on the members of a finite disjoint union form one near infinity on
the union. -/
theorem exists_continuousOn_sigma {H : ∀ i, OnePoint (M i) × I → Y} {U : ∀ i, Set (OnePoint (M i))}
    (hU : ∀ i, U i ∈ 𝓝 ∞) (hH : ∀ i, ContinuousOn (H i) (U i ×ˢ univ))
    (hp : ∀ i t, H i (∞, t) = q) :
    ∃ V ∈ 𝓝 (∞ : OnePoint (Σ i, M i)),
      ContinuousOn (fun y : OnePoint (Σ i, M i) × I => y.1.elim q fun s => H s.1 (s.2, y.2))
        (V ×ˢ univ) ∧ ∀ i (x : M i), ((⟨i, x⟩ : Σ i, M i) : OnePoint (Σ i, M i)) ∈ V →
          (x : OnePoint (M i)) ∈ U i := by
  refine ⟨{y | y.elim True fun s => (s.2 : OnePoint (M s.1)) ∈ interior (U s.1)},
    mem_nhds_infty_sigma trivial fun i => ⟨_, interior_mem_nhds.2 (hU i), fun x hx => hx⟩, ?_,
    fun i x hx => interior_subset hx⟩
  refine continuousOn_of_infty (fun _ => rfl) (fun W hW => ?_) fun ⟨i, x⟩ hx t => ?_
  · choose V hV _ hVW using fun i => exists_mem_nhds_forall_mem (hU i) (hH i) (hp i) hW
    exact ⟨{y | ∀ t, (y.elim q fun s => H s.1 (s.2, t)) ∈ W},
      mem_nhds_infty_sigma (fun _ => mem_of_mem_nhds hW) fun i => ⟨V i, hV i, fun x hx t =>
        hVW i _ hx t⟩, fun x hx => hx⟩
  · have he : IsOpenEmbedding (Prod.map (Sigma.mk i : M i → Σ i, M i) (id : I → I)) :=
      IsOpenEmbedding.sigmaMk.prodMap .id
    refine (he.continuousAt_iff (x := (x, t))).1 ?_
    have h1 : ContinuousAt (H i) ((x : OnePoint (M i)), t) :=
      (hH i).continuousAt (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hx) Filter.univ_mem)
    exact ContinuousAt.comp (f := fun y : M i × I => ((y.1 : OnePoint (M i)), y.2)) (x := (x, t)) h1
      ((continuous_coe.comp continuous_fst).prodMk continuous_snd).continuousAt

/-- **The germs at infinity of a finite disjoint union** of spaces, up to homotopy, are the
families of germs at infinity of its members. -/
theorem bijective_pull_union (j : ∀ i, C(OnePoint (M i), OnePoint (Σ i, M i)))
    (hj : ∀ i, j i ∞ = ∞)
    (hj' : ∀ i (x : M i), j i x = ((⟨i, x⟩ : Σ i, M i) : OnePoint (Σ i, M i))) :
    Function.Bijective fun (x : GermClass (∞ : OnePoint (Σ i, M i)) q) i =>
      x.pull (PointedGerm.ofContinuousMap (j i) (hj i)) := by
  constructor
  · intro x y hxy
    obtain ⟨f, rfl⟩ := x.exists_mk
    obtain ⟨g, rfl⟩ := y.exists_mk
    choose U hU H hH H0 H1 Hp using fun i => GermClass.mk_eq_mk.1 (congrFun hxy i)
    obtain ⟨V, hV, hVc, hVU⟩ := exists_continuousOn_sigma hU hH Hp
    refine GermClass.mk_eq_mk.2 ⟨V, hV, _, hVc, fun y hy => ?_, fun y hy => ?_, fun _ => rfl⟩
    · induction y using OnePoint.rec with
      | infty => exact f.map_base.symm
      | coe s =>
        obtain ⟨i, x⟩ := s
        exact (H0 i _ (hVU i x hy)).trans (congrArg f (hj' i x))
    · induction y using OnePoint.rec with
      | infty => exact g.map_base.symm
      | coe s =>
        obtain ⟨i, x⟩ := s
        exact (H1 i _ (hVU i x hy)).trans (congrArg g (hj' i x))
  · intro y
    choose f hf using fun i => (y i).exists_mk
    choose U hU hfU using fun i => (f i).exists_continuousOn
    obtain ⟨V, hV, hVc, -⟩ := exists_continuousOn_sigma (H := fun i x => f i x.1) hU
      (fun i => (hfU i).comp continuousOn_fst fun x hx => hx.1) fun i _ => (f i).map_base
    refine ⟨GermClass.mk ⟨fun y => y.elim q fun s => f s.1 s.2, rfl, V, hV,
      hVc.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : I)))) fun x hx =>
        ⟨hx, mem_univ _⟩⟩, funext fun i => ?_⟩
    refine Eq.trans ?_ (hf i)
    refine GermClass.mk_eq_mk.2 (.of_eqOn Filter.univ_mem fun x _ => ?_)
    induction x using OnePoint.rec with
    | infty => exact (congrArg (fun y : OnePoint (Σ i, M i) => y.elim q fun s => f s.1 s.2)
        (hj i)).trans (f i).map_base.symm
    | coe x => exact congrArg (fun y : OnePoint (Σ i, M i) => y.elim q fun s => f s.1 s.2) (hj' i x)

end Union

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

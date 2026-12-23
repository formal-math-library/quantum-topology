/-
The state sum of a link diagram on a surface, for a choice of a chart at each crossing.
-/
import Canon.Lemmas.SurfaceDiagram.Bracket

/-!
# The state sum of a link diagram

Resolve a set of crossings of a link diagram on a surface at once, in crossing charts with
disjoint domains, each by a picture.  The result exists, is unique, and up to isotopy does not
depend on the charts.  In the skein module of diagrams the class of the diagram is the sum, over
the sets `S` of crossings, of `A` to the number of crossings in `S` minus the number of the others
times the resolution with the first smoothing on `S` and the second one elsewhere.

## Main definitions

* `Export.IsResolution D D' e s P`: `D'` is `D` resolved at the crossings in `s` by the pictures
  `P`, in the charts `e`.

## Main results

* `Export.exists_isResolution`: resolutions exist and remove exactly the crossings in `s`.
* `Export.IsResolution.isotopicB`: they do not depend on the charts up to isotopy.
* `Export.loopSkein_mk_eq_stateSum`: the state sum.
* `Export.exists_pairwiseDisjoint_crossingCharts`: crossing charts with disjoint domains.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The link diagram `D'` is `D` resolved at the points of `s` in the plane charts `e` by the
pictures `P`: in the chart `e x` of a point `x` of `s` it is the picture `P x` and marks nothing,
outside these charts it has the curves and marked corners of `D`. -/
def IsResolution (D D' : SurfaceDiagram B)
    (e : F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (s : Finset F)
    (P : F → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ x ∈ s, ∀ q ∈ (e x).source, (q ∈ D'.carrier ↔ e x q ∈ P x) ∧
      D'.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop)) ∧
    ∀ q, (∀ x ∈ s, q ∉ (e x).source) →
      (q ∈ D'.carrier ↔ q ∈ D.carrier) ∧ D'.mark q = D.mark q

variable {D D' D₁ D₂ : SurfaceDiagram B}
  {e f : F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {s : Finset F}
  {P : F → Set (EuclideanSpace ℝ (Fin 2))}

/-- A resolution is unique. -/
theorem IsResolution.unique (h₁ : IsResolution D D₁ e s P) (h₂ : IsResolution D D₂ e s P) :
    D₁ = D₂ := by
  have key : ∀ q, (q ∈ D₁.carrier ↔ q ∈ D₂.carrier) ∧ D₁.mark q = D₂.mark q := fun q => by
    by_cases hq : ∀ x ∈ s, q ∉ (e x).source
    · exact ⟨(h₁.2 q hq).1.trans (h₂.2 q hq).1.symm, (h₁.2 q hq).2.trans (h₂.2 q hq).2.symm⟩
    · push Not at hq
      obtain ⟨x, hx, hxq⟩ := hq
      exact ⟨(h₁.1 x hx q hxq).1.trans (h₂.1 x hx q hxq).1.symm,
        (h₁.1 x hx q hxq).2.trans (h₂.1 x hx q hxq).2.symm⟩
  exact ext' (Set.ext fun q => (key q).1) (funext fun q => (key q).2)

/-- A resolution depends on the charts and pictures at the points of `s` only. -/
theorem IsResolution.congr {P' : F → Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsResolution D D' e s P) (he : ∀ x ∈ s, f x = e x) (hP : ∀ x ∈ s, P' x = P x) :
    IsResolution D D' f s P' :=
  ⟨fun x hx q hq => by rw [he x hx] at hq ⊢; rw [hP x hx]; exact h.1 x hx q hq,
    fun q hq => h.2 q fun x hx => he x hx ▸ hq x hx⟩

/-- A crossing chart outside the charts of a resolution is a crossing chart of the resolved
diagram. -/
theorem IsResolution.isCrossingChart (h : IsResolution D D' e s P) {p : F}
    {g : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (hg : IsCrossingChart D p g)
    (hd : ∀ x ∈ s, Disjoint (e x).source g.source) : IsCrossingChart D' p g where
  isSmoothChart := hg.isSmoothChart
  mem_source := hg.mem_source
  map_eq_zero := hg.map_eq_zero
  closedBall_subset := hg.closedBall_subset
  mem_iff q hq := (h.2 q fun x hx => disjoint_right.1 (hd x hx) hq).1.trans (hg.mem_iff q hq)
  mark_eq := (h.2 p fun x hx => disjoint_right.1 (hd x hx) hg.mem_source).2.trans hg.mark_eq

/-- A surgery followed by a resolution away from it is a resolution. -/
theorem IsResolution.insert [DecidableEq F] {a : F} (h : IsResolution D D₁ e s P)
    (h' : IsSurgery D₁ D₂ (e a) (P a)) (hd : ∀ x ∈ s, Disjoint (e x).source (e a).source) :
    IsResolution D D₂ e (Insert.insert a s) P := by
  refine ⟨fun x hx q hq => ?_, fun q hq => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h'.1 q hq
    · have hq' : q ∉ (e a).source := disjoint_left.1 (hd x hx) hq
      exact ⟨(h'.2 q hq').1.trans (h.1 x hx q hq).1, (h'.2 q hq').2.trans (h.1 x hx q hq).2⟩
  · have hq' := hq a (Finset.mem_insert_self a s)
    have hq'' := h.2 q fun x hx => hq x (Finset.mem_insert_of_mem hx)
    exact ⟨(h'.2 q hq').1.trans hq''.1, (h'.2 q hq').2.trans hq''.2⟩

/-- A resolution is a resolution of the surgery in one of its charts at the other points. -/
theorem IsResolution.of_insert [DecidableEq F] {a : F}
    (h : IsResolution D D₂ e (Insert.insert a s) P) (h' : IsSurgery D D₁ (e a) (P a))
    (hd : ∀ x ∈ s, Disjoint (e x).source (e a).source) : IsResolution D₁ D₂ e s P := by
  refine ⟨fun x hx => h.1 x (Finset.mem_insert_of_mem hx), fun q hq => ?_⟩
  by_cases hqa : q ∈ (e a).source
  · obtain ⟨h1, h2⟩ := h.1 a (Finset.mem_insert_self a s) q hqa
    exact ⟨h1.trans (h'.1 q hqa).1.symm, h2.trans (h'.1 q hqa).2.symm⟩
  · have hq' := h.2 q fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hqa, hq x hx]
    exact ⟨hq'.1.trans (h'.2 q hqa).1.symm, hq'.2.trans (h'.2 q hqa).2.symm⟩

/-- **Resolutions exist**: crossings with crossing charts whose domains are disjoint can be
resolved at once by pictures, and these crossings and no others disappear. -/
theorem exists_isResolution [T2Space F] (hP : ∀ x ∈ s, IsPicture (P x))
    (he : ∀ x ∈ s, IsCrossingChart D x (e x))
    (hd : (s : Set F).PairwiseDisjoint fun x => (e x).source) :
    ∃ D' : SurfaceDiagram B, IsResolution D D' e s P ∧ D'.crossings = D.crossings \ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨D, ⟨fun x hx => absurd hx (Finset.notMem_empty x), fun q _ => ⟨Iff.rfl, rfl⟩⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨D₁, h₁, hc₁⟩ := ih (fun x hx => hP x (Finset.mem_insert_of_mem hx))
      (fun x hx => he x (Finset.mem_insert_of_mem hx)) (hd.subset (by simp))
    have hda : ∀ x ∈ s, Disjoint (e x).source (e a).source := fun x hx =>
      hd (by simp [hx]) (by simp) fun hxa => ha (hxa ▸ hx)
    have hca := h₁.isCrossingChart (he a (Finset.mem_insert_self a s)) hda
    obtain ⟨D₂, h₂⟩ := hca.exists_isSurgery (hP a (Finset.mem_insert_self a s))
    refine ⟨D₂, h₁.insert h₂ hda, ?_⟩
    rw [hca.crossings_eq h₂, hc₁]
    ext q
    simp only [mem_sdiff, mem_singleton_iff, Finset.coe_insert, mem_insert_iff, Finset.mem_coe]
    tauto

/-- A diagram without crossings which has the curves of a resolution of all crossings is this
resolution. -/
theorem isResolution_of_carrier (he : ∀ x ∈ s, IsCrossingChart D x (e x))
    (hs : D.crossings ⊆ s) (hD' : D'.crossings = ∅)
    (hin : ∀ x ∈ s, ∀ q ∈ (e x).source, (q ∈ D'.carrier ↔ e x q ∈ P x))
    (hout : ∀ q, (∀ x ∈ s, q ∉ (e x).source) → (q ∈ D'.carrier ↔ q ∈ D.carrier)) :
    IsResolution D D' e s P := by
  have hm : ∀ q, D'.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) := fun q =>
    D'.mark_eq_false_of_notMem (hD' ▸ notMem_empty q)
  refine ⟨fun x hx q hq => ⟨hin x hx q hq, hm q⟩, fun q hq => ⟨hout q hq, ?_⟩⟩
  rw [hm, D.mark_eq_false_of_notMem]
  exact fun hqc => hq q (hs hqc) (he q (hs hqc)).mem_source

/-- Replacing the chart at one point does not change a resolution up to isotopy. -/
theorem IsResolution.isotopicB_update [T2Space F] [DecidableEq F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {a : F} (ha : a ∉ s) (hP : ∀ x ∈ Insert.insert a s, IsPicture (P x))
    (he : ∀ x ∈ Insert.insert a s, IsCrossingChart D x (e x))
    (hf : IsCrossingChart D a (f a)) (hfe : ∀ x ∈ s, f x = e x)
    (hd : ((Insert.insert a s : Finset F) : Set F).PairwiseDisjoint fun x => (e x).source)
    (hdf : ∀ x ∈ s, Disjoint (e x).source (f a).source)
    (h₁ : IsResolution D D₁ e (Insert.insert a s) P)
    (h₂ : IsResolution D D₂ f (Insert.insert a s) P) : D₁.IsotopicB D₂ := by
  obtain ⟨D₀, h₀, -⟩ := exists_isResolution (s := s)
    (fun x hx => hP x (Finset.mem_insert_of_mem hx))
    (fun x hx => he x (Finset.mem_insert_of_mem hx)) (hd.subset (by simp))
  have hda : ∀ x ∈ s, Disjoint (e x).source (e a).source := fun x hx =>
    hd (by simp [hx]) (by simp) fun hxa => ha (hxa ▸ hx)
  have hce := h₀.isCrossingChart (he a (Finset.mem_insert_self a s)) hda
  have hcf := h₀.isCrossingChart hf hdf
  have hPa := hP a (Finset.mem_insert_self a s)
  obtain ⟨E₁, hE₁⟩ := hce.exists_isSurgery hPa
  obtain ⟨E₂, hE₂⟩ := hcf.exists_isSurgery hPa
  have h₀' : IsResolution D D₀ f s P := h₀.congr hfe fun _ _ => rfl
  rw [h₁.unique (h₀.insert hE₁ hda),
    h₂.unique (h₀'.insert hE₂ fun x hx => by rw [hfe x hx]; exact hdf x hx)]
  exact hce.isotopic_of_isSurgery hB hcf hPa hE₁ hE₂

/-- Resolutions in charts and in smaller charts are isotopic. -/
theorem IsResolution.isotopicB_of_subset [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hP : ∀ x ∈ s, IsPicture (P x)) (he : ∀ x ∈ s, IsCrossingChart D x (e x))
    (hf : ∀ x ∈ s, IsCrossingChart D x (f x))
    (hd : (s : Set F).PairwiseDisjoint fun x => (e x).source)
    (hsub : ∀ x ∈ s, (f x).source ⊆ (e x).source)
    (h₁ : IsResolution D D₁ e s P) (h₂ : IsResolution D D₂ f s P) : D₁.IsotopicB D₂ := by
  classical
  -- the charts `f` on a part `t` of `s`, the charts `e` on the rest
  set g : Finset F → F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    fun t x => if x ∈ t then f x else e x with hg
  have hgc : ∀ t, ∀ x ∈ s, IsCrossingChart D x (g t x) := fun t x hx => by
    simp only [hg]; split_ifs
    exacts [hf x hx, he x hx]
  have hgs : ∀ t, ∀ x ∈ s, (g t x).source ⊆ (e x).source := fun t x hx => by
    simp only [hg]; split_ifs
    exacts [hsub x hx, Subset.rfl]
  have hgd : ∀ t, (s : Set F).PairwiseDisjoint fun x => (g t x).source := fun t x hx y hy hxy =>
    (hd hx hy hxy).mono (hgs t x hx) (hgs t y hy)
  suffices h : ∀ t ⊆ s, ∀ E, IsResolution D E (g t) s P → D₁.IsotopicB E from
    h s Subset.rfl D₂ (h₂.congr (fun x hx => by simp [hg, hx]) fun _ _ => rfl)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ E hE
    rw [h₁.unique (hE.congr (fun x _ => by simp [hg]) fun _ _ => rfl)]
    exact IsotopicB.refl E
  | insert a t hat ih =>
    intro hts E hE
    have has : a ∈ s := hts (Finset.mem_insert_self a t)
    obtain ⟨E₀, hE₀, -⟩ := exists_isResolution hP (hgc t) (hgd t)
    refine (ih (fun x hx => hts (Finset.mem_insert_of_mem hx)) E₀ hE₀).trans ?_
    have hsa : Insert.insert a (s.erase a) = s := Finset.insert_erase has
    refine IsResolution.isotopicB_update hB (e := g t) (f := g (Insert.insert a t)) (P := P)
      (Finset.notMem_erase a s) (hsa.symm ▸ hP) (hsa.symm ▸ hgc t) (hgc _ a has) (fun x hx => ?_)
      (hsa.symm ▸ hgd t) (fun x hx => ?_) (hsa.symm ▸ hE₀) (hsa.symm ▸ hE)
    · have hxa : x ≠ a := Finset.ne_of_mem_erase hx
      simp [hg, hxa]
    · exact (hd (Finset.mem_of_mem_erase hx) has (Finset.ne_of_mem_erase hx)).mono
        (hgs t x (Finset.mem_of_mem_erase hx)) (hgs _ a has)

/-- **Chart independence**: resolutions of the same crossings by the same pictures in two systems
of crossing charts with disjoint domains are isotopic. -/
theorem IsResolution.isotopicB [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hP : ∀ x ∈ s, IsPicture (P x)) (he : ∀ x ∈ s, IsCrossingChart D x (e x))
    (hf : ∀ x ∈ s, IsCrossingChart D x (f x))
    (hde : (s : Set F).PairwiseDisjoint fun x => (e x).source)
    (hdf : (s : Set F).PairwiseDisjoint fun x => (f x).source)
    (h₁ : IsResolution D D₁ e s P) (h₂ : IsResolution D D₂ f s P) : D₁.IsotopicB D₂ := by
  classical
  have h : ∀ x, ∃ g : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), x ∈ s →
      IsCrossingChart D x g ∧ g.source ⊆ (e x).source ∩ (f x).source := fun x => by
    by_cases hx : x ∈ s
    · obtain ⟨g, hg, hsub⟩ := exists_isCrossingChart D (he x hx).mem_crossings
        ((((e x).open_source.inter (f x).open_source).mem_nhds
          ⟨(he x hx).mem_source, (hf x hx).mem_source⟩))
      exact ⟨g, fun _ => ⟨hg, hsub⟩⟩
    · exact ⟨e x, fun h => absurd h hx⟩
  choose g hg using h
  obtain ⟨D₀, h₀, -⟩ := exists_isResolution hP (fun x hx => (hg x hx).1)
    (fun x hx y hy hxy => (hde hx hy hxy).mono ((hg x hx).2.trans inter_subset_left)
      ((hg y hy).2.trans inter_subset_left))
  exact (h₁.isotopicB_of_subset hB hP he (fun x hx => (hg x hx).1) hde
      (fun x hx => (hg x hx).2.trans inter_subset_left) h₀).trans
    (h₂.isotopicB_of_subset hB hP hf (fun x hx => (hg x hx).1) hdf
      (fun x hx => (hg x hx).2.trans inter_subset_right) h₀).symm

/-- **The state sum.**  The class of a diagram is the sum over the sets `S` of the given crossings
of `A` to the number of crossings in `S` minus the number of the others times the class of the
resolution with the first smoothing on `S` and the second one on the others. -/
theorem loopSkein_mk_eq_stateSum [T2Space F] [DecidableEq F] (T : Set F → Prop) (R : Type*)
    [CommRing R] (A : Rˣ) (he : ∀ x ∈ s, IsCrossingChart D x (e x))
    (hd : (s : Set F).PairwiseDisjoint fun x => (e x).source) (Dst : Finset F → SurfaceDiagram B)
    (hDst : ∀ S ⊆ s,
      IsResolution D (Dst S) e s fun x => if x ∈ S then smoothingA else smoothingB) :
    LoopSkein.mk T R A D = ∑ S ∈ s.powerset,
      ((A ^ (2 * (S.card : ℤ) - s.card) : Rˣ) : R) • LoopSkein.mk T R A (Dst S) := by
  induction s using Finset.induction_on generalizing D Dst with
  | empty =>
    have h : IsResolution D D e ∅ fun x => if x ∈ (∅ : Finset F) then smoothingA else smoothingB :=
      ⟨fun x hx => absurd hx (Finset.notMem_empty x), fun q _ => ⟨Iff.rfl, rfl⟩⟩
    simp [(hDst ∅ Subset.rfl).unique h]
  | insert a s ha ih =>
    have hea := he a (Finset.mem_insert_self a s)
    have hes : ∀ x ∈ s, IsCrossingChart D x (e x) := fun x hx => he x (Finset.mem_insert_of_mem hx)
    have hds : (s : Set F).PairwiseDisjoint fun x => (e x).source := hd.subset (by simp)
    have hda : ∀ x ∈ s, Disjoint (e x).source (e a).source := fun x hx =>
      hd (by simp [hx]) (by simp) fun hxa => ha (hxa ▸ hx)
    obtain ⟨DA, hA⟩ := hea.exists_isSurgery isPicture_smoothingA
    obtain ⟨DB, hB'⟩ := hea.exists_isSurgery isPicture_smoothingB
    rw [LoopSkein.mk_eq_of_isKauffmanTriple T R A (isKauffmanTriple_iff.2 ⟨a, e a, hea, hA, hB'⟩),
      ih (D := DA) (fun x hx => (hes x hx).of_isSurgery (hda x hx).symm hA) hds
        (fun S => Dst (Insert.insert a S)) (fun S hS => ?_),
      ih (D := DB) (fun x hx => (hes x hx).of_isSurgery (hda x hx).symm hB') hds Dst
        (fun S hS => ?_),
      Finset.sum_powerset_insert ha, Finset.smul_sum, Finset.smul_sum, add_comm]
    · congr 1 <;> refine Finset.sum_congr rfl fun S hS => ?_
      · rw [smul_smul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add, Finset.card_insert_of_notMem ha]
        congr 3
        push_cast
        ring
      · have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
        rw [smul_smul, ← Units.val_mul, ← zpow_one_add, Finset.card_insert_of_notMem ha,
          Finset.card_insert_of_notMem haS]
        congr 3
        push_cast
        ring
    · have haS : a ∉ S := fun h => ha (hS h)
      refine ((hDst S (hS.trans (Finset.subset_insert a s))).of_insert (D₁ := DB) ?_ hda).congr
        (fun _ _ => rfl) fun x _ => rfl
      simpa [haS] using hB'
    · refine ((hDst _ (Finset.insert_subset_insert a hS)).of_insert (D₁ := DA) ?_ hda).congr
        (fun _ _ => rfl) fun x hx => ?_
      · simpa using hA
      · have hxa : x ≠ a := fun h => ha (h ▸ hx)
        simp [hxa]

/-- Crossings of a diagram have crossing charts with pairwise disjoint domains inside given
neighbourhoods. -/
theorem exists_pairwiseDisjoint_crossingCharts [T2Space F] (hs : (s : Set F) ⊆ D.crossings)
    {U : F → Set F} (hU : ∀ x ∈ s, U x ∈ 𝓝 x) :
    ∃ e : F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ s, IsCrossingChart D x (e x) ∧ (e x).source ⊆ U x) ∧
      (s : Set F).PairwiseDisjoint fun x => (e x).source := by
  classical
  obtain ⟨V, hV, hVd⟩ := s.finite_toSet.t2_separation
  have h : ∀ x, ∃ g : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), x ∈ s →
      IsCrossingChart D x g ∧ g.source ⊆ U x ∩ V x := fun x => by
    by_cases hx : x ∈ s
    · obtain ⟨g, hg, hsub⟩ := exists_isCrossingChart D (hs hx)
        (Filter.inter_mem (hU x hx) ((hV x).2.mem_nhds (hV x).1))
      exact ⟨g, fun _ => ⟨hg, hsub⟩⟩
    · exact ⟨{
          toFun := fun _ => 0
          invFun := fun _ => x
          source := ∅
          target := ∅
          map_source' := fun _ h => h.elim
          map_target' := fun _ h => h.elim
          left_inv' := fun _ h => h.elim
          right_inv' := fun _ h => h.elim
          open_source := isOpen_empty
          open_target := isOpen_empty
          continuousOn_toFun := continuousOn_empty _
          continuousOn_invFun := continuousOn_empty _ }, fun h => absurd h hx⟩
  choose g hg using h
  exact ⟨g, fun x hx => ⟨(hg x hx).1, (hg x hx).2.trans inter_subset_left⟩,
    fun x hx y hy hxy => (hVd hx hy hxy).mono ((hg x hx).2.trans inter_subset_right)
      ((hg y hy).2.trans inter_subset_right)⟩

end Export

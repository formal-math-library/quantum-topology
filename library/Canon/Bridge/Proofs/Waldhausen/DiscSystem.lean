import Canon.Bridge.Proofs.Waldhausen.Layer
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutNull
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# Systems of meridian discs and the surface cut along one

A disc system of `0 ≤ h` is a finite family of meridian charts with slabs that are pairwise
disjoint.  The side cut along the system and its edge are described by their points, so they do
not depend on the order of the cuts or on a choice of the cutting function.

* `WaldhausenSphere.DiscSystem h`, with `rims`, `discs`, `slabs`, `side`, `zeros`, `weight`.
* `WaldhausenSphere.DiscSystem.IsCut`, `WaldhausenSphere.DiscSystem.exists_isCut`.
* `WaldhausenSphere.DiscSystem.cons`: a system with one more disc.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Finitely many meridian charts of `0 ≤ h` with disjoint slabs. -/
structure DiscSystem (h : N → ℝ) where
  /-- The number of discs. -/
  card : ℕ
  /-- The charts about the discs. -/
  chart : Fin card → OpenPartialHomeomorph (ℂ × ℝ) N
  /-- The thicknesses of the slabs. -/
  height : Fin card → ℝ
  height_pos : ∀ i, 0 < height i
  isMeridianChart : ∀ i, IsMeridianChart h (chart i)
  slab_subset : ∀ i, slab (height i) ⊆ (chart i).source
  pairwise_disjoint : Pairwise (Disjoint on fun i => chart i '' slab (height i))

namespace DiscSystem

variable {h g : N → ℝ} (D : DiscSystem h)

/-- The rim of a disc. -/
def rim (i : Fin D.card) : Set N := (fun z : ℂ => D.chart i (z, 0)) '' sphere 0 1

/-- A disc of the system. -/
def disc (i : Fin D.card) : Set N := (fun z : ℂ => D.chart i (z, 0)) '' closedBall 0 1

/-- The union of the rims. -/
def rims : Set N := ⋃ i, D.rim i

/-- The union of the discs. -/
def discs : Set N := ⋃ i, D.disc i

/-- The union of the slabs. -/
def slabs : Set N := ⋃ i, D.chart i '' slab (D.height i)

/-- The side cut along the system. -/
def side : Set N :=
  ({x | 0 ≤ h x} \ D.slabs) ∪
    ⋃ i, D.chart i '' (slab (D.height i) ∩ {p | 0 ≤ handleModel (D.height i) p})

/-- The edge of the cut side: the surface surgered along the system. -/
def zeros : Set N :=
  ({x | h x = 0} \ D.slabs) ∪
    ⋃ i, D.chart i '' (slab (D.height i) ∩ {p | handleModel (D.height i) p = 0})

/-- The weight of the surgered surface. -/
def weight : ℕ := surfaceWeight D.zeros

/-- A function that cuts the side along the system. -/
structure IsCut (g : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  regular : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0
  pos_iff_chart : ∀ i, ∀ p ∈ slab (D.height i),
    0 < g (D.chart i p) ↔ 0 < handleModel (D.height i) p
  eq_zero_iff_chart : ∀ i, ∀ p ∈ slab (D.height i),
    g (D.chart i p) = 0 ↔ handleModel (D.height i) p = 0
  pos_iff : ∀ x ∉ D.slabs, 0 < g x ↔ 0 < h x
  eq_zero_iff : ∀ x ∉ D.slabs, g x = 0 ↔ h x = 0

/-- Each disc lies in its slab. -/
theorem disc_subset_slab (i : Fin D.card) : D.disc i ⊆ D.chart i '' slab (D.height i) := by
  rintro _ ⟨z, hz, rfl⟩
  refine mem_image_of_mem _ ⟨closedBall_subset_closedBall ?_ hz, ?_⟩
  · linarith [D.height_pos i]
  · simp [(D.height_pos i).le]

/-- The middle disc of a chart lies in the source of the chart. -/
theorem disc_subset_source {i : Fin D.card} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((z, (0 : ℝ)) : ℂ × ℝ) ∈ (D.chart i).source :=
  (D.isMeridianChart i).disc_subset ⟨mem_closedBall_zero_iff.2 hz, rfl⟩

/-- Each rim lies in its disc. -/
theorem rim_subset_disc (i : Fin D.card) : D.rim i ⊆ D.disc i :=
  image_mono sphere_subset_closedBall

/-- Each rim lies on the surface `h = 0`. -/
theorem rim_subset_zeros (i : Fin D.card) : D.rim i ⊆ {x | h x = 0} := by
  rintro _ ⟨z, hz, rfl⟩
  exact ((D.isMeridianChart i).eq_zero_iff _
    (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)).2 (mem_sphere_zero_iff_norm.1 hz)

/-- Each disc lies on the side `0 ≤ h`. -/
theorem disc_subset_nonneg (i : Fin D.card) : D.disc i ⊆ {x | 0 ≤ h x} := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  exact ((D.isMeridianChart i).nonneg_iff (D.disc_subset_source hz')).2 hz'

/-- The discs lie in the slabs. -/
theorem discs_subset_slabs : D.discs ⊆ D.slabs := iUnion_mono D.disc_subset_slab

/-- The image of a point of a slab under its chart lies in the slabs. -/
theorem mem_slabs {i : Fin D.card} {p : ℂ × ℝ} (hp : p ∈ slab (D.height i)) :
    D.chart i p ∈ D.slabs :=
  mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩

/-- Every point is off the slabs or a point of one slab. -/
theorem notMem_slabs_or (x : N) :
    x ∉ D.slabs ∨ ∃ i, ∃ p ∈ slab (D.height i), D.chart i p = x := by
  by_cases hx : x ∈ D.slabs
  · obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 hx
    exact Or.inr ⟨i, p, hp, hpx⟩
  · exact Or.inl hx

/-- A point of a slab determines the disc and the coordinates. -/
theorem chart_eq {i j : Fin D.card} {p q : ℂ × ℝ} (hp : p ∈ slab (D.height i))
    (hq : q ∈ slab (D.height j)) (he : D.chart i p = D.chart j q) : i = j ∧ p = q := by
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (D.pairwise_disjoint hij) (mem_image_of_mem _ hp)
      (he ▸ mem_image_of_mem _ hq)
  exact ⟨rfl, (D.chart i).injOn (D.slab_subset i hp) (D.slab_subset i hq) he⟩

/-- Membership in a set that is given outside the slabs and in each slab separately. -/
theorem mem_union_iUnion_iff {P : Set N} {Q : Fin D.card → Set (ℂ × ℝ)} (x : N) :
    x ∈ (P \ D.slabs) ∪ ⋃ i, D.chart i '' (slab (D.height i) ∩ Q i) ↔
      (x ∈ P ∧ x ∉ D.slabs) ∨
        ∃ i, ∃ p ∈ slab (D.height i), p ∈ Q i ∧ D.chart i p = x := by
  simp [and_assoc]

variable {D}

/-- The zero set of a cutting function is the surgered surface. -/
theorem IsCut.zeros_eq (hc : D.IsCut g) : {x | g x = 0} = D.zeros := by
  ext x
  rw [zeros, D.mem_union_iUnion_iff]
  rcases D.notMem_slabs_or x with hx | ⟨i, p, hp, rfl⟩
  · constructor
    · exact fun h0 => Or.inl ⟨(hc.eq_zero_iff x hx).1 h0, hx⟩
    · rintro (⟨h0, -⟩ | ⟨i, p, hp, -, rfl⟩)
      exacts [(hc.eq_zero_iff x hx).2 h0, absurd (D.mem_slabs hp) hx]
  · refine (hc.eq_zero_iff_chart i p hp).trans
      ⟨fun h0 => Or.inr ⟨i, p, hp, h0, rfl⟩, ?_⟩
    rintro (⟨-, hn⟩ | ⟨j, q, hq, h0, he⟩)
    · exact absurd (D.mem_slabs hp) hn
    · obtain ⟨rfl, rfl⟩ := D.chart_eq hq hp he
      exact h0

/-- The side of a cutting function is the cut side. -/
theorem IsCut.side_eq (hc : D.IsCut g) : {x | 0 ≤ g x} = D.side := by
  ext x
  rw [side, D.mem_union_iUnion_iff, mem_ofPred_eq, le_iff_lt_or_eq, eq_comm]
  rcases D.notMem_slabs_or x with hx | ⟨i, p, hp, rfl⟩
  · rw [hc.pos_iff x hx, hc.eq_zero_iff x hx, eq_comm, ← le_iff_lt_or_eq]
    exact ⟨fun h0 => Or.inl ⟨h0, hx⟩, fun h' => h'.elim And.left
      fun ⟨i, p, hp, _, he⟩ => absurd (he ▸ D.mem_slabs hp) hx⟩
  · rw [hc.pos_iff_chart i p hp, hc.eq_zero_iff_chart i p hp, eq_comm, ← le_iff_lt_or_eq]
    refine ⟨fun h0 => Or.inr ⟨i, p, hp, h0, rfl⟩, ?_⟩
    rintro (⟨-, hn⟩ | ⟨j, q, hq, h0, he⟩)
    · exact absurd (D.mem_slabs hp) hn
    · obtain ⟨rfl, rfl⟩ := D.chart_eq hq hp he
      exact h0

variable (D)

/-- In a Hausdorff space each slab is closed. -/
theorem isClosed_slab [T2Space N] (i : Fin D.card) :
    IsClosed (D.chart i '' slab (D.height i)) :=
  ((isCompact_slab _).image_of_continuousOn
    ((D.chart i).continuousOn.mono (D.slab_subset i))).isClosed

/-- Outside the slabs a chart keeps the signs of the cylinder. -/
theorem restr_isMeridianChart {i : Fin D.card} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hD : closedBall 0 1 ×ˢ {0} ⊆ U) {f : N → ℝ}
    (hf : ∀ p ∈ (D.chart i).source, p ∈ U →
      (0 < f (D.chart i p) ↔ 0 < h (D.chart i p)) ∧ (f (D.chart i p) = 0 ↔ h (D.chart i p) = 0)) :
    IsMeridianChart f ((D.chart i).restrOpen U hU) where
  contMDiffOn := (D.isMeridianChart i).contMDiffOn.mono fun _ hp => hp.1
  contMDiffOn_symm := (D.isMeridianChart i).contMDiffOn_symm.mono fun _ hx => hx.1
  disc_subset := fun _ hp => ⟨(D.isMeridianChart i).disc_subset hp, hD hp⟩
  pos_iff p hp := (hf p hp.1 hp.2).1.trans ((D.isMeridianChart i).pos_iff p hp.1)
  eq_zero_iff p hp := (hf p hp.1 hp.2).2.trans ((D.isMeridianChart i).eq_zero_iff p hp.1)

/-- The side can be cut along all discs of a system. -/
theorem exists_isCut [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) : ∃ g, D.IsCut g := by
  suffices ∀ s : Finset (Fin D.card), ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) ∧
      (∀ i ∈ s, ∀ p ∈ slab (D.height i), (0 < g (D.chart i p) ↔ 0 < handleModel (D.height i) p) ∧
        (g (D.chart i p) = 0 ↔ handleModel (D.height i) p = 0)) ∧
      ∀ x ∉ ⋃ i ∈ s, D.chart i '' slab (D.height i),
        (0 < g x ↔ 0 < h x) ∧ (g x = 0 ↔ h x = 0) by
    obtain ⟨g, hg, hgr, hgc, hgo⟩ := this Finset.univ
    refine ⟨g, hg, hgr, fun i p hp => (hgc i (Finset.mem_univ i) p hp).1,
      fun i p hp => (hgc i (Finset.mem_univ i) p hp).2, fun x hx => (hgo x ?_).1,
      fun x hx => (hgo x ?_).2⟩ <;> simpa [slabs] using hx
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨h, hh, hreg, by simp, fun x _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  | insert i s his ih =>
    obtain ⟨g, hg, hgr, hgc, hgo⟩ := ih
    set A : Set N := ⋃ j ∈ s, D.chart j '' slab (D.height j)
    have hA : IsClosed A := isClosed_biUnion_finset fun j _ => D.isClosed_slab j
    set U : Set (ℂ × ℝ) := (D.chart i).source ∩ D.chart i ⁻¹' Aᶜ
    have hU : IsOpen U := (D.chart i).isOpen_inter_preimage hA.isOpen_compl
    have hsl : slab (D.height i) ⊆ U := fun p hp => ⟨D.slab_subset i hp, fun hA' => by
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hA'
      exact disjoint_left.1 (D.pairwise_disjoint (ne_of_mem_of_not_mem hj his)) hpj
        (mem_image_of_mem _ hp)⟩
    have he := D.restr_isMeridianChart hU (f := g)
      (fun p hp => hsl ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hp.1,
        by rw [mem_singleton_iff.1 hp.2]; simp [(D.height_pos i).le]⟩)
      fun p _ hp => hgo _ hp.2
    obtain ⟨g', hc⟩ := he.exists_isHandleCut hg hgr (D.height_pos i)
      fun p hp => ⟨D.slab_subset i hp, hsl hp⟩
    refine ⟨g', hc.contMDiff, hc.regular, fun j hj p hp => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨hc.pos_iff_chart p ⟨D.slab_subset _ hp, hsl hp⟩,
          hc.eq_zero_iff_chart p ⟨D.slab_subset _ hp, hsl hp⟩⟩
      · have hn : D.chart j p ∉ (D.chart i).restrOpen U hU '' slab (D.height i) := fun hm =>
          disjoint_left.1 (D.pairwise_disjoint (ne_of_mem_of_not_mem hj his))
            (mem_image_of_mem _ hp) hm
        exact ⟨(hc.pos_iff _ hn).trans (hgc j hj p hp).1,
          (hc.eq_zero_iff _ hn).trans (hgc j hj p hp).2⟩
    · simp only [Finset.set_biUnion_insert, mem_union, not_or] at hx
      exact ⟨(hc.pos_iff x hx.1).trans (hgo x hx.2).1,
        (hc.eq_zero_iff x hx.1).trans (hgo x hx.2).2⟩

/-- The system with one more disc, off its slabs. -/
def cons (e : OpenPartialHomeomorph (ℂ × ℝ) N) (he : IsMeridianChart h e) {τ : ℝ} (hτ : 0 < τ)
    (hsub : slab τ ⊆ e.source) (hdisj : Disjoint (e '' slab τ) D.slabs) : DiscSystem h where
  card := D.card + 1
  chart := Fin.cons e D.chart
  height := Fin.cons τ D.height
  height_pos := Fin.cases hτ D.height_pos
  isMeridianChart := Fin.cases he D.isMeridianChart
  slab_subset := Fin.cases hsub D.slab_subset
  pairwise_disjoint i j hij := by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa [Function.onFun] using hdisj.mono_right (subset_iUnion _ j)
    | succ i => induction j using Fin.cases with
      | zero => simpa [Function.onFun] using (hdisj.mono_right (subset_iUnion _ i)).symm
      | succ j =>
        simpa [Function.onFun] using D.pairwise_disjoint fun e' => hij (congrArg Fin.succ e')

/-- The discs of a system indexed by an injective family. -/
def restrict {n : ℕ} (f : Fin n → Fin D.card) (hf : Injective f) : DiscSystem h where
  card := n
  chart := D.chart ∘ f
  height := D.height ∘ f
  height_pos _ := D.height_pos _
  isMeridianChart _ := D.isMeridianChart _
  slab_subset _ := D.slab_subset _
  pairwise_disjoint _ _ hij := D.pairwise_disjoint fun e => hij (hf e)

/-- The system without discs. -/
def empty (h : N → ℝ) : DiscSystem h where
  card := 0
  chart := Fin.elim0
  height := Fin.elim0
  height_pos i := i.elim0
  isMeridianChart i := i.elim0
  slab_subset i := i.elim0
  pairwise_disjoint i := i.elim0

/-- For the empty system the zeros are those of `h`. -/
theorem zeros_empty (h : N → ℝ) : (empty h).zeros = {x | h x = 0} := by
  ext x
  simp [zeros, slabs, empty]

end DiscSystem

end WaldhausenSphere

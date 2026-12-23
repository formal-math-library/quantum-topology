/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexGauge
import Canon.Lemmas.DefectTQFT.Pachner.Away.Signed
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces

/-!
# Flat degrees along bistellar moves

A vertex `o` stands for the cone on the boundary: degrees are asked to be flat on the faces
without `o`, and a gauge is trivial at the vertices joined to `o`. A bistellar move away from `o`
carries flat degrees, and after a change around one inner vertex they are unique up to the gauge
at that vertex, as its link is connected.

## Main definitions

* `DefectTQFT.Away.IsFlatOff`: flatness on the faces without `o`.
* `DefectTQFT.Away.AgreeEdges`: agreement on the common edges of two complexes.
* `DefectTQFT.Away.GaugeEquiv`: equality up to a gauge trivial at the vertices joined to `o`.

## Main results

* `DefectTQFT.Away.IsFlatOff.exists_move`: a move carries flat degrees.
* `DefectTQFT.Away.gaugeEquiv_of_agree_off`: uniqueness around an inner vertex.
-/

open Finset Function
open StateSum (gaugeDeg IsFlatOn)

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {G : Type*} [Group G] {o : V} {D n : ℕ}
  {K L M : Set (Finset V)} {h h' h'' : V → V → G}

/-- The degrees are flat on every face without `o`. -/
def IsFlatOff (o : V) (K : Set (Finset V)) (h : V → V → G) : Prop :=
  ∀ t ∈ K, o ∉ t → IsFlatOn h (t : Set V)

/-- The degrees agree on the edges without `o` common to two complexes. -/
def AgreeEdges (o : V) (K L : Set (Finset V)) (h h' : V → V → G) : Prop :=
  ∀ u v, u ≠ o → v ≠ o → {u, v} ∈ K → {u, v} ∈ L → h' u v = h u v

/-- The degrees differ on the edges without `o` by a gauge trivial at the vertices joined to
`o`. -/
def GaugeEquiv (o : V) (K : Set (Finset V)) (h h' : V → V → G) : Prop :=
  ∃ l : V → G, (∀ x, {o, x} ∈ K → l x = 1) ∧
    ∀ u v, u ≠ o → v ≠ o → {u, v} ∈ K → h' u v = gaugeDeg l h u v

omit [DecidableEq V] in
/-- An edge from a vertex to itself has the trivial degree. -/
theorem IsFlatOn.apply_self {s : Set V} (hh : IsFlatOn h s) {a : V} (ha : a ∈ s) : h a a = 1 :=
  (mul_eq_left (a := h a a)).1 (hh a ha a ha a ha).symm

omit [Group G] in
/-- Agreement goes both ways. -/
theorem AgreeEdges.symm (hag : AgreeEdges o K L h h') : AgreeEdges o L K h' h :=
  fun u v hu hv hL hK => (hag u v hu hv hK hL).symm

/-- The trivial gauge. -/
theorem GaugeEquiv.refl (o : V) (K : Set (Finset V)) (h : V → V → G) : GaugeEquiv o K h h :=
  ⟨1, fun _ _ => rfl, fun _ _ _ _ _ => by simp [gaugeDeg]⟩

/-- Gauges can be undone. -/
theorem GaugeEquiv.symm (hg : GaugeEquiv o K h h') : GaugeEquiv o K h' h := by
  obtain ⟨l, hl, he⟩ := hg
  refine ⟨l⁻¹, fun x hx => by simp [hl x hx], fun u v hu hv huv => ?_⟩
  simp only [gaugeDeg, Pi.inv_apply, he u v hu hv huv]
  group

/-- Gauges compose. -/
theorem GaugeEquiv.trans (hg : GaugeEquiv o K h h') (hg' : GaugeEquiv o K h' h'') :
    GaugeEquiv o K h h'' := by
  obtain ⟨l, hl, he⟩ := hg
  obtain ⟨l', hl', he'⟩ := hg'
  refine ⟨l' * l, fun x hx => by simp [hl x hx, hl' x hx], fun u v hu hv huv => ?_⟩
  simp only [gaugeDeg, Pi.mul_apply, he' u v hu hv huv, he u v hu hv huv]
  group

/-- Flat degrees stay flat when changed off the edges or by a gauge. -/
theorem IsFlatOff.of_gaugeEquiv (hK : Pachner.IsFiniteComplex K) (hh : IsFlatOff o K h)
    (hg : GaugeEquiv o K h h') : IsFlatOff o K h' := by
  obtain ⟨l, -, he⟩ := hg
  intro t ht hot a ha b hb c hc
  have key : ∀ u ∈ t, ∀ v ∈ t, h' u v = gaugeDeg l h u v := fun u hu v hv =>
    he u v (fun e => hot (e ▸ hu)) (fun e => hot (e ▸ hv))
      (hK.mem_of_subset ht (insert_subset hu (singleton_subset_iff.2 hv)))
  rw [key a ha c hc, key b hb c hc, key a ha b hb]
  exact (hh t ht hot).gaugeDeg l a ha b hb c hc

/-- **A bistellar move carries flat degrees.** -/
theorem IsFlatOff.exists_move (hh : IsFlatOff o K h) (hK : Pachner.IsFiniteComplex K)
    {A Q : Finset V} (hAQ : Pachner.IsExchange K A Q)
    (hadm : Pachner.IsAdmissible (some D) K A Q) (hoA : o ∉ A) :
    ∃ h', IsFlatOff o (Pachner.exchange K A Q) h' ∧
      AgreeEdges o K (Pachner.exchange K A Q) h h' := by
  classical
  obtain ⟨a, ha⟩ := hAQ.nonempty_left
  let pot : V → G := fun v => if {a, v} ∈ K then h a v else 1
  let h' : V → V → G := fun u v => if u ∈ A ∪ Q ∧ v ∈ A ∪ Q then pot v * (pot u)⁻¹ else h u v
  -- inside the simplex of the move every face without `Q` is old
  have hmem : ∀ t ⊆ A ∪ Q, ¬Q ⊆ t → t ∈ K := fun t ht hQ => by
    refine hK.mem_of_subset (hAQ.union_mem (t \ A) disjoint_sdiff
      (fun hs => hQ (hs.trans sdiff_subset)) ?_) fun x hx => ?_
    · rw [sdiff_eq_empty_iff_subset.2 fun x hx => ?_, union_empty]
      · exact hAQ.mem
      · exact (mem_union.1 (ht (mem_sdiff.1 hx).1)).resolve_left (mem_sdiff.1 hx).2
    · by_cases hxA : x ∈ A
      · exact mem_union_left _ hxA
      · exact mem_union_right _ (mem_sdiff.2 ⟨hx, hxA⟩)
  have heq : ∀ u v, u ≠ o → v ≠ o → {u, v} ∈ K → h' u v = h u v := by
    intro u v hu hv huv
    simp only [h']
    split_ifs with hS
    swap
    · rfl
    have hau : {a, u, v} ∈ K := hmem _ (by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_union_left _ ha, hS⟩) fun hQ => hAQ.not_mem (hK.mem_of_subset huv fun x hx => by
          rcases mem_insert.1 (hQ hx) with rfl | h'
          · exact absurd hx (disjoint_left.1 hAQ.disjoint ha)
          · exact h')
    have ho : o ∉ ({a, u, v} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hoA (e ▸ ha), hu.symm, hv.symm⟩
    have hau' : {a, u} ∈ K := hK.mem_of_subset hau (by simp [insert_subset_iff])
    have hav' : {a, v} ∈ K := hK.mem_of_subset hau (by simp [insert_subset_iff])
    simp only [pot, if_pos hau', if_pos hav']
    rw [hh _ hau ho a (by simp) u (by simp) v (by simp), mul_inv_cancel_right]
  refine ⟨h', fun t ht hot => ?_, fun u v hu hv huv _ => heq u v hu hv huv⟩
  intro x hx y hy z hz
  by_cases htK : t ∈ K
  · have key : ∀ u ∈ t, ∀ v ∈ t, h' u v = h u v := fun u hu v hv =>
      heq u v (fun e => hot (e ▸ hu)) (fun e => hot (e ▸ hv))
        (hK.mem_of_subset htK (insert_subset hu (singleton_subset_iff.2 hv)))
    rw [key x hx z hz, key y hy z hz, key x hx y hy]
    exact hh t htK hot x hx y hy z hz
  have hsub : t ⊆ A ∪ Q := by
    have hm := ht.2.resolve_left htK
    have hw := (hadm D rfl).2 ((t \ Q) \ A) disjoint_sdiff
      (disjoint_sdiff.mono_right sdiff_subset)
      (hK.mem_of_subset hm (union_subset_union_right sdiff_subset))
    intro w hw'
    by_contra hn
    rw [mem_union, not_or] at hn
    have : w ∈ (t \ Q) \ A := by simp [hw', hn.1, hn.2]
    simp [hw] at this
  simp only [h', hsub hx, hsub hy, hsub hz, and_self, if_true]
  group

/-- **Uniqueness around an inner vertex.** Flat degrees that agree on the edges away from an
inner vertex differ by a gauge at that vertex. -/
theorem gaugeEquiv_of_agree_off (hn : 2 ≤ n) (hK : Pachner.IsFiniteComplex K)
    (hlinks : SphereLinks o (n + 1) K) {a : V} (ha : a ≠ o) (hoa : {o, a} ∉ K)
    (hh : IsFlatOff o K h) (hh' : IsFlatOff o K h')
    (hag : ∀ u v, u ≠ o → v ≠ o → u ≠ a → v ≠ a → {u, v} ∈ K → h' u v = h u v) :
    GaugeEquiv o K h h' := by
  classical
  by_cases haK : {a} ∈ K
  swap
  · refine ⟨1, fun _ _ => rfl, fun u v hu hv huv => ?_⟩
    rw [StateSum.gaugeDeg_of_eq_one h (l := (1 : V → G)) rfl rfl]
    refine hag u v hu hv ?_ ?_ huv <;> rintro rfl <;>
      exact haK (hK.mem_of_subset huv (by simp))
  have hsph : Pachner.IsSphere n (Pachner.link K {a}) := hlinks a ha haK
  -- the ratio of the two degrees of an edge at `a`
  let r : V → G := fun x => h' x a * (h x a)⁻¹
  have hne : ∀ {f : Finset V}, f ∈ Pachner.link K {a} → ∀ x ∈ f, x ≠ o ∧ x ≠ a := by
    intro f hf x hx
    refine ⟨fun e => hoa (hK.mem_of_subset hf.2 ?_), fun e => disjoint_left.1 hf.1
      (mem_singleton_self a) (e ▸ hx)⟩
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_union_right _ (e ▸ hx), mem_union_left _ (mem_singleton_self a)⟩
  have hface : ∀ {f : Finset V}, f ∈ Pachner.link K {a} → ∀ x ∈ f, ∀ y ∈ f, r x = r y := by
    intro f hf x hx y hy
    obtain ⟨⟨hxo, hxa⟩, ⟨hyo, hya⟩⟩ := hne hf x hx, hne hf y hy
    have hot : o ∉ ({a} ∪ f : Finset V) := by
      rw [mem_union, mem_singleton, not_or]
      exact ⟨ha.symm, fun ho => (hne hf o ho).1 rfl⟩
    have hmem : ∀ z ∈ f, z ∈ (({a} ∪ f : Finset V) : Set V) := fun z hz =>
      mem_union_right _ hz
    have ha' : a ∈ (({a} ∪ f : Finset V) : Set V) := mem_union_left _ (mem_singleton_self a)
    simp only [r]
    rw [hh _ hf.2 hot x (hmem x hx) y (hmem y hy) a ha',
      hh' _ hf.2 hot x (hmem x hx) y (hmem y hy) a ha',
      hag x y hxo hyo hxa hya (hK.mem_of_subset hf.2 (insert_subset (hmem x hx)
        (singleton_subset_iff.2 (hmem y hy))))]
    group
  have hconst : ∀ x y, {x} ∈ Pachner.link K {a} → {y} ∈ Pachner.link K {a} → r x = r y := by
    intro x y hx hy
    obtain ⟨f, hf, hxf, hfd⟩ := hsph.exists_facet hx
    obtain ⟨g, hg, hyg, hgd⟩ := hsph.exists_facet hy
    rw [singleton_subset_iff] at hxf hyg
    have key : ∀ g, Relation.ReflTransGen (Pachner.RidgeAdj (Pachner.link K {a}) n) f g →
        g ∈ Pachner.link K {a} → ∀ z ∈ g, r z = r x := by
      intro g hch
      induction hch with
      | refl => exact fun _ z hz => hface hf z hz x hxf
      | @tail p q _ hpq ih =>
        intro _ z hz
        obtain ⟨hp, hq, -, -, hcard⟩ := hpq
        obtain ⟨w, hw⟩ : (p ∩ q).Nonempty := card_pos.1 (by omega)
        exact (hface hq z hz w (mem_inter.1 hw).2).trans (ih hp w (mem_inter.1 hw).1)
    exact (key g (hsph.connected hf hfd hg hgd) hg y hyg).symm
  obtain ⟨x₀, hx₀⟩ : ∃ x, {x} ∈ Pachner.link K {a} := by
    obtain ⟨f, hf, -, hfd⟩ := hsph.exists_facet hsph.isFiniteComplex.empty_mem
    obtain ⟨x, hx⟩ : f.Nonempty := card_pos.1 (by omega)
    exact ⟨x, hsph.isFiniteComplex.mem_of_subset hf (singleton_subset_iff.2 hx)⟩
  refine ⟨update 1 a (r x₀), fun x hx => update_of_ne (fun e => hoa (by rwa [← e])) _ _,
    fun u v hu hv huv => ?_⟩
  have hlink : ∀ z, z ≠ a → {a, z} ∈ K → {z} ∈ Pachner.link K {a} := fun z hz h =>
    ⟨disjoint_singleton.2 hz.symm, by rwa [← insert_eq]⟩
  have hfwd : ∀ z, z ≠ o → z ≠ a → {a, z} ∈ K →
      h' z a = gaugeDeg (update 1 a (r x₀)) h z a := by
    intro z _ hz hzK
    rw [gaugeDeg, update_self, update_of_ne hz, Pi.one_apply, inv_one, mul_one,
      hconst x₀ z hx₀ (hlink z hz hzK)]
    exact (inv_mul_cancel_right _ _).symm
  rcases eq_or_ne u a with rfl | hua <;> rcases eq_or_ne v u with rfl | hvu
  · have hs : o ∉ ({v} : Finset V) := notMem_singleton.2 hu.symm
    rw [IsFlatOn.apply_self (hh' _ haK hs) (mem_singleton_self v),
      gaugeDeg, IsFlatOn.apply_self (hh _ haK hs) (mem_singleton_self v), mul_one,
      mul_inv_cancel]
  · have hot : o ∉ ({u, v} : Finset V) := by simp [hu.symm, hv.symm]
    have hmu : u ∈ (({u, v} : Finset V) : Set V) := by simp
    have hmv : v ∈ (({u, v} : Finset V) : Set V) := by simp
    have e' : h' u v * h' v u = 1 := by
      rw [← hh' _ huv hot v hmv u hmu v hmv, IsFlatOn.apply_self (hh' _ huv hot) hmv]
    have e : h u v * h v u = 1 := by
      rw [← hh _ huv hot v hmv u hmu v hmv, IsFlatOn.apply_self (hh _ huv hot) hmv]
    rw [eq_inv_of_mul_eq_one_left e', gaugeDeg, eq_inv_of_mul_eq_one_left e,
      hfwd v hv hvu huv, gaugeDeg]
    group
  · rw [StateSum.gaugeDeg_of_eq_one h (update_of_ne hua _ _) (update_of_ne hua _ _)]
    exact hag _ _ hu hv hua hua huv
  · rcases eq_or_ne v a with rfl | hva
    · exact hfwd u hu hua (by rwa [pair_comm])
    · rw [StateSum.gaugeDeg_of_eq_one h (update_of_ne hua _ _) (update_of_ne hva _ _)]
      exact hag u v hu hv hua hva huv

end DefectTQFT.Away

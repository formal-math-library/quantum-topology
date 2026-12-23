/-
Surfaces whose components are discs, and potentials of cocycles on discs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SurfaceCollapse
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ShortEdges
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Discs by counting

A surface in which each component has a boundary and meets one of `n` given triangles has Euler
characteristic at most `n`, and when it is `n` each component is a disc.  A disc collapses to a
tree, so a cocycle with values in any group has a potential there.

## Main results

* `LowDimensionalTopology.Tower.forall_component_isDisc`: **discs by counting**.
* `LowDimensionalTopology.Tower.reflTransGen_nonFree`, `LowDimensionalTopology.Tower.card_edges_eq`: the graph left
  by a collapse.
* `LowDimensionalTopology.Tower.exists_potential_of_isDisc`: **potentials on discs**.
* `LowDimensionalTopology.Tower.exists_collapse_of_isSurface`: collapses.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α : Type*} [DecidableEq α] {S T D : Finset (Finset α)} {r t : Finset α}

/-- What a saturated set leaves is saturated. -/
theorem isSaturated_sdiff (h : IsSaturated S D) : IsSaturated S (S \ D) := by
  refine ⟨Finset.sdiff_subset, fun t ht v hvt hv => Finset.mem_sdiff.2 ⟨ht, fun htD => ?_⟩⟩
  obtain ⟨u, hu, hvu⟩ := TriangleSurface.mem_vertices.1 hv
  exact (Finset.mem_sdiff.1 hu).2 (h.2 u (Finset.mem_sdiff.1 hu).1 v hvu
    (TriangleSurface.mem_vertices.2 ⟨t, htD, hvt⟩))

/-- A component of a saturated part is a component of the whole. -/
theorem component_eq_of_isSaturated (hD : IsSaturated S D) (ht : t ∈ D) :
    component D t = component S t := by
  ext u
  rw [mem_component, mem_component]
  constructor
  · exact fun ⟨hu, h⟩ => ⟨hD.1 hu, reflTransGen_adj_mono h hD.1⟩
  · rintro ⟨-, h⟩
    suffices u ∈ D ∧ Relation.ReflTransGen (Adj D fun _ => True) t u from this
    induction h with
    | refl => exact ⟨ht, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨-, hb, e, he, -, hea, heb⟩ := hab
      have heD : e ∈ edges D :=
        TriangleSurface.mem_edges.2 ⟨(TriangleSurface.mem_edges.1 he).1, a, ih.1, hea⟩
      exact ⟨hD.mem_of_subset heD hb heb, ih.2.tail
        ⟨ih.1, hD.mem_of_subset heD hb heb, e, heD, trivial, hea, heb⟩⟩

/-- **Discs by counting.**  If every component has a boundary and meets a set of `n` triangles,
the Euler characteristic is at most `n`, and every component is a disc when it is `n`. -/
theorem forall_component_isDisc (hS : IsSurface S)
    (hb : ∀ t ∈ S, (boundary (component S t)).Nonempty) {R : Finset (Finset α)}
    (hR : ∀ t ∈ S, ∃ r ∈ R, r ∈ component S t) :
    eulerChar S ≤ R.card ∧ ((R.card : ℤ) ≤ eulerChar S → ∀ t ∈ S, IsDisc (component S t)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, R.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S R with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨by simp [eulerChar, vertices, edges], fun _ t ht => absurd ht (Finset.notMem_empty t)⟩
  set D := component S t₀ with hD
  have hsat : IsSaturated S D := hS.isSaturated_component t₀
  have hrest : IsSaturated S (S \ D) := isSaturated_sdiff hsat
  obtain ⟨r₀, hr₀, hr₀D⟩ := hR t₀ ht₀
  have hDsurf := hsat.isSurface hS
  have hDconn := isConnected_component ht₀
  have hDle : eulerChar D ≤ 1 := by
    have := eulerChar_le hDsurf.card_eq hDsurf.degree_le hDconn
    rwa [if_pos (hb t₀ ht₀)] at this
  have hcomp : ∀ t ∈ S \ D, component (S \ D) t = component S t := fun t ht =>
    component_eq_of_isSaturated hrest ht
  have hR' : ∀ t ∈ S \ D, ∃ r ∈ R.erase r₀, r ∈ component (S \ D) t := fun t ht => by
    rw [hcomp t ht]
    obtain ⟨r, hr, hrt⟩ := hR t (Finset.mem_sdiff.1 ht).1
    refine ⟨r, Finset.mem_erase.2 ⟨fun e => ?_, hr⟩, hrt⟩
    subst e
    rw [← hcomp t ht] at hrt
    exact (Finset.mem_sdiff.1 (mem_component.1 hrt).1).2 hr₀D
  have hlt : (R.erase r₀).card < n := hn ▸ Finset.card_erase_lt_of_mem hr₀
  obtain ⟨hle, hall⟩ := ih _ hlt (hrest.isSurface hS)
    (fun t ht => by rw [hcomp t ht]; exact hb t (Finset.mem_sdiff.1 ht).1) hR' rfl
  have hsum := hsat.eulerChar_add
  have hcard := Finset.card_erase_add_one hr₀
  refine ⟨by omega, fun hge t ht => ?_⟩
  by_cases htD : t ∈ D
  · have hone : IsDisc D := ⟨hDsurf, hDconn, hb t₀ ht₀, by omega⟩
    rw [← component_eq_of_isSaturated hsat htD]
    convert hone using 1
    refine Finset.Subset.antisymm (fun u hu => (mem_component.1 hu).1) fun u hu =>
      mem_component.2 ⟨hu, hDconn.2 t htD u hu⟩
  · have htR := Finset.mem_sdiff.2 ⟨ht, htD⟩
    rw [← hcomp t htR]
    exact hall (by omega) t htR

section Collapse

variable {rank : Finset α → ℕ} {free : Finset α → Finset α}
  (hcol : ∀ s ∈ T, free s ⊆ s ∧ (free s).card = 2 ∧
    ∀ u ∈ T, u ≠ s → free s ⊆ u → rank u < rank s)

include hcol in
/-- A collapse frees as many edges as there are triangles. -/
theorem card_edges_eq : (edges T \ T.image free).card + T.card = (edges T).card := by
  have hinj : Set.InjOn free (T : Set (Finset α)) := fun a ha b hb h => by
    by_contra hne
    have h₁ := (hcol a ha).2.2 b hb (fun e => hne e.symm) (h ▸ (hcol b hb).1)
    have h₂ := (hcol b hb).2.2 a ha hne (h.symm ▸ (hcol a ha).1)
    omega
  have hsub : T.image free ⊆ edges T := Finset.image_subset_iff.2 fun s hs =>
    TriangleSurface.mem_edges.2 ⟨(hcol s hs).2.1, s, hs, (hcol s hs).1⟩
  rw [← Finset.card_image_of_injOn hinj, Finset.card_sdiff_add_card_eq_card hsub]

include hcol in
/-- The edges left by a collapse join the ends of every edge. -/
theorem reflTransGen_nonFree (h3 : ∀ t ∈ T, t.card = 3) {e : Finset α} (he : e ∈ edges T)
    {x y : α} (hx : x ∈ e) (hy : y ∈ e) :
    Relation.ReflTransGen (EdgeLinked (edges T \ T.image free)) x y := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ T, rank s < B :=
    ⟨(T.sup rank) + 1, fun s hs => Nat.lt_succ_of_le (Finset.le_sup hs)⟩
  suffices key : ∀ k, ∀ s ∈ T, B ≤ rank s + k → ∀ x ∈ free s, ∀ y ∈ free s,
      Relation.ReflTransGen (EdgeLinked (edges T \ T.image free)) x y by
    by_cases hf : e ∈ T.image free
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hf
      exact key B s hs (Nat.le_add_left _ _) x hx y hy
    · exact .single ⟨e, Finset.mem_sdiff.2 ⟨he, hf⟩, hx, hy⟩
  intro k
  induction k with
  | zero => exact fun s hs h => absurd (hB s hs) (by omega)
  | succ k ih =>
    intro s hs hk x hx y hy
    obtain ⟨hsub, hc, -⟩ := hcol s hs
    obtain ⟨c, hc'⟩ : ∃ c, s \ free s = {c} := Finset.card_eq_one.1 (by
      rw [Finset.card_sdiff_of_subset hsub, h3 s hs, hc])
    obtain ⟨hcs, hcf⟩ := Finset.mem_sdiff.1 (hc' ▸ Finset.mem_singleton_self c : c ∈ s \ free s)
    have side : ∀ z ∈ free s, Relation.ReflTransGen (EdgeLinked (edges T \ T.image free)) z c ∧
        Relation.ReflTransGen (EdgeLinked (edges T \ T.image free)) c z := fun z hz => by
      have hzc : z ≠ c := fun e => hcf (e ▸ hz)
      have he' : ({z, c} : Finset α) ∈ edges T := TriangleSurface.mem_edges.2
        ⟨Finset.card_pair hzc, s, hs, by simp [Finset.insert_subset_iff, hsub hz, hcs]⟩
      by_cases hf : ({z, c} : Finset α) ∈ T.image free
      · obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hf
        have hne : u ≠ s := fun e => hcf (by rw [← e, hue]; simp)
        have := (hcol u hu).2.2 s hs hne.symm
          (by rw [hue]; simp [Finset.insert_subset_iff, hsub hz, hcs])
        exact ⟨ih u hu (by omega) z (by rw [hue]; simp) c (by rw [hue]; simp),
          ih u hu (by omega) c (by rw [hue]; simp) z (by rw [hue]; simp)⟩
      · exact ⟨.single ⟨_, Finset.mem_sdiff.2 ⟨he', hf⟩, by simp, by simp⟩,
          .single ⟨_, Finset.mem_sdiff.2 ⟨he', hf⟩, by simp, by simp⟩⟩
    exact (side x hx).1.trans (side y hy).2

end Collapse

/-- A tree has a potential for any values on its edges. -/
theorem exists_potential_of_tree {G : Type*} [Group G] {Z : Finset (Finset α)} {V : Finset α}
    {v : α} (hv : v ∈ V) (h2 : ∀ e ∈ Z, e.card = 2)
    (hconn : ∀ w ∈ V, Relation.ReflTransGen (EdgeLinked Z) v w) (hcard : Z.card < V.card)
    (φ : α → α → G) (hinv : ∀ x y, φ y x = (φ x y)⁻¹) (hself : ∀ x, φ x x = 1) :
    ∃ P : α → G, ∀ e ∈ Z, ∀ x ∈ e, ∀ y ∈ e, φ x y = (P x)⁻¹ * P y := by
  classical
  let Γ : SimpleGraph α := SimpleGraph.fromRel (EdgeLinked Z)
  have hreach : ∀ w ∈ V, Γ.Reachable v w := fun w hw => by
    have h := hconn w hw
    clear hw
    induction h with
    | refl => exact .refl _
    | @tail a b _ hab ih =>
      rcases eq_or_ne a b with rfl | hne
      exacts [ih, ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨hne, .inl hab⟩))]
  have hpar : ∀ w ∈ V.erase v, ∃ u, ({u, w} : Finset α) ∈ Z ∧ Γ.dist v u + 1 = Γ.dist v w := by
    intro w hw
    obtain ⟨hwv, hwV⟩ := Finset.mem_erase.1 hw
    obtain ⟨p, hp⟩ := (hreach w hwV).symm.exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hwv
    | @cons _ u _ hadj q =>
      obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      obtain ⟨e, he, hwe, hue⟩ : ∃ e ∈ Z, w ∈ e ∧ u ∈ e :=
        h.elim (fun ⟨e, he, a, b⟩ => ⟨e, he, a, b⟩) fun ⟨e, he, a, b⟩ => ⟨e, he, b, a⟩
      refine ⟨u, ?_, ?_⟩
      · rwa [show ({u, w} : Finset α) = e from Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, hwe, hue])
          (by rw [h2 e he, Finset.card_pair hne.symm])]
      · rw [SimpleGraph.Walk.length_cons] at hp
        have h₁ : Γ.dist u v ≤ q.length := SimpleGraph.dist_le q
        have h₂ : Γ.dist w v ≤ Γ.dist u v + 1 := by
          obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
          exact hq' ▸ SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj q')
        rw [SimpleGraph.dist_comm (u := v) (v := u), SimpleGraph.dist_comm (u := v) (v := w)]
        omega
  choose! par hparZ hpard using hpar
  have himg : (V.erase v).image (fun w => ({par w, w} : Finset α)) = Z := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hparZ) ?_
    rw [Finset.card_image_of_injOn fun a ha b hb h => ?_, Finset.card_erase_of_mem hv]
    · omega
    · have ha' : a ∈ ({par b, b} : Finset α) := h ▸ by simp
      have hb' : b ∈ ({par a, a} : Finset α) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      by_contra hne
      have h₁ := hpard a ha
      have h₂ := hpard b hb
      rw [← ha'.resolve_right hne] at h₂
      rw [← hb'.resolve_right (Ne.symm hne)] at h₁
      omega
  -- the potential, by distance from the root
  have key : ∀ k, ∃ P : α → G, ∀ w ∈ V.erase v, Γ.dist v w ≤ k →
      φ (par w) w = (P (par w))⁻¹ * P w := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 1, fun w hw h => absurd (hpard w hw) (by omega)⟩
    | succ k ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨fun x => if Γ.dist v x ≤ k then P x else P (par x) * φ (par x) x, fun w hw h => ?_⟩
      have hp := hpard w hw
      dsimp only
      rw [if_pos (by omega : Γ.dist v (par w) ≤ k)]
      split_ifs with hk
      · exact hP w hw hk
      · group
  obtain ⟨P, hP⟩ := key (V.sup fun w => Γ.dist v w)
  refine ⟨P, fun e he x hx y hy => ?_⟩
  rw [← himg] at he
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
  have h := hP w hw (Finset.le_sup (f := fun w => Γ.dist v w) (Finset.mem_of_mem_erase hw))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [hself]; group
  · exact h
  · rw [hinv, h]; group
  · rw [hself]; group

/-- A connected set of triangles has a connected dual graph. -/
theorem reachable_dualGraph (hc : IsConnected T) {s u : Finset α} (hs : s ∈ T) (hu : u ∈ T) :
    (dualGraph T).Reachable s u := by
  have h := hc.2 s hs u hu
  clear hu
  induction h with
  | refl => exact .refl _
  | @tail a c _ hac ih =>
    obtain ⟨ha, hc, e, he, -, hea, hec⟩ := hac
    rcases eq_or_ne a c with rfl | hne
    · exact ih
    · exact ih.trans (SimpleGraph.Adj.reachable (dualGraph_adj.2
        ⟨hne, ha, hc, e, (TriangleSurface.mem_edges.1 he).1, hea, hec⟩))

/-- A connected surface with boundary collapses. -/
theorem exists_collapse_of_isSurface (hT : IsSurface T) (hc : IsConnected T)
    (hb : (boundary T).Nonempty) :
    ∃ (rank : Finset α → ℕ) (free : Finset α → Finset α), (∀ s ∈ T, rank s < T.card) ∧
      ∀ s ∈ T, free s ⊆ s ∧ (free s).card = 2 ∧
        ∀ u ∈ T, u ≠ s → free s ⊆ u → rank u < rank s := by
  obtain ⟨e₀, he₀⟩ := hb
  obtain ⟨he₀', hdeg₀⟩ := TriangleSurface.mem_boundary.1 he₀
  exact exists_collapse_of_connected
    (fun e he => by
      by_cases h : e ∈ edges T
      · exact hT.degree_le e h
      · exact (degree_eq_zero he h).trans_le (Nat.zero_le 2))
    (fun s hs u hu => reachable_dualGraph hc hs hu)
    ⟨e₀, (TriangleSurface.mem_edges.1 he₀').1, hdeg₀⟩

/-- **Potentials on discs.**  A cocycle on a disc that is one on the boundary is the difference of
a potential that is one at the boundary vertices. -/
theorem exists_potential_of_isDisc {G : Type*} [Group G] {φ : α → α → G} (hT : IsDisc T)
    (hφ : IsCocycle T φ) (hb : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, φ x y = 1) :
    ∃ P : α → G, (∀ x ∈ vertices (boundary T), P x = 1) ∧
      ∀ e ∈ edges T, ∀ x ∈ e, ∀ y ∈ e, φ x y = (P x)⁻¹ * P y := by
  classical
  obtain ⟨e₀, he₀⟩ := hT.boundary_nonempty
  obtain ⟨he₀', hdeg₀⟩ := TriangleSurface.mem_boundary.1 he₀
  obtain ⟨rank, free, -, hcol⟩ := exists_collapse_of_isSurface hT.toIsSurface hT.connected
    hT.boundary_nonempty
  set N := edges T \ T.image free
  obtain ⟨v, hv⟩ : (vertices (boundary T)).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1
      (by rw [(TriangleSurface.mem_edges.1 he₀').1]; omega : 0 < e₀.card)
    exact ⟨x, TriangleSurface.mem_vertices.2 ⟨e₀, he₀, hx⟩⟩
  have hcard : N.card < (vertices T).card := by
    have h₁ : N.card + T.card = (edges T).card := card_edges_eq hcol
    have h₂ := hT.eulerChar_eq
    rw [eulerChar] at h₂
    omega
  obtain ⟨P, hP⟩ := exists_potential_of_tree (vertices_boundary_subset hv)
    (fun e he => (TriangleSurface.mem_edges.1 (Finset.mem_sdiff.1 he).1).1)
    (fun w hw => vertex_induction hT.connected
      (P := fun w => Relation.ReflTransGen (EdgeLinked N) v w)
      (fun e he a ha b hb h => h.trans (reflTransGen_nonFree hcol hT.card_eq he ha hb))
      (vertices_boundary_subset hv) .refl hw)
    hcard φ hφ.inv hφ.self
  -- downwards in rank to the free edges
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ T, rank s < B :=
    ⟨(T.sup rank) + 1, fun s hs => Nat.lt_succ_of_le (Finset.le_sup hs)⟩
  have key : ∀ k, ∀ s ∈ T, B ≤ rank s + k → ∀ x ∈ free s, ∀ y ∈ free s,
      φ x y = (P x)⁻¹ * P y := by
    intro k
    induction k with
    | zero => exact fun s hs h => absurd (hB s hs) (by omega)
    | succ k ih =>
      intro s hs hk x hx y hy
      obtain ⟨hsub, hc, -⟩ := hcol s hs
      obtain ⟨c, hc'⟩ : ∃ c, s \ free s = {c} := Finset.card_eq_one.1 (by
        rw [Finset.card_sdiff_of_subset hsub, hT.card_eq s hs, hc])
      obtain ⟨hcs, hcf⟩ := Finset.mem_sdiff.1 (hc' ▸ Finset.mem_singleton_self c : c ∈ s \ free s)
      have side : ∀ z ∈ free s, φ z c = (P z)⁻¹ * P c := fun z hz => by
        have hzc : z ≠ c := fun e => hcf (e ▸ hz)
        have he' : ({z, c} : Finset α) ∈ edges T := TriangleSurface.mem_edges.2
          ⟨Finset.card_pair hzc, s, hs, by simp [Finset.insert_subset_iff, hsub hz, hcs]⟩
        by_cases hf : ({z, c} : Finset α) ∈ T.image free
        · obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hf
          have hne : u ≠ s := fun e => hcf (by rw [← e, hue]; simp)
          have := (hcol u hu).2.2 s hs hne.symm
            (by rw [hue]; simp [Finset.insert_subset_iff, hsub hz, hcs])
          exact ih u hu (by omega) z (by rw [hue]; simp) c (by rw [hue]; simp)
        · exact hP _ (Finset.mem_sdiff.2 ⟨he', hf⟩) z (by simp) c (by simp)
      rw [← hφ.mul s hs x (hsub hx) c hcs y (hsub hy), side x hx, hφ.inv y c, side y hy]
      group
  have hall : ∀ e ∈ edges T, ∀ x ∈ e, ∀ y ∈ e, φ x y = (P x)⁻¹ * P y := fun e he x hx y hy => by
    by_cases hf : e ∈ T.image free
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hf
      exact key B s hs (Nat.le_add_left _ _) x hx y hy
    · exact hP e (Finset.mem_sdiff.2 ⟨he, hf⟩) x hx y hy
  -- one value along the boundary
  have hconst : (vertices (boundary T)).filter (fun w => P w = P v) = vertices (boundary T) := by
    refine hT.eq_vertices_boundary (Finset.filter_subset _ _) (fun e he a ha b hb' h => ?_)
      ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
    obtain ⟨-, hPa⟩ := Finset.mem_filter.1 h
    refine Finset.mem_filter.2 ⟨TriangleSurface.mem_vertices.2 ⟨e, he, hb'⟩, ?_⟩
    have := hb e he a ha b hb'
    rw [hall e (boundary_subset_edges he) a ha b hb', inv_mul_eq_one] at this
    rw [← this, hPa]
  refine ⟨fun x => (P v)⁻¹ * P x, fun x hx => ?_, fun e he x hx y hy => ?_⟩
  · rw [← hconst] at hx
    simp [(Finset.mem_filter.1 hx).2]
  · rw [hall e he x hx y hy]
    group

end LowDimensionalTopology.Tower

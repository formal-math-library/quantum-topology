/-
Room for rows around two trees on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.RegionEdges

/-!
# Room for rows around two trees

Edges in regions are cut that do not join two vertices of the larger tree.  So a point of a line
gets two neighbours between the edge to the tree and the walls, and a vertex of the smaller tree
gets two neighbours outside the larger one.

## Main definitions

* `DefectTQFT.RTDefect.HasGap S p x`: two edges in regions after an edge.

## Main results

* `DefectTQFT.RTDefect.IsTreePair.exists_hasRoom`: after the cuts there is room for rows.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe u v

namespace DefectTQFT.RTDefect

/-- Around `p` the edge to `x` is followed by two edges in regions. -/
def HasGap {L : Fin 4 → Type u} (S : StratifiedComplex L 1) (p x : ℕ) : Prop :=
  ∃ y z, IsTri S 1 p x y ∧ IsTri S 1 p y z ∧ (∃ c, S.label {p, y} = some ⟨3, c⟩) ∧
    ∃ c, S.label {p, z} = some ⟨3, c⟩

section Cut

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {T : List ℕ} {δ : ℤˣ} {a b w x y z : ℕ}

/-- A triangle with the edge is cut into two. -/
theorem isTri_starEdge_of_pair (h : IsTri S δ x y z) (hw : w ∉ S.vertices) (hab : a ≠ b)
    (hs : ({a, b} : Finset ℕ) = {x, y}) :
    IsTri (S.starEdge a b w) δ x w z ∧ IsTri (S.starEdge a b w) δ w y z := by
  have h' : S.starEdge a b w = S.starEdge x y w := by
    rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, starEdge_comm hab]
  rw [h']
  exact ⟨h.starEdge_left hw, h.starEdge_right hw⟩

/-- An induced tree contains no triangle. -/
theorem IsInducedTree.notMem_of_isTri (h : IsInducedTree S T) (ht : IsTri S δ x y z) (hx : x ∈ T)
    (hy : y ∈ T) : z ∉ T := by
  induction h with
  | single =>
    rw [List.mem_singleton] at hx hy
    exact absurd ht.1 (by simp [hx, hy])
  | @cons v u T h hv hu huv hb ih =>
    have key {p q r : ℕ} (ht : IsTri S δ p q r) (hp : p ∈ T) (hq : q ∈ T) : r ≠ v := by
      rintro rfl
      have h := (hb p hp (S.isSome_of_subset ht.2.1 (by simp [Finset.insert_subset_iff])
        (by simp))).trans (hb q hq (S.isSome_of_subset ht.2.1 (by simp) (by simp))).symm
      exact absurd ht.1 (by simp [h])
    have hn := ht.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro hz
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact key ht.rotate.rotate ((List.mem_cons.1 hy).resolve_left (Ne.symm hn.1.1))
        ((List.mem_cons.1 hz).resolve_left (Ne.symm hn.1.2)) rfl
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact key ht.rotate ((List.mem_cons.1 hz).resolve_left (Ne.symm hn.2.1)) hx' rfl
    exact ih hx' hy' ((List.mem_cons.1 hz).resolve_left (key ht hx' hy'))

end Cut

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a b w p x y : ℕ}

/-- The edges of a triangle. -/
theorem pair_eq_of_subset {p x y : ℕ} (hab : a ≠ b) (h : {a, b} ⊆ ({p, x, y} : Finset ℕ)) :
    ({a, b} : Finset ℕ) = {p, x} ∨ ({a, b} : Finset ℕ) = {p, y} ∨ ({a, b} : Finset ℕ) = {x, y} := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at h
  obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := h <;> simp_all [Finset.pair_comm]

/-- The edges of a triangle at a vertex in a region. -/
theorem exists_label_of_isTri {δ : ℤˣ} {z : ℕ}
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) (h : IsTri S δ x y z)
    (hz : ∃ c, S.label {z} = some ⟨3, c⟩) :
    (∃ c, S.label {x, z} = some ⟨3, c⟩) ∧ ∃ c, S.label {y, z} = some ⟨3, c⟩ := by
  constructor <;> refine exists_label_pair hS (S.isSome_of_subset h.2.1 ?_ (by simp)) hz
  all_goals simp [Finset.insert_subset_iff]

/-- Two edges in regions still follow the edge from `p` to `x` when another edge in a region is
cut. -/
theorem HasGap.starEdge (h : HasGap S p x)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) (hab : a ≠ b) {c : ι}
    (hc : S.label {a, b} = some ⟨3, c⟩) (hw : w ∉ S.vertices)
    (hpx : ({a, b} : Finset ℕ) ≠ {p, x}) : HasGap (S.starEdge a b w) p x := by
  obtain ⟨y, z, h₁, h₂, h₃, h₄⟩ := h
  have he : {a, b} ∈ S.faces := mem_faces.2 (by rw [hc]; rfl)
  have hS' := FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
  have hl : ∃ c, (S.starEdge a b w).label {w} = some ⟨3, c⟩ :=
    ⟨c, (label_starEdge_new hab).trans hc⟩
  have hold {u : ℕ} (hu : ¬ {a, b} ⊆ ({p, u} : Finset ℕ)) (h : ∃ c, S.label {p, u} = some ⟨3, c⟩) :
      ∃ c, (S.starEdge a b w).label {p, u} = some ⟨3, c⟩ := by
    obtain ⟨r, hr⟩ := h
    rw [label_starEdge, starLabel, if_neg hu,
      starParent_of_notMem (notMem_of_mem_faces hw (mem_faces.2 (by rw [hr]; rfl)))]
    exact ⟨r, hr⟩
  have hn₁ := h₁.1
  have hn₂ := h₂.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn₁ hn₂
  by_cases hx : {a, b} ⊆ ({p, x, y} : Finset ℕ)
  · rcases pair_eq_of_subset hab hx with hs | hs | hs
    · exact absurd hs hpx
    · have h₁' := (isTri_starEdge_of_pair h₁.rotate hw hab (hs.trans (Finset.pair_comm _ _))).2
      have h₂' := (isTri_starEdge_of_pair h₂ hw hab hs).1
      refine ⟨w, z, h₁'.rotate.rotate, h₂', (exists_label_of_isTri hS' h₂'.rotate hl).2,
        hold ?_ h₄⟩
      simp [hs, Finset.insert_subset_iff, hn₂.2.1, Ne.symm hn₂.1.1]
    · obtain ⟨h₁', h₂'⟩ := isTri_starEdge_of_pair h₁.rotate.rotate hw hab hs
      refine ⟨w, y, h₁'.rotate, h₂'.rotate,
        (exists_label_of_isTri hS' h₂'.rotate.rotate hl).2, hold ?_ h₃⟩
      simp [hs, Finset.insert_subset_iff, hn₁.2.1, Ne.symm hn₁.1.1]
  have h₁' := h₁.starEdge hw hx
  have h₃' := hold (fun h => hx (h.trans (by simp [Finset.insert_subset_iff]))) h₃
  by_cases hz : {a, b} ⊆ ({p, y, z} : Finset ℕ)
  · suffices h₂' : IsTri (S.starEdge a b w) 1 p y w from
      ⟨y, w, h₁', h₂', h₃', (exists_label_of_isTri hS' h₂' hl).1⟩
    rcases pair_eq_of_subset hab hz with hs | hs | hs
    · exact absurd (hs ▸ by simp [Finset.insert_subset_iff]) hx
    · rw [Finset.pair_comm p z] at hs
      exact (isTri_starEdge_of_pair h₂.rotate hw hab hs).2.rotate.rotate
    · exact (isTri_starEdge_of_pair h₂.rotate.rotate hw hab hs).1.rotate
  · exact ⟨y, z, h₁', h₂.starEdge hw hz, h₃',
      hold (fun h => hz (h.trans (by simp [Finset.insert_subset_iff]))) h₄⟩

/-- An edge of a triangle can be cut if it lies in a region and does not join two vertices of the
larger tree. -/
theorem IsTreePair.exists_cut (h : IsTreePair S I A B) (ht : IsTri S 1 p x y)
    (hc : ∃ c, S.label {x, y} = some ⟨3, c⟩) (hB : x ∈ B → y ∉ B) {N : Finset ℕ}
    (hN : ∀ q ∈ N, q ∈ B ∧ ∃ u ∈ A, HasGap S q u) :
    ∃ R w, w ∉ S.vertices ∧ IsFiner S R ∧ IsTreePair R I A B ∧ IsTri R 1 p x w ∧ IsTri R 1 p w y ∧
      (∃ c, R.label {w} = some ⟨3, c⟩) ∧ ∀ q ∈ N, q ∈ B ∧ ∃ u ∈ A, HasGap R q u := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨w, hw⟩ := S.finite_vertices.exists_notMem
  have hxy : x ≠ y := by
    rintro rfl
    simpa using ht.1
  refine ⟨_, w, hw, isFiner_starEdge hxy (mem_faces.2 (by rw [hc]; rfl)) hw,
    h.starEdge hxy hc hB hw, (ht.rotate.rotate.starEdge_left hw).rotate,
    (ht.rotate.rotate.starEdge_right hw).rotate, ⟨c, (label_starEdge_new hxy).trans hc⟩,
    fun q hq => ?_⟩
  obtain ⟨hqB, u, hu, hg⟩ := hN q hq
  refine ⟨hqB, u, hu, hg.starEdge h.isDefectSphere hxy hc hw fun hs => ?_⟩
  have hsub {v : ℕ} (hv : v ∈ ({x, y} : Finset ℕ)) : v ∈ B := by
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    exacts [hqB, (h.mem_iff v).2 (.inl hu)]
  exact hB (hsub (by simp)) (hsub (by simp))

/-- There is room at the points of lines after edges in regions are cut. -/
theorem IsTreePair.exists_hasGap (h : IsTreePair S I A B) (N : Finset ℕ)
    (hN : ∀ p ∈ N, ∃ x, S.label {p} = some ⟨1, x⟩) :
    ∃ R, IsFiner S R ∧ IsTreePair R I A B ∧ ∀ p ∈ N, p ∈ B ∧ ∃ x ∈ A, HasGap R p x := by
  induction N using Finset.induction_on with
  | empty => exact ⟨S, .refl S, h, by simp⟩
  | @insert p N hp ih =>
    obtain ⟨R, hR, hT, hg⟩ := ih fun q hq => hN q (Finset.mem_insert_of_mem hq)
    obtain ⟨X, hX⟩ := hN p (Finset.mem_insert_self p N)
    rw [← hR.label_eq p (mem_faces.2 (by rw [hX]; rfl))] at hX
    have hpB : p ∈ B := (hT.mem_iff p).2 (.inr ⟨X, hX⟩)
    obtain ⟨x, hx, hr, hn, -⟩ := hT.exists_leaf p X hX
    have hxB : x ∈ B := (hT.mem_iff x).2 (.inl hx)
    have hxp : x ≠ p := fun e => hT.notMem x hx X (e ▸ hX)
    obtain ⟨Q⟩ := nonempty_cyclicOrder hT.isDefectSphere (hT.right.mem_vertices hpB)
    obtain ⟨i, hi⟩ := exists_vertex_eq Q (mem_vertices_link.2 ⟨hxp.symm, (hn x hxB hxp).2 rfl⟩)
    have h₁ := isTri_vertex Q (i + 1)
    rw [hi] at h₁
    have hn₁ := h₁.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn₁
    have hv : Q.vertex (i + 1 + 1) ∉ B := fun hv => hn₁.2.1 ((hn _ hv (Ne.symm hn₁.1.2)).1
      (R.isSome_of_subset h₁.2.1 (by simp [Finset.insert_subset_iff]) (by simp))).symm
    have hc := (exists_label_of_isTri hT.isDefectSphere h₁.rotate hr).1
    rw [Finset.pair_comm] at hc
    obtain ⟨R₁, w, hw, hF, hT₁, h₂, -, hl, hg₁⟩ := hT.exists_cut h₁ hc (fun _ => hv) hg
    obtain ⟨R₂, w', -, hF', hT₂, h₃, h₄, hl', hg₂⟩ := hT₁.exists_cut h₂
      (exists_label_of_isTri hT₁.isDefectSphere h₂ hl).2
      (fun _ h => hw (hT.right.mem_vertices h)) hg₁
    refine ⟨R₂, (hR.trans hF).trans hF', hT₂, (Finset.forall_mem_insert _ _ _).2
      ⟨⟨hpB, x, hx, w', w, h₃, h₄, (exists_label_of_isTri hT₂.isDefectSphere h₃ hl').1,
        (exists_label_of_isTri hT₂.isDefectSphere h₄ ?_).1⟩, hg₂⟩⟩
    rwa [hF'.label_eq w (mem_vertices_of_mem h₂.2.1 (by simp))]

/-- The second edge after the edge to the tree. -/
theorem IsTreePair.exists_next (h : IsTreePair S I A B)
    (hg : ∀ p X, S.label {p} = some ⟨1, X⟩ → ∃ x ∈ A, HasGap S p x) :
    ∃ t : ℕ → ℕ, ∀ p X, S.label {p} = some ⟨1, X⟩ → ∀ a ∈ A, {p, a} ∈ S.faces →
      ∃ z, IsTri S 1 p a z ∧ IsTri S 1 p z (t p) ∧ (∃ c, S.label {p, z} = some ⟨3, c⟩) ∧
        ∃ c, S.label {p, t p} = some ⟨3, c⟩ := by
  have key (p : ℕ) : ∃ t : ℕ, ∀ X, S.label {p} = some ⟨1, X⟩ → ∀ a ∈ A, {p, a} ∈ S.faces →
      ∃ z, IsTri S 1 p a z ∧ IsTri S 1 p z t ∧ (∃ c, S.label {p, z} = some ⟨3, c⟩) ∧
        ∃ c, S.label {p, t} = some ⟨3, c⟩ := by
    by_cases hp : ∃ X, S.label {p} = some ⟨1, X⟩
    · obtain ⟨X, hX⟩ := hp
      obtain ⟨x, hx, y, z, hy⟩ := hg p X hX
      obtain ⟨q, -, -, hn, -⟩ := h.exists_leaf p X hX
      have hq {b : ℕ} (hb : b ∈ A) (hf : {p, b} ∈ S.faces) : b = q :=
        (hn b ((h.mem_iff b).2 (.inl hb)) fun e => h.notMem b hb X (e ▸ hX)).1 hf
      refine ⟨z, fun _ _ b hb hf => ⟨y, ?_⟩⟩
      rwa [hq hb hf, ← hq hx (S.isSome_of_subset hy.1.2.1 (by simp [Finset.insert_subset_iff])
        (by simp))]
    · exact ⟨0, fun X hX => absurd ⟨X, hX⟩ hp⟩
  choose t ht using key
  exact ⟨t, ht⟩

/-- Two trees on a decorated sphere have room for rows around them after edges in regions are
cut. -/
theorem IsTreePair.exists_hasRoom (h : IsTreePair S I A B) :
    ∃ (R : StratifiedComplex (HigherLabel P E) 1) (a x y : ℕ) (t : ℕ → ℕ),
      Equivalent S R ∧ IsTreePair R I A B ∧ HasRoom R A B a x y t := by
  classical
  obtain ⟨R, hR, hT, hg⟩ := h.exists_hasGap
    (S.vertexFinset.filter fun v => ∃ x, S.label {v} = some ⟨1, x⟩) fun p hp =>
      (Finset.mem_filter.1 hp).2
  obtain ⟨a, ha, hr⟩ := hT.exists_region
  have haB : a ∈ B := (hT.mem_iff a).2 (.inl ha)
  obtain ⟨Q⟩ := nonempty_cyclicOrder hT.isDefectSphere (hT.right.mem_vertices haB)
  obtain ⟨u, v, ht, hv⟩ : ∃ u v, IsTri R 1 a u v ∧ v ∉ B := by
    by_cases h₁ : Q.vertex 1 ∈ B
    · exact ⟨_, _, isTri_vertex Q 1, hT.right.notMem_of_isTri (isTri_vertex Q 1) haB h₁⟩
    · exact ⟨_, _, isTri_vertex Q 0, h₁⟩
  obtain ⟨R₁, w, hw, hF, hT₁, -, h₁, hl, hg₁⟩ := hT.exists_cut ht.rotate.rotate
    (exists_label_of_isTri hT.isDefectSphere ht.rotate.rotate hr).2 (fun h => absurd h hv) hg
  obtain ⟨R₂, w', hw', hF', hT₂, -, h₂, hl', hg₂⟩ := hT₁.exists_cut h₁.rotate
    (exists_label_of_isTri hT₁.isDefectSphere h₁.rotate hl).2
    (fun _ h => hw (hT.right.mem_vertices h)) hg₁
  have hRR := (hR.trans hF).trans hF'
  obtain ⟨t, ht⟩ := hT₂.exists_next fun p X hX => (hg₂ p (Finset.mem_filter.2 ⟨mem_vertexFinset.2
    (hRR.mem_of_line p X hX), X, (hRR.label_eq p (hRR.mem_of_line p X hX)).symm.trans hX⟩)).2
  have hl'' : ∃ c, R₂.label {w} = some ⟨3, c⟩ := by
    rwa [hF'.label_eq w (mem_vertices_of_mem h₁.2.1 (by simp))]
  exact ⟨R₂, a, w', w, t, equivalence_equivalent.symm hRR.equivalent, hT₂, ht, ha,
    ⟨fun h => hw' (hT₁.right.mem_vertices h), fun h => hw (hT.right.mem_vertices h)⟩, h₂,
    (exists_label_of_isTri hT₂.isDefectSphere h₂.rotate hl').2,
    (exists_label_of_isTri hT₂.isDefectSphere h₂ hl'').1⟩

end DefectTQFT.RTDefect

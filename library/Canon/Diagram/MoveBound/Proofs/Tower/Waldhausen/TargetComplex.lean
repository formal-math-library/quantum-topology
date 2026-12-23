/-
The surface of a cut of a target as a complex of crossed edges.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The surface as a complex of crossed edges

A crossed edge directed to one side is a vertex, and the vertices in one tetrahedron are a member.
In a member the triangles at its least vertex replace the member up to moves.  Those that hold the
vertex opposite to the least one triangulate the disc; one more, if there is one, has a free edge.

## Main definitions

* `LowDimensionalTopology.Tower.crossingCode`, `LowDimensionalTopology.Tower.crossingPair`: numbers of directed edges.
* `LowDimensionalTopology.Tower.tetraPairs`, `LowDimensionalTopology.Tower.surfaceList`: the members.
* `LowDimensionalTopology.Tower.coneTriangles`, `LowDimensionalTopology.Tower.IsFlatTriangle`: the triangles.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.exists_tetraPairs_eq`: the vertices in a tetrahedron.
* `LowDimensionalTopology.Tower.IsTargetCut.card_flat_at_edge`: one flat triangle on a side of a disc.
* `LowDimensionalTopology.Tower.IsTargetCut.not_sharesEnd_of_not_flat`: the edge of the other triangle.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n : ℕ}

/-- The number of a directed edge. -/
def crossingCode (p : Fin (n + 1) × Fin (n + 1)) : Fin ((n + 1) * (n + 1) + 1) :=
  (finProdFinEquiv p).castSucc

/-- The directed edge of a number. -/
def crossingPair : Fin ((n + 1) * (n + 1) + 1) → Fin (n + 1) × Fin (n + 1) :=
  Fin.lastCases (0, 0) finProdFinEquiv.symm

/-- The directed edge of the number of a directed edge. -/
@[simp]
theorem crossingPair_code (p : Fin (n + 1) × Fin (n + 1)) : crossingPair (crossingCode p) = p := by
  simp [crossingPair, crossingCode]

/-- Different directed edges have different numbers. -/
theorem injective_crossingCode : Injective (crossingCode (n := n)) :=
  LeftInverse.injective crossingPair_code

/-- Two numbers are of edges with a common start or a common end. -/
def SharesEnd (x z : Fin ((n + 1) * (n + 1) + 1)) : Prop :=
  (crossingPair x).1 = (crossingPair z).1 ∨ (crossingPair x).2 = (crossingPair z).2

variable {d : ℕ × List (List ℕ)}
  (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
  (y : Fin (tetraList d).length × Fin 10 → ℕ) (pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop)

open Classical in
/-- The numbers of the crossed edges of a tetrahedron, each directed to one side. -/
def tetraPairs (t : Fin (tetraList d).length) :
    Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1)) :=
  (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
    IsCrossed V y (V t p.1) (V t p.2) ∧ pos (V t p.1) (V t p.2)).image
      fun p => crossingCode (V t p.1, V t p.2)

/-- The list of the members. -/
def surfaceList : ℕ × List (List ℕ) :=
  ((d.1 + 1) * (d.1 + 1),
    (List.finRange (tetraList d).length).map fun t => (tetraPairs V y pos t).toList.map Fin.val)

open Classical in
/-- The triangles of a member at its least vertex. -/
def coneTriangles (t : Fin (tetraList d).length) :
    Finset (Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1))) :=
  ((tetraPairs V y pos t).powersetCard 3).filter fun τ =>
    ∀ o ∈ tetraPairs V y pos t, (∀ x ∈ tetraPairs V y pos t, o ≤ x) → o ∈ τ

/-- A triangle holds the vertex opposite to the least one, if there is one. -/
def IsFlatTriangle (t : Fin (tetraList d).length)
    (τ : Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1))) : Prop :=
  ∀ o ∈ tetraPairs V y pos t, (∀ x ∈ tetraPairs V y pos t, o ≤ x) →
    ∀ x ∈ tetraPairs V y pos t, ¬ SharesEnd o x → x ∈ τ

variable {V y pos} {t : Fin (tetraList d).length} {x z : Fin ((d.1 + 1) * (d.1 + 1) + 1)}

/-- The vertices in a tetrahedron. -/
theorem mem_tetraPairs : x ∈ tetraPairs V y pos t ↔
    (IsCrossed V y (crossingPair x).1 (crossingPair x).2 ∧
      pos (crossingPair x).1 (crossingPair x).2) ∧
      crossingCode (crossingPair x) = x ∧
      (crossingPair x).1 ∈ range (V t) ∧ (crossingPair x).2 ∈ range (V t) := by
  simp only [tetraPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Set.mem_range]
  constructor
  · rintro ⟨a, b, h, rfl⟩
    simp [h]
  · rintro ⟨h, hx, ⟨a, ha⟩, b, hb⟩
    exact ⟨a, b, by rw [ha, hb]; exact h, by rw [ha, hb]; exact hx⟩

/-- Three numbers in one member. -/
theorem listFace_surfaceList_iff {w : Fin ((d.1 + 1) * (d.1 + 1) + 1)} :
    listFace (surfaceList V y pos) x z w ↔
      ∃ t, x ∈ tetraPairs V y pos t ∧ z ∈ tetraPairs V y pos t ∧ w ∈ tetraPairs V y pos t := by
  simp only [listFace, surfaceList, List.mem_map, List.mem_finRange, true_and, Finset.mem_toList,
    exists_exists_eq_and]
  exact exists_congr fun t => by simp [Fin.val_inj]

/-- The triangles are at most four in a tetrahedron. -/
theorem mem_coneTriangles {τ : Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1))} :
    τ ∈ coneTriangles V y pos t ↔ τ ⊆ tetraPairs V y pos t ∧ τ.card = 3 ∧
      ∀ o ∈ tetraPairs V y pos t, (∀ x ∈ tetraPairs V y pos t, o ≤ x) → o ∈ τ := by
  simp [coneTriangles, Finset.mem_powersetCard, and_assoc]

namespace IsTargetCut

variable {s j : ℕ} (hy : IsTargetCut s j d V y) (hd : IsTetrahedronList d)
  (hanti : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
  (hslide : ∀ p q, IsSlide (listFace d) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
include hy hd hanti hslide

/-- **The vertices in a tetrahedron** go from one side of its disc to the other. -/
theorem exists_tetraPairs_eq (ht : (tetraPairs V y pos t).Nonempty) :
    ∃ (k : Fin 7) (A : Finset (Fin 4)), y (t, k.castLE (by norm_num)) ≠ 0 ∧
      A.Nonempty ∧ Aᶜ.Nonempty ∧ (A = separatedCorners k ∨ A = (separatedCorners k)ᶜ) ∧
      ∃ φ : Fin 4 × Fin 4 ↪ Fin ((d.1 + 1) * (d.1 + 1) + 1),
        (∀ p, φ p = crossingCode (V t p.1, V t p.2)) ∧
        tetraPairs V y pos t = (A ×ˢ Aᶜ).map φ := by
  classical
  obtain ⟨x, hx⟩ := ht
  obtain ⟨⟨hX, -⟩, -, ⟨a₀, ha₀⟩, b₀, hb₀⟩ := mem_tetraPairs.1 hx
  rw [← ha₀, ← hb₀] at hX
  obtain ⟨k, hk, -⟩ := hy.isCrossed_iff.1 hX
  have hX' := fun a b : Fin 4 => hy.isCrossed_disc_iff hk (a := a) (b := b)
  have hF : ∀ a b c : Fin 4, listFace d (V t a) (V t b) (V t c) := fun a b c =>
    (listFace_iff_exists hd hy.label).2 ⟨t, ⟨a, rfl⟩, ⟨b, rfl⟩, c, rfl⟩
  have hconst : ∀ {a b a' b'}, a ∈ separatedCorners k → b ∉ separatedCorners k →
      a' ∈ separatedCorners k → b' ∉ separatedCorners k →
      (pos (V t a) (V t b) ↔ pos (V t a') (V t b')) := fun {a b a' b'} ha hb ha' hb' =>
    (hslide (V t a, V t b) (V t a, V t b')
      ⟨(hX' a b).2 (by tauto), (hX' a b').2 (by tauto), .inl ⟨rfl, hF _ _ _⟩⟩).trans
      (hslide (V t a, V t b') (V t a', V t b')
        ⟨(hX' a b').2 (by tauto), (hX' a' b').2 (by tauto), .inr ⟨rfl, hF _ _ _⟩⟩)
  obtain ⟨a₁, ha₁⟩ := (by decide : ∀ k : Fin 7, (separatedCorners k).Nonempty) k
  obtain ⟨b₁, hb₁⟩ := (by decide : ∀ k : Fin 7, (separatedCorners k)ᶜ.Nonempty) k
  rw [Finset.mem_compl] at hb₁
  set A := if pos (V t a₁) (V t b₁) then separatedCorners k else (separatedCorners k)ᶜ with hA
  refine ⟨k, A, hk, ?_, ?_, ?_, ⟨fun p => crossingCode (V t p.1, V t p.2), fun p q e => by
    have := injective_crossingCode e
    exact Prod.ext (hy.numbers.label_injective t (congrArg Prod.fst this))
      (hy.numbers.label_injective t (congrArg Prod.snd this))⟩, fun p => rfl, ?_⟩
  · rw [hA]
    split_ifs
    exacts [⟨a₁, ha₁⟩, ⟨b₁, by simpa using hb₁⟩]
  · rw [hA]
    split_ifs
    exacts [⟨b₁, by simpa using hb₁⟩, ⟨a₁, by simpa using ha₁⟩]
  · rw [hA]
    split_ifs
    exacts [.inl rfl, .inr rfl]
  · rw [Finset.map_eq_image, tetraPairs]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_compl,
      hX' a b, hA]
    by_cases ha : a ∈ separatedCorners k <;> by_cases hb : b ∈ separatedCorners k
    · split_ifs <;> simp [ha, hb]
    · have := hconst ha hb ha₁ hb₁
      split_ifs <;> simp only [ha, hb, Finset.mem_compl] <;> tauto
    · have := hconst hb ha ha₁ hb₁
      have := hanti _ _ ((hX' b a).2 (by tauto))
      split_ifs <;> simp only [ha, hb, Finset.mem_compl] <;> tauto
    · split_ifs <;> simp [ha, hb]

/-- A member has three or four vertices. -/
theorem card_tetraPairs (ht : (tetraPairs V y pos t).Nonempty) :
    3 ≤ (tetraPairs V y pos t).card ∧ (tetraPairs V y pos t).card ≤ 4 := by
  obtain ⟨k, A, -, h, h', -, φ, -, e⟩ := hy.exists_tetraPairs_eq hd hanti hslide ht
  rw [e, Finset.card_map]
  exact (by decide +kernel : ∀ A : Finset (Fin 4), A.Nonempty → Aᶜ.Nonempty →
    3 ≤ (A ×ˢ Aᶜ).card ∧ (A ×ˢ Aᶜ).card ≤ 4) A h h'

/-- Two vertices of a member and its least one are in one of its triangles. -/
theorem exists_coneTriangle (hx : x ∈ tetraPairs V y pos t) (hz : z ∈ tetraPairs V y pos t) :
    ∃ τ ∈ coneTriangles V y pos t, x ∈ τ ∧ z ∈ τ ∧
      (tetraPairs V y pos t).min' ⟨x, hx⟩ ∈ τ := by
  classical
  set o := (tetraPairs V y pos t).min' ⟨x, hx⟩
  obtain ⟨τ, hsub, hτ, hcard⟩ := Finset.exists_subsuperset_card_eq
    (s := {o, x, z}) (t := tetraPairs V y pos t) (n := 3)
    (Finset.insert_subset (Finset.min'_mem _ _)
      (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hz))) Finset.card_le_three
    (hy.card_tetraPairs hd hanti hslide ⟨x, hx⟩).1
  refine ⟨τ, mem_coneTriangles.2 ⟨hτ, hcard, fun o' ho' hmin => ?_⟩, hsub (by simp),
    hsub (by simp), hsub (by simp)⟩
  obtain rfl : o' = o := le_antisymm (hmin _ (Finset.min'_mem _ _)) (Finset.min'_le _ _ ho')
  exact hsub (by simp)

open Classical in
/-- **One flat triangle on each side of a disc.** -/
theorem card_flat_at_edge (hx : x ∈ tetraPairs V y pos t) (hz : z ∈ tetraPairs V y pos t)
    (hne : x ≠ z) (hshare : SharesEnd x z) :
    ((coneTriangles V y pos t).filter fun τ =>
      IsFlatTriangle V y pos t τ ∧ x ∈ τ ∧ z ∈ τ).card = 1 := by
  obtain ⟨k, A, -, -, -, -, φ, hφ, e⟩ := hy.exists_tetraPairs_eq hd hanti hslide ⟨x, hx⟩
  have hmin : ∀ o ∈ tetraPairs V y pos t,
      (∀ v ∈ tetraPairs V y pos t, o ≤ v) ↔ o = (tetraPairs V y pos t).min' ⟨x, hx⟩ :=
    fun o ho => ⟨fun h => le_antisymm (h _ (Finset.min'_mem _ _)) (Finset.min'_le _ _ ho),
      fun h v hv => h ▸ Finset.min'_le _ _ hv⟩
  have hshare' : ∀ p q, SharesEnd (φ p) (φ q) ↔ p.1 = q.1 ∨ p.2 = q.2 := fun p q => by
    simp [SharesEnd, hφ, (hy.numbers.label_injective t).eq_iff]
  obtain ⟨o, ho, hoe⟩ : ∃ o ∈ A ×ˢ Aᶜ, φ o = (tetraPairs V y pos t).min' ⟨x, hx⟩ :=
    Finset.mem_map.1 (e ▸ Finset.min'_mem _ _)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (e ▸ hx)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (e ▸ hz)
  refine Eq.trans ?_ ((by decide +kernel : ∀ A : Finset (Fin 4), ∀ o ∈ A ×ˢ Aᶜ, ∀ p ∈ A ×ˢ Aᶜ,
    ∀ q ∈ A ×ˢ Aᶜ,
    p ≠ q → (p.1 = q.1 ∨ p.2 = q.2) →
    (((A ×ˢ Aᶜ).powersetCard 3).filter fun τ => (o ∈ τ ∧ p ∈ τ ∧ q ∈ τ) ∧
      ∀ v ∈ A ×ˢ Aᶜ, o.1 ≠ v.1 → o.2 ≠ v.2 → v ∈ τ).card = 1) A o ho p hp q hq
      (fun h => hne (h ▸ rfl)) ((hshare' p q).1 hshare))
  rw [← Finset.card_map (Finset.mapEmbedding φ).toEmbedding]
  congr 1
  ext τ
  simp only [coneTriangles, IsFlatTriangle, Finset.mem_filter, Finset.mem_map, e,
    Finset.powersetCard_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  constructor
  · rintro ⟨⟨⟨τ₀, hτ₀, rfl⟩, hcone⟩, hflat, hpτ, hqτ⟩
    have homem : φ o ∈ tetraPairs V y pos t := hoe ▸ Finset.min'_mem _ _
    have hoτ := hcone (φ o) ⟨o, ho, rfl⟩ fun v hv => (hmin _ homem).2 hoe v
      (e ▸ Finset.mem_map.2 hv)
    rw [Finset.mem_map'] at hpτ hqτ hoτ
    refine ⟨τ₀, ⟨hτ₀, ⟨hoτ, hpτ, hqτ⟩, fun v hv h1 h2 => ?_⟩, rfl⟩
    have := hflat (φ o) ⟨o, ho, rfl⟩ (fun v hv => (hmin _ homem).2 hoe v
      (e ▸ Finset.mem_map.2 hv)) (φ v) ⟨v, hv, rfl⟩ (by rw [hshare']; tauto)
    rwa [Finset.mem_map'] at this
  · rintro ⟨τ₀, ⟨hτ₀, ⟨hoτ, hpτ, hqτ⟩, hflat⟩, rfl⟩
    have hleast : ∀ o' ∈ A ×ˢ Aᶜ, (∀ v, (∃ a ∈ A ×ˢ Aᶜ, φ a = v) → φ o' ≤ v) → o' = o := by
      intro o' ho' h
      refine φ.injective ((?_ : φ o' = _).trans hoe.symm)
      exact (hmin _ (e ▸ Finset.mem_map_of_mem φ ho')).1 fun v hv =>
        h v (Finset.mem_map.1 (e ▸ hv))
    refine ⟨⟨⟨τ₀, hτ₀, rfl⟩, ?_⟩, ?_, Finset.mem_map_of_mem φ hpτ,
      Finset.mem_map_of_mem φ hqτ⟩
    · rintro _ ⟨o', ho', rfl⟩ h
      rw [hleast o' ho' h]
      exact Finset.mem_map_of_mem φ hoτ
    · rintro _ ⟨o', ho', rfl⟩ h _ ⟨v, hv, rfl⟩ hns
      rw [hleast o' ho' h, hshare'] at hns
      exact Finset.mem_map_of_mem φ
        (hflat v hv (fun h' => hns (.inl h')) fun h' => hns (.inr h'))

/-- **The edge opposite the least vertex in a triangle that is not flat** crosses the disc. -/
theorem not_sharesEnd_of_not_flat {τ : Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1))}
    (hτ : τ ∈ coneTriangles V y pos t) (hflat : ¬ IsFlatTriangle V y pos t τ)
    {o : Fin ((d.1 + 1) * (d.1 + 1) + 1)} (ho : o ∈ tetraPairs V y pos t)
    (hmin : ∀ v ∈ tetraPairs V y pos t, o ≤ v) (hx : x ∈ τ.erase o) (hz : z ∈ τ.erase o)
    (hne : x ≠ z) : ¬ SharesEnd x z := by
  classical
  intro hshare
  obtain ⟨k, A, -, -, -, -, φ, hφ, e⟩ := hy.exists_tetraPairs_eq hd hanti hslide ⟨o, ho⟩
  have hshare' : ∀ p q, SharesEnd (φ p) (φ q) ↔ p.1 = q.1 ∨ p.2 = q.2 := fun p q => by
    simp [SharesEnd, hφ, (hy.numbers.label_injective t).eq_iff]
  obtain ⟨hsub, hcard, hcone⟩ := mem_coneTriangles.1 hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ : ∃ τ₀ ⊆ A ×ˢ Aᶜ, τ₀.map φ = τ :=
    (Finset.subset_map_iff.1 (e ▸ hsub)).imp fun _ h => ⟨h.1, h.2.symm⟩
  rw [Finset.card_map] at hcard
  obtain ⟨o', ho', rfl⟩ := Finset.mem_map.1 (e ▸ ho)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (Finset.mem_of_mem_erase hx)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (Finset.mem_of_mem_erase hz)
  have hopp := (by decide +kernel : ∀ A : Finset (Fin 4), ∀ o ∈ A ×ˢ Aᶜ,
    ∀ τ ∈ (A ×ˢ Aᶜ).powersetCard 3, o ∈ τ → ∀ p ∈ τ.erase o, ∀ q ∈ τ.erase o, p ≠ q →
      (p.1 = q.1 ∨ p.2 = q.2) → ((A ×ˢ Aᶜ).filter fun v => o.1 ≠ v.1 ∧ o.2 ≠ v.2) ⊆ τ)
    A o' ho' τ₀ (Finset.mem_powersetCard.2 ⟨hτ₀, hcard⟩)
    (by simpa using hcone (φ o') ho hmin)
    p (Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hx).1 (h ▸ rfl), hp⟩)
    q (Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hz).1 (h ▸ rfl), hq⟩)
    (fun h => hne (h ▸ rfl)) ((hshare' p q).1 hshare)
  refine hflat fun o'' ho'' hmin'' v hv hns => ?_
  obtain rfl : o'' = φ o' := le_antisymm (hmin'' _ ho) (hmin _ ho'')
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 (e ▸ hv)
  rw [hshare'] at hns
  exact Finset.mem_map_of_mem φ (hopp (Finset.mem_filter.2 ⟨hv', by tauto⟩))

/-- Vertices without a common end lie in one tetrahedron only. -/
theorem eq_of_not_sharesEnd {u : Fin (tetraList d).length}
    (hxt : x ∈ tetraPairs V y pos t) (hzt : z ∈ tetraPairs V y pos t)
    (hxu : x ∈ tetraPairs V y pos u) (hzu : z ∈ tetraPairs V y pos u)
    (hns : ¬ SharesEnd x z) : t = u := by
  classical
  obtain ⟨k, A, -, -, -, -, φ, hφ, e⟩ := hy.exists_tetraPairs_eq hd hanti hslide ⟨x, hxt⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (e ▸ hxt)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (e ▸ hzt)
  rw [Finset.mem_product, Finset.mem_compl] at hp hq
  obtain ⟨-, -, h1, h2⟩ := mem_tetraPairs.1 hxu
  obtain ⟨-, -, h3, h4⟩ := mem_tetraPairs.1 hzu
  simp only [SharesEnd, hφ, crossingPair_code, (hy.numbers.label_injective t).eq_iff]
    at hns h1 h2 h3 h4
  have hall : ∀ b : Fin 4, b = p.1 ∨ b = p.2 ∨ b = q.1 ∨ b = q.2 := fun b => by
    refine (by decide : ∀ a a' c c' b : Fin 4, a ≠ a' → a ≠ c → a ≠ c' → a' ≠ c → a' ≠ c' →
      c ≠ c' → b = a ∨ b = a' ∨ b = c ∨ b = c') _ _ _ _ b ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro h <;> grind
  refine hy.numbers.eq_of_range_eq t u (Set.eq_of_subset_of_ncard_le ?_ ?_)
  · rintro _ ⟨b, rfl⟩
    rcases hall b with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]
  · rw [Set.ncard_range_of_injective (hy.numbers.label_injective t),
      Set.ncard_range_of_injective (hy.numbers.label_injective u)]

/-- **The vertices at a face with a crossed edge**: two with a common end. -/
theorem exists_pairs_at_face {a b c : Fin (d.1 + 1)} (hF : listFace d a b c)
    (hac : a ≠ c) (hbc : b ≠ c) (hX : IsCrossed V y a b) :
    ∃ x z : Fin ((d.1 + 1) * (d.1 + 1) + 1), x ≠ z ∧ SharesEnd x z ∧
      ∀ u, (a ∈ range (V u) ∧ b ∈ range (V u) ∧ c ∈ range (V u)) ↔
        x ∈ tetraPairs V y pos u ∧ z ∈ tetraPairs V y pos u := by
  classical
  have hM := hy.isMarking hd
  obtain ⟨p, q, hpq, hne, hlab⟩ : ∃ p q, IsSlide (listFace d) (IsCrossed V y) p q ∧ p ≠ q ∧
      ∀ u : Fin (tetraList d).length, (a ∈ range (V u) ∧ b ∈ range (V u) ∧ c ∈ range (V u)) ↔
        (p.1 ∈ range (V u) ∧ p.2 ∈ range (V u)) ∧ q.1 ∈ range (V u) ∧ q.2 ∈ range (V u) := by
    by_cases hXac : IsCrossed V y a c
    · exact ⟨(a, b), (a, c), ⟨hX, hXac, .inl ⟨rfl, hF⟩⟩, fun h => hbc (congrArg Prod.snd h),
        fun u => by simp only; tauto⟩
    · have hXbc : IsCrossed V y b c := by
        by_contra h
        exact hXac ((hM.even hF).2 ⟨fun _ => h, fun _ => hX⟩)
      exact ⟨(a, b), (c, b), ⟨hX, hM.symm hXbc, .inr ⟨rfl, hM.rot hF⟩⟩,
        fun h => hac (congrArg Prod.fst h), fun u => by simp only; tauto⟩
  have key : ∀ p q : Fin (d.1 + 1) × Fin (d.1 + 1), IsSlide (listFace d) (IsCrossed V y) p q →
      p ≠ q → pos p.1 p.2 → crossingCode p ≠ crossingCode q ∧
        SharesEnd (crossingCode p) (crossingCode q) ∧ ∀ u,
          ((p.1 ∈ range (V u) ∧ p.2 ∈ range (V u)) ∧ q.1 ∈ range (V u) ∧ q.2 ∈ range (V u)) ↔
            crossingCode p ∈ tetraPairs V y pos u ∧ crossingCode q ∈ tetraPairs V y pos u := by
    intro p q hpq hne hp
    refine ⟨injective_crossingCode.ne hne, ?_, fun u => ?_⟩
    · simpa [SharesEnd] using hpq.2.2.imp And.left And.left
    · simp only [mem_tetraPairs, crossingPair_code]
      have := (hslide p q hpq).1 hp
      have := hpq.1
      have := hpq.2.1
      tauto
  by_cases hp : pos p.1 p.2
  · obtain ⟨h1, h2, h3⟩ := key p q hpq hne hp
    exact ⟨_, _, h1, h2, fun u => (hlab u).trans (h3 u)⟩
  · obtain ⟨h1, h2, h3⟩ := key p.swap q.swap (hM.slide_swap hpq)
      (fun h => hne (Prod.swap_injective h)) ((hanti _ _ hpq.1).2 hp)
    refine ⟨_, _, h1, h2, fun u => (hlab u).trans (Iff.trans ?_ (h3 u))⟩
    simp only [Prod.fst_swap, Prod.snd_swap]
    tauto

end IsTargetCut

end LowDimensionalTopology.Tower

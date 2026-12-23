/-
The combinatorics of a triangulated three-dimensional bordism.
-/
import Canon.DefectTQFT.Proofs.PL.BordismFilling
import Canon.DefectTQFT.Proofs.PL.EndSigns
import Canon.DefectTQFT.Proofs.PL.FullBordism
import Canon.Lemmas.DefectTQFT.Orbifold.Capped
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces

/-!
# The combinatorics of a triangulated bordism of dimension three

The facts about a triangulated bordism between surfaces on which the comparison of state sums
rests.  All of them are read off from the spheres that are the links in the complex capped at the
two ends and from the boundary of the signs.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main results

* `DefectTQFT.BordismTriangulation.exists_pair_of_notMem_endFaces`,
  `DefectTQFT.BordismTriangulation.existsUnique_of_inVertex`,
  `DefectTQFT.BordismTriangulation.existsUnique_of_outVertex`: the tetrahedra at a triangle;
* `DefectTQFT.BordismTriangulation.reflTransGen_star_edge`: the star of an edge is connected;
* `DefectTQFT.BordismTriangulation.sum_weight_star`: the weighted Euler sum at a vertex.
-/

open Finset Pachner
open Canon.Stellar (baseFaces push)

noncomputable section

namespace DefectTQFT.BordismTriangulation

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- The faces numbered in `ℕ`, with the cone at `none` on those of the ends. -/
def cappedFaces : Set (Finset (Option ℕ)) :=
  capped (rename Fin.valEmbedding (insert ∅ t.endFaces))
    (rename Fin.valEmbedding (baseFaces t.toTriangulation.complex))

/-- A set of vertices in the capped complex. -/
def capSimplex {n : ℕ} (s : Finset (Fin n)) : Finset (Option ℕ) :=
  (s.image Fin.valEmbedding).image some

/-- The capped complex is finite. -/
theorem isFiniteComplex_cappedFaces : IsFiniteComplex t.cappedFaces :=
  isFiniteComplex_capped (t.isFilling Fin.valEmbedding).isFiniteComplex fun _ _ hs hts =>
    (t.isFilling Fin.valEmbedding).isFiniteComplex_bound.mem_of_subset hs hts

/-- A set of vertices has as many members in the capped complex. -/
theorem card_capSimplex {n : ℕ} (s : Finset (Fin n)) : (capSimplex s).card = s.card := by
  rw [capSimplex, card_image_of_injective _ (Option.some_injective ℕ),
    card_image_of_injective _ Fin.valEmbedding.injective]

/-- The apex is no vertex of the complex. -/
theorem none_notMem_capSimplex {n : ℕ} (s : Finset (Fin n)) : none ∉ capSimplex s := by
  simp [capSimplex]

/-- Sets of vertices are determined in the capped complex. -/
theorem capSimplex_injective (n : ℕ) : Function.Injective (capSimplex (n := n)) :=
  (image_injective (Option.some_injective ℕ)).comp (image_injective Fin.valEmbedding.injective)

/-- A simplex with the apex is determined by its base. -/
theorem insert_none_capSimplex_injective (n : ℕ) :
    Function.Injective fun s : Finset (Fin n) => insert none (capSimplex s) := fun s u h =>
  capSimplex_injective n (by
    have := congrArg (·.erase none) h
    simpa only [erase_insert (none_notMem_capSimplex _)] using this)

/-- Unions in the capped complex. -/
theorem capSimplex_union {n : ℕ} (s u : Finset (Fin n)) :
    capSimplex (s ∪ u) = capSimplex s ∪ capSimplex u := by
  simp [capSimplex, image_union]

/-- Disjointness in the capped complex. -/
theorem disjoint_capSimplex {n : ℕ} {s u : Finset (Fin n)} :
    Disjoint (capSimplex s) (capSimplex u) ↔ Disjoint s u :=
  (disjoint_image (Option.some_injective ℕ)).trans (disjoint_image Fin.valEmbedding.injective)

/-- The simplices of the capped complex off the apex. -/
theorem capSimplex_mem {s : Finset (Fin t.toTriangulation.numVertices)} :
    capSimplex s ∈ t.cappedFaces ↔ s = ∅ ∨ s ∈ t.toTriangulation.faces := by
  rw [cappedFaces, mem_capped, capSimplex, eraseNone_image_some, rename,
    (image_injective Fin.valEmbedding.injective).mem_set_image]
  exact and_iff_left fun h => absurd h (none_notMem_capSimplex s)

/-- The simplices of the capped complex at the apex. -/
theorem insert_none_capSimplex_mem {s : Finset (Fin t.toTriangulation.numVertices)} :
    insert none (capSimplex s) ∈ t.cappedFaces ↔ s = ∅ ∨ s ∈ t.endFaces := by
  rw [cappedFaces, capSimplex,
    insert_none_mem_capped (t.isFilling Fin.valEmbedding).bound_subset, rename,
    (image_injective Fin.valEmbedding.injective).mem_set_image]
  exact Set.mem_insert_iff

/-- The simplices of the capped complex are of these two kinds. -/
theorem exists_capSimplex_of_mem {x : Finset (Option ℕ)} (hx : x ∈ t.cappedFaces) :
    ∃ s, x = capSimplex (n := t.toTriangulation.numVertices) s ∨
      x = insert none (capSimplex s) := by
  obtain ⟨⟨s, -, hs⟩, -⟩ := hx
  refine ⟨s, ?_⟩
  replace hs : s.image Fin.valEmbedding = eraseNone x := hs
  rw [capSimplex, hs, image_some_eraseNone]
  by_cases h : none ∈ x
  · exact Or.inr (insert_erase h).symm
  · exact Or.inl (erase_eq_of_notMem h).symm

/-- The ends consist of faces. -/
theorem mem_faces_of_mem_endFaces {s} (hs : s ∈ t.endFaces) : s ∈ t.toTriangulation.faces := by
  rcases hs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  exacts [t.inVertex_mem r hr, t.outVertex_mem r hr]

/-- Simplices have at most four vertices. -/
theorem card_le_four {s} (hs : s ∈ t.toTriangulation.faces) : s.card ≤ 4 := by
  have h := (t.isFilling Fin.valEmbedding).card_le _ ⟨s, Or.inr hs, rfl⟩
  rwa [card_image_of_injective _ Fin.valEmbedding.injective] at h

/-- Simplices of the ends have at most three vertices. -/
theorem card_le_three_of_mem_endFaces {s} (hs : s ∈ t.endFaces) : s.card ≤ 3 := by
  have h := ((t.isFilling Fin.valEmbedding).isSphere_link_bound _ ⟨s, Or.inr hs, rfl⟩
    ((t.toTriangulation.nonempty_of_mem s (t.mem_faces_of_mem_endFaces hs)).image _)).1
  rwa [card_image_of_injective _ Fin.valEmbedding.injective] at h

/-- The links in the capped complex are spheres. -/
theorem isSphere_link_capSimplex {s} (hs : s ∈ t.toTriangulation.faces) :
    IsSphere (4 - s.card) (Pachner.link t.cappedFaces (capSimplex s)) := by
  have h := (t.isFilling Fin.valEmbedding).sphereLinks_capped.isSphere_link
    t.isFiniteComplex_cappedFaces (by omega)
    (((t.toTriangulation.nonempty_of_mem s hs).image Fin.valEmbedding).image some)
    (none_notMem_capSimplex s) ((t.capSimplex_mem).2 (Or.inr hs))
  change _ ∧ IsSphere (2 + 1 + 1 - (capSimplex s).card) _ at h
  rw [card_capSimplex] at h
  exact h.2

variable {s u : Finset (Fin t.toTriangulation.numVertices)}

/-- A link off the apex. -/
theorem capSimplex_mem_link (hs : s.Nonempty) :
    capSimplex u ∈ Pachner.link t.cappedFaces (capSimplex s) ↔
      Disjoint s u ∧ s ∪ u ∈ t.toTriangulation.faces := by
  rw [mem_link, disjoint_capSimplex, ← capSimplex_union, capSimplex_mem]
  exact and_congr_right fun _ => or_iff_right (hs.mono subset_union_left).ne_empty

/-- A link at the apex. -/
theorem insert_none_mem_link (hs : s.Nonempty) :
    insert none (capSimplex u) ∈ Pachner.link t.cappedFaces (capSimplex s) ↔
      Disjoint s u ∧ s ∪ u ∈ t.endFaces := by
  rw [mem_link, disjoint_insert_right, disjoint_capSimplex, union_insert, ← capSimplex_union,
    insert_none_capSimplex_mem]
  exact ⟨fun h => ⟨h.1.2, h.2.resolve_left (hs.mono subset_union_left).ne_empty⟩,
    fun h => ⟨⟨none_notMem_capSimplex s, h.1⟩, Or.inr h.2⟩⟩

/-- The simplices of a link are of these two kinds. -/
theorem exists_capSimplex_of_mem_link {x : Finset (Option ℕ)}
    (hx : x ∈ Pachner.link t.cappedFaces (capSimplex s)) :
    ∃ u, x = capSimplex (n := t.toTriangulation.numVertices) u ∨
      x = insert none (capSimplex u) :=
  t.exists_capSimplex_of_mem (t.isFiniteComplex_cappedFaces.mem_of_subset hx.2 subset_union_right)

/-- The two sides of a triangle: vertices spanning a tetrahedron with it, or the apex if it is
at an end. -/
theorem exists_sides (T : t.toTriangulation.Simplex 2) :
    ∃ x y : Option ℕ, x ≠ y ∧
      (∀ v : Fin t.toTriangulation.numVertices,
        (v ∉ T.1 ∧ insert v T.1 ∈ t.toTriangulation.faces) ↔
          some (v : ℕ) = x ∨ some (v : ℕ) = y) ∧
      (T.1 ∈ t.endFaces ↔ none = x ∨ none = y) ∧
      (∀ a, some a = x ∨ some a = y → a < t.toTriangulation.numVertices) := by
  have hne : T.1.Nonempty := t.toTriangulation.nonempty_of_mem _ T.2.1
  have h := t.isSphere_link_capSimplex T.2.1
  rw [T.2.2] at h
  obtain ⟨x, y, hxy, hiff⟩ := h.exists_pair
  have e : ∀ v : Fin t.toTriangulation.numVertices,
      ({some (v : ℕ)} : Finset (Option ℕ)) = capSimplex {v} := fun v => by simp [capSimplex]
  have e₀ : ({none} : Finset (Option ℕ)) =
      insert none (capSimplex (∅ : Finset (Fin t.toTriangulation.numVertices))) := by
    simp [capSimplex]
  refine ⟨x, y, hxy, fun v => ?_, ?_, fun a ha => ?_⟩
  · rw [← hiff, e, t.capSimplex_mem_link hne, disjoint_singleton_right, union_comm, ← insert_eq]
  · rw [← hiff, e₀, t.insert_none_mem_link hne, union_empty]
    exact iff_and_self.2 fun _ => disjoint_empty_right _
  · obtain ⟨u, hu | hu⟩ := t.exists_capSimplex_of_mem_link ((hiff _).2 ha)
    · have := hu ▸ mem_singleton_self (some a)
      simp only [capSimplex, mem_image, Option.some_inj] at this
      obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := this
      exact i.isLt
    · exact absurd (hu.symm ▸ mem_insert_self none _ : none ∈ ({some a} : Finset (Option ℕ)))
        (by simp)

/-- A triangle at an end has a tetrahedron at it, and only one. -/
theorem exists_end_side (T : t.toTriangulation.Simplex 2) (hT : T.1 ∈ t.endFaces) :
    ∃ v, (v ∉ T.1 ∧ insert v T.1 ∈ t.toTriangulation.faces) ∧
      ∀ w, w ∉ T.1 → insert w T.1 ∈ t.toTriangulation.faces → w = v := by
  obtain ⟨x, y, hxy, hv, hend, hlt⟩ := t.exists_sides T
  wlog hx : none = x generalizing x y
  · exact this y x hxy.symm (fun v => (hv v).trans or_comm) (hend.trans or_comm)
      (fun a ha => hlt a ha.symm) ((hend.1 hT).resolve_left hx)
  subst hx
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hxy.symm
  refine ⟨⟨a, hlt a (Or.inr rfl)⟩, (hv _).2 (Or.inr rfl), fun w h1 h2 => Fin.ext ?_⟩
  simpa using (hv w).1 ⟨h1, h2⟩

/-- A triangle inside has exactly two tetrahedra at it. -/
theorem exists_inner_sides (T : t.toTriangulation.Simplex 2) (hT : T.1 ∉ t.endFaces) :
    ∃ v v', v ≠ v' ∧ (v ∉ T.1 ∧ insert v T.1 ∈ t.toTriangulation.faces) ∧
      (v' ∉ T.1 ∧ insert v' T.1 ∈ t.toTriangulation.faces) ∧
      ∀ w, w ∉ T.1 → insert w T.1 ∈ t.toTriangulation.faces → w = v ∨ w = v' := by
  obtain ⟨x, y, hxy, hv, hend, hlt⟩ := t.exists_sides T
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 fun h : x = none => hT (hend.2 (Or.inl h.symm))
  obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 fun h : y = none => hT (hend.2 (Or.inr h.symm))
  refine ⟨⟨a, hlt a (Or.inl rfl)⟩, ⟨b, hlt b (Or.inr rfl)⟩,
    fun h => hxy (congrArg some (Fin.ext_iff.1 h)), (hv _).2 (Or.inl rfl),
    (hv _).2 (Or.inr rfl), fun w h1 h2 => ?_⟩
  simpa [Fin.ext_iff] using (hv w).1 ⟨h1, h2⟩

/-- A tetrahedron at a triangle adds one vertex to it. -/
theorem exists_eq_insert {T : t.toTriangulation.Simplex 2} {σ : t.toTriangulation.Simplex 3}
    (h : T.1 ⊆ σ.1) : ∃ v ∉ T.1, σ.1 = insert v T.1 ∧ insert v T.1 ∈ t.toTriangulation.faces := by
  obtain ⟨v, hv⟩ := card_eq_one.1 (show (σ.1 \ T.1).card = 1 by
    rw [card_sdiff_of_subset h, σ.2.2, T.2.2])
  have hvs : v ∈ σ.1 \ T.1 := hv ▸ mem_singleton_self v
  have e : σ.1 = insert v T.1 := by
    rw [← union_sdiff_of_subset h, hv, union_comm, ← insert_eq]
  exact ⟨v, (mem_sdiff.1 hvs).2, e, e ▸ σ.2.1⟩

/-- Every simplex lies in a tetrahedron. -/
theorem exists_tetrahedron {s} (hs : s ∈ t.toTriangulation.faces) :
    ∃ σ : t.toTriangulation.Simplex 3, s ⊆ σ.1 := by
  have hne : s.Nonempty := t.toTriangulation.nonempty_of_mem s hs
  have h4 := t.card_le_four hs
  have hlink : ∅ ∈ Pachner.link t.cappedFaces (capSimplex s) :=
    ⟨disjoint_empty_right _, by rw [union_empty]; exact t.capSimplex_mem.2 (Or.inr hs)⟩
  obtain ⟨g, hg, -, hgc⟩ := (t.isSphere_link_capSimplex hs).exists_facet hlink
  obtain ⟨u, rfl | rfl⟩ := t.exists_capSimplex_of_mem_link hg
  · obtain ⟨hd, hu⟩ := (t.capSimplex_mem_link hne).1 hg
    rw [card_capSimplex] at hgc
    exact ⟨⟨s ∪ u, hu, by rw [card_union_of_disjoint hd]; omega⟩, subset_union_left⟩
  · obtain ⟨hd, hu⟩ := (t.insert_none_mem_link hne).1 hg
    rw [card_insert_of_notMem (none_notMem_capSimplex u), card_capSimplex] at hgc
    obtain ⟨v, ⟨hv, hvf⟩, -⟩ := t.exists_end_side
      ⟨s ∪ u, t.mem_faces_of_mem_endFaces hu, by rw [card_union_of_disjoint hd]; omega⟩ hu
    exact ⟨⟨_, hvf, by rw [card_insert_of_notMem hv, card_union_of_disjoint hd]; omega⟩,
      subset_union_left.trans (subset_insert _ _)⟩

/-- The ways in which a triangle is a face of a tetrahedron. -/
theorem face_eq_iff {T : t.toTriangulation.Simplex 2} {σ : t.toTriangulation.Simplex 3}
    {i : Fin 4} : σ.face i = T ↔ σ.1.erase (σ.vertex i) = T.1 :=
  Subtype.ext_iff

/-- The signs at a triangle with one tetrahedron. -/
theorem sum_sign_single {T : t.toTriangulation.Simplex 2} {σ : t.toTriangulation.Simplex 3}
    (h : ∀ ρ : t.toTriangulation.Simplex 3, T.1 ⊆ ρ.1 ↔ ρ = σ) {i : Fin 4}
    (hi : σ.1.erase (σ.vertex i) = T.1) :
    ∑ ρ : t.toTriangulation.Simplex 3, ∑ j : Fin 4,
        (if ρ.face j = T then (-1) ^ (j : ℕ) * ((t.sign ρ : ℤˣ) : ℤ) else 0) =
      ((t.sign σ * (-1) ^ (i : ℕ) : ℤˣ) : ℤ) := by
  rw [Fintype.sum_eq_single σ fun ρ hρ => sum_eq_zero fun j _ => if_neg fun e => hρ
    ((h ρ).1 ((t.face_eq_iff.1 e) ▸ erase_subset _ _))]
  rw [Fintype.sum_eq_single i fun j hj => if_neg fun e => hj ?_, if_pos (t.face_eq_iff.2 hi)]
  · push_cast
    ring
  · refine σ.vertex.injective ((erase_inj σ.1 ?_).1 ((t.face_eq_iff.1 e).trans hi.symm))
    exact orderEmbOfFin_mem _ _ _

/-- The signs at a triangle with two tetrahedra. -/
theorem sum_sign_pair {T : t.toTriangulation.Simplex 2} {σ σ' : t.toTriangulation.Simplex 3}
    (hne : σ ≠ σ') (h : ∀ ρ : t.toTriangulation.Simplex 3, T.1 ⊆ ρ.1 ↔ ρ = σ ∨ ρ = σ')
    {i i' : Fin 4} (hi : σ.1.erase (σ.vertex i) = T.1) (hi' : σ'.1.erase (σ'.vertex i') = T.1) :
    ∑ ρ : t.toTriangulation.Simplex 3, ∑ j : Fin 4,
        (if ρ.face j = T then (-1) ^ (j : ℕ) * ((t.sign ρ : ℤˣ) : ℤ) else 0) =
      ((t.sign σ * (-1) ^ (i : ℕ) : ℤˣ) : ℤ) + ((t.sign σ' * (-1) ^ (i' : ℕ) : ℤˣ) : ℤ) := by
  have single : ∀ (ρ : t.toTriangulation.Simplex 3) (j₀ : Fin 4),
      ρ.1.erase (ρ.vertex j₀) = T.1 →
      ∑ j : Fin 4, (if ρ.face j = T then (-1) ^ (j : ℕ) * ((t.sign ρ : ℤˣ) : ℤ) else 0) =
        ((t.sign ρ * (-1) ^ (j₀ : ℕ) : ℤˣ) : ℤ) := by
    intro ρ j₀ hj₀
    rw [Fintype.sum_eq_single j₀ fun j hj => if_neg fun e => hj ?_, if_pos (t.face_eq_iff.2 hj₀)]
    · push_cast
      ring
    · refine ρ.vertex.injective ((erase_inj ρ.1 ?_).1 ((t.face_eq_iff.1 e).trans hj₀.symm))
      exact orderEmbOfFin_mem _ _ _
  rw [Fintype.sum_eq_add σ σ' hne fun ρ hρ => sum_eq_zero fun j _ => if_neg fun e => ?_,
    single σ i hi, single σ' i' hi']
  rcases (h ρ).1 ((t.face_eq_iff.1 e) ▸ erase_subset _ _) with h' | h'
  exacts [hρ.1 h', hρ.2 h']

/-- A triangle inside lies in exactly two tetrahedra, which induce opposite signs. -/
theorem exists_pair_of_notMem_endFaces (T : t.toTriangulation.Simplex 2)
    (hT : T.1 ∉ t.endFaces) :
    ∃ σ σ' : t.toTriangulation.Simplex 3, σ ≠ σ' ∧ (∀ ρ : t.toTriangulation.Simplex 3,
      T.1 ⊆ ρ.1 ↔ ρ = σ ∨ ρ = σ') ∧
      ∀ i i' : Fin 4, σ.1.erase (σ.vertex i) = T.1 → σ'.1.erase (σ'.vertex i') = T.1 →
        t.sign σ * (-1) ^ (i : ℕ) = -(t.sign σ' * (-1) ^ (i' : ℕ)) := by
  obtain ⟨v, v', hne, ⟨hv, hvf⟩, ⟨hv', hvf'⟩, hall⟩ := t.exists_inner_sides T hT
  let σ : t.toTriangulation.Simplex 3 :=
    ⟨_, hvf, by rw [card_insert_of_notMem hv, T.2.2]⟩
  let σ' : t.toTriangulation.Simplex 3 :=
    ⟨_, hvf', by rw [card_insert_of_notMem hv', T.2.2]⟩
  have hσ : σ ≠ σ' := fun e => hne ((insert_inj hv).1 (congrArg Subtype.val e))
  have hmem : ∀ ρ : t.toTriangulation.Simplex 3, T.1 ⊆ ρ.1 ↔ ρ = σ ∨ ρ = σ' := by
    refine fun ρ => ⟨fun h => ?_, ?_⟩
    · obtain ⟨w, hw, e, hwf⟩ := t.exists_eq_insert h
      rcases hall w hw hwf with rfl | rfl
      exacts [Or.inl (Subtype.ext e), Or.inr (Subtype.ext e)]
    · rintro (rfl | rfl) <;> exact subset_insert _ _
  refine ⟨σ, σ', hσ, hmem, fun i i' hi hi' => ?_⟩
  have hnB : univ.image (Fin.valEmbedding ∘ T.vertex) ∉
      rename Fin.valEmbedding (insert ∅ t.endFaces) := by
    rw [← image_image, TriangulationB.Simplex.vertex, image_orderEmbOfFin_univ, rename,
      (image_injective Fin.valEmbedding.injective).mem_set_image, Set.mem_insert_iff, not_or]
    exact ⟨(t.toTriangulation.nonempty_of_mem _ T.2.1).ne_empty, hT⟩
  have h0 := (t.isOrientation Fin.valEmbedding).boundary _ hnB
  rw [show (Fin.valEmbedding ∘ T.vertex : Fin 3 → ℕ) =
      Fin.valEmbedding ∘ T.vertex ∘ (1 : Equiv.Perm (Fin 3)) from rfl,
    finsum_push_signedTuples_cons, t.sum_sign_pair hσ hmem hi hi', Equiv.Perm.sign_one,
    Units.val_one, one_mul] at h0
  refine Units.ext ?_
  rw [Units.val_neg]
  exact eq_neg_of_add_eq_zero_left h0

/-- The image of a triangle of an end under a map keeping the order. -/
theorem exists_endSimplex {Z : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation Z}
    {f : Fin τ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices} (hf : StrictMono f)
    (hmem : ∀ s ∈ τ.toTriangulation.faces, s.image f ∈ t.toTriangulation.faces)
    (r : τ.toTriangulation.Simplex 2) :
    ∃ T : t.toTriangulation.Simplex 2, T.1 = r.1.image f ∧
      (f ∘ r.vertex : Fin 3 → _) = T.vertex := by
  let T : t.toTriangulation.Simplex 2 :=
    ⟨r.1.image f, hmem _ r.2.1, by rw [card_image_of_injective _ hf.injective, r.2.2]⟩
  exact ⟨T, rfl, orderEmbOfFin_unique T.2.2
    (fun i => mem_image_of_mem f (orderEmbOfFin_mem _ _ i)) (hf.comp r.vertex.strictMono)⟩

/-- A triangle of the incoming end lies in one tetrahedron, which induces the opposite sign. -/
theorem existsUnique_of_inVertex (r : τ₁.toTriangulation.Simplex 2) :
    ∃ σ : t.toTriangulation.Simplex 3, (∀ ρ : t.toTriangulation.Simplex 3,
      r.1.image t.inVertex ⊆ ρ.1 ↔ ρ = σ) ∧
      ∀ i : Fin 4, σ.1.erase (σ.vertex i) = r.1.image t.inVertex →
        t.sign σ * (-1) ^ (i : ℕ) = -τ₁.sign r := by
  obtain ⟨T, hT, hv⟩ := t.exists_endSimplex t.strictMono_inVertex t.inVertex_mem r
  have hend : T.1 ∈ t.endFaces := hT ▸ Or.inl ⟨r.1, r.2.1, rfl⟩
  obtain ⟨v, ⟨hvn, hvf⟩, hall⟩ := t.exists_end_side T hend
  let σ : t.toTriangulation.Simplex 3 := ⟨_, hvf, by rw [card_insert_of_notMem hvn, T.2.2]⟩
  have hmem : ∀ ρ : t.toTriangulation.Simplex 3, T.1 ⊆ ρ.1 ↔ ρ = σ := by
    refine fun ρ => ⟨fun h => ?_, fun h => h ▸ subset_insert _ _⟩
    obtain ⟨w, hw, e, hwf⟩ := t.exists_eq_insert h
    obtain rfl := hall w hw hwf
    exact Subtype.ext e
  refine ⟨σ, hT ▸ hmem, fun i hi => Units.ext ?_⟩
  have h0 := t.finsum_push_inVertex Fin.valEmbedding r
  rw [hv, show (Fin.valEmbedding ∘ T.vertex : Fin 3 → ℕ) =
      Fin.valEmbedding ∘ T.vertex ∘ (1 : Equiv.Perm (Fin 3)) from rfl,
    finsum_push_signedTuples_cons, t.sum_sign_single hmem (hi.trans hT.symm),
    Equiv.Perm.sign_one, Units.val_one, one_mul] at h0
  rw [Units.val_neg]
  exact h0

/-- A triangle of the outgoing end lies in one tetrahedron, which induces its sign. -/
theorem existsUnique_of_outVertex (r : τ₂.toTriangulation.Simplex 2) :
    ∃ σ : t.toTriangulation.Simplex 3, (∀ ρ : t.toTriangulation.Simplex 3,
      r.1.image t.outVertex ⊆ ρ.1 ↔ ρ = σ) ∧
      ∀ i : Fin 4, σ.1.erase (σ.vertex i) = r.1.image t.outVertex →
        t.sign σ * (-1) ^ (i : ℕ) = τ₂.sign r := by
  obtain ⟨T, hT, hv⟩ := t.exists_endSimplex t.strictMono_outVertex t.outVertex_mem r
  have hend : T.1 ∈ t.endFaces := hT ▸ Or.inr ⟨r.1, r.2.1, rfl⟩
  obtain ⟨v, ⟨hvn, hvf⟩, hall⟩ := t.exists_end_side T hend
  let σ : t.toTriangulation.Simplex 3 := ⟨_, hvf, by rw [card_insert_of_notMem hvn, T.2.2]⟩
  have hmem : ∀ ρ : t.toTriangulation.Simplex 3, T.1 ⊆ ρ.1 ↔ ρ = σ := by
    refine fun ρ => ⟨fun h => ?_, fun h => h ▸ subset_insert _ _⟩
    obtain ⟨w, hw, e, hwf⟩ := t.exists_eq_insert h
    obtain rfl := hall w hw hwf
    exact Subtype.ext e
  refine ⟨σ, hT ▸ hmem, fun i hi => Units.ext ?_⟩
  have h0 := t.finsum_push_outVertex Fin.valEmbedding r
  rw [hv, show (Fin.valEmbedding ∘ T.vertex : Fin 3 → ℕ) =
      Fin.valEmbedding ∘ T.vertex ∘ (1 : Equiv.Perm (Fin 3)) from rfl,
    finsum_push_signedTuples_cons, t.sum_sign_single hmem (hi.trans hT.symm),
    Equiv.Perm.sign_one, Units.val_one, one_mul] at h0
  exact h0

/-- Two triangles at an edge are neighbours if they lie in one tetrahedron. -/
abbrev EdgeAdj (e : Finset (Fin t.toTriangulation.numVertices))
    (A B : t.toTriangulation.Simplex 2) : Prop :=
  e ⊆ A.1 ∧ e ⊆ B.1 ∧ ∃ σ : t.toTriangulation.Simplex 3, A.1 ⊆ σ.1 ∧ B.1 ⊆ σ.1

variable {e : Finset (Fin t.toTriangulation.numVertices)}

/-- A triangle at an edge adds one vertex to it. -/
theorem exists_triangle_eq_insert (hcard : e.card = 2) {A : t.toTriangulation.Simplex 2}
    (h : e ⊆ A.1) : ∃ v ∉ e, A.1 = insert v e := by
  obtain ⟨v, hv⟩ := card_eq_one.1 (show (A.1 \ e).card = 1 by
    rw [card_sdiff_of_subset h, A.2.2, hcard])
  refine ⟨v, (mem_sdiff.1 (hv ▸ mem_singleton_self v : v ∈ A.1 \ e)).2, ?_⟩
  rw [← union_sdiff_of_subset h, hv, union_comm, ← insert_eq]

/-- A tetrahedron at an edge has two triangles at the edge. -/
theorem card_triangles_in (hcard : e.card = 2) (σ : t.toTriangulation.Simplex 3) (h : e ⊆ σ.1) :
    (univ.filter fun A : t.toTriangulation.Simplex 2 => e ⊆ A.1 ∧ A.1 ⊆ σ.1).card = 2 := by
  refine (card_bij' (t := σ.1 \ e) (fun A hA => ?_) (fun a ha => ?_) (fun A hA => ?_)
    (fun a ha => ?_) (fun A hA => ?_) fun a ha => ?_).trans
      (by rw [card_sdiff_of_subset h, σ.2.2, hcard])
  · exact (t.exists_triangle_eq_insert hcard (mem_filter.1 hA).2.1).choose
  · exact ⟨insert a e, t.toTriangulation.down_closed _ σ.2.1 _
      (insert_subset (mem_sdiff.1 ha).1 h) (insert_nonempty _ _),
      by rw [card_insert_of_notMem (mem_sdiff.1 ha).2, hcard]⟩
  · obtain ⟨h₁, h₂⟩ := (t.exists_triangle_eq_insert hcard (mem_filter.1 hA).2.1).choose_spec
    exact mem_sdiff.2 ⟨(mem_filter.1 hA).2.2 (h₂.symm.subset (mem_insert_self _ _)), h₁⟩
  · exact mem_filter.2 ⟨mem_univ _, subset_insert _ _, insert_subset (mem_sdiff.1 ha).1 h⟩
  · exact Subtype.ext
      (t.exists_triangle_eq_insert hcard (mem_filter.1 hA).2.1).choose_spec.2.symm
  · exact ((insert_inj (mem_sdiff.1 ha).2).1
      (t.exists_triangle_eq_insert (A := ⟨insert a e, _⟩) hcard
        (subset_insert a e)).choose_spec.2).symm

open Classical in
/-- A set of triangles at an edge closed under neighbours has evenly many at the ends. -/
theorem even_card_endFaces (hcard : e.card = 2) (S : Finset (t.toTriangulation.Simplex 2))
    (hS : ∀ A ∈ S, e ⊆ A.1) (hclosed : ∀ A ∈ S, ∀ B, t.EdgeAdj e A B → B ∈ S) :
    Even (S.filter fun A => A.1 ∈ t.endFaces).card := by
  let U := univ.filter fun σ : t.toTriangulation.Simplex 3 => ∃ A ∈ S, A.1 ⊆ σ.1
  have hcount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (A : t.toTriangulation.Simplex 2) (σ : t.toTriangulation.Simplex 3) => A.1 ⊆ σ.1)
    (s := S) (t := U)
  have hU : ∀ σ ∈ U, (S.bipartiteBelow (fun (A : t.toTriangulation.Simplex 2)
      (σ : t.toTriangulation.Simplex 3) => A.1 ⊆ σ.1) σ).card = 2 := by
    intro σ hσ
    obtain ⟨A, hA, hAσ⟩ := (mem_filter.1 hσ).2
    refine Eq.trans (congrArg card ?_) (t.card_triangles_in hcard σ ((hS A hA).trans hAσ))
    ext B
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and]
    exact ⟨fun hB => ⟨hS B hB.1, hB.2⟩,
      fun hB => ⟨hclosed A hA B ⟨hS A hA, hB.1, σ, hAσ, hB.2⟩, hB.2⟩⟩
  have hA : ∀ A ∈ S, (U.bipartiteAbove (fun (A : t.toTriangulation.Simplex 2)
      (σ : t.toTriangulation.Simplex 3) => A.1 ⊆ σ.1) A).card +
        (if A.1 ∈ t.endFaces then 1 else 0) = 2 := by
    intro A hA
    have hmem : U.bipartiteAbove (fun (A : t.toTriangulation.Simplex 2)
        (σ : t.toTriangulation.Simplex 3) => A.1 ⊆ σ.1) A = univ.filter fun σ => A.1 ⊆ σ.1 := by
      ext σ
      simp only [bipartiteAbove, U, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨A, hA, h⟩, h⟩⟩
    rw [hmem]
    by_cases hend : A.1 ∈ t.endFaces
    · obtain ⟨v, ⟨hv, hvf⟩, hall⟩ := t.exists_end_side A hend
      have hone : (univ.filter fun σ : t.toTriangulation.Simplex 3 => A.1 ⊆ σ.1) =
          {⟨_, hvf, by rw [card_insert_of_notMem hv, A.2.2]⟩} := by
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ subset_insert _ _⟩
        obtain ⟨w, hw, he, hwf⟩ := t.exists_eq_insert h
        obtain rfl := hall w hw hwf
        exact Subtype.ext he
      rw [if_pos hend, hone, card_singleton]
    · obtain ⟨σ, σ', hne, hiff, -⟩ := t.exists_pair_of_notMem_endFaces A hend
      have htwo : (univ.filter fun ρ : t.toTriangulation.Simplex 3 => A.1 ⊆ ρ.1) = {σ, σ'} := by
        ext ρ
        simp [hiff]
      rw [if_neg hend, htwo, card_pair hne, add_zero]
  rw [sum_congr rfl hU, sum_const, smul_eq_mul] at hcount
  have htot := sum_congr rfl hA
  rw [sum_add_distrib, hcount, sum_const, smul_eq_mul, sum_boole, Nat.cast_id] at htot
  exact ⟨S.card - U.card, by omega⟩

/-- A set of triangles at an edge closed under neighbours and off the ends contains all of
them. -/
theorem mem_of_closed (he : e ∈ t.toTriangulation.faces) (hcard : e.card = 2)
    (S : Finset (t.toTriangulation.Simplex 2)) (hS : ∀ A ∈ S, e ⊆ A.1)
    (hclosed : ∀ A ∈ S, ∀ B, t.EdgeAdj e A B → B ∈ S) (hend : ∀ A ∈ S, A.1 ∉ t.endFaces)
    {T T' : t.toTriangulation.Simplex 2} (hT : T ∈ S) (hT' : e ⊆ T'.1) : T' ∈ S := by
  have hne : e.Nonempty := t.toTriangulation.nonempty_of_mem _ he
  have hsph := t.isSphere_link_capSimplex he
  rw [hcard] at hsph
  -- the vertices of a facet are those of triangles of `S` as soon as one is
  let P (g : Finset (Option ℕ)) : Prop := none ∉ g ∧
    ∀ z : Fin t.toTriangulation.numVertices, some (z : ℕ) ∈ g → ∃ A ∈ S, A.1 = insert z e
  have hmem : ∀ {u : Finset (Fin t.toTriangulation.numVertices)}
      {z : Fin t.toTriangulation.numVertices}, some (z : ℕ) ∈ capSimplex u ↔ z ∈ u := by
    simp [capSimplex, Fin.val_inj]
  have hfacet : ∀ g ∈ Pachner.link t.cappedFaces (capSimplex e), g.card = 2 →
      ∀ z : Fin t.toTriangulation.numVertices, some (z : ℕ) ∈ g →
        (∃ A ∈ S, A.1 = insert z e) → P g := by
    rintro g hg hgc z hz ⟨A, hA, hAz⟩
    obtain ⟨u, rfl | rfl⟩ := t.exists_capSimplex_of_mem_link hg
    · obtain ⟨hd, hu⟩ := (t.capSimplex_mem_link hne).1 hg
      rw [card_capSimplex] at hgc
      let σ : t.toTriangulation.Simplex 3 :=
        ⟨e ∪ u, hu, by rw [card_union_of_disjoint hd, hcard, hgc]⟩
      refine ⟨none_notMem_capSimplex u, fun w hw => ?_⟩
      rw [hmem] at hz hw
      let B : t.toTriangulation.Simplex 2 :=
        ⟨insert w e, t.toTriangulation.down_closed _ hu _
          (insert_subset (mem_union_right _ hw) subset_union_left) (insert_nonempty _ _),
          by rw [card_insert_of_notMem (disjoint_right.1 hd hw), hcard]⟩
      exact ⟨B, hclosed A hA B ⟨hS A hA, subset_insert _ _, σ,
        hAz ▸ insert_subset (mem_union_right _ hz) subset_union_left,
        insert_subset (mem_union_right _ hw) subset_union_left⟩, rfl⟩
    · obtain ⟨-, hu⟩ := (t.insert_none_mem_link hne).1 hg
      rw [card_insert_of_notMem (none_notMem_capSimplex u), card_capSimplex] at hgc
      obtain ⟨y, rfl⟩ := card_eq_one.1 (show u.card = 1 by omega)
      obtain rfl : z = y := mem_singleton.1 (hmem.1 ((mem_insert.1 hz).resolve_left (by simp)))
      rw [union_comm, ← insert_eq, ← hAz] at hu
      exact absurd hu (hend A hA)
  have hvert : ∀ A : t.toTriangulation.Simplex 2, e ⊆ A.1 →
      ∃ z, z ∉ e ∧ A.1 = insert z e ∧
        ∃ g ∈ Pachner.link t.cappedFaces (capSimplex e), g.card = 2 ∧ some (z : ℕ) ∈ g := by
    intro A hA
    obtain ⟨z, hz, hAz⟩ := t.exists_triangle_eq_insert hcard hA
    have hl : capSimplex {z} ∈ Pachner.link t.cappedFaces (capSimplex e) :=
      (t.capSimplex_mem_link hne).2 ⟨disjoint_singleton_right.2 hz,
        by rw [union_comm, ← insert_eq, ← hAz]; exact A.2.1⟩
    obtain ⟨g, hg, hzg, hgc⟩ := hsph.exists_facet hl
    exact ⟨z, hz, hAz, g, hg, hgc, hzg (hmem.2 (mem_singleton_self z))⟩
  obtain ⟨z, -, hTz, g, hg, hgc, hzg⟩ := hvert T (hS T hT)
  obtain ⟨w, -, hTw, g', hg', hgc', hwg⟩ := hvert T' hT'
  have hP : ∀ g₁, Relation.ReflTransGen
      (RidgeAdj (Pachner.link t.cappedFaces (capSimplex e)) 2) g g₁ → P g₁ := by
    intro g₁ hp
    induction hp with
    | refl => exact hfacet g hg hgc z hzg ⟨T, hT, hTz⟩
    | @tail a b _ hab ih =>
      obtain ⟨-, hb, -, hbc, hint⟩ := hab
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (a ∩ b).card by omega)
      obtain ⟨hxa, hxb⟩ := mem_inter.1 hx
      obtain ⟨u, hu | hu⟩ := t.exists_capSimplex_of_mem_link hb
      all_goals
        cases x with
        | none => exact absurd hxa ih.1
        | some n =>
          obtain ⟨y, -, rfl⟩ : ∃ y ∈ u, (y : ℕ) = n := by
            simpa [hu, capSimplex] using hxb
          exact hfacet b hb hbc y hxb (ih.2 y hxa)
  obtain ⟨A, hA, hAw⟩ := (hP g' (hsph.connected hg hgc hg' hgc')).2 w hwg
  rwa [Subtype.ext (hTw.trans hAw.symm)]

/-- At an edge there are at most two triangles of the ends. -/
theorem endFaces_at_edge (hcard : e.card = 2) {A B C : t.toTriangulation.Simplex 2}
    (hA : A.1 ∈ t.endFaces) (hB : B.1 ∈ t.endFaces) (hC : C.1 ∈ t.endFaces) (hAe : e ⊆ A.1)
    (hBe : e ⊆ B.1) (hCe : e ⊆ C.1) (hne : A ≠ B) : C = A ∨ C = B := by
  obtain ⟨a, ha, hAa⟩ := t.exists_triangle_eq_insert hcard hAe
  obtain ⟨b, hb, hBb⟩ := t.exists_triangle_eq_insert hcard hBe
  obtain ⟨c, hc, hCc⟩ := t.exists_triangle_eq_insert hcard hCe
  have hB' := (t.isFilling Fin.valEmbedding).isFiniteComplex_bound
  have heB : e.image Fin.valEmbedding ∈ rename Fin.valEmbedding (insert ∅ t.endFaces) :=
    hB'.mem_of_subset ⟨A.1, Or.inr hA, rfl⟩ (image_subset_image hAe)
  obtain ⟨-, hsph⟩ := (t.isFilling Fin.valEmbedding).isSphere_link_bound _ heB
    ((card_pos.1 (by omega)).image _)
  rw [card_image_of_injective _ Fin.valEmbedding.injective, hcard] at hsph
  obtain ⟨x, y, -, hiff⟩ := hsph.exists_pair
  have hlink : ∀ D : t.toTriangulation.Simplex 2, D.1 ∈ t.endFaces → ∀ d, d ∉ e →
      D.1 = insert d e → (d : ℕ) = x ∨ (d : ℕ) = y := by
    intro D hD d hd hDd
    refine (hiff _).1 ⟨?_, D.1, Or.inr hD, ?_⟩
    · simpa [Fin.val_inj] using hd
    · change D.1.image Fin.valEmbedding = _
      rw [hDd, image_insert, insert_eq, union_comm]
      rfl
  have hab : (a : ℕ) ≠ b := fun h =>
    hne (Subtype.ext (by rw [hAa, hBb, Fin.val_injective h]))
  rcases (show (c : ℕ) = a ∨ (c : ℕ) = b by
    have := hlink A hA a ha hAa
    have := hlink B hB b hb hBb
    have := hlink C hC c hc hCc
    omega) with h | h
  · exact Or.inl (Subtype.ext (by rw [hCc, hAa, Fin.val_injective h]))
  · exact Or.inr (Subtype.ext (by rw [hCc, hBb, Fin.val_injective h]))

/-- The triangles at an edge are joined through the tetrahedra at it. -/
theorem reflTransGen_star_edge {e} (he : e ∈ t.toTriangulation.faces) (hcard : e.card = 2)
    (T T' : t.toTriangulation.Simplex 2) (h : e ⊆ T.1) (h' : e ⊆ T'.1) :
    Relation.ReflTransGen (fun A B : t.toTriangulation.Simplex 2 => e ⊆ A.1 ∧ e ⊆ B.1 ∧
      ∃ σ : t.toTriangulation.Simplex 3, A.1 ⊆ σ.1 ∧ B.1 ⊆ σ.1) T T' := by
  classical
  change Relation.ReflTransGen (t.EdgeAdj e) T T'
  let comp (A : t.toTriangulation.Simplex 2) : Finset (t.toTriangulation.Simplex 2) :=
    univ.filter (Relation.ReflTransGen (t.EdgeAdj e) A)
  have hsub : ∀ A, e ⊆ A.1 → ∀ B ∈ comp A, e ⊆ B.1 := fun A hA B hB => by
    rcases (mem_filter.1 hB).2.cases_tail with h | ⟨C, -, hCB⟩
    exacts [h ▸ hA, hCB.2.1]
  have hclosed : ∀ A, ∀ B ∈ comp A, ∀ C, t.EdgeAdj e B C → C ∈ comp A := fun A B hB C hBC =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hB).2.tail hBC⟩
  have hself : ∀ A, A ∈ comp A := fun A => mem_filter.2 ⟨mem_univ _, .refl⟩
  have hsymm : ∀ {A B}, Relation.ReflTransGen (t.EdgeAdj e) A B →
      Relation.ReflTransGen (t.EdgeAdj e) B A := by
    intro A B hAB
    induction hAB with
    | refl => exact .refl
    | tail _ hCD ih =>
      obtain ⟨h₁, h₂, σ, h₃, h₄⟩ := hCD
      exact .head ⟨h₂, h₁, σ, h₄, h₃⟩ ih
  by_contra hnot
  have hT' : T' ∉ comp T := fun hm => hnot (mem_filter.1 hm).2
  obtain ⟨A, hA, hAend⟩ : ∃ A ∈ comp T, A.1 ∈ t.endFaces := by
    by_contra hno
    exact hT' (t.mem_of_closed he hcard _ (hsub T h) (hclosed T)
      (fun A hA hend => hno ⟨A, hA, hend⟩) (hself T) h')
  obtain ⟨B, hB, hBend, hBA⟩ : ∃ B ∈ comp T, B.1 ∈ t.endFaces ∧ B ≠ A := by
    by_contra hno
    have hone : ((comp T).filter fun C => C.1 ∈ t.endFaces) = {A} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hA, hAend⟩, fun C hC => ?_⟩
      by_contra hCA
      exact hno ⟨C, (mem_filter.1 hC).1, (mem_filter.1 hC).2, hCA⟩
    have := t.even_card_endFaces hcard _ (hsub T h) (hclosed T)
    simp [hone] at this
  obtain ⟨C, hC, hCend⟩ : ∃ C ∈ comp T', C.1 ∈ t.endFaces := by
    by_contra hno
    exact hnot (hsymm (mem_filter.1 (t.mem_of_closed he hcard _ (hsub T' h') (hclosed T')
      (fun A hA hend => hno ⟨A, hA, hend⟩) (hself T') h)).2)
  have hCT : C ∈ comp T := by
    rcases t.endFaces_at_edge hcard hAend hBend hCend (hsub T h A hA) (hsub T h B hB)
      (hsub T' h' C hC) hBA.symm with rfl | rfl
    exacts [hA, hB]
  exact hnot ((mem_filter.1 hCT).2.trans (hsymm (mem_filter.1 hC).2))

/-- Erasing a vertex flips the parity. -/
theorem neg_one_pow_card_erase {v : Fin t.toTriangulation.numVertices} (h : v ∈ s) :
    (-1 : ℤ) ^ (s.erase v).card = -(-1) ^ s.card := by
  conv_rhs => rw [← insert_erase h, card_insert_of_notMem (notMem_erase _ _), pow_succ]
  ring

open Classical in
/-- The weighted Euler sum over the simplices at a vertex. -/
theorem sum_weight_star (v : Fin t.toTriangulation.numVertices) :
    ∑ s ∈ univ.filter (fun s => s ∈ t.toTriangulation.faces ∧ v ∈ s),
      (-1 : ℤ) ^ s.card * (if s ∈ t.endFaces then 1 else 2) =
      if {v} ∈ t.endFaces then 1 else 2 := by
  have hv : {v} ∈ t.toTriangulation.faces := t.toTriangulation.complex.singleton_mem v
  set F := univ.filter (fun s => s ∈ t.toTriangulation.faces ∧ v ∈ s) with hF
  have hvs : ∀ s ∈ F, ({v} ∪ s.erase v : Finset _) = s := fun s hs => by
    rw [← insert_eq, insert_erase (mem_filter.1 hs).2.2]
  have hinj : Set.InjOn (fun s : Finset (Fin t.toTriangulation.numVertices) => s.erase v) F :=
    fun s hs u hu h => by
      have h' : s.erase v = u.erase v := h
      rw [← hvs s hs, ← hvs u hu, h']
  have hlink := t.isSphere_link_capSimplex hv
  rw [card_singleton] at hlink
  have hsplit := hlink.euler (S := F.image (fun s => capSimplex (s.erase v)) ∪
      (F.filter (· ∈ t.endFaces)).image fun s => insert none (capSimplex (s.erase v))) fun x => by
    constructor
    · intro hx
      rcases mem_union.1 hx with hx | hx <;> obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      · refine (t.capSimplex_mem_link (singleton_nonempty v)).2
          ⟨disjoint_singleton_left.2 (notMem_erase _ _), ?_⟩
        rw [hvs s hs]
        exact (mem_filter.1 hs).2.1
      · obtain ⟨hs, hse⟩ := mem_filter.1 hs
        refine (t.insert_none_mem_link (singleton_nonempty v)).2
          ⟨disjoint_singleton_left.2 (notMem_erase _ _), ?_⟩
        rw [hvs s hs]
        exact hse
    · intro hx
      obtain ⟨u, rfl | rfl⟩ := t.exists_capSimplex_of_mem_link hx
      · obtain ⟨hd, hu⟩ := (t.capSimplex_mem_link (singleton_nonempty v)).1 hx
        rw [← insert_eq] at hu
        exact mem_union_left _ (mem_image.2 ⟨insert v u, mem_filter.2
          ⟨mem_univ _, hu, mem_insert_self _ _⟩, by
            rw [erase_insert (disjoint_singleton_left.1 hd)]⟩)
      · obtain ⟨hd, hu⟩ := (t.insert_none_mem_link (singleton_nonempty v)).1 hx
        rw [← insert_eq] at hu
        exact mem_union_right _ (mem_image.2 ⟨insert v u, mem_filter.2 ⟨mem_filter.2
          ⟨mem_univ _, t.mem_faces_of_mem_endFaces hu, mem_insert_self _ _⟩, hu⟩, by
            rw [erase_insert (disjoint_singleton_left.1 hd)]⟩)
  rw [sum_union (disjoint_left.2 fun x hx hx' => by
      obtain ⟨s, -, rfl⟩ := mem_image.1 hx
      obtain ⟨u, -, hu⟩ := mem_image.1 hx'
      exact none_notMem_capSimplex _ (hu ▸ mem_insert_self none _)),
    sum_image fun s hs u hu h => hinj hs hu (capSimplex_injective _ h),
    sum_image fun s hs u hu h => hinj (mem_filter.1 hs).1 (mem_filter.1 hu).1
      (insert_none_capSimplex_injective _ h)] at hsplit
  have e₁ : ∀ s ∈ F, (-1 : ℤ) ^ (capSimplex (s.erase v)).card = -(-1) ^ s.card := fun s hs => by
    rw [card_capSimplex, t.neg_one_pow_card_erase (mem_filter.1 hs).2.2]
  have e₂ : ∀ s ∈ F.filter (· ∈ t.endFaces),
      (-1 : ℤ) ^ (insert none (capSimplex (s.erase v))).card = (-1) ^ s.card := fun s hs => by
    rw [card_insert_of_notMem (none_notMem_capSimplex _), card_capSimplex, pow_succ,
      t.neg_one_pow_card_erase (mem_filter.1 (mem_filter.1 hs).1).2.2]
    ring
  rw [sum_congr rfl e₁, sum_congr rfl e₂, sum_neg_distrib,
    show ((-1 : ℤ) ^ (4 - 1)) = -1 by norm_num] at hsplit
  have hgoal : ∑ s ∈ F, (-1 : ℤ) ^ s.card * (if s ∈ t.endFaces then 1 else 2) =
      2 * ∑ s ∈ F, (-1 : ℤ) ^ s.card - ∑ s ∈ F.filter (· ∈ t.endFaces), (-1 : ℤ) ^ s.card := by
    rw [sum_filter (fun s => s ∈ t.endFaces), mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [hgoal]
  split_ifs with hend
  · have hvim : ({v} : Finset (Fin t.toTriangulation.numVertices)).image Fin.valEmbedding ∈
        rename Fin.valEmbedding (insert ∅ t.endFaces) := ⟨{v}, Or.inr hend, rfl⟩
    obtain ⟨-, hb⟩ := (t.isFilling Fin.valEmbedding).isSphere_link_bound _ hvim
      ((singleton_nonempty v).image _)
    rw [card_image_of_injective _ Fin.valEmbedding.injective, card_singleton] at hb
    have heuler := hb.euler (S := (F.filter (· ∈ t.endFaces)).image
        fun s => (s.erase v).image Fin.valEmbedding) fun x => by
      constructor
      · intro hx
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
        obtain ⟨hs, hse⟩ := mem_filter.1 hs
        refine ⟨(disjoint_image Fin.valEmbedding.injective).2
          (disjoint_singleton_left.2 (notMem_erase _ _)), s, Or.inr hse, ?_⟩
        change s.image Fin.valEmbedding = _
        rw [← image_union, hvs s hs]
      · rintro ⟨hd, s, hs, hsx⟩
        replace hsx : s.image Fin.valEmbedding = ({v} : Finset _).image Fin.valEmbedding ∪ x := hsx
        have hvmem : v ∈ s := by
          have : Fin.valEmbedding v ∈ s.image Fin.valEmbedding := by
            rw [hsx]
            simp
          simpa [Fin.val_inj] using this
        have hse : s ∈ t.endFaces := hs.resolve_left fun h => by simp [h] at hvmem
        refine mem_image.2 ⟨s, mem_filter.2 ⟨mem_filter.2
          ⟨mem_univ _, t.mem_faces_of_mem_endFaces hse, hvmem⟩, hse⟩, ?_⟩
        rw [image_erase Fin.valEmbedding.injective, hsx, image_singleton, ← insert_eq,
          erase_insert]
        simpa using hd
    rw [sum_image fun s hs u hu h => hinj (mem_filter.1 hs).1 (mem_filter.1 hu).1
      (image_injective Fin.valEmbedding.injective h)] at heuler
    have e₃ : ∀ s ∈ F.filter (· ∈ t.endFaces),
        (-1 : ℤ) ^ ((s.erase v).image Fin.valEmbedding).card = -(-1) ^ s.card := fun s hs => by
      rw [card_image_of_injective _ Fin.valEmbedding.injective,
        t.neg_one_pow_card_erase (mem_filter.1 (mem_filter.1 hs).1).2.2]
    rw [sum_congr rfl e₃, sum_neg_distrib, show ((-1 : ℤ) ^ (2 + 1 - 1)) = 1 by norm_num]
      at heuler
    linarith
  · have hz : ∑ s ∈ F.filter (· ∈ t.endFaces), (-1 : ℤ) ^ s.card = 0 := by
      refine sum_eq_zero fun s hs => absurd ?_ hend
      obtain ⟨hs, hse⟩ := mem_filter.1 hs
      obtain ⟨u, hu, hu'⟩ := (t.isFilling Fin.valEmbedding).isFiniteComplex_bound.mem_of_subset
        (s := s.image Fin.valEmbedding) ⟨s, Or.inr hse, rfl⟩
        (image_subset_image (singleton_subset_iff.2 (mem_filter.1 hs).2.2))
      obtain rfl : u = {v} := image_injective Fin.valEmbedding.injective hu'
      exact hu.resolve_left (singleton_ne_empty v)
    linarith

end DefectTQFT.BordismTriangulation

end

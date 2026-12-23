import Canon.Lemmas.DefectTQFT.PL.Contraction
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cone

/-!
# Fillings of boundary complexes

A filling of a complex `B` of dimension `n - 1` is a complex `K` containing it that looks, at each
face, like a triangulated manifold with boundary `B`: off `B` the links are spheres, and at a face
in `B` the link is joined, by exchanges and renamings that keep the link in `B`, to the cone on
that link. These are the complexes whose decorated duals are bordisms; triangulated bordisms are
examples and bistellar moves that keep `B` lead from fillings to fillings.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.KeepStep B`: an exchange along sets outside `B`, or a renaming fixing its vertices.
* `DefectTQFT.IsFilling n B K`: the local conditions on a filling.
* `DefectTQFT.IsOrientation d B K ω`: coherent signs on the orderings of the top simplices.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- An exchange along two sets that are not in `B`, or a renaming that fixes the vertices of
`B`. -/
def KeepStep (B : Set (Finset V)) (K L : Set (Finset V)) : Prop :=
  IsFiniteComplex K ∧
    ((∃ A Q, IsExchange K A Q ∧ A ∉ B ∧ Q ∉ B ∧ L = exchange K A Q) ∨
      ∃ π : Equiv.Perm V, (∀ t ∈ B, ∀ x ∈ t, π x = x) ∧ L = rename π K)

/-- A chain of steps that keep `B`. -/
def KeepChain (B : Set (Finset V)) (K L : Set (Finset V)) : Prop :=
  Relation.ReflTransGen (KeepStep B) K L

/-- The complex `K` is a filling of `B` of dimension `n`. -/
structure IsFilling (n : ℕ) (B K : Set (Finset V)) : Prop where
  /-- The complex is finite. -/
  isFiniteComplex : IsFiniteComplex K
  /-- The boundary is a finite complex. -/
  isFiniteComplex_bound : IsFiniteComplex B
  /-- The boundary is part of the complex. -/
  bound_subset : B ⊆ K
  /-- A face has at most `n + 1` vertices. -/
  card_le : ∀ t ∈ K, t.card ≤ n + 1
  /-- Off the boundary the links are spheres. -/
  isSphere_link : ∀ t ∈ K, t ∉ B → IsSphere (n + 1 - t.card) (link K t)
  /-- Boundary faces have at most `n` vertices and spheres as their links in the boundary. -/
  isSphere_link_bound : ∀ t ∈ B, t.Nonempty →
    t.card ≤ n ∧ IsSphere (n - t.card) (link B t)
  /-- At the boundary the links are joined to cones. -/
  coneable_link : ∀ t ∈ B, t.Nonempty → ∃ d, (∀ s ∈ link B t, d ∉ s) ∧
    KeepChain (link B t) (coneOn d (link B t)) (link K t)

/-- An orientation of `K` relative to `B`: signs on the orderings of the simplices with `d + 1`
vertices that alternate and cancel at the ridges that are not in `B`. -/
structure IsOrientation (d : ℕ) (B K : Set (Finset V)) (ω : (Fin (d + 1) → V) → ℤ) : Prop where
  /-- Only orderings of simplices of `K` carry a value. -/
  mem_of_ne_zero : ∀ g, ω g ≠ 0 → Function.Injective g ∧ univ.image g ∈ K
  /-- Finitely many orderings carry a value. -/
  finite : (Function.support ω).Finite
  /-- Each ordering of a simplex has the value `1` or `-1`. -/
  natAbs_eq : ∀ g, Function.Injective g → univ.image g ∈ K → (ω g).natAbs = 1
  /-- Reordering multiplies by the sign. -/
  alternating : ∀ g (σ : Equiv.Perm (Fin (d + 1))), ω (g ∘ σ) = (Equiv.Perm.sign σ : ℤ) * ω g
  /-- The values cancel off `B`. -/
  boundary : ∀ h : Fin d → V, univ.image h ∉ B → ∑ᶠ x, ω (Fin.cons x h) = 0

variable {n : ℕ} {B K L : Set (Finset V)}

/-- A step that keeps `B` leaves its faces in the complex. -/
theorem KeepStep.subset (h : KeepStep B K L) (hB : IsFiniteComplex B) (hBK : B ⊆ K) : B ⊆ L := by
  obtain ⟨hK, ⟨A, Q, -, hA, -, rfl⟩ | ⟨π, hπ, rfl⟩⟩ := h
  · exact fun t ht => ⟨fun hs => hA (hB.mem_of_subset ht hs), Or.inl (hBK ht)⟩
  · exact fun t ht => ⟨t, hBK ht, (image_congr fun x hx => hπ t ht x hx).trans image_id⟩

/-- An exchange outside `B` gives, at a face in `B`, none or one such step of the links. -/
theorem keepChain_link_exchange {A Q : Finset V} (hK : IsFiniteComplex K)
    (hB : IsFiniteComplex B) (hBK : B ⊆ K) (h : IsExchange K A Q) (hA : A ∉ B) (hQ : Q ∉ B)
    {t : Finset V} (ht : t ∈ B) :
    KeepChain (link B t) (link K t) (link (exchange K A Q) t) := by
  have hAt : ¬A ⊆ t := fun hs => hA (hB.mem_of_subset ht hs)
  have hQt : ¬Q ⊆ t := fun hs => hQ (hB.mem_of_subset ht hs)
  have hout : ∀ {C : Finset V}, C ∉ B → C \ t ∉ link B t := fun hC hm => hC
    (hB.mem_of_subset hm.2 (by rw [union_sdiff_self_eq_union]; exact subset_union_right))
  by_cases hm : t ∪ A ∈ K
  · exact .single ⟨hK.link (hBK ht), Or.inl ⟨A \ t, Q \ t, h.link hAt hQt hm hK, hout hA,
      hout hQ, link_exchange h hK hQt⟩⟩
  · rw [link_exchange_of_not_mem h hK hQt hm]
    exact .refl

/-- A new face of a bistellar move lies properly in the union of the two sets. -/
theorem ssubset_of_mem_exchange {A Q t : Finset V} (hK : IsFiniteComplex K)
    (hempty : ∀ w, Disjoint A w → Disjoint Q w → A ∪ w ∈ K → w = ∅) (hAt : ¬A ⊆ t)
    (hm : A ∪ t \ Q ∈ K) : t ⊂ A ∪ Q := by
  refine ⟨fun x hx => ?_, fun hs => hAt (subset_union_left.trans hs)⟩
  by_contra hn
  rw [mem_union, not_or] at hn
  have := hempty {x} (disjoint_singleton_right.2 hn.1) (disjoint_singleton_right.2 hn.2)
    (hK.mem_of_subset hm (union_subset_union_right
      (singleton_subset_iff.2 (mem_sdiff.2 ⟨hx, hn.2⟩))))
  exact singleton_ne_empty x this

/-- Off the boundary the links after a bistellar move are spheres. -/
theorem isSphere_link_exchange (hK : IsFilling n B K) {A Q t : Finset V} (h : IsExchange K A Q)
    (hcard : A.card + Q.card = n + 1 + 1)
    (hempty : ∀ w, Disjoint A w → Disjoint Q w → A ∪ w ∈ K → w = ∅)
    (ht : t ∈ exchange K A Q) (htB : t ∉ B) :
    IsSphere (n + 1 - t.card) (link (exchange K A Q) t) := by
  have hfin := hK.isFiniteComplex
  obtain ⟨hAt, hor⟩ := ht
  by_cases hQt : Q ⊆ t
  · have hm : A ∪ t \ Q ∈ K := hor.resolve_left fun hm => h.not_subset hfin hm hQt
    have hss := ssubset_of_mem_exchange hfin hempty hAt hm
    have e : link (exchange K A Q) t = boundary (A \ t) := by
      ext s
      rw [mem_link_exchange_of_subset h hfin hQt, mem_boundary]
      constructor
      · rintro ⟨hd, hs, hm⟩
        have hsub : s ⊆ A ∪ Q := subset_union_right.trans
          (ssubset_of_mem_exchange hfin hempty hs ?_).subset
        · refine ⟨fun x hx => mem_sdiff.2 ⟨?_, disjoint_right.1 hd hx⟩,
            fun hA => hs fun x hx => ?_⟩
          · exact (mem_union.1 (hsub hx)).resolve_right fun hq =>
              disjoint_right.1 hd hx (hQt hq)
          · by_cases hxt : x ∈ t
            · exact mem_union_left _ hxt
            · exact mem_union_right _ (hA (mem_sdiff.2 ⟨hx, hxt⟩))
        · exact hfin.mem_of_subset hm (by grind)
      · rintro ⟨hs, hns⟩
        refine ⟨disjoint_sdiff.mono_right hs, fun hA => hns fun x hx => ?_, ?_⟩
        · exact (mem_union.1 (hA (mem_sdiff.1 hx).1)).resolve_left (mem_sdiff.1 hx).2
        · exact hfin.mem_of_subset hm (by have := hs.trans sdiff_subset; grind)
    rw [e]
    refine isSphere_boundary ?_
    have h1 := card_sdiff_add_card_inter A t
    have h2 : t = A ∩ t ∪ Q := by
      have := hss.subset
      grind
    have h3 : t.card = (A ∩ t).card + Q.card := by
      conv_lhs => rw [h2]
      exact card_union_of_disjoint (h.disjoint.mono_left inter_subset_left)
    have := (sdiff_nonempty.2 hAt).card_pos
    omega
  · by_cases htA : t ∪ A ∈ K
    swap
    · rw [link_exchange_of_not_mem h hfin hQt htA]
      refine hK.isSphere_link t (hor.elim id fun hm => ?_) htB
      exact absurd (union_comm A t ▸ h.union_mem' hQt hm) htA
    have htK : t ∈ K := hfin.mem_of_subset htA subset_union_left
    have htAQ : t ⊆ A ∪ Q := by
      intro x hx
      by_contra hn
      rw [mem_union, not_or] at hn
      exact singleton_ne_empty x (hempty {x} (disjoint_singleton_right.2 hn.1)
        (disjoint_singleton_right.2 hn.2) (hfin.mem_of_subset htA
          (union_subset subset_union_right ((singleton_subset_iff.2 hx).trans subset_union_left))))
    obtain ⟨Δ, hΔ, hch⟩ := hK.isSphere_link t htK htB
    rw [link_exchange h hfin hQt]
    refine ⟨Δ, hΔ, hch.trans (Chain.of_exchange (hfin.link htK) (h.link hAt hQt htA hfin)
      fun d hd => ?_)⟩
    obtain rfl := Option.mem_some.1 hd
    refine ⟨?_, fun w hAw hQw hw => ?_⟩
    · have h1 := card_sdiff_add_card_inter A t
      have h2 := card_sdiff_add_card_inter Q t
      have h3 : t.card = (A ∩ t).card + (Q ∩ t).card := by
        rw [← card_union_of_disjoint (h.disjoint.mono inter_subset_left inter_subset_left),
          ← union_inter_distrib_right, inter_eq_right.2 htAQ]
      have := hK.card_le t htK
      omega
    · have hdw : Disjoint t w := hw.1.mono_right subset_union_right
      have hout : ∀ {S : Finset V}, Disjoint (S \ t) w → Disjoint S w := fun hd =>
        disjoint_left.2 fun y hy hyw => disjoint_left.1 hd
          (mem_sdiff.2 ⟨hy, fun e => disjoint_left.1 hdw e hyw⟩) hyw
      exact hempty w (hout hAw) (hout hQw) (hfin.mem_of_subset hw.2 (by grind))

/-- A bistellar move that keeps the boundary leads from a filling to a filling. -/
theorem IsFilling.of_boundedMove (hK : IsFilling n B K) (h : Away.BoundedMove B (n + 1) K L) :
    IsFilling n B L := by
  obtain ⟨-, -, hBL, A, Q, hAQ, hadm, hA, hQ, rfl⟩ := h
  obtain ⟨hcard, hempty⟩ := hadm (n + 1) rfl
  have hfin := hK.isFiniteComplex
  refine ⟨hfin.exchange hAQ.nonempty_left Q, hK.isFiniteComplex_bound, hBL, ?_, ?_,
    hK.isSphere_link_bound, fun t ht hne => ?_⟩
  · intro t ht
    obtain ⟨hAt, hm | hm⟩ := ht
    · exact hK.card_le t hm
    have := card_lt_card (ssubset_of_mem_exchange hfin hempty hAt hm)
    rw [card_union_of_disjoint hAQ.disjoint, hcard] at this
    omega
  · exact fun t ht htB => isSphere_link_exchange hK hAQ hcard hempty ht htB
  · obtain ⟨d, hd, hch⟩ := hK.coneable_link t ht hne
    exact ⟨d, hd, hch.trans (keepChain_link_exchange hfin hK.isFiniteComplex_bound
      hK.bound_subset hAQ hA hQ ht)⟩

end DefectTQFT

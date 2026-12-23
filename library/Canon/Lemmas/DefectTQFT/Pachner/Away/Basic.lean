/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Sphere

/-!
# Bistellar moves away from a vertex

A compact manifold with boundary is handled as the closed complex obtained by a cone on its
boundary with apex `o`. All vertices other than `o` then have spheres as links, the boundary is
the link of `o`, and the moves in the interior are those whose simplices avoid `o`.

* `DefectTQFT.Away.SphereLinks`: the links of the vertices other than `o` are spheres.
* `DefectTQFT.Away.Move`, `DefectTQFT.Away.Moves`: the moves that avoid `o` and their chains, with
  no renaming of vertices.
* `DefectTQFT.Away.Moves.link_apex`: such moves keep the link of `o`.
* `DefectTQFT.Away.Moves.sphereLinks`: they keep spherical links.
-/

open Finset

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {o : V} {D : ℕ} {K L : Set (Finset V)}

/-- Every vertex other than `o` has a sphere as its link. -/
def SphereLinks (o : V) (D : ℕ) (K : Set (Finset V)) : Prop :=
  ∀ x, x ≠ o → {x} ∈ K → Pachner.IsSphere (D - 1) (Pachner.link K {x})

/-- One bistellar move on `D + 1` vertices other than `o`. -/
def Move (o : V) (D : ℕ) (K L : Set (Finset V)) : Prop :=
  Pachner.IsFiniteComplex K ∧ ∃ A Q, Pachner.IsExchange K A Q ∧
    Pachner.IsAdmissible (some D) K A Q ∧ o ∉ A ∧ o ∉ Q ∧ L = Pachner.exchange K A Q

/-- Chains of moves that avoid `o`, the vertices keeping their names. -/
def Moves (o : V) (D : ℕ) (K L : Set (Finset V)) : Prop :=
  Relation.ReflTransGen (Move o D) K L

/-- The reverse of an admissible exchange is admissible. -/
theorem isAdmissible_symm {A Q : Finset V} (hadm : Pachner.IsAdmissible (some D) K A Q)
    (hAQ : Pachner.IsExchange K A Q) (hK : Pachner.IsFiniteComplex K) :
    Pachner.IsAdmissible (some D) (Pachner.exchange K A Q) Q A := fun d hd =>
  ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h₁ h₂ hm =>
    (hadm d hd).2 w h₂ h₁ ((hAQ.union_mem_exchange_iff_of_disjoint hK h₂ h₁).1 hm)⟩

/-- A renamed admissible exchange is admissible. -/
theorem isAdmissible_rename {A Q : Finset V} (hadm : Pachner.IsAdmissible (some D) K A Q)
    (π : Equiv.Perm V) :
    Pachner.IsAdmissible (some D) (Pachner.rename π K) (A.image π) (Q.image π) := by
  intro d hd
  obtain ⟨hcard, hempty⟩ := hadm d hd
  refine ⟨by rw [card_image_of_injective _ π.injective, card_image_of_injective _ π.injective,
    hcard], fun w hAw hQw hm => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ s : Finset V, s.image π = w :=
    ⟨w.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
  rw [disjoint_image π.injective] at hAw hQw
  rw [← image_union, Pachner.rename, (image_injective π.injective).mem_set_image] at hm
  rw [hempty w hAw hQw hm, image_empty]

/-- A move ends in a finite complex. -/
theorem Move.isFiniteComplex (h : Move o D K L) : Pachner.IsFiniteComplex L := by
  obtain ⟨hK, A, Q, hAQ, -, -, -, rfl⟩ := h
  exact hK.exchange hAQ.nonempty_left Q

/-- A move can be reversed. -/
theorem Move.symm (h : Move o D K L) : Move o D L K := by
  have hL := h.isFiniteComplex
  obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, rfl⟩ := h
  exact ⟨hL, Q, A, hAQ.symm hK, isAdmissible_symm hadm hAQ hK, hoQ, hoA,
    (hAQ.exchange_exchange hK).symm⟩

/-- The faces at `o` are not changed by a move. -/
theorem Move.mem_iff_of_apex_mem (h : Move o D K L) {t : Finset V} (ht : o ∈ t) :
    t ∈ L ↔ t ∈ K := by
  obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, rfl⟩ := h
  have hempty := (hadm D rfl).2
  have hno : A ∪ {o} ∉ K := fun hm => singleton_ne_empty o
    (hempty {o} (disjoint_singleton_right.2 hoA) (disjoint_singleton_right.2 hoQ) hm)
  constructor
  · rintro ⟨-, hm | hm⟩
    · exact hm
    · exact absurd (hK.mem_of_subset hm (union_subset_union_right
        (singleton_subset_iff.2 (mem_sdiff.2 ⟨ht, hoQ⟩)))) hno
  · intro hm
    exact ⟨fun hs => hno (hK.mem_of_subset hm (union_subset hs (singleton_subset_iff.2 ht))),
      Or.inl hm⟩

namespace Moves

variable {M : Set (Finset V)}

/-- The empty chain. -/
protected theorem refl : Moves o D K K :=
  Relation.ReflTransGen.refl

/-- One move is a chain. -/
theorem single (h : Move o D K L) : Moves o D K L :=
  Relation.ReflTransGen.single h

/-- Chains compose. -/
theorem trans (h : Moves o D K L) (h' : Moves o D L M) : Moves o D K M :=
  Relation.ReflTransGen.trans h h'

/-- Chains can be reversed. -/
theorem symm (h : Moves o D K L) : Moves o D L K := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (single hstep.symm).trans ih

/-- Chains from a finite complex end in one. -/
theorem isFiniteComplex (h : Moves o D K L) (hK : Pachner.IsFiniteComplex K) :
    Pachner.IsFiniteComplex L := by
  induction h with
  | refl => exact hK
  | tail _ hstep _ => exact hstep.isFiniteComplex

/-- The faces at `o` are not changed by a chain of moves. -/
theorem mem_iff_of_apex_mem (h : Moves o D K L) {t : Finset V} (ht : o ∈ t) : t ∈ L ↔ t ∈ K := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.mem_iff_of_apex_mem ht, ih]

/-- A chain of moves keeps the link of `o`. -/
theorem link_apex (h : Moves o D K L) : Pachner.link L {o} = Pachner.link K {o} := by
  ext t
  simp only [Pachner.mem_link,
    h.mem_iff_of_apex_mem (mem_union_left t (mem_singleton_self o))]

end Moves

/-- A move can be renamed. -/
theorem Move.rename (h : Move o D K L) (π : Equiv.Perm V) :
    Move (π o) D (Pachner.rename π K) (Pachner.rename π L) := by
  obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, rfl⟩ := h
  have hinj : Set.InjOn π (Set.univ : Set V) := π.injective.injOn
  have hU : ∀ t ∈ K, (t : Set V) ⊆ Set.univ := fun _ _ => Set.subset_univ _
  exact ⟨hK.rename π, A.image π, Q.image π, hAQ.rename hinj hU (Set.subset_univ _),
    isAdmissible_rename hadm π, by simpa using hoA, by simpa using hoQ,
    Pachner.rename_exchange hinj hU (Set.subset_univ _) (Set.subset_univ _)⟩

/-- A chain of moves can be renamed. -/
theorem Moves.rename (h : Moves o D K L) (π : Equiv.Perm V) :
    Moves (π o) D (Pachner.rename π K) (Pachner.rename π L) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (.single (hstep.rename π))

/-- After a move a vertex other than `o` has a sphere as its link. -/
theorem Move.sphereLinks (h : Move o D K L) (hK : SphereLinks o D K) : SphereLinks o D L := by
  obtain ⟨hfin, A, Q, hAQ, hadm, hoA, hoQ, rfl⟩ := h
  obtain ⟨hcard, hempty⟩ := hadm D rfl
  intro x hxo hx
  have hA : ¬A ⊆ {x} := hx.1
  by_cases hQ : Q ⊆ {x}
  · -- the new vertex has the boundary of `A` as its link
    obtain rfl : Q = {x} := (subset_singleton_iff.1 hQ).resolve_left hAQ.nonempty_right.ne_empty
    have hxA : x ∉ A := disjoint_singleton_right.1 hAQ.disjoint
    refine ⟨A, ?_, ?_⟩
    · rw [card_singleton] at hcard
      have := hAQ.nonempty_left.card_pos
      omega
    suffices e : Pachner.link (Pachner.exchange K A {x}) {x} = Pachner.boundary A from
      e ▸ .refl
    ext t
    rw [Pachner.mem_link_exchange_of_subset hAQ hfin subset_rfl, sdiff_self, bot_eq_empty,
      union_empty, Pachner.mem_boundary]
    constructor
    · rintro ⟨hxt, hAt, hm⟩
      have hw := hempty (t \ A) disjoint_sdiff (hxt.mono_right sdiff_subset)
        (by rwa [union_sdiff_self_eq_union])
      exact ⟨sdiff_eq_empty_iff_subset.1 hw, fun hs => hAt (hs.trans subset_union_right)⟩
    · rintro ⟨htA, hAt⟩
      refine ⟨disjoint_singleton_left.2 fun h => hxA (htA h), fun hs => hAt fun y hy => ?_, ?_⟩
      · exact (mem_union.1 (hs hy)).resolve_left fun h => hxA (mem_singleton.1 h ▸ hy)
      · rw [union_eq_left.2 htA]
        exact hAQ.mem
  by_cases hm : {x} ∪ A ∈ K
  · -- the link has a move along the rest of the two simplices
    have hxAQ : x ∈ A ∪ Q := by
      by_contra hn
      rw [mem_union, not_or] at hn
      exact singleton_ne_empty x (hempty {x} (disjoint_singleton_right.2 hn.1)
        (disjoint_singleton_right.2 hn.2) (union_comm A {x} ▸ hm))
    have hx' : {x} ∈ K := hfin.mem_of_subset hm subset_union_left
    obtain ⟨Δ, hΔ, hch⟩ := hK x hxo hx'
    rw [Pachner.link_exchange hAQ hfin hQ]
    refine ⟨Δ, hΔ, hch.trans (Pachner.Chain.of_exchange (hfin.link hx')
      (hAQ.link hA hQ hm hfin) fun d hd => ?_)⟩
    obtain rfl := Option.mem_some.1 hd
    have hsum : (A \ {x}).card + (Q \ {x}).card = D := by
      rcases mem_union.1 hxAQ with hxA | hxQ
      · rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, card_erase_of_mem hxA,
          erase_eq_of_notMem (disjoint_left.1 hAQ.disjoint hxA)]
        have := card_pos.2 ⟨x, hxA⟩
        omega
      · rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, card_erase_of_mem hxQ,
          erase_eq_of_notMem (disjoint_right.1 hAQ.disjoint hxQ)]
        have := card_pos.2 ⟨x, hxQ⟩
        omega
    refine ⟨?_, fun w hAw hQw hw => ?_⟩
    · have := (sdiff_nonempty.2 hA).card_pos
      omega
    · have hxw : x ∉ w := fun hxw =>
        disjoint_singleton_left.1 hw.1 (mem_union_right _ hxw)
      have hout : ∀ {s : Finset V}, Disjoint (s \ {x}) w → Disjoint s w := fun hd =>
        disjoint_left.2 fun y hy hyw => disjoint_left.1 hd
          (mem_sdiff.2 ⟨hy, fun e => hxw (mem_singleton.1 e ▸ hyw)⟩) hyw
      refine hempty w (hout hAw) (hout hQw) (hfin.mem_of_subset hw.2 ?_)
      rw [← union_assoc, union_sdiff_self_eq_union]
      exact union_subset_union_left subset_union_right
  · rw [Pachner.link_exchange_of_not_mem hAQ hfin hQ hm]
    refine hK x hxo (hx.2.elim id fun h => absurd ?_ hm)
    rw [union_comm]
    exact hAQ.union_mem' hQ h

/-- Chains of moves keep spherical links. -/
theorem Moves.sphereLinks (h : Moves o D K L) (hK : SphereLinks o D K) : SphereLinks o D L := by
  induction h with
  | refl => exact hK
  | tail _ hstep ih => exact hstep.sphereLinks ih

/-- Renaming keeps spherical links. -/
theorem SphereLinks.rename (h : SphereLinks o D K) (π : Equiv.Perm V) :
    SphereLinks (π o) D (Pachner.rename π K) := by
  intro x hxo hx
  obtain ⟨y, rfl⟩ := π.surjective x
  rw [Pachner.rename, ← image_singleton, (image_injective π.injective).mem_set_image] at hx
  rw [← image_singleton, Pachner.link_rename]
  exact (h y (fun e => hxo (congrArg π e)) hx).rename π

/-- A face with a vertex other than `o` has at most `D` vertices. -/
theorem SphereLinks.card_le (h : SphereLinks o D K) (hK : Pachner.IsFiniteComplex K)
    (hD : 0 < D) {t : Finset V} (ht : t ∈ K) {x : V} (hxt : x ∈ t) (hxo : x ≠ o) :
    t.card ≤ D := by
  have hm : t.erase x ∈ Pachner.link K {x} :=
    ⟨disjoint_singleton_left.2 (notMem_erase x t),
      by rwa [← insert_eq, insert_erase hxt]⟩
  have hle := (h x hxo (hK.mem_of_subset ht (singleton_subset_iff.2 hxt))).card_le hm
  rw [card_erase_of_mem hxt] at hle
  omega

/-- A nonempty face without `o` has a sphere as its link. -/
theorem SphereLinks.isSphere_link (h : SphereLinks o D K) (hK : Pachner.IsFiniteComplex K)
    (hD : 0 < D) {X : Finset V} (hX : X.Nonempty) (hoX : o ∉ X) (hXK : X ∈ K) :
    X.card ≤ D ∧ Pachner.IsSphere (D - X.card) (Pachner.link K X) := by
  induction hX using Finset.Nonempty.cons_induction with
  | singleton x =>
    rw [mem_singleton] at hoX
    exact ⟨(card_singleton x).le.trans hD,
      by rw [card_singleton]; exact h x (Ne.symm hoX) hXK⟩
  | cons y s hys hs ih =>
    rw [cons_eq_insert] at hXK hoX ⊢
    rw [mem_insert, not_or] at hoX
    obtain ⟨hle, hsph⟩ := ih hoX.2 (hK.mem_of_subset hXK (subset_insert _ _))
    have hy : {y} ∈ Pachner.link K s :=
      ⟨disjoint_singleton_right.2 hys, by rwa [union_comm, ← insert_eq]⟩
    have h1 := hsph.card_le hy
    rw [card_singleton] at h1
    rw [card_insert_of_notMem hys]
    refine ⟨by omega, ?_⟩
    have h2 := hsph.hasSphereLinks y hy
    rw [Pachner.link_link K (disjoint_singleton_right.2 hys), union_comm, ← insert_eq] at h2
    rwa [Nat.sub_add_eq]

end DefectTQFT.Away

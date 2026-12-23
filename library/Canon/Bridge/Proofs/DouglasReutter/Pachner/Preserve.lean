/-
Bistellar steps keep the spherical links of singular combinatorial manifolds.
-/
import Canon.Bridge.Proofs.DouglasReutter.Pachner.GoodFacets

/-!
# Bistellar steps keep singular combinatorial manifolds

A bistellar move of dimension four changes the link of a vertex by a move of dimension three or
makes it the boundary of a simplex.  So if the vertex links have spherical links before an
oriented bistellar step they have them after it, and every oriented complex along a chain of
steps from a singular combinatorial manifold is a good complex.

* `Pachner.exists_exchange_of_isBistellarMoveOfDim`: moves as admissible exchanges.
* `DouglasReutter.SingularPachner.HasSphereVertexLinks.of_step`: one step.
* `DouglasReutter.SingularPachner.hasSphereVertexLinks_of_reflTransGen`: chains of steps.
-/

open Finset

namespace Pachner

variable {V : Type*} [DecidableEq V]

/-- A bistellar move of dimension `n` is an admissible exchange on `n + 2` vertices. -/
theorem exists_exchange_of_isBistellarMoveOfDim {n : ℕ} {K L : PreAbstractSimplicialComplex V}
    (h : PreAbstractSimplicialComplex.IsBistellarMoveOfDim n K L) :
    ∃ A Q, IsExchange (augment K) A Q ∧ IsAdmissible (some (n + 1)) (augment K) A Q ∧
      augment L = exchange (augment K) A Q := by
  obtain ⟨A, Q, ⟨hA, hQ, hd, hQK, hlk⟩, hc, rfl⟩ :=
    PreAbstractSimplicialComplex.isBistellarMoveOfDim_iff.1 h
  have hAne := (K.isRelLowerSet_faces hA).1
  have hface : ∀ t, A ∪ t ∈ augment K → A ∪ t ∈ K.faces := fun t ht =>
    (mem_augment_iff_of_nonempty (hAne.mono subset_union_left)).1 ht
  -- a face at `A` lies in `A ∪ Q`
  have hsub : ∀ t, A ∪ t \ Q ∈ augment K → t ⊆ A ∪ Q := by
    intro t ht x hx
    by_contra hn
    rw [mem_union, not_or] at hn
    have hne : ((t \ A) \ Q).Nonempty := ⟨x, mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx, hn.1⟩, hn.2⟩⟩
    have hm := (K.isRelLowerSet_faces (hface _ ht)).2
      (union_subset_union_right (sdiff_subset_sdiff sdiff_subset subset_rfl) :
        A ∪ (t \ A) \ Q ⊆ A ∪ t \ Q) (hne.mono subset_union_right)
    have hs := (hlk _ hne (disjoint_sdiff.mono_right sdiff_subset)).1 hm
    obtain ⟨y, hy⟩ := hne
    exact (mem_sdiff.1 hy).2 (hs.subset hy)
  refine ⟨A, Q, ⟨hAne, hQ, hd, Or.inr hA, ?_, fun t hdt hQt hm => ?_⟩,
    fun e he => ⟨?_, fun w hAw hQw hm => ?_⟩, ?_⟩
  · rintro (h0 | hQ')
    exacts [hQ.ne_empty h0, hQK hQ']
  · rcases t.eq_empty_or_nonempty with rfl | hne
    · rw [union_empty]
      exact Or.inr hA
    refine Or.inr ((hlk t hne hdt).2 ⟨fun x hx => ?_, hQt⟩)
    exact (mem_union.1 (hsub t hm hx)).resolve_left (disjoint_right.1 hdt hx)
  · obtain rfl : n + 1 = e := Option.mem_some.1 he
    omega
  · by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    exact disjoint_right.1 hQw hx (((hlk w ⟨x, hx⟩ hAw).1 (hface w hm)).subset hx)
  · have hA' : ∀ t, t ⊆ A ∪ Q → A ∪ t \ Q = A := fun t ht => union_eq_left.2 fun x hx =>
      (mem_union.1 (ht (mem_sdiff.1 hx).1)).resolve_right (mem_sdiff.1 hx).2
    ext t
    rw [mem_exchange, mem_augment, mem_augment]
    constructor
    · rintro (rfl | ⟨ht, hAt⟩ | ⟨-, hsubt, hAt⟩)
      · exact ⟨fun hs => hAne.ne_empty (subset_empty.1 hs), Or.inl (Or.inl rfl)⟩
      · exact ⟨hAt, Or.inl (Or.inr ht)⟩
      · exact ⟨hAt, Or.inr (by rw [hA' t hsubt]; exact Or.inr hA)⟩
    · rintro ⟨hAt, (rfl | ht) | ht⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ht, hAt⟩)
      · obtain rfl | hne := t.eq_empty_or_nonempty
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hne, hsub t ht, hAt⟩)

/-- A step keeps the spherical links of the links of the vertices. -/
theorem Step.hasSphereLinks_link {D : ℕ} {K L : Set (Finset V)} (h : Step (some (D + 1)) K L)
    (hK : ∀ x, {x} ∈ K → HasSphereLinks D (link K {x})) :
    ∀ x, {x} ∈ L → HasSphereLinks D (link L {x}) := by
  obtain ⟨hfin, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := h
  · obtain ⟨hcard, hempty⟩ := hadm (D + 1) rfl
    intro x hx
    have hA : ¬A ⊆ {x} := hx.1
    by_cases hQ : Q ⊆ {x}
    · have hQx : Q = {x} :=
        (subset_singleton_iff.1 hQ).resolve_left hAQ.nonempty_right.ne_empty
      have hA' : A.card = D + 1 := by
        rw [hQx, card_singleton] at hcard
        omega
      suffices e : link (exchange K A Q) {x} = boundary A from
        e ▸ (isSphere_boundary hA').hasSphereLinks
      have hxA : x ∉ A := fun hxA =>
        disjoint_left.1 hAQ.disjoint hxA (hQx ▸ mem_singleton_self x)
      ext t
      rw [mem_link_exchange_of_subset hAQ hfin hQ, hQx, sdiff_self, bot_eq_empty, union_empty,
        mem_boundary]
      constructor
      · rintro ⟨hxt, hAt, hm⟩
        have hw := hempty (t \ A) disjoint_sdiff (hQx ▸ hxt.mono_right sdiff_subset)
          (by rwa [union_sdiff_self_eq_union])
        exact ⟨sdiff_eq_empty_iff_subset.1 hw, fun hs => hAt (hs.trans subset_union_right)⟩
      · rintro ⟨htA, hAt⟩
        refine ⟨disjoint_singleton_left.2 fun h => hxA (htA h), fun hs => hAt fun y hy => ?_, ?_⟩
        · exact (mem_union.1 (hs hy)).resolve_left fun h => hxA (mem_singleton.1 h ▸ hy)
        · rw [union_eq_left.2 htA]
          exact hAQ.mem
    by_cases hm : {x} ∪ A ∈ K
    · have hxK : {x} ∈ K := hfin.mem_of_subset hm subset_union_left
      rw [link_exchange hAQ hfin hQ]
      refine Chain.hasSphereLinks (Chain.of_exchange (hfin.link hxK) (hAQ.link hA hQ hm hfin)
        fun d hd => ?_) (hK x hxK)
      obtain rfl := Option.mem_some.1 hd
      have hxAQ : x ∈ A ∪ Q := by
        by_contra hn
        rw [mem_union, not_or] at hn
        exact singleton_ne_empty x (hempty {x} (disjoint_singleton_right.2 hn.1)
          (disjoint_singleton_right.2 hn.2) (union_comm A {x} ▸ hm))
      refine ⟨?_, fun w hAw hQw hw => ?_⟩
      · rcases mem_union.1 hxAQ with hxA | hxQ
        · rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, card_erase_of_mem hxA,
            erase_eq_of_notMem (disjoint_left.1 hAQ.disjoint hxA)]
          have := card_pos.2 ⟨x, hxA⟩
          omega
        · rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, card_erase_of_mem hxQ,
            erase_eq_of_notMem (disjoint_right.1 hAQ.disjoint hxQ)]
          have := card_pos.2 ⟨x, hxQ⟩
          omega
      · have hxw : x ∉ w := fun hxw =>
          disjoint_singleton_left.1 hw.1 (mem_union_right _ hxw)
        refine hempty w (disjoint_left.2 fun y hy hyw => ?_)
          (disjoint_left.2 fun y hy hyw => ?_) (hfin.mem_of_subset hw.2 ?_)
        · exact disjoint_left.1 hAw
            (mem_sdiff.2 ⟨hy, fun e => hxw (mem_singleton.1 e ▸ hyw)⟩) hyw
        · exact disjoint_left.1 hQw
            (mem_sdiff.2 ⟨hy, fun e => hxw (mem_singleton.1 e ▸ hyw)⟩) hyw
        · rw [← union_assoc, union_sdiff_self_eq_union]
          exact union_subset_union_left subset_union_right
    · rw [link_exchange_of_not_mem hAQ hfin hQ hm]
      refine hK x (hx.2.elim id fun h => absurd ?_ hm)
      rw [union_comm]
      exact hAQ.union_mem' hQ h
  · intro x hx
    obtain ⟨y, rfl⟩ := π.surjective x
    have hy : {y} ∈ K := by
      rwa [Pachner.rename, ← image_singleton, (image_injective π.injective).mem_set_image] at hx
    rw [← image_singleton, link_rename]
    exact (Chain.of_rename (hfin.link hy) π).hasSphereLinks (hK y hy)

end Pachner

namespace DouglasReutter.SingularPachner

open Canon AbstractSimplicialComplex

/-- The vertex links of an oriented complex, read in `ℕ`, have spherical links of dimension
three. -/
def HasSphereVertexLinks (x : OrientedComplex) : Prop :=
  ∀ v, {v} ∈ _root_.Pachner.rename (Fin.val : Fin x.1 → ℕ) (Stellar.baseFaces x.2.1) →
    _root_.Pachner.HasSphereLinks 4 (_root_.Pachner.link
      (_root_.Pachner.rename (Fin.val : Fin x.1 → ℕ) (Stellar.baseFaces x.2.1)) {v})

/-- Singular combinatorial manifolds have spherical links of this kind. -/
theorem hasSphereVertexLinks_of_isSingularCombinatorialManifold {x : OrientedComplex}
    (h : x.2.1.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4) :
    HasSphereVertexLinks x :=
  hasSphereLinks_link_of_isSingularCombinatorialManifold h

/-- An oriented complex with such links is a good complex. -/
theorem HasSphereVertexLinks.isGoodComplex {x : OrientedComplex} (h : HasSphereVertexLinks x) :
    IsGoodComplex (_root_.Pachner.rename (Fin.val : Fin x.1 → ℕ) (Stellar.baseFaces x.2.1)) :=
  isGoodComplex_of_hasSphereLinks
    ((_root_.Pachner.isFiniteComplex_augment (Set.toFinite _)).rename _) h

/-- **An oriented bistellar step keeps the spherical links.** -/
theorem HasSphereVertexLinks.of_step {x y : OrientedComplex} (h : HasSphereVertexLinks x)
    (hxy : IsOrientedBistellarStep x y) : HasSphereVertexLinks y := by
  classical
  obtain ⟨φ, ψ, hstep, -⟩ := hxy
  -- an injection of the vertices agrees with a permutation of `ℕ`
  have perm : ∀ {n : ℕ} (χ : Fin n ↪ ℕ), ∃ π : Equiv.Perm ℕ, ∀ i : Fin n, π i = χ i :=
      fun {n} χ => by
    obtain ⟨π, hπ⟩ := _root_.Pachner.exists_perm_eqOn (S := (Finset.univ : Finset (Fin n)))
      (f := Fin.val) (g := χ) Fin.val_injective.injOn χ.injective.injOn
    exact ⟨π, fun i => hπ i (Finset.mem_univ i)⟩
  have key : ∀ (z : OrientedComplex) (χ : Fin z.1 ↪ ℕ) (π : Equiv.Perm ℕ),
      (∀ i : Fin z.1, π i = χ i) →
      _root_.Pachner.augment (z.2.1.toPreAbstractSimplicialComplex.map χ) =
        _root_.Pachner.rename π
          (_root_.Pachner.rename (Fin.val : Fin z.1 → ℕ) (Stellar.baseFaces z.2.1)) := by
    intro z χ π hπ
    rw [_root_.Pachner.augment_map, _root_.Pachner.rename_rename,
      show π ∘ (Fin.val : Fin z.1 → ℕ) = χ from funext hπ]
    rfl
  have hfin : ∀ z : OrientedComplex, _root_.Pachner.IsFiniteComplex
      (_root_.Pachner.rename (Fin.val : Fin z.1 → ℕ) (Stellar.baseFaces z.2.1)) := fun z =>
    (_root_.Pachner.isFiniteComplex_augment (Set.toFinite _)).rename _
  obtain ⟨π, hπ⟩ := perm φ
  obtain ⟨π', hπ'⟩ := perm ψ
  -- the step is a move between the renamed complexes
  have hx : ∀ v, {v} ∈ _root_.Pachner.augment (x.2.1.toPreAbstractSimplicialComplex.map φ) →
      _root_.Pachner.HasSphereLinks 4 (_root_.Pachner.link
        (_root_.Pachner.augment (x.2.1.toPreAbstractSimplicialComplex.map φ)) {v}) := by
    rw [key x φ π hπ]
    exact _root_.Pachner.Step.hasSphereLinks_link ⟨hfin x, Or.inr ⟨π, rfl⟩⟩ h
  have hy : ∀ v, {v} ∈ _root_.Pachner.augment (y.2.1.toPreAbstractSimplicialComplex.map ψ) →
      _root_.Pachner.HasSphereLinks 4 (_root_.Pachner.link
        (_root_.Pachner.augment (y.2.1.toPreAbstractSimplicialComplex.map ψ)) {v}) := by
    rcases hstep with he | hmove
    · exact he ▸ hx
    · obtain ⟨A, Q, hAQ, hadm, he⟩ :=
        _root_.Pachner.exists_exchange_of_isBistellarMoveOfDim hmove
      rw [he]
      refine _root_.Pachner.Step.hasSphereLinks_link ⟨?_, Or.inl ⟨A, Q, hAQ, hadm, rfl⟩⟩ hx
      rw [key x φ π hπ]
      exact (hfin x).rename π
  -- renaming back
  have hback := _root_.Pachner.Step.hasSphereLinks_link (D := 4)
    (L := _root_.Pachner.rename π'.symm
      (_root_.Pachner.augment (y.2.1.toPreAbstractSimplicialComplex.map ψ)))
    ⟨key y ψ π' hπ' ▸ (hfin y).rename π', Or.inr ⟨π'.symm, rfl⟩⟩ hy
  rw [key y ψ π' hπ', _root_.Pachner.rename_rename, Equiv.symm_comp_self] at hback
  simpa only [HasSphereVertexLinks, _root_.Pachner.rename, Finset.image_id, Set.image_id'] using
    hback

/-- **Chains of steps keep the spherical links.** -/
theorem hasSphereVertexLinks_of_reflTransGen {x y : OrientedComplex}
    (h : HasSphereVertexLinks x) (hxy : Relation.ReflTransGen IsOrientedBistellarStep x y) :
    HasSphereVertexLinks y := by
  induction hxy with
  | refl => exact h
  | tail _ hs ih => exact ih.of_step hs

end DouglasReutter.SingularPachner

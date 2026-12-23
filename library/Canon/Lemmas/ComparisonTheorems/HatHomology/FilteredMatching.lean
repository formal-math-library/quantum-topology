/-
Chain maps of filtered complexes with a matching by units, and the homology of the parts.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedComplex
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.HomogeneousMap

/-!
# Filtered chain maps with matchings

Let the basis vectors of a free module with an endomorphism carry degrees and levels, where the
endomorphism lowers the degrees by one and does not raise the levels.  The vectors whose levels lie
in an order-connected set of integers are a part of the complex, a subquotient.  A chain map that
keeps the degrees, does not raise the levels and is matched by units between vectors of one level is
bijective in the homology of every such part.

## Main definitions

* `ComparisonTheorems.HatHomology.partHomology d T M n`: the homology of the part of `d` on `T` in degree
  `n`.
* `ComparisonTheorems.HatHomology.IsFilteredMap k F S M A S' M' A'`: the map `F` lowers the degrees by `k`
  and does not raise the levels.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_partHomology_equiv_of_matching`: matched maps.
* `ComparisonTheorems.HatHomology.nonempty_levels_equiv_of_matching`: matched filtered maps.
* `ComparisonTheorems.HatHomology.nonempty_levels_equiv_of_triangular`: triangular filtered maps.
-/

open Finsupp
open FarFloer.Sutured (restrictMap restrictMap_single restrictMap_comp)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {R : Type*} [CommRing R] {X Y E : Type*}

/-- The homology, in degree `n`, of the part of the endomorphism `d` on the set `T` of basis
vectors. -/
abbrev partHomology (d : (X →₀ R) →ₗ[R] (X →₀ R)) (T : Set X) (M : X → ℤ) (n : ℤ) : Type _ :=
  supportedHomology (restrictMap T T d) {x : ↥T | M x = n} {x : ↥T | M x = n + 1}

variable {d : (X →₀ R) →ₗ[R] (X →₀ R)} {d' : (Y →₀ R) →ₗ[R] (Y →₀ R)}
  {F : (X →₀ R) →ₗ[R] (Y →₀ R)} {T : Set X} {T' : Set Y}

/-- **Matched maps of parts.**  Let no path of two non-zero entries leave the two sets and come
back.  Then a chain map with a matching by units that respects the sets gives one homology of the
parts in every degree. -/
theorem nonempty_partHomology_equiv_of_matching [Finite X] [Finite E] (hd : d ∘ₗ d = 0)
    (hd' : d' ∘ₗ d' = 0) (hF : F ∘ₗ d = d' ∘ₗ F) (e : X ⊕ (E ⊕ E) ≃ Y)
    (unit : ∀ x, IsUnit (F (single x 1) (e (.inl x))))
    (unit' : ∀ i, IsUnit (d' (single (e (.inr (.inl i))) 1) (e (.inr (.inr i)))))
    (acyclic : ∀ p : X ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
      Sum.elim (fun x => F (single x 1)) (fun i => d' (single (e (.inr (.inl i))) 1)) p
        (e (Sum.map id Sum.inr q)) ≠ 0) p p)
    (he : ∀ x, x ∈ T ↔ e (.inl x) ∈ T')
    (hE : ∀ i, e (.inr (.inl i)) ∈ T' ↔ e (.inr (.inr i)) ∈ T')
    (hT : ∀ x ∈ T, ∀ y, ∀ z ∈ T, d (single x 1) y ≠ 0 → d (single y 1) z ≠ 0 → y ∈ T)
    (hT' : ∀ x ∈ T', ∀ y, ∀ z ∈ T', d' (single x 1) y ≠ 0 → d' (single y 1) z ≠ 0 → y ∈ T')
    (hdF : ∀ x ∈ T, ∀ y, ∀ z ∈ T', d (single x 1) y ≠ 0 → F (single y 1) z ≠ 0 → y ∈ T)
    (hFd : ∀ x ∈ T, ∀ y, ∀ z ∈ T', F (single x 1) y ≠ 0 → d' (single y 1) z ≠ 0 → y ∈ T')
    {M : X → ℤ} {M' : Y → ℤ}
    (hM : ∀ x ∈ T, ∀ y ∈ T, d (single x 1) y ≠ 0 → M y = M x - 1)
    (hM' : ∀ x ∈ T', ∀ y ∈ T', d' (single x 1) y ≠ 0 → M' y = M' x - 1)
    (hFM : ∀ x ∈ T, ∀ y ∈ T', F (single x 1) y ≠ 0 → M' y = M x) (n : ℤ) :
    Nonempty (partHomology d T M n ≃ₗ[R] partHomology d' T' M' n) := by
  let E' := {i // e (.inr (.inl i)) ∈ T'}
  let g : ↥T ⊕ (E' ⊕ E') → ↥T' := Sum.elim (fun x => ⟨e (.inl x), (he x).1 x.2⟩)
    (Sum.elim (fun i => ⟨e (.inr (.inl i)), i.2⟩) fun i => ⟨e (.inr (.inr i)), (hE i).1 i.2⟩)
  have hg : Function.Bijective g := by
    refine ⟨?_, fun ⟨y, hy⟩ => ?_⟩
    · rintro (x | i | i) (y | j | j) h <;>
        simpa [g, E', Subtype.ext_iff] using congrArg Subtype.val h
    · obtain ⟨x | i | i, rfl⟩ := e.surjective y
      exacts [⟨.inl ⟨x, (he x).2 hy⟩, rfl⟩, ⟨.inr (.inl ⟨i, hy⟩), rfl⟩,
        ⟨.inr (.inr ⟨i, (hE i).2 hy⟩), rfl⟩]
  have hd₀ : restrictMap T T d ∘ₗ restrictMap T T d = 0 := by
    rw [← restrictMap_comp d d hT, hd]
    simp [restrictMap]
  have hd₀' : restrictMap T' T' d' ∘ₗ restrictMap T' T' d' = 0 := by
    rw [← restrictMap_comp d' d' hT', hd']
    simp [restrictMap]
  have hcomm : restrictMap T T' F ∘ₗ restrictMap T T d =
      restrictMap T' T' d' ∘ₗ restrictMap T T' F := by
    rw [← restrictMap_comp d F hdF, ← restrictMap_comp F d' hFd, hF]
  obtain ⟨hi, hs⟩ := FarFloer.Signs.bijective_homology_of_matching hd₀ hd₀' hcomm
    (Equiv.ofBijective g hg) (fun x => by simpa [restrictMap_single, g] using unit x.1)
    (fun i => by simpa [restrictMap_single, g] using unit' i.1) fun p hp =>
      acyclic (Sum.map Subtype.val Subtype.val p) (hp.lift _ fun p q h =>
        ⟨fun hpq => h.1 (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩ hpq), by
          rcases p with p | p <;> rcases q with q | q <;>
            simpa [restrictMap_single, g] using h.2⟩)
  have := FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_of_homogeneous
    (N := fun x : ↥T => M x) (N' := fun y : ↥T' => M' y) (c := 0) (e := 1)
    (d := restrictMap T T d) (d' := restrictMap T' T' d') (f := restrictMap T T' F)
    (fun x y hy => hM x x.2 y y.2 (by simpa [restrictMap_single] using hy))
    (fun x y hy => hM' x x.2 y y.2 (by simpa [restrictMap_single] using hy))
    (fun x y hy => (hFM x x.2 y y.2 (by simpa [restrictMap_single] using hy)).trans
      (add_zero _).symm) hcomm hi hs n
  rwa [add_zero] at this

/-- The map `F` is *filtered* for the degrees `M`, `M'` and the levels `A`, `A'` on the sets `S`,
`S'`: its entries join no vector of one set to one outside the other, and between the sets they
lower the degrees by `k` and do not raise the levels. -/
def IsFilteredMap (k : ℤ) (F : (X →₀ R) →ₗ[R] (Y →₀ R)) (S : Set X) (M A : X → ℤ) (S' : Set Y)
    (M' A' : Y → ℤ) : Prop :=
  ∀ x y, F (single x 1) y ≠ 0 → (x ∈ S ↔ y ∈ S') ∧ (x ∈ S → M' y = M x - k ∧ A' y ≤ A x)

variable {S : Set X} {M A : X → ℤ} {S' : Set Y} {M' A' : Y → ℤ}

/-- **Matched filtered maps.**  A filtered chain map whose matched pairs have one level each gives
one homology of all vectors with levels in an order-connected set. -/
theorem nonempty_levels_equiv_of_matching [Nontrivial R] [Finite X] [Finite E] (hd : d ∘ₗ d = 0)
    (hd' : d' ∘ₗ d' = 0) (hF : F ∘ₗ d = d' ∘ₗ F) (e : X ⊕ (E ⊕ E) ≃ Y)
    (unit : ∀ x, IsUnit (F (single x 1) (e (.inl x))))
    (unit' : ∀ i, IsUnit (d' (single (e (.inr (.inl i))) 1) (e (.inr (.inr i)))))
    (acyclic : ∀ p : X ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
      Sum.elim (fun x => F (single x 1)) (fun i => d' (single (e (.inr (.inl i))) 1)) p
        (e (Sum.map id Sum.inr q)) ≠ 0) p p)
    (hdS : IsFilteredMap 1 d S M A S M A) (hdS' : IsFilteredMap 1 d' S' M' A' S' M' A')
    (hFS : IsFilteredMap 0 F S M A S' M' A') (he : ∀ x ∈ S, A x ≤ A' (e (.inl x)))
    (hE : ∀ i, e (.inr (.inl i)) ∈ S' → A' (e (.inr (.inl i))) ≤ A' (e (.inr (.inr i))))
    {U : Set ℤ} (hU : U.OrdConnected) (n : ℤ) :
    Nonempty (partHomology d {x | x ∈ S ∧ A x ∈ U} M n ≃ₗ[R]
      partHomology d' {y | y ∈ S' ∧ A' y ∈ U} M' n) := by
  have key : ∀ {i j k : ℤ}, i ∈ U → k ∈ U → j ≤ i → k ≤ j → j ∈ U := fun hi hk h h' =>
    hU.out hk hi ⟨h', h⟩
  refine nonempty_partHomology_equiv_of_matching (T := {x | x ∈ S ∧ A x ∈ U})
    (T' := {y | y ∈ S' ∧ A' y ∈ U}) hd hd' hF e unit unit' acyclic (fun x => ?_) (fun i => ?_)
    (fun x hx y z hz h h' => have h1 := hdS x y h; have hy := h1.1.1 hx.1
      ⟨hy, key hx.2 hz.2 (h1.2 hx.1).2 ((hdS y z h').2 hy).2⟩)
    (fun x hx y z hz h h' => have h1 := hdS' x y h; have hy := h1.1.1 hx.1
      ⟨hy, key hx.2 hz.2 (h1.2 hx.1).2 ((hdS' y z h').2 hy).2⟩)
    (fun x hx y z hz h h' => have h1 := hdS x y h; have hy := h1.1.1 hx.1
      ⟨hy, key hx.2 hz.2 (h1.2 hx.1).2 ((hFS y z h').2 hy).2⟩)
    (fun x hx y z hz h h' => have h1 := hFS x y h; have hy := h1.1.1 hx.1
      ⟨hy, key hx.2 hz.2 (h1.2 hx.1).2 ((hdS' y z h').2 hy).2⟩)
    (fun x hx y _ h => ((hdS x y h).2 hx.1).1) (fun x hx y _ h => ((hdS' x y h).2 hx.1).1)
    (fun x hx y _ h => by simpa using ((hFS x y h).2 hx.1).1) n
  · obtain ⟨h1, h2⟩ := hFS x _ (unit x).ne_zero
    refine ⟨fun h => ⟨h1.1 h.1, ?_⟩, fun h => ⟨h1.2 h.1, ?_⟩⟩
    · rw [← (he x h.1).antisymm (h2 h.1).2]
      exact h.2
    · rw [(he x (h1.2 h.1)).antisymm (h2 (h1.2 h.1)).2]
      exact h.2
  · obtain ⟨h1, h2⟩ := hdS' _ _ (unit' i).ne_zero
    refine ⟨fun h => ⟨h1.1 h.1, ?_⟩, fun h => ⟨h1.2 h.1, ?_⟩⟩
    · rw [← (hE i h.1).antisymm (h2 h.1).2]
      exact h.2
    · rw [(hE i (h1.2 h.1)).antisymm (h2 (h1.2 h.1)).2]
      exact h.2

/-- **Triangular filtered maps.**  A filtered chain map with units at the pairs of a bijection that
keeps the levels, and no cycles of other entries, gives one homology of all vectors with levels in
an order-connected set. -/
theorem nonempty_levels_equiv_of_triangular [Nontrivial R] [Finite X] (hd : d ∘ₗ d = 0)
    (hd' : d' ∘ₗ d' = 0) (hF : F ∘ₗ d = d' ∘ₗ F) (e : X ≃ Y)
    (unit : ∀ x, IsUnit (F (single x 1) (e x)))
    (acyclic : ∀ x, ¬ Relation.TransGen (fun x y => x ≠ y ∧ F (single x 1) (e y) ≠ 0) x x)
    (hdS : IsFilteredMap 1 d S M A S M A) (hdS' : IsFilteredMap 1 d' S' M' A' S' M' A')
    (hFS : IsFilteredMap 0 F S M A S' M' A') (he : ∀ x ∈ S, A x ≤ A' (e x))
    {U : Set ℤ} (hU : U.OrdConnected) (n : ℤ) :
    Nonempty (partHomology d {x | x ∈ S ∧ A x ∈ U} M n ≃ₗ[R]
      partHomology d' {y | y ∈ S' ∧ A' y ∈ U} M' n) := by
  refine nonempty_levels_equiv_of_matching (E := Empty) hd hd' hF ((Equiv.sumEmpty X _).trans e)
    unit (fun i => i.elim) (fun p hp => ?_) hdS hdS' hFS he (fun i => i.elim) hU n
  obtain ⟨x, rfl⟩ := (Equiv.sumEmpty X Empty).symm.surjective p
  refine acyclic x (hp.lift (Equiv.sumEmpty X Empty) ?_)
  rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) ⟨h, h'⟩
  exact ⟨fun hab => h (congrArg Sum.inl hab), h'⟩

end ComparisonTheorems.HatHomology

end

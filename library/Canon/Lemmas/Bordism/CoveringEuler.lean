/-
The Euler characteristic of a finite covering of a two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.MorseCovering
import Canon.Lemmas.Bordism.SlicingEuler
import Canon.Lemmas.Bordism.SurfaceType

/-!
# The Euler characteristic of a finite covering of a bordism

A finite covering of a compact surface multiplies the Euler characteristic by the number of
sheets (the formula of Riemann and Hurwitz without branch points).  For two-dimensional bordisms
the Euler characteristic is read off the critical points of a Morse function: for every Morse
function normalised along the collars, the number of the critical points of index `0` or `2`
minus the number of those of index `1` is the sum of `2 - 2 g - n` over the components, `g` the
genus and `n` the number of the boundary circles of the component.  A Morse function on the base
lifts along the covering; the critical points of the lift are the points over the critical
points of the function, with the same indices, and every fibre has as many points as the
covering has sheets.

## Main results

* `Nat.card_preimage_of_forall_card_fiber`: the preimage of a finite set under a map all of
  whose fibres have `m` elements.
* `BordismB.AdaptedMorseFunction.Slicing.card_slab_index_eq`: in a slicing, the slabs with a
  critical point of a given index correspond to the critical points of that index.
* `BordismB.IsMorseOn.card_index_zero_add_card_index_two_sub`: the Euler characteristic of a
  two-dimensional bordism from the critical points of any Morse function.
* `BordismB.sum_euler_of_covering`: the Euler characteristic of an `m`-sheeted covering of a
  two-dimensional bordism is `m` times that of the bordism.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

/-- If every fibre of a map has `m` elements, the preimage of a finite set `S` has `m` times as
many elements as `S`. -/
theorem Nat.card_preimage_of_forall_card_fiber {α β : Type*} {π : α → β} {m : ℕ}
    (hm : ∀ x, Nat.card (π ⁻¹' {x}) = m) {S : Set β} (hS : S.Finite) :
    Nat.card (π ⁻¹' S) = m * Nat.card S := by
  classical
  have := hS.fintype
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [zero_mul]
    by_contra hne
    obtain ⟨⟨x', hx'⟩, hfin⟩ := Nat.card_ne_zero.1 hne
    have hsub : π ⁻¹' {π x'} ⊆ π ⁻¹' S := fun y hy => by
      rw [mem_preimage, mem_singleton_iff.1 hy]
      exact hx'
    have hfin' : (π ⁻¹' {π x'}).Finite := (Set.toFinite (π ⁻¹' S)).subset hsub
    have := hfin'.to_subtype
    exact Nat.card_ne_zero.2 ⟨⟨⟨x', rfl⟩⟩, this⟩ (hm _)
  · have hfib : ∀ x, Finite (π ⁻¹' {x}) := fun x =>
      Nat.finite_of_card_ne_zero (by rw [hm]; exact hpos.ne')
    let e : π ⁻¹' S ≃ Σ y : S, π ⁻¹' {y.1} :=
      { toFun := fun x => ⟨⟨π x.1, x.2⟩, ⟨x.1, rfl⟩⟩
        invFun := fun z => ⟨z.2.1, by
          have h : π z.2.1 = z.1.1 := z.2.2
          rw [mem_preimage, h]
          exact z.1.2⟩
        left_inv := fun x => rfl
        right_inv := by
          rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
          obtain rfl : π x = y := hx
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun y _ => hm y.1, Finset.sum_const,
      Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

variable {M N M' N' : ClosedOrientedManifold 1}

namespace AdaptedMorseFunction.Slicing

variable {W : BordismB M N} {f : AdaptedMorseFunction W} {p q : ℕ}
  {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents N.carrier}
  (s : f.Slicing oin oout)

/-- In a slicing of an adapted Morse function, the slabs with a critical point of index `k`
correspond to the critical points of index `k`: every critical point lies in one slab, strictly
between its two levels, and a slab contains at most one critical point. -/
theorem card_slab_index_eq (k : ℕ) :
    Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = k} =
      Nat.card {x : W.carrier // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = k} := by
  classical
  -- a critical point in a slab lies strictly between its levels
  have hI : ∀ (i : Fin s.slabs) (z : W.carrier), Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun z →
      z ∈ s.slab i → f.toFun z ∈ Ioo (s.level i.castSucc) (s.level i.succ) := fun i z hz hzs =>
    ⟨lt_of_le_of_ne hzs.1 (s.regular z hz _).symm, lt_of_le_of_ne hzs.2 (s.regular z hz _)⟩
  -- the open intervals of two different slabs are disjoint
  have hdisj : ∀ (i j : Fin s.slabs) (t : ℝ), t ∈ Ioo (s.level i.castSucc) (s.level i.succ) →
      t ∈ Ioo (s.level j.castSucc) (s.level j.succ) → i = j := by
    have key : ∀ (i j : Fin s.slabs) (t : ℝ), t ∈ Ioo (s.level i.castSucc) (s.level i.succ) →
        t ∈ Ioo (s.level j.castSucc) (s.level j.succ) → ¬ i < j := by
      intro i j t hi hj hij
      have h1 : i.succ ≤ j.castSucc := by
        rw [Fin.le_def]
        simpa using Nat.succ_le_of_lt (Fin.lt_def.1 hij)
      have h2 : s.level i.succ ≤ s.level j.castSucc := s.strictMono_level.monotone h1
      exact hi.2.not_ge (h2.trans hj.1.le)
    intro i j t hi hj
    exact le_antisymm (not_lt.1 (key j i t hj hi)) (not_lt.1 (key i j t hi hj))
  refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨i.2.choose, i.2.choose_spec.1,
    i.2.choose_spec.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hx : hi.choose = hj.choose := congrArg Subtype.val hij
    refine Subtype.ext (hdisj i j (f.toFun hi.choose) hi.choose_spec.2.1 ?_)
    rw [hx]
    exact hj.choose_spec.2.1
  · rintro ⟨x, hx, hk⟩
    obtain ⟨i, hi⟩ := s.exists_mem_slab x
    have hex : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = k := ⟨x, hx, hI i x hx hi, hk⟩
    refine ⟨⟨i, hex⟩, Subtype.ext ?_⟩
    exact s.eq_of_isCriticalPoint_of_mem_slab i hex.choose_spec.1 hx
      (Ioo_subset_Icc_self hex.choose_spec.2.1) hi

end AdaptedMorseFunction.Slicing

/-- The end circles of a two-dimensional bordism, counted over its components, are the
components of its two ends. -/
theorem sum_endCount (W : BordismB M N) :
    ∑ c : ConnectedComponents W.carrier, endCount W c =
      Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents N.carrier) := by
  classical
  have h : ∀ c : ConnectedComponents W.carrier, endCount W c =
      (Finset.univ.filter fun e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier =>
        ConnectedComponents.mk (endCircles W e 1) = c).card := fun c => by
    rw [endCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_congr rfl fun c _ => h c,
    ← Finset.card_eq_sum_card_fiberwise fun e _ => Finset.mem_univ _, Finset.card_univ,
    Fintype.card_sum]

open Classical in
/-- **The Euler characteristic from the critical points.**  For every Morse function on a
two-dimensional bordism, normalised along the collars, the number of the critical points of
index `0` or `2` minus the number of those of index `1` is the sum, over the components of the
bordism, of `2 - 2 g - n`, where `g` is the genus of the component and `n` the number of its
boundary circles: separate the critical values, without changing the indices, and count the
slabs of a slicing. -/
theorem IsMorseOn.card_index_zero_add_card_index_two_sub {W : BordismB M N} {f : W.carrier → ℝ}
    (h : IsMorseOn W f 0 1) :
    (Nat.card {x : W.carrier // x ∈ criticalSet W f ∧
        Manifold.morseIndexB (𝓡∂ 2) f x = 0} : ℤ) +
      Nat.card {x : W.carrier // x ∈ criticalSet W f ∧ Manifold.morseIndexB (𝓡∂ 2) f x = 2} -
      Nat.card {x : W.carrier // x ∈ criticalSet W f ∧ Manifold.morseIndexB (𝓡∂ 2) f x = 1} =
    ∑ᶠ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ) - endCount W c) := by
  obtain ⟨f', h', hC, hinj, hidx⟩ := h.exists_injOn_morseIndex
  obtain ⟨g, rfl⟩ := h'.exists_adaptedMorseFunction hinj
  obtain ⟨s⟩ := g.nonempty_slicing (Fintype.equivFin (ConnectedComponents M.carrier)).symm
    (Fintype.equivFin (ConnectedComponents N.carrier)).symm
  have hcard : ∀ k : ℕ, Nat.card {i : Fin s.slabs //
      ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) g.toFun x ∧
        g.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) g.toFun x = k} =
      Nat.card {x : W.carrier // x ∈ criticalSet W f ∧ Manifold.morseIndexB (𝓡∂ 2) f x = k} := by
    intro k
    rw [s.card_slab_index_eq k]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · rintro ⟨hx, hk⟩
      have hx' : x ∈ criticalSet W f := (Set.ext_iff.1 hC x).1 hx
      exact ⟨hx', (hidx x hx').symm.trans hk⟩
    · rintro ⟨hx, hk⟩
      exact ⟨(Set.ext_iff.1 hC x).2 hx, (hidx x hx).trans hk⟩
  have key := s.card_index_zero_add_card_index_two_sub
  rw [hcard 0, hcard 2, hcard 1] at key
  have hsum : ∑ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ) - endCount W c) =
      ∑ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ)) -
        ((Fintype.card (ConnectedComponents M.carrier) : ℤ) +
          Fintype.card (ConnectedComponents N.carrier)) := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_endCount, Nat.cast_add]
  rw [key, finsum_eq_sum_of_fintype, hsum]
  exact sub_sub _ _ _

/-- **The Euler characteristic of a finite covering.**  Let `π : W' → W` be a local
diffeomorphism of two-dimensional bordisms all of whose fibres have `m` points, such as an
`m`-sheeted covering, which carries collar lines to collar lines.  Then the Euler characteristic
of `W'`, the sum over its components of `2 - 2 g - n` for the genus `g` and the number `n` of
boundary circles of the component, is `m` times that of `W`: a Morse function on `W` lifts to
one on `W'`, whose critical points are the points over the critical points of the given
function, with the same indices. -/
theorem sum_euler_of_covering (W : BordismB M N) (W' : BordismB M' N')
    (π : W'.carrier → W.carrier) (hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ π) {m : ℕ}
    (hm : ∀ x, Nat.card (π ⁻¹' {x}) = m)
    (pM : M'.carrier → M.carrier) (pN : N'.carrier → N.carrier)
    (hin : ∀ q : EuclideanHalfSpace 1 × M'.carrier, π (W'.inCollar q) = W.inCollar (q.1, pM q.2))
    (hout : ∀ q : EuclideanHalfSpace 1 × N'.carrier,
      π (W'.outCollar q) = W.outCollar (q.1, pN q.2)) :
    ∑ᶠ c' : ConnectedComponents W'.carrier, (2 - 2 * (genus W' c' : ℤ) - endCount W' c') =
      m * ∑ᶠ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ) - endCount W c) := by
  obtain ⟨f, hf⟩ := exists_isMorseOn W
  obtain ⟨hf', hC, hidx⟩ := hf.comp_isLocalDiffeomorph hd hin hout
  have hcount : ∀ k : ℕ, Nat.card {x : W'.carrier // x ∈ criticalSet W' (f ∘ π) ∧
      Manifold.morseIndexB (𝓡∂ 2) (f ∘ π) x = k} =
      m * Nat.card {x : W.carrier // x ∈ criticalSet W f ∧
        Manifold.morseIndexB (𝓡∂ 2) f x = k} := by
    intro k
    have hset : {x : W'.carrier | x ∈ criticalSet W' (f ∘ π) ∧
        Manifold.morseIndexB (𝓡∂ 2) (f ∘ π) x = k} =
        π ⁻¹' {x : W.carrier | x ∈ criticalSet W f ∧ Manifold.morseIndexB (𝓡∂ 2) f x = k} := by
      ext x
      constructor
      · rintro ⟨hx, hk⟩
        exact ⟨(Set.ext_iff.1 hC x).1 hx, (hidx x hx).symm.trans hk⟩
      · rintro ⟨hx, hk⟩
        have hx' : x ∈ criticalSet W' (f ∘ π) := (Set.ext_iff.1 hC x).2 hx
        exact ⟨hx', (hidx x hx').trans hk⟩
    exact (Nat.card_congr (Equiv.setCongr hset)).trans
      (Nat.card_preimage_of_forall_card_fiber hm (hf.finite_criticalSet.subset fun x hx => hx.1))
  rw [← hf.card_index_zero_add_card_index_two_sub, ← hf'.card_index_zero_add_card_index_two_sub,
    hcount 0, hcount 2, hcount 1]
  push_cast
  ring

end BordismB

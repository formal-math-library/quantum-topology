/-
The signs on the two sides of a bistellar move in space.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Twins
import Canon.Lemmas.Manifold.OrientationSignUnique
import Mathlib.GroupTheory.Perm.Fin

/-!
# The signs of a bistellar move

The signs of a fundamental cycle of a triangulation are unique.  Along a move the two cycles
differ by a multiple of the boundary of the simplex on the five vertices, so the signs in the two
stars alternate with the place of the missing vertex and are opposite on the two sides.

## Main results

* `DefectTQFT.signs_eq_of_isFundamentalCycle`: uniqueness.
* `DefectTQFT.NamedTriangulation.IsExchangeOf.exists_star_signs`: the signs in the stars.
-/

open Finset Function Equiv AlgebraicTopology
open DefectTQFT.Away (Agree IsTopCycle simplexCycle InFaces)
open Canon.Stellar (push)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

namespace Away

/-- The star of the exchanged face of a move lies on the vertices of the move. -/
theorem subset_union_of_mem_star {V : Type*} [DecidableEq V] {K : Set (Finset V)}
    {A Q t : Finset V} {n : ℕ} (hK : Pachner.IsFiniteComplex K)
    (hadm : Pachner.IsAdmissible (some n) K A Q) (ht : t ∈ K) (hAt : A ⊆ t) : t ⊆ A ∪ Q := by
  intro x hx
  by_contra hn
  rw [mem_union, not_or] at hn
  exact singleton_ne_empty x ((hadm n rfl).2 {x} (disjoint_singleton_right.2 hn.1)
    (disjoint_singleton_right.2 hn.2)
    (hK.mem_of_subset ht (union_subset hAt (singleton_subset_iff.2 hx))))

variable {V : Type*} [DecidableEq V] {d : ℕ} {e : Fin (d + 2) → V}

/-- The boundary of a simplex at a face in the order of the vertices. -/
theorem simplexCycle_comp_succAbove (he : Injective e) (l : Fin (d + 2)) :
    simplexCycle e (e ∘ l.succAbove) = (-1) ^ (l : ℕ) := by
  rw [simplexCycle, sum_eq_single (Fin.cycleRange l).symm]
  · rw [if_pos]
    · simp [Fin.sign_cycleRange]
    · funext i
      simp [Fin.cycleRange_symm_succ]
  · intro σ _ hσ
    refine if_neg fun h => hσ (Equiv.ext fun j => ?_)
    have hs : ∀ i : Fin (d + 1), σ i.succ = l.succAbove i := fun i => he (congrFun h i)
    induction j using Fin.cases with
    | zero =>
      rw [Fin.cycleRange_symm_zero]
      rcases Fin.eq_self_or_eq_succAbove l (σ 0) with h0 | ⟨i, hi⟩
      · exact h0
      · exact absurd (σ.injective (hi.trans (hs i).symm)) (Fin.succ_ne_zero i).symm
    | succ i => rw [Fin.cycleRange_symm_succ, hs]
  · exact fun h => absurd (mem_univ _) h

/-- A cycle on the boundary of a simplex is a multiple of the boundary. -/
theorem IsTopCycle.eq_mul_simplexCycle {δ : (Fin (d + 1) → V) → ℤ} (he : Injective e)
    (h : IsTopCycle d {t | t ⊂ univ.image e} δ) (l : Fin (d + 2)) :
    δ (e ∘ l.succAbove) = δ (e ∘ Fin.succ) * (-1) ^ (l : ℕ) := by
  set k := δ (e ∘ Fin.succ)
  have h' := h.add_mul (isTopCycle_simplexCycle he) (-k) (M := {t | t ⊂ univ.image e}) fun g hg => by
    by_cases h0 : δ g = 0
    · exact ((isTopCycle_simplexCycle he).mem_of_ne_zero g fun e => hg (by simp [h0, e])).2
    · exact (h.mem_of_ne_zero g h0).2
  have hzero : δ (e ∘ Fin.succ) + -k * simplexCycle e (e ∘ Fin.succ) = 0 := by
    rw [simplexCycle_comp_succ he]
    simp [k]
  suffices δ (e ∘ l.succAbove) + -k * simplexCycle e (e ∘ l.succAbove) = 0 by
    rw [simplexCycle_comp_succAbove he] at this
    linarith
  rcases eq_or_ne l 0 with rfl | hl
  · simpa only [Fin.succAbove_zero] using hzero
  refine h'.eq_zero_of_unique_coface 0 fun x hx => by_contra fun hne => hne ?_
  simp only [swap_self, coe_refl, comp_id] at hne ⊢
  set g : Fin (d + 1) → V := Fin.cons x (Fin.tail (e ∘ l.succAbove))
  obtain ⟨hinj, hg⟩ := h'.mem_of_ne_zero g hne
  obtain ⟨m, -, hm⟩ := mem_image.1
    ((Finset.ssubset_iff_subset_ne.1 hg).1 (mem_image_of_mem g (mem_univ 0)))
  have hml : m = l := by
    rcases Fin.eq_self_or_eq_succAbove l m with h | ⟨i, rfl⟩
    · exact h
    · induction i using Fin.cases with
      | zero => exact absurd (by simpa [g] using hm.symm) hx
      | succ i =>
        refine absurd (hinj (a₁ := 0) (a₂ := i.succ) ?_) (Fin.succ_ne_zero i).symm
        rw [← hm]
        rfl
  subst hml
  -- the other facet at the ridge is the first one
  have hf : ∀ j, ∃ i, Fin.succ i = (Fin.cons m (fun i : Fin d => m.succAbove i.succ) :
      Fin (d + 1) → Fin (d + 2)) j := fun j => by
    refine Fin.exists_succ_eq.2 ?_
    induction j using Fin.cases with
    | zero => simpa using hl
    | succ i => simpa using Fin.succAbove_ne_zero hl (Fin.succ_ne_zero i)
  choose τ hτ using hf
  have hτg : g = (e ∘ Fin.succ) ∘ τ := by
    funext j
    show g j = e (Fin.succ (τ j))
    rw [hτ j]
    induction j using Fin.cases with
    | zero => simpa [g] using hm.symm
    | succ i => simp [g, Fin.tail]
  have hτi : Injective τ := fun a b hab => hinj (by simp [hτg, hab])
  rw [hτg]
  exact (h'.alternating (e ∘ Fin.succ) (Equiv.ofBijective τ
    (Finite.injective_iff_bijective.1 hτi))).trans (by rw [hzero, mul_zero])

end Away

section Unique

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {T : TriangulationB M}

/-- **The signs of a fundamental cycle of a triangulation are unique.** -/
theorem signs_eq_of_isFundamentalCycle {ε ε' : T.Simplex 3 → ℤˣ}
    (h : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (h' : Manifold.IsFundamentalCycle o (T.signedChain ε')) : ε = ε' := by
  classical
  funext s
  have hb : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  set x := s.toSingular stdSimplex.barycenter with hxdef
  have hx : (𝓡∂ 3).IsInteriorPoint x := by
    refine ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx => ?_
    have hc := (TetraSystem.ofTriangulation T ε h.2.1).mem_boundary (Fintype.equivFin _ s)
      stdSimplex.barycenter (by simp [filter_eq_empty_iff.2 fun i _ => hb i])
    have he : (TetraSystem.ofTriangulation T ε h.2.1).cell (Fintype.equivFin _ s)
        stdSimplex.barycenter = x := by
      show ((Fintype.equivFin (T.Simplex 3)).symm (Fintype.equivFin _ s)).toSingular _ = _
      rw [Equiv.symm_apply_apply]
    obtain ⟨j, hj, -⟩ := hc.1 (he.symm ▸ hx)
    exact hb j hj
  have key : ∀ δ : T.Simplex 3 → ℤˣ,
      HomologousRel {x}ᶜ (T.signedChain δ) (Finsupp.single s.toSSet (δ s : ℤ)) := fun δ => by
    have hrest : ∑ t ∈ univ.erase s, Finsupp.single t.toSSet (δ t : ℤ) ∈
        singularChainsIn M {x}ᶜ 3 := by
      refine Submodule.sum_mem _ fun t ht => ?_
      refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
      rw [TriangulationB.Simplex.toMap_toSSet] at hy
      exact (mem_erase.1 ht).1 (TriangulationB.Simplex.eq_of_toSingular_eq hb hy)
    refine ⟨0, _, Submodule.neg_mem _ hrest, ?_⟩
    rw [map_zero, TriangulationB.signedChain, ← add_sum_erase _ _ (mem_univ s)]
    abel
  have hloc := h.2.2 _ hx
  have h12 := Manifold.IsLocalCycleAt.homologousRel h.1 hx hloc (h'.2.2 _ hx)
  by_contra hne
  have hneg : ε' s = -ε s := by
    rcases Int.units_eq_one_or (ε s) with e | e <;> rcases Int.units_eq_one_or (ε' s) with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · rw [e, e']
    · rw [e, e', neg_neg]
    · exact absurd (e.trans e'.symm) hne
  have h2 := key ε'
  rw [hneg, Units.val_neg, Finsupp.single_neg] at h2
  obtain ⟨w, u, hu, hw⟩ := (key ε).add (h12.trans h2)
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero h.1 hx hloc (N := 2)
    (by norm_num) ⟨w, u, hu, ?_⟩
  rw [hw, add_neg_cancel, two_smul]

namespace NamedTriangulation

/-- **The signs in the two stars of a move**: they alternate with the place of the missing vertex
and are opposite on the two sides. -/
theorem IsExchangeOf.exists_star_signs {p q : NamedTriangulation M ℕ} {A Q : Finset ℕ}
    {ε : p.T.Simplex 3 → ℤˣ} {ε' : q.T.Simplex 3 → ℤˣ} (hex : p.IsExchangeOf q A Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A Q)
    (hbd : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ (𝓡∂ 3).boundary M)
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (q.T.signedChain ε'))
    {v : Fin 5 ↪ ℕ} (hv : A ∪ Q = univ.map v) :
    ∃ σ : Bool, (∀ (s : p.T.Simplex 3) (l : Fin 5), p.name ∘ s.vertex = v ∘ l.succAbove →
        (ε s == -1) = xor σ (decide (Even (l : ℕ)))) ∧
      ∀ (s : q.T.Simplex 3) (l : Fin 5), q.name ∘ s.vertex = v ∘ l.succAbove →
        (ε' s == -1) = xor σ (decide (Odd (l : ℕ))) := by
  classical
  have hK := p.isFiniteComplex_faces
  have hA0 := hex.exchange.nonempty_left
  set B : Set (Finset ℕ) := {t | t ∈ p.faces ∧ ¬A ⊆ t}
  have hB : Pachner.IsFiniteComplex B :=
    { empty_mem := ⟨hK.empty_mem, fun h => hA0.ne_empty (subset_empty.1 h)⟩
      mem_of_subset := fun hs hts => ⟨hK.mem_of_subset hs.1 hts, fun h => hs.2 (h.trans hts)⟩
      bounded := hK.bounded.imp fun U hU t ht => hU t ht.1 }
  have hin : ∀ z, p.T.toHomeomorph z ∈ (𝓡∂ 3).boundary M → InFaces B (p.coord z) := fun z hz => by
    obtain ⟨u, hu, hiff, h0, hsum⟩ := (p.inFaces_coord z).exists_support hK
    exact ⟨u, ⟨hu, fun hAu => hbd z (fun a ha => (hiff a).1 (hAu ha)) hz⟩, h0,
      fun x hx => not_not.1 (mt (hiff x).2 hx), hsum⟩
  have hor := (IsTwin.refl hB (fun _ ht => ht.1) hin hε).isOrientation
  obtain ⟨C, hC, hag, hbdC⟩ := hor.exists_of_isExchange hK hB (fun _ ht => ht.1) hex.exchange
    hadm fun h => h.2 subset_rfl
  obtain ⟨ε'', hε'', he⟩ := hex.agreeOff.exists_signs hA0 hε
    (hex.faces_eq.symm ▸ hC.mem_of_ne_zero) (hex.faces_eq.symm ▸ hC.natAbs_eq) hC.alternating hag
    hbdC (fun f hf => hor.boundary f fun hm => hm.2 hf)
    (fun f hf => hor.boundary f fun hm => hex.exchange.not_subset hK hm.1 hf)
  obtain rfl := signs_eq_of_isFundamentalCycle hε'' hε'
  set ψ : (Fin 4 → ℕ) → ℤ := ⇑(push p.name (signedTuples p.T ε))
  set δ : (Fin 4 → ℕ) → ℤ := fun g => C g + (-1) * ψ g
  have hexq : Pachner.IsAdmissible (some 4) (Pachner.exchange p.faces A Q) Q A := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint hK h2 h1).1 hm)⟩
  have hfin : Pachner.IsFiniteComplex (Pachner.exchange p.faces A Q) :=
    hex.faces_eq ▸ q.isFiniteComplex_faces
  have himg : univ.image (v : Fin 5 → ℕ) = A ∪ Q := by rw [hv, map_eq_image]
  have hδ : IsTopCycle 3 {t | t ⊂ univ.image (v : Fin 5 → ℕ)} δ :=
    { mem_of_ne_zero := fun g hg => by
        have hinj : Injective g := by
          by_cases h0 : C g = 0
          · exact (hor.mem_of_ne_zero g fun e => hg (by simp [δ, ψ, h0, e])).1
          · exact (hC.mem_of_ne_zero g h0).1
        have hcard : (univ.image g).card = 4 := by simp [card_image_of_injective _ hinj]
        have hsub : univ.image g ⊆ A ∪ Q := by
          by_cases hA : A ⊆ univ.image g
          · by_cases h0 : C g = 0
            · exact Away.subset_union_of_mem_star hK hadm
                (hor.mem_of_ne_zero g fun e => hg (by simp [δ, ψ, h0, e])).2 hA
            · exact absurd hA (hC.mem_of_ne_zero g h0).2.1
          · by_cases hQ : Q ⊆ univ.image g
            · rw [union_comm]
              refine Away.subset_union_of_mem_star hfin hexq (hC.mem_of_ne_zero g fun e => ?_).2 hQ
              refine hg ?_
              have h0 : ψ g = 0 := by_contra fun h => hex.exchange.not_subset hK
                (hor.mem_of_ne_zero g h).2 hQ
              simp [δ, e, h0]
            · exact absurd (by simp [δ, ψ, hag g hA hQ]) hg
        refine ⟨hinj, ssubset_iff_subset_ne.2 ⟨himg ▸ hsub, fun e => ?_⟩⟩
        rw [e, card_image_of_injective _ v.injective] at hcard
        simp at hcard
      finite := (hC.finite.union hor.finite).subset fun g hg => by
        by_contra hn
        simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hn
        exact hg (by simp [δ, ψ, hn.1, hn.2])
      alternating := fun g π => by simp only [δ, ψ, hC.alternating, hor.alternating]; ring
      boundary := fun f => by
        simp only [δ]
        rw [finsum_add_distrib (Away.finite_support_cons hC.finite f)
          ((Away.finite_support_cons hor.finite f).subset fun x hx => right_ne_zero_of_mul hx),
          ← mul_finsum, hbdC]
        ring }
  have hval := hδ.eq_mul_simplexCycle v.injective
  have hmiss : ∀ (u : NamedTriangulation M ℕ) (A₁ Q₁ : Finset ℕ), Disjoint A₁ Q₁ →
      A₁ ∪ Q₁ = univ.map v → (∀ t ∈ u.faces, ¬Q₁ ⊆ t) → ∀ (s : u.T.Simplex 3) (l : Fin 5),
      u.name ∘ s.vertex = v ∘ l.succAbove → A₁ ⊆ univ.image (u.name ∘ s.vertex) := by
    intro u A₁ Q₁ hdis hv₁ hno s l hs a ha
    have hmem : ∀ i, i ≠ l → v i ∈ univ.image (u.name ∘ s.vertex) := fun i hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact mem_image.2 ⟨j, mem_univ _, congrFun hs j⟩
    obtain ⟨i, -, rfl⟩ := mem_map.1 (hv₁ ▸ mem_union_left Q₁ ha)
    refine hmem i fun e => ?_
    subst e
    refine hno _ (u.image_name_mem_faces s) fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := mem_map.1 (hv₁ ▸ mem_union_right A₁ hx)
    rw [← u.image_name_vertex]
    exact hmem j fun e => Finset.disjoint_left.1 hdis ha (e ▸ hx)
  set k := δ (v ∘ Fin.succ)
  have hp : ∀ (s : p.T.Simplex 3) (l : Fin 5), p.name ∘ s.vertex = v ∘ l.succAbove →
      (ε s : ℤ) = -(k * (-1) ^ (l : ℕ)) := fun s l hs => by
    have h0 : C (p.name ∘ s.vertex) = 0 := by_contra fun h => (hC.mem_of_ne_zero _ h).2.1
      (hmiss p A Q hex.exchange.disjoint hv (fun t ht => hex.exchange.not_subset hK ht) s l hs)
    have h1 := hval l
    rw [← hs] at h1
    have h2 : ψ (p.name ∘ s.vertex) = ε s := by
      simpa [ψ] using push_signedTuples_vertex_comp (φ := p.name) (ε := ε) s 1
    simp only [δ, h0, h2] at h1
    linarith
  have hq : ∀ (s : q.T.Simplex 3) (l : Fin 5), q.name ∘ s.vertex = v ∘ l.succAbove →
      (ε'' s : ℤ) = k * (-1) ^ (l : ℕ) := fun s l hs => by
    have hQs := hmiss q Q A hex.exchange.disjoint.symm (by rw [union_comm, hv])
      (fun t ht => (hex.faces_eq ▸ ht : t ∈ Pachner.exchange p.faces A Q).1) s l hs
    have h0 : ψ (q.name ∘ s.vertex) = 0 := by_contra fun h =>
      hex.exchange.not_subset hK (hor.mem_of_ne_zero _ h).2 hQs
    have h1 := hval l
    rw [← hs] at h1
    have h2 : C (q.name ∘ s.vertex) = ε'' s := by
      simpa [he] using push_signedTuples_vertex_comp (φ := q.name) (ε := ε'') s 1
    simp only [δ, h0, h2] at h1
    linarith
  have hu : ∀ u : ℤˣ, (u == -1) = decide ((u : ℤ) = -1) ∧ ((u : ℤ) = 1 ∨ (u : ℤ) = -1) := by
    decide
  refine ⟨decide (k ≠ 1), fun s l hs => ?_, fun s l hs => ?_⟩
  · have h := hp s l hs
    have h1 := (hu (ε s)).2
    rw [(hu (ε s)).1, h]
    rw [h] at h1
    rcases Nat.even_or_odd (l : ℕ) with hl | hl
    · have hk : k = 1 ∨ k = -1 := by
        simp only [hl.neg_one_pow, mul_one] at h1
        omega
      rcases hk with hk | hk <;> simp [hk, hl]
    · have hk : k = 1 ∨ k = -1 := by
        simp only [hl.neg_one_pow, mul_neg, mul_one] at h1
        omega
      rcases hk with hk | hk <;> simp [hk, hl.neg_one_pow, Nat.not_even_iff_odd.2 hl]
  · have h := hq s l hs
    have h1 := (hu (ε'' s)).2
    rw [(hu (ε'' s)).1, h]
    rw [h] at h1
    rcases Nat.even_or_odd (l : ℕ) with hl | hl
    · have hk : k = 1 ∨ k = -1 := by simpa only [hl.neg_one_pow, mul_one] using h1
      rcases hk with hk | hk <;> simp [hk, hl.neg_one_pow, Nat.not_odd_iff_even.2 hl]
    · have hk : k = 1 ∨ k = -1 := by
        simp only [hl.neg_one_pow, mul_neg, mul_one] at h1
        omega
      rcases hk with hk | hk <;> simp [hk, hl]

end NamedTriangulation

end Unique

end DefectTQFT

end

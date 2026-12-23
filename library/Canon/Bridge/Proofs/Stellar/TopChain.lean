import Canon.Bridge.Proofs.Stellar.Chains
import Canon.Triangulation.Simplex
import Mathlib.GroupTheory.Perm.Fin

/-!
# The cycle of an oriented triangulation

An orientation of a triangulation gives a cycle on its simplices: the value on an ordering of the
vertices of a top simplex is the sign of the simplex times that of the ordering.  It is the only
cycle with the signs of the orientation as values on the increasing orderings.

## Main definitions and results

* `Canon.Stellar.mapDomain_perm_of_swap`, `Canon.Stellar.mapDomain_succAbove_of_swap`: alternating
  chains under permutations and faces.
* `Canon.Stellar.topChain`, `Canon.Stellar.isCycle_topChain`, `Canon.Stellar.eq_topChain`.
-/

open Function Equiv

namespace Canon.Stellar

variable {U : Type*} [DecidableEq U] {m : ℕ} {A : Set (Finset U)} {c : (Fin (m + 1) → U) →₀ ℤ}

omit [DecidableEq U] in
/-- A permutation of the vertices multiplies an alternating chain by its sign. -/
theorem mapDomain_perm_of_swap (hc : ∀ i j, i ≠ j → c.mapDomain (· ∘ swap i j) = -c)
    (π : Perm (Fin (m + 1))) : c.mapDomain (· ∘ π) = (Perm.sign π : ℤ) • c := by
  induction π using Perm.swap_induction_on' with
  | one =>
    rw [map_one, Units.val_one, one_smul]
    exact Finsupp.mapDomain_id
  | mul_swap π a b hab ih =>
    rw [show (fun s : Fin (m + 1) → U => s ∘ ⇑(π * swap a b)) =
        (· ∘ swap a b) ∘ (· ∘ π) from rfl, Finsupp.mapDomain_comp, ih,
      Finsupp.mapDomain_smul, hc a b hab, map_mul, Perm.sign_swap hab]
    simp

omit [DecidableEq U] in
/-- The value of an alternating chain at a reordering. -/
theorem apply_perm_of_swap (hc : ∀ i j, i ≠ j → c.mapDomain (· ∘ swap i j) = -c)
    (π : Perm (Fin (m + 1))) (s : Fin (m + 1) → U) :
    c (s ∘ π) = (Perm.sign π : ℤ) * c s := by
  have h := DFunLike.congr_fun (mapDomain_perm_of_swap hc π) (s ∘ π)
  rw [Finsupp.mapDomain_apply π.surjective.injective_comp_right, Finsupp.smul_apply,
    smul_eq_mul] at h
  rw [h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

omit [DecidableEq U] in
/-- An alternating chain vanishes at tuples with a vertex twice. -/
theorem apply_eq_zero_of_swap (hc : ∀ i j, i ≠ j → c.mapDomain (· ∘ swap i j) = -c)
    {s : Fin (m + 1) → U} (hs : ¬ Injective s) : c s = 0 := by
  obtain ⟨i, j, he, hij⟩ := not_injective_iff.1 hs
  have h := apply_perm_of_swap hc (swap i j) s
  rw [show s ∘ swap i j = s from funext fun x => by
    rcases eq_or_ne x i with rfl | hi
    · simp [he]
    rcases eq_or_ne x j with rfl | hj
    · simp [he]
    simp [swap_apply_of_ne_of_ne hi hj], Perm.sign_swap hij, Units.val_neg, Units.val_one] at h
  omega

omit [DecidableEq U] in
/-- The face map at `i` is the first one with the sign of `i`, on an alternating chain. -/
theorem mapDomain_succAbove_of_swap (hc : ∀ i j, i ≠ j → c.mapDomain (· ∘ swap i j) = -c)
    (i : Fin (m + 1)) :
    c.mapDomain (fun s j => s (i.succAbove j)) = ((-1) ^ (i : ℕ) : ℤ) • c.mapDomain Fin.tail := by
  rw [show (fun (s : Fin (m + 1) → U) j => s (i.succAbove j)) =
      Fin.tail ∘ (· ∘ i.cycleRange.symm) from
    funext fun s => funext fun j => by simp [Fin.tail, Fin.cycleRange_symm_succ],
    Finsupp.mapDomain_comp, mapDomain_perm_of_swap hc, Finsupp.mapDomain_smul, Perm.sign_symm,
    Fin.sign_cycleRange]
  simp

/-- The value at a reordering. -/
theorem IsCycle.apply_perm (hc : IsCycle A c) (π : Perm (Fin (m + 1))) (s : Fin (m + 1) → U) :
    c (s ∘ π) = (Perm.sign π : ℤ) * c s :=
  apply_perm_of_swap hc.mapDomain_swap π s

/-- Every face map takes a cycle to zero. -/
theorem IsCycle.mapDomain_succAbove (hc : IsCycle A c) (i : Fin (m + 1)) :
    c.mapDomain (fun s j => s (i.succAbove j)) = 0 := by
  rw [mapDomain_succAbove_of_swap hc.mapDomain_swap i, hc.mapDomain_tail, smul_zero]

section Triangulation

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- The cycle of an orientation, on all orderings of the top simplices. -/
noncomputable def topChain (o : T.Orientation n) : (Fin (n + 1) → Fin T.numVertices) →₀ ℤ :=
  ∑ t : T.Simplex n, ∑ π : Perm (Fin (n + 1)),
    Finsupp.single (t.vertex ∘ π) ((Perm.sign π : ℤ) * (o.sign t : ℤ))

/-- An ordering of a simplex has its vertices. -/
theorem image_vertex_comp (t : T.Simplex n) (π : Perm (Fin (n + 1))) :
    Finset.univ.image (t.vertex ∘ π) = t.1 := by
  rw [← Finset.image_image, Finset.image_univ_equiv]
  exact Finset.image_orderEmbOfFin_univ _ _

/-- An ordering determines the simplex and the permutation. -/
theorem vertex_comp_inj {t t' : T.Simplex n} {π π' : Perm (Fin (n + 1))}
    (h : t.vertex ∘ π = t'.vertex ∘ π') : t = t' ∧ π = π' := by
  have ht : t = t' := Subtype.ext (by rw [← image_vertex_comp t π, h, image_vertex_comp])
  subst ht
  exact ⟨rfl, Equiv.ext fun i => t.vertex.injective (congrFun h i)⟩

/-- The value at an ordering of a top simplex. -/
theorem topChain_vertex_comp (o : T.Orientation n) (t : T.Simplex n) (π : Perm (Fin (n + 1))) :
    topChain o (t.vertex ∘ π) = (Perm.sign π : ℤ) * (o.sign t : ℤ) := by
  simp only [topChain, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single t (fun t' _ h => Finset.sum_eq_zero fun π' _ =>
      Finsupp.single_eq_of_ne fun e => h (vertex_comp_inj e).1.symm)
    fun h => absurd (Finset.mem_univ t) h,
    Finset.sum_eq_single π (fun π' _ h => Finsupp.single_eq_of_ne fun e =>
      h (vertex_comp_inj e).2.symm) fun h => absurd (Finset.mem_univ π) h,
    Finsupp.single_eq_same]

/-- Every ordered top face is an ordering of a simplex. -/
theorem exists_vertex_comp_eq {s : Fin (n + 1) → Fin T.numVertices} (hs : Injective s)
    (hf : Finset.univ.image s ∈ T.complex.faces) :
    ∃ (t : T.Simplex n) (π : Perm (Fin (n + 1))), t.vertex ∘ π = s := by
  let t : T.Simplex n :=
    ⟨_, hf, by rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]⟩
  have hr : ∀ i, s i ∈ Set.range t.vertex := fun i => by
    rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem s (Finset.mem_univ i)
  choose f hf' using hr
  have hf_inj : Injective f := fun i j h => hs (by rw [← hf' i, h, hf' j])
  exact ⟨t, Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj), funext hf'⟩

/-- The chain of an orientation is a cycle on the simplices. -/
theorem isCycle_topChain (hn : n ≠ 0) (o : T.Orientation n) :
    IsCycle (insert ∅ T.complex.faces) (topChain o) := by
  classical
  have hsupp : ∀ s, topChain o s ≠ 0 →
      Injective s ∧ Finset.univ.image s ∈ T.complex.faces := by
    intro s hs
    simp only [topChain, Finsupp.finsetSum_apply] at hs
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    obtain rfl : t.vertex ∘ π = s := by_contra fun e => hπ (Finsupp.single_eq_of_ne (Ne.symm e))
    exact ⟨t.vertex.injective.comp π.injective, (image_vertex_comp t π).symm ▸ t.2.1⟩
  have hswap : ∀ i j, i ≠ j → (topChain o).mapDomain (· ∘ swap i j) = -topChain o := by
    intro i j hij
    refine Finsupp.ext fun s => ?_
    obtain ⟨s, rfl⟩ : ∃ s', s' ∘ swap i j = s := ⟨s ∘ swap i j, funext fun x => by simp⟩
    rw [Finsupp.mapDomain_apply (swap i j).surjective.injective_comp_right, Finsupp.neg_apply]
    by_cases h : Injective s ∧ Finset.univ.image s ∈ T.complex.faces
    · obtain ⟨t, π, rfl⟩ := exists_vertex_comp_eq h.1 h.2
      rw [topChain_vertex_comp, Function.comp_assoc, ← Perm.coe_mul, topChain_vertex_comp,
        map_mul, Perm.sign_swap hij]
      simp
    · have h0 : topChain o s = 0 := by_contra fun e => h (hsupp s e)
      have h1 : topChain o (s ∘ swap i j) = 0 := by
        by_contra e
        obtain ⟨hi, hf⟩ := hsupp _ e
        refine h ⟨(EquivLike.injective_comp _ _).1 hi, ?_⟩
        rwa [← Finset.image_image, Finset.image_univ_equiv] at hf
      rw [h0, h1, neg_zero]
  refine ⟨hswap, ?_, fun s hs => Set.mem_insert_of_mem _ (hsupp s (Finsupp.mem_support_iff.1 hs)).2⟩
  refine Finsupp.ext fun r => ?_
  have hb : ∀ (t : T.Simplex n) (π : Perm (Fin (n + 1))),
      Fin.tail (t.vertex ∘ π) = fun j => t.vertex (π j.succ) := fun _ _ => rfl
  simp only [topChain, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hb,
    Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.zero_apply]
  by_cases hr : Injective r ∧ Finset.univ.image r ∈ insert ∅ T.complex.faces
  swap
  · refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun π _ => if_neg fun e => hr ⟨?_, ?_⟩
    · exact e ▸ (t.vertex.injective.comp π.injective).comp (Fin.succ_injective _)
    · rcases (Finset.univ.image r).eq_empty_or_nonempty with h | h
      · exact Set.mem_insert_iff.2 (Or.inl h)
      · refine Set.mem_insert_of_mem _ ((T.complex.isRelLowerSet_faces t.2.1).2 ?_ h)
        intro x hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        rw [← e]
        exact Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨hr, hrf⟩ := hr
  set F := Finset.univ.image r
  have hF : F.card = n := by simp [F, Finset.card_image_of_injective _ hr]
  -- reorder the face increasingly
  have hrr : ∀ j, r j ∈ Set.range (F.orderEmbOfFin hF) := fun j => by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem r (Finset.mem_univ j)
  choose f hf using hrr
  let ρ : Perm (Fin n) := Equiv.ofBijective f
    (Finite.injective_iff_bijective.1 fun i j h => hr (by rw [← hf i, h, hf j]))
  have hρ : ∀ j, r j = F.orderEmbOfFin hF (ρ j) := fun j => (hf j).symm
  have key : ∀ t : T.Simplex n, (∑ π : Perm (Fin (n + 1)),
      if (fun j => t.vertex (π j.succ)) = r then (Perm.sign π : ℤ) * (o.sign t : ℤ) else 0) =
      (Perm.sign ρ : ℤ) * ∑ i : Fin (n + 1),
        if t.1.erase (t.vertex i) = F then (-1) ^ (i : ℕ) * (o.sign t : ℤ) else 0 := by
    intro t
    let q : Fin (n + 1) × Perm (Fin n) → Perm (Fin (n + 1)) := fun p =>
      p.1.cycleRange.symm * Perm.decomposeFin.symm (0, p.2)
    have hq0 : ∀ i τ, q (i, τ) 0 = i := fun i τ => by simp [q]
    have hqs : ∀ i τ j, q (i, τ) (Fin.succ j) = i.succAbove (τ j) := fun i τ j => by
      simp [q, Fin.cycleRange_symm_succ]
    have hqinj : Injective q := by
      rintro ⟨i, τ⟩ ⟨i', τ'⟩ h
      obtain rfl : i = i' := by rw [← hq0 i τ, h, hq0]
      refine Prod.ext rfl (Equiv.ext fun j => Fin.succAbove_right_injective (p := i) ?_)
      rw [← hqs i τ j, h, hqs]
    have hqbij : Bijective q := by
      refine (Fintype.bijective_iff_injective_and_card q).2 ⟨hqinj, ?_⟩
      simp [Fintype.card_perm, Nat.factorial_succ]
    rw [← (Equiv.ofBijective q hqbij).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.ofBijective_apply, hqs]
    have himg : Finset.univ.image (fun j => t.vertex (i.succAbove j)) =
        t.1.erase (t.vertex i) := by
      rw [show (fun j => t.vertex (i.succAbove j)) = t.vertex ∘ i.succAbove from rfl,
        ← Finset.image_image, Fin.image_succAbove_univ,
        Finset.compl_singleton, Finset.image_erase t.vertex.injective]
      exact congrArg (fun S => S.erase (t.vertex i)) (Finset.image_orderEmbOfFin_univ _ _)
    have he : t.1.erase (t.vertex i) = F →
        (fun j => t.vertex (i.succAbove j)) = F.orderEmbOfFin hF := fun h =>
      Finset.orderEmbOfFin_unique hF
        (fun j => h ▸ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (t.vertex.strictMono.comp (Fin.strictMono_succAbove i))
    by_cases hi : t.1.erase (t.vertex i) = F
    · rw [if_pos hi, Finset.sum_eq_single ρ, if_pos (funext fun j => (congrFun (he hi) (ρ j)).trans
        (hρ j).symm)]
      · simp [q, Perm.sign_symm, Fin.sign_cycleRange, mul_left_comm, mul_comm, mul_assoc]
      · intro τ _ hτ
        refine if_neg fun e => hτ (Equiv.ext fun j => ?_)
        have h := (congrFun (he hi) (τ j)).symm.trans ((congrFun e j).trans (hρ j))
        exact (F.orderEmbOfFin hF).injective h
      · exact fun h => absurd (Finset.mem_univ ρ) h
    · rw [if_neg hi, mul_zero]
      refine Finset.sum_eq_zero fun τ _ => if_neg fun e => hi ?_
      rw [← himg, ← Finset.image_univ_equiv τ, Finset.image_image]
      exact congrArg (Finset.image · Finset.univ) e
  simp only [key, ← Finset.mul_sum]
  rw [← finsum_eq_sum_of_fintype]
  rcases F.eq_empty_or_nonempty with hFe | hFn
  · exact absurd (by rw [← hF, hFe, Finset.card_empty]) hn
  · rw [o.boundary_eq_zero F ((Set.mem_insert_iff.1 hrf).resolve_left hFn.ne_empty), mul_zero]

/-- A cycle on the simplices with the signs of the orientation as values on the increasing
orderings is the chain of the orientation. -/
theorem eq_topChain (hn : n ≠ 0) (o : T.Orientation n)
    {z : (Fin (n + 1) → Fin T.numVertices) →₀ ℤ} (hz : IsCycle (insert ∅ T.complex.faces) z)
    (h : ∀ t : T.Simplex n, z t.vertex = (o.sign t : ℤ)) : z = topChain o := by
  refine Finsupp.ext fun s => ?_
  by_cases hs : Injective s
  · by_cases hf : Finset.univ.image s ∈ T.complex.faces
    · obtain ⟨t, π, rfl⟩ := exists_vertex_comp_eq hs hf
      rw [hz.apply_perm, h, topChain_vertex_comp]
    · have h0 : ∀ c : (Fin (n + 1) → Fin T.numVertices) →₀ ℤ,
          IsCycle (insert ∅ T.complex.faces) c → c s = 0 := fun c hc => by
        by_contra e
        rcases hc.image_mem s (Finsupp.mem_support_iff.2 e) with h' | h'
        · exact Finset.univ_nonempty.image s |>.ne_empty h'
        · exact hf h'
      rw [h0 z hz, h0 _ (isCycle_topChain hn o)]
  · rw [hz.eq_zero_of_not_injective hs, (isCycle_topChain hn o).eq_zero_of_not_injective hs]

end Triangulation

end Canon.Stellar

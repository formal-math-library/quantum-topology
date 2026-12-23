/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Stellar.ChainsStar
import Canon.Lemmas.SimplicialComplex.StellarMove

/-!
# The chain of an orientation under starring and renaming

An orientation of a complex of dimension three is the chain that is one on the positive orderings
and minus one on the negative ones.  It is a cycle on an oriented singular manifold, starring an
edge takes it to the starred chain, and renaming to the renamed one; so its push-forward along a
map that sends the new vertex to an end of the edge does not change.

* `PreAbstractSimplicialComplex.orientationChain`: the chain.
* `PreAbstractSimplicialComplex.IsOrientation.isCycle_orientationChain`: it is a cycle.
* `PreAbstractSimplicialComplex.IsOrientation.orientationChain_stellarOrientation`,
  `PreAbstractSimplicialComplex.IsOrientation.orientationChain_image`: starring and renaming.
* `PreAbstractSimplicialComplex.IsOrientation.push_orientationChain_stellarOrientation`: the
  push-forward.
-/

open Function Canon.Stellar

noncomputable section

namespace PreAbstractSimplicialComplex

variable {V W : Type*}

/-- The chain that is one on the orderings in `P` and minus one on those with two exchanged. -/
def orientationChain (P : Set (Fin 4 → V)) : (Fin 4 → V) →₀ ℤ :=
  open Classical in
  if h : P.Finite then
    ∑ v ∈ h.toFinset, (Finsupp.single v 1 - Finsupp.single (v ∘ Equiv.swap (0 : Fin 4) 1) 1)
  else 0

open Classical in
/-- The value of the chain. -/
theorem orientationChain_apply {P : Set (Fin 4 → V)} (h : P.Finite) (t : Fin 4 → V) :
    orientationChain P t =
      (if t ∈ P then 1 else 0) - (if t ∘ Equiv.swap (0 : Fin 4) 1 ∈ P then 1 else 0) := by
  have he : ∀ v : Fin 4 → V, v ∘ Equiv.swap (0 : Fin 4) 1 = t ↔ t ∘ Equiv.swap (0 : Fin 4) 1 = v :=
    fun v => by
      constructor <;> rintro rfl <;> funext i <;> simp
  rw [orientationChain, dif_pos h, Finsupp.finsetSum_apply]
  simp only [Finsupp.sub_apply, Finsupp.single_apply, he, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Set.Finite.mem_toFinset]

variable [DecidableEq V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- The orderings of an orientation are finitely many. -/
theorem IsOrientation.finite (hP : K.IsOrientation P) : P.Finite := by
  refine (Set.Finite.pi fun _ : Fin 4 => finite_vertices hP.2.2.2.1).subset fun v hv i _ => ?_
  exact subset_vertices_of_mem (hP.1 v hv).2 (Finset.mem_image_of_mem v (Finset.mem_univ i))

/-- The chain is one exactly at the positive orderings. -/
theorem IsOrientation.orientationChain_eq_one_iff (hP : K.IsOrientation P) (t : Fin 4 → V) :
    orientationChain P t = 1 ↔ t ∈ P := by
  rw [orientationChain_apply hP.finite]
  by_cases h : t ∈ P
  · have h' : t ∘ Equiv.swap (0 : Fin 4) 1 ∉ P := fun h' =>
      (hP.comp_swap_mem_iff (hP.1 t h).1 (hP.1 t h).2 (by decide)).1 h' h
    simp [h, h']
  · by_cases h' : t ∘ Equiv.swap (0 : Fin 4) 1 ∈ P <;> simp [h, h']

/-- The chain of an orientation of a singular manifold is a cycle on it. -/
theorem IsOrientation.isCycle_orientationChain (hP : K.IsOrientation P)
    (hK : K.IsSingularManifold) : IsCycle K.faces (orientationChain P) := by
  classical
  have hsupp : ∀ t ∈ (orientationChain P).support,
      Injective t ∧ Finset.univ.image t ∈ K.faces := by
    intro t ht
    rw [Finsupp.mem_support_iff, orientationChain_apply hP.finite] at ht
    by_cases h : t ∈ P
    · exact hP.1 t h
    · by_cases h' : t ∘ Equiv.swap (0 : Fin 4) 1 ∈ P
      · obtain ⟨h1, h2⟩ := hP.1 _ h'
        rw [image_comp_perm] at h2
        exact ⟨h1.of_comp_right (Equiv.surjective _), h2⟩
      · exact absurd (by simp [h, h']) ht
  have happly : ∀ t, Injective t → Finset.univ.image t ∈ K.faces →
      orientationChain P t = if t ∈ P then 1 else -1 := by
    intro t hinj hf
    have h := hP.comp_swap_mem_iff hinj hf (i := (0 : Fin 4)) (j := 1) (by decide)
    rw [orientationChain_apply hP.finite]
    by_cases ht : t ∈ P <;> simp [ht, h]
  refine ⟨fun i j hij => Finsupp.ext fun t => ?_, Finsupp.ext fun r => ?_,
    fun t ht => (hsupp t ht).2⟩
  · have hbij : Bijective fun s : Fin 4 → V => s ∘ Equiv.swap i j :=
      ⟨(Equiv.swap i j).surjective.injective_comp_right, fun s => ⟨s ∘ Equiv.swap i j, by
        funext x; simp⟩⟩
    have ht : t = (t ∘ Equiv.swap i j) ∘ Equiv.swap i j := funext fun x => by simp
    conv_lhs => rw [ht]
    rw [Finsupp.mapDomain_apply hbij.1, Finsupp.neg_apply]
    by_cases hc : Injective t ∧ Finset.univ.image t ∈ K.faces
    · rw [happly t hc.1 hc.2, happly _ (hc.1.comp (Equiv.injective _))
        (by rw [image_comp_perm]; exact hc.2)]
      have h := hP.comp_swap_mem_iff hc.1 hc.2 hij
      by_cases htP : t ∈ P <;> simp [htP, h]
    · have h0 : orientationChain P t = 0 := Finsupp.notMem_support_iff.1 fun h => hc (hsupp t h)
      rw [h0, neg_zero]
      refine Finsupp.notMem_support_iff.1 fun h => hc ?_
      obtain ⟨h1, h2⟩ := hsupp _ h
      rw [image_comp_perm] at h2
      exact ⟨h1.of_comp_right (Equiv.surjective _), h2⟩
  · rw [Finsupp.zero_apply]
    by_cases hr : Injective r ∧ Finset.univ.image r ∈ K.faces
    · obtain ⟨a, b, hab, hlink⟩ := hK.2.2.2 _ hr.2
        (by rw [Finset.card_image_of_injective _ hr.1, Finset.card_univ, Fintype.card_fin])
      have hmem : ∀ x, (x = a ∨ x = b) →
          Injective (Fin.cons x r : Fin 4 → V) ∧
            Finset.univ.image (Fin.cons x r : Fin 4 → V) ∈ K.faces := by
        intro x hx
        have h1 : ({x} : Finset V) ∈ (K.link (Finset.univ.image r)).faces := by
          rw [hlink]
          simpa using hx
        obtain ⟨-, hd, hf⟩ := mem_faces_link.1 h1
        refine ⟨Fin.cons_injective_iff.2 ⟨fun hx' => ?_, hr.1⟩, ?_⟩
        · exact Finset.disjoint_singleton_left.1 hd (mem_image_univ_iff.2 hx')
        · convert hf using 1
          ext z
          simp [Fin.exists_fin_succ, eq_comm]
      have hother : ∀ s ∈ (orientationChain P).support, Fin.tail s = r →
          s = Fin.cons a r ∨ s = Fin.cons b r := by
        intro s hs hsr
        obtain ⟨h1, h2⟩ := hsupp s hs
        have hs' : s = Fin.cons (s 0) r := by rw [← hsr, Fin.cons_self_tail]
        rw [hs'] at h1
        have h3 : ({s 0} : Finset V) ∈ (K.link (Finset.univ.image r)).faces := by
          refine mem_faces_link.2 ⟨Finset.singleton_nonempty _, Finset.disjoint_singleton_left.2
            fun h => (Fin.cons_injective_iff.1 h1).1 (mem_image_univ_iff.1 h), ?_⟩
          convert h2 using 1
          rw [hs']
          ext z
          simp [Fin.exists_fin_succ, eq_comm]
        rw [hlink] at h3
        rcases (by simpa using h3 : s 0 = a ∨ s 0 = b) with h | h
        exacts [Or.inl (hs'.trans (by rw [h])), Or.inr (hs'.trans (by rw [h]))]
      obtain ⟨ha₁, ha₂⟩ := hmem a (Or.inl rfl)
      obtain ⟨hb₁, hb₂⟩ := hmem b (Or.inr rfl)
      have hne : (Fin.cons a r : Fin 4 → V) ≠ Fin.cons b r := fun h => hab (Fin.cons_inj.1 h).1
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
        ← Finset.sum_subset (s₁ := ((orientationChain P).support).filter fun s =>
          Fin.tail s = r) (Finset.filter_subset _ _)
          (fun s hs hs' => Finsupp.single_eq_of_ne fun h =>
            hs' (Finset.mem_filter.2 ⟨hs, h.symm⟩))]
      rw [Finset.sum_subset (s₂ := {Fin.cons a r, Fin.cons b r})]
      · rw [Finset.sum_pair hne, Fin.tail_cons, Fin.tail_cons, Finsupp.single_eq_same,
          Finsupp.single_eq_same, happly _ ha₁ ha₂, happly _ hb₁ hb₂]
        have h := hP.2.2.1 _ _ ha₁ ha₂ hb₁ hb₂ (by simpa using hab)
          (fun j hj => by obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj; simp)
        by_cases hP' : (Fin.cons a r : Fin 4 → V) ∈ P
        · simp [hP', h.1 hP']
        · simp [hP', not_not.1 (mt h.2 hP')]
      · intro s hs
        obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.1 hs
        simpa using hother s hs₁ hs₂
      · intro s hs hs'
        rw [Finsupp.notMem_support_iff.1 fun h => hs' (Finset.mem_filter.2
          ⟨h, by rcases Finset.mem_insert.1 hs with rfl | h' <;>
            first | simp | simp [Finset.mem_singleton.1 h']⟩)]
        simp
    · rw [← Finsupp.notMem_support_iff]
      intro h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
      obtain ⟨h1, h2⟩ := hsupp s hs
      refine hr ⟨h1.comp (Fin.succ_injective 3), (K.isRelLowerSet_faces h2).2 ?_ ⟨Fin.tail s 0, by simp⟩⟩
      intro z hz
      obtain ⟨i, rfl⟩ := mem_image_univ_iff.1 hz
      exact Finset.mem_image_of_mem s (Finset.mem_univ i.succ)

/-- A renamed orientation has the renamed chain. -/
theorem IsOrientation.orientationChain_image (hP : K.IsOrientation P) {f : V → W}
    (hf : Set.InjOn f K.vertices) :
    orientationChain ((f ∘ ·) '' P) = push f (orientationChain P) := by
  classical
  have hmem : ∀ v ∈ P, ∀ i, v i ∈ K.vertices := fun v hv i =>
    subset_vertices_of_mem (hP.1 v hv).2 (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hi : Set.InjOn (fun v : Fin 4 → V => f ∘ v) P := fun v hv w hw h =>
    funext fun i => hf (hmem v hv i) (hmem w hw i) (congrFun h i)
  rw [orientationChain, dif_pos (hP.finite.image _), orientationChain, dif_pos hP.finite, push,
    Finsupp.mapDomain_finsetSum, Set.Finite.toFinset_image _ hP.finite, Finset.sum_image]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rfl
  · rw [Set.Finite.coe_toFinset]
    exact hi

/-- Starring an edge takes the chain of an orientation to the starred chain. -/
theorem IsOrientation.orientationChain_stellarOrientation (hP : K.IsOrientation P) {u v w : V}
    (huv : u ≠ v) (hw : w ∉ K.vertices) :
    orientationChain (stellarOrientation P {u, v} w) =
      starChain u v w (orientationChain P) := by
  classical
  have hfin := hP.finite
  set p : (Fin 4 → V) → Prop := fun t => {u, v} ⊆ Finset.univ.image t
  set g : (Fin 4 → V) → (Fin 4 → V) →₀ ℤ := fun t =>
    Finsupp.single t 1 - Finsupp.single (t ∘ Equiv.swap (0 : Fin 4) 1) 1
  set T := hfin.toFinset
  have hne : ∀ t ∈ T, ∀ i, t i ≠ w := fun t ht i h => hw (h ▸ subset_vertices_of_mem
    (hP.1 t (hfin.mem_toFinset.1 ht)).2 (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have hinj : ∀ t ∈ T, Injective t := fun t ht => (hP.1 t (hfin.mem_toFinset.1 ht)).1
  have hupd : ∀ x, ∀ t ∈ T, ∀ i, t i = x → update id x w ∘ t = update t i w := by
    intro x t ht i hi
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hi]
    · rw [comp_apply, update_of_ne hj, update_of_ne]
      · rfl
      · exact fun h => hj (hinj t ht (h.trans hi.symm))
  set A := (T.filter p).image fun t => update id u w ∘ t
  set B := (T.filter p).image fun t => update id v w ∘ t
  have hset : stellarOrientation P {u, v} w = ↑(T.filter (fun t => ¬ p t) ∪ (A ∪ B)) := by
    ext t
    simp only [stellarOrientation, Set.mem_ofPred, Finset.coe_union, Set.mem_union,
      Finset.mem_coe, Finset.mem_filter, A, B, Finset.mem_image, T, Set.Finite.mem_toFinset, p]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨s, hs, i, hsub, hi, rfl⟩
      rcases Finset.mem_insert.1 hi with hi | hi
      · exact Or.inl ⟨s, ⟨hs, hsub⟩, hupd u s (hfin.mem_toFinset.2 hs) i hi⟩
      · exact Or.inr ⟨s, ⟨hs, hsub⟩,
          hupd v s (hfin.mem_toFinset.2 hs) i (Finset.mem_singleton.1 hi)⟩
    · have key : ∀ x ∈ ({u, v} : Finset V), ∀ s ∈ P, {u, v} ⊆ Finset.univ.image s →
          ∃ v' ∈ P, ∃ i, {u, v} ⊆ Finset.univ.image v' ∧ v' i ∈ ({u, v} : Finset V) ∧
            update id x w ∘ s = update v' i w := by
        intro x hx s hs hsub
        obtain ⟨i, hi⟩ := mem_image_univ_iff.1 (hsub hx)
        exact ⟨s, hs, i, hsub, hi ▸ hx, hupd x s (hfin.mem_toFinset.2 hs) i hi⟩
      rintro (⟨s, ⟨hs, hsub⟩, rfl⟩ | ⟨s, ⟨hs, hsub⟩, rfl⟩)
      exacts [key u (by simp) s hs hsub, key v (by simp) s hs hsub]
  have hInj : ∀ x, ∀ s ∈ T, ∀ t ∈ T, update id x w ∘ s = update id x w ∘ t → s = t := by
    intro x s hs t ht h
    funext i
    have hi := congrFun h i
    have hs' := hne s hs i
    have ht' := hne t ht i
    simp only [comp_apply, update_apply, id] at hi
    clear * - hi hs' ht'
    grind
  have hd₁ : Disjoint (T.filter fun t => ¬ p t) (A ∪ B) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨htT, -⟩ := Finset.mem_filter.1 ht
    have key : ∀ x ∈ ({u, v} : Finset V), ∀ s ∈ T.filter p, update id x w ∘ s ≠ t := by
      intro x hx s hs h
      obtain ⟨i, hi⟩ := mem_image_univ_iff.1 ((Finset.mem_filter.1 hs).2 hx)
      exact hne t htT i (by rw [← h]; simp [hi])
    rcases Finset.mem_union.1 ht' with ht' | ht' <;> obtain ⟨s, hs, h⟩ := Finset.mem_image.1 ht'
    exacts [key u (by simp) s hs h, key v (by simp) s hs h]
  have hd₂ : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨s', hs', h⟩ := Finset.mem_image.1 ht'
    obtain ⟨j, hj⟩ := mem_image_univ_iff.1
      ((Finset.mem_filter.1 hs').2 (Finset.mem_insert_self u {v}))
    have h' := congrFun h j
    have hw' := hne s (Finset.mem_filter.1 hs).1 j
    have hwu : u ≠ w := fun e => hne s' (Finset.mem_filter.1 hs').1 j (hj.trans e)
    simp only [comp_apply, update_apply, id, hj] at h'
    clear * - h' hw' hwu huv
    grind
  have hfilter : ∀ (q : (Fin 4 → V) → Prop) [DecidablePred q],
      (∀ t, q (t ∘ Equiv.swap (0 : Fin 4) 1) ↔ q t) →
        (∑ t ∈ T, g t).filter q = ∑ t ∈ T.filter q, g t := by
    intro q _ hq
    refine Finsupp.ext fun s => ?_
    rw [Finsupp.filter_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.sum_filter]
    have hs : ∀ t, g t s ≠ 0 → (q s ↔ q t) := by
      intro t hne'
      rcases Finset.mem_union.1 (Finsupp.support_sub (Finsupp.mem_support_iff.2 hne')) with h | h
        <;> obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      exacts [Iff.rfl, hq t]
    split_ifs with h
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : g t s = 0
      · simp [ht]
      · rw [if_pos ((hs t ht).1 h)]
    · refine (Finset.sum_eq_zero fun t _ => ?_).symm
      by_cases ht : g t s = 0
      · simp [ht]
      · rw [if_neg fun h' => h ((hs t ht).2 h')]
  have hp : ∀ t, p (t ∘ Equiv.swap (0 : Fin 4) 1) ↔ p t := fun t => by
    simp only [p, image_comp_perm]
  have hpush : ∀ x, push (update id x w) (∑ t ∈ T.filter p, g t) =
      ∑ t ∈ (T.filter p).image fun t => update id x w ∘ t, g t := by
    intro x
    rw [push, Finsupp.mapDomain_finsetSum, Finset.sum_image fun s hs t ht h =>
      hInj x s (Finset.mem_filter.1 hs).1 t (Finset.mem_filter.1 ht).1 h]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [g, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    rfl
  have hc : orientationChain P = ∑ t ∈ T, g t := by rw [orientationChain, dif_pos hfin]
  rw [orientationChain, dif_pos (hset ▸ Finset.finite_toSet _),
    show (hset ▸ Finset.finite_toSet _ : (stellarOrientation P {u, v} w).Finite).toFinset =
      T.filter (fun t => ¬ p t) ∪ (A ∪ B) from Finset.ext fun t => by simp [hset],
    starChain, hc, hfilter (fun t => ¬ p t) (fun t => not_congr (hp t)), hfilter p hp, hpush u,
    hpush v]
  rw [Finset.sum_union hd₁, Finset.sum_union hd₂]

/-- A map that sends the new vertex to an end pushes the starred chain as the chain. -/
theorem IsOrientation.push_orientationChain_stellarOrientation [DecidableEq W]
    (hP : K.IsOrientation P) (hK : K.IsSingularManifold) {u v w : V} (huv : u ≠ v)
    (hw : w ∉ K.vertices) {φ : V → W} (hφ : φ w = φ u ∨ φ w = φ v) :
    push φ (orientationChain (stellarOrientation P {u, v} w)) = push φ (orientationChain P) := by
  rcases hφ with hφ | hφ
  · rw [hP.orientationChain_stellarOrientation huv hw]
    exact (hP.isCycle_orientationChain hK).push_starChain huv hφ
  · rw [Finset.pair_comm, hP.orientationChain_stellarOrientation huv.symm hw]
    exact (hP.isCycle_orientationChain hK).push_starChain huv.symm hφ

end PreAbstractSimplicialComplex

end

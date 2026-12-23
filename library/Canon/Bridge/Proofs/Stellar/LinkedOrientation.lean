/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Pachner.CommonSubdivision
import Canon.Bridge.Proofs.Stellar.LinkedCycles
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic

/-!
# Oriented singular manifolds along linked complexes

The chain of an orientation of a singular 3-manifold takes the value `1` on the positive
orderings of the tetrahedra and `-1` on the others; it is a cycle and determines the orientation.
A property of oriented singular manifolds that is kept by starring an edge within carried
complexes and by renamings with the same carriers is kept along linked complexes, together with
the push-forward of the chain of the orientation.

## Main definitions

* `Canon.Stellar.IsOrientationChain`: the chain of an orientation.
* `Canon.Stellar.HasOrientedProperty`: an orientation with a given push-forward and property.

## Main results

* `Canon.Stellar.exists_isOrientationChain`: the chain exists and is a cycle.
* `Canon.Stellar.hasOrientedProperty_iff_of_linked`: linked complexes share the property.
-/

open Function PreAbstractSimplicialComplex

namespace Canon.Stellar

variable {U U' V : Type*} [DecidableEq U]

open Classical in
/-- The chain `c` of the orientation `P` of the complex `K`: `1` at the positive orderings of the
tetrahedra, `-1` at the others and zero elsewhere. -/
def IsOrientationChain (K : PreAbstractSimplicialComplex U) (P : Set (Fin 4 → U))
    (c : (Fin 4 → U) →₀ ℤ) : Prop :=
  ∀ v, c v = if Injective v ∧ Finset.univ.image v ∈ K.faces then (if v ∈ P then 1 else -1) else 0

section Chain

variable {K : PreAbstractSimplicialComplex U} {P Q : Set (Fin 4 → U)} {c d : (Fin 4 → U) →₀ ℤ}

/-- Only the orderings of tetrahedra occur in the chain of an orientation. -/
theorem IsOrientationChain.mem_of_mem_support (hc : IsOrientationChain K P c) {v : Fin 4 → U}
    (hv : v ∈ c.support) : Injective v ∧ Finset.univ.image v ∈ K.faces := by
  by_contra h
  exact Finsupp.mem_support_iff.1 hv ((hc v).trans (if_neg h))

/-- An orientation has one chain. -/
theorem IsOrientationChain.unique (hc : IsOrientationChain K P c)
    (hd : IsOrientationChain K P d) : c = d :=
  Finsupp.ext fun v => (hc v).trans (hd v).symm

/-- The chain of an orientation determines it. -/
theorem IsOrientationChain.eq_orientation (hc : IsOrientationChain K P c)
    (hd : IsOrientationChain K Q c) (hP : K.IsOrientation P) (hQ : K.IsOrientation Q) :
    P = Q := by
  ext v
  by_cases hv : Injective v ∧ Finset.univ.image v ∈ K.faces
  · have h := (hc v).symm.trans (hd v)
    rw [if_pos hv, if_pos hv] at h
    split_ifs at h with h₁ h₂ <;> simp_all
  · exact iff_of_false (fun h => hv (hP.1 v h)) fun h => hv (hQ.1 v h)

/-- The chain of an orientation of a singular manifold exists and is a cycle. -/
theorem exists_isOrientationChain (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    ∃ c, IsOrientationChain K P c ∧ IsCycle (insert ∅ K.faces) c := by
  classical
  have hfin : {v : Fin 4 → U | Injective v ∧ Finset.univ.image v ∈ K.faces}.Finite :=
    (Set.Finite.pi' fun _ => hK.finite_vertices).subset fun v hv i =>
      subset_vertices_of_mem hv.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))
  let c : (Fin 4 → U) →₀ ℤ := Finsupp.onFinset hfin.toFinset
    (fun v => if Injective v ∧ Finset.univ.image v ∈ K.faces then
      (if v ∈ P then 1 else -1) else 0)
    fun v hv => hfin.mem_toFinset.2 (by_contra fun h => hv (if_neg h))
  have hc : IsOrientationChain K P c := fun v => rfl
  refine ⟨c, hc, fun i j hij => Finsupp.ext fun v => ?_, Finsupp.ext fun r => ?_,
    fun v hv => Set.mem_insert_of_mem _ (hc.mem_of_mem_support hv).2⟩
  · obtain ⟨w, rfl⟩ : ∃ w, w ∘ Equiv.swap i j = v := ⟨v ∘ Equiv.swap i j, funext fun x => by simp⟩
    rw [Finsupp.mapDomain_apply (Equiv.swap i j).surjective.injective_comp_right,
      Finsupp.neg_apply, hc, hc]
    have himg : Finset.univ.image (w ∘ Equiv.swap i j) = Finset.univ.image w := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    simp only [EquivLike.injective_comp, himg]
    by_cases hw : Injective w ∧ Finset.univ.image w ∈ K.faces
    · rw [if_pos hw, if_pos hw]
      have := hP.comp_swap_mem_iff hw.1 hw.2 hij
      by_cases hwP : w ∈ P <;> simp_all
    · rw [if_neg hw, if_neg hw, neg_zero]
  · rw [Finsupp.zero_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    simp only [Finsupp.single_apply, ← Finset.sum_filter]
    set F := c.support.filter fun v => Fin.tail v = r with hF
    rcases F.eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · rw [h0, Finset.sum_empty]
    have hmemF : ∀ {w : Fin 4 → U}, w ∈ F ↔
        (Injective w ∧ Finset.univ.image w ∈ K.faces) ∧ Fin.tail w = r := fun {w} => by
      rw [hF, Finset.mem_filter, Finsupp.mem_support_iff, hc]
      by_cases h : Injective w ∧ Finset.univ.image w ∈ K.faces
      · simp [h]; split_ifs <;> simp
      · simp [h]
    obtain ⟨⟨hvi, hvK⟩, rfl⟩ := hmemF.1 hv
    set s := Finset.univ.image (Fin.tail v) with hs
    have himg : ∀ w : Fin 4 → U, Finset.univ.image w =
        insert (w 0) (Finset.univ.image (Fin.tail w)) := fun w => by
      ext y
      simp [Fin.exists_fin_succ, Fin.tail, eq_comm]
    have hsK : s ∈ K.faces := mem_of_subset hvK (himg v ▸ Finset.subset_insert _ _)
      (Finset.univ_nonempty.image _)
    have hs3 : s.card = 3 := by
      exact (Finset.card_image_of_injective _ (hvi.comp (Fin.succ_injective _))).trans
        (Fintype.card_fin 3)
    obtain ⟨a, b, hab, hfaces⟩ := hK.2.2.2 s hsK hs3
    have hpt : ∀ z, z = a ∨ z = b ↔ z ∉ s ∧ insert z s ∈ K.faces := fun z => by
      have h : ({z} : Finset U) ∈ (K.link s).faces ↔ z = a ∨ z = b := by simp [hfaces]
      rw [← h]
      simp [PreAbstractSimplicialComplex.link, Finset.singleton_nonempty]
    have hcons : ∀ z, z = a ∨ z = b → Fin.cons z (Fin.tail v) ∈ F := fun z hz => by
      obtain ⟨hzs, hzK⟩ := (hpt z).1 hz
      refine hmemF.2 ⟨⟨Fin.cons_injective_iff.2 ⟨?_, hvi.comp (Fin.succ_injective _)⟩, ?_⟩,
        Fin.tail_cons _ _⟩
      · rintro ⟨i, rfl⟩
        exact hzs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · rwa [himg, Fin.cons_zero, Fin.tail_cons]
    have hFeq : F = {Fin.cons a (Fin.tail v), Fin.cons b (Fin.tail v)} := by
      ext w
      rw [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hw => ?_, fun h => h.elim (fun e => e ▸ hcons a (Or.inl rfl))
        fun e => e ▸ hcons b (Or.inr rfl)⟩
      obtain ⟨⟨hwi, hwK⟩, hwt⟩ := hmemF.1 hw
      have hz : w 0 = a ∨ w 0 = b := (hpt _).2 ⟨fun h => by
        rw [hs, ← hwt] at h
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact absurd (hwi hi) (Fin.succ_ne_zero i), by rwa [hs, ← hwt, ← himg]⟩
      exact hz.imp (fun e => by rw [← e, ← hwt, Fin.cons_self_tail])
        fun e => by rw [← e, ← hwt, Fin.cons_self_tail]
    obtain ⟨⟨hai, haK⟩, -⟩ := hmemF.1 (hcons a (Or.inl rfl))
    obtain ⟨⟨hbi, hbK⟩, -⟩ := hmemF.1 (hcons b (Or.inr rfl))
    have hiff := hP.2.2.1 _ _ hai haK hbi hbK (by simpa using hab) fun i hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      simp
    rw [hFeq, Finset.sum_pair fun h => hab (by simpa using congrFun h 0), hc, hc,
      if_pos (And.intro hai haK), if_pos (And.intro hbi hbK)]
    by_cases h : Fin.cons a (Fin.tail v) ∈ P
    · rw [if_pos h, if_neg (hiff.1 h), add_neg_cancel]
    · rw [if_neg h, if_pos (by_contra fun h' => h (hiff.2 h')), neg_add_cancel]

omit [DecidableEq U] in
/-- The value of a pushed chain at a tuple with at most one source. -/
theorem push_apply_of_unique {m : ℕ} {f : U → U'} {c : (Fin m → U) →₀ ℤ} {t : Fin m → U'}
    {s : Fin m → U} (hs : f ∘ s = t) (h : ∀ r ∈ c.support, f ∘ r = t → r = s) :
    push f c t = c s := by
  classical
  rw [push, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
    Finset.sum_eq_single s (fun r hr hrs => ?_) fun hn => ?_]
  · rw [hs, Finsupp.single_eq_same]
  · exact Finsupp.single_eq_of_ne fun e => hrs (h r hr e.symm)
  · rw [Finsupp.notMem_support_iff.1 hn, Finsupp.single_zero, Finsupp.zero_apply]

/-- The chain of a renamed orientation is the renamed chain. -/
theorem IsOrientationChain.map [DecidableEq U'] (hc : IsOrientationChain K P c) {e : U → U'}
    (he : Set.InjOn e K.vertices) (hP : K.IsOrientation P) :
    IsOrientationChain (K.map e) ((fun v => e ∘ v) '' P) (push e c) := by
  classical
  intro w
  by_cases hw : ∃ v : Fin 4 → U, (∀ i, v i ∈ K.vertices) ∧ e ∘ v = w
  · obtain ⟨v, hv, rfl⟩ := hw
    have hvs : ∀ {r : Fin 4 → U}, (∀ i, r i ∈ K.vertices) → e ∘ r = e ∘ v → r = v :=
      fun {r} hr h => funext fun i => he (hr i) (hv i) (congrFun h i)
    rw [push_apply_of_unique rfl fun r hr => hvs fun i => subset_vertices_of_mem
      (hc.mem_of_mem_support hr).2 (Finset.mem_image_of_mem r (Finset.mem_univ i)), hc v]
    have hinj : Injective (e ∘ v) ↔ Injective v := ⟨fun h => h.of_comp, fun h i j hij =>
      h (he (hv i) (hv j) hij)⟩
    have hmem : Finset.univ.image (e ∘ v) ∈ (K.map e).faces ↔
        Finset.univ.image v ∈ K.faces := by
      rw [← Finset.image_image]
      refine ⟨fun ⟨s, hs, hse⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
      have hv' : (Finset.univ.image v : Set U) ⊆ K.vertices := fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hv i
      have heq : s = Finset.univ.image v :=
        (subset_of_image_subset_image he (subset_vertices_of_mem hs) hv' hse.le).antisymm
          (subset_of_image_subset_image he hv' (subset_vertices_of_mem hs) hse.ge)
      exact heq ▸ hs
    have hPP : e ∘ v ∈ (fun r => e ∘ r) '' P ↔ v ∈ P := ⟨fun ⟨r, hr, h⟩ => hvs (fun i =>
      subset_vertices_of_mem (hP.1 r hr).2 (Finset.mem_image_of_mem r (Finset.mem_univ i))) h ▸ hr,
      fun h => ⟨v, h, rfl⟩⟩
    simp only [hinj, hmem, hPP]
  · rw [if_neg]
    · refine Finsupp.notMem_support_iff.1 fun h => hw ?_
      obtain ⟨v, hv, hvw⟩ := exists_of_mem_support_push h
      exact ⟨v, fun i => subset_vertices_of_mem (hc.mem_of_mem_support hv).2
        (Finset.mem_image_of_mem v (Finset.mem_univ i)), hvw⟩
    · rintro ⟨-, t, ht, htw⟩
      have hex : ∀ i, ∃ x ∈ t, e x = w i := fun i => Finset.mem_image.1 (by
        rw [show t.image e = Finset.univ.image w from htw]
        exact Finset.mem_image_of_mem w (Finset.mem_univ i))
      choose v hvt hvw using hex
      exact hw ⟨v, fun i => subset_vertices_of_mem ht (hvt i), funext hvw⟩

end Chain

section Star

variable {A : Set (Finset U)} {u v w : U}

/-- Starring an edge of a complex is its stellar subdivision. -/
theorem generated_starEdge (hA : IsComplex A) (hwu : w ≠ u) (hwv : w ≠ v) (hw : w ∉ verts A) :
    generated (starEdge u v w A) = (generated A).stellarSubdivisionB {u, v} w := by
  have hwe : w ∉ ({u, v} : Finset U) := by simp [hwu, hwv]
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  change s ∈ (generated (starEdge u v w A)).faces ↔
    (s ∈ (generated A).faces ∧ ¬ {u, v} ⊆ s) ∨
      (w ∈ s ∧ ¬ {u, v} ⊆ s.erase w ∧ s.erase w ∪ {u, v} ∈ (generated A).faces)
  rw [mem_generated hA.starEdge, mem_generated hA, mem_generated hA]
  constructor
  · rintro ⟨hne, hns, hs⟩
    by_cases hws : w ∈ s
    · rw [if_pos hws] at hs
      exact Or.inr ⟨hws, fun h => hns (h.trans (Finset.erase_subset _ _)),
        ((Finset.insert_nonempty u {v}).mono Finset.subset_union_right), hs⟩
    · rw [if_neg hws] at hs
      exact Or.inl ⟨⟨hne, hs⟩, hns⟩
  · rintro (⟨⟨hne, hs⟩, hns⟩ | ⟨hws, hns, -, hs⟩)
    · exact ⟨hne, hns, by rwa [if_neg (notMem_of_notMem_verts hw hs)]⟩
    · exact ⟨⟨w, hws⟩, fun h => hns fun x hx => Finset.mem_erase.2
        ⟨fun e => hwe (e ▸ hx), h hx⟩, by rwa [if_pos hws]⟩

omit [DecidableEq U] in
/-- The vertices of the complex of a family lie among those of the family. -/
theorem vertices_generated_subset : (generated A).vertices ⊆ verts A := fun x hx =>
  subset_verts hx (Finset.mem_singleton_self x)

/-- The ordering with the new vertex at the place of an end is positive for the induced
orientation exactly when the ordering itself is. -/
theorem update_mem_stellarOrientation_iff (hA : IsComplex A) (huv : u ≠ v) (hw : w ∉ verts A)
    {P : Set (Fin 4 → U)} (hP : (generated A).IsOrientation P) {t : Fin 4 → U}
    (he : {u, v} ⊆ Finset.univ.image t) {i : Fin 4} (hi : t i = u) :
    update t i w ∈ PreAbstractSimplicialComplex.stellarOrientation P {u, v} w ↔ t ∈ P := by
  have hwf : ∀ r ∈ P, ∀ l, r l ≠ w := fun r hr l e => hw
    ⟨_, ((mem_generated hA).1 (hP.1 r hr).2).2, e ▸ Finset.mem_image_of_mem r (Finset.mem_univ l)⟩
  refine ⟨?_, fun h => Or.inr ⟨t, h, i, he, hi ▸ Finset.mem_insert_self u {v}, rfl⟩⟩
  rintro (⟨h, -⟩ | ⟨r, hr, j, -, hju, hrt⟩)
  · exact absurd (update_self i w t) (hwf _ h i)
  obtain rfl : j = i := by
    by_contra hne
    refine hwf r hr i ?_
    rw [← update_of_ne (Ne.symm hne) w r, ← congrFun hrt i, update_self]
  have hoff : ∀ l, l ≠ j → r l = t l := fun l hl => by
    rw [← update_of_ne hl w r, ← congrFun hrt l, update_of_ne hl]
  suffices r = t from this ▸ hr
  funext l
  rcases eq_or_ne l j with rfl | hl
  swap
  · exact hoff l hl
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1 (he (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self v)))
  have hml : m ≠ l := fun e => huv (hi.symm.trans (e ▸ hm))
  rcases Finset.mem_insert.1 hju with h | h
  · rw [h, hi]
  · refine absurd ((hP.1 r hr).1 ?_) hml.symm
    rw [Finset.mem_singleton.1 h, hoff m hml, hm]

/-- Sending the new vertex back to an end takes the chain of the induced orientation to that of
the orientation. -/
theorem push_update_eq_of_stellarOrientation (hA : IsComplex A) (huv : u ≠ v)
    (hw : w ∉ verts A) {P : Set (Fin 4 → U)}
    (hK : (generated A).IsSingularManifold) {c c' : (Fin 4 → U) →₀ ℤ}
    (hc : IsOrientationChain (generated A) P c)
    (hc' : IsOrientationChain ((generated A).stellarSubdivisionB {u, v} w)
      (PreAbstractSimplicialComplex.stellarOrientation P {u, v} w) c')
    (hd : IsCycle (starEdge u v w A) c') (hP : (generated A).IsOrientation P) :
    push (update id w u) c' = c := by
  classical
  have hwf : ∀ f ∈ (generated A).faces, w ∉ f := fun f hf =>
    notMem_of_notMem_vertices (fun h => hw (vertices_generated_subset h)) hf
  have hpd := IsCycle.push_update hd hA
  refine Finsupp.ext fun t => ?_
  by_cases ht : Injective t ∧ Finset.univ.image t ∈ (generated A).faces
  swap
  · rw [hc t, if_neg ht]
    refine Finsupp.notMem_support_iff.1 fun h => ht ⟨hpd.injective_of_mem_support h,
      (mem_generated hA).2 ⟨Finset.univ_nonempty.image _, hpd.image_mem t h⟩⟩
  obtain ⟨hti, htK⟩ := ht
  have hwt : ∀ i, t i ≠ w := fun i e =>
    hwf _ htK (e ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
  -- a source of `t` is `t` or has the new vertex at the place of `u`
  have hsrc : ∀ r ∈ c'.support, update id w u ∘ r = t → r ≠ t → ∀ i, t i = u →
      r = update t i w := by
    intro r hr hrt hne i hi
    have hj : ∀ j, r j ≠ w → r j = t j := fun j hj => by
      rw [← hrt, comp_apply, update_of_ne hj, id]
    obtain ⟨j, hjw⟩ : ∃ j, r j = w := by
      by_contra h
      exact hne (funext fun j => hj j fun e => h ⟨j, e⟩)
    have htj : t j = u := by rw [← hrt, comp_apply, hjw, update_self]
    obtain rfl : j = i := hti (htj.trans hi.symm)
    funext l
    rcases eq_or_ne l j with rfl | hl
    · rw [update_self, hjw]
    · rw [update_of_ne hl]
      exact hj l fun e => hl ((hc'.mem_of_mem_support hr).1 (e.trans hjw.symm))
  by_cases he : {u, v} ⊆ Finset.univ.image t
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (he (Finset.mem_insert_self u {v}))
    obtain ⟨hsi, hsK⟩ := image_update_mem_stellarSubdivision
      (fun h => hw (vertices_generated_subset h)) hti htK he (i := i)
      (by rw [hi]; exact Finset.mem_insert_self u {v})
    have hs : update id w u ∘ update t i w = t := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [comp_apply, update_self, update_self, hi]
      · rw [comp_apply, update_of_ne hj, update_of_ne (hwt j), id]
    rw [push_apply_of_unique hs fun r hr hrt => hsrc r hr hrt (fun e => ?_) i hi, hc', hc t,
      if_pos (And.intro hsi hsK), if_pos (And.intro hti htK)]
    swap
    · rcases mem_stellarSubdivision.1 (e ▸ (hc'.mem_of_mem_support hr).2) with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h he, hwf _ htK h]
    exact if_congr (update_mem_stellarOrientation_iff hA huv hw hP he hi) rfl rfl
  · have htK' : Finset.univ.image t ∈ ((generated A).stellarSubdivisionB {u, v} w).faces :=
      Or.inl ⟨htK, he⟩
    rw [push_apply_of_unique (s := t) ?_ fun r hr hrt => by_contra fun hne => ?_, hc', hc t,
      if_pos (And.intro hti htK'), if_pos (And.intro hti htK)]
    · refine if_congr ⟨?_, fun h => Or.inl ⟨h, he⟩⟩ rfl rfl
      rintro (⟨h, -⟩ | ⟨t', -, j, -, -, htt⟩)
      · exact h
      · exact absurd (by rw [htt, update_self]) (hwt j)
    · exact funext fun j => update_of_ne (hwt j) _ _
    · obtain ⟨hri, hrK⟩ := hc'.mem_of_mem_support hr
      obtain ⟨i, hriw⟩ : ∃ i, r i = w := by
        by_contra h
        exact hne (funext fun j => by
          rw [← hrt, comp_apply, update_of_ne fun e => h ⟨j, e⟩, id])
      have hti' : t i = u := by rw [← hrt, comp_apply, hriw, update_self]
      have hws : w ∈ Finset.univ.image r := hriw ▸ Finset.mem_image_of_mem r (Finset.mem_univ i)
      obtain ⟨hf, -⟩ | ⟨-, -, hf⟩ := mem_stellarSubdivision.1 hrK
      · exact hwf _ hf hws
      have hvt : v ∉ Finset.univ.image t := fun h =>
        he (Finset.insert_subset (hti' ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
          (Finset.singleton_subset_iff.2 h))
      have hsub : insert v (Finset.univ.image t) ⊆ (Finset.univ.image r).erase w ∪ {u, v} := by
        refine Finset.insert_subset (by simp) fun x hx => ?_
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        rcases eq_or_ne (r j) w with hj | hj
        · rw [show t j = u by rw [← hrt, comp_apply, hj, update_self]]
          simp
        · refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hwt j, ?_⟩)
          rw [← hrt, comp_apply, update_of_ne hj]
          exact Finset.mem_image_of_mem r (Finset.mem_univ j)
      have := (Finset.card_le_card hsub).trans (hK.2.1 _ hf)
      rw [Finset.card_insert_of_notMem hvt, card_image_of_injective_ordering hti] at this
      omega

end Star

section Linked

variable [DecidableEq V] {car : U → Finset V} {K : Set (Finset V)} {φ : U → V}
  {z : (Fin 4 → V) →₀ ℤ} {Pr : PreAbstractSimplicialComplex U → Set (Fin 4 → U) → Prop}
  {A B : Set (Finset U)}

variable (φ z Pr) in
/-- The complex of the family `A` is a singular manifold with an orientation of property `Pr`
whose chain is pushed to `z` by `φ`. -/
def HasOrientedProperty (A : Set (Finset U)) : Prop :=
  ∃ (P : Set (Fin 4 → U)) (c : (Fin 4 → U) →₀ ℤ),
    (generated A).IsSingularManifold ∧ (generated A).IsOrientation P ∧
      IsOrientationChain (generated A) P c ∧ push φ c = z ∧ Pr (generated A) P

omit [DecidableEq U] in
/-- The faces of the complex of a family, with the empty set, form the family. -/
theorem insert_faces_generated (hA : IsComplex A) : insert ∅ (generated A).faces = A := by
  ext s
  rw [Set.mem_insert_iff, mem_generated hA]
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp [hA.empty_mem]
  · simp [h, h.ne_empty]

/-- **Linked complexes share oriented properties.** -/
theorem hasOrientedProperty_iff_of_linked (hK : ∀ M ∈ K, M.card ≤ 4)
    (hφ : ∀ x, φ x ∈ car x) (hφcar : ∀ x y, car x = car y → φ x = φ y)
    (hstar : ∀ (L : PreAbstractSimplicialComplex U) Q (u v w : U), L.IsSingularManifold →
      L.IsOrientation Q → {u, v} ∈ L.faces → u ≠ v → w ∉ L.vertices →
      car w = car u ∪ car v → (∀ f ∈ L.faces, ∃ M ∈ K, f.biUnion car ⊆ M) →
      (Pr L Q ↔ Pr (L.stellarSubdivisionB {u, v} w)
        (PreAbstractSimplicialComplex.stellarOrientation Q {u, v} w)))
    (hmap : ∀ (L : PreAbstractSimplicialComplex U) Q (e : U → U), L.IsSingularManifold →
      L.IsOrientation Q → Set.InjOn e L.vertices → (∀ x ∈ L.vertices, car (e x) = car x) →
      (∀ f ∈ L.faces, ∃ M ∈ K, f.biUnion car ⊆ M) →
      (Pr L Q ↔ Pr (L.map e) ((fun r => e ∘ r) '' Q)))
    (h : Linked car K A B) :
    HasOrientedProperty φ z Pr A ↔ HasOrientedProperty φ z Pr B := by
  induction h with
  | rel A B hstep =>
    cases hstep with
    | edge u v w hA huv hwu hwv hw hcw hc hc' =>
      by_cases hedge : {u, v} ∈ A
      swap
      · rw [starEdge_eq_self (fun s hs hsub => hedge (hA.mono hs hsub)) hw]
      have hwK : w ∉ (generated A).vertices := fun h => hw (vertices_generated_subset h)
      have he : {u, v} ∈ (generated A).faces :=
        (mem_generated hA).2 ⟨Finset.insert_nonempty _ _, hedge⟩
      have hcarA : ∀ f ∈ (generated A).faces, ∃ M ∈ K, f.biUnion car ⊆ M := fun f hf =>
        ⟨_, hc f ((mem_generated hA).1 hf).2, subset_rfl⟩
      have hgen := generated_starEdge hA hwu hwv hw
      have hstep : ∀ (P : Set (Fin 4 → U)) c, (hK₀ : (generated A).IsSingularManifold) →
          (hP : (generated A).IsOrientation P) → IsOrientationChain (generated A) P c →
          ∃ P' c', (generated (starEdge u v w A)).IsSingularManifold ∧
            (generated (starEdge u v w A)).IsOrientation P' ∧
            P' = PreAbstractSimplicialComplex.stellarOrientation P {u, v} w ∧
            IsOrientationChain (generated (starEdge u v w A)) P' c' ∧ push φ c' = push φ c ∧
            (Pr (generated A) P ↔ Pr (generated (starEdge u v w A)) P') := by
        intro P c hK₀ hP hc₀
        have hS := hP.stellarOrientation hK₀ he hwK
        have hiff := hstar _ _ u v w hK₀ hP he huv hwK hcw hcarA
        have hK₁ : (generated (starEdge u v w A)).IsSingularManifold :=
          hgen ▸ hK₀.stellarSubdivisionB he hwK
        obtain ⟨c', hc₁, hcyc⟩ := exists_isOrientationChain hK₁ (P :=
          PreAbstractSimplicialComplex.stellarOrientation P {u, v} w) (hgen ▸ hS)
        rw [insert_faces_generated hA.starEdge] at hcyc
        refine ⟨_, c', hK₁, hgen ▸ hS, rfl, hc₁, ?_, hgen ▸ hiff⟩
        rw [hgen] at hc₁
        rw [← push_update_eq_of_stellarOrientation hA huv hw hK₀ hc₀ hc₁ hcyc hP, push_push]
        refine hcyc.push_eq_push (fun M hM => hK M hM) hc' (fun x _ => hφ x) fun x _ => ?_
        rcases eq_or_ne x w with rfl | hx
        · simpa using hcw ▸ Finset.mem_union_left _ (hφ u)
        · simpa [update_of_ne hx] using hφ x
      constructor
      · rintro ⟨P, c, hK₀, hP, hc₀, hz, hPr⟩
        obtain ⟨P', c', hK₁, hP', -, hc₁, hpush, hiff⟩ := hstep P c hK₀ hP hc₀
        exact ⟨P', c', hK₁, hP', hc₁, hpush.trans hz, hiff.1 hPr⟩
      · rintro ⟨P', c', hK₁, hP', hc₁, hz, hPr⟩
        rw [hgen] at hK₁ hP'
        have hK₀ := IsSingularManifold.of_stellarSubdivision he hwK hK₁
        obtain ⟨P, hP, rfl⟩ := hP'.exists_stellarOrientation_eq hK₀.2.1 he hwK
        obtain ⟨c, hc₀, -⟩ := exists_isOrientationChain hK₀ hP
        obtain ⟨P₁, c₁, -, -, rfl, hc₂, hpush, hiff⟩ := hstep P c hK₀ hP hc₀
        obtain rfl := hc₁.unique hc₂
        exact ⟨P, c, hK₀, hP, hc₀, hpush.symm.trans hz, hiff.2 hPr⟩
    | rename e hA he hcar hc hc' =>
      have hev : Set.InjOn e (generated A).vertices := he.mono vertices_generated_subset
      have hcarA : ∀ f ∈ (generated A).faces, ∃ M ∈ K, f.biUnion car ⊆ M := fun f hf =>
        ⟨_, hc f ((mem_generated hA).1 hf).2, subset_rfl⟩
      have hgen := generated_image hA e
      have hpush : ∀ {P c}, IsOrientationChain (generated A) P c →
          push φ (push e c) = push φ c := fun {P c} h => by
        rw [push_push]
        refine push_congr fun r hr => funext fun i => hφcar _ _ (hcar _ ?_)
        exact vertices_generated_subset (subset_vertices_of_mem (h.mem_of_mem_support hr).2
          (Finset.mem_image_of_mem r (Finset.mem_univ i)))
      have hiff : ∀ {P}, (generated A).IsSingularManifold → (generated A).IsOrientation P →
          (Pr (generated A) P ↔ Pr ((generated A).map e) ((fun r => e ∘ r) '' P)) :=
        fun h₁ h₂ => hmap _ _ e h₁ h₂ hev
          (fun x hx => hcar x (vertices_generated_subset hx)) hcarA
      rw [HasOrientedProperty, HasOrientedProperty, hgen]
      constructor
      · rintro ⟨P, c, hK₀, hP, hc₀, hz, hPr⟩
        exact ⟨_, push e c, hK₀.map_of_injOn hev, hP.map_of_injOn hev, hc₀.map hev hP,
          (hpush hc₀).trans hz, (hiff hK₀ hP).1 hPr⟩
      · rintro ⟨P', c', hK₁, hP', hc₁, hz, hPr⟩
        have hK₀ := IsSingularManifold.of_map hev hK₁
        obtain ⟨P, hP, rfl⟩ := hP'.exists_image_eq hev
        obtain ⟨c, hc₀, -⟩ := exists_isOrientationChain hK₀ hP
        obtain rfl := hc₁.unique (hc₀.map hev hP)
        exact ⟨P, c, hK₀, hP, hc₀, (hpush hc₀).symm.trans hz, (hiff hK₀ hP).2 hPr⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Linked

end Canon.Stellar

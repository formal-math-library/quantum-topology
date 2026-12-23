/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Sites
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndCollar

/-!
# The sheet at a vertex inside a surface

In a decorated bordism, also at its ends, the triangles of a surface at a vertex inside it are
joined around the vertex.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.reflTransGen_support`: an isomorphism reflects the linking of
  simplices within a stratum;
* `DefectTQFT.surfaceJoined_of_reflTransGen`: linked simplices in a link join the triangles over
  them;
* `DefectTQFT.Prebordism.IsDecorated.surfaceJoined_of_mem`: the triangles at a surface vertex.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- An isomorphism links the supports over the two ends of a segment within a stratum. -/
theorem Iso.reflTransGen_segment (Φ : P.Iso Q) {x : Σ i, L i} (p q : Q.Space)
    (hp : Q.labelAt p = some x) (hq : Q.labelAt q = some x)
    (hsub : Q.support p.1 ⊆ Q.support q.1) :
    Relation.ReflTransGen (IsStratumStep P x)
        (P.support (Φ.toHomeomorph.symm p).1) (P.support (Φ.toHomeomorph.symm q).1) ∧
      Relation.ReflTransGen (IsStratumStep P x)
        (P.support (Φ.toHomeomorph.symm q).1) (P.support (Φ.toHomeomorph.symm p).1) := by
  have hmem : ∀ τ : Set.Icc (0 : ℝ) 1, (1 - τ.1) • p.1 + τ.1 • q.1 ∈ Q.points := fun τ => by
    refine mem_points_of_mem_faces q.2.2.2.1 (fun v => ?_) (fun v hv => ?_) ?_
    · have := p.2.1 v
      have := q.2.1 v
      have := τ.2.1
      have := τ.2.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp [eq_zero_of_support_subset p hsub hv, eq_zero_of_support_subset q subset_rfl hv]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hV : Q.support q.1 ⊆ Q.vertexFinset := filter_subset _ _
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_eq_one Q p hV hsub,
        sum_eq_one Q q hV subset_rfl]
      ring
  let γ : Set.Icc (0 : ℝ) 1 → Q.Space := fun τ => ⟨_, hmem τ⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hlab : ∀ τ, Q.labelAt (γ τ) = some x := fun τ => by
    by_cases h0 : τ.1 = 0
    · rw [show γ τ = p from Subtype.ext (by simp [γ, h0])]
      exact hp
    · have hsupp : Q.support (γ τ).1 = Q.support q.1 := by
        ext v
        simp only [mem_support, γ]
        refine and_congr_right fun hvV => ⟨fun h hqv => h ?_, fun hqv h => ?_⟩
        · have hpv : p.1 v = 0 := by
            by_contra hpv
            exact (mem_support.1 (hsub (mem_support.2 ⟨hvV, hpv⟩))).2 hqv
          simp [hpv, hqv]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
          have h1 : 0 < τ.1 * q.1 v :=
            mul_pos (lt_of_le_of_ne τ.2.1 (Ne.symm h0)) ((q.2.1 v).lt_of_ne' hqv)
          have h2 : 0 ≤ (1 - τ.1) * p.1 v := mul_nonneg (by linarith [τ.2.2]) (p.2.1 v)
          linarith
      rw [labelAt, hsupp]
      exact hq
  have hC : ∀ z ∈ Set.range (Φ.toHomeomorph.symm ∘ γ), P.labelAt z = some x := by
    rintro _ ⟨τ, rfl⟩
    rw [Function.comp_apply, ← hlab τ, ← Φ.labelAt_eq, Homeomorph.apply_symm_apply]
  have h0 : Φ.toHomeomorph.symm p ∈ Set.range (Φ.toHomeomorph.symm ∘ γ) :=
    ⟨⟨0, by simp⟩, congrArg Φ.toHomeomorph.symm (Subtype.ext (by simp [γ]))⟩
  have h1 : Φ.toHomeomorph.symm q ∈ Set.range (Φ.toHomeomorph.symm ∘ γ) :=
    ⟨⟨1, by simp⟩, congrArg Φ.toHomeomorph.symm (Subtype.ext (by simp [γ]))⟩
  have hpre := isPreconnected_range (Φ.toHomeomorph.symm.continuous.comp hγ)
  exact ⟨StratifiedComplex.reflTransGen_support hpre hC h0 h1,
    StratifiedComplex.reflTransGen_support hpre hC h1 h0⟩

/-- An isomorphism reflects the linking of simplices within a stratum. -/
theorem Iso.reflTransGen_support (Φ : P.Iso Q) {x : Σ i, L i}
    (hQ : ∀ s t, Q.label s = some x → Q.label t = some x →
      Relation.ReflTransGen (IsStratumStep Q x) s t)
    {s t : Finset ℕ} (hs : P.label s = some x) (ht : P.label t = some x) :
    Relation.ReflTransGen (IsStratumStep P x) s t := by
  obtain ⟨a, ha⟩ := exists_support_eq (P := P) (s := s) (mem_faces.2 (by rw [hs]; rfl))
  obtain ⟨b, hb⟩ := exists_support_eq (P := P) (s := t) (mem_faces.2 (by rw [ht]; rfl))
  have hax : P.labelAt a = some x := by rw [labelAt, ha, hs]
  have hbx : P.labelAt b = some x := by rw [labelAt, hb, ht]
  suffices key : ∀ v, Relation.ReflTransGen (IsStratumStep Q x)
      (Q.support (Φ.toHomeomorph a).1) v →
      Q.label v = some x ∧ ∀ q : Q.Space, Q.support q.1 = v →
        Relation.ReflTransGen (IsStratumStep P x) s (P.support (Φ.toHomeomorph.symm q).1) by
    have h := (key _ (hQ _ _ ((Φ.labelAt_eq a).trans hax) ((Φ.labelAt_eq b).trans hbx))).2
      (Φ.toHomeomorph b) rfl
    rwa [Homeomorph.symm_apply_apply, hb] at h
  intro v hv
  induction hv with
  | refl =>
    refine ⟨(Φ.labelAt_eq a).trans hax, fun q hq => ?_⟩
    have hqx : Q.labelAt q = some x := by rw [labelAt, hq]; exact (Φ.labelAt_eq a).trans hax
    have h := (Φ.reflTransGen_segment (Φ.toHomeomorph a) q ((Φ.labelAt_eq a).trans hax) hqx
      hq.ge).1
    rwa [Homeomorph.symm_apply_apply, ha] at h
  | @tail u v _ hstep ih =>
    refine ⟨hstep.1, fun q hq => ?_⟩
    obtain ⟨p, hp⟩ := exists_support_eq (P := Q) (s := u) (mem_faces.2 (by rw [ih.1]; rfl))
    have hpx : Q.labelAt p = some x := by rw [labelAt, hp, ih.1]
    have hqx : Q.labelAt q = some x := by rw [labelAt, hq, hstep.1]
    refine (ih.2 p hp).trans ?_
    rcases hstep.2 with h | h
    · exact (Φ.reflTransGen_segment p q hpx hqx (by rw [hp, hq]; exact h)).1
    · exact (Φ.reflTransGen_segment q p hqx hpx (by rw [hp, hq]; exact h)).2

end StratifiedComplex

open StratifiedComplex

variable {k : Type u} [Field k]

/-- The stratum of a surface in the sphere around one of its vertices is connected. -/
theorem reflTransGen_joinSphere {σ : SurfaceLabel k} {o : ℤˣ}
    {S : StratifiedComplex (trivialRTLabel k) 3} {s t : Finset ℕ}
    (hs : (joinSphere 1 (⟨2, σ⟩ : Σ i, trivialRTLabel k i) o S).label s = some ⟨2, σ⟩)
    (ht : (joinSphere 1 (⟨2, σ⟩ : Σ i, trivialRTLabel k i) o S).label t = some ⟨2, σ⟩) :
    Relation.ReflTransGen
      (IsStratumStep (joinSphere 1 (⟨2, σ⟩ : Σ i, trivialRTLabel k i) o S) ⟨2, σ⟩) s t := by
  set J := joinSphere 1 (⟨2, σ⟩ : Σ i, trivialRTLabel k i) o S
  have hchar : ∀ u, J.label u = some ⟨2, σ⟩ ↔
      u.Nonempty ∧ oddPart u = ∅ ∧ evenPart u ⊂ range 3 := fun u => by
    change joinLabel 1 (⟨2, σ⟩ : Σ i, trivialRTLabel k i) S u = _ ↔ _
    unfold joinLabel
    constructor
    · intro h
      split_ifs at h with h1 h2
      · simp only [not_or, not_not] at h1
        exact ⟨nonempty_iff_ne_empty.2 h1.1, h2, h1.2.1⟩
      · have hc := S.card_le h
        have := card_pos.2 (nonempty_iff_ne_empty.2 h2)
        simp only [Fin.isValue, Fin.val_two] at hc
        omega
    · rintro ⟨hne, h2, h3⟩
      rw [if_neg, if_pos h2]
      simp only [not_or, not_not]
      exact ⟨hne.ne_empty, h3, by decide⟩
  have hdown : ∀ u, J.label u = some ⟨2, σ⟩ → ∀ w ∈ u,
      J.label {w} = some ⟨2, σ⟩ ∧ w % 2 = 0 ∧ w / 2 < 3 := by
    intro u hu w hw
    obtain ⟨-, hodd, hev⟩ := (hchar u).1 hu
    have hw2 : w % 2 = 0 := by
      by_contra h
      exact (Finset.notMem_empty (w / 2)) (hodd ▸ mem_oddPart.2 (by
        rwa [show 2 * (w / 2) + 1 = w by omega]))
    have hwr : w / 2 ∈ range 3 :=
      hev.1 (mem_evenPart.2 (by rwa [show 2 * (w / 2) = w by omega]))
    refine ⟨(hchar _).2 ⟨singleton_nonempty w, ?_, ?_⟩, hw2, mem_range.1 hwr⟩
    · ext m; simp [mem_oddPart]; omega
    · refine ⟨fun m hm => ?_, fun h => ?_⟩
      · rwa [show m = w / 2 by rw [mem_evenPart, mem_singleton] at hm; omega]
      · have h0 := h (mem_range.2 (show 0 < 3 by omega))
        have h1 := h (mem_range.2 (show 1 < 3 by omega))
        rw [mem_evenPart, mem_singleton] at h0 h1
        omega
  have hedge : ∀ i j, i < 3 → j < 3 → i ≠ j →
      J.label {2 * i, 2 * j} = some ⟨2, σ⟩ := fun i j hi hj hij => by
    refine (hchar _).2 ⟨insert_nonempty _ _, ?_, ?_⟩
    · ext m; simp [mem_oddPart]; omega
    · refine ⟨fun m hm => ?_, fun h => ?_⟩
      · simp only [mem_evenPart, mem_insert, mem_singleton] at hm
        rw [mem_range]
        omega
      · have h' := h (mem_range.2 (show 3 - i - j < 3 by omega))
        simp only [mem_evenPart, mem_insert, mem_singleton] at h'
        omega
  obtain ⟨w, hw⟩ := ((hchar s).1 hs).1
  obtain ⟨w', hw'⟩ := ((hchar t).1 ht).1
  obtain ⟨h1, h2, h3⟩ := hdown s hs w hw
  obtain ⟨h1', h2', h3'⟩ := hdown t ht w' hw'
  refine .trans (.single ⟨h1, .inr (singleton_subset_iff.2 hw)⟩) (.trans ?_
    (.single ⟨ht, .inl (singleton_subset_iff.2 hw')⟩))
  by_cases hww : w = w'
  · rw [hww]
  · obtain ⟨i, rfl⟩ : ∃ i, w = 2 * i := ⟨w / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, w' = 2 * j := ⟨w' / 2, by omega⟩
    exact .trans (.single ⟨hedge i j (by omega) (by omega) (fun h => hww (by omega)),
      .inl (by simp)⟩) (.single ⟨h1', .inr (by simp)⟩)

/-- The stratum of a surface in the model of an end at one of its vertices is connected. -/
theorem reflTransGen_endCone {M : StratifiedComplex (trivialRTLabel k) 1} {a : ℕ} {κ : ℤˣ}
    {σ : SurfaceLabel k} (ha : M.label {a} = some ⟨2, σ⟩) {s t : Finset ℕ}
    (hs : (M.endCone a κ).label s = some ⟨2, σ⟩) (ht : (M.endCone a κ).label t = some ⟨2, σ⟩) :
    Relation.ReflTransGen (IsStratumStep (M.endCone a κ) ⟨2, σ⟩) s t := by
  have hapex : (M.endCone a κ).label {0} = some ⟨2, σ⟩ := by
    rw [label_endCone (mem_faces_endCone.2 ⟨singleton_nonempty 0, by simp,
      by rw [erase_singleton, image_empty, insert_empty_eq]; exact mem_faces.2 (by rw [ha]; rfl)⟩)]
    simpa using ha
  have hins : ∀ u, (M.endCone a κ).label u = some ⟨2, σ⟩ →
      (M.endCone a κ).label (insert 0 u) = some ⟨2, σ⟩ := fun u hu => by
    have huf : u ∈ (M.endCone a κ).faces := mem_faces.2 (by rw [hu]; rfl)
    obtain ⟨hne, hnot, hmem⟩ := mem_faces_endCone.1 huf
    rw [label_endCone (mem_faces_endCone.2 ⟨insert_nonempty _ _,
      by rw [erase_insert_eq_erase]; exact ⟨hnot, hmem⟩⟩), erase_insert_eq_erase,
      ← label_endCone huf, hu]
  exact .trans (.single ⟨hins s hs, .inl (subset_insert 0 s)⟩)
    (.trans (.single ⟨hapex, .inr (singleton_subset_iff.2 (mem_insert_self 0 s))⟩)
      (.trans (.single ⟨hins t ht, .inl (singleton_subset_iff.2 (mem_insert_self 0 t))⟩)
        (.single ⟨ht, .inr (subset_insert 0 t)⟩)))

/-- Simplices linked within a surface in the link of a vertex join the triangles over them. -/
theorem surfaceJoined_of_reflTransGen {K : StratifiedComplex (trivialRTLabel k) 0} {v : ℕ}
    {σ : SurfaceLabel k} {T T' : SurfaceCell K} (hT : v ∈ T.cell) (hT' : v ∈ T'.cell)
    (hl : T.label = σ)
    (h : Relation.ReflTransGen (IsStratumStep (K.link v) ⟨2, σ⟩) (T.cell.erase v)
      (T'.cell.erase v)) :
    SurfaceJoined K {v} T T' := by
  have hlT : (K.link v).label (T.cell.erase v) = some ⟨2, σ⟩ := by
    have hf : T.cell.erase v ∈ (K.link v).faces := by
      refine mem_faces_link.2 ⟨notMem_erase _ _, ?_, by rw [insert_erase hT]; exact T.mem_faces⟩
      exact card_pos.1 (by have := T.card_eq; rw [card_erase_of_mem hT]; omega)
    rw [label_link_of_mem hf, insert_erase hT, T.label_eq, hl]
  suffices key : ∀ u, Relation.ReflTransGen (IsStratumStep (K.link v) ⟨2, σ⟩)
      (T.cell.erase v) u → (K.link v).label u = some ⟨2, σ⟩ ∧
      ∀ S : SurfaceCell K, insert v u ⊆ S.cell → SurfaceJoined K {v} T S from
    (key _ h).2 T' (by rw [insert_erase hT'])
  intro u hu
  induction hu with
  | refl =>
    refine ⟨hlT, fun S hS => ?_⟩
    rw [insert_erase hT] at hS
    rw [SurfaceCell.ext_cell (eq_of_subset_of_card_le hS
      (by have := T.card_eq; have := S.card_eq; omega))]
    exact .refl
  | @tail u w _ hstep ih =>
    refine ⟨hstep.1, fun S hS => ?_⟩
    obtain ⟨hvu, -, -⟩ := mem_faces_link.1
      (show u ∈ (K.link v).faces from mem_faces.2 (by rw [ih.1]; rfl))
    have hwf : w ∈ (K.link v).faces := mem_faces.2 (by rw [hstep.1]; rfl)
    obtain ⟨hvw, hwne, -⟩ := mem_faces_link.1 hwf
    rcases hstep.2 with hsub | hsub
    · exact ih.2 S ((insert_subset_insert v hsub).trans hS)
    · rcases eq_or_ne w u with rfl | hne
      · exact ih.2 S hS
      have huw := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      have hcu := (K.link v).card_le ih.1
      have := hwne.card_pos
      simp only [Fin.isValue, Fin.val_two] at hcu
      have hu_eq : (K.link v).label u = K.label (insert v u) :=
        label_link_of_mem (mem_faces.2 (by rw [ih.1]; rfl))
      let Su : SurfaceCell K := SurfaceCell.mk (insert v u) σ (hu_eq ▸ ih.1)
        (by rw [card_insert_of_notMem hvu]; omega)
      refine Relation.ReflTransGen.tail (b := Su) (ih.2 Su subset_rfl) ⟨insert v w, σ,
        singleton_subset_iff.2 (mem_insert_self v w), insert_subset_insert v hsub, hS,
        by rw [card_insert_of_notMem hvw]; omega, ?_⟩
      rw [← label_link_of_mem hwf]
      exact hstep.1


namespace Prebordism.IsDecorated

variable {M N : DefectObj (trivialRTData k)} {W : Prebordism M N}

/-- The stratum of a surface in the link of one of its vertices is connected. -/
theorem reflTransGen_link (hW : W.IsDecorated) {v : ℕ} {σ : SurfaceLabel k}
    (hv : W.complex.label {v} = some ⟨2, σ⟩) {s t : Finset ℕ}
    (hs : (W.complex.link v).label s = some ⟨2, σ⟩)
    (ht : (W.complex.link v).label t = some ⟨2, σ⟩) :
    Relation.ReflTransGen (IsStratumStep (W.complex.link v) ⟨2, σ⟩) s t := by
  have hend : ∀ (O : DefectObj (trivialRTData k)) (f : ℕ → ℕ) (κ : ℤˣ),
      (∀ r ∈ O.complex.faces, W.complex.label (r.image f) = O.complex.label r) →
      (∀ a ∈ O.complex.vertices, EquivalentRel (O.complex.link a).faces
        (W.complex.link (f a), f) (O.complex.endCone a κ, (· + 1))) →
      v ∈ f '' O.complex.vertices →
      Relation.ReflTransGen (IsStratumStep (W.complex.link v) ⟨2, σ⟩) s t := by
    rintro O f κ hlab hcone ⟨a, ha, rfl⟩
    obtain ⟨Φ, -⟩ := hcone a ha
    refine Φ.reflTransGen_support (fun u w hu hw => reflTransGen_endCone ?_ hu hw) hs ht
    rw [← hlab {a} ha, image_singleton, hv]
    rfl
  by_cases hi : v ∈ W.inMap '' M.complex.vertices
  · exact hend M _ _ hW.label_in hW.cone_in hi
  by_cases ho : v ∈ W.outMap '' N.complex.vertices
  · exact hend N _ _ hW.label_out hW.cone_out ho
  obtain ⟨x, o, hx, -, hcase⟩ :=
    hW.isModelled v (mem_faces.2 (by rw [hv]; rfl)) hi ho
  have key : ∀ (z : Σ i, trivialRTLabel k i), z = ⟨2, σ⟩ → ∀ S,
      Equivalent (W.complex.link v) (joinSphere 1 z o S) →
      Relation.ReflTransGen (IsStratumStep (W.complex.link v) ⟨2, σ⟩) s t := by
    rintro z rfl S ⟨Φ⟩
    exact Φ.reflTransGen_support (fun u w hu hw => reflTransGen_joinSphere hu hw) hs ht
  rcases hcase with ⟨-, -, he⟩ | ⟨i, y, ε, S, hxy, -, -, -, -, he⟩
  · exact key x (Option.some.inj (hx.symm.trans hv)) _ he
  · exact key _ (hxy ▸ Option.some.inj (hx.symm.trans hv)) S he

/-- The triangles of a surface at a vertex inside it are joined there. -/
theorem surfaceJoined_of_mem (hW : W.IsDecorated) {v : ℕ} {σ : SurfaceLabel k}
    (hv : W.complex.label {v} = some ⟨2, σ⟩) {T T' : SurfaceCell W.complex}
    (hT : v ∈ T.cell) (hT' : v ∈ T'.cell) (hl : T.label = σ) (hl' : T'.label = σ) :
    SurfaceJoined W.complex {v} T T' := by
  have hlink : ∀ S : SurfaceCell W.complex, v ∈ S.cell → S.label = σ →
      (W.complex.link v).label (S.cell.erase v) = some ⟨2, σ⟩ := fun S hS hSl => by
    have hf : S.cell.erase v ∈ (W.complex.link v).faces := by
      refine mem_faces_link.2 ⟨notMem_erase _ _, ?_, by rw [insert_erase hS]; exact S.mem_faces⟩
      exact card_pos.1 (by have := S.card_eq; rw [card_erase_of_mem hS]; omega)
    rw [label_link_of_mem hf, insert_erase hS, S.label_eq, hSl]
    rfl
  exact surfaceJoined_of_reflTransGen hT hT' hl
    (hW.reflTransGen_link hv (hlink T hT hl) (hlink T' hT' hl'))

end Prebordism.IsDecorated

end DefectTQFT

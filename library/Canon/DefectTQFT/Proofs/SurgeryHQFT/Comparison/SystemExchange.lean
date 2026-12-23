/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SideCentres

/-!
# The state sum of a system along an exchange

An exchange of a pattern keeps the middles and vertices that lie outside the open part of its
sides, with their degrees and states.  So either system's sum is one sum over these of the weights
of the other tetrahedra times the sum of its side, and the identity of the pattern makes the two
equal.

## Main results

* `DefectTQFT.SurgeryHQFT.systemSum_eq_sum_sideSum`: the sum of a system around a side.
* `DefectTQFT.SurgeryHQFT.systemSum_exchange`: an exchange keeps the sum.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace DefectTQFT

namespace TetraSystem

open ModelBall (point)
open StateSum (sideEdges sideTriangles triangleVertex)

variable {W Z : Type} [TopologicalSpace W] {B : Set W} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z}
  {F : Z → W} {inner : Set Z} {T T' : TetraSystem W B} {P : Finset (Fin 5)}
  {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}

theorem triangleVertex_eq {p q : Fin 5} (h : p < q) (i : Fin 3) :
    triangleVertex (p, q) i = q.succAbove ((place q p).succAbove i) := by
  revert h i
  revert p q
  decide

namespace IsOpenSide

variable (h : IsOpenSide c F inner T P old)

include h in
theorem injOn_cells : InjOn old ↑P := fun p hp q hq e => by
  have hb : ∀ r ∉ P, point p stdSimplex.barycenter r ≠ 0 := fun r hr => by
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (show r ≠ p from fun e => hr (e ▸ hp))
    rw [ModelBall.point_apply]
    exact show (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 i ≠ 0 by simp
  have hF : F (c p stdSimplex.barycenter) = F (c q stdSimplex.barycenter) := by
    rw [← h.cell_eq p hp, ← h.cell_eq q hq, e]
  have hpt := h.point_eq p hp q hq _ _
    (h.injective_inner _ _ ((h.inner_iff p hp _).2 hb) hF)
  by_contra hne
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  have h0 := DFunLike.congr_fun hpt q
  rw [← hi, ModelBall.point_apply, hi, ModelBall.point_apply_self] at h0
  exact (show (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 i ≠ 0 by simp) h0

variable (h' : IsOpenSide c F inner T' Pᶜ new)
  (hout : ∀ t ∉ old '' ↑P, ∃ t', T'.cell t' = T.cell t)

include h h' hout

/-- Middles of edges outside the open part pass to the other system. -/
theorem edgeCentres_filter_subset :
    T.edgeCentres.filter (fun x => x ∉ F '' inner) ⊆ T'.edgeCentres := by
  intro z hz
  simp only [Finset.mem_filter, mem_edgeCentres] at hz ⊢
  obtain ⟨⟨t, a, b, hab, rfl⟩, hz⟩ := hz
  by_cases ht : t ∈ old '' ↑P
  · obtain ⟨p, hp, rfl⟩ := ht
    have hlt := Fin.strictMono_succAbove p hab
    have hA := Fin.succAbove_ne p a
    have hB := Fin.succAbove_ne p b
    have e := h.edgeCentre_cells hp hA hB
    rw [place_succAbove, place_succAbove] at e
    rw [e] at hz ⊢
    obtain ⟨q, hq, hqab⟩ := Finset.not_subset.1
      (mt (h.edgePoint_mem_inner_iff hp hA hB hlt.ne).2 hz)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqab
    exact ⟨_, _, _, place_lt_place (Ne.symm hqab.1) (Ne.symm hqab.2) hlt,
      h'.edgeCentre_cells hq (Ne.symm hqab.1) (Ne.symm hqab.2)⟩
  · obtain ⟨t', e⟩ := hout t ht
    exact ⟨t', a, b, hab, by rw [edgeCentre, edgeCentre, e]⟩

/-- Middles of faces outside the open part pass to the other system. -/
theorem faceCentres_filter_subset :
    T.faceCentres.filter (fun x => x ∉ F '' inner) ⊆ T'.faceCentres := by
  intro z hz
  simp only [Finset.mem_filter, mem_faceCentres] at hz ⊢
  obtain ⟨⟨t, j, rfl⟩, hz⟩ := hz
  by_cases ht : t ∈ old '' ↑P
  · obtain ⟨p, hp, rfl⟩ := ht
    have hne := Fin.succAbove_ne p j
    have e : T.faceCentre (old p) j = facePoint c F (p, p.succAbove j) := by
      rw [facePoint, place_succAbove, faceCentre, h.cell_eq p hp]
    rw [e] at hz ⊢
    have hq := Finset.mem_compl.2 (mt (h.facePoint_mem_inner_iff hp hne).2 hz)
    exact ⟨_, _, by rw [h.facePoint_comm hne, facePoint, faceCentre, h'.cell_eq _ hq]⟩
  · obtain ⟨t', e⟩ := hout t ht
    exact ⟨t', j, by rw [faceCentre, faceCentre, e]⟩

/-- Vertices outside the open part pass to the other system. -/
theorem vertexPoints_filter_subset :
    T.vertexPoints.filter (fun x => x ∉ F '' inner) ⊆ T'.vertexPoints := by
  intro z hz
  simp only [Finset.mem_filter, mem_vertexPoints] at hz ⊢
  obtain ⟨⟨t, i, rfl⟩, hz⟩ := hz
  by_cases ht : t ∈ old '' ↑P
  · obtain ⟨p, hp, rfl⟩ := ht
    have hne := Fin.succAbove_ne p i
    rw [h.cell_eq p hp, h.coord_mem_inner_iff hp, ← place_succAbove p i, ModelBall.point_vertex hne] at hz
    push Not at hz
    obtain ⟨q, hqP, hq0⟩ := hz
    have hqa : p.succAbove i ≠ q := by
      rintro rfl
      simp at hq0
    refine ⟨new q, place q (p.succAbove i), ?_⟩
    rw [h'.cell_eq q (Finset.mem_compl.2 hqP), h.cell_eq p hp]
    refine congrArg F (h.coord_eq _ _ _ _ ?_)
    rw [ModelBall.point_vertex hqa, ← place_succAbove p i, ModelBall.point_vertex hne, place_succAbove]
  · obtain ⟨t', e⟩ := hout t ht
    exact ⟨t', i, by rw [e]⟩

omit h' hout in
/-- A middle of an edge of a tetrahedron outside the side is outside the open part. -/
theorem edgeCentre_notMem_inner {t : Fin T.card} (ht : t ∉ old '' ↑P) (a b : Fin 4) :
    T.edgeCentre t a b ∉ F '' inner :=
  h.cell_notMem_inner ht _

omit h' hout in
/-- The edges of a face outside the open part are outside it. -/
theorem edgeCentre_succAbove_notMem_inner {t : Fin T.card} {j : Fin 4}
    (hz : T.faceCentre t j ∉ F '' inner) {i l : Fin 3} (hil : i < l) :
    T.edgeCentre t (j.succAbove i) (j.succAbove l) ∉ F '' inner := by
  by_cases ht : t ∈ old '' ↑P
  · obtain ⟨p, hp, rfl⟩ := ht
    have hne := Fin.succAbove_ne p j
    rw [show T.faceCentre (old p) j = facePoint c F (p, p.succAbove j) by
      rw [facePoint, place_succAbove, faceCentre, h.cell_eq p hp],
      h.facePoint_mem_inner_iff hp hne] at hz
    have e := h.edgeCentre_cells hp (Fin.succAbove_ne p (j.succAbove i))
      (Fin.succAbove_ne p (j.succAbove l))
    rw [place_succAbove, place_succAbove] at e
    rw [e, h.edgePoint_mem_inner_iff hp (Fin.succAbove_ne p _) (Fin.succAbove_ne p _)
      (Fin.strictMono_succAbove p (Fin.strictMono_succAbove j hil)).ne]
    intro hsub
    have := hsub (Finset.mem_compl.2 hz)
    simp only [Finset.mem_insert, Finset.mem_singleton,
      Fin.succAbove_right_injective.eq_iff] at this
    exact this.elim (Fin.succAbove_ne j i).symm (Fin.succAbove_ne j l).symm
  · exact h.cell_notMem_inner ht _

end IsOpenSide

end TetraSystem

namespace SurgeryHQFT

open TetraSystem StateSum

variable {W Z : Type} [TopologicalSpace W] {B : Set W} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z}
  {F : Z → W} {inner : Set Z} {T T' : TetraSystem W B} {P : Finset (Fin 5)}
  {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}

variable {G : Type w'} [Group G] {ρ : PathDegree W G} {k : Type*} [Field k] {J I₀ : Type*}
  {gp gn : TetWeights k J I₀} {col : G → Finset J} {st : J → J → J → Finset I₀} {d : J → k}
  {c₀ : k}

/-- The labels of the five vertices for labels on the middles outside the open part. -/
def sideLabel (col : G → Finset J) (hcol : ∀ g, (col g).Nonempty) (g : Fin 5 → Fin 5 → G)
    (P : Finset (Fin 5)) (e : Fin 5 × Fin 5 → W) (χ : W → J) (x : Fin 5 × Fin 5) : J :=
  if x ∈ sideEdges P ∨ x ∈ sideEdges Pᶜ then (hcol (g x.1 x.2)).choose else χ (e x)

/-- The weights of the tetrahedra outside a side. -/
def restWeight (gp gn : TetWeights k J I₀) (T : TetraSystem W B) (S : Finset (Fin T.card))
    (χ : W → J) (s : W → I₀) : k :=
  ∏ t ∈ Sᶜ, cellWeight T gp gn t χ s

variable [Nonempty J] [Nonempty I₀]

/-- **The sum of a system around a side.** -/
theorem systemSum_eq_sum_sideSum (hT : T.IsGlued) (h : IsOpenSide c F inner T P old)
    (hPc : Pᶜ.Nonempty) (hcol : ∀ g, (col g).Nonempty) {σ : Bool}
    (hσ : ∀ p ∈ P, T.positive (old p) = xor σ (decide (Even (p : ℕ))))
    {g : Fin 5 → Fin 5 → G} (hg : ∀ p ∈ P, ∀ a b, a < b → a ≠ p → b ≠ p →
      ρ.deg (T.edge (old p) (place p b) (place p a)) = g a b) :
    systemSum ρ T gp gn col st d c₀ =
      c₀⁻¹ ^ (T.vertexPoints.filter fun x => x ∉ F '' inner).card *
        assignSum (fun p => col (colourDeg ρ T p))
          (T.edgeCentres.filter fun x => x ∉ F '' inner) (fun _ => Classical.arbitrary J) fun χ =>
          (∏ p ∈ T.edgeCentres.filter fun x => x ∉ F '' inner, d (χ p)) *
            assignSum (stateSet T st χ) (T.faceCentres.filter fun x => x ∉ F '' inner)
              (fun _ => Classical.arbitrary I₀) fun s =>
              restWeight gp gn T (P.image old) χ s *
                sideSum gp gn col st d c₀ σ g P (sideLabel col hcol g P (edgePoint c F) χ)
                  (fun x => s (facePoint c F x)) := by
  have hE : T.edgeCentres = (T.edgeCentres.filter fun x => x ∉ F '' inner) ∪
      (sideEdges P).image (edgePoint c F) := by
    rw [← h.filter_edgeCentres, Finset.union_comm, Finset.filter_union_filter_not_eq]
  have hEd : Disjoint (T.edgeCentres.filter fun x => x ∉ F '' inner)
      ((sideEdges P).image (edgePoint c F)) := by
    rw [← h.filter_edgeCentres]
    exact (Finset.disjoint_filter_filter_not _ _ _).symm
  have hFd : T.faceCentres = (T.faceCentres.filter fun x => x ∉ F '' inner) ∪
      (sideTriangles P).image (facePoint c F) := by
    rw [← h.filter_faceCentres, Finset.union_comm, Finset.filter_union_filter_not_eq]
  have hFd' : Disjoint (T.faceCentres.filter fun x => x ∉ F '' inner)
      ((sideTriangles P).image (facePoint c F)) := by
    rw [← h.filter_faceCentres]
    exact (Finset.disjoint_filter_filter_not _ _ _).symm
  have hV : c₀⁻¹ ^ T.vertexPoints.card =
      c₀⁻¹ ^ (T.vertexPoints.filter fun x => x ∉ F '' inner).card *
        if P.card = 4 then c₀⁻¹ else 1 := by
    rw [← Finset.card_filter_add_card_filter_not (s := T.vertexPoints) (fun x => x ∈ F '' inner),
      h.card_filter_vertexPoints hPc, pow_add, mul_comm]
    split_ifs <;> simp
  rw [systemSum, hV, mul_assoc]
  congr 1
  rw [mul_assignSum, hE, assignSum_union hEd, ← hE]
  refine assignSum_congr fun χ hχ _ => ?_
  have hEout : ∀ {χ' : W → J}, (∀ x ∉ (sideEdges P).image (edgePoint c F), χ' x = χ x) →
      ∀ x, x ∉ F '' inner → χ' x = χ x := fun hχ' x hx => hχ' x fun hm => by
    rw [← h.filter_edgeCentres] at hm
    exact hx (Finset.mem_filter.1 hm).2
  have himg : ∀ {t : Fin T.card}, t ∈ (P.image old)ᶜ → t ∉ old '' ↑P := fun ht => by
    simpa using ht
  have key : ∀ χ' : W → J, (∀ x ∈ (sideEdges P).image (edgePoint c F),
      χ' x ∈ col (colourDeg ρ T x)) → (∀ x ∉ (sideEdges P).image (edgePoint c F), χ' x = χ x) →
      (if P.card = 4 then c₀⁻¹ else 1) * ((∏ p ∈ T.edgeCentres, d (χ' p)) *
        assignSum (stateSet T st χ') T.faceCentres (fun _ => Classical.arbitrary I₀) fun s =>
          ∏ t, cellWeight T gp gn t χ' s) =
      (∏ p ∈ T.edgeCentres.filter fun x => x ∉ F '' inner, d (χ p)) *
        assignSum (stateSet T st χ) (T.faceCentres.filter fun x => x ∉ F '' inner)
          (fun _ => Classical.arbitrary I₀) fun s =>
          restWeight gp gn T (P.image old) χ s * ((if P.card = 4 then c₀⁻¹ else 1) *
            ((∏ p ∈ (sideEdges P).image (edgePoint c F), d (χ' p)) *
              assignSum (stateSet T st χ') ((sideTriangles P).image (facePoint c F)) s fun s' =>
                ∏ p ∈ P, cellWeight T gp gn (old p) χ' s')) := by
    intro χ' _ hχ'
    have hoff := hEout hχ'
    have hd : ∏ p ∈ T.edgeCentres, d (χ' p) =
        (∏ p ∈ T.edgeCentres.filter fun x => x ∉ F '' inner, d (χ p)) *
          ∏ p ∈ (sideEdges P).image (edgePoint c F), d (χ' p) := by
      conv_lhs => rw [hE]
      rw [Finset.prod_union hEd]
      exact congrArg (· * _) (Finset.prod_congr rfl fun p hp => by
        rw [hoff p (Finset.mem_filter.1 hp).2])
    have hst : assignSum (stateSet T st χ') T.faceCentres (fun _ => Classical.arbitrary I₀)
        (fun s => ∏ t, cellWeight T gp gn t χ' s) =
        assignSum (stateSet T st χ) (T.faceCentres.filter fun x => x ∉ F '' inner)
          (fun _ => Classical.arbitrary I₀) fun s =>
          restWeight gp gn T (P.image old) χ s *
            assignSum (stateSet T st χ') ((sideTriangles P).image (facePoint c F)) s fun s' =>
              ∏ p ∈ P, cellWeight T gp gn (old p) χ' s' := by
      conv_lhs => rw [hFd, assignSum_union hFd']
      rw [assignSum_congr_col (col' := stateSet T st χ) fun z hz => ?_]
      · refine assignSum_congr fun s _ _ => ?_
        rw [mul_assignSum]
        refine assignSum_congr fun s' _ hs' => ?_
        rw [← Finset.prod_compl_mul_prod (P.image old),
          Finset.prod_image h.injOn_cells]
        refine congrArg (· * _) (Finset.prod_congr rfl fun t ht => ?_)
        have hs : ∀ j, s' (T.faceCentre t j) = s (T.faceCentre t j) := fun j => hs' _ fun hm => by
          rw [← h.filter_faceCentres] at hm
          exact h.cell_notMem_inner (himg ht) _ (Finset.mem_filter.1 hm).2
        simp only [cellWeight, hs, hoff _ (h.edgeCentre_notMem_inner (himg ht) _ _)]
      · obtain ⟨hz, hzi⟩ := Finset.mem_filter.1 hz
        obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hz
        rw [stateSet_faceCentre, stateSet_faceCentre,
          hoff _ (h.edgeCentre_succAbove_notMem_inner hzi (by decide)),
          hoff _ (h.edgeCentre_succAbove_notMem_inner hzi (by decide)),
          hoff _ (h.edgeCentre_succAbove_notMem_inner hzi (by decide))]
    rw [hd, hst]
    simp only [mul_assignSum]
    exact assignSum_congr fun s _ _ => assignSum_congr fun s' _ _ => by ring
  rw [assignSum_congr key, ← mul_assignSum, assignSum_comm, ]
  refine congrArg _ (assignSum_congr fun s _ _ => ?_)
  rw [← mul_assignSum]
  refine congrArg _ ?_
  rw [sideSum, ← mul_assignSum]
  refine congrArg _ ?_
  refine assignSum_image h.injOn_edgePoint rfl (fun x => col (g x.1 x.2)) (fun x hx => ?_)
    (sideLabel col hcol g P (edgePoint c F) χ) fun χ' _ hχ' => ?_
  · simp only [sideEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨p, hp, ha, hb⟩ := exists_mem_ne_of_subset hx.2
    rw [← h.edgeCentre_cells hp ha hb, colourDeg_edgeCentre ρ T hT (place_lt_place ha hb hx.1),
      hg p hp _ _ hx.1 ha hb]
  have hoff := hEout hχ'
  generalize hl : (fun x => if x ∈ sideEdges P then χ' (edgePoint c F x)
    else sideLabel col hcol g P (edgePoint c F) χ x) = l
  have hlx : ∀ x ∈ sideEdges P, χ' (edgePoint c F x) = l x := fun x hx => by
    rw [← hl]
    exact (if_pos hx).symm
  have hlab : ∀ p ∈ P, ∀ a b, a < b → a ≠ p → b ≠ p → χ' (edgePoint c F (a, b)) = l (a, b) := by
    intro p hp a b hab ha hb
    by_cases hx : (a, b) ∈ sideEdges P
    · exact hlx _ hx
    have hx' : (a, b) ∉ sideEdges Pᶜ := fun hm => by
      simp only [sideEdges, Finset.mem_filter, compl_compl] at hm
      have := hm.2.2 hp
      simp [ha.symm, hb.symm] at this
    rw [← hl]
    simp only [if_neg hx]
    rw [sideLabel, if_neg (by simp [hx, hx'])]
    refine hoff _ ?_
    rw [h.edgePoint_mem_inner_iff hp ha hb hab.ne]
    exact fun hsub => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hsub⟩)
  rw [Finset.prod_image h.injOn_edgePoint, Finset.prod_congr rfl fun x hx => by rw [hlx x hx]]
  refine congrArg _ (assignSum_image h.injOn_facePoint rfl _ (fun x hx => ?_)
    (fun x => s (facePoint c F x)) fun s' _ hs' => Finset.prod_congr rfl fun p hp => ?_)
  · obtain ⟨p, q⟩ := x
    simp only [sideTriangles, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hpq, hp, hq⟩ := hx
    have hne : p ≠ q := hpq.ne
    rw [show facePoint c F (p, q) = T.faceCentre (old q) (place q p) by
      rw [h.faceCentre_cells hq hne, min_eq_right hpq.le, max_eq_left hpq.le],
      stateSet_faceCentre]
    simp only [triangleVertex_eq hpq]
    have hedge : ∀ {i m : Fin 3}, i < m → χ' (T.edgeCentre (old q) ((place q p).succAbove i)
        ((place q p).succAbove m)) = l (q.succAbove ((place q p).succAbove i),
        q.succAbove ((place q p).succAbove m)) := fun {i m} him => by
      have hA := Fin.succAbove_ne q ((place q p).succAbove i)
      have hB := Fin.succAbove_ne q ((place q p).succAbove m)
      have := hlab q hq _ _ (Fin.strictMono_succAbove q (Fin.strictMono_succAbove _ him)) hA hB
      rwa [← h.edgeCentre_cells hq hA hB, place_succAbove, place_succAbove] at this
    rw [hedge (by decide), hedge (by decide), hedge (by decide)]
  · have he : ∀ {i m : Fin 4}, i < m →
        χ' (T.edgeCentre (old p) i m) = l (p.succAbove i, p.succAbove m) := fun {i m} him => by
      have hA := Fin.succAbove_ne p i
      have hB := Fin.succAbove_ne p m
      have := hlab p hp _ _ (Fin.strictMono_succAbove p him) hA hB
      rwa [← h.edgeCentre_cells hp hA hB, place_succAbove, place_succAbove] at this
    have hf : ∀ i : Fin 4, s' (T.faceCentre (old p) i) =
        (if (min p (p.succAbove i), max p (p.succAbove i)) ∈ sideTriangles P then
          s' (facePoint c F (min p (p.succAbove i), max p (p.succAbove i)))
        else s (facePoint c F (min p (p.succAbove i), max p (p.succAbove i)))) := fun i => by
      have hne := Fin.succAbove_ne p i
      have e := h.faceCentre_cells hp hne
      rw [place_succAbove] at e
      rw [e]
      split_ifs with hx
      · rfl
      refine hs' _ fun hm => ?_
      obtain ⟨x', hx', hxe⟩ := Finset.mem_image.1 hm
      rw [← h.filter_faceCentres] at hm
      have hi : p.succAbove i ∈ P := by
        refine (h.facePoint_mem_inner_iff hp hne).1 ?_
        have := (Finset.mem_filter.1 hm).2
        rcases le_total p (p.succAbove i) with l' | l'
        · rwa [min_eq_left l', max_eq_right l'] at this
        · rwa [min_eq_right l', max_eq_left l', h.facePoint_comm hne.symm] at this
      refine hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, min_lt_max.2 hne.symm, ?_⟩)
      rcases le_total p (p.succAbove i) with l' | l'
      · simp [min_eq_left l', max_eq_right l', hp, hi]
      · simp [min_eq_right l', max_eq_left l', hp, hi]
    rw [cellWeight, facetWeight, hσ p hp, he (by decide), he (by decide), he (by decide),
      he (by decide), he (by decide), he (by decide), hf, hf, hf, hf]

/-- **An exchange of a pattern keeps the state sum.** -/
theorem systemSum_exchange {outside : Fin T.card → Fin T'.card}
    (hR : IsPatternExchange c F inner T T' P old new outside) (hT : T.IsGlued)
    (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) (hcol : ∀ g, (col g).Nonempty)
    (hid : IsPatternIdentity gp gn col st d c₀ P) :
    systemSum ρ T gp gn col st d c₀ = systemSum ρ T' gp gn col st d c₀ := by
  have h := hR.isOpenSide_old
  have h' := hR.isOpenSide_new
  have hT' := hR.isGlued
  have hpos := hR.positive_outside
  obtain ⟨σ, hσ, hσ₂⟩ := hR.exists_sign
  have hσ' : ∀ q ∈ Pᶜ, T'.positive (new q) = xor (!σ) (decide (Even (q : ℕ))) := fun q hq =>
    hσ₂ q (Finset.mem_compl.1 hq)
  obtain ⟨g₀, hg₀, hold, hnew⟩ := hR.exists_isSide ρ
  let g : Fin 5 → Fin 5 → G := fun a b => g₀ b a
  have hflat : ∀ a b e : Fin 5, a < b → b < e → g₀ e a = g₀ e b * g₀ b a :=
    fun a b e _ _ => (hg₀ e b a).symm
  have hg : ∀ p ∈ P, ∀ a b, a < b → a ≠ p → b ≠ p →
      ρ.deg (T.edge (old p) (place p b) (place p a)) = g₀ b a := fun p hp a b _ ha hb =>
    hold.deg_eq p hp b a hb ha
  have hg' : ∀ q ∈ Pᶜ, ∀ a b, a < b → a ≠ q → b ≠ q →
      ρ.deg (T'.edge (new q) (place q b) (place q a)) = g₀ b a := fun q hq a b _ ha hb =>
    hnew.deg_eq q hq b a hb ha
  have ho : ∀ t ∉ old '' ↑P, ∃ t', T'.cell t' = T.cell t := fun t ht =>
    ⟨_, hR.cell_outside t ht⟩
  have ho' : ∀ t' ∉ new '' ↑Pᶜ, ∃ t, T.cell t = T'.cell t' := fun t' ht' => by
    obtain ⟨t, ht, rfl⟩ := hR.bijOn_outside.surjOn ht'
    exact ⟨t, (hR.cell_outside t ht).symm⟩
  have h₂ : IsOpenSide c F inner T Pᶜᶜ old := by rwa [compl_compl]
  have eE : T.edgeCentres.filter (fun x => x ∉ F '' inner) =
      T'.edgeCentres.filter (fun x => x ∉ F '' inner) := Finset.Subset.antisymm
    (fun x hx => Finset.mem_filter.2
      ⟨h.edgeCentres_filter_subset h' ho hx, (Finset.mem_filter.1 hx).2⟩)
    fun x hx => Finset.mem_filter.2
      ⟨h'.edgeCentres_filter_subset h₂ ho' hx, (Finset.mem_filter.1 hx).2⟩
  have eF : T.faceCentres.filter (fun x => x ∉ F '' inner) =
      T'.faceCentres.filter (fun x => x ∉ F '' inner) := Finset.Subset.antisymm
    (fun x hx => Finset.mem_filter.2
      ⟨h.faceCentres_filter_subset h' ho hx, (Finset.mem_filter.1 hx).2⟩)
    fun x hx => Finset.mem_filter.2
      ⟨h'.faceCentres_filter_subset h₂ ho' hx, (Finset.mem_filter.1 hx).2⟩
  have eV : T.vertexPoints.filter (fun x => x ∉ F '' inner) =
      T'.vertexPoints.filter (fun x => x ∉ F '' inner) := Finset.Subset.antisymm
    (fun x hx => Finset.mem_filter.2
      ⟨h.vertexPoints_filter_subset h' ho hx, (Finset.mem_filter.1 hx).2⟩)
    fun x hx => Finset.mem_filter.2
      ⟨h'.vertexPoints_filter_subset h₂ ho' hx, (Finset.mem_filter.1 hx).2⟩
  have hdeg : ∀ x ∈ T.edgeCentres.filter (fun x => x ∉ F '' inner),
      colourDeg ρ T x = colourDeg ρ T' x := by
    intro x hx
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.1 hx
    obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hx
    by_cases ht : t ∈ old '' ↑P
    · obtain ⟨p, hp, rfl⟩ := ht
      have hA := Fin.succAbove_ne p a
      have hB := Fin.succAbove_ne p b
      have hlt := Fin.strictMono_succAbove p hab
      have e := h.edgeCentre_cells hp hA hB
      rw [place_succAbove, place_succAbove] at e
      rw [e] at hxi
      obtain ⟨q, hq, hqab⟩ := Finset.not_subset.1
        (mt (h.edgePoint_mem_inner_iff hp hA hB hlt.ne).2 hxi)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqab
      rw [colourDeg_edgeCentre ρ T hT hab, e,
        ← h'.edgeCentre_cells hq (Ne.symm hqab.1) (Ne.symm hqab.2),
        colourDeg_edgeCentre ρ T' hT' (place_lt_place (Ne.symm hqab.1) (Ne.symm hqab.2) hlt),
        hg' q hq _ _ hlt (Ne.symm hqab.1) (Ne.symm hqab.2), ← hg p hp _ _ hlt hA hB,
        place_succAbove, place_succAbove]
    · have e := hR.cell_outside t ht
      rw [show T.edgeCentre t a b = T'.edgeCentre (outside t) a b by
        rw [edgeCentre, edgeCentre, e], colourDeg_edgeCentre ρ T' hT' hab,
        show T'.edgeCentre (outside t) a b = T.edgeCentre t a b by
        rw [edgeCentre, edgeCentre, e], colourDeg_edgeCentre ρ T hT hab]
      exact ρ.deg_eq_of_apply_eq _ _ fun s => by rw [edge_apply, edge_apply, e]
  have hst : ∀ χ : W → J, ∀ x ∈ T.faceCentres.filter (fun x => x ∉ F '' inner),
      stateSet T st χ x = stateSet T' st χ x := by
    intro χ x hx
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.1 hx
    obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hx
    by_cases ht : t ∈ old '' ↑P
    · obtain ⟨p, hp, rfl⟩ := ht
      have hne := Fin.succAbove_ne p j
      have e : T.faceCentre (old p) j = facePoint c F (p, p.succAbove j) := by
        rw [facePoint, place_succAbove, faceCentre, h.cell_eq p hp]
      rw [e] at hxi
      have hq := Finset.mem_compl.2 (mt (h.facePoint_mem_inner_iff hp hne).2 hxi)
      have e' : T.faceCentre (old p) j =
          T'.faceCentre (new (p.succAbove j)) (place (p.succAbove j) p) := by
        rw [e, h.facePoint_comm hne, facePoint, faceCentre, h'.cell_eq _ hq]
      conv_rhs => rw [e']
      rw [stateSet_faceCentre, stateSet_faceCentre]
      have hedge : ∀ i m : Fin 3, T.edgeCentre (old p) (j.succAbove i) (j.succAbove m) =
          T'.edgeCentre (new (p.succAbove j)) ((place (p.succAbove j) p).succAbove i)
            ((place (p.succAbove j) p).succAbove m) := fun i m => by
        rw [edgeCentre, edgeCentre, h.cell_eq p hp, h'.cell_eq _ hq]
        refine congrArg F (h.coord_eq _ _ _ _ ?_)
        simp only [ModelBall.point, map_edgeMiddle, ← succAbove_place_comm hne,
          place_succAbove]
      simp only [hedge]
    · have e := hR.cell_outside t ht
      conv_rhs => rw [show T.faceCentre t j = T'.faceCentre (outside t) j by
        rw [faceCentre, faceCentre, e]]
      simp only [stateSet_faceCentre, edgeCentre, e]
  rw [systemSum_eq_sum_sideSum hT h hPc hcol hσ hg,
    systemSum_eq_sum_sideSum hT' h' (by rwa [compl_compl]) hcol hσ' hg', ← eV, ← eE, ← eF]
  refine congrArg _ ?_
  rw [← assignSum_congr_col fun x hx => congrArg col (hdeg x hx)]
  refine assignSum_congr fun χ hχ _ => congrArg _ ?_
  rw [← assignSum_congr_col (hst χ)]
  refine assignSum_congr fun s _ _ => ?_
  have hlab : sideLabel col hcol g Pᶜ (edgePoint c F) χ =
      sideLabel col hcol g P (edgePoint c F) χ := funext fun x => by
    simp [sideLabel, or_comm]
  have hmem : ∀ a b, a < b → sideLabel col hcol g P (edgePoint c F) χ (a, b) ∈ col (g a b) := by
    intro a b hab
    unfold sideLabel
    split_ifs with hx
    · exact (hcol (g a b)).choose_spec
    · simp only [sideEdges, Finset.mem_filter, Finset.mem_univ, true_and, hab, not_or,
        compl_compl] at hx
      obtain ⟨p, hp, hpab⟩ := Finset.not_subset.1 hx.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpab
      have hin : edgePoint c F (a, b) ∉ F '' inner := fun hm =>
        hx.1 ((h.edgePoint_mem_inner_iff hp (Ne.symm hpab.1) (Ne.symm hpab.2) hab.ne).1 hm)
      have hlt := place_lt_place (Ne.symm hpab.1) (Ne.symm hpab.2) hab
      have := hχ (edgePoint c F (a, b)) (Finset.mem_filter.2
        ⟨T.mem_edgeCentres.2 ⟨_, _, _, hlt, h.edgeCentre_cells hp (Ne.symm hpab.1) (Ne.symm hpab.2)⟩, hin⟩)
      rwa [← h.edgeCentre_cells hp (Ne.symm hpab.1) (Ne.symm hpab.2), colourDeg_edgeCentre ρ T hT hlt,
        hg p hp a b hab (Ne.symm hpab.1) (Ne.symm hpab.2),
        h.edgeCentre_cells hp (Ne.symm hpab.1) (Ne.symm hpab.2)] at this
  rw [hlab, hid σ g _ _ hflat hmem]
  refine congrArg (· * _) ?_
  refine Finset.prod_bij (fun t _ => outside t) (fun t ht => ?_) (fun t ht t₂ ht₂ e => ?_)
    (fun t' ht' => ?_) fun t ht => ?_
  · have := hR.bijOn_outside.mapsTo (show t ∈ (old '' ↑P)ᶜ by simpa using ht)
    simpa using this
  · exact hR.bijOn_outside.injOn (by simpa using ht) (by simpa using ht₂) e
  · obtain ⟨t, ht, e⟩ := hR.bijOn_outside.surjOn
      (show t' ∈ (new '' ↑Pᶜ)ᶜ by simpa using ht')
    exact ⟨t, by simpa using ht, e⟩
  · have ht' : t ∉ old '' ↑P := by simpa using ht
    simp only [cellWeight, hpos t ht', faceCentre, edgeCentre, hR.cell_outside t ht']

end SurgeryHQFT

end DefectTQFT

end

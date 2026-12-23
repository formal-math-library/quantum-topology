/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Sweep

/-!
# Solvable tetrahedra of the two shapes of a sweep

A tetrahedron over one triangle stars it at its last corner, one over two triangles flips their
common side between its first two corners to the one between its last two.  When the weights of
either sign undo each other at such a flip, both shapes are solvable: a star is a flip with one
of the two lower faces frozen.

## Main definitions

* `FieldTheoryResults.RimSystem.IsFlipUndone`: the two signs undo each other at the first side.
* `FieldTheoryResults.RimSystem.HasTriangles`: an admissible triangle stands on every label.

## Main results

* `FieldTheoryResults.RimSystem.isSolvableCell_flip`: a tetrahedron over two triangles is solvable.
* `FieldTheoryResults.RimSystem.isSolvableCell_star`: a tetrahedron over one triangle is solvable.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

section Local

variable {G : Type w'} [Group G] {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)
  (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (degs : Set G)

/-- **The two signs undo each other at the first side** of a tetrahedron, for labels of the
degrees of any flat labelling of its edges by the degrees `degs`. -/
def IsFlipUndone : Prop :=
  ∀ (P : Bool) (D : Fin 4 → Fin 4 → G), (∀ a b c, D a c = D a b * D b c) →
    (∀ a b, D a b ∈ degs) →
    ∀ e02 ∈ col (D 2 0), ∀ e12 ∈ col (D 2 1), ∀ e13 ∈ col (D 3 1), ∀ e03 ∈ col (D 3 0),
    ∀ x ∈ col (D 1 0), ∀ x' ∈ col (D 1 0), ∀ s ∈ st e12 e02 x, ∀ t ∈ st e13 e03 x,
    ∀ s' ∈ st e12 e02 x', ∀ t' ∈ st e13 e03 x',
      ∑ j ∈ col (D 3 2), d j * ∑ i ∈ st j e13 e12, ∑ l ∈ st j e03 e02,
          (if P then gp else gn) x e02 e12 j e13 e03 i l t s *
            (if P then gn else gp) x' e02 e12 j e13 e03 i l t' s' =
        if x = x' ∧ s = s' ∧ t = t' then (d x)⁻¹ else 0

/-- **An admissible triangle stands on every label**, with a side of each of the degrees
`degs`. -/
def HasTriangles : Prop :=
  ∀ g h : G, g ∈ degs → g * h ∈ degs → ∀ x ∈ col h,
    ∃ z ∈ col g, ∃ y ∈ col (g * h), (st z y x).Nonempty

end Local

/-- A sum over assignments to one point. -/
theorem assignSum_singleton {W J M : Type*} [AddCommMonoid M] {col : W → Finset J} (p : W)
    (b : W → J) (F : (W → J) → M) :
    assignSum col {p} b F = ∑ j ∈ col p, F (update b p j) := by
  rw [assignSum_image (W := W) (ι := Unit) (e := fun _ => p) (S := Finset.univ)
    (fun _ _ _ _ _ => rfl) (by simp) (fun _ => col p) (fun _ _ => rfl) (fun _ => b p)
    (H := fun l => F (update b p (l ()))) fun χ _ hχ => congrArg F (funext fun x => ?_)]
  · refine Finset.sum_bij' (fun l _ => l ()) (fun j _ _ => j) (fun l hl => ?_) (fun j hj => ?_)
      (fun l _ => rfl) (fun j _ => rfl) fun l _ => rfl
    · simpa using Fintype.mem_piFinset.1 hl ()
    · exact Fintype.mem_piFinset.2 fun _ => by simpa using hj
  · by_cases hx : x = p
    · subst hx; simp
    · rw [update_of_ne hx]; exact hχ x (by simp [hx])

/-- A sum over assignments to a new point and some others. -/
theorem assignSum_insert {W J M : Type*} [AddCommMonoid M] {col : W → Finset J} {p : W}
    {E : Finset W} (hp : p ∉ E) (b : W → J) (F : (W → J) → M) :
    assignSum col (insert p E) b F =
      ∑ j ∈ col p, assignSum col E (update b p j) F := by
  rw [Finset.insert_eq, assignSum_union (Finset.disjoint_singleton_left.2 hp),
    assignSum_singleton]

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
  {L : Fin T.card → Finset (Fin 4)} {t : Fin T.card}

/-- The middles of the edges of a face, in the order of `StateSum.TetWeights`. -/
theorem faceEdges_cell (t : Fin T.card) :
    faceEdges T (t, 0) = {T.edgeCentre t 2 3, T.edgeCentre t 1 3, T.edgeCentre t 1 2} ∧
      faceEdges T (t, 1) = {T.edgeCentre t 2 3, T.edgeCentre t 0 3, T.edgeCentre t 0 2} ∧
      faceEdges T (t, 2) = {T.edgeCentre t 1 3, T.edgeCentre t 0 3, T.edgeCentre t 0 1} ∧
      faceEdges T (t, 3) = {T.edgeCentre t 1 2, T.edgeCentre t 0 2, T.edgeCentre t 0 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp [faceEdges, Fin.exists_fin_succ, Fin.succAbove, eq_comm]

theorem mem_cellEdges_iff {x : W} :
    x ∈ cellEdges T t ↔ x = T.edgeCentre t 0 1 ∨ x = T.edgeCentre t 0 2 ∨
      x = T.edgeCentre t 1 2 ∨ x = T.edgeCentre t 2 3 ∨ x = T.edgeCentre t 1 3 ∨
        x = T.edgeCentre t 0 3 := by
  obtain ⟨f0, f1, f2, f3⟩ := faceEdges_cell (T := T) t
  simp only [cellEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
  simp [f0, f1, f2, f3]
  tauto

variable {J I₀ : Type*} {st : J → J → J → Finset I₀}

theorem stateSet_face0 (χ : W → J) : stateSet T st χ (T.faceCentre t 0) =
    st (χ (T.edgeCentre t 2 3)) (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 1 2)) :=
  stateSet_faceCentre T st χ t 0

theorem stateSet_face1 (χ : W → J) : stateSet T st χ (T.faceCentre t 1) =
    st (χ (T.edgeCentre t 2 3)) (χ (T.edgeCentre t 0 3)) (χ (T.edgeCentre t 0 2)) :=
  stateSet_faceCentre T st χ t 1

theorem stateSet_face2 (χ : W → J) : stateSet T st χ (T.faceCentre t 2) =
    st (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 0 3)) (χ (T.edgeCentre t 0 1)) :=
  stateSet_faceCentre T st χ t 2

theorem stateSet_face3 (χ : W → J) : stateSet T st χ (T.faceCentre t 3) =
    st (χ (T.edgeCentre t 1 2)) (χ (T.edgeCentre t 0 2)) (χ (T.edgeCentre t 0 1)) :=
  stateSet_faceCentre T st χ t 3

variable {G : Type w'} [Group G] {ρ : PathDegree W G} {k : Type*} [Field k]
  {gp gn : TetWeights k J I₀} {col : G → Finset J} {d : J → k} {degs : Set G}

theorem col_edgeCentre (hT : T.IsGlued) {a b : Fin 4} (hab : a < b) :
    col (colourDeg ρ T (T.edgeCentre t a b)) = col (ρ.deg (T.edge t b a)) := by
  rw [colourDeg_edgeCentre ρ T hT hab]

/-- Faces of one tetrahedron have different middles when none is glued to another of it. -/
theorem faceCentre_injective (h : ∀ j b, T.mate (t, j) = some b → b.1 ≠ t) :
    Injective (T.faceCentre t) := fun j j' e => by
  rcases T.eq_or_mate_of_faceCentre_eq (a := (t, j)) (b := (t, j')) e with he | hm
  · exact congrArg Prod.snd he
  · exact absurd rfl (h j _ hm)

/-- **A tetrahedron over two triangles is solvable.** -/
theorem isSolvableCell_flip (hflip : IsFlipUndone gp gn col st d degs)
    (hdeg : ∀ a b, ρ.deg (T.edge t a b) ∈ degs) (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0)
    (hT : T.IsGlued) (hL : L t = {2, 3}) (hface : Injective (T.faceCentre t))
    (hold : T.edgeCentre t 0 1 ≠ T.edgeCentre t 0 2 ∧ T.edgeCentre t 0 1 ≠ T.edgeCentre t 1 2 ∧
      T.edgeCentre t 0 1 ≠ T.edgeCentre t 1 3 ∧ T.edgeCentre t 0 1 ≠ T.edgeCentre t 0 3)
    (hnew : T.edgeCentre t 2 3 ≠ T.edgeCentre t 0 2 ∧ T.edgeCentre t 2 3 ≠ T.edgeCentre t 1 2 ∧
      T.edgeCentre t 2 3 ≠ T.edgeCentre t 1 3 ∧ T.edgeCentre t 2 3 ≠ T.edgeCentre t 0 3 ∧
      T.edgeCentre t 2 3 ≠ T.edgeCentre t 0 1) :
    IsSolvableCell T L st ρ gp gn col d t := by
  obtain ⟨f0, f1, f2, f3⟩ := faceEdges_cell (T := T) t
  have hc : (L t)ᶜ = {0, 1} := by rw [hL]; decide
  have hN : newEdges T L t = {T.edgeCentre t 2 3} := by
    ext x
    simp only [newEdges, hL, Finset.mem_sdiff, mem_cellEdges_iff, Finset.biUnion_insert,
      Finset.singleton_biUnion, f2, f3, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · tauto
    · rintro rfl
      exact ⟨by tauto, by rintro ((h | h | h) | (h | h | h)) <;> tauto⟩
  have hR : removedEdges T L t = {T.edgeCentre t 0 1} := by
    ext x
    simp only [removedEdges, hc, Finset.mem_sdiff, mem_cellEdges_iff, Finset.biUnion_insert,
      Finset.singleton_biUnion, f0, f1, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · tauto
    · rintro rfl
      exact ⟨by tauto, by
        rintro ((h | h | h) | (h | h | h)) <;> first | exact hnew.2.2.2.2 h.symm | tauto⟩
  have hD : rimFaces T ((L t).image (Prod.mk t)) = {T.faceCentre t 2, T.faceCentre t 3} := by
    simp [rimFaces, hL, Finset.image_insert, Finset.image_singleton]
  have hU : rimFaces T (((L t)ᶜ).image (Prod.mk t)) = {T.faceCentre t 0, T.faceCentre t 1} := by
    simp [rimFaces, hc, Finset.image_insert, Finset.image_singleton]
  have hlow : rimEdges T ((L t).image (Prod.mk t)) = faceEdges T (t, 2) ∪ faceEdges T (t, 3) := by
    simp [rimEdges, hL, Finset.image_insert, Finset.image_singleton, Finset.biUnion_insert]
  have hup : rimEdges T (((L t)ᶜ).image (Prod.mk t)) = faceEdges T (t, 0) ∪ faceEdges T (t, 1) := by
    simp [rimEdges, hc, Finset.image_insert, Finset.image_singleton, Finset.biUnion_insert]
  refine ⟨fun χ s κ τ => d (κ (T.edgeCentre t 0 1)) * (if T.positive t then gn else gp)
      (κ (T.edgeCentre t 0 1)) (χ (T.edgeCentre t 0 2)) (χ (T.edgeCentre t 1 2))
      (χ (T.edgeCentre t 2 3)) (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 0 3))
      (s (T.faceCentre t 0)) (s (T.faceCentre t 1)) (τ (T.faceCentre t 2)) (τ (T.faceCentre t 3)),
    fun χ χ' s s' κ κ' τ τ' hχ hs hκ hτ => ?_, fun χ s κ τ hval hst' hoff => ?_⟩
  · simp only [hR, Finset.coe_singleton, eqOn_singleton] at hκ
    rw [hup, f0, f1] at hχ
    rw [hU] at hs
    rw [hD] at hτ
    simp [hκ, hχ (by simp : T.edgeCentre t 0 2 ∈ _), hχ (by simp : T.edgeCentre t 1 2 ∈ _),
      hχ (by simp : T.edgeCentre t 2 3 ∈ _), hχ (by simp : T.edgeCentre t 1 3 ∈ _),
      hχ (by simp : T.edgeCentre t 0 3 ∈ _), hs (by simp : T.faceCentre t 0 ∈ _),
      hs (by simp : T.faceCentre t 1 ∈ _), hτ (by simp : T.faceCentre t 2 ∈ _),
      hτ (by simp : T.faceCentre t 3 ∈ _)]
  rw [hlow, f2, f3] at hval
  rw [hD] at hst'
  rw [hR] at hoff
  have hv := fun (p : Fin 4) (q : Fin 4) (hpq : p < q) (hx : T.edgeCentre t p q ∈ _) =>
    (col_edgeCentre (ρ := ρ) (col := col) hT hpq) ▸ hval (T.edgeCentre t p q) hx
  have v02 := hv 0 2 (by decide) (by simp)
  have v12 := hv 1 2 (by decide) (by simp)
  have v13 := hv 1 3 (by decide) (by simp)
  have v03 := hv 0 3 (by decide) (by simp)
  have v01 := hv 0 1 (by decide) (by simp)
  have k02 := hoff _ (by simpa using hold.1.symm)
  have k12 := hoff _ (by simpa using hold.2.1.symm)
  have k13 := hoff _ (by simpa using hold.2.2.1.symm)
  have k03 := hoff _ (by simpa using hold.2.2.2.symm)
  have h3 := hst' (T.faceCentre t 3) (by simp)
  have h2 := hst' (T.faceCentre t 2) (by simp)
  rw [stateSet_face3, stateSet_face3, k12, k02] at h3
  rw [stateSet_face2, stateSet_face2, k13, k03] at h2
  have h01 : T.faceCentre t 0 ≠ T.faceCentre t 1 := hface.ne (by decide)
  have hkey := hflip (T.positive t) (fun a b => ρ.deg (T.edge t a b))
    (fun a b c => ρ.deg_edge_trans T t a b c) hdeg _ v02.1 _ v12.1 _ v13.1 _ v03.1 _ v01.1 _ v01.2
    _ h3.1 _ h2.1 _ h3.2 _ h2.2
  rw [hN, assignSum_singleton, hU,
    col_edgeCentre (col := col) (ρ := ρ) hT (by decide : (2 : Fin 4) < 3)]
  calc
    _ = d (κ (T.edgeCentre t 0 1)) * ∑ j ∈ col (ρ.deg (T.edge t 3 2)), d j *
        ∑ i ∈ st j (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 1 2)),
          ∑ l ∈ st j (χ (T.edgeCentre t 0 3)) (χ (T.edgeCentre t 0 2)),
            (if T.positive t then gp else gn) (χ (T.edgeCentre t 0 1)) (χ (T.edgeCentre t 0 2))
                (χ (T.edgeCentre t 1 2)) j (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 0 3))
                i l (s (T.faceCentre t 2)) (s (T.faceCentre t 3)) *
              (if T.positive t then gn else gp) (κ (T.edgeCentre t 0 1))
                (χ (T.edgeCentre t 0 2)) (χ (T.edgeCentre t 1 2)) j (χ (T.edgeCentre t 1 3))
                (χ (T.edgeCentre t 0 3)) i l (τ (T.faceCentre t 2)) (τ (T.faceCentre t 3)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_singleton, update_self, assignSum_insert (by simpa using h01)]
      simp only [assignSum_singleton, stateSet_face0, stateSet_face1, update_self, cellWeight,
        update_of_ne hnew.1.symm, update_of_ne hnew.2.1.symm, update_of_ne hnew.2.2.1.symm,
        update_of_ne hnew.2.2.2.1.symm, update_of_ne hnew.2.2.2.2.symm,
        update_of_ne h01, update_of_ne (hface.ne (by decide : (2 : Fin 4) ≠ 0)),
        update_of_ne (hface.ne (by decide : (2 : Fin 4) ≠ 1)),
        update_of_ne (hface.ne (by decide : (3 : Fin 4) ≠ 0)),
        update_of_ne (hface.ne (by decide : (3 : Fin 4) ≠ 1))]
      rw [mul_left_comm]
      refine congrArg (d j * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
      rw [hkey, hR, hD]
      simp only [Finset.mem_singleton, forall_eq, Finset.mem_insert, forall_eq_or_imp]
      by_cases hx : χ (T.edgeCentre t 0 1) = κ (T.edgeCentre t 0 1) ∧
          s (T.faceCentre t 3) = τ (T.faceCentre t 3) ∧ s (T.faceCentre t 2) = τ (T.faceCentre t 2)
      · rw [if_pos hx, if_pos ⟨hx.1.symm, hx.2.2.symm, hx.2.1.symm⟩, hx.1,
          mul_inv_cancel₀ (hd _ _ v01.2)]
      · rw [if_neg hx, if_neg fun h => hx ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩, mul_zero]

/-- **A tetrahedron over one triangle is solvable**: it is a flip with its third face frozen. -/
theorem isSolvableCell_star [Nonempty I₀] (hflip : IsFlipUndone gp gn col st d degs)
    (htri : HasTriangles col st degs) (hdeg : ∀ a b, ρ.deg (T.edge t a b) ∈ degs)
    (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (hT : T.IsGlued) (hL : L t = {3})
    (hface : Injective (T.faceCentre t))
    (h03 : T.edgeCentre t 0 3 ≠ T.edgeCentre t 0 1 ∧ T.edgeCentre t 0 3 ≠ T.edgeCentre t 0 2 ∧
      T.edgeCentre t 0 3 ≠ T.edgeCentre t 1 2 ∧ T.edgeCentre t 0 3 ≠ T.edgeCentre t 1 3 ∧
      T.edgeCentre t 0 3 ≠ T.edgeCentre t 2 3)
    (h13 : T.edgeCentre t 1 3 ≠ T.edgeCentre t 0 1 ∧ T.edgeCentre t 1 3 ≠ T.edgeCentre t 0 2 ∧
      T.edgeCentre t 1 3 ≠ T.edgeCentre t 1 2 ∧ T.edgeCentre t 1 3 ≠ T.edgeCentre t 2 3)
    (h23 : T.edgeCentre t 2 3 ≠ T.edgeCentre t 0 1 ∧ T.edgeCentre t 2 3 ≠ T.edgeCentre t 0 2 ∧
      T.edgeCentre t 2 3 ≠ T.edgeCentre t 1 2) :
    IsSolvableCell T L st ρ gp gn col d t := by
  obtain ⟨f0, f1, f2, f3⟩ := faceEdges_cell (T := T) t
  have hc : (L t)ᶜ = {0, 1, 2} := by rw [hL]; decide
  have hN : newEdges T L t =
      {T.edgeCentre t 0 3, T.edgeCentre t 1 3, T.edgeCentre t 2 3} := by
    ext x
    simp only [newEdges, hL, Finset.mem_sdiff, mem_cellEdges_iff, Finset.singleton_biUnion, f3,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl | rfl)
      all_goals exact ⟨by tauto, by rintro (h | h | h) <;> tauto⟩
  have hR : removedEdges T L t = ∅ := by
    ext x
    simp only [removedEdges, hc, Finset.mem_sdiff, mem_cellEdges_iff, Finset.biUnion_insert,
      Finset.singleton_biUnion, f0, f1, f2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
    tauto
  have hD : rimFaces T ((L t).image (Prod.mk t)) = {T.faceCentre t 3} := by
    simp [rimFaces, hL, Finset.image_singleton]
  have hU : rimFaces T (((L t)ᶜ).image (Prod.mk t)) =
      {T.faceCentre t 2, T.faceCentre t 0, T.faceCentre t 1} := by
    ext x
    simp [rimFaces, hc]
    tauto
  have hlow : rimEdges T ((L t).image (Prod.mk t)) = faceEdges T (t, 3) := by
    simp [rimEdges, hL, Finset.image_singleton]
  -- the frozen face, chosen from the label of the first side
  let h₀ : G := ρ.deg (T.edge t 1 0)
  have hex : ∀ x, ∃ z y q, x ∈ col h₀ → z ∈ col (ρ.deg (T.edge t 3 1)) ∧
      y ∈ col (ρ.deg (T.edge t 3 0)) ∧ q ∈ st z y x := fun x => by
    by_cases hx : x ∈ col h₀
    · obtain ⟨z, hz, y, hy, q, hq⟩ := htri (ρ.deg (T.edge t 3 1)) h₀ (hdeg 3 1)
        (by rw [← ρ.deg_edge_trans T t 3 1 0]; exact hdeg 3 0) x hx
      exact ⟨z, y, q, fun _ => ⟨hz, by rwa [ρ.deg_edge_trans T t 3 1 0], hq⟩⟩
    · exact ⟨x, x, Classical.arbitrary I₀, fun h => absurd h hx⟩
  choose ez ey eq he using hex
  refine ⟨fun χ s _ τ =>
      if χ (T.edgeCentre t 1 3) = ez (χ (T.edgeCentre t 0 1)) ∧
          χ (T.edgeCentre t 0 3) = ey (χ (T.edgeCentre t 0 1)) ∧
          s (T.faceCentre t 2) = eq (χ (T.edgeCentre t 0 1)) then
        d (χ (T.edgeCentre t 0 1)) * (d (χ (T.edgeCentre t 1 3)) * d (χ (T.edgeCentre t 0 3)))⁻¹ *
          (if T.positive t then gn else gp)
            (χ (T.edgeCentre t 0 1)) (χ (T.edgeCentre t 0 2)) (χ (T.edgeCentre t 1 2))
            (χ (T.edgeCentre t 2 3)) (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 0 3))
            (s (T.faceCentre t 0)) (s (T.faceCentre t 1)) (s (T.faceCentre t 2))
            (τ (T.faceCentre t 3))
      else 0,
    fun χ χ' s s' _ _ τ τ' hχ hs _ hτ => ?_, fun χ s κ τ hval hst' hoff => ?_⟩
  · simp only [rimEdges, hc, Finset.image_insert, Finset.image_singleton, Finset.biUnion_insert,
      Finset.singleton_biUnion, f0, f1, f2] at hχ
    rw [hU] at hs
    rw [hD] at hτ
    simp [hχ (by simp : T.edgeCentre t 0 1 ∈ _), hχ (by simp : T.edgeCentre t 0 2 ∈ _),
      hχ (by simp : T.edgeCentre t 1 2 ∈ _), hχ (by simp : T.edgeCentre t 2 3 ∈ _),
      hχ (by simp : T.edgeCentre t 1 3 ∈ _), hχ (by simp : T.edgeCentre t 0 3 ∈ _),
      hs (by simp : T.faceCentre t 0 ∈ _), hs (by simp : T.faceCentre t 1 ∈ _),
      hs (by simp : T.faceCentre t 2 ∈ _), hτ (by simp : T.faceCentre t 3 ∈ _)]
  rw [hlow, f3] at hval
  rw [hD] at hst'
  rw [hR] at hoff
  have hκ : κ = χ := funext fun x => hoff x (Finset.notMem_empty x)
  subst hκ
  have hv := fun (p : Fin 4) (q : Fin 4) (hpq : p < q) (hx : T.edgeCentre t p q ∈ _) =>
    (col_edgeCentre (ρ := ρ) (col := col) hT hpq) ▸ (hval (T.edgeCentre t p q) hx).1
  have v02 := hv 0 2 (by decide) (by simp)
  have v12 := hv 1 2 (by decide) (by simp)
  have v01 := hv 0 1 (by decide) (by simp)
  set x := κ (T.edgeCentre t 0 1) with hxdef
  obtain ⟨hz, hy, hq⟩ := he x v01
  have h3 := hst' (T.faceCentre t 3) (by simp)
  rw [stateSet_face3, ← hxdef] at h3
  have hkey := hflip (T.positive t) (fun a b => ρ.deg (T.edge t a b))
    (fun a b c => ρ.deg_edge_trans T t a b c) hdeg _ v02 _ v12 _ hz _ hy _ v01 _ v01
    _ h3.1 _ hq _ h3.2 _ hq
  have e20 : T.faceCentre t 2 ∉ ({T.faceCentre t 0, T.faceCentre t 1} : Finset W) := by
    simpa using ⟨hface.ne (by decide : (2 : Fin 4) ≠ 0), hface.ne (by decide : (2 : Fin 4) ≠ 1)⟩
  have e01 : T.faceCentre t 0 ∉ ({T.faceCentre t 1} : Finset W) := by
    simpa using hface.ne (by decide : (0 : Fin 4) ≠ 1)
  rw [hN, assignSum_insert (by simpa using ⟨h03.2.2.2.1, h03.2.2.2.2⟩),
    col_edgeCentre (col := col) (ρ := ρ) hT (by decide : (0 : Fin 4) < 3),
    Finset.sum_eq_single_of_mem (ey x) hy fun y _ hne => ?_,
    assignSum_insert (by simpa using h13.2.2.2),
    col_edgeCentre (col := col) (ρ := ρ) hT (by decide : (1 : Fin 4) < 3),
    Finset.sum_eq_single_of_mem (ez x) hz fun z _ hne => ?_, assignSum_singleton,
    col_edgeCentre (col := col) (ρ := ρ) hT (by decide : (2 : Fin 4) < 3)]
  rotate_left
  · rw [assignSum_singleton]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_right _ (if_neg fun hh => hne ?_))
    simpa [update_of_ne h13.1.symm, update_of_ne h13.2.2.2, update_of_ne h23.1.symm,
      update_of_ne h03.1.symm, ← hxdef] using hh.1
  · rw [assignSum_insert (by simpa using h13.2.2.2)]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [assignSum_singleton]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ =>
      mul_eq_zero_of_right _ (if_neg fun hh => hne ?_))
    simpa [update_of_ne h13.1.symm, update_of_ne h23.1.symm, update_of_ne h03.1.symm,
      update_of_ne h03.2.2.2.1, update_of_ne h03.2.2.2.2, ← hxdef] using hh.2.1
  have hz0 : d (ez x) ≠ 0 := hd _ _ hz
  have hy0 : d (ey x) ≠ 0 := hd _ _ hy
  calc
    _ = d x * ∑ j ∈ col (ρ.deg (T.edge t 3 2)), d j *
        ∑ i ∈ st j (ez x) (κ (T.edgeCentre t 1 2)),
          ∑ l ∈ st j (ey x) (κ (T.edgeCentre t 0 2)),
            (if T.positive t then gp else gn) x (κ (T.edgeCentre t 0 2))
                (κ (T.edgeCentre t 1 2)) j (ez x) (ey x) i l (eq x) (s (T.faceCentre t 3)) *
              (if T.positive t then gn else gp) x (κ (T.edgeCentre t 0 2))
                (κ (T.edgeCentre t 1 2)) j (ez x) (ey x) i l (eq x) (τ (T.faceCentre t 3)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert (by simpa using ⟨h03.2.2.2.1, h03.2.2.2.2⟩),
        Finset.prod_insert (by simpa using h13.2.2.2), Finset.prod_singleton]
      simp only [update_self, update_of_ne h03.1.symm, update_of_ne h03.2.1.symm,
        update_of_ne h03.2.2.1.symm, update_of_ne h03.2.2.2.1, update_of_ne h03.2.2.2.2,
        update_of_ne h13.1.symm, update_of_ne h13.2.1.symm, update_of_ne h13.2.2.1.symm,
        update_of_ne h13.2.2.2, update_of_ne h23.1.symm, update_of_ne h23.2.1.symm,
        update_of_ne h23.2.2.symm]
      rw [hU, assignSum_insert e20]
      simp only [assignSum_insert e01, assignSum_singleton, stateSet_face0, stateSet_face1,
        stateSet_face2, cellWeight, update_self, update_of_ne h03.1.symm,
        update_of_ne h03.2.1.symm,
        update_of_ne h03.2.2.1.symm, update_of_ne h03.2.2.2.1, update_of_ne h03.2.2.2.2,
        update_of_ne h13.1.symm, update_of_ne h13.2.1.symm, update_of_ne h13.2.2.1.symm,
        update_of_ne h13.2.2.2, update_of_ne h23.1.symm, update_of_ne h23.2.1.symm,
        update_of_ne h23.2.2.symm,
        update_of_ne (hface.ne (by decide : (0 : Fin 4) ≠ 1)),
        update_of_ne (hface.ne (by decide : (2 : Fin 4) ≠ 0)),
        update_of_ne (hface.ne (by decide : (2 : Fin 4) ≠ 1)),
        update_of_ne (hface.ne (by decide : (3 : Fin 4) ≠ 0)),
        update_of_ne (hface.ne (by decide : (3 : Fin 4) ≠ 1)),
        update_of_ne (hface.ne (by decide : (3 : Fin 4) ≠ 2)), ← hxdef]
      rw [Finset.sum_eq_single_of_mem (eq x) hq fun u _ hu => ?_]
      · simp only [and_self, if_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        field_simp
      · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => by simp [hu]
    _ = _ := by
      rw [hkey, hR, hD]
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
        Finset.mem_singleton, forall_eq]
      by_cases hs : s (T.faceCentre t 3) = τ (T.faceCentre t 3)
      · rw [if_pos ⟨hs, trivial⟩, if_pos hs.symm, mul_inv_cancel₀ (hd _ _ v01)]
      · rw [if_neg fun h => hs h.1, if_neg (Ne.symm hs), mul_zero]

end FieldTheoryResults.RimSystem

end

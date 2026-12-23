/-
The squares of an ideal triangulation of a surface.
-/
import Canon.Lemmas.Checks.BonahonLiu.Reindexing
import Canon.Lemmas.Checks.FareySet.IsotopyClass
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.SelfFoldedFlips
import Canon.Lemmas.FareySet.SquareFaces
import Canon.QuantumTeichmuller.CuspElements

/-!
# The squares along the components of an ideal triangulation

Bonahon and Liu (page 18) exchange the diagonal of a square of an ideal triangulation `λ`: the
component `λ i` separates two faces, whose union is the square.  They note that there is no square
when the same face lies on both sides of `λ i`, and that this happens when `λ i` is the only
component of `λ` that converges to a certain puncture.  Both descriptions are proved here for
`FareySet.IdealTriangulation.IsQuadrilateral`, which is read in the universal cover.

## Main statements

* `Checks.BonahonLiu.isQuadrilateral_iff_separates`: there is a square along the component `i`
  exactly when it lies in two different faces of the surface.
* `Checks.BonahonLiu.not_isQuadrilateral_iff_cuspEndCount`: there is none exactly when, at some
  puncture, all the ends are ends of the component `i`.
-/

open Filter Set Topology

namespace Checks.BonahonLiu

open _root_.FareySet _root_.FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {v₁ v₂ v₃ v₄ : C} {i : ι}

/-- The two faces along the diagonal of a lifted square are translates of each other exactly when
a side of the square is a lift of the same component as the diagonal. -/
theorem not_isQuadrilateral_iff_label (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) :
    ¬ T.IsQuadrilateral v₁ v₂ v₃ v₄ ↔ T.label s(v₁, v₂) = some i ∨ T.label s(v₂, v₃) = some i ∨
      T.label s(v₃, v₄) = some i ∨ T.label s(v₄, v₁) = some i := by
  have := T.isFareyAction
  constructor
  · intro h
    by_contra hne
    simp only [not_or] at hne
    exact h (hq.isQuadrilateral hi hne.1 hne.2.2.2)
  · intro h hQ
    obtain ⟨g, hg⟩ := (hq.exists_smul_rotate_iff hi).2 h
    refine hQ.2 g⁻¹ ?_
    have e : ({v₂, v₃, v₄} : Set C) = (fun x => g • x) '' {v₄, v₁, v₂} := by
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      simp only [Prod.mk.injEq] at hg
      rcases hg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ext x <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
    rw [e, Set.image_image]
    simp

/-- A component that lies in a face is one of its sides. -/
theorem exists_side_eq {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {f : Fin n}
    (h : T₀.edgeSet i ⊆ T₀.faceSet f) : ∃ k, T₀.side f k = i := by
  obtain ⟨s, hs⟩ := T₀.edgeSet_nonempty i
  obtain ⟨x, hx⟩ := h hs
  obtain ⟨f', k', x', rfl, h0, hx'⟩ := hs
  rcases T₀.faceMap_eq_faceMap_iff.1 (hx.trans hx'.symm) with ⟨rfl, -⟩ | ⟨k, l, -, he, -, hl, -⟩
  · exact ⟨k', rfl⟩
  · exact ⟨k, he.trans (congrArg _ (Surface.side_unique x'.2 hl h0))⟩

/-- Let `T` record the ideal triangulation `T₀` of the surface.  A lifted square with diagonal over
the component `i` is a lift of a square of the surface exactly when that component separates two
different faces of `T₀`. -/
theorem isQuadrilateral_iff_of_records {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    (h : Records T T₀) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i) :
    T.IsQuadrilateral v₁ v₂ v₃ v₄ ↔
      ∃ f₁ f₂, f₁ ≠ f₂ ∧ T₀.edgeSet i ⊆ T₀.faceSet f₁ ∧ T₀.edgeSet i ⊆ T₀.faceSet f₂ := by
  have := T.isFareyAction
  obtain ⟨π, hπ, -⟩ := h
  obtain ⟨s1, s2⟩ := hq.sbtw_faces
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := id hq
  have e42 : T.IsEdge s(v₄, v₂) := T.isEdge_comm.1 e24
  -- the corners at the ends of the diagonal whose first side is the diagonal
  have ha : IsCorner T.label v₄ v₂ v₃ := ⟨s1.cyclic_right, e42, e23, e34⟩
  have hb : IsCorner T.label v₂ v₄ v₁ := ⟨s2.cyclic_right, e24, e41, e12⟩
  have hla := hπ.label_eq _ _ _ ha
  have hlb := hπ.label_eq _ _ _ hb
  rw [Sym2.eq_swap, hi, Option.some.injEq] at hla
  rw [hi, Option.some.injEq] at hlb
  have hne : π (v₄, v₂, v₃) ≠ π (v₂, v₄, v₁) := by
    intro e
    obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ ha hb).1 e
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    exact e24.ne (eq_of_smul_eq_of_smul_eq hg.2.1 hg.1)
  have hsub : ∀ f k, T₀.side f k = i → T₀.edgeSet i ⊆ T₀.faceSet f := by
    rintro f k rfl s hs
    rw [← range_edgeArc] at hs
    obtain ⟨t, rfl⟩ := hs
    exact ⟨_, rfl⟩
  have ha₁ := hπ.rotate _ _ _ ha
  have ha₂ := hπ.rotate _ _ _ (isCorner_next ha)
  have hb₁ := hπ.rotate _ _ _ hb
  constructor
  · intro hQ
    refine ⟨_, _, fun hf => ?_, hsub _ _ hla.symm, hsub _ _ hlb.symm⟩
    have key : ∀ a b c : C, IsCorner T.label a b c → ({a, b, c} : Set C) = {v₂, v₃, v₄} →
        π (a, b, c) ≠ π (v₂, v₄, v₁) := by
      intro a b c hc hset e
      obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ hc hb).1 e
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      refine hQ.2 g ?_
      rw [← hset, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hg.1, hg.2.1,
        hg.2.2]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have h3 : ∀ k l : Fin 3, l = k ∨ l = k + 1 ∨ l = k + 1 + 1 := by decide
    rcases h3 (π (v₄, v₂, v₃)).2 (π (v₂, v₄, v₁)).2 with e | e | e
    · exact hne (Prod.ext hf e.symm)
    · refine key v₂ v₃ v₄ (isCorner_next ha) rfl ?_
      rw [ha₁]
      exact Prod.ext hf e.symm
    · refine key v₃ v₄ v₂ (isCorner_next (isCorner_next ha)) ?_ ?_
      · ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      · rw [ha₂, ha₁]
        exact Prod.ext hf e.symm
  · rintro ⟨f, f', hff, hf, hf'⟩
    by_contra hQ
    obtain ⟨g, hg⟩ := (hq.exists_smul_rotate_iff hi).2 ((not_isQuadrilateral_iff_label hq hi).1 hQ)
    have hfaces : (π (v₄, v₂, v₃)).1 = (π (v₂, v₄, v₁)).1 := by
      have e := fun a b c (hc : IsCorner T.label a b c) h => congrArg Prod.fst
        ((hπ.eq_iff _ _ _ _ _ _ (isCorner_next hb) hc).2 ⟨g, h⟩)
      rw [hb₁] at e
      rcases hg with hg | hg | hg
      · have e' := e _ _ _ (isCorner_next ha) hg
        rw [ha₁] at e'
        exact e'.symm
      · have e' := e _ _ _ (isCorner_next (isCorner_next ha)) hg
        rw [ha₂, ha₁] at e'
        exact e'.symm
      · exact (e _ _ _ ha hg).symm
    have h1 : ∀ f k, T₀.side f k = i → f = (π (v₂, v₄, v₁)).1 := by
      intro f k hk
      rcases T₀.side_le_two (π (v₄, v₂, v₃)) (π (v₂, v₄, v₁)) (f, k) (hla.symm.trans hlb)
        (hlb.symm.trans hk.symm) with e | e | e
      · exact absurd e hne
      · rw [e]
      · rw [← hfaces, e]
    obtain ⟨k, hk⟩ := exists_side_eq hf
    obtain ⟨k', hk'⟩ := exists_side_eq hf'
    exact hff ((h1 f k hk).trans (h1 f' k' hk').symm)

/-- **Agreement with the page.**  Every triangulation `T` of the Farey set comes from an ideal
triangulation `T₀` of the surface: a pair of cusps has the index `i` exactly when a lift of the
component `i` of `T₀` joins them.  A lifted square with diagonal over the component `i` is a lift of
a square of the surface exactly when that component separates two different faces of `T₀`. -/
theorem isQuadrilateral_iff_separates (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι),
      (∀ s i, T.label s = some i ↔ ∃ (w : Ioo (0 : ℝ) 1 → E) (a b : C), s = s(a, b) ∧
        Continuous w ∧ Function.Injective (p ∘ w) ∧ range (p ∘ w) = T₀.edgeSet i ∧
        Tendsto w (comap Subtype.val (𝓝 0)) (cusp a) ∧
        Tendsto w (comap Subtype.val (𝓝 1)) (cusp b)) ∧
      ∀ v₁ v₂ v₃ v₄ i, T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        (T.IsQuadrilateral v₁ v₂ v₃ v₄ ↔
          ∃ f₁ f₂, f₁ ≠ f₂ ∧ T₀.edgeSet i ⊆ T₀.faceSet f₁ ∧ T₀.edgeSet i ⊆ T₀.faceSet f₂) := by
  obtain ⟨n, T₀, h⟩ := exists_records T
  obtain ⟨π, h1, h2⟩ := id h
  exact ⟨n, T₀, Checks.FareySet.label_eq_some_iff_exists_lift ⟨n, T₀, π, h1, h2, fun _ => rfl⟩,
    fun _ _ _ _ _ hq hi => isQuadrilateral_iff_of_records h hq hi⟩

/-- At the inner vertex of a face with two sides on the component `i`, all the ends are ends of
the component `i`. -/
theorem label_eq_of_mem_cornerSet_self {v x y w : C} (h : (v, x, y) ∈ T.cornerSet i i)
    (hw : T.IsEdge s(v, w)) : T.label s(v, w) = some i := by
  have := T.isFareyAction
  have hT : IsLabelling G T.label := ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag,
    T.not_crosses, T.finite_crosses, T.exists_crosses, T.exists_three⟩
  obtain ⟨h1, h2, h3, h4⟩ := T.mem_cornerSet_iff.1 h
  have hc : IsCorner T.label v x y :=
    ⟨h1, T.isEdge_of_label_eq_some h2, h4, by
      rw [Sym2.eq_swap]
      exact T.isEdge_of_label_eq_some h3⟩
  -- the corners at `v` all lie between the component `i` and itself
  have key : ∀ q : C × C, Relation.ReflTransGen (CornerAdj T.label v) (x, y) q →
      (v, q.1, q.2) ∈ T.cornerSet i i := by
    intro q hq
    induction hq with
    | refl => exact h
    | @tail b c _ hbc ih =>
      obtain ⟨-, hc, hbc⟩ := hbc
      obtain ⟨-, ih1, ih2, -⟩ := T.mem_cornerSet_iff.1 ih
      have hcv : T.IsEdge s(v, c.2) := by
        rw [Sym2.eq_swap]
        exact hc.2.2.2
      rw [T.mem_cornerSet_iff]
      rcases hbc with e | e
      · have e1 : T.label s(v, c.1) = some i := e ▸ ih2
        refine ⟨hc.1, e1, ?_, hc.2.2.1⟩
        obtain ⟨g, ⟨g1, -, g3⟩ | ⟨g1, g2, -⟩⟩ :=
          exists_smul_of_mem_cornerSet_self ih hc.1 e1 hc.2.2.1 hc.2.2.2
        · rw [← T.label_smul_mk g v b.2, g1, g3] at ih2
          exact ih2
        · exact absurd (eq_of_smul_eq_of_smul_eq (g2.trans e.symm) g1)
            (T.isEdge_of_label_eq_some ih2).ne
      · have e1 : T.label s(v, c.2) = some i := e ▸ ih1
        refine ⟨hc.1, ?_, e1, hc.2.2.1⟩
        obtain ⟨g, ⟨g1, g2, -⟩ | ⟨-, g2, g3⟩⟩ :=
          exists_smul_of_mem_cornerSet_self ih hc.1.cyclic_right (by rw [Sym2.eq_swap]; exact e1)
            hc.2.1 hc.2.2.1
        · exact absurd (eq_of_smul_eq_of_smul_eq (g1.trans e) g2)
            (T.isEdge_of_label_eq_some ih1).ne
        · rw [← T.label_smul_mk g v b.1, g2, g3] at ih1
          exact ih1
  have fan := fun {a b : C} (hq : IsCorner T.label v a b) => T.mem_cornerSet_iff.1
    (key (a, b) (reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses hc hq))
  obtain ⟨z, hz | hz⟩ := hT.exists_isCorner_of_isSome hw
  · exact (fan hz).2.1
  · exact (fan (isCorner_next hz)).2.2.1

/-- **The remark on the page.**  The diagonal of a lifted square lies over the diagonal of no
square of the surface exactly when there is a puncture all whose ends are ends of that
component. -/
theorem not_isQuadrilateral_iff_cuspEndCount (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) :
    ¬ T.IsQuadrilateral v₁ v₂ v₃ v₄ ↔ ∃ c : C, ∀ j, j ≠ i → T.cuspEndCount c j = 0 := by
  have := T.isFareyAction
  obtain ⟨s1, s2⟩ := hq.sbtw_faces
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := id hq
  have e42 : T.IsEdge s(v₄, v₂) := T.isEdge_comm.1 e24
  constructor
  · intro h
    obtain ⟨v, x, y, hc⟩ : ∃ v x y, (v, x, y) ∈ T.cornerSet i i := by
      simp only [T.mem_cornerSet_iff]
      rcases (not_isQuadrilateral_iff_label hq hi).1 h with h | h | h | h
      · exact ⟨v₂, v₄, v₁, s2.cyclic_right, hi, by rw [Sym2.eq_swap]; exact h, e41⟩
      · exact ⟨v₂, v₃, v₄, s1, h, hi, e34⟩
      · exact ⟨v₄, v₂, v₃, s1.cyclic_right, by rw [Sym2.eq_swap]; exact hi,
          by rw [Sym2.eq_swap]; exact h, e23⟩
      · exact ⟨v₄, v₁, v₂, s2, h, by rw [Sym2.eq_swap]; exact hi, e12⟩
    refine ⟨v, fun j hj => ?_⟩
    obtain ⟨s, hs⟩ := T.exists_label_eq j
    induction s using Sym2.ind with
    | _ a b =>
      have key : ∀ a b : C, T.label s(a, b) = some j → a ∉ MulAction.orbit G v := by
        rintro a b hab ⟨g, rfl⟩
        have e : T.label s(v, g⁻¹ • b) = some j := by
          rw [← T.label_smul_mk g, smul_inv_smul]
          exact hab
        have e' := label_eq_of_mem_cornerSet_self hc (T.isEdge_of_label_eq_some e)
        exact hj (Option.some.inj (e.symm.trans e'))
      rw [T.cuspEndCount_eq v hs, if_neg (key a b hs),
        if_neg (key b a (by rw [Sym2.eq_swap]; exact hs))]
  · rintro ⟨c, hc⟩
    rw [not_isQuadrilateral_iff_label hq hi]
    -- a corner at the puncture lies between the component `i` and itself
    have key : ∀ {b : C} {j : ι}, T.label s(c, b) = some j → j = i := by
      intro b j hb
      by_contra hj
      have h := hc j hj
      rw [T.cuspEndCount_eq c hb, if_pos (MulAction.mem_orbit_self c)] at h
      omega
    obtain ⟨x, y, hxy⟩ : ∃ x y, IsCorner T.label c x y := by
      obtain ⟨v, x, y, h, e⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
        T.exists_crosses T.exists_three c
      rcases e with rfl | rfl | rfl
      · exact ⟨x, y, h⟩
      · exact ⟨y, v, isCorner_next h⟩
      · exact ⟨v, x, isCorner_next (isCorner_next h)⟩
    obtain ⟨h1, h2, h3, h4⟩ := id hxy
    obtain ⟨j, hj⟩ := T.isEdge_iff_exists.1 h2
    obtain ⟨l, hl⟩ := T.isEdge_iff_exists.1 h3
    obtain ⟨k, hk⟩ := T.isEdge_iff_exists.1 h4
    rw [Sym2.eq_swap] at hk
    have hcor : (c, x, y) ∈ T.cornerSet i i :=
      T.mem_cornerSet_iff.2 ⟨h1, key hj ▸ hj, key hk ▸ hk, h3⟩
    rcases (label_of_mem_cornerSet_self hcor hl s1.cyclic_right
      (by rw [Sym2.eq_swap]; exact hi) e23 e34).2 with h | h
    · exact Or.inr (Or.inr (Or.inl h.2))
    · exact Or.inr (Or.inl h.1)

end Checks.BonahonLiu

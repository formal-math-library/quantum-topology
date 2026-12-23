/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarTwice
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarSweep
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionTransfer
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Degree

/-!
# The state sum of two collars is onto the old colourings

Two collars on one another meet in the middles at the bottom of the second, so the sum of both is
the sum of the first with the transfer of the second.  The first takes every function of the old
colourings from a functional of the pieces, and the second takes that functional, the weights of
the common middles put back, from a functional of the pieces of the pieces.

## Main results

* `FieldTheoryResults.DeltaSurface.exists_systemSumWith_twiceCollar`: the sum of two collars is onto.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open FieldTheoryResults.RimSystem StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.DeltaSurface

variable {X : Type} [TopologicalSpace X] {n : ℕ} {tri : Fin n → C(stdSimplex ℝ (Fin 3), X)}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern tri positive mate)

include h in
/-- An edge at the height `0` has its middle on an old side. -/
theorem exists_bottomFace_eq_of_edgeCentre {y : collarSpace tri}
    (hy : y ∈ (subdivisionCollar h).edgeCentres) (h0 : y.1.2 = 0) :
    ∃ a : Fin n × Fin 3, bottomFace tri a.1 (sideMiddlePoint a.2) = y := by
  obtain ⟨t, a, b, hab, rfl⟩ := (subdivisionCollar h).mem_edgeCentres.1 hy
  rw [edgeCentre_subdivisionCollar] at h0 ⊢
  generalize collarIndex n t = q at h0 ⊢
  obtain ⟨i, p⟩ := q
  change collarHeight p (edgeMiddle a b) = 0 at h0
  obtain ⟨m, hm⟩ : ∃ m, collarBase p (edgeMiddle a b) = sideMiddlePoint m := by
    rw [collarHeight_edgeMiddle p hab] at h0
    rcases p with _ | l
    · refine ⟨if a = 1 then 0 else if b = 2 then 1 else 2,
        stdSimplex.ext (funext fun r => ?_)⟩
      show collarBase none (edgeMiddle a b) r = _
      rw [collarBase_edgeMiddle _ hab.ne]
      fin_cases a <;> fin_cases b <;> simp at hab h0 <;> fin_cases r <;>
        simp [collarCorner, stdSimplex.vertex_coe, sideMiddlePoint_apply]
    · refine ⟨l, stdSimplex.ext (funext fun r => ?_)⟩
      show collarBase (some l) (edgeMiddle a b) r = _
      rw [collarBase_edgeMiddle _ hab.ne]
      fin_cases a <;> fin_cases b <;> simp at hab h0
      fin_cases l <;> fin_cases r <;>
        simp [collarCorner, stdSimplex.vertex_coe, sideMiddlePoint_apply, Fin.succAbove]
  refine ⟨(i, m), Subtype.ext ?_⟩
  rw [show (bottomFace tri i (sideMiddlePoint m)).1 = (tri i (sideMiddlePoint m), 0) from
    collarCell_bottom i _]
  exact Prod.ext (congrArg (tri i) hm.symm) h0.symm

include h in
/-- A face at the height `0` has its middle in an old triangle. -/
theorem exists_bottomFace_eq_of_faceCentre {y : collarSpace tri}
    (hy : y ∈ (subdivisionCollar h).faceCentres) (h0 : y.1.2 = 0) :
    ∃ i, bottomFace tri i stdSimplex.barycenter = y := by
  obtain ⟨t, j, rfl⟩ := (subdivisionCollar h).mem_faceCentres.1 hy
  change collarHeight (collarIndex n t).2 (faceMiddle j) = 0 at h0
  obtain ⟨hp, h3⟩ := (collarHeight_eq_iff _ _ (card_faceMiddle_eq_zero j)).1.1 h0
  obtain rfl := (faceMiddle_eq_zero_iff j 3).1 h3
  refine ⟨(collarIndex n t).1, ?_⟩
  show collarCell tri (_, none) _ = collarCell tri (collarIndex n t) _
  rw [show collarIndex n t = ((collarIndex n t).1, none) from Prod.ext rfl hp]
  rfl

omit h in
theorem rimEdges_subset_edgeCentres {W : Type} [TopologicalSpace W] {B : Set W}
    (T : TetraSystem W B) (S : Finset (Fin T.card × Fin 4)) :
    rimEdges T S ⊆ T.edgeCentres := by
  intro x hx
  obtain ⟨a, -, hxa⟩ := mem_rimEdges.1 hx
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hxa
  exact T.mem_edgeCentres.2 ⟨a.1, _, _, Fin.strictMono_succAbove a.2
    (Fin.strictMono_succAbove m Fin.zero_lt_one), rfl⟩

omit h in
theorem rimFaces_subset_faceCentres {W : Type} [TopologicalSpace W] {B : Set W}
    (T : TetraSystem W B) (S : Finset (Fin T.card × Fin 4)) :
    rimFaces T S ⊆ T.faceCentres := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := mem_rimFaces.1 hx
  exact T.mem_faceCentres.2 ⟨a.1, a.2, rfl⟩

theorem bottomFace_mem_edgeCentres (a : Fin n × Fin 3) :
    bottomFace tri a.1 (sideMiddlePoint a.2) ∈ (subdivisionCollar h).edgeCentres :=
  rimEdges_subset_edgeCentres _ _ ((mem_rimEdges_lowerRim h).2 ⟨a, rfl⟩)

theorem bottomFace_mem_faceCentres (i : Fin n) :
    bottomFace tri i stdSimplex.barycenter ∈ (subdivisionCollar h).faceCentres :=
  rimFaces_subset_faceCentres _ _ ((mem_rimFaces_lowerRim h).2 ⟨i, rfl⟩)

theorem topFace_mem_edgeCentres (a : (Fin n × (Fin 3 × Fin 2)) × Fin 3) :
    topFace tri a.1 (sideMiddlePoint a.2) ∈ (subdivisionCollar h).edgeCentres :=
  rimEdges_subset_edgeCentres _ _ ((mem_rimEdges_upperRim h).2 ⟨a, rfl⟩)

theorem topFace_mem_faceCentres (a : Fin n × (Fin 3 × Fin 2)) :
    topFace tri a stdSimplex.barycenter ∈ (subdivisionCollar h).faceCentres :=
  rimFaces_subset_faceCentres _ _ ((mem_rimFaces_upperRim h).2 ⟨a, rfl⟩)

omit h in
/-- A value carried over and back is the old one. -/
theorem extend_extend_apply {A B C α : Type*} {i : A → C} {j : B → C} (hi : Injective i)
    (hj : Injective j) (χ : A → α) (b : C → α) {x : A} {y : B} (e : i x = j y) :
    extend j (extend i χ b ∘ j) b (i x) = χ x := by
  rw [e, hj.extend_apply, comp_apply, ← e, hi.extend_apply]

variable [T2Space X]

/-- What the two collars share is at the bottom of the second. -/
theorem height_eq_zero_of_meet {x : collarSpace tri} {y : collarSpace (pieceTri tri)}
    (e : lowerCollarMap h x = upperCollarMap h y) : y.1.2 = 0 := by
  have e' : x.1 = (y.1.1, topAt tri y.1.1 + y.1.2) :=
    congrArg (fun z : doubleCollarSpace tri => z.1) e
  have h₁ := ((mem_collarSpace_iff h x.1).1 x.2).2
  have h₂ := ((mem_collarSpace_iff h.pieces y.1).1 y.2).1
  rw [e'] at h₁
  dsimp only at h₁
  linarith

/-- The bottom of the second collar in the first. -/
theorem upperCollarMap_bottomFace (t : Fin (n * 6)) (q : stdSimplex ℝ (Fin 3)) :
    upperCollarMap h (bottomFace (pieceTri tri) t q) =
      lowerCollarMap h (topFace tri (pieceIndex n t) q) := by
  rw [lowerCollarMap_topFace, Equiv.symm_apply_apply]

/-- The labels at the bottom of the second collar are those it shares with the first. -/
theorem edgeCentres_filter_twiceCollar :
    ((subdivisionCollar h.pieces).edgeCentres.filter fun y => upperCollarMap h y ∈
      (subdivisionCollar h).edgeCentres.image (lowerCollarMap h)) =
      Finset.univ.image fun a : Fin (n * 6) × Fin 3 =>
        bottomFace (pieceTri tri) a.1 (sideMiddlePoint a.2) := by
  refine Finset.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
    obtain ⟨x, -, ex⟩ := Finset.mem_image.1 hy'
    obtain ⟨a, ha⟩ := exists_bottomFace_eq_of_edgeCentre h.pieces hy (height_eq_zero_of_meet h ex)
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨bottomFace_mem_edgeCentres h.pieces a, Finset.mem_image.2
      ⟨_, topFace_mem_edgeCentres h (pieceIndex n a.1, a.2),
        (upperCollarMap_bottomFace h _ _).symm⟩⟩

/-- The states at the bottom of the second collar are those it shares with the first. -/
theorem faceCentres_filter_twiceCollar :
    ((subdivisionCollar h.pieces).faceCentres.filter fun y => upperCollarMap h y ∈
      (subdivisionCollar h).faceCentres.image (lowerCollarMap h)) =
      Finset.univ.image fun t => bottomFace (pieceTri tri) t stdSimplex.barycenter := by
  refine Finset.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
    obtain ⟨x, -, ex⟩ := Finset.mem_image.1 hy'
    obtain ⟨a, ha⟩ := exists_bottomFace_eq_of_faceCentre h.pieces hy (height_eq_zero_of_meet h ex)
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨bottomFace_mem_faceCentres h.pieces a, Finset.mem_image.2
      ⟨_, topFace_mem_faceCentres h (pieceIndex n a),
        (upperCollarMap_bottomFace h _ _).symm⟩⟩

section Sum

variable {B : Set (doubleCollarSpace tri)} {U : TetraSystem (doubleCollarSpace tri) B}
  {ι₁ : Fin (subdivisionCollar h).card → Fin U.card}
  {ι₂ : Fin (subdivisionCollar h.pieces).card → Fin U.card}
  (h₁ : IsPart (subdivisionCollar h) U (lowerCollarMap h) ι₁)
  (h₂ : IsPart (subdivisionCollar h.pieces) U (upperCollarMap h) ι₂) (hU : U.IsGlued)
  {G : Type w'} [Group G] (ρ : PathDegree (doubleCollarSpace tri) G) {k : Type*} [Field k]
  {J I₀ : Type*} [Nonempty J] [Nonempty I₀] {gp gn : TetWeights k J I₀} {col : G → Finset J}
  {st : J → J → J → Finset I₀} {d : J → k} {degs : Set G}
  (hflip : IsFlipUndone gp gn col st d degs) (htri : HasTriangles col st degs)
  (hdeg : ∀ t a b, ρ.deg (U.edge t a b) ∈ degs)
  (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (c : k) (hc : c ≠ 0)

omit [T2Space X] [Nonempty J] [Nonempty I₀] hU in
include hdeg in
/-- The degrees of the edges of a part are among those of the whole. -/
theorem deg_edge_mem {W₁ : Type} [TopologicalSpace W₁] {B₁ : Set W₁} {T : TetraSystem W₁ B₁}
    {i : C(W₁, doubleCollarSpace tri)} {ι : Fin T.card → Fin U.card} (hp : IsPart T U i ι)
    (t : Fin T.card) (a b : Fin 4) : (ρ.comap i).deg (T.edge t a b) ∈ degs := by
  convert hdeg (ι t) a b using 1
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show i (T.edge t a b s) = _
  rw [edge_apply, edge_apply, hp.cell_eq]

include h₁ h₂ hU hflip htri hdeg hd hc in
/-- **The second collar carries every functional of the pieces to the first**: some functional of
the pieces of the pieces transfers to it. -/
theorem exists_transferFunctional_eq
    (Φ : (collarSpace tri → J) → (collarSpace tri → I₀) → k)
    (hΦ : ∀ ⦃χ χ' s s'⦄,
      EqOn χ χ' ↑(Finset.univ.image fun a : (Fin n × (Fin 3 × Fin 2)) × Fin 3 =>
        topFace tri a.1 (sideMiddlePoint a.2)) →
      EqOn s s' ↑(Finset.univ.image fun a => topFace tri a stdSimplex.barycenter) →
      Φ χ s = Φ χ' s') :
    ∃ Φ₂ : (collarSpace (pieceTri tri) → J) → (collarSpace (pieceTri tri) → I₀) → k,
      (∀ ⦃χ χ' s s'⦄,
        EqOn χ χ' ↑(Finset.univ.image fun a : (Fin (n * 6) × (Fin 3 × Fin 2)) × Fin 3 =>
          topFace (pieceTri tri) a.1 (sideMiddlePoint a.2)) →
        EqOn s s' ↑(Finset.univ.image fun a => topFace (pieceTri tri) a stdSimplex.barycenter) →
        Φ₂ χ s = Φ₂ χ' s') ∧
      ∀ χ s, (∀ x ∈ (subdivisionCollar h).edgeCentres,
          χ x ∈ col (colourDeg (ρ.comap (lowerCollarMap h)) (subdivisionCollar h) x)) →
        (∀ y ∈ (subdivisionCollar h).faceCentres,
          s y ∈ stateSet (subdivisionCollar h) st χ y) →
        transferFunctional (subdivisionCollar h) (subdivisionCollar h.pieces) (lowerCollarMap h)
          (upperCollarMap h) (ρ.comap (upperCollarMap h)) gp gn col st d c Φ₂ χ s = Φ χ s := by
  have hcE₂ := edgeCentres_filter_twiceCollar h
  have hcF₂ := faceCentres_filter_twiceCollar h
  set i₁ := lowerCollarMap h
  set i₂ := upperCollarMap h
  let bJ : doubleCollarSpace tri → J := fun _ => Classical.arbitrary J
  let bI : doubleCollarSpace tri → I₀ := fun _ => Classical.arbitrary I₀
  set E₂ := Finset.univ.image fun a : Fin (n * 6) × Fin 3 =>
    bottomFace (pieceTri tri) a.1 (sideMiddlePoint a.2)
  set F₂ := Finset.univ.image fun t => bottomFace (pieceTri tri) t stdSimplex.barycenter
  set K₁ := (subdivisionCollar h).edgeCentres.filter fun x =>
    i₁ x ∈ (subdivisionCollar h.pieces).edgeCentres.image i₂
  set N := ((subdivisionCollar h).vertexPoints.image i₁ ∩
    (subdivisionCollar h.pieces).vertexPoints.image i₂).card
  let f₂ : (collarSpace (pieceTri tri) → J) → (collarSpace (pieceTri tri) → I₀) → k := fun χ s =>
    (c ^ N)⁻¹ * (∏ p ∈ K₁, d (extend i₂ χ bJ (i₁ p))) *
      Φ (extend i₂ χ bJ ∘ i₁) (extend i₂ s bI ∘ i₁)
  have hf₂ : ∀ ⦃χ χ' : collarSpace (pieceTri tri) → J⦄ ⦃s s' : collarSpace (pieceTri tri) → I₀⦄,
      EqOn χ χ' ↑E₂ → EqOn s s' ↑F₂ → f₂ χ s = f₂ χ' s' := by
    refine fun χ χ' s s' he hs => congrArg₂ (· * ·)
      (congrArg _ (Finset.prod_congr rfl fun p hp => ?_)) (hΦ (fun x hx => ?_) fun x hx => ?_)
    · obtain ⟨hp, hp'⟩ := Finset.mem_filter.1 hp
      obtain ⟨y, hy, ey⟩ := Finset.mem_image.1 hp'
      rw [← ey, h₂.injective.extend_apply, h₂.injective.extend_apply, he]
      rw [Finset.mem_coe, ← hcE₂]
      exact Finset.mem_filter.2 ⟨hy, ey ▸ Finset.mem_image_of_mem _ hp⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      simp only [comp_apply, i₁, lowerCollarMap_topFace]
      rw [h₂.injective.extend_apply, h₂.injective.extend_apply]
      exact he (Finset.mem_image.2 ⟨((pieceIndex n).symm a.1, a.2), Finset.mem_univ _, rfl⟩)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      simp only [comp_apply, i₁, lowerCollarMap_topFace]
      rw [h₂.injective.extend_apply, h₂.injective.extend_apply]
      exact hs (Finset.mem_image.2 ⟨(pieceIndex n).symm a, Finset.mem_univ _, rfl⟩)
  obtain ⟨Φ₂, hΦ₂, -, hsum₂⟩ := exists_systemSumWith_subdivisionCollar h.pieces (ρ.comap i₂) hflip
      htri
    (deg_edge_mem ρ hdeg h₂) hd c hc (E := E₂) (F := F₂) rfl rfl f₂ hf₂
  refine ⟨Φ₂, hΦ₂, fun χ s hχ hs => ?_⟩
  have key := hsum₂ (extend i₁ χ bJ ∘ i₂) (extend i₁ s bI ∘ i₂) (fun y hy => ?_) fun y hy => ?_
  rw [← hcE₂, ← hcF₂] at key
  refine (show _ = c ^ N * (∏ p ∈ K₁, d (χ p))⁻¹ * f₂ (extend i₁ χ bJ ∘ i₂) (extend i₁ s bI ∘ i₂)
    from ?_).trans ?_
  · rw [← key]
    unfold transferFunctional
    convert rfl
  · have hprod : ∏ p ∈ K₁, d (extend i₂ (extend i₁ χ bJ ∘ i₂) bJ (i₁ p)) =
        ∏ p ∈ K₁, d (χ p) := Finset.prod_congr rfl fun p hp => by
      obtain ⟨y, -, ey⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).2
      rw [extend_extend_apply h₁.injective h₂.injective χ bJ ey.symm]
    have hne : ∏ p ∈ K₁, d (χ p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => hd _ _ (hχ p (Finset.mem_filter.1 hp).1)
    have hval : Φ (extend i₂ (extend i₁ χ bJ ∘ i₂) bJ ∘ i₁)
        (extend i₂ (extend i₁ s bI ∘ i₂) bI ∘ i₁) = Φ χ s := hΦ
      (fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact extend_extend_apply h₁.injective h₂.injective χ bJ (lowerCollarMap_topFace h _ _))
      fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact extend_extend_apply h₁.injective h₂.injective s bI (lowerCollarMap_topFace h _ _)
    simp only [f₂, hprod, hval]
    rw [show c ^ N * (∏ p ∈ K₁, d (χ p))⁻¹ * ((c ^ N)⁻¹ * (∏ p ∈ K₁, d (χ p)) * Φ χ s) =
      (c ^ N * (c ^ N)⁻¹) * ((∏ p ∈ K₁, d (χ p))⁻¹ * ∏ p ∈ K₁, d (χ p)) * Φ χ s by ring,
      mul_inv_cancel₀ (pow_ne_zero _ hc), inv_mul_cancel₀ hne, one_mul, one_mul]
  · obtain ⟨hy', hy''⟩ := Finset.mem_filter.1 (hcE₂.symm ▸ hy)
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 hy''
    rw [← h₂.colourDeg_eq (ρ₁ := ρ.comap i₂) (fun p => rfl) hU hy', comp_apply, ← ex,
      h₁.injective.extend_apply, h₁.colourDeg_eq (ρ₁ := ρ.comap i₁) (fun p => rfl) hU hx]
    exact hχ x hx
  · obtain ⟨hy', hy''⟩ := Finset.mem_filter.1 (hcF₂.symm ▸ hy)
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 hy''
    rw [← h₂.stateSet_eq st (extend i₁ χ bJ) hy', comp_apply, ← ex,
      h₁.injective.extend_apply, h₁.stateSet_eq st (extend i₁ χ bJ) hx,
      extend_comp h₁.injective]
    exact hs x hx

end Sum

/-- **The state sum of two collars is onto**: every function of the labels and states of the old
triangles is the sum with these frozen and a functional of those of the pieces of the pieces. -/
theorem exists_systemSumWith_twiceCollar {B : Set (doubleCollarSpace tri)}
    {U : TetraSystem (doubleCollarSpace tri) B}
    (e : Fin (subdivisionCollar h).card ⊕ Fin (subdivisionCollar h.pieces).card ≃ Fin U.card)
    (h₁ : IsPart (subdivisionCollar h) U (lowerCollarMap h) (e ∘ Sum.inl))
    (h₂ : IsPart (subdivisionCollar h.pieces) U (upperCollarMap h) (e ∘ Sum.inr)) (hU : U.IsGlued)
    {G : Type w'} [Group G] (ρ : PathDegree (doubleCollarSpace tri) G) {k : Type*} [Field k]
    {J I₀ : Type*} [Nonempty J] [Nonempty I₀] {gp gn : TetWeights k J I₀} {col : G → Finset J}
    {st : J → J → J → Finset I₀} {d : J → k} {degs : Set G}
    (hflip : IsFlipUndone gp gn col st d degs) (htri : HasTriangles col st degs)
    (hdeg : ∀ t a b, ρ.deg (U.edge t a b) ∈ degs)
    (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0) (c : k) (hc : c ≠ 0)
    {E F : Finset (doubleCollarSpace tri)}
    (hE : E = Finset.univ.image fun a : Fin n × Fin 3 =>
      lowerCollarMap h (bottomFace tri a.1 (sideMiddlePoint a.2)))
    (hF : F = Finset.univ.image fun i =>
      lowerCollarMap h (bottomFace tri i stdSimplex.barycenter))
    (f : (doubleCollarSpace tri → J) → (doubleCollarSpace tri → I₀) → k)
    (hf : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E → EqOn s s' ↑F → f χ s = f χ' s') :
    ∃ Φ : (doubleCollarSpace tri → J) → (doubleCollarSpace tri → I₀) → k,
      IsRimFunctional (⋃ b, range (upperCollarMap h ∘ topFace (pieceTri tri) b)) Φ ∧
      ∀ χ₀ s₀, (∀ x ∈ E, χ₀ x ∈ col (colourDeg ρ U x)) →
        (∀ y ∈ F, s₀ y ∈ stateSet U st χ₀ y) →
        systemSumWith ρ U gp gn col st d c
          (fun χ s => frozenAt E F χ₀ s₀ χ s * Φ χ s) = f χ₀ s₀ := by
  set i₁ := lowerCollarMap h
  set i₂ := upperCollarMap h
  set ρ₁ := ρ.comap i₁
  let bJ : doubleCollarSpace tri → J := fun _ => Classical.arbitrary J
  let bI : doubleCollarSpace tri → I₀ := fun _ => Classical.arbitrary I₀
  set E₁ := Finset.univ.image fun a : Fin n × Fin 3 => bottomFace tri a.1 (sideMiddlePoint a.2)
  set F₁ := Finset.univ.image fun i => bottomFace tri i stdSimplex.barycenter
  have hE₁ : E = E₁.image i₁ := by rw [hE, Finset.image_image]; rfl
  have hF₁ : F = F₁.image i₁ := by rw [hF, Finset.image_image]; rfl
  -- the first collar
  have hf₁ : ∀ ⦃χ χ' : collarSpace tri → J⦄ ⦃s s' : collarSpace tri → I₀⦄, EqOn χ χ' ↑E₁ →
      EqOn s s' ↑F₁ → f (extend i₁ χ bJ) (extend i₁ s bI) =
        f (extend i₁ χ' bJ) (extend i₁ s' bI) := by
    refine fun χ χ' s s' he hs => hf (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hE₁ ▸ hx)
      rw [h₁.injective.extend_apply, h₁.injective.extend_apply, he hy]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hF₁ ▸ hx)
      rw [h₁.injective.extend_apply, h₁.injective.extend_apply, hs hy]
  obtain ⟨Φ₁, hΦ₁, -, hsum₁⟩ := exists_systemSumWith_subdivisionCollar h ρ₁ hflip htri
      (deg_edge_mem ρ hdeg h₁) hd c
    hc (E := E₁) (F := F₁) rfl rfl _ hf₁
  obtain ⟨Φ₂, hΦ₂, htransfer⟩ :=
    exists_transferFunctional_eq h h₁ h₂ hU ρ hflip htri hdeg hd c hc Φ₁ hΦ₁
  have htop : ∀ a q, i₂ (topFace (pieceTri tri) a q) ∈
      ⋃ b, range (i₂ ∘ topFace (pieceTri tri) b) := fun a q => mem_iUnion.2 ⟨a, q, rfl⟩
  refine ⟨fun χ s => Φ₂ (χ ∘ i₂) (s ∘ i₂), fun χ χ' s s' he hs => hΦ₂ ?_ ?_,
    fun χ₀ s₀ hχ₀ hs₀ => ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact he (htop _ _)
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hs (htop _ _)
  have hfrozen : ∀ χ s, frozenAt (k := k) E F χ₀ s₀ χ s =
      frozenAt E₁ F₁ (χ₀ ∘ i₁) (s₀ ∘ i₁) (χ ∘ i₁) (s ∘ i₁) := fun χ s =>
    IsPart.frozenAt_comp _ _ _ _ (by convert hE₁) (by convert hF₁) χ₀ χ s₀ s
  simp only [hfrozen]
  refine (systemSumWith_union_transfer gp gn col st d c e (fun _ => rfl) (fun _ => rfl) h₁ h₂ hU
    (ρ₁ := ρ₁) (ρ₂ := ρ.comap i₂) (fun p => rfl) (fun p => rfl) hc hd
        (Φ₁ := frozenAt E₁ F₁ (χ₀ ∘ i₁) (s₀ ∘ i₁)) (Φ₂ := Φ₂)
    ?_ ?_).trans ?_
  · exact fun χ χ' s s' he hs => if_congr
      (and_congr (forall₂_congr fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
          rw [he (bottomFace_mem_edgeCentres h a)])
        (forall₂_congr fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
          rw [hs (bottomFace_mem_faceCentres h a)])) rfl rfl
  · intro χ χ' s s' he hs
    refine hΦ₂ (fun x hx => he ?_) fun x hx => hs ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact topFace_mem_edgeCentres h.pieces a
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact topFace_mem_faceCentres h.pieces a
  have hmem₁ : ∀ x ∈ E₁, x ∈ (subdivisionCollar h).edgeCentres := fun x hx => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact bottomFace_mem_edgeCentres h a
  have hmem₁' : ∀ x ∈ F₁, x ∈ (subdivisionCollar h).faceCentres := fun x hx => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact bottomFace_mem_faceCentres h a
  refine Eq.trans ?_ ((hsum₁ (χ₀ ∘ i₁) (s₀ ∘ i₁) (fun x hx => ?_) fun x hx => ?_).trans ?_)
  · rw [systemSumWith, systemSumWith]
    refine congrArg _ (assignSum_congr fun χ hχ _ => congrArg _
      (assignSum_congr fun s hs _ => ?_))
    rw [htransfer χ s hχ hs]
  · rw [← h₁.colourDeg_eq (ρ₁ := ρ₁) (fun p => rfl) hU (hmem₁ x hx)]
    exact hχ₀ _ (hE₁ ▸ Finset.mem_image_of_mem _ hx)
  · rw [← h₁.stateSet_eq st χ₀ (hmem₁' x hx)]
    exact hs₀ _ (hF₁ ▸ Finset.mem_image_of_mem _ hx)
  · refine hf (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (hE₁ ▸ Finset.mem_coe.1 hx)
      rw [h₁.injective.extend_apply, comp_apply]
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (hF₁ ▸ Finset.mem_coe.1 hx)
      rw [h₁.injective.extend_apply, comp_apply]

end FieldTheoryResults.DeltaSurface

end

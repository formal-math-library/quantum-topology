/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Labels.Motions
import Canon.Lemmas.CircleCore.States.StateLabels

/-!
# Labels of sheets over moving surfaces

When a surface moves together with a state on it, the sheets over it move with it. This gives a path
of labels, whose ends are the labels of the sheets over the two surfaces.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Stack.Motion.label`: the label of the sheets over it.
* `AdditionalLemmas.CircleCore.Stack.Motion.vertex_label`,
  `AdditionalLemmas.CircleCore.Stack.Motion.label_face`: its ends, and its faces where nothing moves.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l : ℕ} {Z : Stack b} {K : Set (ℝ × ℝ)}

namespace Stack.Motion

variable {C : Z.Motion K} {M : Fin (l + 1) → ℝ × ℝ → ℝ} (hM : ∀ i, M i ∈ C.carrier)

section

variable {J : ∀ i, IntSimplex (steps a b i) l} (hJ : Z.IsCutAt K J)

/-- The points of the surfaces. -/
theorem exists_of_mem {β : Fin 1} {z} (hz : z ∈ (family hM hJ).toTuple.1.2 β) :
    ∃ q ∈ K, q.2 = z.1.1.2.1 0 := by
  obtain ⟨x, u, hx, rfl⟩ := (family hM hJ).mem_graphInf.1 hz
  exact ⟨_, interior_subset (mem_of_box hM hJ hx.1.2 hx.1.1), rfl⟩

theorem liesBetween_family {s : ⦋a⦌ ⟶ ⦋1⦌}
    (h : ∀ q ∈ K, ∀ (j : Fin (a + 1)) p, (s.toOrderHom j = 0 → (J 0).b j p < q.2) ∧
      (s.toOrderHom j = 1 → q.2 < (J 0).a j p)) :
    LiesBetween (m := 1) (a := a) (b := b) (family hM hJ).toTuple fun _ => s where
  avoids β z hz j := by
    obtain ⟨q, hq, e⟩ := exists_of_mem hM hJ hz
    exact e ▸ h q hq j _
  avoids_outer β z hz j := by
    obtain ⟨q, hq, e⟩ := exists_of_mem hM hJ hz
    have h' := mem_Ioo_of_mem_plate (C.subset hq)
    rw [← e]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · change (outerLines l).b (s.toOrderHom j) z.1.1.2.2 < q.2
      rw [hj]
      exact h'.1
    · change q.2 < (outerLines l).a (s.toOrderHom j) z.1.1.2.2
      rw [hj]
      exact h'.2

end

/-- The moving surface between the lines of the bounding circle. -/
def bordism : BordFamily 1 1 b l :=
  (family hM (Z.isCutAt_levelCuts C.subset)).toTuple

theorem liesBetween_bordism : LiesBetween (bordism hM) fun _ => 𝟙 _ :=
  liesBetween_family _ _ fun q hq j p => by
    have h := mem_Ioo_of_mem_plate (C.subset hq)
    change Fin 2 at j
    fin_cases j
    · exact ⟨fun _ => h.1, fun h' => absurd h' zero_ne_one⟩
    · exact ⟨fun h' => absurd h' one_ne_zero, fun _ => h.2⟩

/-- The surface does not depend on the lines, if it lies between the first and the last one. -/
theorem family_eq {a' : ℕ} {J : ∀ i, IntSimplex (steps a b i) l}
    {J' : ∀ i, IntSimplex (steps a' b i) l} (hJ : Z.IsCutAt K J) (hJ' : Z.IsCutAt K J')
    (h : ∀ q ∈ K, ∀ p, q.2 ∈ Ioo ((J 0).a 0 p) ((J 0).b (Fin.last _) p))
    (h' : ∀ q ∈ K, ∀ p, q.2 ∈ Ioo ((J' 0).a 0 p) ((J' 0).b (Fin.last _) p)) :
    (family hM hJ).toTuple.1.2 = (family hM hJ').toTuple.1.2 := by
  have hg (β) : (family hM hJ).graph β = (family hM hJ').graph β := by
    refine Set.ext fun x => and_congr_right fun hx => ?_
    have hx' : ∑ i, ExtSimplex.mixWeight i x.2.2.1 * M i (x.1 0, x.2.1 0) = x.2.1 1 := hx
    have h₂ : (∀ i : Fin 2, x.2.1 i.succ ∈ Ioo ((J i.succ).a 0 x.2.2)
        ((J i.succ).b (Fin.last _) x.2.2)) ↔ ∀ i : Fin 2, x.2.1 i.succ ∈
          Ioo ((J' i.succ).a 0 x.2.2) ((J' i.succ).b (Fin.last _) x.2.2) :=
      forall_congr' fun i => by rw [hJ.levels i, hJ'.levels i]; rfl
    refine Fin.forall_fin_succ.trans (Iff.trans ?_ Fin.forall_fin_succ.symm)
    refine (and_congr_right' h₂).trans (and_congr_left fun h₃ => ?_)
    have hq : (x.1 0, x.2.1 0) ∈ K := interior_subset (C.isInside _ (sum_mem hM x.2.2) _
      (hx'.trans_le ((h₃ 0).2.trans_eq (hJ'.level (Fin.last b) x.2.2).2).le))
    exact iff_of_true (h _ hq _) (h' _ hq _)
  refine funext fun β => Set.ext fun z => ?_
  refine (family hM hJ).mem_graphInf.trans (Iff.trans ?_ (family hM hJ').mem_graphInf.symm)
  rw [hg]

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R} {N : ℕ}
  (hf : IsConstantOnClusters f N) (hN : 1 ≤ N) {X : Site 1} (hK : K ⊆ X.pit)
  (hl : K ⊆ X.left (Fin.last 1)) (hr : K ⊆ X.right 0)
  (u : Fin (l + 1) → (C.over X).space.carrier) (hu : ∀ i, ∀ q ∈ K, (u i).1.2 q = M i q)

include hf hN hl hr in
/-- The value of the moving surface in a sheet does not depend on the lines of the sheet. -/
theorem cellMap_base : cellMap f (cell hK u hM hu).base = cellMap f (bordism hM) := by
  have hu' (p) : (C.over X).IsSurface ((C.over X).space.mix u p).1 :=
    ((C.over X).space.mix u p).2
  have h : LiesBetween (m := 1) (a := 1) (b := b) (cell hK u hM hu).base fun _ => 𝟙 _ := by
    rw [base_cell]
    refine liesBetween_family _ _ fun q hq j p => ?_
    change Fin 2 at j
    fin_cases j
    · exact ⟨fun _ => (hu' p).right 0 q (hr hq), fun h' => absurd h' zero_ne_one⟩
    · exact ⟨fun h' => absurd h' one_ne_zero, fun _ => (hu' p).left (Fin.last 1) q (hl hq)⟩
  have hG : (cell hK u hM hu).base.1.2 = (bordism hM).1.2 := by
    rw [base_cell]
    refine family_eq hM _ _ (fun q hq p => ?_) fun q hq p => ?_
    · exact ⟨((hu' p).lt 0).trans ((hu' p).right 0 q (hr hq)),
        ((hu' p).left (Fin.last 1) q (hl hq)).trans ((hu' p).lt _)⟩
    · have h' := mem_Ioo_of_mem_plate (C.subset hq)
      exact ⟨(show (0 : ℝ) < 1 / 4 by norm_num).trans h'.1,
        h'.2.trans (show (3 / 4 : ℝ) < 1 by norm_num)⟩
  exact (h.isGroupedRow (γ := id) (s := fun _ => 𝟙 _) hf hN (liesBetween_bordism hM) (fun i => by
    rw [base_cell]
    exact (isCutAt_line hK u).levels i) hG).eq

end Stack.Motion

section States

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))

variable {C : Z.Motion K} {M : Fin (l + 1) → ℝ × ℝ → ℝ} {hM : ∀ i, M i ∈ C.carrier}
  (t : States x 1 b (cellMap f (Stack.Motion.bordism hM))) {N : ℕ} (hf : IsConstantOnSheets f x)
  (hc : IsConstantOnClusters f N) (hN : 1 ≤ N) {X : Site 1} (hK : K ⊆ X.pit)
  (hl : K ⊆ X.left (Fin.last 1)) (hr : K ⊆ X.right 0)
  (u : Fin (l + 1) → (C.over X).space.carrier) (hu : ∀ i, ∀ q ∈ K, (u i).1.2 q = M i q)

/-- **The label of a simplex of sheets over a moving surface** with states. -/
def Stack.Motion.label : (Functor.const _).obj Δ[l] ⟶ (labelledWells b).space x ⦋1⦌ :=
  (Stack.Motion.cell hK u hM hu).label hf (𝟙 _)
    { t with
      upper := t.upper.trans ((Stack.Motion.cellMap_base hM hc hN hK hl hr u hu).symm.trans
        (Category.id_comp _).symm) }

section Point

variable {W : NUpleSimplicialSpace.{0} 1}

/-- An object, as a point of the cylinders over simplices. -/
def simplexPoint (w : W.Obj) (l : ℕ) :
    (Functor.const _).obj (Δ[l] : SSet.{0}) ⟶ W ⋙ tensorLeft Δ[l] where
  app K := lift (𝟙 _) (SSet.const ((W.map (toZero K.unop).op).app _ w))
  naturality K K' φ := by
    have h : (toZero K.unop).op ≫ φ = (toZero K'.unop).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    have h' : (W.map φ).app _ ((W.map (toZero K.unop).op).app _ w) =
        (W.map (toZero K'.unop).op).app _ w := by
      rw [← h, W.map_comp]
      rfl
    refine (Category.id_comp _).trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp [SSet.const_comp, h']

theorem simplexPoint_parameter (w : W.Obj) :
    simplexPoint w l ≫ cylinderParameter W l = 𝟙 _ := by
  ext K : 2
  exact lift_fst _ _

theorem simplexPoint_point (w : W.Obj) :
    simplexPoint w l ≫ cylinderPoint W l = constHom w _ := by
  ext K : 2
  exact lift_snd _ _

end Point

/-- **The labels of the sheets over a fixed surface**, for one state. -/
theorem simplexPoint_labels {Z : Stack b} (Y : Colouring Z 1) {s : (Discs.Bord 1 b).Obj}
    (hs : Y.bordism 0 = s) (w : (Fill f s).Obj) {P : Y.Ground} (v : Fin (l + 1) → Y.Sheets P)
    {t : States x 1 b (𝟙 _ ≫ cellMap f (Stack.cell Y.isInside_iUnion v).base)}
    (ht : t.cell = constHom (objMap (fillingsι _) w) _) :
    simplexPoint w l ≫ (Y.labels h₀ hf hc hN hs P).map v =
      (Stack.cell Y.isInside_iUnion v).label hf (𝟙 _) t := by
  have h {j} (T : (Functor.const _).obj Δ[l] ⟶ (grids R).obj j) :
      simplexPoint w l ≫ cylinderParameter _ l ≫ T = 𝟙 _ ≫ T := by
    rw [← Category.assoc, simplexPoint_parameter]
  refine labelledWells.hom_ext ?_ (h (cellMap f (Stack.cell Y.isInside_iUnion v).floor))
    (h (cellMap f (Stack.cell Y.isInside_iUnion v).sheet))
  refine Eq.trans ?_ ht.symm
  rw [← constHom_comp, ← simplexPoint_point]
  rfl

/-- States on a fixed surface. -/
def pointStates {Z : Stack b} (Y : Colouring Z 1) {s : (Discs.Bord 1 b).Obj}
    (hs : Y.bordism 0 = s) (w : (Fill f s).Obj) {P : Y.Ground} (v : Fin (l + 1) → Y.Sheets P) :
    States x 1 b (𝟙 _ ≫ cellMap f (Stack.cell Y.isInside_iUnion v).base) :=
  fillStates h₀ (constHom w _) (hs ▸ (Y.cellMap_base hc hN v).symm.trans (Category.id_comp _).symm)

namespace Stack.Motion

variable {Z' : Stack b} {Y : Colouring Z' 1} {s : (Discs.Bord 1 b).Obj} (hs : Y.bordism 0 = s)
  (w : (Fill f s).Obj) {i : Fin 2} {M : Fin 2 → ℝ × ℝ → ℝ} (hi : M i = Z'.M)

include hi in
/-- **The ends of a path of labels** are labels of sheets over one surface. -/
theorem vertex_label {C : Z.Motion K} {hM : ∀ i, M i ∈ C.carrier}
    (t : States x 1 b (cellMap f (bordism hM))) {X : Site 1} (hX : X = Y.site fun _ => 𝟙 ⦋1⦌)
    (hK : K ⊆ X.pit) (hl : K ⊆ X.left (Fin.last 1)) (hr : K ⊆ X.right 0)
    (u : Fin 2 → (C.over X).space.carrier) (hu : ∀ i, ∀ q ∈ K, (u i).1.2 q = M i q)
    {v : Y.Sheets} (hv : v.1 = (u i).1)
    (hw : (Functor.const _).map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) ≫ t.cell =
      constHom (objMap (fillingsι _) w) _) :
    (Functor.const _).map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) ≫
        label t hf hc hN hK hl hr u hu =
      simplexPoint w 0 ≫ (Y.labels h₀ hf hc hN hs).map fun _ => v := by
  subst hX
  have hι : Function.Injective fun _ : Fin 1 => i := fun _ _ _ => Subsingleton.elim _ _
  rw [simplexPoint_labels h₀ hf hc hN Y hs w _ (t := pointStates h₀ hc hN Y hs w _)
    (constHom_comp _ _)]
  refine labelledWells.hom_ext ?_ ?_ ?_
  · exact hw.trans (constHom_comp _ _).symm
  · refine (map_comp_cellMap _ _ _).trans (congrArg (cellMap f) ?_)
    refine (spatial_floor hK u hM hu hι).trans ?_
    have h := reindex_floor hK (l := 0) (fun _ => u i) (fun _ => hM i) (fun _ => hu i)
      Y.isInside_iUnion (g := fun _ => OrderHom.id) (g₀ := fun _ => OrderHom.id) (v := fun _ => v)
      (fun _ => hv) (fun _ => rfl) fun s q t _ => by
        have hs := ExtSimplex.sum_mixWeight s
        rw [← Finset.sum_mul, hs, one_mul, hi]
    exact (StableStrTuple.reindex_id _).symm.trans h
  · refine (map_comp_cellMap _ _ _).trans (congrArg (cellMap f) ?_)
    refine (spatial_sheet hK u hM hu hι).trans ?_
    have h := reindex_sheet hK (l := 0) (fun _ => u i) (fun _ => hM i) (fun _ => hu i)
      Y.isInside_iUnion (g := fun _ => OrderHom.id) (v := fun _ => v) fun _ => hv
    exact (StableStrTuple.reindex_id _).symm.trans h

theorem levelMap_comp_levelMap (a : ℕ) {b b' b'' : ℕ} (β : ⦋b''⦌ ⟶ ⦋b'⦌) (γ : ⦋b'⦌ ⟶ ⦋b⦌)
    (i : Fin 3) : (levelMap a γ i).comp (levelMap a β i) = levelMap a (β ≫ γ) i := by
  fin_cases i <;> rfl

/-- **A face of a simplex of labels** where neither the surface nor the state moves. -/
theorem label_face {Z : Stack (b + 1)} {C : Z.Motion K} {M : Fin (l + 1) → ℝ × ℝ → ℝ}
    {hM : ∀ i, M i ∈ C.carrier}
    (t : States x 1 (b + 1) (cellMap f (bordism hM))) {X : Site 1}
    (hX : X = Y.site fun _ => 𝟙 ⦋1⦌)
    (hK : K ⊆ X.pit) (hl : K ⊆ X.left (Fin.last 1)) (hr : K ⊆ X.right 0)
    (u : Fin (l + 1) → (C.over X).space.carrier) (hu : ∀ i, ∀ q ∈ K, (u i).1.2 q = M i q)
    (i : Fin (b + 2)) {v : Fin (l + 1) → Y.Sheets} (hv : ∀ r, (v r).1 =
      (fun j k => (u r).1.1 j (levelMap 1 (SimplexCategory.δ i.castSucc) j k), (u r).1.2))
    (h : ∀ (s : ExtSimplex l) (q), ∀ t ∈ Ioo (Z'.c 0) (Z'.c (Fin.last b) + 1),
      (∑ i, ExtSimplex.mixWeight i s.1 * M i q = t ↔ Z'.M q = t))
    (hw : t.cell ≫ gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i.succ) =
      constHom (objMap (fillingsι _) w) _) :
    label t hf hc hN hK hl hr u hu ≫ labelledWells.face i =
      simplexPoint w l ≫ (Y.labels h₀ hf hc hN hs).map v := by
  subst hX
  rw [simplexPoint_labels h₀ hf hc hN Y hs w _ (t := pointStates h₀ hc hN Y hs w _)
    (constHom_comp _ _)]
  refine WellCell.label_face hf i ?_ ?_ ?_
  · refine reindex_floor hK u hM hu Y.isInside_iUnion hv (fun j => ?_) h
    rw [levelMap_comp_levelMap, levelMap_comp_levelMap]
    exact congrArg (levelMap 1 · j) (SimplexCategory.δ_comp_δ (Fin.le_last i))
  · exact reindex_sheet hK u hM hu Y.isInside_iUnion hv
  · exact hw.trans (constHom_comp _ _).symm

end Stack.Motion

end States

end AdditionalLemmas.CircleCore

end

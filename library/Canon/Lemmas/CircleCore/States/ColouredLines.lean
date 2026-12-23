/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillings.Lifts
import Canon.Lemmas.CircleCore.Labels.ColouredSheets
import Canon.Lemmas.CircleCore.States.RowLines

/-!
# The lines of a sheet between its wells

The lines of a sheet run between the surfaces in its wells as prescribed. So a field theory that is
constant on clusters gives a row of cells, with the values of these surfaces in its columns.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l m : ℕ} {Z : Stack b} (Y : Colouring Z m)

namespace Colouring

/-- The surfaces of the colours between the lines of the bounding circle. -/
def bordism (l : ℕ) : BordFamily m 1 b l :=
  (Y.family (Z.isCutAt_levelCuts (iUnion_subset Y.subset))).toTuple

variable {Y} {J : ∀ i, IntSimplex (steps a b i) l} (hJ : Z.IsCutAt (⋃ β, Y.part β) J)

/-- The points of the surface of a colour. -/
theorem exists_of_mem {β : Fin m} {z} (hz : z ∈ (Y.family hJ).toTuple.1.2 β) :
    ∃ q ∈ Y.part β, q.2 = z.1.1.2.1 0 := by
  obtain ⟨x, u, hx, rfl⟩ := (Y.family hJ).mem_graphInf.1 hz
  exact ⟨_, ((Y.eq_iff (Ioo_subset_Icc_self (level_mem hJ hx.1.2))).1 hx.1.1).1, rfl⟩

theorem liesBetween_family {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    (h : ∀ β, ∀ q ∈ Y.part β, ∀ (j : Fin (a + 1)) p, ((s β).toOrderHom j = 0 → (J 0).b j p < q.2) ∧
      ((s β).toOrderHom j = 1 → q.2 < (J 0).a j p)) :
    LiesBetween (m := m) (a := a) (b := b) (Y.family hJ).toTuple s where
  avoids β z hz j := by
    obtain ⟨q, hq, e⟩ := exists_of_mem hJ hz
    exact e ▸ h β q hq j _
  avoids_outer β z hz j := by
    obtain ⟨q, hq, e⟩ := exists_of_mem hJ hz
    have h' := mem_Ioo_of_mem_plate (Y.subset β hq)
    rw [← e]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · change (outerLines l).b ((s β).toOrderHom j) z.1.1.2.2 < q.2
      rw [hj]
      exact h'.1
    · change q.2 < (outerLines l).a ((s β).toOrderHom j) z.1.1.2.2
      rw [hj]
      exact h'.2

theorem liesBetween_bordism : LiesBetween (Y.bordism l) fun _ => 𝟙 _ :=
  liesBetween_family _ fun β q hq j p => by
    have h := mem_Ioo_of_mem_plate (Y.subset β hq)
    change Fin 2 at j
    fin_cases j
    · exact ⟨fun _ => h.1, fun h' => absurd h' zero_ne_one⟩
    · exact ⟨fun h' => absurd h' one_ne_zero, fun _ => h.2⟩

variable {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {P : Y.Ground}
  (u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier)

/-- **The lines of a sheet run between its wells.** -/
theorem liesBetween_members : LiesBetween (Y.members u).toTuple s :=
  liesBetween_family _ fun β q hq j p => by
    have h : (Z.over (Y.site s P)).IsSurface ((Z.over (Y.site s P)).space.mix u p).1 :=
      ((Z.over (Y.site s P)).space.mix u p).2
    exact ⟨fun hj => h.right j q (mem_biUnion (show β ∈ {i | (s i).toOrderHom j = 0} from hj) hq),
      fun hj => h.left j q (mem_biUnion (show β ∈ {i | (s i).toOrderHom j = 1} from hj) hq)⟩

/-- All surfaces lie between the first and the last line. -/
theorem members_eq (hs : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1) :
    (Y.members u).toTuple.1.2 = (Y.bordism l).1.2 := by
  have hJ := Z.isCutAt_levelCuts (l := l) (iUnion_subset Y.subset)
  have h (β) : (Y.members u).graph β = (Y.family hJ).graph β := by
    refine Set.ext fun x => and_congr_right fun hx => ?_
    have hx' : (Y.stack β).M (x.1 0, x.2.1 0) = x.2.1 1 := hx
    have h₁ (i : Fin 2) : (Pits.line u).I i.succ = levelCuts Z.c Z.mono l i.succ :=
      (Stack.isCutAt_line u).levels i
    have h₂ : (∀ i : Fin 2, x.2.1 i.succ ∈ Ioo (((Pits.line u).I i.succ).a 0 x.2.2)
        (((Pits.line u).I i.succ).b (Fin.last _) x.2.2)) ↔
          ∀ i : Fin 2, x.2.1 i.succ ∈ Ioo ((levelCuts Z.c Z.mono l i.succ).a 0 x.2.2)
            ((levelCuts Z.c Z.mono l i.succ).b (Fin.last _) x.2.2) :=
      forall_congr' fun i => by rw [h₁]; rfl
    refine Fin.forall_fin_succ.trans (Iff.trans ?_ Fin.forall_fin_succ.symm)
    refine (and_congr_right' h₂).trans (and_congr_left fun h₃ => ?_)
    have ht : x.2.1 1 ∈ Icc (Z.c 0) (Z.c (Fin.last b) + 1) := Ioo_subset_Icc_self (h₃ 0)
    have hq := ((Y.eq_iff ht).1 hx').1
    have h₄ : (Z.over (Y.site s P)).IsSurface ((Z.over (Y.site s P)).space.mix u x.2.2).1 :=
      ((Z.over (Y.site s P)).space.mix u x.2.2).2
    have h₅ := mem_Ioo_of_mem_plate (Y.subset β hq)
    refine iff_of_true ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · exact (h₄.lt 0).trans (h₄.right 0 _
        (mem_biUnion (show β ∈ {i | (s i).toOrderHom 0 = 0} from (hs β).1) hq))
    · exact (h₄.left (Fin.last _) _ (mem_biUnion (show β ∈ {i | (s i).toOrderHom (Fin.last _) = 1}
        from (hs β).2) hq)).trans (h₄.lt (Fin.last _))
    · exact (show (0 : ℝ) < 1 / 4 by norm_num).trans h₅.1
    · exact h₅.2.trans (show (3 / 4 : ℝ) < 1 by norm_num)
  refine funext fun β => Set.ext fun z => ?_
  refine (Y.members u).mem_graphInf.trans (Iff.trans ?_ (Y.family _).mem_graphInf.symm)
  rw [h]

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}

/-- **The value of the surfaces with the lines of a sheet** is a row, whose columns are the values
of the surfaces. -/
theorem isGroupedRow_members {ι : Type} [DecidableEq ι] {γ : Fin m → ι} {s : ι → (⦋a⦌ ⟶ ⦋1⦌)}
    (u : Fin (l + 1) → (Z.over (Y.site (fun β => s (γ β)) P)).space.carrier) {M : ℕ}
    (hf : IsConstantOnClusters f M) (hm : m ≤ M)
    (hs : ∀ j, (s j).toOrderHom 0 = 0 ∧ (s j).toOrderHom (Fin.last _) = 1) :
    IsGroupedRow γ s (cellMap f (Y.bordism l)) (cellMap f (Y.members u).toTuple) :=
  (liesBetween_members u).isGroupedRow hf hm liesBetween_bordism
    (fun i => (Stack.isCutAt_line u).levels i) (members_eq u fun β => hs (γ β))

variable (f Y) in
/-- The value of the surfaces is constant. -/
theorem cellMap_bordism :
    cellMap f (Y.bordism l) = constHom (objMap ((gridsHom f).app _) (Y.bordism 0)) _ := by
  let θ : ⦋l⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋l⦌ ⦋0⦌ 0
  have h : StableStrTuple.spatial θ.toOrderHom (Y.bordism 0) = Y.bordism l := by
    have hI : ((Y.family (Z.isCutAt_levelCuts (l := 0) (iUnion_subset Y.subset))).spatial
        θ.toOrderHom).I = levelCuts Z.c Z.mono l := funext fun | 0 => rfl | 1 => rfl | 2 => rfl
    exact (PlanarFamily.toTuple_spatial _ _).trans (PlanarFamily.toTuple_eq hI fun β =>
      Set.ext fun x => and_congr Iff.rfl (by rw [hI]; rfl))
  rw [← h]
  refine (map_comp_cellMap f (Y.bordism 0) θ).symm.trans ?_
  refine (map_comp_simplexMap _ θ _).trans (NatTrans.ext (funext fun e => ?_))
  exact simplexMap_const_app (Y := Δ[l]) _ (SSet.stdSimplex.objEquiv.symm (𝟙 _)) e

end Colouring

end AdditionalLemmas.CircleCore

end

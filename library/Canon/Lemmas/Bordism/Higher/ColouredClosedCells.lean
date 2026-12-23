import Canon.Lemmas.Bordism.Higher.ColouredEmptyPart
import Canon.Lemmas.HigherCat.ClosedCellsFaces

/-!
# Closed morphisms of the bordisms with coloured boundary

The faces of a closed 3-morphism, or of a 4-morphism between two of them, are joined to units by
paths.  A unit has no points, so the faces have none either.

## Main results

* `HigherBord.PBordStrBdryGamma.not_mem_interval_of_closedCells`: no point lies over an interval of
  the first three directions.
-/

open Bundle CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Opposite Simplicial

namespace HigherBord

/-- A face in one of the first three directions is joined to a unit by a path. -/
theorem exists_π₀_mk_map_toCell_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    {K : Fin 1 → SimplexCategory} (c : ((closedCells 3 (n := 1) A).obj (op K)) _⦋0⦌)
    {L : Fin 4 → SimplexCategory} (φ : L ⟶ loopIndex 3 K) {i : Fin 4} (hi : (i : ℕ) < 3)
    (hφ : ∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) :
    ∃ e : ((A.obj (0 : ℕ)).obj (op L)) _⦋0⦌,
      SSet.π₀.mk (((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)
        ((closedCells.toCell 3 (n := 1) A K).app (op ⦋0⦌) c)) =
          SSet.π₀.mk (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op L)).app (op ⦋0⦌) e) :=
  relLooping.exists_π₀_mk_map_toCell_eq 3 (n := 1) _ K c L φ i hi hφ

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {N : ℕ}

/-- No point of a closed 3-morphism, or of a 4-morphism between two of them, lies over an interval
in one of the first three directions. -/
theorem PBordStrBdryGamma.not_mem_interval_of_closedCells {K : Fin 1 → SimplexCategory}
    (c : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E N 4)).obj (op K)) _⦋0⦌)
    {p : (((PBordStrBdryGamma F E N 4).obj (1 : ℕ)).obj (op (loopIndex 3 K))) _⦋0⦌}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E N 4) K).app (op ⦋0⦌) c = p)
    {z : GraphInf F E 4 0} (hz : z ∈ p.1.2 0) {i : Fin 4} (hi : (i : ℕ) < 3)
    (j : Fin ((loopIndex 3 K i).len + 1)) :
    ¬((p.1.1 i).a j z.1.1.2.2 < z.1.1.2.1 i ∧ z.1.1.2.1 i < (p.1.1 i).b j z.1.1.2.2) := by
  intro hj
  have hg : ∀ a : Fin 4, ∃ (L : SimplexCategory) (g : L ⟶ loopIndex 3 K a),
      ((p.1.1 a).reindex g.toOrderHom).a 0 z.1.1.2.2 < z.1.1.2.1 a ∧
      z.1.1.2.1 a < ((p.1.1 a).reindex g.toOrderHom).b (Fin.last _) z.1.1.2.2 ∧
      (a = i → L.len = 0 ∧ ∀ y z, g.toOrderHom y = g.toOrderHom z) := by
    intro a
    by_cases ha : a = i
    · subst ha
      exact ⟨⦋0⦌, SimplexCategory.const _ _ j, hj.1, hj.2, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    · have hb := p.subset_box 0 hz a
      exact ⟨_, 𝟙 _, hb.1, hb.2, fun h => absurd h ha⟩
  choose L g ha hb hc using hg
  obtain ⟨e, he⟩ := exists_π₀_mk_map_toCell_eq c g hi (hc i rfl).2
  subst hp
  have h := (PBordStrBdryGamma.eq_empty_iff_of_π₀_mk_eq (hc i rfl).1 he 0).2
    (Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0)
  exact h.subset ⟨hz, fun a => ⟨ha a, hb a⟩⟩

end HigherBord

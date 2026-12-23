import Canon.CobordismLurie.DualizablePart.Proofs.Generators.Reflect
import Canon.CobordismLurie.DualizablePart.Proofs.TriangleClosure
import Canon.CobordismGeneral.DualPart.Proofs.Part
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Cells

/-!
# Cells in components closed under composition

In chosen components of an n-fold space, closed under composition of halves, a simplex is chosen
when its edges are, and an adjunction of cells whose two adjoints, unit and counit are chosen is
one in the chosen components.

## Main definitions and results

* `CobordismLurie.DualizablePart.raise`: an arrow between `k`-morphisms as a `(k + 1)`-morphism.
* `CobordismLurie.DualizablePart.mem_of_steps`
* `CobordismLurie.DualizablePart.mem_of_unitCounitCellOf`
* `CobordismLurie.DualizablePart.exists_isAdjunctionCell_space`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (ClosedComponents directionFunctor)
open CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart CobordismGeneral.Exchange
open CobordismGeneral.DualPart (mapπ₀_ι_mem exists_mapπ₀_ι_eq injective_mapπ₀_ι
  isComponentInclusion_componentsSubcomplex_ι)

noncomputable section

namespace CobordismLurie.DualizablePart

variable {N k : ℕ}

/-- The arrows between `k`-morphisms are indexed as the `(k + 1)`-morphisms. -/
theorem sectR_one_eq_sectL_succ (k N : ℕ) :
    Prod.sectR ⦋1⦌ SimplexCategory ⋙ cellIndexFunctor k N =
      Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor (k + 1) N := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [Functor.assoc, Functor.assoc, cellIndexFunctor, cellIndexFunctor, Functor.pi'_eval,
    Functor.pi'_eval]
  split_ifs <;> first | rfl | omega

/-- A change of the simplex in the first direction of the cells leaves the other places. -/
theorem cellIndexFunctor_map_apply_of_ne {i : Fin N} (hi : (i : ℕ) + 1 ≠ k)
    {a a' b : SimplexCategory} (f : a ⟶ a') :
    ∃ h, (cellIndexFunctor k N).map ((f, 𝟙 b) : (a, b) ⟶ (a', b)) i = eqToHom h := by
  have key : ∀ {P : SimplexCategory × SimplexCategory ⥤ SimplexCategory}
      {F : SimplexCategory × SimplexCategory ⥤ SimplexCategory} (_ : P = F)
      (h : F.obj (a, b) = F.obj (a', b)), F.map ((f, 𝟙 b) : (a, b) ⟶ (a', b)) = eqToHom h →
        ∃ h', P.map ((f, 𝟙 b) : (a, b) ⟶ (a', b)) = eqToHom h' := by
    rintro _ F rfl h e
    exact ⟨h, e⟩
  have e := Functor.pi'_eval (fun i : Fin N =>
    if (i : ℕ) + 1 < k then (Functor.const (SimplexCategory × SimplexCategory)).obj ⦋1⦌
    else if (i : ℕ) + 1 = k then CategoryTheory.Prod.fst _ _
    else if (i : ℕ) = k then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌) i
  by_cases h₁ : (i : ℕ) + 1 < k
  · exact key (e.trans (if_pos h₁)) rfl rfl
  by_cases h₂ : (i : ℕ) = k
  · exact key (e.trans ((if_neg h₁).trans ((if_neg hi).trans (if_pos h₂)))) rfl rfl
  · exact key (e.trans ((if_neg h₁).trans ((if_neg hi).trans (if_neg h₂)))) rfl rfl

/-- The place of the first direction of the cells follows the first simplex. -/
theorem cellIndexFunctor_obj_apply_self {i : Fin N} (hi : (i : ℕ) + 1 = k)
    (p : SimplexCategory × SimplexCategory) : (cellIndexFunctor k N).obj p i = p.1 := by
  simp only [cellIndexFunctor, Functor.pi'_obj]
  rw [if_neg (by omega), if_pos hi]
  rfl

/-- At the first direction of the cells the map of a change of the first simplex is that change. -/
theorem cellIndexFunctor_map_apply_self {i : Fin N} (hi : (i : ℕ) + 1 = k)
    {p q : SimplexCategory × SimplexCategory} (f : p ⟶ q) :
    (cellIndexFunctor k N).map f i = eqToHom (cellIndexFunctor_obj_apply_self hi p) ≫ f.1 ≫
      eqToHom (cellIndexFunctor_obj_apply_self hi q).symm :=
  Functor.congr_hom ((Functor.pi'_eval (fun i : Fin N =>
    if (i : ℕ) + 1 < k then (Functor.const (SimplexCategory × SimplexCategory)).obj ⦋1⦌
    else if (i : ℕ) + 1 = k then CategoryTheory.Prod.fst _ _
    else if (i : ℕ) = k then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌) i).trans ((if_neg (by omega)).trans (if_pos hi))) f

variable {Z : NUpleSimplicialSpace.{0} N}

/-- An arrow between `k`-morphisms as a `(k + 1)`-morphism. -/
def raise (c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋1⦌)) : SSet.π₀ (((Z.cells (k + 1)) _⦋1⦌) _⦋0⦌) :=
  SSet.mapπ₀ (Z.map (eqToHom (Functor.congr_obj (sectR_one_eq_sectL_succ k N) ⦋1⦌).symm).op) c

/-- The restriction to a place of an index equal to a given one. -/
theorem mapπ₀_map_transport {F G : SimplexCategory ⥤ MultiSimplex N} (H : F = G)
    {a b : SimplexCategory} (f : a ⟶ b) (c : SSet.π₀ (Z.obj (op (F.obj b)))) :
    SSet.mapπ₀ (Z.map (G.map f).op)
        (SSet.mapπ₀ (Z.map (eqToHom (Functor.congr_obj H b).symm).op) c) =
      SSet.mapπ₀ (Z.map (eqToHom (Functor.congr_obj H a).symm).op)
        (SSet.mapπ₀ (Z.map (F.map f).op) c) := by
  subst H
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, SSet.mapπ₀_id_apply]

variable (Q : ClosedComponents Z)

/-- Membership does not change along an equality of indices. -/
theorem mem_carrier_eqToHom_iff {K K' : MultiSimplex N} (h : K = K')
    (c : SSet.π₀ (Z.obj (op K'))) :
    SSet.mapπ₀ (Z.map (eqToHom h).op) c ∈ Q.carrier K ↔ c ∈ Q.carrier K' := by
  subst h
  rw [eqToHom_refl, op_id, Z.map_id, SSet.mapπ₀_id_apply]

/-- The chosen components are the image of those of the space they form. -/
theorem range_mapπ₀_ι (K : (MultiSimplex N)ᵒᵖ) :
    Set.range (SSet.mapπ₀ (Q.ι.app K)) = Q.carrier K.unop :=
  Set.ext fun _ => ⟨fun ⟨d, hd⟩ => hd ▸ mapπ₀_ι_mem Q d, fun h => exists_mapπ₀_ι_eq Q h⟩

/-- A point lies in the space of chosen components exactly when its component is chosen. -/
theorem mem_range_ι_iff {K : (MultiSimplex N)ᵒᵖ} {x : (Z.obj K) _⦋0⦌} :
    x ∈ Set.range ((Q.ι.app K).app (op ⦋0⦌)) ↔ SSet.π₀.mk x ∈ Q.carrier K.unop := by
  rw [← π₀_mk_mem_range_iff (i := Q.ι.app K) (isComponentInclusion_componentsSubcomplex_ι _),
    range_mapπ₀_ι]

/-- An edge of a triangle and the other one determine membership in every direction. -/
theorem mem_of_halves (hQ : Q.IsSegalClosed) {i : Fin N} {K : MultiSimplex N}
    {F : SimplexCategory ⥤ MultiSimplex N} (H : F = directionFunctor i K)
    (c : SSet.π₀ (Z.obj (op (F.obj ⦋2⦌))))
    (h₂ : SSet.mapπ₀ (Z.map (F.map (SimplexCategory.δ (2 : Fin 3))).op) c ∈ Q.carrier _)
    (h₀ : SSet.mapπ₀ (Z.map (F.map (SimplexCategory.δ (0 : Fin 3))).op) c ∈ Q.carrier _) :
    c ∈ Q.carrier (F.obj ⦋2⦌) := by
  subst H
  refine hQ i K 1 1 c ?_ ?_
  · rw [show Canon.SimplicialSpace.frontIncl 1 1 = SimplexCategory.δ (2 : Fin 3) by
      ext x; fin_cases x <;> rfl]
    exact h₂
  · rw [show Canon.SimplicialSpace.backIncl 1 1 = SimplexCategory.δ (0 : Fin 3) by
      ext x; fin_cases x <;> rfl]
    exact h₀

/-- A simplex is chosen when its edges between consecutive vertices are. -/
theorem mem_of_steps (hQ : Q.IsSegalClosed) {i : Fin N} {K : MultiSimplex N}
    {F : SimplexCategory ⥤ MultiSimplex N} (H : F = directionFunctor i K) :
    ∀ (m : ℕ) (c : SSet.π₀ (Z.obj (op (F.obj ⦋m + 1⦌)))),
      (∀ j : Fin (m + 1), SSet.mapπ₀ (Z.map (F.map (SimplexCategory.mkOfSucc j)).op) c ∈
        Q.carrier _) → c ∈ Q.carrier (F.obj ⦋m + 1⦌) := by
  subst H
  intro m
  induction m with
  | zero =>
    intro c h
    have h₀ := h 0
    rwa [show SimplexCategory.mkOfSucc (0 : Fin 1) = 𝟙 _ by ext x; fin_cases x <;> rfl,
      CategoryTheory.Functor.map_id, op_id, Z.map_id, SSet.mapπ₀_id_apply] at h₀
  | succ m ih =>
    intro c h
    refine hQ i K (m + 1) 1 c (ih _ fun j => ?_) ?_
    · rw [← SSet.mapπ₀_comp_apply, ← Z.map_comp, ← op_comp, ← Functor.map_comp,
        show SimplexCategory.mkOfSucc j ≫ Canon.SimplicialSpace.frontIncl (m + 1) 1 =
          SimplexCategory.mkOfSucc j.castSucc by ext x; fin_cases x <;> rfl]
      exact h j.castSucc
    · rw [show Canon.SimplicialSpace.backIncl (m + 1) 1 = SimplexCategory.mkOfSucc (Fin.last _) by
        ext x; fin_cases x <;> rfl]
      exact h (Fin.last _)

/-- The maps of cells of the inclusion of chosen components are component inclusions. -/
theorem isComponentInclusion_cellsMap_ι (a b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion (((cellsMap k Q.ι).app a).app b) :=
  isComponentInclusion_componentsSubcomplex_ι _

variable (hQ : Q.IsSegalClosed) (hN : IsNFoldSegal Z) (hk₀ : 0 < k) (hk : k < N)
  (hc : SatisfiesCSS Z ⟨k, hk⟩)
include hQ hN hk₀ hk hc

/-- An adjunction of cells with both adjoints chosen is chosen. -/
theorem mem_of_unitCounitCellOf {ω : levelPoint (Z.cells k) 4}
    {η ε : HoArrow ((Z.cells k) _⦋1⦌)} (h : UnitCounitCellOf (Z.cells k) ω η ε)
    (h₁ : SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) ∈
      Q.carrier ((cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌)))
    (h₂ : SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) ∈
      Q.carrier ((cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌))) :
    SSet.π₀.mk ω ∈ Q.carrier ((cellIndexFunctor k N).obj (⦋4⦌, ⦋0⦌)) := by
  have hT := π₀_triangleOf_eq (hN.1.isSegalSpace_cells_row hk)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hk hc _)
    ((unitCounitCell_iff_exists_unitCounitCellOf ω).2 ⟨η, ε, h⟩)
  have e₀ := π₀_mk_app_eq (((Z.cells k).δ (2 : Fin 3)).app (op ⦋0⦌)) hT
  have e₃ := π₀_mk_app_eq (((Z.cells k).δ (0 : Fin 3)).app (op ⦋0⦌)) hT
  rw [δ_two_triangleOf, δ_two_triangleOf] at e₀
  rw [δ_zero_triangleOf ω (by decide) (by decide), δ_zero_triangleOf ω (by decide) (by decide)]
    at e₃
  refine mem_of_steps Q hQ (i := ⟨k - 1, by omega⟩) (K := (cellIndexFunctor k N).obj (⦋0⦌, ⦋0⦌))
    (F := Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor k N)
    (sectL_comp_cellIndexFunctor hk₀ hk ⦋0⦌) 3 (SSet.π₀.mk ω) fun j => ?_
  have step : ∀ j : Fin 4, SimplexCategory.mkOfSucc j =
      SimplexCategory.mkOfLe (n := 4) j.castSucc (j.castSucc ⊔ j.succ) le_sup_left := by decide
  have edge : ∀ j : Fin 4, SSet.mapπ₀ (Z.map ((Prod.sectL SimplexCategory ⦋0⦌ ⋙
      cellIndexFunctor k N).map (SimplexCategory.mkOfSucc j)).op) (SSet.π₀.mk ω) =
      SSet.π₀.mk (edgeOf (Z.cells k) ω j.castSucc j.succ) := fun j => by
    rw [step]
    exact SSet.mapπ₀_mk _ _
  rw [edge]
  fin_cases j
  · exact e₀.symm ▸ h₂
  · exact h₁
  · exact h₂
  · exact e₃ ▸ h₁

/-- An adjunction of cells with adjoints, unit and counit chosen is one in the space of chosen
components. -/
theorem exists_isAdjunctionCell_space (hZ : ∀ K, SSet.KanComplex (Z.obj K))
    {ω : levelPoint (Z.cells k) 4} {η ε : HoArrow ((Z.cells k) _⦋1⦌)}
    (h : UnitCounitCellOf (Z.cells k) ω η ε)
    (h₁ : SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) ∈
      Q.carrier ((cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌)))
    (h₂ : SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) ∈
      Q.carrier ((cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌)))
    (hη : η.edgeClass ∈ Q.carrier ((cellIndexFunctor k N).obj (⦋1⦌, ⦋1⦌)))
    (hε : ε.edgeClass ∈ Q.carrier ((cellIndexFunctor k N).obj (⦋1⦌, ⦋1⦌))) :
    ∃ ω' : levelPoint (NUpleSimplicialSpace.cells k Q.space) 4,
      AdmitsAdjoints.IsAdjunctionCell (NUpleSimplicialSpace.cells k Q.space) ω' ∧
      mapPoint (cellsMap k Q.ι) ω' = ω := by
  obtain ⟨ω', rfl⟩ := (mem_range_ι_iff Q (x := ω)).2
    (mem_of_unitCounitCellOf Q hQ hN hk₀ hk hc h h₁ h₂)
  refine ⟨ω', isAdjunctionCell_of_edgeClass_mem (fun a b => isComponentInclusion_cellsMap_ι Q a b)
    (fun a b => hZ _) (fun a t h₂ h₀ => ?_) (fun t h₂ h₀ => ?_)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hk hc _) h
    ?_ ?_, rfl⟩
  · refine (mem_range_ι_iff Q).2 (mem_of_halves Q hQ
      (F := Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor k N)
      (sectR_comp_cellIndexFunctor hk a.unop) (SSet.π₀.mk t) ?_ ?_)
    · exact (congrArg (· ∈ Q.carrier _) (SSet.mapπ₀_mk _ _)).mpr ((mem_range_ι_iff Q).1 h₂)
    · exact (congrArg (· ∈ Q.carrier _) (SSet.mapπ₀_mk _ _)).mpr ((mem_range_ι_iff Q).1 h₀)
  · refine (mem_range_ι_iff Q).2 (mem_of_halves Q hQ
      (F := Prod.sectL SimplexCategory ⦋1⦌ ⋙ cellIndexFunctor k N)
      (sectL_comp_cellIndexFunctor hk₀ hk ⦋1⦌) (SSet.π₀.mk t) ?_ ?_)
    · exact (congrArg (· ∈ Q.carrier _) (SSet.mapπ₀_mk _ _)).mpr ((mem_range_ι_iff Q).1 h₂)
    · exact (congrArg (· ∈ Q.carrier _) (SSet.mapπ₀_mk _ _)).mpr ((mem_range_ι_iff Q).1 h₀)
  · exact exists_mapπ₀_ι_eq Q hη
  · exact exists_mapπ₀_ι_eq Q hε

end CobordismLurie.DualizablePart

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillings.Lifts
import Canon.Lemmas.HigherCat.IntervalVertices

/-!
# States under moving surfaces

If a surface moves, with both ends fixed, a state below it moves along, with the states on both ends
fixed.

## Main result

* `AdditionalLemmas.CircleCore.exists_isotopy`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

section Edges

variable {X Y : NUpleSimplicialSpace.{u} n}

/-- The constant diagram of an interval. -/
abbrev constInterval (n : ℕ) : NUpleSimplicialSpace.{u} n := (Functor.const _).obj Δ[1]

/-- The constant diagram of a point. -/
abbrev constPoint (n : ℕ) : NUpleSimplicialSpace.{u} n := (Functor.const _).obj Δ[0]

/-- An edge of objects, as a map. -/
def edgeHom (e : (X.obj (op (zeroIndex n))) _⦋1⦌) : constInterval n ⟶ X where
  app K := SSet.yonedaEquiv.symm e ≫ X.map (toZero K.unop).op
  naturality K K' φ := by
    have h : (toZero K.unop).op ≫ φ = (toZero K'.unop).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    rw [← h, X.map_comp, Category.assoc]
    exact Category.id_comp _

theorem edgeHom_comp (e : (X.obj (op (zeroIndex n))) _⦋1⦌) (p : X ⟶ Y) :
    edgeHom e ≫ p = edgeHom ((p.app _).app _ e) := by
  ext K : 2
  exact (Category.assoc _ _ _).trans ((congrArg (SSet.yonedaEquiv.symm e ≫ ·)
    (p.naturality (toZero K.unop).op)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ _))))

/-- The edge is recovered from the map. -/
theorem yonedaEquiv_edgeHom (e : (X.obj (op (zeroIndex n))) _⦋1⦌) :
    SSet.yonedaEquiv ((edgeHom e).app (op (zeroIndex n))) = e := by
  have h : toZero (zeroIndex n) = 𝟙 _ := hom_zeroIndex_ext _ _
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ X.map (toZero (zeroIndex n)).op) = e
  rw [h, op_id, X.map_id, Category.comp_id, Equiv.apply_symm_apply]

/-- The edge of a constant map is degenerate. -/
theorem yonedaEquiv_constHom_mem (x : X.Obj) :
    SSet.yonedaEquiv ((constHom x (constInterval n)).app (op (zeroIndex n))) ∈
      SSet.degenerate _ 1 :=
  ⟨0, Nat.one_pos, SimplexCategory.const _ _ 0, _, rfl⟩

/-- The ends of the interval. -/
def intervalEnd (i : Fin 2) : constPoint.{u} n ⟶ constInterval n :=
  (Functor.const _).map (SSet.stdSimplex.δ i)

theorem intervalEnd_comp_edgeHom (i : Fin 2) (e : (X.obj (op (zeroIndex n))) _⦋1⦌) :
    intervalEnd i ≫ edgeHom e = constHom ((X.obj _).δ i e) (constPoint n) := by
  ext K : 2
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (SSet.const_comp _ _))
  refine SSet.yonedaEquiv.injective ((SSet.stdSimplex.yonedaEquiv_δ_comp _ i).trans ?_)
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

/-- A degenerate edge is constant. -/
theorem edgeHom_eq_constHom {e : (X.obj (op (zeroIndex n))) _⦋1⦌} (he : e ∈ SSet.degenerate _ 1) :
    edgeHom e = constHom ((X.obj _).δ 1 e) (constInterval n) := by
  obtain ⟨m, hm, f, y, rfl⟩ := he
  obtain rfl : m = 0 := by lia
  have h₁ : (X.obj (op (zeroIndex n))).δ 1 ((X.obj _).map f.op y) = y := by
    have h : SimplexCategory.δ (1 : Fin 2) ≫ f = 𝟙 _ := Subsingleton.elim _ _
    refine (Functor.map_comp_apply (X.obj (op (zeroIndex n))) f.op
      (SimplexCategory.δ (1 : Fin 2)).op y).symm.trans ?_
    rw [← op_comp, h, op_id, Functor.map_id_apply]
  have h₂ : SSet.yonedaEquiv.symm ((X.obj (op (zeroIndex n))).map f.op y) = SSet.const y :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (congrArg
      (fun g => (X.obj (op (zeroIndex n))).map (Quiver.Hom.op g) y) (Subsingleton.elim f _)))
  rw [h₁]
  ext K : 2
  exact (congrArg (· ≫ _) h₂).trans (SSet.const_comp _ _)

end Edges

section Isotopy

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

/-- An edge of cells of the unit is constant. -/
theorem edgeHom_eq_unit {j} {e : (((grids R).obj j).obj (op (zeroIndex n))) _⦋1⦌}
    (he : e ∈ (unitCells R j _).obj _) : edgeHom e = constHom (unitObj h₀ j) (constInterval n) := by
  refine (eq_constHom_unitObj_iff h₀ _).2 fun K l w => ?_
  refine unitCells_le R j (toZero K.unop).op l ?_
  have h := SSet.yonedaEquiv_symm_comp (X := ((unitCells R j (op (zeroIndex n))) : SSet.{u}))
    (n := ⦋1⦌) ⟨e, he⟩ (SSet.Subcomplex.ι _)
  exact Set.mem_of_eq_of_mem (congrArg (fun t => t.app l w) h).symm (Subtype.prop _)

theorem yonedaEquiv_constHom_unitObj_mem (j) :
    SSet.yonedaEquiv ((constHom (unitObj h₀ j) (constInterval n)).app (op (zeroIndex n))) ∈
      (unitCells R j _).obj _ :=
  (eq_constHom_unitObj_iff h₀ (constHom (unitObj h₀ j) (constInterval n))).1 rfl _ _
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))

include h₀ in
/-- **A state moves along with the surface above it**, with the states at both ends fixed. -/
theorem exists_isotopy (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) {m : SegalGamma}
    {s s' : ((grids R).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj} (σ : SSet.Edge s s')
    (hσ : ∀ i : Fin 2, ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ i)).app _).app _ σ.edge ∈
      SSet.degenerate _ 1)
    (hσ' : ∀ i : Fin 2, ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _
      σ.edge ∈ (unitCells R _ _).obj _) (T : (Fillings s).Obj) :
    ∃ (T' : (Fillings s').Obj) (t : SSet.Edge T.1 T'.1),
      ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3))).app _).app _ t.edge = σ.edge ∧
      ∀ i : Fin 2, ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ i.succ)).app _).app _ t.edge ∈
          SSet.degenerate _ 1 ∧
        ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ t.edge ∈
          (unitCells R _ _).obj _ := by
  let c (j : Fin 3) : ((grids R).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj :=
    objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ j)) T.1
  have hT : HasUnitSides h₀ T.1 := fun i =>
    (congrArg (fun t => objMap t T) (fillingsι_side h₀ s i)).trans (objMap_constHom _ T)
  have hc : c 0 = s :=
    (congrArg (fun t => objMap t T) (fillingsι_face s)).trans (objMap_constHom s T)
  let x : Fin 3 → (constInterval n ⟶ (grids R).obj (m, op ⦋1⦌, op ⦋1⦌)) :=
    ![edgeHom σ.edge, constHom (c 1) _, constHom (c 2) _]
  -- the ends of the surface are fixed
  have hx (j : Fin 3) (i : Fin 2) : x j ≫ gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i) =
      constHom (objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)) (c j)) _ := by
    fin_cases j
    · refine (edgeHom_comp _ _).trans ((edgeHom_eq_constHom (hσ i)).trans
        (congrArg (constHom · _) ?_))
      refine (NatTrans.naturality_apply ((gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)).app _)
        (SimplexCategory.δ (1 : Fin 2)).op σ.edge).symm.trans ?_
      exact congrArg (((gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)).app _).app _)
        (σ.src_eq.trans hc.symm)
    · exact constHom_comp _ _
    · exact constHom_comp _ _
  have key (j : Fin 3) (i : Fin 2) {d : SimplexCategoryᵒᵖ} (g : op ⦋0⦌ ⟶ d) :
      x j ≫ (grids R).map (𝟙 m ×ₘ 𝟙 _ ×ₘ ((SimplexCategory.δ i).op ≫ g)) =
        constHom (objMap ((grids R).map
          (𝟙 m ×ₘ 𝟙 _ ×ₘ ((SimplexCategory.δ j).op ≫ (SimplexCategory.δ i).op ≫ g))) T.1) _ := by
    have e {i j k : SimplexCategoryᵒᵖ} (p : i ⟶ j) (q : j ⟶ k) :
        (grids R).map (𝟙 m ×ₘ 𝟙 (op ⦋1⦌) ×ₘ (p ≫ q)) =
          (grids R).map (𝟙 m ×ₘ 𝟙 (op ⦋1⦌) ×ₘ p) ≫ (grids R).map (𝟙 m ×ₘ 𝟙 (op ⦋1⦌) ×ₘ q) := by
      rw [← Functor.map_comp]
      exact congrArg (grids R).map (Prod.ext (Category.id_comp _).symm
        (Prod.ext (Category.id_comp _).symm rfl))
    rw [e, e, e, ← Category.assoc]
    exact (congrArg (· ≫ _) (hx j i)).trans (constHom_comp _ _)
  let b : constInterval n ⟶ faces (grids R) (secondFaces (fun j : Fin 3 => j)
      fun i : Fin 2 => 𝟙 m ×ₘ vertices 1 i) :=
    secondFaces.lift x (fun i => constHom (unitObj h₀ _) _) (fun {j j' d} t t' h => by
      obtain hj | rfl | hj := lt_trichotomy j j'
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hj.trans_le (Fin.le_last _)))
        obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt ((Fin.zero_le _).trans_lt hj))
        obtain ⟨g, rfl, rfl⟩ := exists_comp_eq_of_le (Fin.castSucc_lt_succ_iff.1 hj) h.symm
        rw [key, key, ← h]
      · rw [(cancel_epi _).1 h]
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hj.trans_le (Fin.le_last _)))
        obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt ((Fin.zero_le _).trans_lt hj))
        obtain ⟨g, rfl, rfl⟩ := exists_comp_eq_of_le (Fin.castSucc_lt_succ_iff.1 hj) h
        rw [key, key, ← h]) (fun j k => by
      refine Eq.trans ?_ ((constHom_comp _ _).trans
        (congrArg (constHom · _) (objMap_unitObj h₀ _))).symm
      have h (j : Fin 3) := (constHom_comp (W := constInterval n) (c j) _).trans
        (congrArg (constHom · _) (hT.map h₀ (𝟙 m) (SimplexCategory.δ j) k))
      fin_cases j
      · exact (edgeHom_comp _ _).trans (edgeHom_eq_unit h₀ (hσ' k))
      · exact h 1
      · exact h 2) fun {k k' d} t t' h =>
      ((constHom_comp _ _).trans (congrArg (constHom · _) (objMap_unitObj h₀ _))).trans
        ((constHom_comp _ _).trans (congrArg (constHom · _) (objMap_unitObj h₀ _))).symm
  have hi (K : (Fin n → SimplexCategory)ᵒᵖ) :
      HigherCat.IsWeakEquivalence ((intervalEnd.{u} (n := n) 1).app K) :=
    .of_comp_right isWeakEquivalence_stdSimplex_one_from ((congrArg HigherCat.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp (isWeakEquivalence_id _))
  have : Mono (intervalEnd.{u} (n := n) 1) :=
    have (K : (Fin n → SimplexCategory)ᵒᵖ) : Mono ((intervalEnd.{u} (n := n) 1).app K) :=
      inferInstanceAs (Mono (SSet.stdSimplex.δ 1))
    NatTrans.mono_of_mono_app _
  have := hasLiftingProperty_toFaces (s := secondFaces (fun j : Fin 3 => j)
    fun i : Fin 2 => 𝟙 m ×ₘ vertices 1 i) (isInjectivelyFibrant_grids hR) (intervalEnd 1) hi
  have sq : CommSq (constHom T.1 _) (intervalEnd 1) (toFaces (grids R) _) b := ⟨faces.hom_ext (by
    rintro (j | k)
    · refine (Category.assoc _ _ _).trans ((constHom_comp _ _).trans ?_)
      fin_cases j
      · exact (congrArg (constHom · _) (hc.trans σ.src_eq.symm)).trans
          (intervalEnd_comp_edgeHom 1 σ.edge).symm
      · exact (comp_constHom (intervalEnd 1) _).symm
      · exact (comp_constHom (intervalEnd 1) _).symm
    · exact (Category.assoc _ _ _).trans ((constHom_comp _ _).trans
        ((congrArg (constHom · _) (hT k)).trans (comp_constHom (intervalEnd 1) _).symm)))⟩
  obtain ⟨⟨l, hl, hl'⟩⟩ := (inferInstance : sq.HasLift).exists_lift
  have hl' (j) := congrArg (· ≫ faces.proj (grids R) _ j) hl'
  let T' : constPoint n ⟶ Fillings s' := fillingsLift h₀ (intervalEnd 0 ≫ l)
    ((Category.assoc _ _ _).trans ((congrArg (intervalEnd 0 ≫ ·) (hl' (.inl 0))).trans
      ((intervalEnd_comp_edgeHom 0 σ.edge).trans (congrArg (constHom · _) σ.tgt_eq))))
    (by
      have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ 1 := by decide
      have h' : gridsMap (R := R) (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
          gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ 1) ≫
            gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
        rw [← Functor.map_comp]
        exact congrArg (grids R).map (Prod.ext (Category.id_comp _).symm
          (Prod.ext (Category.id_comp _).symm (congrArg Quiver.Hom.op h)))
      have e : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (c 1) =
          unitObj h₀ _ := (congrArg (fun t => objMap t T.1) h').symm.trans
        ((congrArg (fun t => objMap t T) (fillingsι_row h₀ s)).trans (objMap_constHom _ T))
      refine (congrArg ((intervalEnd 0 ≫ l) ≫ ·) h').trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (intervalEnd 0 ≫ ·) ?_).trans
        (comp_constHom _ _))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hl' (.inl 1))).trans
        ((constHom_comp _ _).trans (congrArg (constHom · _) e))))
    (fun k => (Category.assoc _ _ _).trans ((congrArg (intervalEnd 0 ≫ ·) (hl' (.inr k))).trans
      (comp_constHom _ _)))
  have hδ (i : Fin 2) : (((grids R).obj (m, op ⦋1⦌, op ⦋2⦌)).obj _).δ i
      (SSet.yonedaEquiv (l.app (op (zeroIndex n)))) =
        SSet.yonedaEquiv ((intervalEnd i ≫ l).app (op (zeroIndex n))) :=
    (SSet.stdSimplex.yonedaEquiv_δ_comp _ i).symm
  refine ⟨SSet.yonedaEquiv (T'.app (op (zeroIndex n))),
    SSet.Edge.mk (SSet.yonedaEquiv (l.app (op (zeroIndex n)))) ?_ (hδ 0), ?_, fun i => ⟨?_, ?_⟩⟩
  · refine (hδ 1).trans ((congrArg (fun t => SSet.yonedaEquiv (t.app (op (zeroIndex n)))) hl).trans
      ((SSet.yonedaEquiv_const _).trans ?_))
    have h : toZero (zeroIndex n) = 𝟙 _ := hom_zeroIndex_ext _ _
    have h' := congrArg (fun t => (((grids R).obj (m, op ⦋1⦌, op ⦋2⦌)).map t.op).app (op ⦋0⦌) T.1) h
    rw [op_id, CategoryTheory.Functor.map_id] at h'
    exact h'
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg (fun t =>
      SSet.yonedaEquiv (t.app (op (zeroIndex n)))) (hl' (.inl 0))).trans
        (yonedaEquiv_edgeHom σ.edge))
  · refine Set.mem_of_eq_of_mem ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg (fun t =>
      SSet.yonedaEquiv (t.app (op (zeroIndex n)))) (hl' (.inl i.succ)))) ?_
    fin_cases i
    · exact yonedaEquiv_constHom_mem _
    · exact yonedaEquiv_constHom_mem _
  · exact Set.mem_of_eq_of_mem ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg (fun t =>
      SSet.yonedaEquiv (t.app (op (zeroIndex n)))) (hl' (.inr i))))
        (yonedaEquiv_constHom_unitObj_mem h₀ _)

end Isotopy

end AdditionalLemmas.CircleCore

end

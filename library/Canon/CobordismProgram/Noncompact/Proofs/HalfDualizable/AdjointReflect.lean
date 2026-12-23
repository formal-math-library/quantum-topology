import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.AdjointCells
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.PairingTransfer

/-!
# Adjoint morphisms in a part on objects

An inclusion of path components containing every point whose vertices it contains reflects
adjoint morphisms: an adjunction cell on an edge of the part has all its vertices in the part.

## Main results

* `CobordismProgram.Noncompact.AdjHom.of_map_componentInclusion`
* `CobordismProgram.Noncompact.adjHom_of_map_dualizableObjects`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismProgram.Noncompact

/-- A face of a simplex is the composite face. -/
theorem levelMap_levelMap_eq {Z : SimplicialObject (SimplicialObject SSet.{0})} {k m n : ℕ}
    (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋n⦌) {w : ⦋k⦌ ⟶ ⦋n⦌} (h : u ≫ v = w) (x : levelPoint Z n) :
    levelMap u (levelMap v x) = levelMap w x := by
  subst h
  simp only [levelMap]
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, ← op_comp]

section Cells

variable {X Y : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ Y)

/-- An adjunction cell has all its vertices in an inclusion of components as soon as those of its
middle edge are. -/
theorem vertex_mem_range_of_isAdjunctionCell (HY : HasCompleteCells Y)
    (hφ : ∀ K, IsComponentInclusion (φ.app K)) {ω : levelPoint (Y.cells 1) 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell (Y.cells 1) ω) {f : levelPoint (X.cells 1) 1}
    (he : SSet.π₀.mk (edgeOf (Y.cells 1) ω 1 2) = SSet.π₀.mk (mapPoint (cellsMap 1 φ) f))
    (w : Fin 5) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ w) ω ∈ Set.range (mapPoint (cellsMap 1 φ)) := by
  have face : ∀ {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) {y : levelPoint (Y.cells 1) n},
      y ∈ Set.range (mapPoint (cellsMap 1 φ)) →
        levelMap θ y ∈ Set.range (mapPoint (cellsMap 1 φ)) := by
    rintro k n θ _ ⟨x, rfl⟩
    exact ⟨levelMap θ x, congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((cellsMap 1 φ).naturality θ.op)⟩
  have h₁₂ : edgeOf (Y.cells 1) ω 1 2 ∈ Set.range (mapPoint (cellsMap 1 φ)) :=
    ((hφ _).mem_range_of_π₀_eq he).2 ⟨f, rfl⟩
  have ends : ∀ (c : Fin 2) (a : Fin 5),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ c ≫
          SimplexCategory.mkOfLe (1 : Fin 5) ((1 : Fin 5) ⊔ 2) le_sup_left =
        SimplexCategory.const ⦋0⦌ ⦋4⦌ a →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ a) ω ∈ Set.range (mapPoint (cellsMap 1 φ)) :=
    fun c a ha ↦ (congrArg (fun t ↦ t ∈ Set.range (mapPoint (cellsMap 1 φ)))
      (levelMap_levelMap_eq _ _ ha ω)).mp (face (SimplexCategory.const ⦋0⦌ ⦋1⦌ c) h₁₂)
  have h₁ := ends 0 1 (SimplexCategory.const_comp _ _ _)
  have h₂ := ends 1 2 (SimplexCategory.const_comp _ _ _)
  -- the outer triangles lie in one component
  have hT := π₀_triangleOf_eq HY.segalRow (HY.row _) hω
  have move : ∀ (v : Fin 3) (a b : Fin 5),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫
          SimplexCategory.mkOfLeComp (0 : Fin 5) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left =
        SimplexCategory.const ⦋0⦌ ⦋4⦌ a →
      SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫
          SimplexCategory.mkOfLeComp (2 : Fin 5) (2 ⊔ 3) (2 ⊔ 3 ⊔ 4) le_sup_left le_sup_left =
        SimplexCategory.const ⦋0⦌ ⦋4⦌ b →
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ a) ω ∈ Set.range (mapPoint (cellsMap 1 φ)) ↔
        levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ b) ω ∈ Set.range (mapPoint (cellsMap 1 φ))) := by
    intro v a b ha hb
    refine (hφ _).mem_range_of_π₀_eq ?_
    have h := π₀_mk_app_eq (((Y.cells 1).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op).app (op ⦋0⦌)) hT
    exact ((congrArg SSet.π₀.mk (levelMap_levelMap_eq _ _ ha ω)).symm.trans h).trans
      (congrArg SSet.π₀.mk (levelMap_levelMap_eq _ _ hb ω))
  fin_cases w
  · exact (move 0 0 2 (by decide) (by decide)).2 h₂
  · exact h₁
  · exact h₂
  · exact (move 1 1 3 (by decide) (by decide)).1 h₁
  · exact (move 2 2 4 (by decide) (by decide)).1 h₂

/-- **Adjoint morphisms are reflected** by inclusions of components containing every point whose
vertices they contain. -/
theorem AdjHom.of_map_componentInclusion {HX : HasCompleteCells X} {HY : HasCompleteCells Y}
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (hφ : ∀ K, IsComponentInclusion (φ.app K))
    (hmem : ∀ K z, (∀ v : zeroIndex 2 ⟶ K.unop,
        (Y.map v.op).app (op ⦋0⦌) z ∈ Set.range ((φ.app (op (zeroIndex 2))).app (op ⦋0⦌))) →
      z ∈ Set.range ((φ.app K).app (op ⦋0⦌)))
    [(hoCat.map ((truncation 1 1).map φ)).Faithful]
    {A B : hoCat ((truncation 1 1).obj X)} {f : A ⟶ B} {g : B ⟶ A}
    (h : AdjHom HY ((hoCat.map ((truncation 1 1).map φ)).map f)
      ((hoCat.map ((truncation 1 1).map φ)).map g)) : AdjHom HX f g := by
  obtain ⟨F, hF⟩ := exists_reads HX f (a := ⟨cellPoint A.as⟩) (b := ⟨cellPoint B.as⟩) rfl rfl
  obtain ⟨ω, hω, he⟩ := (exists_adjHom_iff (hF.map φ HY)).1 ⟨_, h⟩
  have e : mapPoint (pinnedι (Y.cells 1)) ((cellsMarkMap φ HX HY).arr F).edge =
      mapPoint (cellsMap 1 φ) (mapPoint (pinnedι (X.cells 1)) F.edge) :=
    congrArg (fun t ↦ ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) F.edge)
      (pinnedMap_comp_pinnedι (cellsMap 1 φ))
  rw [e] at he
  -- points with their vertices in the first direction in the image are in it
  have cover : ∀ (a : SimplexCategory) (l : ℕ) (z : (((Y.cells 1).obj (op a)) _⦋l⦌) _⦋0⦌),
      (∀ v : zeroIndex 2 ⟶ (cellIndexFunctor 1 2).obj (a, ⦋l⦌),
        (Y.map v.op).app (op ⦋0⦌) z ∈ Set.range ((φ.app (op (zeroIndex 2))).app (op ⦋0⦌))) →
      z ∈ Set.range ((((cellsMap 1 φ).app (op a)).app (op ⦋l⦌)).app (op ⦋0⦌)) :=
    fun a l z hz ↦ hmem (op ((cellIndexFunctor 1 2).obj (a, ⦋l⦌))) z hz
  obtain ⟨ω₀, hω₀⟩ : ω ∈ Set.range (mapPoint (cellsMap 1 φ)) := by
    refine cover _ _ ω fun v ↦ ?_
    let w : Fin 5 := (v 0).toOrderHom 0
    obtain ⟨x, hx⟩ := vertex_mem_range_of_isAdjunctionCell φ HY hφ hω he w
    let ξ : zeroIndex 2 ⟶ (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) := fun i ↦ match i with
      | ⟨0, _⟩ => 𝟙 ⦋0⦌
      | ⟨1, _⟩ => 𝟙 ⦋0⦌
    have hv : v = ξ ≫ (cellIndexFunctor 1 2).map
        ((SimplexCategory.const ⦋0⦌ ⦋4⦌ w, 𝟙 ⦋0⦌) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋4⦌, ⦋0⦌)) := by
      refine funext fun i ↦ ?_
      match i with
      | ⟨0, _⟩ => exact (SimplexCategory.eq_const_of_zero _).trans (Category.id_comp _).symm
      | ⟨1, _⟩ => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
    rw [hv, op_comp, CategoryTheory.Functor.map_comp]
    refine ⟨(X.map ξ.op).app (op ⦋0⦌) x, ?_⟩
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) x) (φ.naturality ξ.op)).trans ?_
    exact congrArg ((Y.map ξ.op).app (op ⦋0⦌)) hx
  subst hω₀
  have cover' : ∀ a : SimplexCategoryᵒᵖ, ContainsArrows ((cellsMap 1 φ).app a) ∧
      ContainsTriangles ((cellsMap 1 φ).app a) := by
    intro a
    have harr : ∀ (l : ℕ) (z : (((Y.cells 1).obj a) _⦋l⦌) _⦋0⦌),
        (∀ r : Fin (l + 1),
          (((Y.cells 1).obj a).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ r).op).app (op ⦋0⦌) z ∈
            Set.range ((((cellsMap 1 φ).app a).app (op ⦋0⦌)).app (op ⦋0⦌))) →
        z ∈ Set.range ((((cellsMap 1 φ).app a).app (op ⦋l⦌)).app (op ⦋0⦌)) := by
      intro l z hz
      refine cover a.unop l z fun v ↦ ?_
      let r : Fin (l + 1) := (v 1).toOrderHom 0
      obtain ⟨x, hx⟩ := hz r
      let ξ : zeroIndex 2 ⟶ (cellIndexFunctor 1 2).obj (a.unop, ⦋0⦌) := fun i ↦ match i with
        | ⟨0, _⟩ => v 0
        | ⟨1, _⟩ => 𝟙 ⦋0⦌
      have hv : v = ξ ≫ (cellIndexFunctor 1 2).map
          ((𝟙 a.unop, SimplexCategory.const ⦋0⦌ ⦋l⦌ r) :
            ((a.unop, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (a.unop, ⦋l⦌)) := by
        refine funext fun i ↦ ?_
        match i with
        | ⟨0, _⟩ => exact (Category.comp_id _).symm
        | ⟨1, _⟩ => exact (SimplexCategory.eq_const_of_zero _).trans (Category.id_comp _).symm
      rw [hv, op_comp, CategoryTheory.Functor.map_comp]
      refine ⟨(X.map ξ.op).app (op ⦋0⦌) x, ?_⟩
      refine (congrArg (fun t ↦ t.app (op ⦋0⦌) x) (φ.naturality ξ.op)).trans ?_
      exact congrArg ((Y.map ξ.op).app (op ⦋0⦌)) hx
    refine ⟨fun e hs ht ↦ harr 1 e fun r ↦ ?_, fun z hz ↦ harr 2 z fun r ↦ ?_⟩
    · fin_cases r
      · exact hs
      · exact ht
    · have hr : ∀ v : Fin 3, ∃ (j : Fin 3) (c : Fin 2), j.succAbove c = v := by decide
      obtain ⟨j, c, hc⟩ := hr r
      obtain ⟨x, hx⟩ := hz j
      refine ⟨((((X.cells 1).obj a).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op)).app (op ⦋0⦌) x, ?_⟩
      rw [← NatTrans.comp_app_apply, ((cellsMap 1 φ).app a).naturality, NatTrans.comp_app_apply,
        hx, SimplicialObject.δ, ← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp,
        ← op_comp, SimplexCategory.const_comp]
      exact congrArg (fun q ↦ (((Y.cells 1).obj a).map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ q).op).app (op ⦋0⦌) z) hc
  have hω' : AdmitsAdjoints.IsAdjunctionCell (X.cells 1) ω₀ :=
    isAdjunctionCell_of_componentInclusion (fun _ _ ↦ hφ _) (fun _ _ ↦ hY _)
      (fun a ↦ (cover' a).1) (fun a ↦ (cover' a).2) hω
  have he' : SSet.π₀.mk (edgeOf (X.cells 1) ω₀ 1 2) =
      SSet.π₀.mk (mapPoint (pinnedι (X.cells 1)) F.edge) := by
    have : SSet.KanComplex (((Y.cells 1).obj (op ⦋1⦌)).obj (op ⦋0⦌)) := hY _
    refine injective_mapπ₀_of_componentInclusion
      (i := ((cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)) (hφ _) ?_
    rw [← π₀_mk_edgeOf_map, SSet.mapπ₀_mk]
    exact he
  obtain ⟨g', hg'⟩ := (exists_adjHom_iff hF).2 ⟨ω₀, hω', he'⟩
  rwa [(hoCat.map ((truncation 1 1).map φ)).map_injective (h.right_unique (hg'.map φ HY))]

end Cells

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {ι : D ⟶ C}
  (hC : IsSymmetricMonoidalComplete C) (hD : IsSymmetricMonoidalComplete D)
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      ∀ v : zeroIndex 2 ⟶ K.unop,
        ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m)

include hι in
/-- The part on the dualizable objects reflects adjoint morphisms. -/
theorem adjHom_of_map_dualizableObjects {A B : hoCat ((D ⋙ truncation 1 1).obj (1 : ℕ))}
    (f : A ⟶ B) (g : B ⟶ A)
    (h : AdjHom (hasCompleteCells hC (1 : ℕ))
      ((hoCat.map ((truncation 1 1).map (ι.app (1 : ℕ)))).map f)
      ((hoCat.map ((truncation 1 1).map (ι.app (1 : ℕ)))).map g)) :
    AdjHom (hasCompleteCells hD (1 : ℕ)) f g := by
  have := (full_and_faithful_hoCat_truncation hC hD hι (1 : ℕ)).2
  refine h.of_map_componentInclusion (ι.app (1 : ℕ)) (fun _ ↦ (hC.2 _).2.1 _)
    (fun K ↦ (hι _ K).1) fun K z hz ↦ ((hι _ K).2 z).2 fun v ↦ ?_
  have hv := ((hι _ (op (zeroIndex 2))).2 _).1 (hz v) (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id] at hv

end CobordismProgram.Noncompact

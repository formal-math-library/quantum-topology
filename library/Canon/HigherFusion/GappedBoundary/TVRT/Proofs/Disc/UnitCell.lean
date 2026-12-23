import Canon.Bridge.Proofs.HigherCat.Duals.StrictAdjoint
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# Strict adjunctions with a named unit

A strict adjunction whose unit cell is given is presented by a 4-simplex whose unit is the arrow
of that cell.

## Main definitions and results

* `FieldTheoryResults.TVRT.IsUnitCell`: a cell is the unit of a strict adjoint pair.
* `FieldTheoryResults.TVRT.IsUnitCell.map`: maps preserve unit cells.
* `FieldTheoryResults.TVRT.IsUnitCell.exists_unitCounitCellOf`: the adjunction cell with that unit.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Canon.MultiSimplicialSpace (Hom homι face degeneracy degenerate subsimplex horizontalFace
  identityCell identity IsPrism ComposesToIdentity mapCells mapHom sliceMap Object)
open HigherCat HigherCat.Bridge

noncomputable section

namespace FieldTheoryResults.TVRT

section Arrows

universe u

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- Six arrows presenting an adjunction present it with the faces of the third and fourth as unit
and counit. -/
theorem unitCounitCellOf_of_arrows (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (A B C D T T' : HoArrow (Y _⦋2⦌))
    (hAs : A.src = triangleOf Y ω 3 3 4) (hAt : A.tgt = triangleOf Y ω 1 3 4)
    (hBs : B.src = triangleOf Y ω 1 2 4) (hBt : B.tgt = triangleOf Y ω 1 2 2)
    (hCs : C.src = triangleOf Y ω 0 1 1) (hCt : C.tgt = triangleOf Y ω 0 1 3)
    (hDs : D.src = triangleOf Y ω 0 2 3) (hDt : D.tgt = triangleOf Y ω 2 2 3)
    (hTs : T.src = triangleOf Y ω 0 1 2) (hTt : T.tgt = triangleOf Y ω 2 3 4)
    (hT : HoArrow.IsComposite T T' (HoArrow.id T.src))
    (hT' : HoArrow.IsComposite T' T (HoArrow.id T.tgt))
    (hA : A.map (Y.δ 0) = HoArrow.id (edgeOf Y ω 3 4))
    (hB : B.map (Y.δ 2) = HoArrow.id (edgeOf Y ω 1 2))
    (hC : C.map (Y.δ 2) = HoArrow.id (edgeOf Y ω 0 1))
    (hD : D.map (Y.δ 0) = HoArrow.id (edgeOf Y ω 2 3))
    (hη : HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) (C.map (Y.δ 0))
      (A.map (Y.δ 2)))
    (hε : HoArrow.IsComposite (T'.map (Y.δ 1)) (D.map (Y.δ 2)) (B.map (Y.δ 0)))
    (hl : ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite (A.map (Y.δ 1)) (B.map (Y.δ 1)) z ∧
      HoArrow.IsComposite (T.map (Y.δ 0)) z (HoArrow.id (edgeOf Y ω 1 2)))
    (hr : ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite (C.map (Y.δ 1)) (D.map (Y.δ 1)) z ∧
      HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id (edgeOf Y ω 0 1))) :
    UnitCounitCellOf Y ω (C.map (Y.δ 0)) (D.map (Y.δ 2)) := by
  refine ⟨T, T', A.map (Y.δ 2), B.map (Y.δ 0), A.map (Y.δ 1), B.map (Y.δ 1), C.map (Y.δ 1),
    D.map (Y.δ 1), hTs, hTt, hT, hT', ?_, ?_, ?_, ?_, hη, hε,
    ⟨C, hCs, hCt, hC, rfl, rfl⟩, ⟨D, hDs, hDt, rfl, hD, rfl⟩, ⟨A, hAs, hAt, rfl, hA, rfl⟩,
    ⟨B, hBs, hBt, hB, rfl, rfl⟩, hl, hr⟩
  · rw [HoArrow.src_map, hCs, δ_zero_triangleOf ω (by decide) (by decide)]
  · rw [HoArrow.tgt_map, hCt, δ_zero_triangleOf ω (by decide) (by decide)]
  · rw [HoArrow.src_map, hDs, δ_two_triangleOf]
  · rw [HoArrow.tgt_map, hDt, δ_two_triangleOf]

end Arrows

variable {N : ℕ} {X X' : Canon.MultiSimplicialSpace.{0} (N + 2)}

/-- The cell `U` is the unit of a strict adjunction between `f` and `g`: the simplices, prisms
and composites of an adjoint pair are there, with `U` for the unit. -/
def IsUnitCell {x y : X.Object} (f : (Hom x y).Object) (g : (Hom y x).Object)
    (U : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋1⦌)) 1) : Prop :=
  ∃ (b : (Hom x x).Object) (a : (Hom y y).Object) (β α : X.Simplices 2)
    (V : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋1⦌)) 1),
    Canon.MultiSimplicialSpace.IsComposite f g b β ∧
    Canon.MultiSimplicialSpace.IsComposite g f a α ∧
    (∃ (T : X.Simplices 3) (W W' : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋2⦌)) 1),
      face 3 T = β ∧ face 0 T = α ∧
      IsPrism W U (identityCell f) (degeneracy 0 f.1) (face 1 T) ∧
      IsPrism W' (identityCell f) V (face 2 T) (degeneracy 1 f.1) ∧
      ComposesToIdentity f (horizontalFace 1 W) (horizontalFace 1 W')) ∧
    ∃ (T : X.Simplices 3) (W W' : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋2⦌)) 1),
      face 3 T = α ∧ face 0 T = β ∧
      IsPrism W (identityCell g) U (degeneracy 1 g.1) (face 2 T) ∧
      IsPrism W' V (identityCell g) (face 1 T) (degeneracy 0 g.1) ∧
      ComposesToIdentity g (horizontalFace 1 W) (horizontalFace 1 W')

open Canon.MultiSimplicialSpace in
/-- Maps preserve unit cells. -/
theorem IsUnitCell.map (R : X ⟶ X') {x y : X.Object} {f : (Hom x y).Object}
    {g : (Hom y x).Object} {U : Simplices (X.slice.obj (op ⦋1⦌)) 1} (h : IsUnitCell f g U) :
    IsUnitCell (Object.map (mapHom R x y) f) (Object.map (mapHom R y x) g) (mapCells R U) := by
  obtain ⟨b, a, β, α, V, hβ, hα, ⟨T, W₁, V₁, hT₃, hT₀, hW₁, hV₁, hf⟩,
    ⟨T', W₂, V₂, hT₃', hT₀', hW₂, hV₂, hg⟩⟩ := h
  have hdeg : ∀ {l : ℕ} (i : Fin (l + 1)) (σ : X.Simplices l),
      degeneracy i (Object.map (sliceMap R _) σ) = Object.map (sliceMap R _) (degeneracy i σ) :=
    fun i σ ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (R.naturality _) _) σ).symm
  refine ⟨_, _, Object.map (sliceMap R _) β, Object.map (sliceMap R _) α, mapCells R V,
    hβ.map R, hα.map R,
    ⟨Object.map (sliceMap R _) T, mapCells R W₁, mapCells R V₁,
      (face_map R 3 T).trans (congrArg _ hT₃), (face_map R 0 T).trans (congrArg _ hT₀), ?_, ?_,
      ?_⟩,
    Object.map (sliceMap R _) T', mapCells R W₂, mapCells R V₂,
      (face_map R 3 T').trans (congrArg _ hT₃'), (face_map R 0 T').trans (congrArg _ hT₀'), ?_, ?_,
      ?_⟩
  · rw [← identityCell_map, face_map]
    exact (hdeg 0 f.1).symm ▸ hW₁.map R
  · rw [← identityCell_map, face_map]
    exact (hdeg 1 f.1).symm ▸ hV₁.map R
  · rw [horizontalFace_map, horizontalFace_map]
    exact hf.map R
  · rw [← identityCell_map, face_map]
    exact (hdeg 1 g.1).symm ▸ hW₂.map R
  · rw [← identityCell_map, face_map]
    exact (hdeg 0 g.1).symm ▸ hV₂.map R
  · rw [horizontalFace_map, horizontalFace_map]
    exact hg.map R

/-- **A strict adjunction with a given unit cell is presented by a 4-simplex with that unit.** -/
theorem IsUnitCell.exists_unitCounitCellOf (hX : Canon.IsInjectivelyFibrant X)
    (hS : ∀ l, (Canon.MultiSimplicialSpace.direction X 0 l).IsSegalSpace)
    {x y : X.Object} {f : (Hom x y).Object} {g : (Hom y x).Object}
    {U : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋1⦌)) 1} (h : IsUnitCell f g U) :
    ∃ (ω : (((firstTwo X) _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow ((firstTwo X) _⦋1⦌)),
      UnitCounitCellOf (firstTwo X) ω η ε ∧
        edgeOf (firstTwo X) ω 1 2 = cellVertex f.1 ∧ edgeOf (firstTwo X) ω 2 3 = cellVertex g.1 ∧
        η = HoArrow.ofEdge (X := (firstTwo X) _⦋1⦌) U := by
  obtain ⟨b, a, β, α, V, hβ, hα, ⟨T, W₁, V₁, hT₃, hT₀, hW₁, hV₁, hf⟩,
    ⟨T', W₂, V₂, hT₃', hT₀', hW₂, hV₂, hg⟩⟩ := h
  obtain ⟨Q, hQ₁, hQ₂⟩ := Canon.MultiSimplicialSpace.exists_glue hX hS 1 2 1 T' T
    ((congrArg (subsimplex · T') (show Canon.MultiSimplicialSpace.frontOverlap 1 2 =
        SimplexCategory.δ (0 : Fin 4) by decide)).trans (hT₀'.trans (hT₃.symm.trans
      (congrArg (subsimplex · T) (show SimplexCategory.δ (3 : Fin 4) =
        Canon.MultiSimplicialSpace.backOverlap 2 1 by decide)))))
  let Y := firstTwo X
  let ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌ := cellVertex Q
  have part : ∀ {k m : ℕ} (θ : ⦋k⦌ ⟶ ⦋4⦌) (ψ : ⦋k⦌ ⟶ ⦋m⦌) (ρ : ⦋m⦌ ⟶ ⦋4⦌), ψ ≫ ρ = θ →
      ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω = cellVertex (subsimplex ψ (subsimplex ρ Q)) :=
    fun θ ψ ρ e => by
      rw [map_cellVertex, Canon.MultiSimplicialSpace.subsimplex_subsimplex, e]
  have front : ∀ {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋4⦌) (ψ : ⦋k⦌ ⟶ ⦋3⦌),
      ψ ≫ Canon.MultiSimplicialSpace.frontPart 1 2 1 = θ →
      ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω = cellVertex (subsimplex ψ T') :=
    fun θ ψ e => (part θ ψ _ e).trans (congrArg (fun t => cellVertex (subsimplex ψ t)) hQ₁)
  have back : ∀ {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋4⦌) (ψ : ⦋k⦌ ⟶ ⦋3⦌),
      ψ ≫ Canon.MultiSimplicialSpace.backPart 1 2 1 = θ →
      ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω = cellVertex (subsimplex ψ T) :=
    fun θ ψ e => (part θ ψ _ e).trans (congrArg (fun t => cellVertex (subsimplex ψ t)) hQ₂)
  -- the edges of the spine
  have two : ∀ {k : ℕ} (ψ : ⦋k⦌ ⟶ ⦋2⦌) (i : Fin 4) (t : X.Simplices 3),
      subsimplex (ψ ≫ SimplexCategory.δ i) t = subsimplex ψ (face i t) := fun ψ i t =>
    (Canon.MultiSimplicialSpace.subsimplex_subsimplex _ _ t).symm
  have l₀₁ : subsimplex (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) T' = g.1 :=
    (two _ 3 T').trans ((congrArg (subsimplex _) hT₃').trans hα.1)
  have l₁₂ : subsimplex (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) T = f.1 :=
    (two _ 3 T).trans ((congrArg (subsimplex _) hT₃).trans hβ.1)
  have l₂₃ : subsimplex (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) T' = g.1 :=
    (two _ 0 T').trans ((congrArg (subsimplex _) hT₀').trans hβ.2.1)
  have l₃₄ : subsimplex (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) T = f.1 :=
    (two _ 0 T).trans ((congrArg (subsimplex _) hT₀).trans hα.2.1)
  have e₀₁ : edgeOf Y ω 0 1 = cellVertex g.1 :=
    (front _ _ (by decide)).trans (congrArg cellVertex l₀₁)
  have e₁₂ : edgeOf Y ω 1 2 = cellVertex f.1 :=
    (back _ _ (by decide)).trans (congrArg cellVertex l₁₂)
  have e₂₃ : edgeOf Y ω 2 3 = cellVertex g.1 :=
    (front _ _ (by decide)).trans (congrArg cellVertex l₂₃)
  have e₃₄ : edgeOf Y ω 3 4 = cellVertex f.1 :=
    (back _ _ (by decide)).trans (congrArg cellVertex l₃₄)
  -- the triangles
  have s₀₁₂ : triangleOf Y ω 0 1 2 = cellVertex α :=
    (front _ (SimplexCategory.δ 3) (by decide)).trans (congrArg cellVertex hT₃')
  have s₂₃₄ : triangleOf Y ω 2 3 4 = cellVertex α :=
    (back _ (SimplexCategory.δ 0) (by decide)).trans (congrArg cellVertex hT₀)
  have s₁₃₄ : triangleOf Y ω 1 3 4 = cellVertex (face 1 T) := back _ _ (by decide)
  have s₁₂₄ : triangleOf Y ω 1 2 4 = cellVertex (face 2 T) := back _ _ (by decide)
  have s₀₁₃ : triangleOf Y ω 0 1 3 = cellVertex (face 2 T') := front _ _ (by decide)
  have s₀₂₃ : triangleOf Y ω 0 2 3 = cellVertex (face 1 T') := front _ _ (by decide)
  have s₃₃₄ : triangleOf Y ω 3 3 4 = cellVertex (degeneracy 0 f.1) := by
    refine (back _ (SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₃₄]
    rfl
  have s₁₂₂ : triangleOf Y ω 1 2 2 = cellVertex (degeneracy 1 f.1) := by
    refine (back _ (SimplexCategory.σ 1 ≫ SimplexCategory.δ (2 : Fin 3) ≫
      SimplexCategory.δ (3 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₁₂]
    rfl
  have s₀₁₁ : triangleOf Y ω 0 1 1 = cellVertex (degeneracy 1 g.1) := by
    refine (front _ (SimplexCategory.σ 1 ≫ SimplexCategory.δ (2 : Fin 3) ≫
      SimplexCategory.δ (3 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₀₁]
    rfl
  have s₂₂₃ : triangleOf Y ω 2 2 3 = cellVertex (degeneracy 0 g.1) := by
    refine (front _ (SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₂₃]
    rfl
  -- arrows given by cells
  have arrow : ∀ (W : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋2⦌)) 1) (i : Fin 3),
      (HoArrow.ofEdge (X := Y _⦋2⦌) W).map (Y.δ i) = HoArrow.ofEdge (horizontalFace i W) :=
    fun W i => (HoArrow.map_ofEdge (Y.δ i) W).trans (congrArg HoArrow.ofEdge
      (congrArg (fun φ => φ.app (op ⦋0⦌) W) (firstTwo_map (SimplexCategory.δ i) ⦋1⦌)))
  have idCell : ∀ {p q : X.Object} (k : (Hom p q).Object),
      (HoArrow.ofEdge (X := Y _⦋1⦌) (identityCell k)) = HoArrow.id (cellVertex k.1) := fun k => by
    rw [HoArrow.id_eq_ofEdge, identityCell_eq_σ]
  refine ⟨ω, (HoArrow.ofEdge (X := Y _⦋2⦌) W₂).map (Y.δ 0),
    (HoArrow.ofEdge (X := Y _⦋2⦌) V₂).map (Y.δ 2),
    unitCounitCellOf_of_arrows ω (HoArrow.ofEdge W₁) (HoArrow.ofEdge V₁) (HoArrow.ofEdge W₂)
      (HoArrow.ofEdge V₂) (HoArrow.id (cellVertex α)) (HoArrow.id (cellVertex α))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (HoArrow.isComposite_id _) (HoArrow.isComposite_id _)
      ?_ ?_ ?_ ?_ ?_ ?_ ⟨HoArrow.id (cellVertex f.1), ?_, ?_⟩
      ⟨HoArrow.id (cellVertex g.1), ?_, ?_⟩,
    e₁₂, e₂₃, (arrow W₂ 0).trans (congrArg HoArrow.ofEdge hW₂.2.1)⟩
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) W₁).trans
      (hW₁.2.2.1.trans s₃₃₄.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) W₁).trans
      (hW₁.2.2.2.trans s₁₃₄.symm)
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) V₁).trans
      (hV₁.2.2.1.trans s₁₂₄.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) V₁).trans
      (hV₁.2.2.2.trans s₁₂₂.symm)
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) W₂).trans
      (hW₂.2.2.1.trans s₀₁₁.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) W₂).trans
      (hW₂.2.2.2.trans s₀₁₃.symm)
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) V₂).trans
      (hV₂.2.2.1.trans s₀₂₃.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) V₂).trans
      (hV₂.2.2.2.trans s₂₂₃.symm)
  · rw [HoArrow.src_id, s₀₁₂]
  · rw [HoArrow.tgt_id, s₂₃₄]
  · exact ((arrow W₁ 0).trans (congrArg HoArrow.ofEdge hW₁.2.1)).trans
      ((idCell f).trans (congrArg HoArrow.id e₃₄.symm))
  · exact ((arrow V₁ 2).trans (congrArg HoArrow.ofEdge hV₁.1)).trans
      ((idCell f).trans (congrArg HoArrow.id e₁₂.symm))
  · exact ((arrow W₂ 2).trans (congrArg HoArrow.ofEdge hW₂.1)).trans
      ((idCell g).trans (congrArg HoArrow.id e₀₁.symm))
  · exact ((arrow V₂ 0).trans (congrArg HoArrow.ofEdge hV₂.2.1)).trans
      ((idCell g).trans (congrArg HoArrow.id e₂₃.symm))
  · refine Eq.mpr (congrArg₂ (HoArrow.IsComposite _)
      ((arrow W₂ 0).trans (congrArg HoArrow.ofEdge hW₂.2.1))
      ((arrow W₁ 2).trans (congrArg HoArrow.ofEdge hW₁.1))) ?_
    rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow]
    refine isComposite_id_ofEdge (Z := Y _⦋1⦌) _ ?_
    refine ((congrArg HoArrow.src
      ((arrow W₂ 0).trans (congrArg HoArrow.ofEdge hW₂.2.1))).symm.trans ?_)
    refine (congrArg (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌))
      ((src_ofEdge_eq_δ (Z := Y _⦋2⦌) W₂).trans (hW₂.2.2.1.trans s₀₁₁.symm))).trans ?_
    refine (δ_zero_triangleOf ω (by decide) (by decide)).trans ?_
    refine Eq.trans ?_ (congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) e))) s₀₁₂)
    refine (σ_zero_δ_one_edgeOf ω 1 2).symm.trans ?_
    exact congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e)) (δ_zero_triangleOf ω (by decide) (by decide)).symm
  · refine Eq.mpr (congrArg₂ (HoArrow.IsComposite _)
      ((arrow V₂ 2).trans (congrArg HoArrow.ofEdge hV₂.1))
      ((arrow V₁ 0).trans (congrArg HoArrow.ofEdge hV₁.2.1))) ?_
    rw [HoArrow.map_id_arrow]
    refine isComposite_id_ofEdge (Z := Y _⦋1⦌) _ ?_
    refine ((congrArg HoArrow.src
      ((arrow V₂ 2).trans (congrArg HoArrow.ofEdge hV₂.1))).symm.trans ?_)
    refine (congrArg (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌))
      ((src_ofEdge_eq_δ (Z := Y _⦋2⦌) V₂).trans (hV₂.2.2.1.trans s₀₂₃.symm))).trans ?_
    refine (δ_two_triangleOf ω 0 2 3).trans ?_
    exact ((δ_one_triangleOf ω (by decide) (by decide)).symm.trans
      (congrArg (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)) s₀₁₂))
  · exact Eq.mpr (congrArg₂ (fun p q => HoArrow.IsComposite p q _) (arrow W₁ 1) (arrow V₁ 1))
      (isComposite_of_composesToIdentity hf)
  · rw [HoArrow.map_id_arrow, e₁₂, ← s₀₁₂, δ_zero_triangleOf ω (by decide) (by decide), e₁₂]
    exact HoArrow.isComposite_id _
  · exact Eq.mpr (congrArg₂ (fun p q => HoArrow.IsComposite p q _) (arrow W₂ 1) (arrow V₂ 1))
      (isComposite_of_composesToIdentity hg)
  · rw [HoArrow.map_id_arrow, e₀₁, ← s₀₁₂, δ_two_triangleOf, e₀₁]
    exact HoArrow.isComposite_id _

end FieldTheoryResults.TVRT

end

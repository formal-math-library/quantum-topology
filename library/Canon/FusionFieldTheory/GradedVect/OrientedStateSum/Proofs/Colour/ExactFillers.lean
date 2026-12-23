/-
Exact fillers of cells of the first two directions.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.RelativeFillers
import Canon.FusionFieldTheory.Proofs.Boundary.ConstantRims

/-!
# Exact fillers

In an injectively fibrant diagram with Segal columns two squares with a common side are exactly
the short sides of a slab, and paths of triangles at the two ends of a slab which fix the short
sides move it to one between the ends of the paths.

## Main results

* `FusionFieldTheory.exists_slab`: slabs with given short sides.
* `FusionFieldTheory.exists_slab_of_paths`: **slabs with given short sides and ends.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat.Bridge HomotopicalAlgebra
open HigherCat
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen
open CobordismLow CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory

/-- The map of indices of maps of the two simplices of a cell. -/
abbrev cellHom {a b a' b' : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    Local.Index.mk 1 (cellIndex a b) ⟶ Local.Index.mk 1 (cellIndex a' b') :=
  Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((α, β) : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))

/-- Maps of indices of cells compose. -/
theorem cellHom_comp {a b a' b' a'' b'' : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : ⦋b'⦌ ⟶ ⦋b⦌)
    (α' : ⦋a''⦌ ⟶ ⦋a'⦌) (β' : ⦋b''⦌ ⟶ ⦋b'⦌) :
    cellHom α β ≫ cellHom α' β' = cellHom (α' ≫ α) (β' ≫ β) := by
  rw [cellHom, cellHom, Local.vertexIndex_comp, ← Functor.map_comp]
  rfl

/-- The map of indices of the identities is the identity. -/
theorem cellHom_id (a b : ℕ) : cellHom (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) = 𝟙 _ :=
  Prod.ext rfl (congrArg Quiver.Hom.op ((cellIndexFunctor 1 2).map_id (⦋a⦌, ⦋b⦌)))

variable {Z : Local.Diagram 2}

/-- The map of levels of a map of the first simplex. -/
theorem map_cellHom_first {a a' b : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) :
    Z.map (cellHom α (𝟙 ⦋b⦌)) = ((diagramCells Z).map α.op).app (op ⦋b⦌) :=
  rfl

/-- The map of levels of a map of the second simplex. -/
theorem map_cellHom_second {a b b' : ℕ} (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    Z.map (cellHom (𝟙 ⦋a⦌) β) = (diagramCells Z _⦋a⦌).map β.op :=
  rfl

/-- The two short sides of a slab, as maps of indices. -/
abbrev spineHom (i : Fin 2) :
    Local.Index.mk 1 (cellIndex 2 1) ⟶ Local.Index.mk 1 (cellIndex 1 1) :=
  cellHom (SimplexCategory.δ (![2, 0] i : Fin 3)) (𝟙 ⦋1⦌)

/-- The degenerations of the short sides. -/
abbrev spineDeg (i : Fin 2) :
    Local.Index.mk 1 (cellIndex 1 1) ⟶ Local.Index.mk 1 (cellIndex 2 1) :=
  cellHom (SimplexCategory.σ (![1, 0] i : Fin 2)) (𝟙 ⦋1⦌)

/-- A short side of its degeneration is the side. -/
theorem spineDeg_spineHom (i : Fin 2) : spineDeg i ≫ spineHom i = 𝟙 _ := by
  rw [cellHom_comp, Category.id_comp]
  refine Eq.trans (congrArg (cellHom · (𝟙 ⦋1⦌)) (?_ : _ = 𝟙 ⦋1⦌)) ?_
  · fin_cases i <;> decide
  · exact cellHom_id 1 1

/-- An end of an edge of cells, as a map of indices. -/
abbrev cellEndHom (v : Fin 2) :
    Local.Index.mk 1 (cellIndex 1 1) ⟶ Local.Index.mk 1 (cellIndex 0 1) :=
  cellHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)

/-- Restriction of squares to a side of the first direction is a Kan fibration. -/
theorem fibration_map_cellEndHom (hF : Canon.IsInjectivelyFibrant Z) (v : Fin 2) :
    Fibration (Z.map (cellEndHom v)) := by
  have : IsSplitMono (Local.corepMap (cellEndHom v)) :=
    ⟨⟨⟨Local.corepMap (cellHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)), by
      rw [Local.corepMap_comp, cellHom_comp, Category.id_comp,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
          Subsingleton.elim _ _, cellHom_id]
      exact DimensionTwo.DualPart.corepMap_id _⟩⟩⟩
  have := Canon.mapSpace.fibration_precomp (Local.corepMap (cellEndHom v)) hF
  have h : Fibration ((valueAt Z (Local.Index.mk 1 (cellIndex 1 1))).inv ≫
      Canon.mapSpace.precomp (Local.corepMap (cellEndHom v)) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex 0 1))).hom) := inferInstance
  have e : Z.map (cellEndHom v) = (valueAt Z _).inv ≫
      Canon.mapSpace.precomp (Local.corepMap (cellEndHom v)) Z ≫ (valueAt Z _).hom := by
    rw [precomp_valueAt, Iso.inv_hom_id_assoc]
  exact e ▸ h

/-- **Slabs with given short sides.** -/
theorem exists_slab (hF : Canon.IsInjectivelyFibrant Z)
    (hS : IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj (op ⦋1⦌)))
    (A : Fin 2 → (Z.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌)
    (h : (Z.map (cellEndHom 1)).app (op ⦋0⦌) (A 0) = (Z.map (cellEndHom 0)).app (op ⦋0⦌) (A 1)) :
    ∃ t : (Z.obj (Local.Index.mk 1 (cellIndex 2 1))) _⦋0⦌,
      ∀ i, (Z.map (spineHom i)).app (op ⦋0⦌) t = A i := by
  let e₁ := Z.map (cellEndHom 1)
  let e₀ := Z.map (cellEndHom 0)
  have := fibration_map_cellEndHom hF 1
  have := fibration_map_cellEndHom hF 0
  have : ∀ a, SSet.KanComplex (Z.obj (Local.Index.mk 1 (cellIndex a 1))) := fun a =>
    hF.kanComplex_obj _
  have hw : Z.map (spineHom 0) ≫ e₁ = Z.map (spineHom 1) ≫ e₀ := by
    rw [← Z.map_comp, ← Z.map_comp, cellHom_comp, cellHom_comp, Category.id_comp]
    exact congrArg (fun α => Z.map (cellHom α (𝟙 ⦋1⦌))) (by decide)
  let s := pullback.lift (Z.map (spineHom 0)) (Z.map (spineHom 1)) hw
  have : SSet.KanComplex (pullback e₁ e₀) :=
    have := fibration_of_isPullback (IsPullback.of_hasPullback e₁ e₀)
    isFibrant_of_fibration (pullback.snd e₁ e₀)
  have hseg : IsHomotopyPullback (Z.map (spineHom 0)) (Z.map (spineHom 1)) e₁ e₀ := by
    have := hS.2 1 1
    rw [subinterval_zero_one_eq_δ_two, subinterval_one_one_eq_δ_zero] at this
    exact this
  have hs : IsWeakEquivalence s := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback e₁ e₀)) ?_
    convert hseg.isWeakEquivalence_lift using 1
    exact (hoPullback.comp_lift _ _).trans
      (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  let x : (Δ[0] : SSet.{0}) ⟶ pullback e₁ e₀ :=
    pullback.lift (SSet.const (A 0)) (SSet.const (A 1))
      (by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const h)
  obtain ⟨c, hc⟩ := hs.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv x))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨δ⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  let G : Δ[1] ⟶ pullback e₁ e₀ := SSet.yonedaEquiv.symm δ.edge
  have hG : intervalVertex 0 ≫ G = SSet.const (s.app (op ⦋0⦌) z) ∧ intervalVertex 1 ≫ G = x := by
    constructor
    · rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, δ.src_eq, SSet.yonedaEquiv_symm_zero]
    · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, δ.tgt_eq, Equiv.symm_apply_apply]
  let γ : Fin 2 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 1 1))) :=
    ![G ≫ pullback.fst e₁ e₀, G ≫ pullback.snd e₁ e₀]
  have hγ : γ 0 ≫ e₁ = γ 1 ≫ e₀ := by simp [γ, pullback.condition]
  have fac : ∀ {i j : Fin 2} (v : Fin 2),
      SimplexCategory.σ (![1, 0] j : Fin 2) ≫ SimplexCategory.δ (![2, 0] j : Fin 3) ≫
          SimplexCategory.σ (![1, 0] i : Fin 2) =
        SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v →
      spineDeg i ≫ spineHom j ≫ spineDeg j =
        cellEndHom v ≫ cellHom (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌) := fun {i j} v e => by
    simp only [cellHom_comp, Category.id_comp, Category.assoc, e]
  have hcompat : ∀ i j : Fin 2, γ i ≫ Z.map (spineDeg i ≫ spineHom j ≫ spineDeg j) =
      γ j ≫ Z.map (spineDeg j ≫ spineHom i ≫ spineDeg i) := by
    have key : γ 0 ≫ Z.map (spineDeg 0 ≫ spineHom 1 ≫ spineDeg 1) =
        γ 1 ≫ Z.map (spineDeg 1 ≫ spineHom 0 ≫ spineDeg 0) := by
      rw [fac (i := 0) (j := 1) 1 (by decide), fac (i := 1) (j := 0) 0 (by decide), Z.map_comp,
        Z.map_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) hγ
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact key
    · exact key.symm
    · rfl
  obtain ⟨w, -, hw'⟩ := exists_path_of_faces (Y := Z) hF spineHom spineDeg spineDeg_spineHom γ
    (fun _ i j hi hj => comp_map_eq_of_swap hi hj (hcompat i j)) z (fun i => by
      fin_cases i
      · change intervalVertex 0 ≫ G ≫ pullback.fst e₁ e₀ = _
        rw [reassoc_of% hG.1, SSet.const_comp, SSet.const_comp, ← NatTrans.comp_app_apply,
          pullback.lift_fst]
        rfl
      · change intervalVertex 0 ≫ G ≫ pullback.snd e₁ e₀ = _
        rw [reassoc_of% hG.1, SSet.const_comp, SSet.const_comp, ← NatTrans.comp_app_apply,
          pullback.lift_snd]
        rfl)
  refine ⟨SSet.yonedaEquiv (intervalVertex 1 ≫ w), fun i => ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hw']
  fin_cases i
  · change SSet.yonedaEquiv (intervalVertex 1 ≫ G ≫ pullback.fst e₁ e₀) = _
    rw [← Category.assoc, hG.2, pullback.lift_fst, SSet.yonedaEquiv_const]
    rfl
  · change SSet.yonedaEquiv (intervalVertex 1 ≫ G ≫ pullback.snd e₁ e₀) = _
    rw [← Category.assoc, hG.2, pullback.lift_snd, SSet.yonedaEquiv_const]
    rfl

/-- The pieces of the boundary of a slab: its short sides and its ends. -/
abbrev slabPiece : Fin 2 ⊕ Fin 2 → Local.Index 2 :=
  Sum.elim (fun _ => Local.Index.mk 1 (cellIndex 1 1)) fun _ => Local.Index.mk 1 (cellIndex 2 0)

/-- The pieces as faces. -/
abbrev slabFace : ∀ i, Local.Index.mk 1 (cellIndex 2 1) ⟶ slabPiece i := fun i ↦
  match i with
  | .inl i => spineHom i
  | .inr l => cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ l)

/-- Their degenerations. -/
abbrev slabDeg : ∀ i, slabPiece i ⟶ Local.Index.mk 1 (cellIndex 2 1) := fun i ↦
  match i with
  | .inl i => spineDeg i
  | .inr _ => cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

/-- **Slabs with given short sides and ends.** Paths at the ends of a slab which fix both short
sides move it to a slab with the same short sides between their ends. -/
theorem exists_slab_of_paths (hF : Canon.IsInjectivelyFibrant Z)
    (t : (Z.obj (Local.Index.mk 1 (cellIndex 2 1))) _⦋0⦌)
    (γ : Fin 2 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 2 0))))
    (h₀ : ∀ l, intervalVertex 0 ≫ γ l = SSet.const t ≫
      Z.map (cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ l)))
    (hside : ∀ l (i : Fin 2), ∃ x, γ l ≫
      Z.map (cellHom (SimplexCategory.δ (![2, 0] i : Fin 3)) (𝟙 ⦋0⦌)) = SSet.const x) :
    ∃ t' : (Z.obj (Local.Index.mk 1 (cellIndex 2 1))) _⦋0⦌,
      (∀ i, (Z.map (spineHom i)).app (op ⦋0⦌) t' = (Z.map (spineHom i)).app (op ⦋0⦌) t) ∧
      ∀ l, SSet.const ((Z.map (cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ l))).app (op ⦋0⦌)
        t') = intervalVertex 1 ≫ γ l := by
  let π : ∀ i, Δ[1] ⟶ Z.obj (slabPiece i) := fun i ↦
    match i with
    | .inl i => SSet.const ((Z.map (spineHom i)).app (op ⦋0⦌) t)
    | .inr l => γ l
  have hp : ∀ i, slabDeg i ≫ slabFace i = 𝟙 (slabPiece i) := by
    rintro (i | l)
    · exact spineDeg_spineHom i
    · change cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) = 𝟙 (Local.Index.mk 1 (cellIndex 2 0))
      rw [cellHom_comp, Category.id_comp, Subsingleton.elim
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ l ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), cellHom_id]
  have hst : ∀ i, intervalVertex 0 ≫ π i = SSet.const t ≫ Z.map (slabFace i) := by
    rintro (i | l)
    · exact (SSet.comp_const _ _).trans (SSet.const_comp _ _).symm
    · exact h₀ l
  have hconst : ∀ {e : Local.Index 2} (i) (u : slabPiece i ⟶ e) (x : (Z.obj e) _⦋0⦌),
      π i ≫ Z.map u = SSet.const x →
        π i ≫ Z.map u = SSet.const ((Z.map (slabFace i ≫ u)).app (op ⦋0⦌) t) := by
    intro e i u x hx
    have := intervalVertex 0 ≫= hx
    rw [← Category.assoc, hst, Category.assoc, ← Z.map_comp, SSet.const_comp,
      SSet.comp_const] at this
    rw [hx, eq_of_const_eq this]
  have hswap : ∀ (i l : Fin 2),
      spineHom i ≫ spineDeg i ≫ slabFace (.inr l) ≫ slabDeg (.inr l) =
        slabFace (.inr l) ≫ slabDeg (.inr l) ≫ spineHom i ≫ spineDeg i := fun i l => by
    change spineHom i ≫ spineDeg i ≫ cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) ≫
        cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) =
      cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) ≫
        cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ spineHom i ≫ spineDeg i
    simp only [spineHom, spineDeg, cellHom_comp, Category.id_comp, Category.comp_id]
  have hmix : ∀ (i l : Fin 2), π (.inl i) ≫ Z.map (spineDeg i ≫ slabFace (.inr l) ≫
      slabDeg (.inr l)) = π (.inr l) ≫ Z.map (slabDeg (.inr l) ≫ spineHom i ≫ spineDeg i) :=
    fun i l => by
    obtain ⟨x, hx⟩ := hside l i
    have e : slabDeg (.inr l) ≫ spineHom i ≫ spineDeg i =
        cellHom (SimplexCategory.δ (![2, 0] i : Fin 3)) (𝟙 ⦋0⦌) ≫
          cellHom (SimplexCategory.σ (![1, 0] i : Fin 2)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := by
      change cellHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ spineHom i ≫ spineDeg i = _
      simp only [spineHom, spineDeg, cellHom_comp, Category.id_comp, Category.comp_id]
    have h : π (.inr l) ≫ Z.map (slabDeg (.inr l) ≫ spineHom i ≫ spineDeg i) =
        SSet.const ((Z.map (cellHom (SimplexCategory.σ (![1, 0] i : Fin 2))
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) x) := by
      rw [e]
      change γ l ≫ Z.map _ = _
      exact (congrArg (γ l ≫ ·) (Z.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hx).trans (SSet.const_comp _ _)))
    exact (hconst (.inl i) _ _ (SSet.const_comp _ _)).trans ((congrArg
      (fun u => SSet.const ((Z.map u).app (op ⦋0⦌) t)) (hswap i l)).trans
        (hconst (.inr l) _ _ h).symm)
  obtain ⟨w, -, hw⟩ := exists_path_of_faces (Y := Z) hF slabFace slabDeg hp π
    (by
      rintro e g (i | l) (j | l') hi hj <;> refine comp_map_eq_of_swap hi hj ?_
      · refine (hconst (.inl i) _ _ (SSet.const_comp _ _)).trans
          (Eq.trans ?_ (hconst (.inl j) _ _ (SSet.const_comp _ _)).symm)
        refine congrArg (fun u => SSet.const ((Z.map u).app (op ⦋0⦌) t)) ?_
        change spineHom i ≫ spineDeg i ≫ spineHom j ≫ spineDeg j =
          spineHom j ≫ spineDeg j ≫ spineHom i ≫ spineDeg i
        simp only [spineHom, spineDeg, cellHom_comp, Category.id_comp]
        fin_cases i <;> fin_cases j <;> first | rfl | exact congrArg (cellHom · _) (by decide)
      · exact hmix i l'
      · exact (hmix j l).symm
      · obtain rfl : l = l' := by
          have key : ∀ (k : Fin 2), (slabFace (.inr k) ≫ slabDeg (.inr k)) ≫ g = g →
              Local.vertexMap g 1 0 = k := fun k hk =>
            (congrArg (fun f => Local.vertexMap f 1 0) hk).symm.trans rfl
          exact (key l hi).symm.trans (key l' hj)
        rfl)
    t hst
  refine ⟨SSet.yonedaEquiv (intervalVertex 1 ≫ w), fun i => ?_, fun l => ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc]
    exact ((congrArg (fun q => SSet.yonedaEquiv (intervalVertex 1 ≫ q)) (hw (.inl i))).trans
      (congrArg SSet.yonedaEquiv (SSet.comp_const _ _))).trans (SSet.yonedaEquiv_const _)
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
    exact congrArg (intervalVertex 1 ≫ ·) (hw (.inr l))

end FusionFieldTheory

end

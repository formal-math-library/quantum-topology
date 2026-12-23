/-
Families with final restrictions to slices invert edges that change only the start.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowFinals
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StartTriangle

/-!
# Edges that change only the start

A family on all arrows whose restrictions to the slices are strongly final in their classes gives
over an edge of starts a map in the class at its end, from the pullback of the final member at its
start to the final member.  If the pullback is final too, the values at edges that keep the target
are invertible.

## Main results

* `FieldTheoryResults.DefectTriple.Squares.isInvertibleEdge_start`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Squares

variable {C D P₀ X S : SSet.{u}} {F : C ⟶ D} {u : P₀ ⊗ D ⟶ S} {q : X ⟶ S} {m : P₀ _⦋0⦌}
  {B : D ⟶ X}

/-- A homotopy with parameters. -/
abbrev withParams (P : SSet.{u}) {W Z : SSet.{u}} (T : W ⊗ Δ[1] ⟶ Z) :
    (P ⊗ W) ⊗ Δ[1] ⟶ P ⊗ Z :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ T)

theorem lift_const_withParams (P : SSet.{u}) {W Z : SSet.{u}} (T : W ⊗ Δ[1] ⟶ Z)
    (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const t) ≫ withParams P T = P ◁ (lift (𝟙 _) (SSet.const t) ≫ T) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
  rfl

theorem const_lift_withParams (P : SSet.{u}) {W Z : SSet.{u}} (T : W ⊗ Δ[1] ⟶ Z)
    (p : P _⦋0⦌) (w : W _⦋0⦌) :
    lift (SSet.const ((p, w) : (P ⊗ W) _⦋0⦌)) (𝟙 _) ≫ withParams P T =
      lift (SSet.const p) (lift (SSet.const w) (𝟙 _) ≫ T) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
  rfl

theorem lift_const_whiskerRight_withParams {W Z : SSet.{u}} (T : W ⊗ Δ[1] ⟶ Z) :
    lift (SSet.const m) (𝟙 W) ▷ Δ[1] ≫ withParams P₀ T = T ≫ lift (SSet.const m) (𝟙 Z) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
  rfl

theorem withParams_whiskerLeft (P : SSet.{u}) {W Z Z' : SSet.{u}} (T : W ⊗ Δ[1] ⟶ Z)
    (f : Z ⟶ Z') (f' : W ⟶ Z') (h : T ≫ f = fst _ _ ≫ f') :
    withParams P T ≫ P ◁ f = fst _ _ ≫ P ◁ f' := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, w⟩, t⟩ => ?_
  exact Prod.ext rfl (ConcreteCategory.congr_hom (NatTrans.congr_app h d)
    ((w, t) : (W ⊗ Δ[1]).obj d) :)

/-- A section of a restriction to a vertex of an edge of starts gives the arrows at the vertex. -/
theorem comp_cellsMap_cellArrows {Z : SSet.{u}} (τ : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2)
    (r : Z ⟶ cells F τ) :
    r ≫ cellsMap F (vertexMap i) rfl ≫ cellArrows F (vertexMap i ≫ τ) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) r ≫ cell τ ≫ diag F := by
  have e : (r ≫ cellsMap F (vertexMap i) rfl) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) r ≫
        (Δ[0] : SSet.{u}) ◁ cellsMap F (vertexMap i) (rfl : vertexMap i ≫ τ = _) := by
    rw [comp_lift, lift_whiskerLeft, comp_const, Category.comp_id]
  rw [← Category.assoc, cellArrows, ← Category.assoc (r ≫ _), e, Category.assoc,
    ← Category.assoc (_ ◁ _), whiskerRight_cell, Category.assoc, lift_whiskerRight_assoc,
    const_comp]
  rfl

/-- A homotopy between strongly final relative sections has invertible components. -/
theorem isInvertibleEdge_component_of_isStronglyFinal {A W V S : SSet.{u}} {q : V ⟶ S}
    [InnerFibration q] [Quasicategory S] {v : W ⟶ S} {P : (W ⟶ V) → Prop} {m : A ⟶ W} {B : A ⟶ V}
    (h : W ⊗ Δ[1] ⟶ V) (hq : h ≫ q = fst _ _ ≫ v) (hm : m ▷ Δ[1] ≫ h = fst _ _ ≫ B)
    (hP : ∀ t, P (lift (𝟙 W) (SSet.const t) ≫ h))
    (hfin : ∀ (i : Fin 2) (w : (relativeSections q v P m B : SSet.{u}) _⦋0⦌),
      lift (𝟙 W) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
        lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h → IsStronglyFinal w)
    (k : W _⦋0⦌) : V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ h)) := by
  let Y := relativeSections q v P m B
  let eY : (Δ[1] : SSet.{u}) ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (curry h) (range_curry_le_relativeSections h hq hm hP)
  have heY : eY ≫ Y.ι = curry h := Subcomplex.lift_ι _ _
  have hval : ∀ t, lift (𝟙 W) (SSet.const (eY.app _ t)) ≫ uncurry Y.ι =
      lift (𝟙 W) (SSet.const t) ≫ h := fun t =>
    calc lift (𝟙 W) (SSet.const (eY.app _ t)) ≫ uncurry Y.ι
        = lift (𝟙 W) (SSet.const t) ≫ uncurry (eY ≫ Y.ι) := by
          rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
      _ = lift (𝟙 W) (SSet.const t) ≫ h := by rw [heY, uncurry_curry]
  let e : Edge (eY.app _ (stdSimplex.obj₀Equiv.symm 0)) (eY.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (eY.app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
      ((δ_naturality_apply eY 1 _).symm.trans
        (congrArg (eY.app _) (SSet.stdSimplex.ext _ _ (by decide))))
      ((δ_naturality_apply eY 0 _).symm.trans
        (congrArg (eY.app _) (SSet.stdSimplex.ext _ _ (by decide))))
  have : Quasicategory (Y : SSet.{u}) := quasicategory_relativeSections
  obtain ⟨J⟩ := ((hfin 0 _ (hval _)).isInvertibleEdge (hfin 1 _ (hval _)) e).nonempty_invStruct
  let ev : (ihom W).obj V ⟶ V := lift (SSet.const k) (𝟙 _) ≫ uncurry (𝟙 _)
  have hev : curry h ≫ ev = lift (SSet.const k) (𝟙 _) ≫ h :=
    calc curry h ≫ ev = lift (SSet.const k) (𝟙 _) ≫ W ◁ curry h ≫ uncurry (𝟙 _) := by
          rw [lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift, comp_const,
            Category.comp_id]
      _ = lift (SSet.const k) (𝟙 _) ≫ h := by
          rw [← uncurry_natural_left, Category.comp_id, uncurry_curry]
  rw [← hev, ← heY, Category.assoc, SSet.yonedaEquiv_comp]
  exact InfinityCat.LocalizationExistence.isInvertibleEdge_app (Y.ι ≫ ev)
    ⟨J.ofEq ((SSet.yonedaEquiv_comp (𝟙 _) eY).symm.trans
      (congrArg SSet.yonedaEquiv (Category.id_comp eY)))⟩

/-- **A family with strongly final restrictions inverts edges that keep the target**, when the
pullback of the final member at their start is final. -/
theorem isInvertibleEdge_start [Quasicategory D] [Quasicategory S] [InnerFibration q]
    (Pσ : ∀ σ : (Δ[0] : SSet.{u}) ⟶ C, (P₀ ⊗ cells F σ ⟶ X) → Prop)
    (htr : ∀ σ σ' (e : cells F σ ⟶ cells F σ') g, e ≫ altSlice.forget _ = altSlice.forget _ →
      g ≫ q = P₀ ◁ altSlice.forget _ ≫ u → Pσ σ' g → Pσ σ (P₀ ◁ e ≫ g))
    (z : ∀ σ, (classSections u q m B (altSlice.forget (σ ≫ F)) (Pσ σ) : SSet.{u}) _⦋0⦌)
    (hz : ∀ σ, IsStronglyFinal (z σ))
    (g : P₀ ⊗ arrowsFrom F ⟶ X) (hgq : g ≫ q = P₀ ◁ arrowsFrom.π F ≫ u)
    (hgm : lift (SSet.const m) (𝟙 (arrowsFrom F)) ≫ g = arrowsFrom.π F ≫ B)
    (hgσ : ∀ σ, P₀ ◁ cellArrows F σ ≫ g =
      lift (𝟙 _) (SSet.const (z σ)) ≫ uncurry (Subcomplex.ι _))
    (τ : (Δ[1] : SSet.{u}) ⟶ C)
    (hpull : ∀ r : cells F (vertexMap 1 ≫ τ) ⟶ cells F τ,
      r ≫ cellsMap F (vertexMap 1) rfl = 𝟙 _ →
      ∀ w : (classSections u q m B (altSlice.forget ((vertexMap 1 ≫ τ) ≫ F))
          (Pσ (vertexMap 1 ≫ τ)) : SSet.{u}) _⦋0⦌,
        lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
          P₀ ◁ (r ≫ cellsMap F (vertexMap 0) rfl) ≫
            lift (𝟙 _) (SSet.const (z (vertexMap 0 ≫ τ))) ≫ uncurry (Subcomplex.ι _) →
        IsStronglyFinal w)
    (x : P₀ _⦋0⦌) (y : (Δ[0] : SSet.{u}) ⟶ cells F τ) :
    X.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x)
      (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ y) ≫ cell τ ≫ diag F) ≫ g)) := by
  let c' := y ≫ cellsMap F (vertexMap 1) (rfl : vertexMap 1 ≫ τ = _)
  have : Mono c' := SplitMono.mono
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := (trivialFibrations_cellsMap_last (F := F) τ) c'
    (MorphismProperty.monomorphisms.infer_property c')
  have sq : CommSq y c' (cellsMap F (vertexMap (Fin.last 1)) (τ := τ) rfl) (𝟙 _) :=
    ⟨(Category.comp_id _).symm⟩
  let r : cells F (vertexMap 1 ≫ τ) ⟶ cells F τ := sq.lift
  have hr : r ≫ cellsMap F (vertexMap 1) rfl = 𝟙 _ := sq.fac_right
  have hry : c' ≫ r = y := sq.fac_left
  have hrf : r ≫ altSlice.forget (τ ≫ F) = altSlice.forget _ := by
    rw [← cellsMap_forget (vertexMap 1) (τ := τ) rfl, reassoc_of% hr]
  let σ₁ := vertexMap 1 ≫ τ
  let Y := classSections u q m B (altSlice.forget (σ₁ ≫ F)) (Pσ σ₁)
  let T : cells F σ₁ ⊗ Δ[1] ⟶ arrowsFrom F := lift (snd _ _) (fst _ _ ≫ r) ≫ cell τ ≫ diag F
  have hT : T ≫ arrowsFrom.π F = fst _ _ ≫ altSlice.forget _ := by
    rw [Category.assoc, Category.assoc, diag_π, cell_target, lift_snd_assoc, Category.assoc, hrf]
  let h : (P₀ ⊗ cells F σ₁) ⊗ Δ[1] ⟶ X := withParams P₀ T ≫ g
  have hend : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h =
      P₀ ◁ (r ≫ cellsMap F (vertexMap i) rfl) ≫
        lift (𝟙 _) (SSet.const (z (vertexMap i ≫ τ))) ≫ uncurry (Subcomplex.ι _) := fun i => by
    rw [← hgσ, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      comp_cellsMap_cellArrows, show h = withParams P₀ T ≫ g from rfl, ← Category.assoc,
      lift_const_withParams]
    refine congrArg (fun a => P₀ ◁ a ≫ g) ?_
    rw [show T = lift (snd _ _) (fst _ _ ≫ r) ≫ cell τ ≫ diag F from rfl, ← Category.assoc,
      comp_lift, lift_snd, lift_fst_assoc, Category.id_comp]
  have hP : ∀ t, Pσ σ₁ (lift (𝟙 _) (SSet.const t) ≫ h) := fun t => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [hend]
    refine htr σ₁ _ _ _ ?_ (relativeSections_vertex (z _)).2 (relativeSections_vertex (z _)).1
    rw [Category.assoc, cellsMap_forget, hrf]
  have hq' : h ≫ q = fst _ _ ≫ P₀ ◁ altSlice.forget (σ₁ ≫ F) ≫ u :=
    ((Category.assoc _ _ _).trans (congrArg (withParams P₀ T ≫ ·) hgq)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u)
        (withParams_whiskerLeft P₀ T _ _ hT)).trans (Category.assoc _ _ _)))
  have hm' : lift (SSet.const m) (𝟙 (cells F σ₁)) ▷ Δ[1] ≫ h =
      fst _ _ ≫ altSlice.forget (σ₁ ≫ F) ≫ B :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
      (lift_const_whiskerRight_withParams T)).trans ((Category.assoc _ _ _).trans
        ((congrArg (T ≫ ·) hgm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ B) hT).trans (Category.assoc _ _ _))))))
  have hi := isInvertibleEdge_component_of_isStronglyFinal (P := Pσ σ₁) h hq' hm' hP
    (fun i w hw => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := Fin.exists_fin_two.1 ⟨i, rfl⟩
      · exact hpull r hr w (hw.trans (hend 0))
      · have e : w = z σ₁ := by
          refine Subtype.ext ((homVertexEquiv _ X).symm.injective ?_)
          refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry Y.ι w).trans (Eq.trans ?_
            (homVertexEquiv_symm_app_eq_lift_comp_uncurry Y.ι (z σ₁)).symm)
          rw [hw, hend 1, hr, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact e ▸ hz σ₁)
    (x, SSet.yonedaEquiv c')
  refine (congrArg X.IsInvertibleEdge (congrArg SSet.yonedaEquiv ?_)).mp hi
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
    (const_lift_withParams P₀ T x (SSet.yonedaEquiv c'))).trans
      (congrArg (fun a => lift (SSet.const x) a ≫ g) ?_))
  have hc : (SSet.const (SSet.yonedaEquiv c') : (Δ[1] : SSet.{u}) ⟶ _) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ c' :=
    (const_comp (stdSimplex.objEquiv.symm (𝟙 (⦋0⦌ : SimplexCategory))) c').symm.trans
      (congrArg (· ≫ c') (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [show T = lift (snd _ _) (fst _ _ ≫ r) ≫ cell τ ≫ diag F from rfl, ← Category.assoc,
    comp_lift, lift_snd, lift_fst_assoc, hc, Category.assoc, hry]

end FieldTheoryResults.DefectTriple.Squares

end

import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.KoszulChart
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevelPoints
import Canon.Lemmas.InfinityCat.CompactObjects.SquareTriangles
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowMove

/-!
# The arrow of a chart over the models

The arrow of a chart is universal over discrete algebras.  Moved along a natural comparison with
the semifree models it is universal over the model of its map.

## Main results

* `DerivedGeometry.SupportConditions.exists_modelArrow`: the moved arrow.
* `DerivedGeometry.SupportConditions.exists_modelEdge`: moved edges.
* `DerivedGeometry.SupportConditions.exists_koszulChartArrow`: the arrow of a Koszul chart.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

/-- The square of a map of algebras in a comparison with the models, as two triangles. -/
theorem exists_comparisonTriangles
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    {A B : CommAlgCat.{u} k} (φ : B ⟶ A) :
    ∃ σ τ : (animatedAlgebras k : SSet.{u + 1}) _⦋2⦌,
      (animatedAlgebras k : SSet.{u + 1}).δ 2 σ =
        (discretePoints k).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map φ)) ∧
      (animatedAlgebras k : SSet.{u + 1}).δ 0 σ = SSet.yonedaEquiv
        (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp A))) (𝟙 Δ[1]) ≫ Φ) ∧
      (animatedAlgebras k : SSet.{u + 1}).δ 2 τ = SSet.yonedaEquiv
        (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp B))) (𝟙 Δ[1]) ≫ Φ) ∧
      (animatedAlgebras k : SSet.{u + 1}).δ 0 τ = (modelPoints k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((modelFunctor k).map (CommDGAlgCat.ofAlgebraMap φ.hom))) ∧
      (animatedAlgebras k : SSet.{u + 1}).δ 1 σ = (animatedAlgebras k : SSet.{u + 1}).δ 1 τ := by
  let a : (nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k))) _⦋1⦌ :=
    ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map φ)
  let S := SSet.yonedaEquiv.symm a
  let Γ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k := S ▷ Δ[1] ≫ Φ
  let σ := Γ.app _ (unitSquareTriangle 1 0).simplex
  let τ := Γ.app _ (unitSquareTriangle 0 1).simplex
  have face : ∀ (i j : Fin 2) (l : Fin 3),
      (animatedAlgebras k : SSet.{u + 1}).δ l (Γ.app _ (unitSquareTriangle i j).simplex) =
        Γ.app _ (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]).δ l (unitSquareTriangle i j).simplex) :=
    fun i j l => (δ_naturality_apply Γ l _).symm
  have hι₀ : SSet.yonedaEquiv (ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) =
      (unitSquareEdge 0 0 1 0).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  have hι₁ : SSet.yonedaEquiv (ι₁ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) =
      (unitSquareEdge 0 1 1 1).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  have hend : ∀ i : Fin 2, SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
      (𝟙 (Δ[1] : SSet.{u + 1}))) = (unitSquareEdge i 0 i 1 le_rfl (Fin.zero_le _)).edge := fun i => by
    fin_cases i <;> exact Prod.ext (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  have hside : ∀ i : Fin 2, Γ.app _ (unitSquareEdge i 0 i 1 le_rfl (Fin.zero_le _)).edge = SSet.yonedaEquiv
      (lift (SSet.const (S.app _ (stdSimplex.obj₀Equiv.symm i))) (𝟙 Δ[1]) ≫ Φ) := fun i => by
    rw [← hend, ← SSet.yonedaEquiv_comp, ← Category.assoc, lift_whiskerRight, const_comp]
  have h₀ : Γ.app _ (unitSquareEdge 0 0 1 0).edge = (discretePoints k).app _ a := by
    rw [← hι₀, ← SSet.yonedaEquiv_comp, ι₀_comp_assoc, hΦ₀, SSet.yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply]
  have h₁ : Γ.app _ (unitSquareEdge 0 1 1 1).edge =
      (modelPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ ((discreteModelFunctor k).map φ)) := by
    rw [← hι₁, ← SSet.yonedaEquiv_comp, ι₁_comp_assoc, hΦ₁, SSet.yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply]
    refine congrArg ((modelPoints k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨σ, τ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [face, (unitSquareTriangle 1 0).d₂, h₀]
  · rw [face, (unitSquareTriangle 1 0).d₀, hside]
    exact congrArg (fun p => SSet.yonedaEquiv (lift (SSet.const p) (𝟙 Δ[1]) ≫ Φ))
      ((SSet.yonedaEquiv_symm_app_vertex_one _).trans (ComposableArrows.ext₀ rfl))
  · rw [face, (unitSquareTriangle 0 1).d₂, hside]
    exact congrArg (fun p => SSet.yonedaEquiv (lift (SSet.const p) (𝟙 Δ[1]) ≫ Φ))
      ((SSet.yonedaEquiv_symm_app_vertex_zero _).trans (ComposableArrows.ext₀ rfl))
  · rw [face, (unitSquareTriangle 0 1).d₀, h₁]
    refine congrArg (fun ψ => (modelPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ)) ?_
    exact congrArg (modelFunctor k).map
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl)))
  · exact (face 1 0 1).trans ((congrArg (Γ.app _) ((unitSquareTriangle 1 0).d₁.trans
      (unitSquareTriangle 0 1).d₁.symm)).trans (face 0 1 1).symm)

/-- **An edge over a map of discrete algebras moves to an edge over the map of models.** -/
theorem exists_modelEdge
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    {A B : CommAlgCat.{u} k} (φ : B ⟶ A) (X : Prestack k) {p p' r r' : X.points _⦋0⦌}
    (l : Edge p p') (hl : X.proj.app _ l.edge = (discreteEdge φ).edge) (m : Edge p r)
    (hm : X.proj.app _ m.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp B))) (𝟙 Δ[1]) ≫ Φ))
    (m' : Edge p' r') (hm' : X.proj.app _ m'.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp A))) (𝟙 Δ[1]) ≫ Φ)) :
    ∃ (d : Edge p r') (l' : Edge r r'),
      IsOverArrow (modelPoints k) X.proj
        ((modelFunctor k).map (CommDGAlgCat.ofAlgebraMap φ.hom)) l' ∧
      Nonempty (Edge.CompStruct l m' d) ∧ Nonempty (Edge.CompStruct m l' d) := by
  obtain ⟨σ, τ, hσ₂, hσ₀, hτ₂, hτ₀, h⟩ := exists_comparisonTriangles Φ hΦ₀ hΦ₁ φ
  have hl₁ : X.proj.app _ l.edge = (discretePoints k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map φ)) :=
    hl.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  obtain ⟨d, l', hl', t, t'⟩ := leftFibrations.exists_moved_edge X.property l m m' σ τ
    (hσ₂.trans hl₁.symm)
    (hσ₀.trans hm'.symm) (hτ₂.trans hm.symm) h
  exact ⟨d, l', hl'.trans hτ₀, t, t'⟩

/-- **Initial points over discrete algebras give universal arrows over the models.** -/
theorem exists_modelArrow
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ : IsInvertibleTransformation Φ) {A B : CommAlgCat.{u} k} (ε : B ⟶ A) {X V : Prestack k}
    (f : X ⟶ V) {v v' : V.points _⦋0⦌}
    {q : (pointFibreProduct (Prestack.Hom.points f) v : SSet.{u + 1}) _⦋0⦌}
    (hq : IsStronglyInitial q)
    (hqe : IsOverArrow (discretePoints k) V.proj (ULiftHom.up.{u, u + 1, u + 1}.map ε)
      (slicePointEdge q.1.2))
    (lv : Edge v v') (hlv : V.proj.app _ lv.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp B))) (𝟙 Δ[1]) ≫ Φ)) :
    ∃ (x₀ : X.points _⦋0⦌) (e₀ : Edge v' ((Prestack.Hom.points f).app _ x₀)),
      IsOverArrow (modelPoints k) V.proj
        ((modelFunctor k).map (CommDGAlgCat.ofAlgebraMap ε.hom)) e₀ ∧
      IsUniversalArrow (Prestack.Hom.points f) e₀ := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  have := quasicategory_of_leftFibrations V.property
  obtain ⟨e, he, huniv⟩ := pointFibreProduct.exists_universalArrow hq
  obtain ⟨σ, τ, hσ₂, hσ₀, hτ₂, hτ₀, h⟩ := exists_comparisonTriangles Φ hΦ₀ hΦ₁ ε
  obtain ⟨x₀, -, e₀, -, he₀, hu⟩ := IsUniversalArrow.exists_moved (f := f.hom) X.property
    V.property huniv lv (hlv ▸ (InfinityCat.isInvertibleEdge_iff_edge _).1 (hΦ _)) σ τ
    (hσ₂.trans (by rw [he]; exact hqe.symm))
    (by rw [hσ₀]; exact (InfinityCat.isInvertibleEdge_iff_edge _).1 (hΦ _))
    (hτ₂.trans hlv.symm) h
  exact ⟨x₀, e₀, he₀.trans hτ₀, hu⟩

/-- **The arrow of a Koszul chart over the models**, universal along the section. -/
theorem exists_koszulChartArrow
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ : IsInvertibleTransformation Φ) {X U V : Prestack k} {p : V ⟶ X} {f : X ⟶ V}
    {g : U ⟶ V} (K : Prestack.KoszulChart p f g) {v : V.points _⦋0⦌} (lv : Edge K.v v)
    (hlv : V.proj.app _ lv.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp K.B))) (𝟙 Δ[1]) ≫ Φ)) :
    ∃ (x₀ : X.points _⦋0⦌) (e₀ : Edge v ((Prestack.Hom.points f).app _ x₀)),
      IsOverArrow (modelPoints k) V.proj
        ((modelFunctor k).map (CommDGAlgCat.ofAlgebraMap K.eps.hom)) e₀ ∧
      IsUniversalArrow (Prestack.Hom.points f) e₀ := by
  obtain ⟨q, hq, -, hqe⟩ := K.exists_initial
  exact exists_modelArrow Φ hΦ₀ hΦ₁ hΦ K.eps f hq
    ((congrArg (V.proj.app (op ⦋1⦌)) hqe).trans (K.e_over.trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))))
    lv hlv

end DerivedGeometry.SupportConditions

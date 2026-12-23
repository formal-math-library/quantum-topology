import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.LeftFibration
import Canon.Lemmas.ComplementaryLemmas.RelativeMappingSpace.Values
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassifyingFunctor
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall

/-!
# The relative mapping space as a functor to spaces

Let `X`, `Y : C ⟶ M` be functors, where `C` is small and `M` is locally small.  The fibre of the
relative mapping space over `c` is the space of transformations between the restrictions of `X` and
`Y` to the arrows that start at `c`, so it is essentially small, and the relative mapping space is
classified by a functor to spaces.

## Main result

* `ComplementaryLemmas.RelativeMappingSpace.exists_isClassifiedBySpaces_proj`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.RelativeMappingSpace

variable {C M Z Z' : SSet.{u}} (c : C _⦋0⦌)

/-- The arrows that start at `c`. -/
abbrev arrowsAt : SSet.{u} :=
  arrowsFrom (SSet.const c : Δ[0] ⟶ C)

/-- A transformation on the arrows that start at `c`, with a parameter, as one on the arrows that
start in a constant family. -/
def toConstantFamily (f : Z ⟶ C) (hf : f = SSet.const c) :
    arrowsFrom f ⊗ Δ[1] ⟶ arrowsAt c ⊗ (Δ[1] ⊗ Z) where
  app k := ↾fun p ↦ (⟨((stdSimplex.isTerminalObj₀.from Z).app k p.1.1.1, p.1.1.2), by
    subst hf; exact p.1.2⟩, p.2, p.1.1.1)

/-- The arrows that start at `c`, as arrows that start at the points of a constant family. -/
def ofConstantFamily (f : Z ⟶ C) (hf : f = SSet.const c) :
    arrowsAt c ⊗ (Δ[1] ⊗ Z) ⟶ arrowsFrom f ⊗ Δ[1] where
  app _ := ↾fun q ↦ (⟨(q.2.2, q.1.1.2), by subst hf; exact q.1.2⟩, q.2.1)

variable {X Y : C ⟶ M}

theorem exists_transformationMap_eq_transformation {l : Z ⟶ relativeMappingSpace X Y} {f : Z ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) (hf : f = SSet.const c) :
    ∃ k : Z ⟶ homSpace ((ihom (arrowsAt c)).obj M)
      (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ X))
      (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ Y)),
      transformationMap k = ofConstantFamily c f hf ≫ transformation hl := by
  refine exists_transformationMap_eq _ ?_ ?_
  · rw [homOfVertex_diagramVertex_eq]
    ext k ⟨a, z⟩
    exact congrArg (fun φ : arrowsFrom f ⟶ M ↦ φ.app k ⟨(z, a.1.2), by subst hf; exact a.2⟩)
      (ι₀_transformation hl)
  · rw [homOfVertex_diagramVertex_eq]
    ext k ⟨a, z⟩
    exact congrArg (fun φ : arrowsFrom f ⟶ M ↦ φ.app k ⟨(z, a.1.2), by subst hf; exact a.2⟩)
      (ι₁_transformation hl)

/-- **The values of the relative mapping space** are the spaces of transformations between the
restrictions to the arrows that start at a vertex. -/
theorem nonempty_iso_fibre :
    Nonempty ((fibre (relativeMappingSpace.proj X Y) c : SSet.{u}) ≅
      homSpace ((ihom (arrowsAt c)).obj M)
        (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ X))
        (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ Y))) := by
  let F := fibre (relativeMappingSpace.proj X Y) c
  have hF : F.ι ≫ relativeMappingSpace.proj X Y = SSet.const c := fibre_ι_comp _ _
  obtain ⟨i, hi⟩ := exists_transformationMap_eq_transformation c hF rfl
  let H := homSpace ((ihom (arrowsAt c)).obj M)
    (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ X))
    (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ Y))
  let θ : arrowsFrom (SSet.const c : H ⟶ C) ⊗ Δ[1] ⟶ M :=
    toConstantFamily c _ rfl ≫ transformationMap (𝟙 H)
  have h₀ : ι₀ ≫ θ = arrowsFrom.target (SSet.const c) ≫ X := by
    have h := transformationMap_zero (𝟙 H)
    rw [homOfVertex_diagramVertex_eq] at h
    ext k p
    exact congrArg (fun φ : arrowsAt c ⊗ H ⟶ M ↦
      φ.app k (⟨((stdSimplex.isTerminalObj₀.from H).app k p.1.1, p.1.2), p.2⟩, p.1.1)) h
  have h₁ : ι₁ ≫ θ = arrowsFrom.target (SSet.const c) ≫ Y := by
    have h := transformationMap_one (𝟙 H)
    rw [homOfVertex_diagramVertex_eq] at h
    ext k p
    exact congrArg (fun φ : arrowsAt c ⊗ H ⟶ M ↦
      φ.app k (⟨((stdSimplex.isTerminalObj₀.from H).app k p.1.1, p.1.2), p.2⟩, p.1.1)) h
  have hr := ofTransformation_proj θ h₀ h₁
  let r : H ⟶ F := Subcomplex.lift (ofTransformation θ h₀ h₁) (range_le_fibre _ _ _ hr)
  refine ⟨⟨i, r, ?_, ?_⟩⟩
  · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine comp_ofTransformation θ i h₀ h₁ (hF.trans (SSet.comp_const _ _).symm) ?_
    have h : arrowsAt c ◁ Δ[1] ◁ i ≫ transformationMap (𝟙 H) =
        ofConstantFamily c _ rfl ≫ transformation hF := by
      rw [← transformationMap_comp, Category.comp_id, hi]
    ext k p
    exact congrArg (fun φ : arrowsAt c ⊗ (Δ[1] ⊗ F) ⟶ M ↦ φ.app k
      (⟨((stdSimplex.isTerminalObj₀.from F).app k p.1.1.1, p.1.1.2), p.1.2⟩, p.2, p.1.1.1)) h
  · refine transformationMap_injective ?_
    rw [transformationMap_comp, hi]
    ext k ⟨a, s, x⟩
    refine (congrArg (fun φ : arrowsFrom (SSet.const c : H ⟶ C) ⊗ Δ[1] ⟶ M ↦
      φ.app k (⟨(x, a.1.2), a.2⟩, s)) (transformation_ofTransformation θ h₀ h₁)).trans ?_
    refine congrArg (fun b ↦ (transformationMap (𝟙 H)).app k (b, s, x)) ?_
    exact Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _) rfl)

/-- The arrows that start at a vertex of a small simplicial set form small sets. -/
theorem small_arrowsAt (hC : ∀ d, Small.{w} (C.obj d)) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((arrowsAt c).obj d) := by
  have (e : SimplexCategoryᵒᵖ) : Small.{w} ((stdSimplex.obj d.unop ⊗ Δ[1] : SSet.{u}).obj e) := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    have : Small.{w} ((Δ[1] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    have : Small.{w} ((Δ[n] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    exact small_prod (α := (Δ[n] : SSet.{u}) _⦋m⦌) (β := (Δ[1] : SSet.{u}) _⦋m⦌)
  have := small_hom this hC
  refine small_of_injective (β := (stdSimplex.obj d.unop ⊗ Δ[1] : SSet.{u}) ⟶ C)
    (f := fun p : (arrowsAt c).obj d ↦ p.1.2) fun p q h ↦ Subtype.ext (Prod.ext ?_ h)
  exact SSet.stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The fibres of the relative mapping space are essentially small. -/
theorem hasSmallCells_fibre_proj [Quasicategory M] (hC : ∀ d, Small.{w} (C.obj d))
    (hM : HasSmallFillers.{w} M) :
    HasSmallCells.{w} (fibre (relativeMappingSpace.proj X Y) c : SSet.{u}) := by
  obtain ⟨e⟩ := nonempty_iso_fibre (X := X) (Y := Y) c
  obtain ⟨W, hW, φ, hφ⟩ := exists_small_homSpace_functors_of_hasSmallFillers
    (small_arrowsAt c hC) hM (diagramVertex (arrowsFrom.target (SSet.const c) ≫ X))
    (diagramVertex (arrowsFrom.target (SSet.const c) ≫ Y))
  have := kanComplex_homSpace_of_quasicategory
    (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ X))
    (diagramVertex (arrowsFrom.target (SSet.const c : Δ[0] ⟶ C) ≫ Y))
  exact LanglandsSpectral.hasSmallCells_of_iso e (hasSmallCells_of_isWeakEquivalence hW φ hφ)

/-- **The relative mapping space of two functors from a small infinity-category to a locally small
one is classified by a functor to spaces.** -/
theorem exists_isClassifiedBySpaces_proj {C M : SSet.{w + 1}} [Quasicategory C] [Quasicategory M]
    (hC : ∀ d, Small.{w} (C.obj d)) (hM : HasSmallFillers.{w} M) (X Y : C ⟶ M) :
    ∃ F : C ⟶ kanComplexNerve.{w},
      InfinityFoundations.IsClassifiedBySpaces (relativeMappingSpace.proj X Y) F :=
  LeftFibration.exists_isClassifiedBySpaces (leftFibrations_proj X Y) fun c ↦
    hasSmallCells_fibre_proj c hC hM

end ComplementaryLemmas.RelativeMappingSpace

end

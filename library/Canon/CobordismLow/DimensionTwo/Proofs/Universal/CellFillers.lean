import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainPins
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.HomotopyMonomorphism
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Fillers of a square and cells of the pinned space

In a bisimplicial space, Segal in both directions, let a square at level `(1, 1)` have prescribed
sides, and pin its two sides in the second direction.  A filler then has exactly one lift to the
pinned space, and sending it to the class of this lift is a weak equivalence from the space of
fillers to the space of arrows between the pinned horizontal sides.

## Main definitions

* `CobordismLow.DimensionTwo.DualPart.squareColumns`, `squareRows`, `edgeVertices`,
  `columnVertices`: the sides of a square and their corners.

## Main results

* `CobordismLow.DimensionTwo.DualPart.isPullback_pinned_columns`: a pinned square is a square with
  pins of two sides.
* `CobordismLow.DimensionTwo.DualPart.exists_isWeakEquivalence_fillerCell`,
  `exists_bijective_fillerCell`: the comparison, on spaces and on components.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismLow.DimensionTwo.DualPart

/-- The product of two pullback squares. -/
theorem isPullback_tensorHom {P A B S P' A' B' S' : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ S} {g : B ⟶ S} {a' : P' ⟶ A'} {b' : P' ⟶ B'} {f' : A' ⟶ S'} {g' : B' ⟶ S'}
    (h : IsPullback a b f g) (h' : IsPullback a' b' f' g') :
    IsPullback (a ⊗ₘ a') (b ⊗ₘ b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  have w : (a ⊗ₘ a') ≫ (f ⊗ₘ f') = (b ⊗ₘ b') ≫ (g ⊗ₘ g') := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.w, h'.w]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift
    (h.lift (s.fst ≫ fst _ _) (s.snd ≫ fst _ _) (by simpa using s.condition =≫ fst _ _))
    (h'.lift (s.fst ≫ snd _ _) (s.snd ≫ snd _ _) (by simpa using s.condition =≫ snd _ _)))
    (fun s ↦ by ext : 1 <;> simp) (fun s ↦ by ext : 1 <;> simp) fun s m h₁ h₂ ↦ ?_⟩⟩
  ext : 1
  · refine h.hom_ext ?_ ?_ <;> simp [← h₁, ← h₂]
  · refine h'.hom_ext ?_ ?_ <;> simp [← h₁, ← h₂]

/-- Maps from a simplex to a discrete simplicial set which agree on a horn are equal. -/
theorem discrete_hom_ext_horn {S : Type u} {n : ℕ} (i : Fin (n + 2))
    {a b : Δ[n + 1] ⟶ discrete.obj S}
    (h : (SSet.horn.{u} (n + 1) i).ι ≫ a = (SSet.horn.{u} (n + 1) i).ι ≫ b) : a = b := by
  obtain ⟨j, hj⟩ := exists_ne i
  have e := congrArg (fun t ↦ t.app _ (SSet.horn.face i j hj)) h
  refine SSet.yonedaEquiv.injective ?_
  exact (discrete_app_map a (SimplexCategory.δ j).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))).symm.trans
    (e.trans (discrete_app_map b (SimplexCategory.δ j).op (SSet.stdSimplex.objEquiv.symm (𝟙 _))))

/-- The diagonal of a product of two discrete simplicial sets is a Kan fibration. -/
theorem fibration_diag_discrete (S : Type u) :
    Fibration (lift (𝟙 _) (𝟙 _) : discrete.obj S ⊗ discrete.obj S ⟶
      (discrete.obj S ⊗ discrete.obj S) ⊗ (discrete.obj S ⊗ discrete.obj S)) := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]
  intro _ _ _ hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {t g} sq ↦ ⟨⟨{ l := g ≫ fst _ _, fac_left := ?_, fac_right := ?_ }⟩⟩⟩
  · simpa using (sq.w =≫ fst _ _).symm
  · have h := sq.w
    ext : 1
    · simp
    · refine Eq.trans (Category.assoc _ _ _) ?_
      rw [lift_snd, Category.comp_id]
      ext : 1 <;> refine discrete_hom_ext_horn i ?_ <;>
        simp only [← Category.assoc, ← h] <;> simp

/-- The two sides of a square in the second direction. -/
noncomputable abbrev squareColumns (W : SimplicialObject (SimplicialObject SSet.{u}))
    (b : SimplexCategoryᵒᵖ) :
    (W.obj (op ⦋1⦌)).obj b ⟶ (W _⦋0⦌).obj b ⊗ (W _⦋0⦌).obj b :=
  lift (vertexApp W (op ⦋1⦌) b (0 : Fin 2)) (vertexApp W (op ⦋1⦌) b (1 : Fin 2))

/-- The two sides of a square in the first direction. -/
noncomputable abbrev squareRows (W : SimplicialObject (SimplicialObject SSet.{u})) :
    (W _⦋1⦌) _⦋1⦌ ⟶ (W _⦋1⦌) _⦋0⦌ ⊗ (W _⦋1⦌) _⦋0⦌ :=
  lift ((W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The corners of two edges in the first direction. -/
noncomputable abbrev edgeVertices (W : SimplicialObject (SimplicialObject SSet.{u})) :
    (W _⦋1⦌) _⦋0⦌ ⊗ (W _⦋1⦌) _⦋0⦌ ⟶
      ((W _⦋0⦌) _⦋0⦌ ⊗ (W _⦋0⦌) _⦋0⦌) ⊗ ((W _⦋0⦌) _⦋0⦌ ⊗ (W _⦋0⦌) _⦋0⦌) :=
  squareColumns W (op ⦋0⦌) ⊗ₘ squareColumns W (op ⦋0⦌)

/-- The corners of two edges in the second direction, in the same order. -/
noncomputable abbrev columnVertices (W : SimplicialObject (SimplicialObject SSet.{u})) :
    (W _⦋0⦌) _⦋1⦌ ⊗ (W _⦋0⦌) _⦋1⦌ ⟶
      ((W _⦋0⦌) _⦋0⦌ ⊗ (W _⦋0⦌) _⦋0⦌) ⊗ ((W _⦋0⦌) _⦋0⦌ ⊗ (W _⦋0⦌) _⦋0⦌) :=
  lift ((W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ⊗ₘ
      (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ⊗ₘ
      (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The two ways to the corners of a square agree. -/
theorem squareRows_edgeVertices (W : SimplicialObject (SimplicialObject SSet.{u})) :
    squareRows W ≫ edgeVertices W = squareColumns W (op ⦋1⦌) ≫ columnVertices W := by
  have h : ∀ (v : Fin 2) (i : Fin 2),
      (W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫ vertexApp W (op ⦋1⦌) (op ⦋0⦌) v =
        vertexApp W (op ⦋1⦌) (op ⦋1⦌) v ≫
          (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op := fun v i ↦
    (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).naturality _
  ext : 2 <;> simp [h]

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The pins of the two sides give a pinned square. -/
theorem isPullback_pinned_columns (b : SimplexCategoryᵒᵖ) :
    IsPullback (((pinnedι Y).app (op ⦋1⦌)).app b) (squareColumns (pinned Y) b) (squareColumns Y b)
      (((pinnedι Y).app (op ⦋0⦌)).app b ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app b) := by
  have w : ((pinnedι Y).app (op ⦋1⦌)).app b ≫ squareColumns Y b =
      squareColumns (pinned Y) b ≫
        (((pinnedι Y).app (op ⦋0⦌)).app b ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app b) := by
    ext : 1 <;> simp
  have hl : ∀ s : PullbackCone (squareColumns Y b)
      (((pinnedι Y).app (op ⦋0⦌)).app b ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app b),
      ∃ φ : s.pt ⟶ ((pinned Y).obj (op ⦋1⦌)).obj b,
        φ ≫ ((pinnedι Y).app (op ⦋1⦌)).app b = s.fst ∧
          φ ≫ squareColumns (pinned Y) b = s.snd := fun s ↦ by
    obtain ⟨φ, h, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := b) s.fst
      (![s.snd ≫ fst _ _, s.snd ≫ snd _ _] :
        Fin 2 → (s.pt ⟶ ((pinned Y) _⦋0⦌).obj b)) fun v ↦ by
        fin_cases v
        · simpa using (s.condition =≫ fst _ _).symm
        · simpa using (s.condition =≫ snd _ _).symm
    refine ⟨φ, h, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · simpa using hv (0 : Fin 2)
    · simpa using hv (1 : Fin 2)
  choose φ h₁ h₂ using hl
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ φ h₁ h₂ fun s m e₁ e₂ ↦
    pinned_hom_ext (e₁.trans (h₁ s).symm) fun v ↦ ?_⟩⟩
  have e := e₂.trans (h₂ s).symm
  fin_cases v
  · simpa using e =≫ fst _ _
  · simpa using e =≫ snd _ _

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows in
/-- Forgetting pins is a Kan fibration. -/
theorem fibration_pinnedι_app (a b : SimplexCategoryᵒᵖ) :
    Fibration (((pinnedι Y).app a).app b) := by
  have := (hrows (op ⦋0⦌)).kanComplex_obj b
  have := kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  exact @fibration_hoPullback_fst _ _ _ (((vertexLeg Y).app a).app b) (((markLeg Y).app a).app b)
    (@kanComplex_vertexPower _ _ (discrete_kanComplex (levelPoint Y 0))) this

include hrows in
/-- Two sides in the second direction are determined by their corners up to homotopy. -/
theorem isHomotopyPullback_diag_columnVertices :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (columnVertices (pinned Y)) (columnVertices (pinned Y)) := by
  let D := discrete.{u}.obj (levelPoint Y 0)
  let σ := pinnedMark Y
  have hP := fun b ↦ (isSegalSpace_pinned_row hrows (op ⦋0⦌)).kanComplex_obj b
  have := hP (op ⦋0⦌)
  have := hP (op ⦋1⦌)
  have : SSet.KanComplex D := discrete_kanComplex _
  have := kanComplex_tensor D D
  have := kanComplex_tensor (((pinned Y) _⦋0⦌) _⦋0⦌) (((pinned Y) _⦋0⦌) _⦋0⦌)
  have := kanComplex_tensor (((pinned Y) _⦋0⦌) _⦋1⦌) (((pinned Y) _⦋0⦌) _⦋1⦌)
  have := kanComplex_tensor (D ⊗ D) (D ⊗ D)
  have := kanComplex_tensor (((pinned Y) _⦋0⦌) _⦋0⦌ ⊗ ((pinned Y) _⦋0⦌) _⦋0⦌)
    (((pinned Y) _⦋0⦌) _⦋0⦌ ⊗ ((pinned Y) _⦋0⦌) _⦋0⦌)
  let diag : D ⊗ D ⟶ (D ⊗ D) ⊗ (D ⊗ D) := lift (𝟙 _) (𝟙 _)
  have hw := fun b ↦ isWeakEquivalence_pinnedMark (Y := Y) hrows b
  refine (isHomotopyPullback_diag_iff_of_isWeakEquivalence
    (α := σ.app (op ⦋1⦌) ⊗ₘ σ.app (op ⦋1⦌))
    (γ := (σ.app (op ⦋0⦌) ⊗ₘ σ.app (op ⦋0⦌)) ⊗ₘ (σ.app (op ⦋0⦌) ⊗ₘ σ.app (op ⦋0⦌)))
    (f' := diag) (isWeakEquivalence_tensorHom_of_kanComplex (hw _) (hw _))
    (isWeakEquivalence_tensorHom_of_kanComplex
      (isWeakEquivalence_tensorHom_of_kanComplex (hw _) (hw _))
      (isWeakEquivalence_tensorHom_of_kanComplex (hw _) (hw _))) ?_).2 ?_
  · have h : ∀ i : Fin 2, (pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
        σ.app (op ⦋0⦌) = σ.app (op ⦋1⦌) := fun i ↦
      (σ.naturality _).trans (Category.comp_id _)
    ext : 2 <;> simp [diag, D, h]
  · have : Mono diag := SplitMono.mono (⟨fst _ _, by simp [diag]⟩ : SplitMono diag)
    have : Fibration diag := fibration_diag_discrete _
    exact isHomotopyPullback_diag_of_mono diag

/-- Over a homotopy monomorphism a homotopy pullback is a homotopy monomorphism. -/
theorem isHomotopyPullback_diag_of_isHomotopyPullback {P A B S : SSet.{u}} {γ : P ⟶ A}
    {π : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (h : IsHomotopyPullback γ π f g)
    (hg : IsHomotopyPullback (𝟙 B) (𝟙 B) g g) : IsHomotopyPullback (𝟙 P) (𝟙 P) γ γ := by
  refine (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 h) rfl).2 ?_
  rw [Category.id_comp, h.w]
  have := IsHomotopyPullback.paste
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_id π)) hg
  rwa [Category.comp_id] at this

/-- Forgetting pins commutes with the two rows of a square. -/
theorem squareRows_pinnedι :
    ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) ≫ squareRows Y = squareRows (pinned Y) ≫
      (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  have hn : ∀ i : Fin 2, ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) ≫
      (Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
        (pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
          ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) := fun i ↦
    (((pinnedι Y).app (op ⦋1⦌)).naturality _).symm
  ext : 1
  · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
    exact hn 0
  · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
    exact hn 1

/-- Forgetting pins commutes with the corners of two sides in the second direction. -/
theorem columnVertices_pinnedι :
    columnVertices (pinned Y) ≫
        ((((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)) ⊗ₘ
          (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))) =
      (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)) ≫
        columnVertices Y := by
  have hn : ∀ i : Fin 2, (pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) = ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) ≫
        (Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op := fun i ↦
    ((pinnedι Y).app (op ⦋0⦌)).naturality _
  ext : 2 <;> simp [hn]

include hrows in
/-- The pinned boundaries map to the pinned sides in the first direction by a homotopy
monomorphism. -/
theorem exists_pinnedBoundary_rows {K : SSet.{u}} [SSet.KanComplex K]
    {h : K ⟶ (Y _⦋1⦌) _⦋0⦌ ⊗ (Y _⦋1⦌) _⦋0⦌} {v : K ⟶ (Y _⦋0⦌) _⦋1⦌ ⊗ (Y _⦋0⦌) _⦋1⦌}
    (hK : IsHomotopyPullback h v (edgeVertices Y) (columnVertices Y)) :
    ∃ γ : pullback v (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
        ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)) ⟶
          (pinned Y _⦋1⦌) _⦋0⦌ ⊗ (pinned Y _⦋1⦌) _⦋0⦌,
      γ ≫ (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) =
          pullback.fst _ _ ≫ h ∧
        γ ≫ edgeVertices (pinned Y) = pullback.snd _ _ ≫ columnVertices (pinned Y) ∧
          IsHomotopyPullback (𝟙 _) (𝟙 _) γ γ := by
  let ιh := ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)
  let ι₀ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)
  let ι₁ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)
  have kP := fun a b ↦ (isSegalSpace_pinned_row hrows a).kanComplex_obj b
  have kY := fun a b ↦ (hrows a).kanComplex_obj b
  have := kanComplex_tensor ((Y _⦋1⦌) _⦋0⦌) ((Y _⦋1⦌) _⦋0⦌)
  have := kanComplex_tensor ((Y _⦋0⦌) _⦋1⦌) ((Y _⦋0⦌) _⦋1⦌)
  have := kanComplex_tensor ((pinned Y _⦋0⦌) _⦋1⦌) ((pinned Y _⦋0⦌) _⦋1⦌)
  have := kanComplex_tensor ((Y _⦋0⦌) _⦋0⦌) ((Y _⦋0⦌) _⦋0⦌)
  have := kanComplex_tensor ((pinned Y _⦋0⦌) _⦋0⦌) ((pinned Y _⦋0⦌) _⦋0⦌)
  have := kanComplex_tensor ((Y _⦋0⦌) _⦋0⦌ ⊗ (Y _⦋0⦌) _⦋0⦌) ((Y _⦋0⦌) _⦋0⦌ ⊗ (Y _⦋0⦌) _⦋0⦌)
  have := kanComplex_tensor ((pinned Y _⦋0⦌) _⦋0⦌ ⊗ (pinned Y _⦋0⦌) _⦋0⦌)
    ((pinned Y _⦋0⦌) _⦋0⦌ ⊗ (pinned Y _⦋0⦌) _⦋0⦌)
  have : Fibration ι₀ := fibration_pinnedι_app hrows _ _
  have : Fibration ι₁ := fibration_pinnedι_app hrows _ _
  have := fibration_tensorHom ι₀ ι₀
  have := fibration_tensorHom ι₁ ι₁
  have := fibration_tensorHom (ι₀ ⊗ₘ ι₀) (ι₀ ⊗ₘ ι₀)
  -- the pinned boundary
  let B := pullback v (ι₁ ⊗ₘ ι₁)
  let πK : B ⟶ K := pullback.fst _ _
  let πc : B ⟶ (pinned Y _⦋0⦌) _⦋1⦌ ⊗ (pinned Y _⦋0⦌) _⦋1⦌ := pullback.snd _ _
  have sB : IsPullback πK πc v (ι₁ ⊗ₘ ι₁) := IsPullback.of_hasPullback _ _
  have : Fibration πK := fibration_of_isPullback sB.flip
  have sS : IsPullback ιh (edgeVertices (pinned Y)) (edgeVertices Y)
      ((ι₀ ⊗ₘ ι₀) ⊗ₘ (ι₀ ⊗ₘ ι₀)) :=
    isPullback_tensorHom (isPullback_pinned_columns _) (isPullback_pinned_columns _)
  have hcv : columnVertices (pinned Y) ≫ ((ι₀ ⊗ₘ ι₀) ⊗ₘ (ι₀ ⊗ₘ ι₀)) =
      (ι₁ ⊗ₘ ι₁) ≫ columnVertices Y := columnVertices_pinnedι
  let γ : B ⟶ (pinned Y _⦋1⦌) _⦋0⦌ ⊗ (pinned Y _⦋1⦌) _⦋0⦌ :=
    sS.lift (πK ≫ h) (πc ≫ columnVertices (pinned Y))
      (by rw [Category.assoc, hK.w, reassoc_of% sB.w, Category.assoc, hcv])
  have hγ : IsHomotopyPullback γ πc (edgeVertices (pinned Y)) (columnVertices (pinned Y)) := by
    refine (isHomotopyPullback_paste_iff (isHomotopyPullback_of_isPullback_of_fibration sS)
      (sS.lift_snd _ _ _)).2 ?_
    rw [sS.lift_fst, hcv]
    exact (isHomotopyPullback_of_isPullback_of_fibration sB).paste hK
  have hmono : IsHomotopyPullback (𝟙 B) (𝟙 B) γ γ :=
    isHomotopyPullback_diag_of_isHomotopyPullback hγ (isHomotopyPullback_diag_columnVertices hrows)
  exact ⟨γ, sS.lift_fst _ _ _, sS.lift_snd _ _ _, hmono⟩

include hrows in
/-- The lifts of the fillers with the given pins form a homotopy fibre of the pinned squares over
the pinned sides in the first direction. -/
theorem exists_isHomotopyPullback_fillers {K : SSet.{u}} [SSet.KanComplex K]
    {h : K ⟶ (Y _⦋1⦌) _⦋0⦌ ⊗ (Y _⦋1⦌) _⦋0⦌} {v : K ⟶ (Y _⦋0⦌) _⦋1⦌ ⊗ (Y _⦋0⦌) _⦋1⦌}
    (hK : IsHomotopyPullback h v (edgeVertices Y) (columnVertices Y))
    (g : (Y _⦋1⦌) _⦋1⦌ ⟶ K) [Fibration g] (hgh : g ≫ h = squareRows Y)
    (hgv : g ≫ v = squareColumns Y (op ⦋1⦌)) (β : K _⦋0⦌)
    (c : ((pinned Y _⦋0⦌) _⦋1⦌ ⊗ (pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hc : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c = v.app _ β)
    (p : ((pinned Y _⦋1⦌) _⦋0⦌ ⊗ (pinned Y _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (he : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ p = h.app _ β)
    (hcorner : (edgeVertices (pinned Y)).app _ p = (columnVertices (pinned Y)).app _ c) :
    ∃ ψ : pullback g (SSet.const β : (Δ[0] : SSet.{u}) ⟶ K) ⟶ (pinned Y _⦋1⦌) _⦋1⦌,
      ψ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) = pullback.fst _ _ ∧
        ψ ≫ squareColumns (pinned Y) (op ⦋1⦌) = pullback.snd _ _ ≫ SSet.const c ∧
          IsHomotopyPullback ψ (pullback.snd _ _) (squareRows (pinned Y))
            (SSet.const (X := Δ[0]) p) := by
  let ιh := ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)
  let ι₀ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)
  let ι₁ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)
  have kP := fun a b ↦ (isSegalSpace_pinned_row hrows a).kanComplex_obj b
  have kY := fun a b ↦ (hrows a).kanComplex_obj b
  have := kanComplex_tensor ((Y _⦋0⦌) _⦋0⦌) ((Y _⦋0⦌) _⦋0⦌)
  have := kanComplex_tensor ((pinned Y _⦋0⦌) _⦋0⦌) ((pinned Y _⦋0⦌) _⦋0⦌)
  have : Fibration ι₀ := fibration_pinnedι_app hrows _ _
  have : Fibration ι₁ := fibration_pinnedι_app hrows _ _
  have := fibration_tensorHom ι₀ ι₀
  have := fibration_tensorHom ι₁ ι₁
  -- the pinned boundary
  let B := pullback v (ι₁ ⊗ₘ ι₁)
  let πK : B ⟶ K := pullback.fst _ _
  let πc : B ⟶ (pinned Y _⦋0⦌) _⦋1⦌ ⊗ (pinned Y _⦋0⦌) _⦋1⦌ := pullback.snd _ _
  have sB : IsPullback πK πc v (ι₁ ⊗ₘ ι₁) := IsPullback.of_hasPullback _ _
  have : Fibration πK := fibration_of_isPullback sB.flip
  have : SSet.KanComplex B := isFibrant_of_fibration πK
  have sS : IsPullback ιh (edgeVertices (pinned Y)) (edgeVertices Y)
      ((ι₀ ⊗ₘ ι₀) ⊗ₘ (ι₀ ⊗ₘ ι₀)) :=
    isPullback_tensorHom (isPullback_pinned_columns _) (isPullback_pinned_columns _)
  obtain ⟨γ, hγh, hγe, hmono⟩ := exists_pinnedBoundary_rows hrows hK
  -- the pinned squares over it
  let g' : (pinned Y _⦋1⦌) _⦋1⦌ ⟶ B :=
    pullback.lift (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) ≫ g)
      (squareColumns (pinned Y) (op ⦋1⦌))
      (by rw [Category.assoc, hgv]; exact (isPullback_pinned_columns _).w)
  have sA : IsPullback (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)) g' g πK :=
    IsPullback.of_bot (by rw [pullback.lift_snd, hgv]; exact isPullback_pinned_columns _)
      (pullback.lift_fst _ _ _).symm sB
  have : Fibration g' := fibration_of_isPullback sA
  let β' : (Δ[0] : SSet.{u}) ⟶ B := pullback.lift (SSet.const β) (SSet.const c)
    (by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const hc.symm)
  let F := pullback g (SSet.const β : (Δ[0] : SSet.{u}) ⟶ K)
  let ψ : F ⟶ (pinned Y _⦋1⦌) _⦋1⦌ := sA.lift (pullback.fst _ _) (pullback.snd _ _ ≫ β')
    (by rw [Category.assoc, pullback.lift_fst, pullback.condition])
  have sF : IsPullback ψ (pullback.snd g (SSet.const β)) g' β' :=
    IsPullback.of_right (by
      rw [sA.lift_fst, pullback.lift_fst]
      exact IsPullback.of_hasPullback _ _)
      (sA.lift_snd _ _ _) sA
  have := kanComplex_stdSimplex_zero.{u}
  have hpt : IsHomotopyPullback β' (𝟙 _) γ (β' ≫ γ) := by
    have := IsHomotopyPullback.paste
      ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_id β')) hmono
    rwa [Category.comp_id] at this
  have hF := (isHomotopyPullback_paste_vert_iff hpt sF.w).1
    (isHomotopyPullback_of_isPullback_of_fibration_left sF)
  have hr : g' ≫ γ = squareRows (pinned Y) := by
    refine sS.hom_ext ?_ ?_
    · rw [Category.assoc, hγh, pullback.lift_fst_assoc, Category.assoc, hgh]
      exact squareRows_pinnedι
    · rw [Category.assoc, hγe, pullback.lift_snd_assoc, squareRows_edgeVertices]
  have hb : β' ≫ γ = SSet.const (X := Δ[0]) p := by
    refine sS.hom_ext ?_ ?_
    · rw [Category.assoc, hγh, pullback.lift_fst_assoc, SSet.const_comp, SSet.const_comp, he]
    · rw [Category.assoc, hγe, pullback.lift_snd_assoc, SSet.const_comp, SSet.const_comp, hcorner]
  rw [Category.comp_id, hr, hb] at hF
  refine ⟨ψ, sA.lift_fst _ _ _, ?_, hF⟩
  have h := (sA.lift_snd (pullback.fst g (SSet.const β))
    (pullback.snd g (SSet.const β) ≫ β')
    (by rw [Category.assoc, pullback.lift_fst, pullback.condition])) =≫ pullback.snd _ _
  simp only [Category.assoc, g', β', pullback.lift_snd] at h
  exact h

include hrows in
/-- **Fillers and pinned cells.**  Let the sides of squares be parametrised by `K`.  The fillers
over a point of `K` map by a weak equivalence to the arrows between the pinned sides in the first
direction, a filler going to its lift with the given pins of the other sides. -/
theorem exists_isWeakEquivalence_fillerCell {K : SSet.{u}} [SSet.KanComplex K]
    {h : K ⟶ (Y _⦋1⦌) _⦋0⦌ ⊗ (Y _⦋1⦌) _⦋0⦌} {v : K ⟶ (Y _⦋0⦌) _⦋1⦌ ⊗ (Y _⦋0⦌) _⦋1⦌}
    (hK : IsHomotopyPullback h v (edgeVertices Y) (columnVertices Y))
    (g : (Y _⦋1⦌) _⦋1⦌ ⟶ K) [Fibration g] (hgh : g ≫ h = squareRows Y)
    (hgv : g ≫ v = squareColumns Y (op ⦋1⦌)) (β : K _⦋0⦌)
    (c : ((pinned Y _⦋0⦌) _⦋1⦌ ⊗ (pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hc : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c = v.app _ β)
    (p : ((pinned Y _⦋1⦌) _⦋0⦌ ⊗ (pinned Y _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (he : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ p = h.app _ β)
    (hcorner : (edgeVertices (pinned Y)).app _ p = (columnVertices (pinned Y)).app _ c) :
    ∃ φ : pullback g (SSet.const β : (Δ[0] : SSet.{u}) ⟶ K) ⟶
        HigherCat.mapSpace (pinned Y _⦋1⦌) p.1 p.2, IsWeakEquivalence φ ∧
      ∀ z (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
        (_ : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app _ k = (pullback.fst g _).app _ z)
        (_ : (squareColumns (pinned Y) (op ⦋1⦌)).app _ k = c)
        (hs : edgeSource (pinned Y _⦋1⦌) k = p.1) (ht : edgeTarget (pinned Y _⦋1⦌) k = p.2),
        φ.app _ z = HigherCat.mapSpace.point (pinned Y _⦋1⦌) k hs ht := by
  obtain ⟨ψ, hψ, hψc, hF⟩ :=
    exists_isHomotopyPullback_fillers hrows hK g hgh hgv β c hc p he hcorner
  have kP := (isSegalSpace_pinned_row (Y := Y) hrows (op ⦋1⦌))
  have := kP.kanComplex_obj (op ⦋1⦌)
  have := kP.kanComplex_obj (op ⦋0⦌)
  have := kanComplex_tensor ((pinned Y _⦋1⦌) _⦋0⦌) ((pinned Y _⦋1⦌) _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  refine ⟨hoPullback.lift hF.w, hF.isWeakEquivalence_lift, fun z k hk hkc hs ht ↦ ?_⟩
  have hz : ψ.app _ z = k := by
    refine eq_of_const_eq ((SSet.const_comp z ψ).symm.trans
      ((isPullback_pinned_columns _).hom_ext ?_ ?_))
    · rw [Category.assoc, hψ, SSet.const_comp, SSet.const_comp, hk]
    · rw [Category.assoc, hψc, SSet.comp_const, SSet.comp_const, SSet.const_comp, hkc]
  subst hz
  refine SSet.yonedaEquiv.symm.injective (((SSet.yonedaEquiv_symm_zero _).trans
    ((SSet.const_comp (X := Δ[0]) z _).symm.trans (hoPullback.comp_lift _ _))).trans
      (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm))
  exact hoPullback.lift_congr _ (SSet.const_comp _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

include hrows hcols in
/-- The components of the fillers are the cells between the pinned sides, a filler giving the
cell whose arrow is that of its lift. -/
theorem exists_bijective_fillerCell {K : SSet.{u}} [SSet.KanComplex K]
    {h : K ⟶ (Y _⦋1⦌) _⦋0⦌ ⊗ (Y _⦋1⦌) _⦋0⦌} {v : K ⟶ (Y _⦋0⦌) _⦋1⦌ ⊗ (Y _⦋0⦌) _⦋1⦌}
    (hK : IsHomotopyPullback h v (edgeVertices Y) (columnVertices Y))
    (g : (Y _⦋1⦌) _⦋1⦌ ⟶ K) [Fibration g] (hgh : g ≫ h = squareRows Y)
    (hgv : g ≫ v = squareColumns Y (op ⦋1⦌)) (β : K _⦋0⦌)
    (c : ((pinned Y _⦋0⦌) _⦋1⦌ ⊗ (pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hc : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c = v.app _ β)
    (p : ((pinned Y _⦋1⦌) _⦋0⦌ ⊗ (pinned Y _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (he : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ p = h.app _ β)
    (hcorner : (edgeVertices (pinned Y)).app _ p = (columnVertices (pinned Y)).app _ c) :
    ∃ θ : SSet.π₀ (pullback g (SSet.const β : (Δ[0] : SSet.{u}) ⟶ K) : SSet.{u}) →
        (isPinned_pinned hrows hcols).Cell (a := 1) p.1 p.2, Function.Bijective θ ∧
      ∀ z (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
        (_ : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app _ k = (pullback.fst g _).app _ z)
        (_ : (squareColumns (pinned Y) (op ⦋1⦌)).app _ k = c)
        (_ : edgeSource (pinned Y _⦋1⦌) k = p.1) (_ : edgeTarget (pinned Y _⦋1⦌) k = p.2),
        HoPoint.arrow (θ (SSet.π₀.mk z)) = HoArrow.ofEdge k := by
  obtain ⟨φ, hφ, h'⟩ :=
    exists_isWeakEquivalence_fillerCell hrows hK g hgh hgv β c hc p he hcorner
  refine ⟨fun x ↦ SSet.mapπ₀ φ x, hφ.bijective_mapπ₀, fun z k hk hkc hs ht ↦ ?_⟩
  change (⟨p.1, p.2, SSet.mapπ₀ φ (SSet.π₀.mk z)⟩ : HoArrow (pinned Y _⦋1⦌)) = _
  rw [SSet.mapπ₀_mk, h' z k hk hkc hs ht, HoArrow.mk_point_eq_ofEdge]

end CobordismLow.DimensionTwo.DualPart

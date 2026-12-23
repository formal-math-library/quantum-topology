import Canon.AlgebraicTopology.Quasicategory.Cosmos.TwoSided

namespace TwoSidedWidening

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory HomotopicalAlgebra InfinityCosmos

/-- The codiscrete category on two objects: exactly one morphism between any two objects. -/
def Toy : Type := Codiscrete (Fin 2)

/-- The category structure of `Toy`, that of `Codiscrete (Fin 2)`. -/
instance : Category.{0} Toy := inferInstanceAs (Category (Codiscrete (Fin 2)))

/-- The unique morphism between two objects of `Toy`. -/
def toyHom (X Y : Toy) : X ⟶ Y := Unit.unit

/-- Between two objects of `Toy` there is at most one morphism. -/
instance (X Y : Toy) : Subsingleton (X ⟶ Y) := inferInstanceAs (Subsingleton Unit)

/-- The first object of `Toy`. -/
def t₀ : Toy := Codiscrete.mk 0

/-- The second object of `Toy`. -/
def t₁ : Toy := Codiscrete.mk 1

/-- The two objects of `Toy` are distinct. -/
theorem t₁_ne_t₀ : t₁ ≠ t₀ := fun h ↦
  absurd (congrArg Codiscrete.as h) (by decide : (1 : Fin 2) ≠ 0)

/-- `Toy` enriched in simplicial sets, every functor space the point. -/
instance : EnrichedCategory SSet.{0} Toy where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

/-- Every functor space of `Toy` is the point. -/
def toyIsTerminal (X Y : Toy) : IsTerminal (X ⟶[SSet.{0}] Y) := isTerminalTensorUnit

/-- `Toy` as a simplicial category: the vertices of a functor space are its one morphism. -/
instance : SimplicialCategory Toy where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ toyHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ (toyIsTerminal _ _).hom_ext _ _⟩
  homEquiv_id _ := (toyIsTerminal _ _).hom_ext _ _
  homEquiv_comp _ _ := (toyIsTerminal _ _).hom_ext _ _

/-- In `Toy` every map is an isofibration. -/
instance : CategoryWithFibrations Toy := ⟨fun _ _ _ ↦ True⟩

/-- In `Toy` every map is an isofibration. -/
theorem fibration_toy {X Y : Toy} (f : X ⟶ Y) : Fibration f := ⟨trivial⟩

/-- The cotensor `A^U = A` in `Toy`. -/
def toyCotensor (U : SSet.{0}) (A : Toy) : EnrichedCotensor SSet.{0} U A where
  obj := A
  counit := toUnit _
  isIso_comparison X := isIso_of_isTerminal (toyIsTerminal X A)
    (IsTerminal.isTerminalObj (ihom U) _ (toyIsTerminal X A)) _

/-- In `Toy` every map is an equivalence: it induces a map of points on functor spaces. -/
theorem isEquivalence_toy {Q₁ Q₂ : Toy} (m : Q₁ ⟶ Q₂) : IsEquivalence m := fun Y ↦ by
  have h₁ : eHomWhiskerLeft SSet.{0} Y m ≫ (toyIsTerminal Y Q₁).from _ = 𝟙 _ :=
    (toyIsTerminal Y Q₁).hom_ext _ _
  have h₂ : (toyIsTerminal Y Q₁).from _ ≫ eHomWhiskerLeft SSet.{0} Y m = 𝟙 _ :=
    (toyIsTerminal Y Q₂).hom_ext _ _
  exact ⟨(toyIsTerminal Y Q₁).from _, by rw [h₁]; exact ⟨Iso.refl _⟩,
    by rw [h₂]; exact ⟨Iso.refl _⟩⟩

/-- In `Toy` every commutative square is a pullback. -/
theorem isPullback_toy {W X Y Z : Toy} (fst : W ⟶ X) (snd : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g :=
  ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun _ ↦ toyHom _ _)
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩

/-- A product of two points is terminal. -/
def isTerminalTensor {A B : SSet.{0}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun T ↦ lift (hA.from T) (hB.from T))
    (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _))

/-- A square of simplicial sets all four of whose corners are points is a pullback. -/
theorem isPullback_of_isTerminal {W X Y Z : SSet.{0}} (fst : W ⟶ X) (snd : W ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) (hW : IsTerminal W) (hX : IsTerminal X) (hY : IsTerminal Y)
    (hZ : IsTerminal Z) : IsPullback fst snd f g :=
  ⟨⟨hZ.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ hW.from s.pt)
    (fun _ ↦ hX.hom_ext _ _) (fun _ ↦ hY.hom_ext _ _) (fun _ _ _ _ ↦ hW.hom_ext _ _)⟩⟩

/-- In `Toy` every square of functor spaces is a comma square, all of them being points. -/
theorem isComma_toy {A B D E : Toy} (P : ArrowObject A) (f : B ⟶ A) (g : D ⟶ A)
    (φ : E ⟶ P.obj) (q₁ : E ⟶ D) (q₀ : E ⟶ B) : IsComma P f g φ q₁ q₀ := fun X =>
  isPullback_of_isTerminal _ _ _ _ (toyIsTerminal X _) (toyIsTerminal X _)
    (isTerminalTensor (toyIsTerminal X _) (toyIsTerminal X _))
    (isTerminalTensor (toyIsTerminal X _) (toyIsTerminal X _))

/-- The lifting data of `p` in `Toy`: arrow objects the cotensors, and the left comma. -/
def toyLeftComma {E B : Toy} (p : E ⟶ B) : LeftComma p where
  arrE := toyCotensor _ E
  arrB := toyCotensor _ B
  arrMap := toyHom _ _
  isCotensorMap := (toyIsTerminal _ _).hom_ext _ _
  dom_comm := Subsingleton.elim _ _
  cod_comm := Subsingleton.elim _ _
  obj := E
  φ := toyHom _ _
  q₁ := toyHom _ _
  q₀ := toyHom _ _
  isLeftRepresentation := isComma_toy _ _ _ _ _ _

/-- The lifting data of `p` in `Toy`: arrow objects the cotensors, and the right comma. -/
def toyRightComma {E B : Toy} (p : E ⟶ B) : RightComma p where
  arrE := toyCotensor _ E
  arrB := toyCotensor _ B
  arrMap := toyHom _ _
  isCotensorMap := (toyIsTerminal _ _).hom_ext _ _
  dom_comm := Subsingleton.elim _ _
  cod_comm := Subsingleton.elim _ _
  obj := E
  φ := toyHom _ _
  q₁ := toyHom _ _
  q₀ := toyHom _ _
  isRightRepresentation := isComma_toy _ _ _ _ _ _

/-- The right represented comma `Hom_A(A, y)` of a map `y : Y ⟶ A` of `Toy`, on the object `Y`,
with domain projection `y`. -/
def toyRepresentedComma {Y A : Toy} (y : Y ⟶ A) : RepresentedComma y where
  arr := toyCotensor _ A
  obj := Y
  φ := toyHom _ _
  leg := 𝟙 Y
  proj := y
  isRightRepresentation := isComma_toy _ _ _ _ _ _

/-- In `Toy` every configuration is a precomposition functor `α^*`, whatever the domains `X` of
`α` and `Y` of `y`: every square is a pullback and every arrow is cartesian. -/
theorem isPrecompositionFunctor_toy {X Y A Hw Hx : Toy} {y : Y ⟶ A} (R : RepresentedComma y)
    (L : RightComma R.proj) (α : X ⟶ L.arrB.obj) (ℓw : Hw ⟶ R.obj) (πw : Hw ⟶ X)
    (ℓx : Hx ⟶ R.obj) (πx : Hx ⟶ X) (αstar : Hx ⟶ Hw) :
    IsPrecompositionFunctor R L α ℓw πw ℓx πx αstar :=
  ⟨isPullback_toy _ _ _ _, isPullback_toy _ _ _ _, Subsingleton.elim _ _, toyHom _ _,
    ⟨fibration_toy _, fun _ _ _ _ _ _ _ m _ _ _ _ ↦ ⟨fibration_toy m, isEquivalence_toy m⟩⟩,
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- In `Toy` every configuration is a postcomposition functor `γ_*`, whatever the domains `X` of
`γ` and `Y` of `x`: every square is a comma and a pullback and every arrow is cocartesian. -/
theorem isPostcompositionFunctor_toy {X Y A H Hy Hz : Toy} (x : Y ⟶ A) (P : ArrowObject A)
    (φ : H ⟶ P.obj) (leg : H ⟶ Y) {p₁ : H ⟶ A} (L : LeftComma p₁) (γ : X ⟶ L.arrB.obj)
    (ℓy : Hy ⟶ H) (πy : Hy ⟶ X) (ℓz : Hz ⟶ H) (πz : Hz ⟶ X) (γstar : Hy ⟶ Hz) :
    IsPostcompositionFunctor x P φ leg L γ ℓy πy ℓz πz γstar :=
  ⟨isComma_toy _ _ _ _ _ _, isPullback_toy _ _ _ _, isPullback_toy _ _ _ _,
    Subsingleton.elim _ _, toyHom _ _,
    ⟨fibration_toy _, fun _ _ _ _ _ _ _ m _ _ _ _ ↦ ⟨fibration_toy m, isEquivalence_toy m⟩⟩,
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Widening witness for `α^*` (degenerate): in `Toy`, the 2-cell `α` has domain `X = t₀` and the
fixed functor `y : t₁ ⟶ t₀` has domain `Y = t₁`; the configuration is a precomposition functor,
and `t₁ ≠ t₀`, so `y` is not a functor out of the domain `X` of `α`, as the source asks. -/
theorem isPrecompositionFunctor_domain_ne :
    IsPrecompositionFunctor (X := t₀) (Y := t₁) (A := t₀) (Hw := t₀) (Hx := t₀)
        (toyRepresentedComma (toyHom t₁ t₀)) (toyRightComma (toyHom t₁ t₀)) (toyHom t₀ t₀)
        (toyHom t₀ t₁) (𝟙 t₀) (toyHom t₀ t₁) (𝟙 t₀) (𝟙 t₀) ∧
      t₁ ≠ t₀ :=
  ⟨isPrecompositionFunctor_toy _ _ _ _ _ _ _ _, t₁_ne_t₀⟩

/-- Widening witness for `γ_*` (degenerate): in `Toy`, the 2-cell `γ` has domain `X = t₀` and the
fixed functor `x : t₁ ⟶ t₀` has domain `Y = t₁`; the configuration is a postcomposition functor,
and `t₁ ≠ t₀`, so `x` is not a functor out of the domain `X` of `γ`, as the source asks. -/
theorem isPostcompositionFunctor_domain_ne :
    IsPostcompositionFunctor (X := t₀) (Y := t₁) (A := t₀) (H := t₀) (Hy := t₀) (Hz := t₀)
        (toyHom t₁ t₀) (toyCotensor _ t₀) (toyHom t₀ t₀) (toyHom t₀ t₁)
        (toyLeftComma (𝟙 t₀)) (toyHom t₀ t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) ∧
      t₁ ≠ t₀ :=
  ⟨isPostcompositionFunctor_toy _ _ _ _ _ _ _ _ _ _ _, t₁_ne_t₀⟩

/-- The printed case given back for `α^*`: in `Toy`, with `y : t₀ ⟶ t₀` out of the domain
`X = t₀` of `α`, the configuration is a precomposition functor. -/
theorem isPrecompositionFunctor_printed :
    IsPrecompositionFunctor (X := t₀) (Y := t₀) (A := t₀) (Hw := t₀) (Hx := t₀)
      (toyRepresentedComma (𝟙 t₀)) (toyRightComma (𝟙 t₀)) (toyHom t₀ t₀)
      (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) :=
  isPrecompositionFunctor_toy _ _ _ _ _ _ _ _

/-- The printed case given back for `γ_*`: in `Toy`, with `x : t₀ ⟶ t₀` out of the domain
`X = t₀` of `γ`, the configuration is a postcomposition functor. -/
theorem isPostcompositionFunctor_printed :
    IsPostcompositionFunctor (X := t₀) (Y := t₀) (A := t₀) (H := t₀) (Hy := t₀) (Hz := t₀)
      (𝟙 t₀) (toyCotensor _ t₀) (toyHom t₀ t₀) (𝟙 t₀)
      (toyLeftComma (𝟙 t₀)) (toyHom t₀ t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) (𝟙 t₀) :=
  isPostcompositionFunctor_toy _ _ _ _ _ _ _ _ _ _ _

end TwoSidedWidening

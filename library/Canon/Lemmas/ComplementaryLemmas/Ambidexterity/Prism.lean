import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Coherence
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Corresponds

/-!
# The comparisons of a square and of a prism

Let `q : C ⟶ X` be an inner fibration with pullback functors over the edges of `X`.  A square of
edges of `X`, with vertical sides `u` and `v`, gives an isomorphism `f^* ≫ u^* ≅ v^* ≫ f'^*`.
Two 2-simplices and three squares that are the faces of a prism in `X` have comparisons
`c^* ≅ b^* ≫ a^*` that correspond under the isomorphisms of the squares.

## Main definitions

* `ComplementaryLemmas.EdgeSquare`, `ComplementaryLemmas.EdgeSquare.iso`: squares of edges and their isomorphisms.
* `ComplementaryLemmas.IsEdgePrism`: 2-simplices and squares that are the faces of a prism.

## Main results

* `ComplementaryLemmas.IsEdgePrism.corresponds`: the comparisons of the ends of a prism correspond.
* `ComplementaryLemmas.EdgeSquare.corresponds_unit`: the comparisons of identity edges correspond.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace ComplementaryLemmas

/-- Three morphisms that compose to an identity cancel. -/
theorem comp_eq_of_eq_id {D : Type*} [Category D] {p r s t : D} {φ : p ⟶ r} {ψ : r ⟶ s} {χ : s ⟶ p}
    (h : φ ≫ ψ ≫ χ = 𝟙 p) (k : p ⟶ t) : φ ≫ ψ ≫ χ ≫ k = k := by
  simpa using h =≫ k

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatPrism (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

/-- The comparison `h^* ≅ f^* g^*` of a 2-simplex. -/
noncomputable def edgePullComp {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (τ : Edge.CompStruct f g h) (F : FiberAdjunction q f) (G : FiberAdjunction q g)
    (H : FiberAdjunction q h) : H.pull ≅ G.pull ≫ F.pull :=
  (exists_isPullbackComparison τ F G H).choose

/-- The comparison is the canonical one. -/
theorem isPullbackComparison_pullComp {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (τ : Edge.CompStruct f g h) (F : FiberAdjunction q f) (G : FiberAdjunction q g)
    (H : FiberAdjunction q h) : IsPullbackComparison τ F G H (edgePullComp τ F G H).hom :=
  (exists_isPullbackComparison τ F G H).choose_spec

/-- A square of edges, from `f'` to `f`, with its diagonal. -/
structure EdgeSquare {x' y' x y : X _⦋0⦌} (f' : Edge x' y') (f : Edge x y) (u : Edge x' x)
    (v : Edge y' y) where
  /-- The diagonal of the square. -/
  diag : Edge x' y
  /-- The triangle on `f'`. -/
  lower : Edge.CompStruct f' v diag
  /-- The triangle on `f`. -/
  upper : Edge.CompStruct u f diag

variable (G : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), FiberAdjunction q e)

/-- The isomorphism `f^* ≫ u^* ≅ v^* ≫ f'^*` of a square. -/
noncomputable def EdgeSquare.iso {x' y' x y : X _⦋0⦌} {f' : Edge x' y'} {f : Edge x y}
    {u : Edge x' x} {v : Edge y' y} (S : EdgeSquare f' f u v) (F' : FiberAdjunction q f')
    (F : FiberAdjunction q f) : F.pull ≫ (G u).pull ≅ (G v).pull ≫ F'.pull :=
  (edgePullComp S.upper (G u) F (G S.diag)).symm ≪≫ edgePullComp S.lower F' (G v) (G S.diag)

variable {x₀ x₁ x₂ x₀' x₁' x₂' : X _⦋0⦌} {a : Edge x₀ x₁} {b : Edge x₁ x₂} {c : Edge x₀ x₂}
  {a' : Edge x₀' x₁'} {b' : Edge x₁' x₂'} {c' : Edge x₀' x₂'} {w₀ : Edge x₀' x₀} {w₁ : Edge x₁' x₁}
  {w₂ : Edge x₂' x₂}

/-- Two 2-simplices and three squares are the faces of a *prism*. -/
def IsEdgePrism (κ' : Edge.CompStruct a' b' c') (κ : Edge.CompStruct a b c)
    (A : EdgeSquare a' a w₀ w₁) (B : EdgeSquare b' b w₁ w₂) (C : EdgeSquare c' c w₀ w₂) : Prop :=
  ∃ (s : Edge.CompStruct A.diag b C.diag) (t : Edge.CompStruct a' B.diag C.diag)
    (T₀ T₁ T₂ : X _⦋3⦌),
    (X.δ 0 T₀ = κ.simplex ∧ X.δ 1 T₀ = s.simplex ∧ X.δ 2 T₀ = C.upper.simplex ∧
      X.δ 3 T₀ = A.upper.simplex) ∧
    (X.δ 0 T₁ = B.upper.simplex ∧ X.δ 1 T₁ = s.simplex ∧ X.δ 2 T₁ = t.simplex ∧
      X.δ 3 T₁ = A.lower.simplex) ∧
    (X.δ 0 T₂ = B.lower.simplex ∧ X.δ 1 T₂ = C.lower.simplex ∧ X.δ 2 T₂ = t.simplex ∧
      X.δ 3 T₂ = κ'.simplex)

/-- **The comparisons of the ends of a prism correspond.** -/
theorem IsEdgePrism.corresponds [Quasicategory X] {κ' : Edge.CompStruct a' b' c'}
    {κ : Edge.CompStruct a b c}
    {A : EdgeSquare a' a w₀ w₁} {B : EdgeSquare b' b w₁ w₂} {C : EdgeSquare c' c w₀ w₂}
    (h : IsEdgePrism κ' κ A B C) (A₀ : FiberAdjunction q a') (A₁ : FiberAdjunction q a)
    (B₀ : FiberAdjunction q b') (B₁ : FiberAdjunction q b) (C₀ : FiberAdjunction q c')
    (C₁ : FiberAdjunction q c) :
    Corresponds (C.iso G C₀ C₁) (pasteIso (B.iso G B₀ B₁) (A.iso G A₀ A₁))
      (edgePullComp κ A₁ B₁ C₁).hom (edgePullComp κ' A₀ B₀ C₀).hom := by
  obtain ⟨s, t, T₀, T₁, T₂, ⟨h₀₀, h₀₁, h₀₂, h₀₃⟩, ⟨h₁₀, h₁₁, h₁₂, h₁₃⟩, h₂₀, h₂₁, h₂₂, h₂₃⟩ := h
  refine Corresponds.of_prism (s := (edgePullComp s (G A.diag) B₁ (G C.diag)).hom)
    (t := (edgePullComp t A₀ (G B.diag) (G C.diag)).hom) ?_ ?_ ?_
  · exact IsPullbackComparison.cocycle T₀ h₀₀ h₀₁ h₀₂ h₀₃ (isPullbackComparison_pullComp _ _ _ _)
      (isPullbackComparison_pullComp _ _ _ _) (isPullbackComparison_pullComp _ _ _ _)
      (isPullbackComparison_pullComp _ _ _ _)
  · exact IsPullbackComparison.cocycle T₁ h₁₀ h₁₁ h₁₂ h₁₃ (isPullbackComparison_pullComp _ _ _ _)
      (isPullbackComparison_pullComp _ _ _ _) (isPullbackComparison_pullComp _ _ _ _)
      (isPullbackComparison_pullComp _ _ _ _)
  · exact IsPullbackComparison.cocycle T₂ h₂₀ h₂₁ h₂₂ h₂₃ (isPullbackComparison_pullComp _ _ _ _)
      (isPullbackComparison_pullComp _ _ _ _) (isPullbackComparison_pullComp _ _ _ _)
      (isPullbackComparison_pullComp _ _ _ _)

/-- The canonical comparisons of the ends of a prism correspond. -/
theorem IsEdgePrism.corresponds_of [Quasicategory X] {κ' : Edge.CompStruct a' b' c'}
    {κ : Edge.CompStruct a b c}
    {A : EdgeSquare a' a w₀ w₁} {B : EdgeSquare b' b w₁ w₂} {C : EdgeSquare c' c w₀ w₂}
    (h : IsEdgePrism κ' κ A B C) {A₀ : FiberAdjunction q a'} {A₁ : FiberAdjunction q a}
    {B₀ : FiberAdjunction q b'} {B₁ : FiberAdjunction q b} {C₀ : FiberAdjunction q c'}
    {C₁ : FiberAdjunction q c} {φ : C₁.pull ⟶ B₁.pull ≫ A₁.pull} {φ' : C₀.pull ⟶ B₀.pull ≫ A₀.pull}
    (hφ : IsPullbackComparison κ A₁ B₁ C₁ φ) (hφ' : IsPullbackComparison κ' A₀ B₀ C₀ φ') :
    Corresponds (C.iso G C₀ C₁) (pasteIso (B.iso G B₀ B₁) (A.iso G A₀ A₁)) φ φ' := by
  rw [hφ.unique (isPullbackComparison_pullComp κ A₁ B₁ C₁),
    hφ'.unique (isPullbackComparison_pullComp κ' A₀ B₀ C₀)]
  exact h.corresponds G A₀ A₁ B₀ B₁ C₀ C₁

/-- The comparison `id^* ≅ id` of an identity edge. -/
noncomputable def edgePullUnit {x : X _⦋0⦌} (F : FiberAdjunction q (.id x)) : F.pull ≅ 𝟙 _ :=
  (exists_isPullbackUnit F).choose

/-- The comparison is the canonical one. -/
theorem isPullbackUnit_pullUnit {x : X _⦋0⦌} (F : FiberAdjunction q (.id x)) :
    IsPullbackUnit F (edgePullUnit F).hom :=
  (exists_isPullbackUnit F).choose_spec

/-- The degenerate square on an edge. -/
def EdgeSquare.refl {x' x : X _⦋0⦌} (u : Edge x' x) : EdgeSquare (.id x') (.id x) u u :=
  ⟨u, .idComp u, .compId u⟩

/-- The comparisons of the identities correspond under a degenerate square. -/
theorem EdgeSquare.corresponds_refl {x' x : X _⦋0⦌} (u : Edge x' x)
    (F' : FiberAdjunction q (.id x')) (F : FiberAdjunction q (.id x)) :
    Corresponds ((EdgeSquare.refl u).iso G F' F) (idSquare (G u).pull) (edgePullUnit F).hom
      (edgePullUnit F').hom := by
  have h₁ := (isPullbackComparison_pullComp (.compId u) (G u) F (G u)).comp_unit_left
    (isPullbackUnit_pullUnit F)
  have h₂ := (isPullbackComparison_pullComp (.idComp u) F' (G u) (G u)).comp_unit_right
    (isPullbackUnit_pullUnit F')
  exact Corresponds.of_unit h₁ h₂

/-- The comparisons of the identities correspond under a square of identities that a prism joins to
two degenerate squares. -/
theorem EdgeSquare.corresponds_unit [Quasicategory X] {x' x : X _⦋0⦌} {u : Edge x' x}
    {S : EdgeSquare (.id x') (.id x) u u}
    (h : IsEdgePrism (.idCompId x') (.idCompId x) (.refl u) (.refl u) S)
    (F' : FiberAdjunction q (.id x')) (F : FiberAdjunction q (.id x)) :
    Corresponds (S.iso G F' F) (idSquare (G u).pull) (edgePullUnit F).hom
      (edgePullUnit F').hom := by
  have key : ∀ {z : X _⦋0⦌} (F : FiberAdjunction q (.id z)),
      (edgePullComp (.idCompId z) F F F).hom ≫
        Bicategory.whiskerRight (edgePullUnit F).hom F.pull ≫ (Bicategory.leftUnitor _).hom ≫
          (edgePullUnit F).hom = (edgePullUnit F).hom := by
    intro z F
    have e : Edge.CompStruct.idCompId z = .compId (.id z) := by
      ext
      exact σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl z
    have := (isPullbackComparison_pullComp (.compId (.id z)) F F F).comp_unit_left
      (isPullbackUnit_pullUnit F)
    rw [e]
    exact comp_eq_of_eq_id this _
  have k := EdgeSquare.corresponds_refl G u F' F
  have := (h.corresponds G F' F F' F F' F).comp ((k.whiskerRight _).comp
    ((Corresponds.leftUnitor _).comp k))
  exact Eq.mp (congrArg₂ (Corresponds _ _) (key F) (key F')) this

end ComplementaryLemmas

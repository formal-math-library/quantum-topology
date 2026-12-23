import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

namespace SSet.BeckChevalleyMateExample

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
/-- The quasi-category `N(0 < 1)`, the nerve of the order `0 < 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def interval : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩

/-- The constant 1-cell of `N(0 < 1)` at the vertex `i`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def constAt (i : Fin 2) : interval ⟶ interval :=
  ObjectProperty.homMk (const (nerveEquiv.symm i))

/-- The mapping space `N(0 < 1)^{N(0 < 1)}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable abbrev mapSpace : SSet.{0} := (ihom interval.obj).obj interval.obj

/-- Evaluation of the mapping space at the vertex `0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def evalZero : mapSpace ⟶ interval.obj :=
  lift (const (nerveEquiv.symm (0 : Fin 2))) (𝟙 _) ≫ (ihom.ev interval.obj).app interval.obj

/-- The value at the vertex `0` of a vertex of the mapping space, an element of `Fin 2`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def value (s : mapSpace _⦋0⦌) : Fin 2 :=
  nerveEquiv (evalZero.app _ s)

/-- Along an edge of the mapping space the value at `0` does not go down.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
theorem value_le_of_edge {s t : mapSpace _⦋0⦌}
    (e : Truncated.Edge (X := (truncation 2).obj mapSpace) s t) : value s ≤ value t :=
  leOfHom (nerve.homEquiv (e.map ((truncation 2).map evalZero)))

/-- Along a morphism of the homotopy category of the mapping space the value at `0`
does not go down: the morphisms with this property form a multiplicative class holding the
classes of all edges.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
theorem value_le_of_hom {a b : ((truncation 2).obj mapSpace).HomotopyCategory} (φ : a ⟶ b) :
    value a.as.as ≤ value b.as.as := by
  let W : MorphismProperty ((truncation 2).obj mapSpace).HomotopyCategory :=
    fun a b _ => value a.as.as ≤ value b.as.as
  have : W.IsMultiplicative :=
    { id_mem := fun _ => le_refl _
      comp_mem := fun _ _ h₁ h₂ => le_trans h₁ h₂ }
  have hW : W = ⊤ := Truncated.HomotopyCategory.morphismProperty_eq_top fun e => value_le_of_edge e
  exact (hW ▸ trivial : W φ)

/-- The map `Δ¹ ⟶ X` of an edge `a ⟶ b` sends `0` to `a`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
theorem edge_app_zero {X : SSet.{0}} {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  obtain ⟨f, hf⟩ : ∃ f, e.edge = yonedaEquiv f := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  rw [hf, Equiv.symm_apply_apply, ← e.src_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_one_eq_const]
  rfl

/-- The map `Δ¹ ⟶ X` of an edge `a ⟶ b` sends `1` to `b`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
theorem edge_app_one {X : SSet.{0}} {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  obtain ⟨f, hf⟩ : ∃ f, e.edge = yonedaEquiv f := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  rw [hf, Equiv.symm_apply_apply, ← e.tgt_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_zero_eq_const]
  rfl

/-- The homotopy `N(0 < 1) × Δ¹ ⟶ N(0 < 1)` from `const 0` to `const 1`: the edge `0 ⟶ 1`,
constant along the first factor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def step : interval.obj ⊗ Δ[1] ⟶ interval.obj :=
  snd _ _ ≫ yonedaEquiv.symm (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge

/-- The homotopy `step` at the end `0` of `Δ¹` is the constant 1-cell at `0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
theorem step_end_zero :
    lift (𝟙 interval.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ step = (constAt 0).hom := by
  rw [step, ← Category.assoc, lift_snd, const_comp]
  exact congrArg const (edge_app_zero _)

/-- The homotopy `step` at the end `1` of `Δ¹` is the constant 1-cell at `1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
theorem step_end_one :
    lift (𝟙 interval.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ step = (constAt 1).hom := by
  rw [step, ← Category.assoc, lift_snd, const_comp]
  exact congrArg const (edge_app_one _)

/-- The face `δ (1 - i)` of the edge `curry step` of the mapping space is the vertex of `g`,
the end `i` of `step`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
theorem curry_face (i : Fin 2) (g : interval.obj ⟶ interval.obj)
    (h : lift (𝟙 interval.obj) (const (stdSimplex.obj₀Equiv.symm i)) ≫ step = g) :
    (stdSimplex.{0}.map (SimplexCategory.δ (1 - i)) : Δ[0] ⟶ Δ[1]) ≫ curry step =
      curry (fst interval.obj Δ[0] ≫ g) := by
  rw [← curry_natural_left, ← h, ← Category.assoc]
  refine congrArg (fun φ => curry (φ ≫ step))
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const]
    rw [← comp_const (snd interval.obj Δ[0])]
    congr 1
    apply yonedaEquiv.injective
    rw [yonedaEquiv_map, yonedaEquiv_const]
    exact stdSimplex.ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl

/-- The edge of the mapping space from `const 0` to `const 1` given by `step`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def stepEdge : Truncated.Edge (X := (truncation 2).obj mapSpace)
    (CatEnrichedOrdinary.homEquiv (constAt 0)).as.as
    (CatEnrichedOrdinary.homEquiv (constAt 1)).as.as where
  edge := yonedaEquiv (curry step)
  src_eq := congrArg yonedaEquiv (curry_face 0 _ step_end_zero)
  tgt_eq := congrArg yonedaEquiv (curry_face 1 _ step_end_one)

/-- The hom-categories of the bicategory of quasi-categories.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.

Catalogue: ht-not-beck-chevalley-transformation. -/
local instance homCategoryQCat (a b : SSet.QCat.{0}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The 2-cell `const 0 ⟶ const 1` of `SSet.QCat`, the class of `step`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def stepCell : constAt 0 ⟶ constAt 1 :=
  CatEnrichedOrdinary.Hom.mk (Truncated.HomotopyCategory.homMk stepEdge)

/-- The comparison `f^* ≫ g''^* ⟶ g^* ≫ f''^*` of the instance: `f^* = f''^* = 𝟙`,
`g''^* = const 0`, `g^* = const 1`, and the 2-cell `stepCell` between them.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def comm : 𝟙 interval ≫ constAt 0 ⟶ constAt 1 ≫ 𝟙 interval :=
  (Bicategory.leftUnitor _).hom ≫ stepCell ≫ (Bicategory.rightUnitor _).inv

/-- The instance: the Beck–Chevalley transformation
`(Bicategory.mateEquiv (Adjunction.id _) (Adjunction.id _)).symm comm`, of the comparison `comm` for
the identity.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
noncomputable def beckChevalley : constAt 0 ≫ 𝟙 interval ⟶ 𝟙 interval ≫ constAt 1 :=
  (Bicategory.mateEquiv (Bicategory.Adjunction.id interval)
    (Bicategory.Adjunction.id interval)).symm comm

/-- The assumption dropped, negated at the instance: the comparison `comm` has no inverse, so it
is not the canonical comparison of a Cartesian structure, which is an equivalence. An inverse
would be a morphism of the homotopy category of the mapping space from a map with value `1` at
the vertex `0` to one with value `0`, and the value at `0` does not go down along morphisms.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
theorem not_isIso_comm : ¬ IsIso comm := by
  intro hc
  have h := value_le_of_hom (CatEnrichedOrdinary.Hom.base (inv comm))
  change (1 : Fin 2) ≤ 0 at h
  exact absurd h (by decide)

/-- The witness of the width: the Beck–Chevalley transformation is evaluated at the
comparison `comm` (`beckChevalley`), and `comm` is not invertible, so it is none of the
canonical comparisons, equivalences, that the sources take from the Cartesian structure.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.1.1.
Catalogue: ht-not-beck-chevalley-transformation. -/
theorem beckChevalley_of_not_isIso :
    Bicategory.mateEquiv (Bicategory.Adjunction.id interval)
        (Bicategory.Adjunction.id interval) beckChevalley = comm ∧
      ¬ IsIso comm :=
  ⟨Equiv.apply_symm_apply _ _, not_isIso_comm⟩

end SSet.BeckChevalleyMateExample

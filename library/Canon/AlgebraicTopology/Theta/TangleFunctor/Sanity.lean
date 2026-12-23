import Canon.AlgebraicTopology.Theta.TangleFunctor

universe u v w w'

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.FramedTangleCategory.Sanity

/-- The classifying space of an empty category is empty. -/
lemma isEmpty_toTop_nerve (C : Type w) [Category.{w'} C] [IsEmpty C] :
    IsEmpty (SSet.toTop.obj (nerve C)) := by
  let φ : nerve C ⟶ TopCat.toSSet.obj (TopCat.of PEmpty) :=
    { app := fun _ => TypeCat.ofHom fun x => isEmptyElim (show ComposableArrows C _ from x).left
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x =>
        isEmptyElim (show ComposableArrows C _ from x).left }
  let f := (sSetTopAdj.homEquiv _ _).symm φ
  exact ⟨fun x => (f x).elim⟩

/-- An object of a category gives a point of its classifying space. -/
lemma nonempty_toTop_nerve {C : Type w} [Category.{w'} C] (c : C) :
    Nonempty (SSet.toTop.obj (nerve C)) := by
  let s := (sSetTopAdj.unit.app (nerve C)).app (op ⦋0⦌) (ComposableArrows.mk₀ c)
  exact ⟨TopCat.toSSetObjEquiv _ _ s (Classical.arbitrary _)⟩

variable {M : Type u} [Category.{v} M]

/-- A manifold `D` receiving no map from `ℝᵏ` has an empty moduli space of tangles. -/
theorem isEmpty_classifyingFunctor_obj_of_isEmpty_hom (W₁ W₂ : MorphismProperty M) (R D : M)
    (h : IsEmpty (R ⟶ D)) : IsEmpty ((classifyingFunctor W₁ W₂ R).obj D) := by
  have : IsEmpty (CostructuredArrow (forget W₁ W₂ R) D) :=
    ⟨fun c => h.false (c.left.obj.right.hom ≫ c.hom)⟩
  exact isEmpty_toTop_nerve (CostructuredArrow (forget W₁ W₂ R) D)

/-- A tangle `ℝᵏ → W ↪ D` (closed creation, then embedding) gives a point of the moduli space
of tangles in `D`. -/
theorem nonempty_classifyingFunctor_obj_of_tangle {W₁ W₂ : MorphismProperty M} {R W D : M}
    (f : R ⟶ W) (g : W ⟶ D) (hf : W₁ f) (hg : W₂ g) :
    Nonempty ((classifyingFunctor W₁ W₂ R).obj D) :=
  nonempty_toTop_nerve (CostructuredArrow.mk (Y := (⟨Arrow.mk
    (Under.homMk g rfl : Under.mk f ⟶ Under.mk (f ≫ g)), hf, hg⟩ :
      FramedTangleCategory W₁ W₂ R)) (𝟙 D))

/-- Remark 3.11 (corepresentability by `ℝᵏ`) at the level of π₀-nonemptiness: with no constraint
on closed creations and embeddings, the moduli space at `D` is nonempty iff `ℝᵏ` maps to `D`. -/
theorem nonempty_classifyingFunctor_obj_top_iff (R D : M) :
    Nonempty ((classifyingFunctor ⊤ ⊤ R).obj D) ↔ Nonempty (R ⟶ D) := by
  refine ⟨fun ⟨x⟩ => ?_, fun ⟨f⟩ => nonempty_classifyingFunctor_obj_of_tangle f (𝟙 D) trivial
    trivial⟩
  by_contra h
  exact (isEmpty_classifyingFunctor_obj_of_isEmpty_hom ⊤ ⊤ R D (not_nonempty_iff.mp h)).false x

/-- The embeddings of the toy model `(ℕ, ≤)`: the steps `m ⟶ m + 1`. -/
def succStep : MorphismProperty ℕ := fun m m' _ => m' = m + 1

/-- In `(ℕ, ≤)` with `ℝᵏ = 0`, all closed creations and embeddings the steps `m ⟶ m + 1`, the
object `0` receives a map from `ℝᵏ` and is the underlying manifold `W` of tangles, yet carries no
tangle (every ambient `D'` of a tangle is `≥ 1`): its moduli space is empty. -/
theorem isEmpty_classifyingFunctor_obj_succStep_zero :
    IsEmpty ((classifyingFunctor ⊤ succStep (0 : ℕ)).obj 0) := by
  have : IsEmpty (CostructuredArrow (forget ⊤ succStep (0 : ℕ)) 0) := by
    refine ⟨fun c => ?_⟩
    have h₁ : c.left.obj.right.right ≤ 0 := leOfHom c.hom
    have h₂ : c.left.obj.right.right = c.left.obj.left.right + 1 := c.left.property.2
    omega
  exact isEmpty_toTop_nerve (CostructuredArrow (forget ⊤ succStep (0 : ℕ)) 0)

/-- In the same toy model, the object `1` carries the tangle `0 → 0 ↪ 1`. -/
theorem nonempty_classifyingFunctor_obj_succStep_one :
    Nonempty ((classifyingFunctor ⊤ succStep (0 : ℕ)).obj 1) :=
  nonempty_classifyingFunctor_obj_of_tangle (𝟙 (0 : ℕ)) (homOfLE zero_le_one) trivial rfl

/-- A nonemptiness consequence for `classifyingFunctor`: if every map `D' ⟶ D''` out of the
ambient manifold of a tangle lifts along `forget` to a map of tangles (as it does, by a
cocartesian lift, for a left fibration), the moduli space of tangles in `D` is nonempty iff some
tangle has ambient manifold exactly `D`. -/
theorem nonempty_classifyingFunctor_obj_iff_nonempty_framedTangle_of_lifts
    (W₁ W₂ : MorphismProperty M) (R D : M)
    (hlift : ∀ (e : FramedTangleCategory W₁ W₂ R) (D' : M) (f : (forget W₁ W₂ R).obj e ⟶ D'),
      ∃ (e' : FramedTangleCategory W₁ W₂ R) (φ : e ⟶ e'), (forget W₁ W₂ R).IsHomLift f φ) :
    Nonempty ((classifyingFunctor W₁ W₂ R).obj D) ↔ Nonempty (FramedTangle W₁ W₂ R D) := by
  refine ⟨fun ⟨x⟩ => ?_, fun ⟨t⟩ => ?_⟩
  · by_contra h
    have : IsEmpty (CostructuredArrow (forget W₁ W₂ R) D) := by
      refine ⟨fun c => h ?_⟩
      obtain ⟨e', φ, _⟩ := hlift c.left D c.hom
      exact ⟨⟨e', IsHomLift.codomain_eq (forget W₁ W₂ R) c.hom φ⟩⟩
    exact (isEmpty_toTop_nerve (CostructuredArrow (forget W₁ W₂ R) D)).false x
  · exact nonempty_toTop_nerve (CostructuredArrow.mk (Y := t.1) (eqToHom t.2))

/-- The lifting hypothesis holds when every map is an embedding (`W₂ = ⊤`): a tangle
`ℝᵏ → W → D'` and a map `D' ⟶ D''` give the tangle `ℝᵏ → W → D''` and a map of tangles over it. -/
theorem exists_isHomLift_forget_top (W₁ : MorphismProperty M) (R : M)
    (e : FramedTangleCategory W₁ ⊤ R) (D' : M) (f : (forget W₁ ⊤ R).obj e ⟶ D') :
    ∃ (e' : FramedTangleCategory W₁ ⊤ R) (φ : e ⟶ e'), (forget W₁ ⊤ R).IsHomLift f φ := by
  let e' : FramedTangleCategory W₁ ⊤ R := ⟨Arrow.mk (e.obj.hom ≫ (Under.homMk f rfl :
    e.obj.right ⟶ Under.mk (e.obj.right.hom ≫ f))), e.property.1, trivial⟩
  let φ : e ⟶ e' :=
    ObjectProperty.homMk (Arrow.homMk (𝟙 _) (Under.homMk f rfl) (Category.id_comp _))
  refine ⟨e', φ, ?_⟩
  change (forget W₁ ⊤ R).IsHomLift ((forget W₁ ⊤ R).map φ) φ
  infer_instance

/-- Without lifts the comma value is not the fibre: in `(ℕ, ≤)` with `ℝᵏ = 0`, all closed
creations and as embeddings only the maps into `1`, the moduli space at `2` is nonempty (the tangle
`0 → 0 ↪ 1`, with `1 ≤ 2`), while no tangle has ambient manifold `2`. -/
theorem nonempty_classifyingFunctor_obj_two_and_isEmpty_framedTangle_two :
    Nonempty ((classifyingFunctor ⊤ (fun (_ m' : ℕ) _ => m' = 1) (0 : ℕ)).obj 2) ∧
      IsEmpty (FramedTangle ⊤ (fun (_ m' : ℕ) _ => m' = 1) (0 : ℕ) 2) := by
  refine ⟨nonempty_toTop_nerve (CostructuredArrow.mk (Y := (⟨Arrow.mk
    (Under.homMk (homOfLE zero_le_one) rfl : Under.mk (𝟙 (0 : ℕ)) ⟶
      Under.mk (𝟙 0 ≫ homOfLE zero_le_one)), trivial, rfl⟩ :
        FramedTangleCategory ⊤ (fun (_ m' : ℕ) _ => m' = 1) (0 : ℕ)))
    (homOfLE (by norm_num) : (1 : ℕ) ⟶ 2)), ⟨fun t => ?_⟩⟩
  have h₁ : t.1.obj.right.right = 2 := t.2
  have h₂ : t.1.obj.right.right = 1 := t.1.property.2
  omega

end CategoryTheory.FramedTangleCategory.Sanity

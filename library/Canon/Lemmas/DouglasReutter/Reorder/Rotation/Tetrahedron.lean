/-
The associator spaces of a tetrahedron whose last vertex becomes the first.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Bend
import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.PlanarTraceCyclic

/-!
# Moving the last vertex of a tetrahedron to the front

When the last vertex of a triangle becomes the first, a 1-morphism `f : A □ X ⟶ Y` is replaced
by a 1-morphism `g : Y# □ A ⟶ X#` with the same bend: `e_{X#} ∘ (g □ X) ≅ e_{Y#} ∘ (Y# □ f)`.
On a tetrahedron this exchanges the two associations, so it carries each associator space to the
opposite one, linearly and with the trace pairing kept by sphericality.

## Main definitions

* `DouglasReutter.Reorder.RotIso`: the isomorphism of bends on a triangle.
* `DouglasReutter.Reorder.rotPos`, `rotNeg`: the equivalences of associator spaces.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}

/-- The 1-morphism of a triangle as a word. -/
def tri {A X Y : B} (f : M.tensorObj A X ⟶ Y) : M.Word [A, X] [Y] :=
  letter (a := [A, X]) (c := [Y]) f

/-- The 1-morphism of the word of a triangle. -/
theorem eval_tri_heq {A X Y : B} (f : M.tensorObj A X ⟶ Y) : HEq (tri f).eval f :=
  eval_letter (a := [A, X]) (c := [Y]) f

variable {a b c e f g : B}

/-- The association `[(012)3]` of a tetrahedron as a word. -/
noncomputable def leftWord (t₀₁₂ : M.tensorObj a b ⟶ e) (t₀₂₃ : M.tensorObj e c ⟶ g) :
    M.Word [a, b, c] [g] :=
  ((tri t₀₁₂).tensR [c]).append (tri t₀₂₃)

/-- The association `[0(123)]` of a tetrahedron as a word. -/
noncomputable def rightWord (t₁₂₃ : M.tensorObj b c ⟶ f) (t₀₁₃ : M.tensorObj a f ⟶ g) :
    M.Word [a, b, c] [g] :=
  ((tri t₁₂₃).tensL [a]).append (tri t₀₁₃)

/-- The 1-morphism of the first association. -/
theorem eval_leftWord (t₀₁₂ : M.tensorObj a b ⟶ e) (t₀₂₃ : M.tensorObj e c ⟶ g) :
    (leftWord t₀₁₂ t₀₂₃).eval = assocLeft M t₀₁₂ t₀₂₃ :=
  eq_of_heq ((heq_of_eq (eval_append _ _)).trans ((comp_heq_comp (M.tensorObj_assoc a b c).symm
    rfl rfl ((eval_tensR_heq (tri t₀₁₂) [c]).trans
      (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂)))
    (eval_tri_heq t₀₂₃)).trans (eqToHom_comp_hom_heq (M.tensorObj_assoc a b c).symm _).symm))

/-- The 1-morphism of the second association. -/
theorem eval_rightWord (t₁₂₃ : M.tensorObj b c ⟶ f) (t₀₁₃ : M.tensorObj a f ⟶ g) :
    (rightWord t₁₂₃ t₀₁₃).eval = assocRight M t₁₂₃ t₀₁₃ :=
  eq_of_heq ((heq_of_eq (eval_append _ _)).trans (comp_heq_comp rfl rfl rfl
    ((eval_tensL_heq [a] (tri t₁₂₃)).trans
      (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₁₂₃)))
    (eval_tri_heq t₀₁₃)))

variable {P : M.PlanarPivotal} (S : Pivotal P)

/-- A triangle `f` and the triangle `g` of the order with the last vertex first have isomorphic
bends. -/
abbrev RotIso {A X Y : B} (f : M.tensorObj A X ⟶ Y)
    (g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X) : Type w :=
  (bendR S (tri g)).eval ≅ (bendL S (tri f)).eval

variable {t₀₁₂ : M.tensorObj a b ⟶ e} {t₀₂₃ : M.tensorObj e c ⟶ g}
  {t₁₂₃ : M.tensorObj b c ⟶ f} {t₀₁₃ : M.tensorObj a f ⟶ g}
  {g₀₁₃ : M.tensorObj (S.dualObj g) a ⟶ S.dualObj f}
  {g₀₂₃ : M.tensorObj (S.dualObj g) e ⟶ S.dualObj c}
  {g₁₂₃ : M.tensorObj (S.dualObj f) b ⟶ S.dualObj c}

/-- The new second association bends to the old first one. -/
noncomputable def rotRightIso (t₀₁₂ : M.tensorObj a b ⟶ e) (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃) :
    (bendR S (rightWord t₀₁₂ g₀₂₃)).eval ≅ (bendL S (leftWord t₀₁₂ t₀₂₃)).eval :=
  Cell.preIso (((tri t₀₁₂).tensR [c]).tensL [S.dualObj g]) c₀₂₃

/-- The new first association bends to the old second one. -/
noncomputable def rotLeftIso (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃) (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃) :
    (bendR S (leftWord g₀₁₃ g₁₂₃)).eval ≅ (bendL S (rightWord t₁₂₃ t₀₁₃)).eval :=
  Cell.preIso ((tri g₀₁₃).tensR [b, c]) c₁₂₃ ≪≫
    Cell.postIso (slideIso (tri g₀₁₃) (tri t₁₂₃)).symm (dualFold S f) ≪≫
    Cell.preIso ((tri t₁₂₃).tensL [S.dualObj g, a]) c₀₁₃

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k) (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃) (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃)
  (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃)

/-- The positive associator space goes to the new negative one, on cells. -/
noncomputable def rotPosCell (t₀₁₂ : M.tensorObj a b ⟶ e) (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃)
    (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃) (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃) :
    Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃) ≃ₗ[k]
      Cell (rightWord t₀₁₂ g₀₂₃) (leftWord g₀₁₃ g₁₂₃) :=
  (bendLEquiv S h _ _).trans ((Linear.homCongr k (rotRightIso S t₀₁₂ c₀₂₃).symm
    (rotLeftIso S c₀₁₃ c₁₂₃).symm).trans (bendREquiv S h _ _).symm)

/-- The negative associator space goes to the new positive one, on cells. -/
noncomputable def rotNegCell (t₀₁₂ : M.tensorObj a b ⟶ e) (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃)
    (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃) (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃) :
    Cell (rightWord t₁₂₃ t₀₁₃) (leftWord t₀₁₂ t₀₂₃) ≃ₗ[k]
      Cell (leftWord g₀₁₃ g₁₂₃) (rightWord t₀₁₂ g₀₂₃) :=
  (bendLEquiv S h _ _).trans ((Linear.homCongr k (rotLeftIso S c₀₁₃ c₁₂₃).symm
    (rotRightIso S t₀₁₂ c₀₂₃).symm).trans (bendREquiv S h _ _).symm)

/-- The bend of a rotated positive cell. -/
theorem bendRCell_rotPosCell (α : Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃)) :
    bendRCell S (rotPosCell S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃ α) =
      (rotRightIso S t₀₁₂ c₀₂₃).hom ≫ bendLCell S α ≫ (rotLeftIso S c₀₁₃ c₁₂₃).inv := by
  exact ((bendREquiv S h _ _).apply_symm_apply _).trans (Category.assoc _ _ _)

/-- The bend of a rotated negative cell. -/
theorem bendRCell_rotNegCell (β : Cell (rightWord t₁₂₃ t₀₁₃) (leftWord t₀₁₂ t₀₂₃)) :
    bendRCell S (rotNegCell S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃ β) =
      (rotLeftIso S c₀₁₃ c₁₂₃).hom ≫ bendLCell S β ≫ (rotRightIso S t₀₁₂ c₀₂₃).inv := by
  exact ((bendREquiv S h _ _).apply_symm_apply _).trans (Category.assoc _ _ _)

/-- A cell from the first association to the second is an element of the positive associator
space. -/
noncomputable def posCellEquiv (k : Type w') [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    (t₀₁₂ : M.tensorObj a b ⟶ e) (t₀₂₃ : M.tensorObj e c ⟶ g) (t₁₂₃ : M.tensorObj b c ⟶ f)
    (t₀₁₃ : M.tensorObj a f ⟶ g) :
    Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃) ≃ₗ[k]
      (assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃) :=
  cellEquiv k (a := M.tensorList [a, b, c]) (b := M.tensorList [g])
    (a' := M.tensorObj a (M.tensorObj b c)) (b' := g) (f := (leftWord t₀₁₂ t₀₂₃).eval)
    (g := (rightWord t₁₂₃ t₀₁₃).eval) rfl rfl (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃))
    (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃))

/-- A cell from the second association to the first is an element of the negative associator
space. -/
noncomputable def negCellEquiv (k : Type w') [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    (t₀₁₂ : M.tensorObj a b ⟶ e) (t₀₂₃ : M.tensorObj e c ⟶ g) (t₁₂₃ : M.tensorObj b c ⟶ f)
    (t₀₁₃ : M.tensorObj a f ⟶ g) :
    Cell (rightWord t₁₂₃ t₀₁₃) (leftWord t₀₁₂ t₀₂₃) ≃ₗ[k]
      (assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :=
  cellEquiv k (a := M.tensorList [a, b, c]) (b := M.tensorList [g])
    (a' := M.tensorObj a (M.tensorObj b c)) (b' := g) (f := (rightWord t₁₂₃ t₀₁₃).eval)
    (g := (leftWord t₀₁₂ t₀₂₃).eval) rfl rfl (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃))
    (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃))

/-- The positive associator space goes to the new negative one. -/
noncomputable def rotPos (t₀₁₂ : M.tensorObj a b ⟶ e) (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃)
    (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃) (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃) :
    (assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃) ≃ₗ[k]
      (assocRight M t₀₁₂ g₀₂₃ ⟶ assocLeft M g₀₁₃ g₁₂₃) :=
  (posCellEquiv k t₀₁₂ t₀₂₃ t₁₂₃ t₀₁₃).symm.trans ((rotPosCell S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃).trans
    (negCellEquiv k g₀₁₃ g₁₂₃ t₀₁₂ g₀₂₃))

/-- The negative associator space goes to the new positive one. -/
noncomputable def rotNeg (t₀₁₂ : M.tensorObj a b ⟶ e) (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃)
    (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃) (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃) :
    (assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) ≃ₗ[k]
      (assocLeft M g₀₁₃ g₁₂₃ ⟶ assocRight M t₀₁₂ g₀₂₃) :=
  (negCellEquiv k t₀₁₂ t₀₂₃ t₁₂₃ t₀₁₃).symm.trans ((rotNegCell S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃).trans
    (posCellEquiv k g₀₁₃ g₁₂₃ t₀₁₂ g₀₂₃))

/-- The trace of a composite of 2-morphisms is not changed by equalities of 1-morphisms. -/
theorem backTrace_cellEquiv {A A' X X' : B} (hA : A = A') (hX : X = X') {p q : A ⟶ X}
    {p' q' : A' ⟶ X'} (hp : HEq p p') (hq : HEq q q') (γ : p ⟶ q) (δ : q ⟶ p) :
    S.backTrace (cellEquiv k hA hX hp hq γ ≫ cellEquiv k hA hX hq hp δ) = S.backTrace (γ ≫ δ) := by
  subst hA hX
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rfl

/-- **The rotation keeps the trace of composites**, by sphericality. -/
theorem backTrace_rotNeg_rotPos (hS : S.IsSpherical)
    (α : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (β : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    S.backTrace (rotNeg S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃ β ≫ rotPos S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃ α) =
      S.backTrace (β ≫ α) := by
  obtain ⟨α, rfl⟩ := (posCellEquiv k t₀₁₂ t₀₂₃ t₁₂₃ t₀₁₃).surjective α
  obtain ⟨β, rfl⟩ := (negCellEquiv k t₀₁₂ t₀₂₃ t₁₂₃ t₀₁₃).surjective β
  simp only [rotPos, rotNeg, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine (backTrace_cellEquiv S _ _ _ _ _ _).trans (Eq.trans ?_
    (backTrace_cellEquiv S _ _ _ _ _ _).symm)
  rw [backTrace_eq_rightTrace_bendR, ← hS.frontTrace_eq_backTrace, frontTrace_eq_rightTrace_bendL,
    bendRCell_comp, bendLCell_comp, bendRCell_rotPosCell, bendRCell_rotNegCell]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    P.toPlanarPivotal.rightTrace_comp_comm]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end DouglasReutter.Reorder

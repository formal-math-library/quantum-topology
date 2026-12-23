import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Canon.CategoryTheory.Omega.Basic.CategoryObject
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.Stable.CornerChange
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveSquare

/-!
# Category objects from constant diagrams and from simplicial Kan complexes

In a quasicategory every object gives a constant category object. In the ∞-category of spaces a
simplicial Kan complex gives a simplicial object, which is a category object as soon as its Segal
squares are cartesian with two Kan fibrations.

## Main definitions and results

* `ComplementaryLemmas.CategoryObject.isSegalSquare_const`: constant diagrams satisfy the Segal condition.
* `ComplementaryLemmas.CategoryObject.ofStrict`: the simplicial object of spaces given by a simplicial Kan
  complex.
* `ComplementaryLemmas.CategoryObject.isSegalSquare_ofStrict`: strict Segal squares are Segal squares.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet InfinityCat
  FoundationalLemmas.SigmaInfinity Limits HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.CategoryObject

attribute [local instance 2000] Preorder.smallCategory

/-- A `2`-simplex of the nerve of a category is determined by its first two sides. -/
theorem nerve_ext_two {D : Type*} [Category D] {x y : (nerve D) _⦋2⦌}
    (h₂ : (nerve D).δ 2 x = (nerve D).δ 2 y) (h₀ : (nerve D).δ 0 x = (nerve D).δ 0 y) : x = y := by
  have e : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have h : (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op x =
      (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op y := by
    rw [e]
    exact h₂
  exact ComposableArrows.ext_succ (Functor.congr_obj h 0) h₀ ((Arrow.mk_eq_mk_iff _ _).1
    (DFunLike.congr_arg ComposableArrows.arrowEquiv h)).2.2

/-! ### Constant diagrams -/

section Constant

variable {C : SSet.{u}} [Quasicategory C] (c : C _⦋0⦌)

/-- The square with one value is a pullback square. -/
theorem isPullbackSquare_const :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (SSet.const c))
      ((unitSquareTriangle 1 0).map (SSet.const c)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare]
  refine isPushoutSquare_of_invertible_horizontal _ fun a => ?_
  refine (congrArg C.op.IsInvertibleEdge ?_).mp (isInvertibleEdge_σ (opObjEquiv.symm c))
  exact congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => opObjEquiv.symm (C.map f.op c))
    (Subsingleton.elim _ _)

/-- The constant simplicial object satisfies the Segal condition. -/
theorem isSegalSquare_const (n : ℕ) :
    IsSegalSquare (SSet.const c : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C) n :=
  (NerveSquare.isPullbackSquare_congr rfl rfl).1 (isPullbackSquare_const c)

end Constant

/-! ### Simplicial Kan complexes -/

section Strict

variable (S : SimplexCategoryᵒᵖ ⥤ InfinityCat.Kan.{u})

/-- The simplicial object of the ∞-category of spaces given by a simplicial Kan complex. -/
def ofStrict : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶ infinityCategoryOfSpaces.{u} where
  app d := ↾fun (x : ComposableArrows (AsSmall.{u + 1} SimplexCategoryᵒᵖ) d.unop.len) =>
    (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app d (x ⋙ AsSmall.down ⋙ S)
  naturality d _ θ := by
    ext x
    exact NatTrans.naturality_apply (CoherentNerve.ofNerve InfinityCat.Kan.{u}) θ
      (show ComposableArrows InfinityCat.Kan.{u} d.unop.len from
        (x : ComposableArrows (AsSmall.{u + 1} SimplexCategoryᵒᵖ) d.unop.len) ⋙ AsSmall.down ⋙ S)

/-- A morphism of the index category gives an arrow of Kan complexes. -/
theorem mk₁_comp_down {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (ComposableArrows.mk₁ (AsSmall.up.map f.op) :
      ComposableArrows (AsSmall.{u + 1} SimplexCategoryᵒᵖ) 1) ⋙ AsSmall.down ⋙ S =
        ComposableArrows.mk₁ (S.map f.op) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The structure maps of the simplicial object are those of the simplicial Kan complex. -/
theorem edge_ofStrict {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : (edge (ofStrict S) f).edge =
    (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (S.map f.op)) :=
  congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)) (mk₁_comp_down S f)

/-- The triangles of structure maps are those of the simplicial Kan complex. -/
theorem triangle_ofStrict {k m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} {g : ⦋k⦌ ⟶ ⦋m⦌} {h : ⦋k⦌ ⟶ ⦋n⦌}
    (w : g ≫ f = h) {y : (nerve InfinityCat.Kan.{u}) _⦋2⦌}
    (h₂ : (nerve InfinityCat.Kan.{u}).δ 2 y = ComposableArrows.mk₁ (S.map f.op))
    (h₀ : (nerve InfinityCat.Kan.{u}).δ 0 y = ComposableArrows.mk₁ (S.map g.op)) :
    (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋2⦌) y =
      (triangle (ofStrict S) f g h w).simplex := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map f.op))
      (nerve.edgeMk (AsSmall.up.map g.op)) (nerve.edgeMk (AsSmall.up.map h.op)),
      triangle (ofStrict S) f g h w = σ.map (ofStrict S) := ⟨_, rfl⟩
  let G (t : ComposableArrows (AsSmall.{u + 1} SimplexCategoryᵒᵖ) 1) :
      ComposableArrows InfinityCat.Kan.{u} 1 := t ⋙ AsSmall.down ⋙ S
  rw [hσ]
  exact congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋2⦌)) (nerve_ext_two
    (h₂.trans ((mk₁_comp_down S f).symm.trans (congrArg G σ.d₂.symm)))
    (h₀.trans ((mk₁_comp_down S g).symm.trans (congrArg G σ.d₀.symm))))

variable {S}

/-- **Strict Segal squares are Segal squares.** A simplicial Kan complex satisfies the Segal
condition in the ∞-category of spaces when its Segal squares are cartesian and the two maps to its
vertices are Kan fibrations. -/
theorem isSegalSquare_ofStrict (n : ℕ)
    (h : IsPullback (S.map (SimplexCategory.δ (Fin.last (n + 2))).op).hom
      (S.map (SimplexCategory.mkOfSucc (Fin.last (n + 1))).op).hom
      (S.map (⦋0⦌.const ⦋n + 1⦌ (Fin.last (n + 1))).op).hom
      (S.map (SimplexCategory.δ (1 : Fin 2)).op).hom)
    (hr : Fibration (S.map (⦋0⦌.const ⦋n + 1⦌ (Fin.last (n + 1))).op).hom)
    (hb : Fibration (S.map (SimplexCategory.δ (1 : Fin 2)).op).hom) :
    IsSegalSquare (ofStrict S) n := by
  let Q : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u} :=
    squareOfMaps (S.map (SimplexCategory.δ (Fin.last (n + 2))).op)
      (S.map (SimplexCategory.mkOfSucc (Fin.last (n + 1))).op)
      (S.map (⦋0⦌.const ⦋n + 1⦌ (Fin.last (n + 1))).op)
      (S.map (SimplexCategory.δ (1 : Fin 2)).op) (ObjectProperty.hom_ext _ h.w.symm)
  have hQ : IsFibrantPullback Q :=
    { isPullback := by
        simp only [FoundationalLemmas.SigmaInfinity.cornerMap, Q, squareOfMaps_top,
          squareOfMaps_left, squareOfMaps_right, squareOfMaps_bottom]
        exact h
      fibration_right := by
        simp only [FoundationalLemmas.SigmaInfinity.cornerMap, Q, squareOfMaps_right]
        exact hr
      fibration_bottom := by
        simp only [FoundationalLemmas.SigmaInfinity.cornerMap, Q, squareOfMaps_bottom]
        exact hb }
  refine (NerveSquare.isPullbackSquare_congr ?_ ?_).1 (isPullbackSquare_strictSquare hQ)
  · exact triangle_ofStrict S _
      (ComposableArrows.ext₁ rfl rfl ((squareOfMaps_left _ _ _ _ _ (by decide)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      (ComposableArrows.ext₁ rfl rfl ((squareOfMaps_bottom _ _ _ _ _ (by decide)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  · exact triangle_ofStrict S _
      (ComposableArrows.ext₁ rfl rfl ((squareOfMaps_top _ _ _ _ _ (by decide)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      (ComposableArrows.ext₁ rfl rfl ((squareOfMaps_right _ _ _ _ _ (by decide)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm))

end Strict

end ComplementaryLemmas.CategoryObject

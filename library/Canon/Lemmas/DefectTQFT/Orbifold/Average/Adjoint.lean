/-
The loop between the vertices in the other order, by the trace.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws
import Canon.Lemmas.TensorCat.RibbonTracePairing

/-!
# Two lines between two vertices in the other order

Under the trace, looping the second line between `ᾱ` and `α` is adjoint to looping it between
`α` and `ᾱ`.  In a fusion category over an algebraically closed field the trace detects
morphisms, so the law for one order gives that for the other.

* `DefectTQFT.SpecialOrbifoldDatum.eq_of_ribbonTrace_comp`: the trace detects morphisms.
* `DefectTQFT.SpecialOrbifoldDatum.loopPair_vertexBar`: the law for `ᾱ` below `α`.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

omit [MonoidalPreadditive C] in
/-- Morphisms with the same traces against every morphism back are equal. -/
theorem eq_of_ribbonTrace_comp [IsAlgClosed k] [TensorCat.IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C)
    {X Y : C} {f g : X ⟶ Y}
    (h : ∀ q : Y ⟶ X, TensorCat.ribbonTrace θ (f ≫ q) = TensorCat.ribbonTrace θ (g ≫ q)) :
    f = g := by
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  by_contra hne
  obtain ⟨q, hq⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero k θ (sub_ne_zero.2 hne)
  refine hq ?_
  have e := TensorCat.ribbonTrace_add θ ((f - g) ≫ q) (g ≫ q)
  rw [← Preadditive.add_comp, sub_add_cancel, h q] at e
  exact right_eq_add.1 e

variable {M N : C} {P : BimoduleStructure D.A D.A M} {Q : BimoduleStructure D.A D.A N}
  {K : M ⊗ D.T ⟶ N ⊗ D.T}

/-- The weighted vertices in the trace against a morphism. -/
theorem loopPair_vertex_bubble {L : N ⊗ D.T ⟶ M ⊗ D.T}
    (hL : contraction Q.actRight D.bimodule.actLeft ≫ L = L) :
    loopPair θ (N ◁ D.vertex ≫ (α_ N D.T D.T).inv ≫ L ▷ D.T ≫ (α_ M D.T D.T).hom ≫
        M ◁ (D.T ◁ D.bubbleWeight ≫ D.vertexBar)) =
      contraction Q.actRight D.bimodule.actLeft ≫ loop θ L ▷ D.T ≫ M ◁ D.bubbleWeight := by
  let s := (D.sheetWeight 0).hom
  let u := (D.sheetWeight 1).hom
  have hv : D.T ◁ D.bubbleWeight ≫ D.vertexBar = (D.sheetWeight 0).inv ▷ D.T ≫
      (D.T ◁ D.weightAt 1 ≫ D.alphaBar) ≫ (D.weightAt 0 ≫ u) ▷ D.T := by
    simp only [vertexBar, u, Category.assoc]
    rw [whisker_exchange_assoc, reassoc_of% D.bubbleWeight_alphaBar]
    simp [weightAtInv_eq_sheetWeight]
  have hb := D.balanced_weights hL (D.actLeft_sheetWeight 0)
    (M ◁ (D.sheetWeight 0).inv)
  have e : N ◁ D.vertex ≫ (α_ N D.T D.T).inv ≫ L ▷ D.T ≫ (α_ M D.T D.T).hom ≫
        M ◁ (D.T ◁ D.bubbleWeight ≫ D.vertexBar) =
      N ◁ (u ▷ D.T) ≫ (N ◁ D.alpha ≫ (α_ N D.T D.T).inv ≫
        (N ◁ s ≫ L ≫ M ◁ (D.sheetWeight 0).inv) ▷ D.T ≫ (α_ M D.T D.T).hom ≫
          M ◁ (D.T ◁ D.weightAt 1 ≫ D.alphaBar)) ≫ M ◁ ((D.weightAt 0 ≫ u) ▷ D.T) := by
    rw [hv]
    simp only [vertex, s, u]
    monoidal
  rw [e, whiskerLeft_loopPair, loopPair_whiskerLeft, D.loopPair_alpha hb]
  simp only [Category.assoc]
  have hloop : loop θ (N ◁ s ≫ L ≫ M ◁ (D.sheetWeight 0).inv) = loop θ L := by
    rw [loop_whiskerLeft_comm, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp [s]
  rw [hloop, reassoc_of% whiskerLeft_comp_contraction D (D.actLeft_sheetWeight 1),
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, D.sheetWeight_bubble]

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- The loop on the second line, weighted as a bubble, between `ᾱ` and `α` with their weights. -/
theorem loopPair_vertexBar
    (hK' : K ≫ contraction Q.actRight D.bimodule.actLeft = K) :
    contraction P.actRight D.bimodule.actLeft ≫
      loopPair θ (M ◁ (D.T ◁ D.bubbleWeight ≫ D.vertexBar) ≫ (α_ M D.T D.T).inv ≫ K ▷ D.T ≫
        (α_ N D.T D.T).hom ≫ N ◁ D.vertex) ≫ contraction Q.actRight D.bimodule.actLeft =
      contraction P.actRight D.bimodule.actLeft ≫ loop θ (M ◁ D.bubbleWeight ≫ K) ▷ D.T ≫
        contraction Q.actRight D.bimodule.actLeft := by
  refine eq_of_ribbonTrace_comp (k := k) θ fun q => ?_
  let bN := contraction Q.actRight D.bimodule.actLeft
  let L := bN ≫ q ≫ contraction P.actRight D.bimodule.actLeft
  have hbN : bN ≫ bN = bN := contraction_comp D.comul_mul Q.actRight_one Q.actRight_mul
    (contraction_isBalanced Q.actRight_mul D.bimodule.mul_actLeft)
  have hL : bN ≫ L = L := by simp only [L, reassoc_of% hbN]
  have move : ∀ Z : M ⊗ D.T ⟶ N ⊗ D.T,
      TensorCat.ribbonTrace θ ((contraction P.actRight D.bimodule.actLeft ≫ Z ≫ bN) ≫ q) =
        TensorCat.ribbonTrace θ (Z ≫ L) := by
    intro Z
    rw [Category.assoc, TensorCat.ribbonTrace_comm]
    simp only [L, bN, Category.assoc]
  rw [show contraction Q.actRight D.bimodule.actLeft = bN from rfl, move, move]
  have h1 : ∀ (Z : M ⊗ (D.T ⊗ D.T) ⟶ N ⊗ (D.T ⊗ D.T)),
      loopPair θ Z ≫ L = loop θ ((α_ _ _ _).hom ≫ Z ≫ (α_ _ _ _).inv ≫ L ▷ D.T) := by
    intro Z
    rw [loopPair, ← loop_comp_whiskerRight]
    simp only [Category.assoc]
  have h2 : ∀ (Z : N ⊗ (D.T ⊗ D.T) ⟶ M ⊗ (D.T ⊗ D.T)),
      loopPair θ Z ≫ K = loop θ ((α_ _ _ _).hom ≫ Z ≫ (α_ _ _ _).inv ≫ K ▷ D.T) := by
    intro Z
    rw [loopPair, ← loop_comp_whiskerRight]
    simp only [Category.assoc]
  calc TensorCat.ribbonTrace θ (loopPair θ _ ≫ L)
      = TensorCat.ribbonTrace θ
          ((((α_ M D.T D.T).hom ≫ M ◁ (D.T ◁ D.bubbleWeight ≫ D.vertexBar) ≫
              (α_ M D.T D.T).inv ≫ K ▷ D.T)) ≫
            ((α_ N D.T D.T).hom ≫ N ◁ D.vertex ≫ (α_ N D.T D.T).inv ≫ L ▷ D.T)) := by
        rw [h1, ribbonTrace_loop θ D.isRibbon.1]
        simp only [Category.assoc]
    _ = TensorCat.ribbonTrace θ (loopPair θ (N ◁ D.vertex ≫ (α_ N D.T D.T).inv ≫ L ▷ D.T ≫
          (α_ M D.T D.T).hom ≫ M ◁ (D.T ◁ D.bubbleWeight ≫ D.vertexBar)) ≫ K) := by
        rw [TensorCat.ribbonTrace_comm, h2, ribbonTrace_loop θ D.isRibbon.1]
        simp only [Category.assoc]
    _ = TensorCat.ribbonTrace θ (loop θ L ▷ D.T ≫ M ◁ D.bubbleWeight ≫ K) := by
        rw [D.loopPair_vertex_bubble hL]
        simp only [Category.assoc]
        rw [TensorCat.ribbonTrace_comm]
        simp only [Category.assoc]
        rw [show contraction Q.actRight D.bimodule.actLeft = bN from rfl, hK']
    _ = TensorCat.ribbonTrace θ (loop θ (M ◁ D.bubbleWeight ≫ K) ▷ D.T ≫ L) := by
        rw [← ribbonTrace_loop θ D.isRibbon.1, loop_whiskerRight_comp,
          TensorCat.ribbonTrace_comm, ← loop_whiskerRight_comp, ribbonTrace_loop θ D.isRibbon.1]

end DefectTQFT.SpecialOrbifoldDatum

end

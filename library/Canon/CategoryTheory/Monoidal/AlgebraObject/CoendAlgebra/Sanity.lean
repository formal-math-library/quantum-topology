import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.CoendAlgebra.Compact
import Canon.Lemmas.CoendAlgebra.Evaluation
import Canon.Lemmas.CoendAlgebra.OfUniversal
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.BraidLine
import Canon.Lemmas.Checks.CoendAlgebra.InternalEnd
import Canon.Lemmas.CoendAlgebra.CrossedValues
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for the coend algebra of a braided category

* The braid in the product of the coend algebra is computed in `BraidLine`, the braided category
  of integers in which the braiding of `a` and `b` is the automorphism labelled `a * b`: the pair
  `V* ⊗ V` crosses `W*` by the braiding, not by its inverse.
* The maps `ι_V` are jointly epimorphic; the evaluations factor through them by a counit
  `F ⟶ 𝟙`, of which the unit of `F` is a section; two coend algebras of one category are
  isomorphic by a unique isomorphism that respects the maps `ι_V`, and it respects the units;
  the counit is multiplicative on the maps `ι_V`; the isomorphism of two coend algebras respects
  the products; in a closed category, and in a locally presentable one with cocontinuous
  tensor product, the joint epimorphy of the pairs is automatic; a coend algebra is a monoid
  object, and in a closed category the laws of one follow from the formula for the product; where the unit is finitely
  presentable and the tensor product preserves colimits, the objects with a right dual are finitely presentable.
* In a rigid braided tensor category `A` in `Pr_c` the coend algebra is `F_A = T (End_{A ⊠ A}(1))`:
  the image of the internal endomorphisms of the unit object under the tensor product functor
  `T : A ⊠ A ⥤ A`.  Such a category has a coend algebra, and every one is this algebra, up to an
  isomorphism of algebras.
* For all vector spaces and for the finite-dimensional ones the unit object with the evaluations `ε_V : V* ⊗ V ⟶ 𝟙`
  is a coend algebra, and the unit `𝟙 ⟶ F` of every coend algebra is an isomorphism: `F = 𝟙`.
  In particular the zero object is not a coend algebra.
* A braided category that is not symmetric: the crossed sets of a group `G` (sets with an action
  of `G` and a degree in `G` such that `|g • x| = g |x| g⁻¹`), with relations as morphisms, the
  product of sets as tensor product and the braiding `(x, y) ↦ (|x| • y, x)`.  The set of pairs
  `(s, c)` of elements of `G`, with an explicit product, is a coend algebra of it, and every
  coend algebra of it is isomorphic to this one; for the symmetric group `S₃` no coend algebra
  is commutative, and the product formula fails for the braid with the inverse braiding.
-/

namespace CoendAlgebraSanity

universe u

open CategoryTheory MonoidalCategory BraidedCategory

section BraidLine

open CategoryTheory.EnrichedSanity BraidLine

/-- In `BraidLine` the braid of `a, b, c, d` in the product of the coend algebra is the
automorphism labelled `(a + b) c`: the pair `a ⊗ b` crosses `c` positively. -/
theorem lab_coendBraid (a b c d : BraidLine) :
    lab (coendBraid a b c d) = (a.val + b.val) * c.val := by
  have hβ : lab (β_ (a ⊗ b) c).hom = (a.val + b.val) * c.val := rfl
  simp only [coendBraid, lab_comp, lab_whiskerLeft, lab_whiskerRight, hβ, lab_assoc_hom,
    lab_assoc_inv]
  split_ifs <;> first | ring1 | (exfalso; simp only [tensorObj_val] at *; omega)

/-- The object `k` of the braided line. -/
def line (k : ℤ) : BraidLine := ⟨k⟩

/-- The braid of the strands `1, 2, 3, 5` of the braided line in the product of the coend algebra
is labelled `(1 + 2) * 3 = 9`. -/
theorem coendBraid_label : lab (coendBraid (line 1) (line 2) (line 3) (line 5)) = 9 := by
  decide

/-- The braid of the strands `2, -2, 1, -1` is labelled `0`: a pair `V* ⊗ V` with `V` invertible
crosses `W*` trivially, whereas the strand `V` alone crosses it with the label `2`. -/
theorem coendBraid_label_dual :
    lab (coendBraid (line (-2)) (line 2) (line (-1)) (line 1)) = 0 ∧
      lab (β_ (line 2) (line (-1))).hom = -2 := by
  decide

end BraidLine

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (A : CoendAlgebra C)

/-- The maps `ι_V` of a coend algebra are jointly epimorphic. -/
theorem hom_ext {M : C} {f g : A.X ⟶ M}
    (h : ∀ (V : C) [HasRightDual V], A.ι V ≫ f = A.ι V ≫ g) : f = g := by
  obtain ⟨k, -, hk⟩ := A.universal M (fun V _ => A.ι V ≫ f) fun V W _ _ φ => by
    rw [← Category.assoc, A.dinatural, Category.assoc]
  exact (hk f fun V _ => rfl).trans (hk g fun V _ => (h V).symm).symm

/-- The evaluations `ε_V : V* ⊗ V ⟶ 𝟙` factor through the maps `ι_V` by a unique map
`F ⟶ 𝟙`, the counit of the coend algebra. -/
theorem existsUnique_counit :
    ∃! c : A.X ⟶ 𝟙_ C, ∀ (V : C) [HasRightDual V], A.ι V ≫ c = ε_ V Vᘁ :=
  A.universal (𝟙_ C) (fun V _ => ε_ V Vᘁ) fun _ _ _ _ f => rightAdjointMate_comp_evaluation f

/-- The unit of a coend algebra is a section of its counit: `F` contains the unit object as a
retract. -/
theorem exists_one_comp_eq_id : ∃ c : A.X ⟶ 𝟙_ C, A.one ≫ c = 𝟙 _ := by
  obtain ⟨c, hc, -⟩ := existsUnique_counit A
  refine ⟨c, ?_⟩
  have h := hc (𝟙_ C)
  rw [A.one_eq, Category.assoc, h]
  change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
  rw [← unitors_equal, Iso.inv_hom_id]

/-- Two coend algebras of a braided category are isomorphic by a unique isomorphism that
respects the maps `ι_V`. -/
theorem existsUnique_iso (B : CoendAlgebra C) :
    ∃! e : A.X ≅ B.X, ∀ (V : C) [HasRightDual V], A.ι V ≫ e.hom = B.ι V := by
  obtain ⟨f, hf, -⟩ := A.universal B.X (fun V _ => B.ι V) B.dinatural
  obtain ⟨g, hg, -⟩ := B.universal A.X (fun V _ => A.ι V) A.dinatural
  refine ⟨⟨f, g, hom_ext A fun V _ => ?_, hom_ext B fun V _ => ?_⟩, hf, fun e he => ?_⟩
  · rw [← Category.assoc, hf, hg, Category.comp_id]
  · rw [← Category.assoc, hg, hf, Category.comp_id]
  · exact Iso.ext (hom_ext A fun V _ => (he V).trans (hf V).symm)

/-- The isomorphism between two coend algebras respects the units. -/
theorem one_comp_iso (B : CoendAlgebra C) (e : A.X ≅ B.X)
    (he : ∀ (V : C) [HasRightDual V], A.ι V ≫ e.hom = B.ι V) : A.one ≫ e.hom = B.one := by
  rw [A.one_eq, B.one_eq, Category.assoc, he]

/-- The counit of a coend algebra is multiplicative on the maps `ι_V`: the product of
`V* ⊗ V` and `W* ⊗ W`, evaluated, is `ε_V ⊗ ε_W`. -/
theorem mul_counit (c : A.X ⟶ 𝟙_ C) (hc : ∀ (V : C) [HasRightDual V], A.ι V ≫ c = ε_ V Vᘁ)
    (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι V ⊗ₘ A.ι W) ≫ A.mul ≫ c = (ε_ V Vᘁ ⊗ₘ ε_ W Wᘁ) ≫ (λ_ (𝟙_ C)).hom := by
  have h := @hc (V ⊗ W) hasRightDualTensor
  rw [rightEvaluation_mul, ← Category.assoc, A.mul_ι]
  erw [Category.assoc, h]
  unfold coendBraid
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  rfl

/-- Maps out of `F ⊗ F` are determined by their restrictions along the maps `ι_V ⊗ ι_W`. -/
theorem tensor_hom_ext {M : C} {f g : A.X ⊗ A.X ⟶ M}
    (h : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (A.ι V ⊗ₘ A.ι W) ≫ f = (A.ι V ⊗ₘ A.ι W) ≫ g) : f = g :=
  A.tensor_ext h

/-- The isomorphism between two coend algebras respects the products: the coend algebra is unique
up to a unique isomorphism of algebras, and its product is determined by the formula on the maps
`ι_V`. -/
theorem mul_comp_iso (B : CoendAlgebra C) (e : A.X ≅ B.X)
    (he : ∀ (V : C) [HasRightDual V], A.ι V ≫ e.hom = B.ι V) :
    A.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ B.mul := by
  refine tensor_hom_ext A fun V W _ _ => ?_
  have h := @he (V ⊗ W) hasRightDualTensor
  rw [tensorHom_comp_tensorHom_assoc, he, he, B.mul_ι, ← Category.assoc, A.mul_ι]
  erw [Category.assoc, h]

/-- A map with the formula of the product on the pairs `ι_V ⊗ ι_W` is the product. -/
theorem eq_mul_of_ι (m : A.X ⊗ A.X ⟶ A.X)
    (hm : ∀ (V W : C) [HasRightDual V] [HasRightDual W], (A.ι V ⊗ₘ A.ι W) ≫ m =
      coendBraid Vᘁ V Wᘁ W ≫ @CoendAlgebra.ι _ _ _ _ A (V ⊗ W) hasRightDualTensor) :
    m = A.mul :=
  tensor_hom_ext A fun V W _ _ => (hm V W).trans (A.mul_ι V W).symm

/-- In a closed braided category, as in the presentable categories with a cocontinuous tensor
product, the pairs of the members of every universal dinatural family are jointly epimorphic:
there the coend algebras are the objects with the coend property and the algebra structure of
the formula, with nothing further required. -/
theorem tensor_ext_of_closed [MonoidalClosed C] {X : C}
    (ι : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ X)
    (huniv : ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V)
    (hdin : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W)
    {M : C} {f g : X ⊗ X ⟶ M}
    (h : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (ι V ⊗ₘ ι W) ≫ f = (ι V ⊗ₘ ι W) ≫ g) : f = g :=
  tensor_ext_of_universal ι huniv hdin h

/-- In a closed braided category the coend algebras are the coends with an algebra structure
given by the formula on the maps `ι_V`: such data, with no joint epimorphy assumed, form a coend
algebra. -/
theorem exists_coendAlgebra_of_closed [MonoidalClosed C] {X : C}
    (ι : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ X)
    (huniv : ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V)
    (hdin : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W)
    (m : X ⊗ X ⟶ X)
    (hm : ∀ (V W : C) [HasRightDual V] [HasRightDual W], (ι V ⊗ₘ ι W) ≫ m =
      coendBraid Vᘁ V Wᘁ W ≫ @ι (V ⊗ W) hasRightDualTensor)
    (hl : ((λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C)) ▷ X ≫ m = (λ_ X).hom)
    (hr : X ◁ ((λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C)) ≫ m = (ρ_ X).hom)
    (ha : m ▷ X ≫ m = (α_ X X X).hom ≫ X ◁ m ≫ m) :
    ∃ B : CoendAlgebra C, ∃ h : B.X = X,
      (∀ (V : C) [HasRightDual V], B.ι V ≫ eqToHom h = ι V) ∧
        B.mul ≫ eqToHom h = (eqToHom h ⊗ₘ eqToHom h) ≫ m :=
  ⟨{ X := X, ι := ι, universal := huniv, dinatural := hdin, mul := m,
     tensor_ext := fun h => tensor_ext_of_universal ι huniv hdin h, mul_ι := hm,
     one := _, one_eq := rfl, one_mul := hl, mul_one := hr, mul_assoc := ha },
    rfl, fun _ _ => Category.comp_id _, by simp⟩

/-- A coend algebra is a monoid object of the braided category, with its product and its unit. -/
theorem exists_monObj : ∃ M : MonObj A.X, M.one = A.one ∧ M.mul = A.mul :=
  ⟨{ one := A.one, mul := A.mul, one_mul := A.one_mul, mul_one := A.mul_one,
     mul_assoc := A.mul_assoc }, rfl, rfl⟩

/-- In a closed braided category the unit laws and associativity follow from the formula for the
product on the maps `ι_V`: there the coend and the formula alone determine the coend algebra. -/
theorem laws_of_closed [MonoidalClosed C] {X : C}
    (ι : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ X)
    (huniv : ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V)
    (hdin : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W)
    (m : X ⊗ X ⟶ X)
    (hm : ∀ (V W : C) [HasRightDual V] [HasRightDual W], (ι V ⊗ₘ ι W) ≫ m =
      coendBraid Vᘁ V Wᘁ W ≫ @ι (V ⊗ W) hasRightDualTensor) :
    ((λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C)) ▷ X ≫ m = (λ_ X).hom ∧
      X ◁ ((λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C)) ≫ m = (ρ_ X).hom ∧
      m ▷ X ≫ m = (α_ X X X).hom ≫ X ◁ m ≫ m := by
  obtain ⟨A⟩ := CoendAlgebra.nonempty_of_universal ι huniv hdin
  obtain ⟨f, hf, -⟩ := A.universal X (fun V _ => ι V) hdin
  obtain ⟨g, hg, -⟩ := huniv A.X (fun V _ => A.ι V) A.dinatural
  have hgf : g ≫ f = 𝟙 X := (huniv X (fun V _ => ι V) hdin).unique
    (fun V _ => by rw [← Category.assoc, hg, hf]) fun V _ => Category.comp_id _
  let e : A.X ≅ X := ⟨f, g, hom_ext A fun V _ => by
    rw [← Category.assoc, hf, hg, Category.comp_id], hgf⟩
  obtain ⟨M, h₁, h₂⟩ := exists_monObj A
  have ho : (MonObj.ofIso e).one = (λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C) := by
    rw [MonObj.ofIso_one, h₁, A.one_eq, Category.assoc]
    exact congrArg _ (hf _)
  have hmul : (MonObj.ofIso e).mul = m := tensor_ext_of_universal ι huniv hdin fun V W _ _ => by
    have h := @hf (V ⊗ W) hasRightDualTensor
    rw [MonObj.ofIso_mul, h₂, hm, tensorHom_comp_tensorHom_assoc]
    change (ι V ≫ g ⊗ₘ ι W ≫ g) ≫ A.mul ≫ f = _
    rw [hg, hg, ← Category.assoc, A.mul_ι]
    erw [Category.assoc, h]
  rw [← ho, ← hmul]
  exact ⟨(MonObj.ofIso e).one_mul, (MonObj.ofIso e).mul_one, (MonObj.ofIso e).mul_assoc⟩

omit [BraidedCategory C] in
/-- Where the unit object is finitely presentable and tensoring on the right preserves colimits,
the coend of a coend algebra runs over finitely presentable objects: every object `V` with a
right dual, the index of a map `ι_V`, is finitely presentable.  In a tensor category of compactly
generated presentable categories the index objects are thus compact, as in the source. -/
theorem isFinitelyPresentable_index.{w} (V : C) [HasRightDual V]
    (hunit : IsFinitelyPresentable.{w} (𝟙_ C))
    (hR : ∀ Y : C, Limits.PreservesColimitsOfSize.{w, w} (tensorRight Y)) :
    IsFinitelyPresentable.{w} V :=
  isFinitelyPresentable_of_hasRightDual V hunit hR

omit [BraidedCategory C] in
/-- In a tensor category whose unit is compact, whose tensor product is cocontinuous and whose
compact objects have duals (a rigid one, in the source's sense) the coend runs over exactly the
compact objects. -/
theorem nonempty_hasRightDual_iff_isFinitelyPresentable.{w}
    (hunit : IsFinitelyPresentable.{w} (𝟙_ C))
    (hR : ∀ Y : C, Limits.PreservesColimitsOfSize.{w, w} (tensorRight Y))
    (hrigid : ∀ V : C, IsFinitelyPresentable.{w} V → Nonempty (HasRightDual V)) (V : C) :
    Nonempty (HasRightDual V) ↔ IsFinitelyPresentable.{w} V :=
  ⟨fun ⟨_⟩ => isFinitelyPresentable_index V hunit hR, hrigid V⟩

/-- In a locally presentable braided category whose tensor product preserves colimits, as a
braided tensor category in `Pr_c`, the pairs of the members of every universal dinatural family
are jointly epimorphic. -/
theorem tensor_ext_of_isLocallyPresentable.{w, u'} {D : Type u'} [Category.{w} D]
    [MonoidalCategory D] [BraidedCategory D] [IsLocallyPresentable.{w} D]
    [∀ Y : D, Limits.PreservesColimitsOfSize.{w, w} (tensorLeft Y)] {X : D}
    (ι : ∀ (V : D) [HasRightDual V], Vᘁ ⊗ V ⟶ X)
    (huniv : ∀ (M : D) (g : ∀ (V : D) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : D) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! h : X ⟶ M, ∀ (V : D) [HasRightDual V], ι V ≫ h = g V)
    (hdin : ∀ (V W : D) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W)
    {M : D} {f g : X ⊗ X ⟶ M}
    (h : ∀ (V W : D) [HasRightDual V] [HasRightDual W],
      (ι V ⊗ₘ ι W) ≫ f = (ι V ⊗ₘ ι W) ≫ g) : f = g :=
  have := fun Y : D => (tensorLeft Y).isLeftAdjoint_of_isLocallyPresentable
  tensor_ext_of_universal ι huniv hdin h

end General

section TensorCategory

open PrTensor Checks.InternalEnd

variable {k : Type u} [Field k]
  {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsPrTensor k A] [IsLocallyFinitelyPresentable.{u} A]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [IsPrTensor k P] {box : A × A ⥤ P} [box.Monoidal]

/-- **The coend algebra is `F_A = T (End_{A ⊠ A}(1))`.**  Let `A` be a rigid braided tensor
category in `Pr_c`: compactly generated, with a tensor product that is linear and cocontinuous in
each variable, and with duals of the compact objects.  Let `box : A × A ⥤ P` be the Deligne–Kelly
product `A ⊠ A` with its componentwise tensor product.  The tensor product of `A` is a cocontinuous
linear functor `T : A ⊠ A ⥤ A`, monoidal by the braiding, and the category `A ⊠ A` acts on `A`
through it.  The category `A` has a coend algebra, and every coend algebra of `A` is isomorphic, as
an algebra, to the image under `T` of the algebra of internal endomorphisms of the unit object,
whose object is `T^R(1)`. -/
theorem exists_tensorFunctor_toMon_iso
    (hA : ∀ V : A, IsFinitelyPresentable.{u} V → Nonempty (HasRightDual V))
    (hbox : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    ∃ (T : P ⥤ A) (_ : T.Monoidal) (_ : T.IsLeftAdjoint) (e : box ⋙ T ≅ tensor A),
      IsCocontinuousLinear k T ∧ NatTrans.IsMonoidal e.hom ∧ Nonempty (CoendAlgebra A) ∧
        (∀ F : CoendAlgebra A, Nonempty (F.toMon ≅ T.mapMon.obj (unitEnd T))) ∧
        Nonempty ((unitEnd T).X ≅ T.rightAdjoint.obj (𝟙_ A)) := by
  obtain ⟨T, hm, e, hT, he⟩ := exists_tensorFunctor hbox
  have := IsPrTensor.locallyPresentable k (A := P)
  have ⟨_, _, _⟩ := hT
  have := T.isLeftAdjoint_of_isLocallyPresentable
  obtain ⟨F, -⟩ := exists_toMon_eq hA hbox e
  exact ⟨T, hm, this, e, hT, he, ⟨F⟩, nonempty_toMon_iso hA hbox e, nonempty_unitEnd_iso T⟩

end TensorCategory

section ModuleCat

variable (k : Type u) [Field k]

variable {k} in
/-- Maps out of `X ⊗ V` are determined by their restrictions along the vectors of `V`. -/
theorem moduleCat_hom_ext_whiskerLeft {X V M : ModuleCat.{u} k} (u₁ u₂ : X ⊗ V ⟶ M)
    (h : ∀ f : 𝟙_ (ModuleCat k) ⟶ V, X ◁ f ≫ u₁ = X ◁ f ≫ u₂) : u₁ = u₂ := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a v => ?_)
  have h1 := congrArg (fun φ => φ.hom (a ⊗ₜ (1 : k)))
    (h (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at h1
  exact h1

/-- The coend algebra of all vector spaces, a compactly generated presentable category with a
cocontinuous tensor product: the unit object `k` with the evaluations as coend maps. -/
noncomputable def coendAlgebraModuleCat : CoendAlgebra (ModuleCat.{u} k) where
  X := 𝟙_ _
  ι V _ := ε_ V (Vᘁ)
  dinatural V W _ _ f := rightAdjointMate_comp_evaluation f
  universal M g hg := by
    let _ : HasRightDual (𝟙_ (ModuleCat.{u} k)) := hasRightDualUnit
    refine ⟨(ρ_ _).inv ≫ g (𝟙_ _), fun V _ => ?_, fun h' hh' => ?_⟩
    · refine moduleCat_hom_ext_whiskerLeft _ _ fun f => ?_
      rw [← hg _ _ f, ← rightAdjointMate_comp_evaluation_assoc f]
      change _ ≫ (ρ_ _).hom ≫ _ = _
      erw [Iso.hom_inv_id_assoc]
    · have h1 := hh' (𝟙_ _)
      change (ρ_ _).hom ≫ h' = _ at h1
      rw [← h1, Iso.inv_hom_id_assoc]
  mul := (λ_ _).hom
  tensor_ext {M f g} h := by
    let _ : HasRightDual (𝟙_ (ModuleCat.{u} k)) := hasRightDualUnit
    have h₁ := h (𝟙_ _) (𝟙_ _)
    have : IsIso (ε_ (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))ᘁ) :=
      inferInstanceAs (IsIso (ρ_ (𝟙_ (ModuleCat.{u} k))).hom)
    exact (cancel_epi _).1 h₁
  mul_ι V W _ _ := rightEvaluation_mul V W
  one := (λ_ _).inv ≫ (ρ_ _).hom
  one_eq := rfl
  one_mul := by monoidal
  mul_one := by monoidal
  mul_assoc := by monoidal

/-- The example of the source: for all vector spaces the coend algebra is `k`, the coend maps are
the evaluations, and every coend algebra has an isomorphism as unit. -/
theorem coendAlgebraModuleCat_values :
    (coendAlgebraModuleCat k).X = 𝟙_ _ ∧
      (∀ (V : ModuleCat.{u} k) [HasRightDual V], (coendAlgebraModuleCat k).ι V = ε_ V Vᘁ) ∧
      ∀ A : CoendAlgebra (ModuleCat.{u} k), IsIso A.one := by
  refine ⟨rfl, fun _ _ => rfl, fun A => ?_⟩
  obtain ⟨e, he, -⟩ := existsUnique_iso (coendAlgebraModuleCat k) A
  have h1 : IsIso (coendAlgebraModuleCat k).one :=
    inferInstanceAs (IsIso ((λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ (ρ_ _).hom))
  rw [← one_comp_iso (coendAlgebraModuleCat k) A e he]
  infer_instance

end ModuleCat

section FGModuleCat

variable (k : Type u) [Field k]

/-- The coend algebra of finite-dimensional vector spaces: the unit object `k`, with the
evaluations `ε_V : V* ⊗ V ⟶ k` as coend maps and the product and unit of `k`. -/
noncomputable def coendAlgebraFGModuleCat : CoendAlgebra (FGModuleCat.{u} k) where
  X := 𝟙_ _
  ι V _ := ε_ V (Vᘁ)
  dinatural V W _ _ f := rightAdjointMate_comp_evaluation f
  universal M g hg := by
    let _ : HasRightDual (𝟙_ (FGModuleCat.{u} k)) := hasRightDualUnit
    refine ⟨(ρ_ _).inv ≫ g (𝟙_ _), fun V _ => ?_, fun h' hh' => ?_⟩
    · refine FGModuleCat.hom_ext_whiskerLeft _ _ fun f => ?_
      rw [← hg _ _ f, ← rightAdjointMate_comp_evaluation_assoc f]
      change _ ≫ (ρ_ _).hom ≫ _ = _
      erw [Iso.hom_inv_id_assoc]
    · have h1 := hh' (𝟙_ _)
      change (ρ_ _).hom ≫ h' = _ at h1
      rw [← h1, Iso.inv_hom_id_assoc]
  mul := (λ_ _).hom
  tensor_ext {M f g} h := by
    let _ : HasRightDual (𝟙_ (FGModuleCat.{u} k)) := hasRightDualUnit
    have h₁ := h (𝟙_ _) (𝟙_ _)
    have : IsIso (ε_ (𝟙_ (FGModuleCat.{u} k)) (𝟙_ (FGModuleCat.{u} k))ᘁ) :=
      inferInstanceAs (IsIso (ρ_ (𝟙_ (FGModuleCat.{u} k))).hom)
    exact (cancel_epi _).1 h₁
  mul_ι V W _ _ := rightEvaluation_mul V W
  one := (λ_ _).inv ≫ (ρ_ _).hom
  one_eq := rfl
  one_mul := by monoidal
  mul_one := by monoidal
  mul_assoc := by monoidal

/-- The coend algebra of finite-dimensional vector spaces is the unit object, and its coend maps
are the evaluations. -/
theorem coendAlgebraFGModuleCat_ι (V : FGModuleCat.{u} k) [HasRightDual V] :
    (coendAlgebraFGModuleCat k).X = 𝟙_ _ ∧ (coendAlgebraFGModuleCat k).ι V = ε_ V Vᘁ :=
  ⟨rfl, rfl⟩

/-- For finite-dimensional vector spaces the unit `𝟙 ⟶ F` of every coend algebra is an
isomorphism: `F = 𝟙`. -/
theorem isIso_one (A : CoendAlgebra (FGModuleCat.{u} k)) : IsIso A.one := by
  obtain ⟨e, he, -⟩ := existsUnique_iso (coendAlgebraFGModuleCat k) A
  have h := one_comp_iso (coendAlgebraFGModuleCat k) A e he
  have h1 : IsIso (coendAlgebraFGModuleCat k).one :=
    inferInstanceAs (IsIso ((λ_ (𝟙_ (FGModuleCat.{u} k))).inv ≫ (ρ_ _).hom))
  rw [← h]
  infer_instance

/-- The zero object is not a coend algebra of the rational vector spaces of finite dimension. -/
theorem not_isZero_X (A : CoendAlgebra (FGModuleCat.{0} ℚ)) : ¬ Limits.IsZero A.X := by
  intro hz
  obtain ⟨c, hc⟩ := exists_one_comp_eq_id A
  have h0 : 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 0 := by
    rw [← hc, hz.eq_zero_of_tgt A.one, Limits.zero_comp]
  have h1 := congrArg (fun φ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
    φ.hom.hom (1 : ℚ)) h0
  exact one_ne_zero (α := ℚ) h1

end FGModuleCat

section CrossedSets

open CategoryTheory.CrossedRel

variable (G : Type) [Group G]

/-- The coend algebra of the crossed sets of a group `G`: the pairs `(s, c)` of elements
of `G`, under conjugation and with the degree `s⁻¹ c s c⁻¹`. -/
def coendAlgebraCrossed : CoendAlgebra (CrossedRel G) where
  X := coend G
  ι V _ := coendι V
  universal _ g hg := ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
    fun h' hh => coendDesc_unique g hg h' hh⟩
  dinatural V W _ _ f := coendι_dinatural V W f
  mul := coendMul
  tensor_ext h := tensor_ext_of_universal (fun V _ => coendι V)
    (fun _ g hg => ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
      fun h' hh => coendDesc_unique g hg h' hh⟩) (fun V W _ _ f => coendι_dinatural V W f) h
  mul_ι V W _ _ := coendι_mul V W
  one := coendOne
  one_eq := coendOne_eq
  one_mul := coendOne_mul
  mul_one := coendMul_one
  mul_assoc := coendMul_assoc

/-- The crossed sets of a group `G`, with the relations that respect the action and the degree,
form a braided category with duals, and it has a coend algebra: the pairs `(s, c)` of elements
of `G` with the coend maps, the product and the unit computed in
`Canon.Lemmas.CoendAlgebra.CrossedCoend`. -/
theorem exists_crossed :
    ∃ A : CoendAlgebra (CrossedRel G), ∃ h : A.X = coend G,
      (∀ (V : CrossedRel G) [HasRightDual V], A.ι V ≫ eqToHom h = coendι V) ∧
        A.mul ≫ eqToHom h = (eqToHom h ⊗ₘ eqToHom h) ≫ coendMul ∧
        A.one ≫ eqToHom h = coendOne :=
  ⟨coendAlgebraCrossed G, rfl, fun _ _ => Category.comp_id _,
    (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ coendMul) (id_tensorHom_id _ _).symm)),
    Category.comp_id _⟩

variable {G} in
/-- The coend maps of that coend algebra: for a crossed set `V`, with the dual `V*` that has the
same points, `ι_V` relates the points `v` of `V*` and `v'` of `V` to `(s, c)` exactly when `s`
is the degree of `v` and `v' = c • v`. -/
theorem crossed_ι (V : CrossedRel G) (v v' : V.α) (q : CoendPt G) :
    CrossedRel.Hom.rel ((coendAlgebraCrossed G).ι V) ((v, v') : V.α × V.α) q ↔
      q.base = V.deg v ∧ v' = q.move • v := by
  constructor
  · rintro ⟨v₀, h₀, h⟩
    obtain rfl : v = v₀ := h₀
    exact h
  · exact fun h => ⟨v, rfl, h⟩

variable {G} in
/-- The product of that coend algebra: `(s₁, c₁)` and `(s₂, c₂)` have a product exactly when
`c₂ = c₁ γ`, with `γ = s₁⁻¹ c₁ s₁ c₁⁻¹`, and it is `(s₁ γ s₂ γ⁻¹, c₁)`. -/
theorem crossed_mul (s₁ c₁ s₂ c₂ : G) (q : CoendPt G) :
    CrossedRel.Hom.rel (coendAlgebraCrossed G).mul
        ((⟨s₁, c₁⟩, ⟨s₂, c₂⟩) : CoendPt G × CoendPt G) q ↔
      c₂ = c₁ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹) ∧
        q = ⟨s₁ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹) * s₂ * (s₁⁻¹ * c₁ * s₁ * c₁⁻¹)⁻¹, c₁⟩ :=
  Iff.rfl

variable {G} in
/-- The unit of that coend algebra is made of the pairs `(1, c)`. -/
theorem crossed_one (q : CoendPt G) :
    CrossedRel.Hom.rel (coendAlgebraCrossed G).one PUnit.unit q ↔ q.base = 1 :=
  Iff.rfl

/-- Every coend algebra of the crossed sets of `G` is isomorphic to the pairs `(s, c)` by an
isomorphism that respects the coend maps and the products. -/
theorem exists_iso_crossed (A : CoendAlgebra (CrossedRel G)) :
    ∃ e : coend G ≅ A.X, (∀ (V : CrossedRel G) [HasRightDual V], coendι V ≫ e.hom = A.ι V) ∧
      coendMul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ A.mul := by
  obtain ⟨e, he, -⟩ := existsUnique_iso (coendAlgebraCrossed G) A
  exact ⟨e, he, mul_comp_iso (coendAlgebraCrossed G) A e he⟩

/-- No coend algebra of the crossed sets of the symmetric group `S₃` is commutative: in the
pairs `(s, c)` the product of `((0 1), 1)` and `((1 2), 1)` is `((0 1) (1 2), 1)`, and after the
braiding it is `((1 2) (0 1), 1)`. -/
theorem crossed_mul_ne_braiding_mul (A : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3)))) :
    A.mul ≠ (β_ A.X A.X).hom ≫ A.mul := by
  intro h
  obtain ⟨e, -, hm⟩ := exists_iso_crossed _ A
  refine coendMul_ne_braiding_coendMul ((cancel_mono e.hom).1 ?_)
  rw [Category.assoc, hm, ← braiding_naturality_assoc, ← h]

/-- The braid in the product matters: for every coend algebra of the crossed sets of `S₃`, and
the free crossed sets `V` and `W` on points of degrees `(0 1)` and `(1 2)`, the product of
`ι_V` and `ι_W` is not `ι_{V ⊗ W}` after the braid in which `V* ⊗ V` crosses `W*` by the
inverse braiding. -/
theorem crossed_mul_ι_ne_inverse_braid (A : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3))))
    (V W : CrossedRel (Equiv.Perm (Fin 3))) (hV : V = orbit (Equiv.swap 0 1))
    (hW : W = orbit (Equiv.swap 1 2)) :
    (A.ι V ⊗ₘ A.ι W) ≫ A.mul ≠
      ((α_ ((Vᘁ : CrossedRel _) ⊗ V) (Wᘁ : CrossedRel _) W).inv ≫
        (β_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V)).inv ▷ W ≫
        (α_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V) W).hom ≫
        (Wᘁ : CrossedRel _) ◁ (α_ (Vᘁ : CrossedRel _) V W).hom ≫
        (α_ (Wᘁ : CrossedRel _) (Vᘁ : CrossedRel _) (V ⊗ W)).inv) ≫
      @CoendAlgebra.ι _ _ _ _ A (V ⊗ W) hasRightDualTensor := by
  intro h
  obtain ⟨e, he, hm⟩ := exists_iso_crossed _ A
  have hV' : coendι V ≫ e.hom = A.ι V := he V
  have hW' : coendι W ≫ e.hom = A.ι W := he W
  have hVW : @coendι _ _ (V ⊗ W) hasRightDualTensor ≫ e.hom =
      @CoendAlgebra.ι _ _ _ _ A (V ⊗ W) hasRightDualTensor :=
    @he (V ⊗ W) hasRightDualTensor
  refine coendι_mul_ne_inverse_braid V W hV hW ((cancel_mono e.hom).1 ?_)
  rw [Category.assoc, hm, tensorHom_comp_tensorHom_assoc, hV', hW', h]
  exact ((Category.assoc _ _ _).trans (congrArg _ hVW)).symm

end CrossedSets

end CoendAlgebraSanity

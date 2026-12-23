import Canon.BraidedDualizability.BrFus.Proofs.Closure.Balanced
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Products
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Units
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.PrTensor.SubBrTens

/-!
# The sub-4-category of braided fusion categories

In characteristic zero the braided fusion categories, the multifusion central algebras between
them, the finite semisimple centered bimodule categories and the compact-preserving centered
bimodule functors are closed under units, products and composites at each level.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 4.8 and Section 5.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

namespace BraidedDualizability.Closure

open SubBrTens.IsBrFus

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CenteredBimod.leftAction CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- A braided fusion category is multifusion as a tensor category. -/
theorem isPrMultifusion_of_isObj {X : BrTensCat k} (h : IsObj X) :
    IsPrMultifusion k X.toTensCat.carrier :=
  h.1.2.1

/-- A 1-morphism of `BrFus`, with its source and target. -/
def IsOneCell {A B : BrTensCat k} (C : CentralAlg A B) : Prop :=
  IsObj A ∧ IsObj B ∧ IsOne C

/-- A 2-morphism of `BrFus`, with its source and target. -/
def IsTwoCell {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D) : Prop :=
  IsOneCell C ∧ IsOneCell D ∧ IsTwo M

/-- A 3-morphism of `BrFus`, with its source and target. -/
def IsThreeCell {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
    (f : M ⟶ N) : Prop :=
  IsTwoCell M ∧ IsTwoCell N ∧ IsThree f

variable [CharZero k] {A₁ A₂ A₃ : BrTensCat k}

/-- The 1-morphisms of `BrFus` are closed under composition. -/
theorem isOneCell_composite {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : CentralAlg.Composite C D E) (hC : IsOneCell C)
    (hD : IsOneCell D) : IsOneCell E :=
  let _ : MonoidalRightAction A₂.toTensCat.carrier C.toTensCat.carrier := C.rightAction
  let _ : MonoidalLeftAction A₂.toTensCat.carrier D.toTensCat.carrier := D.leftAction
  ⟨hC.1, hD.2.1, isPrMultifusion_balanced (A := A₂.toTensCat) (C := C.toTensCat)
    (D := D.toTensCat) (E := E.toTensCat) (isPrMultifusion_of_isObj hC.2.1)
    C.rightAction_isCocontinuousBilinear
    (PrTensorLemmas.leftAction_isCocontinuousBilinear D) c.isRelativeDeligneKellyProduct
    hC.2.2 hD.2.2⟩

/-- The 1-morphisms of `BrFus` are closed under the Deligne–Kelly product. -/
theorem isOneCell_product {X Y X' Y' XX YY : BrTensCat k} {C : CentralAlg X Y}
    {C' : CentralAlg X' Y'} {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
    {E : CentralAlg XX YY} (P : CentralAlg.Product C C' PX PY E) (hC : IsOneCell C)
    (hC' : IsOneCell C') : IsOneCell E :=
  ⟨isObj_product PX hC.1 hC'.1, isObj_product PY hC.2.1 hC'.2.1,
    isPrMultifusion_product P.toProduct hC.2.2 hC'.2.2⟩

/-- The 2-morphisms of `BrFus` are closed under composition along a 1-morphism. -/
theorem isTwoCell_composite {C D E : CentralAlg A₁ A₂}
    {M : CenteredBimod C D} {N : CenteredBimod D E} {Q : CenteredBimod C E}
    (c : CenteredBimod.Composite M N Q) (hM : IsTwoCell M) (hN : IsTwoCell N) :
    IsTwoCell Q :=
  ⟨hM.1, hN.2.1, isFiniteSemisimple_balanced (A := D.toTensCat) hM.2.1.2.2
    M.toBimodCatB.rightAction_bilinear N.toBimodCatB.leftAction_bilinear
    c.toComposite.isRelativeDeligneKellyProduct hM.2.2 hN.2.2⟩

/-- The 2-morphisms of `BrFus` are closed under composition along an object. -/
theorem isTwoCell_hcomposite {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
    {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂} {CC DD : CentralAlg A₁ A₃}
    {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
    {Q : CenteredBimod CC DD} (c : CenteredBimod.HComposite M N cC cD Q) (hM : IsTwoCell M)
    (hN : IsTwoCell N) : IsTwoCell Q :=
  let _ : MonoidalRightAction A₂.toTensCat.carrier M.carrier := M.rightAction
  let _ : MonoidalLeftAction A₂.toTensCat.carrier N.carrier := N.leftAction
  ⟨isOneCell_composite cC hM.1 hN.1, isOneCell_composite cD hM.2.1 hN.2.1,
    isFiniteSemisimple_balanced (A := A₂.toTensCat) (isPrMultifusion_of_isObj hM.1.2.1)
      (PrTensorLemmas.centeredRightAction_isCocontinuousBilinear M)
      (PrTensorLemmas.centeredLeftAction_isCocontinuousBilinear N)
      c.isRelativeDeligneKellyProduct hM.2.2 hN.2.2⟩

/-- The 2-morphisms of `BrFus` are closed under the Deligne–Kelly product. -/
theorem isTwoCell_product {X Y X' Y' XX YY : BrTensCat k} {C D : CentralAlg X Y}
    {C' D' : CentralAlg X' Y'} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
    {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
    {CC DD : CentralAlg XX YY} {PC : CentralAlg.Product C C' PX PY CC}
    {PD : CentralAlg.Product D D' PX PY DD} {Q : CenteredBimod CC DD}
    (P : CenteredBimod.Product M M' PC PD Q) (hM : IsTwoCell M) (hM' : IsTwoCell M') :
    IsTwoCell Q :=
  ⟨isOneCell_product PC hM.1 hM'.1, isOneCell_product PD hM.2.1 hM'.2.1,
    isFiniteSemisimple_deligneKelly P.toExternalProduct.isDeligneKellyProduct hM.2.2 hM'.2.2⟩

/-- The 3-morphisms of `BrFus` are closed under composition along a 1-morphism. -/
theorem isThreeCell_induced {C D E : CentralAlg A₁ A₂} {M M' : CenteredBimod C D}
    {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E} (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    (hh : CenteredBimod.IsInducedFunctor c c' f g h) (hf : IsThreeCell f) (hg : IsThreeCell g) :
    IsThreeCell h := by
  refine ⟨isTwoCell_composite c hf.1 hg.1, isTwoCell_composite c' hf.2.1 hg.2.1, ?_⟩
  obtain ⟨e, -⟩ := hh
  have := h.toHom.preservesColimits
  exact preservesCompactObjects_balanced (A := D.toTensCat) hf.1.2.1.2.2
    M.toBimodCatB.rightAction_bilinear N.toBimodCatB.leftAction_bilinear
    M'.toBimodCatB.rightAction_bilinear N'.toBimodCatB.leftAction_bilinear
    c.toComposite.isRelativeDeligneKellyProduct hf.1.2.2 hg.1.2.2
    c'.toComposite.isRelativeDeligneKellyProduct hf.2.1.2.2 hg.2.1.2.2
    h.toHom.toBimoduleFunctor.toFunctor f.toHom.toBimoduleFunctor.toFunctor
    g.toHom.toBimoduleFunctor.toFunctor e hf.2.2 hg.2.2

/-- The 3-morphisms of `BrFus` are closed under composition along an object. -/
theorem isThreeCell_hinduced {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
    {M M' : CenteredBimod C₁ D₁} {N N' : CenteredBimod C₂ D₂} {CC DD : CentralAlg A₁ A₃}
    {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
    {Q Q' : CenteredBimod CC DD} (c : CenteredBimod.HComposite M N cC cD Q)
    (c' : CenteredBimod.HComposite M' N' cC cD Q') {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'}
    (hh : CenteredBimod.IsHInducedFunctor c c' f g h) (hf : IsThreeCell f)
    (hg : IsThreeCell g) : IsThreeCell h := by
  refine ⟨isTwoCell_hcomposite c hf.1 hg.1, isTwoCell_hcomposite c' hf.2.1 hg.2.1, ?_⟩
  obtain ⟨e, -⟩ := hh
  let _ : MonoidalRightAction A₂.toTensCat.carrier M.carrier := M.rightAction
  let _ : MonoidalLeftAction A₂.toTensCat.carrier N.carrier := N.leftAction
  let _ : MonoidalRightAction A₂.toTensCat.carrier M'.carrier := M'.rightAction
  let _ : MonoidalLeftAction A₂.toTensCat.carrier N'.carrier := N'.leftAction
  have := h.toHom.preservesColimits
  exact preservesCompactObjects_balanced (A := A₂.toTensCat)
    (isPrMultifusion_of_isObj hf.1.1.2.1)
    (PrTensorLemmas.centeredRightAction_isCocontinuousBilinear M)
    (PrTensorLemmas.centeredLeftAction_isCocontinuousBilinear N)
    (PrTensorLemmas.centeredRightAction_isCocontinuousBilinear M')
    (PrTensorLemmas.centeredLeftAction_isCocontinuousBilinear N')
    c.isRelativeDeligneKellyProduct hf.1.2.2 hg.1.2.2
    c'.isRelativeDeligneKellyProduct hf.2.1.2.2 hg.2.1.2.2
    h.toHom.toBimoduleFunctor.toFunctor f.toHom.toBimoduleFunctor.toFunctor
    g.toHom.toBimoduleFunctor.toFunctor e hf.2.2 hg.2.2

/-- The 3-morphisms of `BrFus` are closed under the Deligne–Kelly product. -/
theorem isThreeCell_product {X Y X' Y' XX YY : BrTensCat k} {C D : CentralAlg X Y}
    {C' D' : CentralAlg X' Y'} {M N : CenteredBimod C D} {M' N' : CenteredBimod C' D'}
    {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
    {CC DD : CentralAlg XX YY} {PC : CentralAlg.Product C C' PX PY CC}
    {PD : CentralAlg.Product D D' PX PY DD} {Q R : CenteredBimod CC DD}
    (E : CenteredBimod.Product M M' PC PD Q) (E' : CenteredBimod.Product N N' PC PD R)
    {f : M ⟶ N} {f' : M' ⟶ N'} {h : Q ⟶ R}
    (hh : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct f.toHom f'.toHom
      h.toHom)
    (hf : IsThreeCell f) (hf' : IsThreeCell f') : IsThreeCell h := by
  refine ⟨isTwoCell_product E hf.1 hf'.1, isTwoCell_product E' hf.2.1 hf'.2.1, ?_⟩
  obtain ⟨e, -⟩ := hh
  have := h.toHom.preservesColimits
  exact preservesCompactObjects_deligneKelly E.toExternalProduct.isDeligneKellyProduct
    hf.1.2.2 hf'.1.2.2 E'.toExternalProduct.isDeligneKellyProduct hf.2.1.2.2 hf'.2.1.2.2
    h.toHom.toBimoduleFunctor.toFunctor f.toHom.toBimoduleFunctor.toFunctor
    f'.toHom.toBimoduleFunctor.toFunctor e hf.2.2 hf'.2.2

variable (k) in
/-- In characteristic zero the braided fusion categories, the multifusion central algebras
between them, the finite semisimple centered bimodule categories between those and the
compact-preserving functors between these form a sub-4-category of `BrTens`. -/
def brFus : SubBrTens k where
  obj := IsObj
  one := IsOneCell
  two := IsTwoCell
  three := IsThreeCell
  obj_source h := h.1
  obj_target h := h.2.1
  one_source h := h.1
  one_target h := h.2.1
  two_source h := h.1
  two_target h := h.2.1
  obj_vect := isObj_vect
  obj_product := isObj_product
  one_regular hX := ⟨hX, hX, hX.1.2.1⟩
  one_composite := isOneCell_composite
  one_product := isOneCell_product
  two_regular hC := ⟨hC, hC, isFiniteSemisimple_of_isPrMultifusion _ hC.2.2⟩
  two_composite := isTwoCell_composite
  two_hcomposite := isTwoCell_hcomposite
  two_product := isTwoCell_product
  three_id h := ⟨h, h, fun _ hX => hX⟩
  three_comp hf hg := ⟨hf.1, hg.2.1, fun X hX => hg.2.2 _ (hf.2.2 X hX)⟩
  three_induced := isThreeCell_induced
  three_hinduced := isThreeCell_hinduced
  three_product := isThreeCell_product

variable (k) in
/-- In characteristic zero this sub-4-category is `BrFus`. -/
theorem isBrFus_brFus : (brFus k).IsBrFus :=
  ⟨‹CharZero k›, fun _ => Iff.rfl,
    fun {X Y} _ => ⟨fun h => h.2.2, fun h => ⟨X.2, Y.2, h⟩⟩,
    fun {_ _ C D} _ => ⟨fun h => h.2.2, fun h => ⟨C.2, D.2, h⟩⟩,
    fun {_ _ _ _ M N} _ => ⟨fun h => h.2.2, fun h => ⟨M.2, N.2, h⟩⟩⟩

variable (k) in
/-- In characteristic zero `BrTens` has a sub-4-category that is `BrFus`. -/
theorem exists_isBrFus : ∃ S : SubBrTens k, S.IsBrFus :=
  ⟨brFus k, isBrFus_brFus k⟩

end BraidedDualizability.Closure

import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality
import Canon.Lemmas.ComplementaryLemmas.SheafDuality.Pairs
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe w v u

open CategoryTheory MonoidalCategory Opposite Limits AlgebraicGeometry ZeroObject

noncomputable section

namespace SingularSupportBettiDualitySanity

open ComplementaryLemmas

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [Preadditive V] [HasZeroObject V]
  [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  (Y : SheafDualityData.{w} V)

/-- Characterisation: `C·_c(Y, -)` is left adjoint to `π^!`. Catches `C·_c` taken to be `π_*`.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
theorem compactlySupportedCochains_adj :
    Nonempty (Y.compactlySupportedCochains ⊣ Y.dualizing) :=
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- Characterisation: for every carrier, `C·_c(Y, -)` is triangulated, with the shift structure
induced through `C·_c ⊣ π^!`, so `C·_c(Y, F[n]) ≅ C·_c(Y, F)[n]`. Catches a carrier whose sheaf
operations are not exact.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
theorem compactlySupportedCochains_isTriangulated :
    Y.compactlySupportedCochains.IsTriangulated ∧ ∀ (F : Y.Shv) (n : ℤ),
      Nonempty (Y.compactlySupportedCochains.obj ((shiftFunctor Y.Shv n).obj F) ≅
        (shiftFunctor V n).obj (Y.compactlySupportedCochains.obj F)) :=
  ⟨inferInstance, fun F n => ⟨(Y.compactlySupportedCochains.commShiftIso n).app F⟩⟩

/-- Along a chart `f : S → Y`, `C·_c(Y, f_! -) ≅ C·_c(S, -)` (composing adjunctions). -/
def chartIso {Y : SheafDualityData.{w} V} (f : Y.Chart) :
    f.lowerShriek ⋙ Y.compactlySupportedCochains ≅ f.S.compactlySupportedCochains :=
  Adjunction.leftAdjointUniq
    ((f.adj.comp (Adjunction.ofIsRightAdjoint Y.dualizing)).ofNatIsoRight f.dualizingIso.symm)
    (Adjunction.ofIsRightAdjoint _)

/-- Characterisation (G.15): for every chart `f : S → Y`, `C·_c(Y, f_! F) ≅ C·_c(S, F)`.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
theorem compactlySupportedCochains_chart (f : Y.Chart) (F : f.S.Shv) :
    Nonempty (Y.compactlySupportedCochains.obj (f.lowerShriek.obj F) ≅
      f.S.compactlySupportedCochains.obj F) :=
  ⟨(chartIso f).app F⟩

/-- Characterisation: a Verdier duality functor is unique up to isomorphism. Catches a carrier in
which `Hom(F, D F') → Hom(C·_c(F ⊗^* F'), e)` is not required invertible.
Catalogue: rt-def-verdier-duality-functor. -/
theorem VerdierDuality.nonempty_iso {Y : SheafDualityData.{w} V} (σ σ' : Y.VerdierDuality)
    (F : Y.Shvᵒᵖ) : Nonempty (σ.dual.obj F ≅ σ'.dual.obj F) :=
  ⟨Yoneda.fullyFaithful.preimageIso (σ.iso.app F ≪≫ σ'.iso.symm.app F)⟩

/-- `Hom(-, D(W · e_Y)) ≅ Hom(-, (W^∨ · e_Y)[2n])` when `ω_Y ≅ e_Y[2n]`, by
`Hom(F, D(π^*W)) ≅ Hom(C·_c(F) ⊗ W, e) ≅ Hom(C·_c F, W^∨) ≅ Hom(F, π^!W^∨)`. -/
def testYonedaIso {Y : SheafDualityData.{w} V} (σ : Y.VerdierDuality) (W Wd : V)
    [ExactPairing Wd W] (n : ℤ)
    (h : Y.dualizing.obj (𝟙_ V) ≅ (shiftFunctor Y.Shv (2 * n)).obj (Y.constant.obj (𝟙_ V))) :
    yoneda.obj (σ.dual.obj (op ((Y.act.obj W).obj (Y.constant.obj (𝟙_ V))))) ≅
      yoneda.obj ((shiftFunctor Y.Shv (2 * n)).obj ((Y.act.obj Wd).obj (Y.constant.obj (𝟙_ V)))) :=
  let cc := Y.compactlySupportedCochains
  let e : Y.tensorStar.flip.obj ((Y.act.obj W).obj (Y.constant.obj (𝟙_ V))) ⋙ cc ≅
      cc ⋙ tensorLeft W :=
    Functor.isoWhiskerRight (Y.tensorStar.flip.mapIso (Y.constantIso.app W).symm ≪≫
      Y.tensorStarConstant.app W) cc ≪≫ Y.projection.app W
  σ.iso.app _ ≪≫ Iso.refl _ ≪≫ Functor.isoWhiskerRight (NatIso.op e).symm _ ≪≫
    Functor.isoWhiskerLeft cc.op
      ((tensorLeftAdjunction Wd W).compYonedaIso.app (𝟙_ V)).symm ≪≫
    ((Adjunction.ofIsRightAdjoint Y.dualizing).compYonedaIso.app _).symm ≪≫
    yoneda.mapIso (Y.dualizing.mapIso (ρ_ Wd) ≪≫ Y.dualizingIso.app Wd ≪≫
      (Y.act.obj Wd).mapIso h ≪≫ ((Y.act.obj Wd).commShiftIso (2 * n)).app _)

/-- Test (§G.5.9, hypothesis form): if `ω_Y ≅ e_Y[2n]` (a ball of complex dimension `n`), then
`D(W · e_Y) ≅ (W^∨ · e_Y)[2n]` for `W` with a dual `W^∨`. Catches `C·` in place of `C·_c`, a
covariant `D`, a missing dual or a missing shift.
Catalogue: rt-def-verdier-duality-functor. -/
theorem verdierDuality_test {Y : SheafDualityData.{w} V} (σ : Y.VerdierDuality) (W Wd : V)
    [ExactPairing Wd W] (n : ℤ)
    (h : Y.dualizing.obj (𝟙_ V) ≅ (shiftFunctor Y.Shv (2 * n)).obj (Y.constant.obj (𝟙_ V))) :
    Nonempty (σ.dual.obj (op ((Y.act.obj W).obj (Y.constant.obj (𝟙_ V)))) ≅
      (shiftFunctor Y.Shv (2 * n)).obj ((Y.act.obj Wd).obj (Y.constant.obj (𝟙_ V)))) :=
  ⟨Yoneda.fullyFaithful.preimageIso (testYonedaIso σ W Wd n h)⟩

/-- `F ⊗^* F' ≅ F' ⊗^* F`, from the swap. -/
def tensorStarSwap (F F' : Y.Shv) :
    (Y.tensorStar.obj F).obj F' ≅ (Y.tensorStar.obj F').obj F :=
  Y.diagPullback.mapIso ((Y.boxSwap.app F').app F) ≪≫ Y.swapDiagPullback.app _

/-- Characterisation: `Hom(F, D F') ≃ Hom(F', D F)` (symmetry of `⊗^*`). Catches a pairing that
is not symmetric.
Catalogue: rt-def-verdier-duality-functor. -/
theorem verdierDuality_symm {Y : SheafDualityData.{w} V} (σ : Y.VerdierDuality) (F F' : Y.Shv) :
    Nonempty ((F ⟶ σ.dual.obj (op F')) ≃ (F' ⟶ σ.dual.obj (op F))) :=
  ⟨((σ.iso.app (op F')).app (op F)).toEquiv.trans
    (((Y.compactlySupportedCochains.mapIso (tensorStarSwap Y F F')).homCongr
      (Iso.refl (𝟙_ V))).trans ((σ.iso.app (op F)).app (op F')).toEquiv.symm)⟩

/-- Characterisation: `un-ren` restricted to `Shv(Y)^constr` is the inclusion.
Catalogue: rt-con-monoidal-module-structures-shv-ren-shv. -/
theorem RenormalizedTensor.unRen_ins {Y : SheafDualityData.{w} V}
    {t : Y.Shv ⥤ Y.Shv ⥤ Y.Shv} (ρ : Y.RenormalizedTensor t) :
    Nonempty (ρ.ins ⋙ ρ.unRen ≅ Y.constructible.ι) :=
  ⟨ρ.insUnRen⟩

/-- Characterisation: maps in `Shv(Y)^ren` from a constructible object into a tensor product of
constructible objects are computed in `Shv(Y)^constr`: `Hom(ins c, ins c₁ ⊗ ins c₂) ≃
Hom(c, c₁ ⊗ c₂)`. Catches a monoidal structure on `Shv(Y)^ren` not induced from `⊗` on the
constructibles, or an `ins` that is not fully faithful.
Catalogue: rt-con-monoidal-module-structures-shv-ren-shv. -/
theorem RenormalizedTensor.homEquiv_ins_tensor {Y : SheafDualityData.{w} V}
    {t : Y.Shv ⥤ Y.Shv ⥤ Y.Shv} (ρ : Y.RenormalizedTensor t)
    (c c₁ c₂ : Y.constructible.FullSubcategory) :
    Nonempty ((ρ.ins.obj c ⟶ ρ.ins.obj c₁ ⊗ ρ.ins.obj c₂) ≃
      (c.obj ⟶ (t.obj c₁.obj).obj c₂.obj)) :=
  ⟨((Iso.refl _).homCongr (ρ.insTensor.app (c₁, c₂))).trans
    ((Functor.FullyFaithful.ofFullyFaithful ρ.ins).homEquiv.symm.trans
      Y.constructible.fullyFaithfulι.homEquiv)⟩

open DirectSum in
/-- Bijectivity of `⨁ᵢ (X ⟶ Yᵢ) → (X ⟶ ∐ Y)` transfers along additive bijections of the
`Hom` groups compatible with the coproduct inclusions. -/
theorem bijective_homCoproduct_of_addEquiv {C : Type*} {D : Type*} [Category.{v} C]
    [Preadditive C] [Category.{v} D] [Preadditive D] {ι : Type v} [DecidableEq ι] {X : C} {X' : D}
    {Z : ι → C} {Z' : ι → D} [HasCoproduct Z] [HasCoproduct Z']
    (e : ∀ i, (X ⟶ Z i) ≃+ (X' ⟶ Z' i)) (E : (X ⟶ ∐ Z) ≃+ (X' ⟶ ∐ Z'))
    (hE : ∀ i g, E (g ≫ Sigma.ι Z i) = e i g ≫ Sigma.ι Z' i)
    (h : Function.Bijective (DirectSum.toAddMonoid fun i =>
      Preadditive.rightComp X (Sigma.ι Z i) : (⨁ i, (X ⟶ Z i)) →+ _)) :
    Function.Bijective (DirectSum.toAddMonoid fun i =>
      Preadditive.rightComp X' (Sigma.ι Z' i) : (⨁ i, (X' ⟶ Z' i)) →+ _) := by
  have key : (DirectSum.toAddMonoid fun i => Preadditive.rightComp X' (Sigma.ι Z' i) :
      (⨁ i, (X' ⟶ Z' i)) →+ _) = E.toAddMonoidHom.comp ((DirectSum.toAddMonoid fun i =>
        Preadditive.rightComp X (Sigma.ι Z i)).comp
          (DFinsupp.mapRange.addEquiv fun i => (e i).symm).toAddMonoidHom) := by
    refine DirectSum.addHom_ext fun i g => ?_
    have hm : (DFinsupp.mapRange.addEquiv fun i => (e i).symm) (of _ i g) =
        of (fun i => X ⟶ Z i) i ((e i).symm g) :=
      DFinsupp.mapRange_single (hf := fun i => map_zero (e i).symm)
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply, hm,
      toAddMonoid_of]
    exact ((hE i _).trans (by rw [AddEquiv.apply_symm_apply]; rfl)).symm
  rw [key]
  exact E.bijective.comp (h.comp (DFinsupp.mapRange.addEquiv _).bijective)

/-- `f ↦ i.inv ≫ f`, an additive bijection `(X ⟶ Z) ≃+ (X' ⟶ Z)` for `i : X ≅ X'`. -/
def precompAddEquiv {C : Type*} [Category.{v} C] [Preadditive C] {X X' : C} (i : X ≅ X')
    (Z : C) : (X ⟶ Z) ≃+ (X' ⟶ Z) where
  toFun f := i.inv ≫ f
  invFun f := i.hom ≫ f
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := Preadditive.comp_add _ _ _ _ _ _

/-- `f ↦ f ≫ i.hom`, an additive bijection `(X ⟶ Z) ≃+ (X ⟶ Z')` for `i : Z ≅ Z'`. -/
def postcompAddEquiv {C : Type*} [Category.{v} C] [Preadditive C] (X : C) {Z Z' : C}
    (i : Z ≅ Z') : (X ⟶ Z) ≃+ (X ⟶ Z') where
  toFun f := f ≫ i.hom
  invFun f := f ≫ i.inv
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := Preadditive.add_comp _ _ _ _ _ _

/-- `H.map` as an additive bijection, for `H` additive and fully faithful. -/
def mapAddEquiv {C : Type*} {D : Type*} [Category.{v} C] [Preadditive C] [Category.{v} D]
    [Preadditive D] (H : D ⥤ C) [H.Full] [H.Faithful] [H.Additive] (A B : D) :
    (A ⟶ B) ≃+ (H.obj A ⟶ H.obj B) :=
  AddEquiv.mk' (Functor.FullyFaithful.ofFullyFaithful H).homEquiv fun _ _ => H.map_add

/-- Compactness is invariant under isomorphism. -/
theorem isHomCoproductCompact_of_iso {C : Type*} [Category.{v} C] [Preadditive C] {X X' : C}
    (i : X ≅ X') (h : IsHomCoproductCompact X) : IsHomCoproductCompact X' :=
  fun ι _ Z _ => bijective_homCoproduct_of_addEquiv (fun j => precompAddEquiv i (Z j))
    (precompAddEquiv i _) (fun _ _ => (Category.assoc _ _ _).symm) (h ι Z)

/-- `X` is compact if `H X` is, for `H` additive, fully faithful and preserving the
coproducts, which exist in its target. -/
theorem isHomCoproductCompact_of_map {C : Type*} {D : Type*} [Category.{v} C] [Preadditive C]
    [Category.{v} D] [Preadditive D] (H : D ⥤ C) [H.Full] [H.Faithful] [H.Additive]
    [∀ J : Type v, HasColimitsOfShape (Discrete J) C]
    [∀ J : Type v, PreservesColimitsOfShape (Discrete J) H] {X : D}
    (h : IsHomCoproductCompact (H.obj X)) : IsHomCoproductCompact X := fun ι _ Z _ =>
  bijective_homCoproduct_of_addEquiv (fun j => (mapAddEquiv H X (Z j)).symm)
    ((postcompAddEquiv _ (PreservesCoproduct.iso H Z).symm).trans (mapAddEquiv H X _).symm)
    (fun j g => (Functor.FullyFaithful.ofFullyFaithful H).map_injective (by
      change H.map ((Functor.FullyFaithful.ofFullyFaithful H).preimage
          ((g ≫ Sigma.ι (fun j => H.obj (Z j)) j) ≫ (PreservesCoproduct.iso H Z).inv)) =
        H.map ((Functor.FullyFaithful.ofFullyFaithful H).preimage g ≫ Sigma.ι Z j)
      simp))
    (h ι (fun j => H.obj (Z j)))

/-- Non-instance (hypothesis form, every carrier): if some constructible object is not compact
in `Shv(Y)`, then for no renormalized tensor structure is `un-ren` an equivalence; in particular
`Ren := Shv(Y)`, `un-ren := 𝟭` is rejected (as for `Y = pt/G`, where the constant sheaf is
constructible but not compact, and `Shv(pt/G)^ren ≠ Shv(pt/G)`). Catches a `Shv(Y)^ren` tied to
the constructibles by orthogonal generation only, not compact generation.
Catalogue: rt-con-monoidal-module-structures-shv-ren-shv. -/
theorem RenormalizedTensor.not_isEquivalence_unRen_of_not_isHomCoproductCompact
    {Y : SheafDualityData.{w} V} {t : Y.Shv ⥤ Y.Shv ⥤ Y.Shv} (ρ : Y.RenormalizedTensor t)
    (c : Y.constructible.FullSubcategory) (hc : ¬ IsHomCoproductCompact c.obj) :
    ¬ ρ.unRen.IsEquivalence := by
  intro hE
  have : ρ.unRen.inv.Additive := Functor.additive_of_preserves_binary_products _
  exact hc (isHomCoproductCompact_of_map ρ.unRen.inv (isHomCoproductCompact_of_iso
    (ρ.unRen.asEquivalence.unitIso.app _ ≪≫ ρ.unRen.inv.mapIso (ρ.insUnRen.app c))
    (ρ.isCompact_ins c)))

/-- Where boxes generate `Shv(Y × Y)`, the tensor square is all of it. -/
theorem boxClosure_of_isGeneratedByBoxes {Y : SheafDualityData.{w} V}
    (h : Y.IsGeneratedByBoxes) (G : Y.ShvSq) : boxClosure Y.box G :=
  fun Q _ hb => h Q (fun F₁ F₂ => hb _ (ObjectProperty.ofObj_apply _ (F₁, F₂))) inferInstance
    inferInstance (fun _ => inferInstance) G

/-- Where boxes generate `Shv(Y × Y)`, the inclusion of the tensor square is an
equivalence. -/
theorem isEquivalence_boxClosure {Y : SheafDualityData.{w} V} (h : Y.IsGeneratedByBoxes) :
    (boxClosure Y.box).ι.IsEquivalence where
  essSurj := ⟨fun G => ⟨⟨G, boxClosure_of_isGeneratedByBoxes h G⟩, ⟨Iso.refl _⟩⟩⟩

/-- Where boxes generate `Shv(Y × Y)`, the inverse of that equivalence. -/
abbrev toBoxClosure {Y : SheafDualityData.{w} V} (h : Y.IsGeneratedByBoxes) :
    Y.ShvSq ⥤ (boxClosure Y.box).FullSubcategory :=
  (boxClosure Y.box).lift (𝟭 _) (boxClosure_of_isGeneratedByBoxes h)

/-- It is an equivalence. -/
theorem isEquivalence_toBoxClosure {Y : SheafDualityData.{w} V} (h : Y.IsGeneratedByBoxes) :
    (toBoxClosure h).IsEquivalence where
  essSurj := ⟨fun G => ⟨G.obj, ⟨Iso.refl _⟩⟩⟩

/-- Where boxes generate `Shv(Y × Y)`, a duality datum on the tensor square is a
self-duality on `Shv(Y × Y)`. -/
def selfDualityOfDatum {Y : SheafDualityData.{w} V} {ev : Y.Shv ⥤ Y.Shv ⥤ V}
    (h : Y.IsGeneratedByBoxes)
    (σ : DualityDatum Y.act (boxLift Y.box) ev) :
    Y.SelfDuality ev :=
  have := isEquivalence_toBoxClosure h
  { isTensorProduct := h
    unit := σ.unit.obj
    contract := toBoxClosure h ⋙ σ.contract
    contract_box := σ.contract_box
    continuous_contract F J := by
      have := σ.continuous_contract F J
      exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
        (toBoxClosure h ⋙ σ.contract.flip.obj F))
    commShift_contract F :=
      inferInstanceAs ((toBoxClosure h ⋙ σ.contract.flip.obj F).CommShift ℤ)
    isTriangulated_contract F := by
      have := σ.isTriangulated_contract F
      exact inferInstanceAs (toBoxClosure h ⋙ σ.contract.flip.obj F).IsTriangulated
    zigzag := σ.zigzag
    contractDual := toBoxClosure h ⋙ σ.contractDual
    contractDual_box := σ.contractDual_box
    continuous_contractDual F J := by
      have := σ.continuous_contractDual F J
      exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
        (toBoxClosure h ⋙ σ.contractDual.flip.obj F))
    commShift_contractDual F :=
      inferInstanceAs ((toBoxClosure h ⋙ σ.contractDual.flip.obj F).CommShift ℤ)
    isTriangulated_contractDual F := by
      have := σ.isTriangulated_contractDual F
      exact inferInstanceAs (toBoxClosure h ⋙ σ.contractDual.flip.obj F).IsTriangulated
    zigzagDual := σ.zigzagDual }

/-- A self-duality with tensor square `Shv(Y × Y)`, on the part generated by boxes. -/
def datumOfSelfDuality {Y : SheafDualityData.{w} V} {ev : Y.Shv ⥤ Y.Shv ⥤ V}
    (σ : Y.SelfDuality ev) :
    DualityDatum Y.act (boxLift Y.box) ev :=
  have := isEquivalence_boxClosure σ.isTensorProduct
  { unit := ⟨σ.unit, boxClosure_of_isGeneratedByBoxes σ.isTensorProduct _⟩
    contract := (boxClosure Y.box).ι ⋙ σ.contract
    contract_box := σ.contract_box
    continuous_contract F J := by
      have := σ.continuous_contract F J
      exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
        ((boxClosure Y.box).ι ⋙ σ.contract.flip.obj F))
    commShift_contract F :=
      inferInstanceAs (((boxClosure Y.box).ι ⋙ σ.contract.flip.obj F).CommShift ℤ)
    isTriangulated_contract F := by
      have := σ.isTriangulated_contract F
      exact inferInstanceAs
        ((boxClosure Y.box).ι ⋙ σ.contract.flip.obj F).IsTriangulated
    zigzag := σ.zigzag
    contractDual := (boxClosure Y.box).ι ⋙ σ.contractDual
    contractDual_box := σ.contractDual_box
    continuous_contractDual F J := by
      have := σ.continuous_contractDual F J
      exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
        ((boxClosure Y.box).ι ⋙ σ.contractDual.flip.obj F))
    commShift_contractDual F := inferInstanceAs
      (((boxClosure Y.box).ι ⋙ σ.contractDual.flip.obj F).CommShift ℤ)
    isTriangulated_contractDual F := by
      have := σ.isTriangulated_contractDual F
      exact inferInstanceAs
        ((boxClosure Y.box).ι ⋙ σ.contractDual.flip.obj F).IsTriangulated
    zigzagDual := σ.zigzagDual }

/-- Characterisation: where the boxes `F₁ ⊠ F₂` generate `Shv(Y × Y)`, as for a finite set of points,
the canonical self-duality is one whose tensor square is all of `Shv(Y × Y)`. Catches a tensor
square smaller than what the boxes generate.
Catalogue: rt-con-canonical-self-duality-shv-quasi-compact-scheme-y. -/
theorem nonempty_cochainSelfDuality_iff {Y : SheafDualityData.{w} V} (h : Y.IsGeneratedByBoxes) :
    Nonempty Y.CochainSelfDuality ↔ Nonempty (Y.SelfDuality Y.cochainPairing) :=
  ⟨fun ⟨σ⟩ => ⟨selfDualityOfDatum h σ⟩, fun ⟨σ⟩ => ⟨datumOfSelfDuality σ⟩⟩

end General

section Toys

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  [Preadditive V] [MonoidalPreadditive V] [HasZeroObject V] [HasShift V ℤ]
  [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  [∀ W : V, (tensorLeft W).CommShift ℤ] [∀ W : V, (tensorRight W).CommShift ℤ]
  [∀ W : V, (tensorLeft W).IsTriangulated] [∀ W : V, (tensorRight W).IsTriangulated]
  [∀ (W : V) (J : Type v), PreservesColimitsOfShape (Discrete J) (tensorLeft W)]
  [∀ (W : V) (J : Type v), PreservesColimitsOfShape (Discrete J) (tensorRight W)]

/-- `A ⊗ B` is zero if `A` is. -/
theorem isZero_tensor_left {V : Type u} [Category.{v} V] [MonoidalCategory V] [Preadditive V]
    [MonoidalPreadditive V] {A : V} (B : V) (hA : IsZero A) : IsZero (A ⊗ B) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← id_whiskerRight, hA.eq_of_src (𝟙 A) 0, MonoidalPreadditive.zero_whiskerRight])

/-- `A ⊗ B` is zero if `B` is. -/
theorem isZero_tensor_right {V : Type u} [Category.{v} V] [MonoidalCategory V] [Preadditive V]
    [MonoidalPreadditive V] (A : V) {B : V} (hB : IsZero B) : IsZero (A ⊗ B) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← whiskerLeft_id, hB.eq_of_src (𝟙 B) 0, MonoidalPreadditive.whiskerLeft_zero])

/-- The zero functor. -/
abbrev zeroF : V ⥤ V := (Functor.const V).obj 0

/-- The zero functor commutes with the shift. -/
instance : (zeroF V).CommShift ℤ where
  commShiftIso a := NatIso.ofComponents
    (fun _ => (isZero_zero V).iso ((shiftFunctor V a).map_isZero (isZero_zero V)))
    (fun _ => (isZero_zero V).eq_of_src _ _)
  commShiftIso_zero := by ext; exact (isZero_zero V).eq_of_src _ _
  commShiftIso_add _ _ := by ext; exact (isZero_zero V).eq_of_src _ _

/-- The zero functor is adjoint to itself. -/
def zeroAdj : zeroF V ⊣ zeroF V := Adjunction.mkOfHomEquiv
  { homEquiv := fun _ _ =>
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => (isZero_zero V).eq_of_src _ _
        right_inv := fun _ => (isZero_zero V).eq_of_tgt _ _ }
    homEquiv_naturality_left_symm := fun _ _ => by simp
    homEquiv_naturality_right := fun _ _ => by simp }

instance : (zeroF V).IsRightAdjoint := ⟨⟨_, ⟨zeroAdj V⟩⟩⟩

instance : (𝟭 V).IsRightAdjoint := ⟨⟨_, ⟨Adjunction.id⟩⟩⟩

/-- The zero functor is triangulated (it sends every triangle to the contractible
triangle of `0`). -/
instance : (zeroF V).IsTriangulated where
  map_distinguished _ _ := Pretriangulated.isomorphic_distinguished _
    (Pretriangulated.contractible_distinguished (0 : V)) _
    (Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((isZero_zero V).eq_of_src _ _) ((isZero_zero V).eq_of_src _ _)
      ((isZero_zero V).eq_of_src _ _))

/-- The bifunctor `(W, F) ↦ W · F` of the toys. -/
abbrev actV : V ⥤ V ⥤ V := MonoidalLeftAction.curriedAction V V

/-- The projection formula for `π^!` with `C·_c ≅ G`, from that of `G`. -/
def projOf {d G : V ⥤ V} [d.IsRightAdjoint] (c : d.leftAdjoint ≅ G)
    (p : actV V ⋙ (Functor.whiskeringRight _ _ _).obj G ≅
      curriedTensor V ⋙ (Functor.whiskeringLeft _ _ _).obj G) :
    actV V ⋙ (Functor.whiskeringRight _ _ _).obj d.leftAdjoint ≅
      curriedTensor V ⋙ (Functor.whiskeringLeft _ _ _).obj d.leftAdjoint :=
  Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso c) ≪≫ p ≪≫
    (Functor.isoWhiskerLeft _ ((Functor.whiskeringLeft _ _ _).mapIso c)).symm

/-- A one-point space with `Shv = Shv(Y × Y) = V`, `π^* = π_* = Δ^* = Δ_* = 𝟭`,
`⊗`-action, `F₁ ⊠ F₂ = F₂ ⊗ F₁`, and the given `π^!`, `Δ^!`, `Δ_! ⊣ Δ^!`, constructible
objects. -/
abbrev mkToy (d : V ⥤ V) [d.IsRightAdjoint] [d.CommShift ℤ] [d.IsTriangulated]
    (dlin : d ≅ (actV V).flip.obj (d.obj (𝟙_ V)))
    (proj : actV V ⋙ (Functor.whiskeringRight _ _ _).obj d.leftAdjoint ≅
      curriedTensor V ⋙ (Functor.whiskeringLeft _ _ _).obj d.leftAdjoint)
    (dshriek dlower : V ⥤ V) [dshriek.CommShift ℤ] [dshriek.IsTriangulated] [dlower.CommShift ℤ]
    [dlower.IsTriangulated]
    (constr : ObjectProperty V) (adj : dlower ⊣ dshriek) : SheafDualityData.{u} V where
  Shv := V
  ShvSq := V
  commShift_action W := (inferInstance : (tensorLeft W).CommShift ℤ)
  isTriangulated_action W := (inferInstance : (tensorLeft W).IsTriangulated)
  constant := 𝟭 V
  constantIso := NatIso.ofComponents (fun W => (ρ_ W).symm)
    (by intros; simp [actV, MonoidalLeftAction.curriedAction])
  dualizing := d
  dualizingIso := dlin
  projection := proj
  cochains := 𝟭 V
  adjCochains := Adjunction.id
  box := (curriedTensor V).flip
  commShift_box F := (inferInstance : (tensorRight F).CommShift ℤ)
  isTriangulated_box F := (inferInstance : (tensorRight F).IsTriangulated)
  commShift_boxFlip F := (inferInstance : (tensorLeft F).CommShift ℤ)
  isTriangulated_boxFlip F := (inferInstance : (tensorLeft F).IsTriangulated)
  swap := 𝟭 V
  boxSwap := NatIso.ofComponents (fun F₁ => NatIso.ofComponents (fun F₂ => β_ F₁ F₂)
    (by intros; simp [BraidedCategory.braiding_naturality_right]))
    (by intros; ext; simp [BraidedCategory.braiding_naturality_left])
  diagPullback := 𝟭 V
  swapDiagPullback := Functor.leftUnitor _
  tensorStarConstant := NatIso.ofComponents (fun W => NatIso.ofComponents (fun F => Iso.refl _)
    (by intros; simp [actV, MonoidalLeftAction.curriedAction]))
    (by intros; ext; simp [actV, MonoidalLeftAction.curriedAction])
  diagPushforward := 𝟭 V
  adjDiag := Adjunction.id
  diagPullbackShriek := dshriek
  diagPushforwardProper := dlower
  adjDiagShriek := adj
  constructible := constr

/-- `π^! = 𝟭` is linear. -/
def idLin : 𝟭 V ≅ (actV V).flip.obj ((𝟭 V).obj (𝟙_ V)) :=
  NatIso.ofComponents (fun W => (ρ_ W).symm)
    (by intros; simp [actV, MonoidalLeftAction.curriedAction])

/-- The projection formula for `π^! = 𝟭`. -/
def idProj := projOf V (Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) Adjunction.id)
  (NatIso.ofComponents (fun W => NatIso.ofComponents (fun F => Iso.refl _)
    (by intros; simp [actV, MonoidalLeftAction.curriedAction]))
    (by intros; ext; simp [actV, MonoidalLeftAction.curriedAction]))

/-- The point with the given `Δ^!`, `Δ_! ⊣ Δ^!` and constructible objects. -/
abbrev ptWith (dshriek dlower : V ⥤ V) [dshriek.CommShift ℤ] [dshriek.IsTriangulated]
    [dlower.CommShift ℤ] [dlower.IsTriangulated]
    (constr : ObjectProperty V) (adj : dlower ⊣ dshriek) : SheafDualityData.{u} V :=
  mkToy V (𝟭 V) (idLin V) (idProj V) dshriek dlower constr adj

/-- The point. -/
abbrev pt := ptWith V (𝟭 V) (𝟭 V) ⊤ Adjunction.id
/-- The point with `Δ_! = Δ^! = 0` (`0 ⊣ 0`). -/
abbrev shriekZero := ptWith V (zeroF V) (zeroF V) ⊤ (zeroAdj V)
/-- The point whose constructible objects are the zero objects. -/
abbrev noncon := ptWith V (𝟭 V) (𝟭 V) IsZero Adjunction.id

/-- `π^! = 0` is linear. -/
def zeroLin : zeroF V ≅ (actV V).flip.obj ((zeroF V).obj (𝟙_ V)) :=
  NatIso.ofComponents (fun W => (isZero_zero V).iso (isZero_tensor_right W (isZero_zero V)))
    (fun _ => (isZero_zero V).eq_of_src _ _)

/-- The projection formula for `π^! = 0`. -/
def zeroProj := projOf V (Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) (zeroAdj V))
  (NatIso.ofComponents (fun W => NatIso.ofComponents
    (fun F => (isZero_zero V).iso (isZero_tensor_right W (isZero_zero V)))
    (fun _ => (isZero_zero V).eq_of_src _ _))
    (fun _ => by ext; exact (isZero_zero V).eq_of_src _ _))

/-- The point with `π^! = 0`. -/
abbrev twisted := mkToy V (zeroF V) (zeroLin V) (zeroProj V) (𝟭 V) (𝟭 V) ⊤ Adjunction.id

/-- `C·_c = 𝟭` on the points with `π^! = 𝟭`. -/
def ccIso (a b : V ⥤ V) [a.CommShift ℤ] [a.IsTriangulated] [b.CommShift ℤ] [b.IsTriangulated]
    (c : ObjectProperty V) (h : b ⊣ a) :
    (ptWith V a b c h).compactlySupportedCochains ≅ 𝟭 V :=
  Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) Adjunction.id

variable {V} (L : V) [HasLeftDual L]

instance : (tensorRight L).IsRightAdjoint := ⟨⟨_, ⟨tensorRightAdjunction (ᘁL : V) L⟩⟩⟩

/-- `π^! = - ⊗ L` is linear. -/
def rightLin : tensorRight L ≅ (actV V).flip.obj ((tensorRight L).obj (𝟙_ V)) :=
  NatIso.ofComponents (fun W => whiskerLeftIso W (λ_ L).symm)
    (by intros; simp [actV, MonoidalLeftAction.curriedAction, whisker_exchange])

/-- The projection formula for `π^! = - ⊗ L`. -/
def rightProj := projOf V
  (Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) (tensorRightAdjunction (ᘁL : V) L))
  (NatIso.ofComponents (fun W => NatIso.ofComponents (fun F => α_ W F (ᘁL : V))
    (by intros; simp [actV, MonoidalLeftAction.curriedAction]))
    (fun f => by ext; exact associator_naturality_left f _ _))

/-- The point with dualizing object `L` (for `L = e[2n]`, a ball of complex dimension
`n`). -/
abbrev ball := mkToy V (tensorRight L) (rightLin L) (rightProj L) (𝟭 V) (𝟭 V) ⊤ Adjunction.id

/-- The chart `ball L → pt` with `f_! = - ⊗ ᘁL`, `f^! = - ⊗ L`. -/
def ballChart : (pt V).Chart where
  S := ball L
  lowerShriek := tensorRight (ᘁL : V)
  upperShriek := tensorRight L
  commShift_upperShriek := (inferInstance : (tensorRight L).CommShift ℤ)
  isTriangulated_upperShriek := (inferInstance : (tensorRight L).IsTriangulated)
  adj := tensorRightAdjunction (ᘁL : V) L
  dualizingIso := (Functor.leftUnitor _).symm

variable (V)

/-- Degenerate: on the point, `C·_c(pt, e) ≅ e`.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
theorem compactlySupportedCochains_pt :
    Nonempty ((pt V).compactlySupportedCochains.obj (𝟙_ V) ≅ 𝟙_ V) :=
  ⟨(ccIso V _ _ _ _).app _⟩

/-- Non-instance: where `π^! = 0` (and `π_* = 𝟭`), `C·_c` vanishes. Catches `C·_c := π_*`.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
theorem isZero_compactlySupportedCochains_twisted (X : V) :
    IsZero ((twisted V).compactlySupportedCochains.obj X) :=
  (isZero_zero V).of_iso
    ((Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) (zeroAdj V)).app X)

/-- Characterisation (G.15) on a non-identity chart: for the chart `f : ball L → pt` with
`f_! = - ⊗ ᘁL`, `C·_c(pt, F ⊗ ᘁL) ≅ C·_c(ball L, F)`, and both are `F ⊗ ᘁL`.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
theorem compactlySupportedCochains_ballChart {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] [Preadditive V] [MonoidalPreadditive V] [HasZeroObject V]
    [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
    [∀ W : V, (tensorLeft W).CommShift ℤ] [∀ W : V, (tensorRight W).CommShift ℤ]
    [∀ W : V, (tensorLeft W).IsTriangulated] [∀ W : V, (tensorRight W).IsTriangulated]
    (L : V) [HasLeftDual L] (F : V) :
    Nonempty ((pt V).compactlySupportedCochains.obj (F ⊗ (ᘁL : V)) ≅
      (ball L).compactlySupportedCochains.obj F) ∧
    Nonempty ((ball L).compactlySupportedCochains.obj F ≅ F ⊗ (ᘁL : V)) :=
  ⟨compactlySupportedCochains_chart _ (ballChart L) F,
    ⟨(Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _)
      (tensorRightAdjunction (ᘁL : V) L)).app F⟩⟩

/-- Test (the `n = 0` case, the point): `D(W · e) ≅ W^∨ · e` for every Verdier duality.
Catalogue: rt-def-verdier-duality-functor. -/
theorem verdierDuality_pt_dual (σ : (pt V).VerdierDuality) (W Wd : V) [ExactPairing Wd W] :
    Nonempty (σ.dual.obj (op (W ⊗ 𝟙_ V)) ≅ Wd ⊗ 𝟙_ V) :=
  ⟨(verdierDuality_test σ W Wd 0
    ((shiftFunctorZero' V (2 * 0 : ℤ) (by simp)).symm.app _)).some ≪≫
    (shiftFunctorZero' V (2 * 0 : ℤ) (by simp)).app _⟩

/-- Non-instance: where `π^! = 0`, so `C·_c = 0`, every Verdier dual vanishes. Catches the pairing
built from `C·` (`π_*`) instead of `C·_c`.
Catalogue: rt-def-verdier-duality-functor. -/
theorem isZero_verdierDuality_twisted (σ : (twisted V).VerdierDuality) (F : Vᵒᵖ) :
    IsZero (σ.dual.obj F) := by
  have h : Subsingleton (σ.dual.obj F ⟶ σ.dual.obj F) := ⟨fun a b =>
    ((σ.iso.app F).app (op (σ.dual.obj F))).toEquiv.injective
      ((isZero_compactlySupportedCochains_twisted V _).eq_of_src _ _)⟩
  exact (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)

variable {V} in
/-- Transport a self-duality along an isomorphism of counits. -/
def selfDualityOfIso {Y : SheafDualityData.{w} V} {ev ev' : Y.Shv ⥤ Y.Shv ⥤ V}
    (σ : Y.SelfDuality ev) (i : ev ≅ ev') : Y.SelfDuality ev' where
  isTensorProduct := σ.isTensorProduct
  unit := σ.unit
  contract := σ.contract
  contract_box := σ.contract_box ≪≫ Functor.isoWhiskerLeft
    (Y.act.flip ⋙ Functor.whiskeringRight _ _ _) ((Functor.whiskeringLeft _ _ _).mapIso i)
  continuous_contract := σ.continuous_contract
  isTriangulated_contract := σ.isTriangulated_contract
  zigzag := σ.zigzag
  contractDual := σ.contractDual
  contractDual_box := σ.contractDual_box ≪≫
    Functor.isoWhiskerRight ((flipFunctor _ _ _).mapIso i) _
  continuous_contractDual := σ.continuous_contractDual
  isTriangulated_contractDual := σ.isTriangulated_contractDual
  zigzagDual := σ.zigzagDual

/-- Naturality of `(F₂ ⊗ F₁) ⊗ F ≅ (F₁ ⊗ F) ⊗ F₂` in `F`. -/
theorem dualNatF (F₂ F₁ : V) {X Y : V} (f : X ⟶ Y) :
    (F₂ ⊗ F₁) ◁ f ≫ (α_ F₂ F₁ Y ≪≫ β_ F₂ (F₁ ⊗ Y)).hom =
      (α_ F₂ F₁ X ≪≫ β_ F₂ (F₁ ⊗ X)).hom ≫ (F₁ ◁ f) ▷ F₂ := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [associator_naturality_right_assoc, BraidedCategory.braiding_naturality_right]

/-- Naturality of `(F₂ ⊗ F₁) ⊗ F ≅ (F₁ ⊗ F) ⊗ F₂` in `F₂`. -/
theorem dualNatF₂ (F₁ F : V) {X Y : V} (g : X ⟶ Y) :
    (g ▷ F₁) ▷ F ≫ (α_ Y F₁ F ≪≫ β_ Y (F₁ ⊗ F)).hom =
      (α_ X F₁ F ≪≫ β_ X (F₁ ⊗ F)).hom ≫ (F₁ ⊗ F) ◁ g := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [associator_naturality_left_assoc, BraidedCategory.braiding_naturality_left]

/-- Naturality of `(F₂ ⊗ F₁) ⊗ F ≅ (F₁ ⊗ F) ⊗ F₂` in `F₁`. -/
theorem dualNatF₁ (F₂ F : V) {X Y : V} (g : X ⟶ Y) :
    (F₂ ◁ g) ▷ F ≫ (α_ F₂ Y F ≪≫ β_ F₂ (Y ⊗ F)).hom =
      (α_ F₂ X F ≪≫ β_ F₂ (X ⊗ F)).hom ≫ (g ▷ F) ▷ F₂ := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [associator_naturality_middle_assoc, BraidedCategory.braiding_naturality_right]

/-- `F ⊗ (F₂ ⊗ F₁) ≅ (F ⊗ F₂) ⊗ F₁`, naturally in `F₁`, `F₂`, `F`. -/
def boxContractIso : (curriedTensor V).flip ⋙
      (Functor.whiskeringRight V V (V ⥤ V)).obj (curriedTensor V).flip ≅
    (actV V).flip ⋙ Functor.whiskeringRight V V V ⋙
      (Functor.whiskeringLeft V (V ⥤ V) (V ⥤ V)).obj (curriedTensor V).flip :=
  NatIso.ofComponents (fun F₁ => NatIso.ofComponents (fun F₂ =>
    NatIso.ofComponents (fun F => (α_ F F₂ F₁).symm)
      (fun f => associator_inv_naturality_left f F₂ F₁))
      (fun g => by ext; exact associator_inv_naturality_middle _ g F₁))
    (fun g => by ext; exact associator_inv_naturality_right _ _ g)

/-- `(F₂ ⊗ F₁) ⊗ F ≅ (F₁ ⊗ F) ⊗ F₂`, naturally in `F₁`, `F₂`, `F`. -/
def boxContractDualIso : (curriedTensor V).flip ⋙
      (Functor.whiskeringRight V V (V ⥤ V)).obj (curriedTensor V) ≅
    (curriedTensor V).flip.flip ⋙ Functor.whiskeringLeft V V V ⋙
      (Functor.whiskeringLeft V (V ⥤ V) (V ⥤ V)).obj (actV V).flip :=
  NatIso.ofComponents (fun F₁ => NatIso.ofComponents (fun F₂ =>
    NatIso.ofComponents (fun F => α_ F₂ F₁ F ≪≫ β_ F₂ (F₁ ⊗ F))
      (fun f => dualNatF V F₂ F₁ f))
      (fun g => by ext; exact dualNatF₂ V F₁ _ g))
    (fun g => by ext; exact dualNatF₁ V _ _ g)

/-- `F ⊗ e ≅ F`. -/
def zigIso : (curriedTensor V).flip.obj (𝟙_ V) ≅ 𝟭 V :=
  NatIso.ofComponents (fun F => ρ_ F) (by intros; simp)

/-- `e ⊗ F ≅ F`. -/
def zigDualIso : (curriedTensor V).obj (𝟙_ V) ≅ 𝟭 V :=
  NatIso.ofComponents (fun F => λ_ F) (by intros; simp)

variable {V} in
/-- On every toy, the boxes generate: `G ≅ G ⊠ e`. -/
theorem isGeneratedByBoxes_toy {d : V ⥤ V} [d.IsRightAdjoint] [d.CommShift ℤ]
    [d.IsTriangulated] {dlin : d ≅ (actV V).flip.obj (d.obj (𝟙_ V))}
    {proj : actV V ⋙ (Functor.whiskeringRight _ _ _).obj d.leftAdjoint ≅
      curriedTensor V ⋙ (Functor.whiskeringLeft _ _ _).obj d.leftAdjoint}
    {a b : V ⥤ V} [a.CommShift ℤ] [a.IsTriangulated] [b.CommShift ℤ] [b.IsTriangulated]
    {c : ObjectProperty V} {h : b ⊣ a} : (mkToy V d dlin proj a b c h).IsGeneratedByBoxes :=
  fun Q hQ _ _ _ G => Q.prop_of_iso (λ_ G) (hQ G (𝟙_ V))

/-- On every toy, the self-duality with counit `(F₂, F) ↦ F ⊗ F₂` and unit `e`. -/
def tensorSelfDuality (d : V ⥤ V) [d.IsRightAdjoint] [d.CommShift ℤ] [d.IsTriangulated]
    (dlin : d ≅ (actV V).flip.obj (d.obj (𝟙_ V)))
    (proj : actV V ⋙ (Functor.whiskeringRight _ _ _).obj d.leftAdjoint ≅
      curriedTensor V ⋙ (Functor.whiskeringLeft _ _ _).obj d.leftAdjoint)
    (a b : V ⥤ V) [a.CommShift ℤ] [a.IsTriangulated] [b.CommShift ℤ] [b.IsTriangulated]
    (c : ObjectProperty V) (h : b ⊣ a) :
    (mkToy V d dlin proj a b c h).SelfDuality (curriedTensor V).flip where
  isTensorProduct := isGeneratedByBoxes_toy
  unit := 𝟙_ V
  contract := (curriedTensor V).flip
  contract_box := boxContractIso V
  continuous_contract F J := (inferInstance :
    PreservesColimitsOfShape (Discrete J) (tensorLeft F))
  commShift_contract F := (inferInstance : (tensorLeft F).CommShift ℤ)
  isTriangulated_contract F := (inferInstance : (tensorLeft F).IsTriangulated)
  zigzag := zigIso V
  contractDual := curriedTensor V
  contractDual_box := boxContractDualIso V
  continuous_contractDual F J := (inferInstance :
    PreservesColimitsOfShape (Discrete J) (tensorRight F))
  commShift_contractDual F := (inferInstance : (tensorRight F).CommShift ℤ)
  isTriangulated_contractDual F := (inferInstance : (tensorRight F).IsTriangulated)
  zigzagDual := zigDualIso V

/-- `C·_c(Y, F ⊗^* F₂) ≅ F ⊗ F₂` on the points with `π^! = Δ^! = 𝟭`. -/
def compactPairingIso (c : V ⥤ V) [c.CommShift ℤ] [c.IsTriangulated] (k : ObjectProperty V)
    (h : c ⊣ 𝟭 V) :
    (ptWith V (𝟭 V) c k h).compactPairing ≅ (curriedTensor V).flip :=
  Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso (ccIso V _ _ _ _))

/-- `C·(Y, F ⊗^! F₂) = F ⊗ F₂` on the toys with `Δ^! = 𝟭`. -/
def cochainPairingIso (d : V ⥤ V) [d.IsRightAdjoint] [d.CommShift ℤ] [d.IsTriangulated]
    (dlin : d ≅ (actV V).flip.obj (d.obj (𝟙_ V)))
    (proj : actV V ⋙ (Functor.whiskeringRight _ _ _).obj d.leftAdjoint ≅
      curriedTensor V ⋙ (Functor.whiskeringLeft _ _ _).obj d.leftAdjoint)
    (c : V ⥤ V) [c.CommShift ℤ] [c.IsTriangulated] (k : ObjectProperty V) (h : c ⊣ 𝟭 V) :
    (mkToy V d dlin proj (𝟭 V) c k h).cochainPairing ≅ (curriedTensor V).flip := Iso.refl _

variable {V} in
/-- On every toy, a self-duality with counit `ev` forces `e ≅ ev(e, e) ⊗ u`. -/
theorem unit_iso_of_selfDuality {d : V ⥤ V} [d.IsRightAdjoint] [d.CommShift ℤ]
    [d.IsTriangulated] {dlin : d ≅ (actV V).flip.obj (d.obj (𝟙_ V))}
    {proj : actV V ⋙ (Functor.whiskeringRight _ _ _).obj d.leftAdjoint ≅
      curriedTensor V ⋙ (Functor.whiskeringLeft _ _ _).obj d.leftAdjoint}
    {a b : V ⥤ V} [a.CommShift ℤ] [a.IsTriangulated] [b.CommShift ℤ] [b.IsTriangulated]
    {c : ObjectProperty V} {h : b ⊣ a}
    {ev : V ⥤ V ⥤ V} (σ : (mkToy V d dlin proj a b c h).SelfDuality ev) :
    Nonempty (𝟙_ V ≅ (ev.obj (𝟙_ V)).obj (𝟙_ V) ⊗ σ.unit) :=
  ⟨σ.zigzag.symm.app (𝟙_ V) ≪≫ (σ.contract.mapIso (λ_ σ.unit).symm).app (𝟙_ V) ≪≫
    ((σ.contract_box.app σ.unit).app (𝟙_ V)).app (𝟙_ V)⟩

/-- Test (point): `Shv(pt)` is self-dual for `(F₁, F₂) ↦ C·(pt, F₁ ⊗^! F₂)`, with unit
`Δ_*(ω_pt)`.
Catalogue: rt-con-canonical-self-duality-shv-quasi-compact-scheme-y. -/
theorem nonempty_cochainSelfDuality_pt : ∃ σ : (pt V).CochainSelfDuality,
    Nonempty (σ.unit.obj ≅ (pt V).diagPushforward.obj ((pt V).dualizing.obj (𝟙_ V))) :=
  ⟨datumOfSelfDuality (selfDualityOfIso (tensorSelfDuality V _ _ _ _ _ _ _)
    (cochainPairingIso V _ (idLin V) (idProj V) _ _ _).symm), ⟨Iso.refl _⟩⟩

/-- Non-instance: where `Δ^! = 0` (with `Δ_! = 0`, `Δ_! ⊣ Δ^!`) there is no self-duality with
counit `C·(Y, - ⊗^! -)`. Catches a counit not built with `Δ^!`, or a carrier without the zigzag.
Catalogue: rt-con-canonical-self-duality-shv-quasi-compact-scheme-y. -/
theorem not_nonempty_cochainSelfDuality_shriekZero (h1 : ¬ IsZero (𝟙_ V)) :
    ¬ Nonempty (shriekZero V).CochainSelfDuality :=
  fun ⟨σ⟩ => h1 (IsZero.of_iso (isZero_tensor_left _ (isZero_zero V))
    (unit_iso_of_selfDuality (selfDualityOfDatum isGeneratedByBoxes_toy σ)).some)

/-- Test (point): `Shv^all(pt)` is self-dual for `(F₁, F₂) ↦ C·_c(pt, F₁ ⊗^* F₂)`.
Catalogue: rt-con-self-duality-shv-all-via-compactly-supported-pairing. -/
theorem nonempty_compactSelfDuality_pt : Nonempty (pt V).CompactSelfDuality :=
  ⟨selfDualityOfIso (tensorSelfDuality V _ _ _ _ _ _ _) (compactPairingIso V _ _ _).symm⟩

/-- Characterisation: where `Δ_! = Δ^! = 0`, the compactly supported pairing is still
`C·_c(Y, F ⊗^* F₂) ≅ F ⊗ F₂`. Catches the counit built with `⊗^!` in place of `⊗^*`.
Catalogue: rt-con-self-duality-shv-all-via-compactly-supported-pairing. -/
theorem compactPairing_shriekZero :
    Nonempty ((shriekZero V).compactPairing ≅ (curriedTensor V).flip) :=
  ⟨Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso (ccIso V _ _ _ _))⟩

/-- Characterisation: the compactly supported self-duality survives `Δ_! = Δ^! = 0`. Catches the
counit built with `⊗^!` in place of `⊗^*`.
Catalogue: rt-con-self-duality-shv-all-via-compactly-supported-pairing. -/
theorem nonempty_compactSelfDuality_shriekZero : Nonempty (shriekZero V).CompactSelfDuality :=
  ⟨selfDualityOfIso (tensorSelfDuality V _ _ _ _ _ _ _)
    (show (shriekZero V).compactPairing ≅ (curriedTensor V).flip from Functor.isoWhiskerLeft _
      ((Functor.whiskeringRight _ _ _).mapIso (ccIso V _ _ _ _))).symm⟩

/-- Non-instance: where `π^! = 0`, so `C·_c = 0`, there is no self-duality with counit
`C·_c(Y, - ⊗^* -)`. Catches `C·` in place of `C·_c`, or a carrier without the zigzag.
Catalogue: rt-con-self-duality-shv-all-via-compactly-supported-pairing. -/
theorem not_nonempty_compactSelfDuality_twisted (h1 : ¬ IsZero (𝟙_ V)) :
    ¬ Nonempty (twisted V).CompactSelfDuality :=
  fun ⟨σ⟩ => h1 (IsZero.of_iso (isZero_tensor_left _
    (isZero_compactlySupportedCochains_twisted V _)) (unit_iso_of_selfDuality σ).some)

/-- Test (point): the unit `Δ_!π^* e = e` and counit `C·_c(pt, F₁ ⊗^* F₂)` form a self-duality.
Catalogue: rt-con-verdier-self-duality-shv-all-stack. -/
theorem nonempty_diagonalSelfDuality_pt : Nonempty (pt V).DiagonalSelfDuality :=
  ⟨{ toSelfDuality := selfDualityOfIso (tensorSelfDuality V _ _ _ _ _ _ _)
       (compactPairingIso V _ _ _).symm
     unitIso := Iso.refl _ }⟩

/-- Non-instance: where `Δ_! = 0` (with `Δ^! = 0`, `Δ_! ⊣ Δ^!`), so the unit `Δ_!π^* e`
vanishes, there is no such self-duality. Catches a unit not built as `Δ_!` of the constant sheaf
(e.g. `e ⊠ e`), or a free unit.
Catalogue: rt-con-self-duality-via-extended-constant-sheaf-diagonal-tensor-com. -/
theorem not_nonempty_diagonalSelfDuality_lowerZero (h1 : ¬ IsZero (𝟙_ V)) :
    ¬ Nonempty (shriekZero V).DiagonalSelfDuality :=
  fun ⟨σ⟩ => h1 (IsZero.of_iso (isZero_tensor_right _
    ((isZero_zero V).of_iso σ.unitIso)) (unit_iso_of_selfDuality σ.toSelfDuality).some)

/-- `F ⊗^* G ≅ F ⊗ G` on the points. -/
def tensorStarIso (b c : V ⥤ V) [b.CommShift ℤ] [b.IsTriangulated] [c.CommShift ℤ]
    [c.IsTriangulated] (k : ObjectProperty V)
    (h : c ⊣ b) : curriedTensor V ≅ (ptWith V b c k h).tensorStar :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun G => β_ F G)
      (by intros; simp [SheafDualityData.tensorStar]))
    (fun f => NatTrans.ext (funext fun G => BraidedCategory.braiding_naturality_left f G))

/-- The point whose constructible objects are the compact objects of `V` (a
triangulated subcategory of `V` when `V` has coproducts; assumed where it is used). -/
abbrev ptCompact := ptWith V (𝟭 V) (𝟭 V) (fun X => IsHomCoproductCompact X) Adjunction.id

/-- Test (point): if `V` has coproducts, is generated by its compact objects (an object with no
nonzero map from a compact object is zero) and its compact objects form a triangulated
subcategory closed under `⊗` (as for `Vect_e`, where `Ind(Vect_e^c) = Vect_e`), then on the point
whose constructible objects are the compact ones, `Shv(pt)^ren = Shv(pt)` with `⊗^*`, acting on
itself (`ins` the triangulated inclusion, `un-ren = 𝟭`), is such a structure.
Catalogue: rt-con-monoidal-module-structures-shv-ren-shv. -/
theorem nonempty_renormalizedTensor_pt [∀ J : Type v, HasColimitsOfShape (Discrete J) V]
    [hT : ObjectProperty.IsTriangulated (fun X : V => IsHomCoproductCompact X)]
    (hgen : ∀ R : V, (∀ X : V, IsHomCoproductCompact X → ∀ f : X ⟶ R, f = 0) → IsZero R)
    (htensor : ∀ X X' : V, IsHomCoproductCompact X → IsHomCoproductCompact X' →
      IsHomCoproductCompact (X ⊗ X')) :
    Nonempty ((ptCompact V).RenormalizedTensor (ptCompact V).tensorStar) :=
  ⟨{ Ren := V
     isTriangulated_constructible := hT
     preservesCoproducts_tensorLeft := fun _ _ => inferInstance
     preservesCoproducts_tensorRight := fun _ _ => inferInstance
     monoidalShv := inferInstanceAs (MonoidalCategory V)
     curriedTensorIso := tensorStarIso V _ _ _ _
     ins := ObjectProperty.ι _
     isCompact_ins := fun c => c.property
     generates := fun R h => hgen R fun X hX f => h ⟨X, hX⟩ f
     tensor_constructible := fun c c' => htensor _ _ c'.property c.property
     insTensor := Functor.isoWhiskerLeft _ (Functor.uncurry.mapIso (tensorStarIso V _ _ _ _)) ≪≫
       (ObjectProperty.liftCompιIso _ _ _).symm
     unRen := 𝟭 V
     preservesCoproducts_unRen := fun _ => inferInstance
     unRenMonoidal := inferInstanceAs (𝟭 V).Monoidal
     insUnRen := Functor.rightUnitor _
     action_iso := NatIso.ofComponents
       (fun F => NatIso.ofComponents (fun G => β_ F G) (by
         intros; simp [SheafDualityData.tensorStar, MonoidalLeftAction.curriedAction]))
       (fun f => NatTrans.ext (funext fun G => BraidedCategory.braiding_naturality_left f G)) }⟩

/-- Non-instance: the projection `F ⊗ G := F` carries no such structure on the point (the unit of
`Shv^ren` would act as `G ↦ un-ren(𝟙)`, yet acts as the identity). Catches a module structure
not tied to the tensor product.
Catalogue: rt-con-monoidal-module-structures-shv-ren-shv. -/
theorem not_nonempty_renormalizedTensor_const (h1 : ¬ IsZero (𝟙_ V)) :
    ¬ Nonempty ((pt V).RenormalizedTensor (Functor.const V)) := by
  rintro ⟨ρ⟩
  have h : ∀ G : V, Nonempty (G ≅ ρ.unRen.obj (𝟙_ ρ.Ren)) := fun G =>
    ⟨(ρ.action.actionUnitIso G).symm ≪≫ (ρ.action_iso.app (𝟙_ _)).app G⟩
  exact h1 ((isZero_zero V).of_iso ((h (𝟙_ V)).some ≪≫ (h 0).some.symm))

/-- Non-instance: where `Shv(Y)` is not generated by its constructible objects (here only the
zero objects are constructible), `un-ren` is never an equivalence; in particular
`Ren := Shv(Y)`, `un-ren := 𝟭` is rejected. Catches a `Shv(Y)^ren` not tied to the
constructibles.
Catalogue: rt-con-monoidal-module-structures-shv-ren-shv. -/
theorem not_isEquivalence_unRen_noncon (h1 : ¬ IsZero (𝟙_ V)) {t : V ⥤ V ⥤ V}
    (ρ : (noncon V).RenormalizedTensor t) : ¬ ρ.unRen.IsEquivalence := by
  intro hE
  have hR : ∀ R : ρ.Ren, IsZero R := fun R => ρ.generates R fun c f =>
    (IsZero.of_full_of_faithful_of_isZero ρ.unRen _
      (c.property.of_iso ((ρ.insUnRen.app c)))).eq_of_src _ _
  have : Subsingleton (ρ.unRen.objPreimage (𝟙_ V) ⟶ ρ.unRen.objPreimage (𝟙_ V)) :=
    ⟨fun a b => (hR _).eq_of_src a b⟩
  have hsub : Subsingleton (ρ.unRen.obj (ρ.unRen.objPreimage (𝟙_ V)) ⟶
      ρ.unRen.obj (ρ.unRen.objPreimage (𝟙_ V))) :=
    (Functor.FullyFaithful.ofFullyFaithful ρ.unRen).homEquiv.symm.subsingleton
  exact h1 (((IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)).of_iso
    (ρ.unRen.objObjPreimageIso (𝟙_ V)).symm)

end Toys

section Wider

/-- A point over the rational vector spaces with pairs of vector spaces on the square,
`F₁ ⊠ F₂ = (F₂ ⊗ F₁, 0)`, and `Δ^* = Δ^!` the first member of a pair. -/
abbrev wider : SheafDualityData.{1} Vec where
  Shv := Vec
  ShvSq := Family Vec Bool
  commShift_action W := (inferInstance : (tensorLeft W).CommShift ℤ)
  isTriangulated_action W := (inferInstance : (tensorLeft W).IsTriangulated)
  constant := 𝟭 Vec
  constantIso := idLin Vec
  dualizing := 𝟭 Vec
  dualizingIso := idLin Vec
  projection := idProj Vec
  cochains := 𝟭 Vec
  adjCochains := Adjunction.id
  box := (curriedTensor Vec).flip ⋙ (Functor.whiskeringRight _ _ _).obj (Family.pairZero Vec)
  commShift_box F := inferInstanceAs ((tensorRight F ⋙ Family.pairZero Vec).CommShift ℤ)
  isTriangulated_box F := inferInstanceAs (tensorRight F ⋙ Family.pairZero Vec).IsTriangulated
  commShift_boxFlip F := inferInstanceAs ((tensorLeft F ⋙ Family.pairZero Vec).CommShift ℤ)
  isTriangulated_boxFlip F := inferInstanceAs (tensorLeft F ⋙ Family.pairZero Vec).IsTriangulated
  swap := 𝟭 _
  boxSwap := NatIso.ofComponents (fun F₁ => NatIso.ofComponents
    (fun F₂ => (Family.pairZero Vec).mapIso (β_ F₁ F₂))
    (fun f => by
      change (Family.pairZero Vec).map (F₁ ◁ f) ≫ (Family.pairZero Vec).map _ =
        (Family.pairZero Vec).map _ ≫ (Family.pairZero Vec).map (f ▷ F₁)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (BraidedCategory.braiding_naturality_right F₁ f)))
    (fun f => NatTrans.ext (funext fun F₂ => by
      change (Family.pairZero Vec).map (f ▷ F₂) ≫ (Family.pairZero Vec).map _ =
        (Family.pairZero Vec).map _ ≫ (Family.pairZero Vec).map (F₂ ◁ f)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (BraidedCategory.braiding_naturality_left f F₂)))
  diagPullback := Family.eval Vec true
  swapDiagPullback := Functor.leftUnitor _
  tensorStarConstant := NatIso.ofComponents (fun W => NatIso.ofComponents (fun F => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
  diagPushforward := Family.pairZero Vec
  adjDiag := Family.evalAdj
  diagPullbackShriek := Family.eval Vec true
  diagPushforwardProper := Family.pairZero Vec
  adjDiagShriek := Family.pairZeroAdj
  constructible := ⊤

/-- The second member of a pair in the tensor square is zero. -/
theorem isZero_of_boxClosure_wider {G : Family Vec Bool} (h : boxClosure wider.box G) :
    IsZero (G.obj false) := by
  refine h (Family.vanishingAt false)
    { toIsStrictlyTriangulated := {}, isClosedUnderCoproducts := fun _ => inferInstance } ?_
  rintro _ ⟨p⟩
  exact isZero_zero Vec

/-- The tensor square consists of the pairs `(X, 0)`. -/
instance isEquivalence_eval_wider :
    ((boxClosure wider.box).ι ⋙ Family.eval Vec true).IsEquivalence where
  faithful := ⟨fun {G _} _ _ h => ObjectProperty.hom_ext _ (Family.hom_ext fun i => match i with
    | true => h
    | false => (isZero_of_boxClosure_wider G.2).eq_of_src _ _)⟩
  full := ⟨fun a => ⟨ObjectProperty.homMk ⟨fun i => match i with
    | true => a
    | false => 0⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨(((boxLift wider.box).obj X).obj (𝟙_ Vec)), ⟨λ_ X⟩⟩⟩

/-- The self-duality of `wider`. -/
def widerDatum : wider.CochainSelfDuality where
  unit := ((boxLift wider.box).obj (𝟙_ Vec)).obj (𝟙_ Vec)
  contract := ((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ (curriedTensor Vec).flip
  contract_box := boxContractIso Vec
  continuous_contract F J := inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ tensorLeft F))
  commShift_contract F := inferInstanceAs
    ((((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ tensorLeft F).CommShift ℤ)
  isTriangulated_contract F := inferInstanceAs
    (((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ tensorLeft F).IsTriangulated
  zigzag := (curriedTensor Vec).flip.mapIso (λ_ (𝟙_ Vec)) ≪≫ zigIso Vec
  contractDual := ((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ curriedTensor Vec
  contractDual_box := boxContractDualIso Vec
  continuous_contractDual F J := inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ tensorRight F))
  commShift_contractDual F := inferInstanceAs
    ((((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ tensorRight F).CommShift ℤ)
  isTriangulated_contractDual F := inferInstanceAs
    (((boxClosure wider.box).ι ⋙ Family.eval Vec true) ⋙ tensorRight F).IsTriangulated
  zigzagDual := (curriedTensor Vec).mapIso (λ_ (𝟙_ Vec)) ≪≫ zigDualIso Vec

/-- Characterisation: the canonical self-duality does not need the boxes `F₁ ⊠ F₂` to generate
`Shv(Y × Y)`: `wider` has one, although the pair `(0, ℚ)` is not generated by boxes, as the constant
sheaf of the diagonal of the affine line is not. Catches a self-duality with tensor square
`Shv(Y × Y)`.
Catalogue: rt-con-canonical-self-duality-shv-quasi-compact-scheme-y. -/
theorem nonempty_cochainSelfDuality_wider : Nonempty wider.CochainSelfDuality := ⟨widerDatum⟩

/-- Characterisation: on `wider` the boxes do not generate: they are pairs `(X, 0)`.
Catalogue: rt-con-canonical-self-duality-shv-quasi-compact-scheme-y. -/
theorem not_isGeneratedByBoxes_wider : ¬ wider.IsGeneratedByBoxes := fun h =>
  not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero (isZero_of_boxClosure_wider
    (boxClosure_of_isGeneratedByBoxes h ⟨fun _ => ModuleCat.of ℚ ℚ⟩)))

end Wider

end SingularSupportBettiDualitySanity


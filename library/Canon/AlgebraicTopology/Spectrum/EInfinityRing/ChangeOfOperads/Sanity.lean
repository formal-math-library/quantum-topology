import Canon.AlgebraicTopology.Spectrum.EInfinityRing.ChangeOfOperads
import Canon.Lemmas.ComplementaryLemmas.LinearIsometries.Contractible
import Mathlib.CategoryTheory.Monad.Coequalizer

universe v u w

open CategoryTheory Limits Simplicial

noncomputable section

namespace CategoryTheory.Monad

variable {𝒞 : Type u} [Category.{v} 𝒞] {O C : Monad 𝒞} (θ : O ⟶ C)

/-- Along the identity of `C`, the right action of `C` on the free `C`-algebras is `μ`, that of
`C` on itself (`Monad.toRightModule`): `B(C, C, R)` is the standard resolution.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem freeRightModule_id_act (X : 𝒞) :
    ((freeRightModule (𝟙 C)).act.app X).f = (toRightModule C).act.app X :=
  (congrArg (· ≫ C.μ.app X) (C.map_id _)).trans (Category.id_comp _)

/-- The underlying object of `VR` is the realization of the underlying simplicial object of
`B_*(C, O, R)`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem AlgebraRealization.barReplacement_A {real : SimplicialObject 𝒞 ⥤ 𝒞}
    {κ : ((SimplicialObject.whiskering _ _).obj C.forget ⋙ real) ⋙ C.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (C.forget ⋙ C.toFunctor) ⋙ real}
    (L : C.AlgebraRealization real κ) {R : O.Algebra} (B : O.TwoSidedBar R (freeRightModule θ)) :
    Nonempty ((L.barReplacement θ B).A ≅ real.obj (B.toSimplicialObject ⋙ C.forget)) :=
  ⟨L.iso.app B.toSimplicialObject⟩

/-- The `q`-th level of `B_*(C, O, R)` is the free `C`-algebra `C Oᵠ R`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem barReplacement_level {R : O.Algebra} (B : O.TwoSidedBar R (freeRightModule θ)) (q : ℕ) :
    Nonempty (B.toSimplicialObject _⦋q⦌ ≅ C.free.obj (O.barIter R q)) :=
  ⟨B.iso q⟩

/-- `Tᵠ (𝟙 X) = 𝟙 (Tᵠ X)`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem barIterMap_id {T : Monad 𝒞} (X : T.Algebra) (q : ℕ) :
    barIterMap (𝟙 X) q = 𝟙 (T.barIter X q) := by
  induction q with
  | zero => exact Algebra.id_f X
  | succ q ih => exact (congrArg T.map ih).trans (T.map_id _)

/-- Two bar objects `B_*(F, T, X)` have isomorphic simplicial objects: `B_*(1, 1, 1)` is
levelwise invertible.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem TwoSidedBar.isIso_map_id {𝒟 : Type*} [Category 𝒟] {T : Monad 𝒞} {X : T.Algebra}
    {F : RightModule T 𝒟} (B B' : T.TwoSidedBar X F) : IsIso (B.map B' (𝟙 X) (𝟙 F)) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((B.map B' (𝟙 X) (𝟙 F)).app n) := by
    change IsIso ((B.iso _).hom ≫ F.F.map (barIterMap (𝟙 X) _) ≫ 𝟙 _ ≫ (B'.iso _).inv)
    rw [barIterMap_id, Functor.map_id]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The underlying objects of the iterates `(FU)ᵠ R` of the free–forgetful comonad are the
iterates `Cᵠ R`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def barIterIso (R : C.Algebra) (q : ℕ) : C.barIter R q ≅ (C.adj.toComonad.barObj R q).A :=
  match q with
  | 0 => Iso.refl _
  | q + 1 => C.mapIso (barIterIso R q)

/-- On underlying objects, `barIterIso` carries the comonadic faces to `barTailFace`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem barIterIso_barFace (R : C.Algebra) (k : ℕ) (j : Fin (k + 1)) :
    (barIterIso R (k + 1)).hom ≫ (C.adj.toComonad.barFace R k j).f =
      C.barTailFace R k j ≫ (barIterIso R k).hom :=
  match k, j with
  | 0, ⟨0, _⟩ => by
    change C.map (𝟙 R.A) ≫ (C.adj.counit.app R).f = R.a ≫ 𝟙 R.A
    simp only [Functor.id_obj, Functor.map_id, Functor.comp_obj, adj_counit, Category.id_comp,
      Category.comp_id]
  | k + 1, ⟨0, _⟩ => by
    change C.map (C.map (barIterIso R k).hom) ≫ (C.adj.counit.app (C.free.obj _)).f =
      C.μ.app (C.barIter R k) ≫ C.map (barIterIso R k).hom
    simp only [Functor.id_obj, Functor.comp_obj, adj_counit, free_obj_a]
    exact C.μ.naturality _
  | k + 1, ⟨j + 1, h⟩ => by
    change C.map (barIterIso R (k + 1)).hom ≫
        C.map (C.adj.toComonad.barFace R k ⟨j, by omega⟩).f =
      C.map (C.barTailFace R k ⟨j, by omega⟩) ≫ C.map (barIterIso R k).hom
    rw [← Functor.map_comp, ← Functor.map_comp, barIterIso_barFace R k ⟨j, by omega⟩]
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- On underlying objects, `barIterIso` carries the comonadic degeneracies to
`C barTailDegeneracy`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem barIterIso_barDegeneracy (R : C.Algebra) (k : ℕ) (j : Fin (k + 1)) :
    (barIterIso R (k + 1)).hom ≫ (C.adj.toComonad.barDegeneracy R k j).f =
      C.map (C.barTailDegeneracy R k j) ≫ (barIterIso R (k + 2)).hom :=
  match k, j with
  | 0, ⟨0, _⟩ => by
    change C.map (𝟙 R.A) ≫ C.map (C.adj.unit.app R.A) =
      C.map (C.η.app R.A) ≫ C.map (C.map (𝟙 R.A))
    rw [adj_unit]
    exact (C.map_comp _ _).symm.trans ((congrArg C.map (C.η.naturality _)).trans (C.map_comp _ _))
  | k + 1, ⟨0, _⟩ => by
    change C.map (C.map (barIterIso R k).hom) ≫ C.map (C.adj.unit.app (C.obj _)) =
      C.map (C.η.app (C.obj (C.barIter R k))) ≫ C.map (C.map (C.map (barIterIso R k).hom))
    rw [adj_unit]
    exact (C.map_comp _ _).symm.trans ((congrArg C.map (C.η.naturality _)).trans (C.map_comp _ _))
  | k + 1, ⟨j + 1, h⟩ => by
    change C.map (barIterIso R (k + 1)).hom ≫
        C.map (C.adj.toComonad.barDegeneracy R k ⟨j, by omega⟩).f =
      C.map (C.map (C.barTailDegeneracy R k ⟨j, by omega⟩)) ≫ C.map (barIterIso R (k + 2)).hom
    rw [← Functor.map_comp, barIterIso_barDegeneracy R k ⟨j, by omega⟩]
    exact C.map_comp _ _
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The level `(FU)^{q+1} R` of the comonadic bar resolution is the free `C`-algebra
`C Cᵠ R`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def barLevelIso (R : C.Algebra) (q : ℕ) :
    C.adj.toComonad.barObj R (q + 1) ≅ (freeRightModule (𝟙 C)).F.obj (C.barIter R q) :=
  (C.free.mapIso (barIterIso R q)).symm

/-- `barLevelIso` carries the comonadic faces to those of `B_*(C, C, R)`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
@[reassoc]
theorem barLevelIso_barFace (R : C.Algebra) (k : ℕ) (i : Fin (k + 2)) :
    (barLevelIso R (k + 1)).inv ≫ C.adj.toComonad.barFace R (k + 1) i =
      C.barFace R (freeRightModule (𝟙 C)) k i ≫ (barLevelIso R k).inv := by
  ext
  cases i using Fin.cases with
  | zero =>
    change C.map (C.map (barIterIso R k).hom) ≫ (C.adj.counit.app (C.free.obj _)).f =
      (C.map (𝟙 _) ≫ C.μ.app (C.barIter R k)) ≫ C.map (barIterIso R k).hom
    simp only [Functor.id_obj, Functor.comp_obj, adj_counit, free_obj_a, Functor.map_id,
      Category.id_comp]
    exact C.μ.naturality _
  | succ j =>
    change C.map (barIterIso R (k + 1)).hom ≫ C.map (C.adj.toComonad.barFace R k j).f =
      C.map (C.barTailFace R k j) ≫ C.map (barIterIso R k).hom
    rw [← Functor.map_comp, ← Functor.map_comp, barIterIso_barFace R k j]

/-- `barLevelIso` carries the comonadic degeneracies to those of `B_*(C, C, R)`.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
@[reassoc]
theorem barLevelIso_barDegeneracy (R : C.Algebra) (k : ℕ) (j : Fin (k + 1)) :
    (barLevelIso R k).inv ≫ C.adj.toComonad.barDegeneracy R k j =
      (freeRightModule (𝟙 C)).F.map (C.barTailDegeneracy R k j) ≫ (barLevelIso R (k + 1)).inv := by
  ext
  exact barIterIso_barDegeneracy R k j

/-- The comonadic bar resolution `B_*(FU) R` of the free–forgetful adjunction, read as the
two-sided bar object `B_*(C, C, R)` on free `C`-algebras (`freeRightModule (𝟙 C)`).
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def TwoSidedBar.ofBarResolution {R : C.Algebra} (B : C.adj.BarResolution R) :
    C.TwoSidedBar R (freeRightModule (𝟙 C)) where
  toSimplicialObject := B.toAugmented.left
  iso q := B.iso q ≪≫ barLevelIso R q
  δ_eq k i := by
    rw [B.δ_eq, Iso.trans_hom, Iso.trans_inv, Category.assoc,
      ← barLevelIso_barFace_assoc, Iso.hom_inv_id_assoc]
  σ_eq k j := by
    rw [B.σ_eq, Iso.trans_hom, Iso.trans_inv, Category.assoc,
      ← barLevelIso_barDegeneracy_assoc, Iso.hom_inv_id_assoc]

/-- At `θ = 𝟙 C`, `VR` is the bar resolution `UR = B(C, C, R)`
(`AlgebraRealization.barResolution`), as `C`-algebras.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem AlgebraRealization.barReplacement_id {real : SimplicialObject 𝒞 ⥤ 𝒞}
    {κ : ((SimplicialObject.whiskering _ _).obj C.forget ⋙ real) ⋙ C.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (C.forget ⋙ C.toFunctor) ⋙ real}
    (L : C.AlgebraRealization real κ) {R : C.Algebra}
    (B : C.TwoSidedBar R (freeRightModule (𝟙 C))) (B' : C.adj.BarResolution R) :
    Nonempty (L.barReplacement (𝟙 C) B ≅ L.barResolution B') := by
  have h := TwoSidedBar.isIso_map_id B (TwoSidedBar.ofBarResolution B')
  exact ⟨algebraFunctorOfMonadHomId.app _ ≪≫ L.functor.mapIso (@asIso _ _ _ _ _ h)⟩

/-- At `θ = 𝟙 C`, the comparison `B(C, C, R) ⟶ VR` is an isomorphism.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
theorem AlgebraRealization.isIso_barReplacementComparison_id {real : SimplicialObject 𝒞 ⥤ 𝒞}
    {κ : ((SimplicialObject.whiskering _ _).obj C.forget ⋙ real) ⋙ C.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (C.forget ⋙ C.toFunctor) ⋙ real}
    (L : C.AlgebraRealization real κ) {R : C.Algebra} (B₀ : C.TwoSidedBar R (toRightModule C))
    (B : C.TwoSidedBar R (freeRightModule (𝟙 C))) :
    IsIso (L.barReplacementComparison (𝟙 C) B₀ B) := by
  have (n : SimplexCategoryᵒᵖ) :
      IsIso ((B₀.map B.forgetFree (𝟙 R) (toRightModuleHom (𝟙 C))).app n) := by
    change IsIso ((B₀.iso _).hom ≫ C.map (barIterMap (𝟙 R) _) ≫ 𝟙 _ ≫
      (B.forgetFree.iso _).inv)
    rw [barIterMap_id, Functor.map_id]
    exact IsIso.comp_isIso' (Iso.isIso_hom _)
      (IsIso.comp_isIso' (IsIso.id _) (IsIso.comp_isIso' (IsIso.id _) (Iso.isIso_inv _)))
  have := NatIso.isIso_of_isIso_app (B₀.map B.forgetFree (𝟙 R) (toRightModuleHom (𝟙 C)))
  exact IsIso.comp_isIso' (Functor.map_isIso real _) (Iso.isIso_inv _)

/-- `VM` is the second coordinate of the realization of `B_*(C[1], O[1], (R; M))`.
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
theorem PairMonad.barReplacementModule_iso {𝒟 : Type u} [Category.{v} 𝒟] {P : O.PairMonad 𝒟}
    {P' : C.PairMonad 𝒟} (Θ : PairMonad.Hom θ P P') {real : SimplicialObject (𝒞 × 𝒟) ⥤ 𝒞 × 𝒟}
    {κ : ((SimplicialObject.whiskering _ _).obj P'.toMonad.forget ⋙ real) ⋙ P'.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P'.toMonad.forget ⋙ P'.toMonad.toFunctor) ⋙ real}
    (L : P'.toMonad.AlgebraRealization real κ) {RM : P.toMonad.Algebra}
    (B : P.toMonad.TwoSidedBar RM (freeRightModule Θ.toHom)) :
    Nonempty (PairMonad.barReplacementModule Θ L B ≅
      (real.obj (B.toSimplicialObject ⋙ P'.toMonad.forget)).2) :=
  ⟨(Prod.snd 𝒞 𝒟).mapIso (L.iso.app B.toSimplicialObject)⟩

/-- The second coordinate of the `q`-th level of `B_*(C[1], O[1], (R; M))` is that of
`C[1] O[1]ᵠ (R; M)`.
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
theorem PairMonad.barReplacementModule_level {𝒟 : Type u} [Category.{v} 𝒟] {P : O.PairMonad 𝒟}
    {P' : C.PairMonad 𝒟} (Θ : PairMonad.Hom θ P P') {RM : P.toMonad.Algebra}
    (B : P.toMonad.TwoSidedBar RM (freeRightModule Θ.toHom)) (q : ℕ) :
    Nonempty ((B.toSimplicialObject _⦋q⦌).A.2 ≅ (P'.toMonad.obj (P.toMonad.barIter RM q)).2) :=
  ⟨(Prod.snd 𝒞 𝒟).mapIso (P'.toMonad.forget.mapIso (B.iso q))⟩

/-- The identity map of pair-monads `C[1] ⟶ C[1]`, over `𝟙 C`.
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
def PairMonad.Hom.id {𝒟 : Type u} [Category.{v} 𝒟] (P : C.PairMonad 𝒟) :
    PairMonad.Hom (𝟙 C) P P where
  toHom := 𝟙 _
  fst_comm _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- At `θ[1] = 𝟙`, `VM` is the second coordinate `UM` of the bar resolution
`(UR; UM) = B(C[1], C[1], (R; M))` (`PairMonad.barResolution`).
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
theorem PairMonad.barReplacementModule_id {𝒟 : Type u} [Category.{v} 𝒟] (P : C.PairMonad 𝒟)
    {real : SimplicialObject (𝒞 × 𝒟) ⥤ 𝒞 × 𝒟}
    {κ : ((SimplicialObject.whiskering _ _).obj P.toMonad.forget ⋙ real) ⋙ P.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P.toMonad.forget ⋙ P.toMonad.toFunctor) ⋙ real}
    (L : P.toMonad.AlgebraRealization real κ) {RM : P.toMonad.Algebra}
    (B : P.toMonad.TwoSidedBar RM (freeRightModule (PairMonad.Hom.id P).toHom))
    (B' : P.toMonad.adj.BarResolution RM) :
    Nonempty (PairMonad.barReplacementModule (PairMonad.Hom.id P) L B ≅
      (P.barResolution L B').A.2) := by
  obtain ⟨e⟩ := L.barReplacement_id B B'
  have e₂ := (Prod.snd 𝒞 𝒟).mapIso (P.toMonad.forget.mapIso e)
  exact ⟨e₂⟩

/-- At `θ[1] = 𝟙`, the second coordinate `B(C[1], C[1], (R; M))₂ ⟶ VM` of the comparison is an
isomorphism.
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
theorem PairMonad.isIso_barReplacementModuleComparison_id {𝒟 : Type u} [Category.{v} 𝒟]
    (P : C.PairMonad 𝒟) {real : SimplicialObject (𝒞 × 𝒟) ⥤ 𝒞 × 𝒟}
    {κ : ((SimplicialObject.whiskering _ _).obj P.toMonad.forget ⋙ real) ⋙ P.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P.toMonad.forget ⋙ P.toMonad.toFunctor) ⋙ real}
    (L : P.toMonad.AlgebraRealization real κ) {RM : P.toMonad.Algebra}
    (B₀ : P.toMonad.TwoSidedBar RM (toRightModule P.toMonad))
    (B : P.toMonad.TwoSidedBar RM (freeRightModule (PairMonad.Hom.id P).toHom)) :
    IsIso (PairMonad.barReplacementModuleComparison (PairMonad.Hom.id P) L B₀ B) := by
  have := L.isIso_barReplacementComparison_id B₀ B
  exact Functor.map_isIso (Prod.snd 𝒞 𝒟) (L.barReplacementComparison (𝟙 _) B₀ B)

/-- `C ⊗ V` is the free `C`-algebra: maps `C ⊗ V ⟶ A` of `C`-algebras are maps `V ⟶ A`.
Catalogue: ht-not-tensor-notation-c-v-and-d-c-a. -/
theorem free_notation_homEquiv (V : 𝒞) (A : C.Algebra) :
    Nonempty ((C ⊗ₒ V ⟶ A) ≃ (V ⟶ A.A)) :=
  ⟨C.adj.homEquiv V A⟩

variable [HasColimitsOfShape WalkingReflexivePair 𝒞]
  [PreservesColimitsOfShape WalkingReflexivePair (C : 𝒞 ⥤ 𝒞)]

/-- The quotient map `C A ⟶ f_! A` coequalizes `Cξ` and `μ ∘ Cθ` on underlying objects.
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
theorem extensionOfScalarsπ_condition (A : O.Algebra) :
    C.map A.a ≫ (extensionOfScalarsπ θ A).f =
      C.map (θ.app A.A) ≫ C.μ.app A.A ≫ (extensionOfScalarsπ θ A).f := by
  have h := (colimit.w ((extensionOfScalarsDiagram θ).obj A) WalkingReflexivePair.Hom.left).trans
    (colimit.w ((extensionOfScalarsDiagram θ).obj A) WalkingReflexivePair.Hom.right).symm
  have h2 : C.map A.a ≫ (extensionOfScalarsπ θ A).f =
      (C.map (θ.app A.A) ≫ C.μ.app A.A) ≫ (extensionOfScalarsπ θ A).f :=
    congrArg Algebra.Hom.f h
  exact h2.trans (Category.assoc _ _ _)

/-- `f_!` on a map `g` of `O`-algebras is compatible with the quotient maps and `C g`.
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
theorem extensionOfScalarsπ_naturality {A A' : O.Algebra} (g : A ⟶ A') :
    C.free.map g.f ≫ extensionOfScalarsπ θ A' =
      extensionOfScalarsπ θ A ≫ (extensionOfScalars θ).map g :=
  (colimit.ι_map ((extensionOfScalarsDiagram θ).map g) WalkingReflexivePair.zero).symm

/-- Extension of scalars along the identity of `C` is the identity: `C ⊗_C A ≅ A` (Beck's
coequalizer `C C A ⇉ C A → A`).
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
theorem extensionOfScalars_id (A : C.Algebra) : Nonempty (C ⊗ₒ[𝟙 C] A ≅ A) := by
  let D := (extensionOfScalarsDiagram (𝟙 C)).obj A
  have hbot : D.map WalkingReflexivePair.Hom.right = FreeCoequalizer.bottomMap A := by
    ext
    exact (congrArg (· ≫ C.μ.app A.A) (C.map_id _)).trans (Category.id_comp _)
  have key : ∀ (g : C.free.obj (C.obj A.A) ⟶ C.free.obj A.A) (_ : g = FreeCoequalizer.bottomMap A)
      (w : FreeCoequalizer.topMap A ≫ FreeCoequalizer.π A = g ≫ FreeCoequalizer.π A),
      Nonempty (IsColimit (Cofork.ofπ (FreeCoequalizer.π A) w)) := by
    rintro g rfl w
    exact ⟨beckAlgebraCoequalizer A⟩
  have w : D.map WalkingReflexivePair.Hom.left ≫ FreeCoequalizer.π A =
      D.map WalkingReflexivePair.Hom.right ≫ FreeCoequalizer.π A := by
    rw [hbot]
    exact FreeCoequalizer.condition A
  obtain ⟨hc⟩ := key (D.map WalkingReflexivePair.Hom.right) hbot w
  exact ⟨(colimit.isColimit D).coconePointUniqueUpToIso
    (ReflexiveCofork.isColimitEquiv D (ReflexiveCofork.mk (FreeCoequalizer.π A) w) hc)⟩

/-- `f_! A` agrees with the object-level `C ⊗_O A = Monad.quotientTensorAlgebra θ A` of EKMM
Remark 4.7 (`Spectrum.LSpectrum.RingMonad`).
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
theorem extensionOfScalars_obj_iso_quotientTensorAlgebra [HasCoequalizers 𝒞] (A : O.Algebra) :
    Nonempty ((extensionOfScalars θ).obj A ≅ quotientTensorAlgebra θ A) :=
  ⟨(colimit.isColimit _).coconePointUniqueUpToIso (colimit.isColimit _)⟩

end CategoryTheory.Monad

namespace CoordinateFree

open ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A weak equivalence of `C`-algebras becomes an isomorphism in `ho S[C]`.
Catalogue: ht-def-the-homotopy-category-of-e-ring-spectra-ho-s-e. -/
theorem isIso_Q_map {C : OperadOverL.{u, w} U} (T : OperadMonad.{u, v, w} C)
    {A B : T.toMonad.Algebra} (f : A ⟶ B) (hf : Spectrum.IsWeakEquivalence f.f) :
    IsIso (T.weakEquivalences.Q.map f) :=
  MorphismProperty.Q_inverts T.weakEquivalences f hf

/-- The spaces `C(n)` of an `E∞` operad over `L` are path-connected.
Catalogue: ht-def-the-homotopy-category-of-e-ring-spectra-ho-s-e. -/
theorem EInfinityOperadOverL.pathConnectedSpace (O : EInfinityOperadOverL U) (n : ℕ) :
    PathConnectedSpace (O.ops n) :=
  have := O.isEInfinity.contractible n
  inferInstance

end CoordinateFree

import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory.Sanity
import Canon.HigherFusion.BraidedDelooping
import Canon.HigherFusion.FusionTwo.ModuleFunctor.Sanity
import Canon.HigherFusion.FusionTwo.MoritaEquivalence
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.Checks.HigherFusion.DoubledModule
import Canon.Lemmas.Checks.HigherFusion.MonoidGraded
import Canon.Lemmas.FurtherTheory.FusionTwo.ConnectedRegular
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectBraided
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ZeroAction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedDual
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedTransfer
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.FurtherNotions.RegularDual.Pointed
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests of Morita equivalence of linear monoidal 2-categories

* **Examples.** A fusion 2-category is Morita equivalent to the monoidally opposite
  endomorphisms of its regular module, in particular the finite semisimple complex categories are.
* **Monoidal equivalence.** A connected fusion 2-category is Morita equivalent to itself and to all
  that is monoidally equivalent to it, for instance the finite semisimple complex categories are.
  So are the 2-vector spaces graded by a group of two elements, which are not connected.
* **A different dual.** Graded 2-vector spaces over a group of two elements have a Morita
  equivalent that is not monoidally equivalent to them.
* **Order.** The tensor product of endofunctors applies the first factor first, which is seen at
  translations of a noncommutative monoid.
* **Necessary conditions.** Morita equivalence needs a nonzero unit on the left, and on the right
  both an object with nonzero identity and one with zero identity, the constant zero module
  functor of a finite semisimple module 2-category, and splittings of idempotent 2-morphisms.
* **Non-examples.** The zero 2-category and the delooping of vector spaces, which has no zero
  object, are Morita equivalent to no linear monoidal 2-category on the respective side, and the
  endomorphisms of the zero module are Morita equivalent to no fusion 2-category, nor are those of
  an indecomposable module that is not finite semisimple.  The 2-vector spaces graded by a monoid
  that is no group lack duals, and are Morita equivalent to nothing.
-/

namespace HigherFusion.MoritaEquivalenceSanity

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w w₁ v₁ u₁ w₂ v₂ u₂ v₃ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

section Zero

variable {M : Type u₃} [Bicategory.{w₁, v₃} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M}

omit [LocallyLinear k M] in
/-- A linear action takes an object with zero identity to one with zero identity. -/
theorem isZero_id_actObj_right [A.IsLinear k] (c : C) {m : M} (h : IsZero (𝟙 m)) :
    IsZero (𝟙 (A.actObj c m)) := by
  have e : A.actHom₂ (𝟙 (𝟙 c)) (𝟙 (𝟙 m)) = 0 := by
    rw [(IsZero.iff_id_eq_zero _).1 h]
    exact ModuleTwoFunctor.actHom₂_zero k A _
  refine (((IsZero.iff_id_eq_zero _).2 ?_ : IsZero (A.actHom (𝟙 c) (𝟙 m)))).of_iso
    (A.actIdIso c m).symm
  exact (A.act.map₂_id _).symm.trans e

omit [LocallyLinear k M] in
/-- A linear action takes every object to one with zero identity under an object with zero
identity. -/
theorem isZero_id_actObj_left [A.IsLinear k] {c : C} (m : M) (h : IsZero (𝟙 c)) :
    IsZero (𝟙 (A.actObj c m)) := by
  have e : A.actHom₂ (0 : 𝟙 c ⟶ 𝟙 c) (𝟙 (𝟙 m)) = 0 := by
    simpa using ModuleTwoCategory.IsLinear.map₂_add_smul_left (k := k) (A := A)
      (0 : 𝟙 c ⟶ 𝟙 c) 0 (𝟙 (𝟙 m)) 1
  rw [← (IsZero.iff_id_eq_zero _).1 h] at e
  refine (((IsZero.iff_id_eq_zero _).2 ?_ : IsZero (A.actHom (𝟙 c) (𝟙 m)))).of_iso
    (A.actIdIso c m).symm
  exact (A.act.map₂_id _).symm.trans e

include k in
/-- Between objects one of which has zero identity all 1-morphisms are zero. -/
theorem isZero_hom_of_isZero_id {a b : M} (h : IsZero (𝟙 b)) (f : a ⟶ b) : IsZero f :=
  (isZero_comp_right k f h).of_iso (ρ_ f).symm

variable [A.IsLinear k]

/-- A zero module transformation has zero components. -/
theorem isZero_app {F G : LinearModuleEnd k A} {x : F ⟶ G} (h : IsZero x) (m : M) :
    IsZero (x.hom.trans.app m) :=
  (IsZero.iff_id_eq_zero _).2
    (congrArg (fun Γ => Γ.hom.1.as.app m) ((IsZero.iff_id_eq_zero _).1 h))

/-- A module transformation with zero components is zero. -/
theorem isZero_end {F G : LinearModuleEnd k A} {x : F ⟶ G}
    (h : ∀ m, IsZero (x.hom.trans.app m)) : IsZero x :=
  (IsZero.iff_id_eq_zero _).2
    (InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => (h m).eq_of_src _ _))

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] in
/-- The tensor product of endofunctors is the monoidal opposite of composition: `F ⊗ G` applies
`F` first. -/
theorem endMonoidal_tensorObj (F G : LinearModuleEnd k A) (m : M) :
    ((LinearModuleEnd.monoidal k A).tensorObj F G).1.obj m = G.1.obj (F.1.obj m) :=
  rfl

/-- The constant pseudofunctor at an object with zero identity. -/
def constZero (Z : M) (hZ : IsZero (𝟙 Z)) : M ⥤ᵖ M where
  obj _ := Z
  map _ := 𝟙 Z
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id _ := rfl
  map₂_comp _ _ := hZ.eq_of_src _ _
  map₂_whisker_left _ _ _ _ := hZ.eq_of_src _ _
  map₂_whisker_right _ _ := hZ.eq_of_src _ _
  map₂_associator _ _ _ := hZ.eq_of_src _ _
  map₂_left_unitor _ := hZ.eq_of_src _ _
  map₂_right_unitor _ := hZ.eq_of_src _ _

/-- The constant at a zero object is a linear module 2-functor. -/
theorem exists_isZero_end (hM : IsFiniteSemisimpleTwoCategory M k) :
    ∃ F : LinearModuleEnd k A, IsZero (𝟙 F) := by
  obtain ⟨Z, hZ⟩ := hM.hasFiniteDirectSums.exists_isZero
  have hs := fun {a : M} (f : a ⟶ Z) => isZero_hom_of_isZero_id (k := k) hZ f
  have hact : ∀ c, IsZero (𝟙 (A.actObj c Z)) := fun c => isZero_id_actObj_right (k := k) c hZ
  have hh : ∀ c, Nonempty (A.actObj c Z ⟶ Z) := fun c => by
    have := hM.hasFiniteDirectSums.homBiproducts (A.actObj c Z) Z
    have := hasZeroObject_of_hasFiniteBiproducts (A.actObj c Z ⟶ Z)
    exact ⟨(HasZeroObject.zero' _).zero⟩
  have hi : ∀ c, Nonempty (Z ⟶ A.actObj c Z) := fun c => by
    have := hM.hasFiniteDirectSums.homBiproducts Z (A.actObj c Z)
    have := hasZeroObject_of_hasFiniteBiproducts (Z ⟶ A.actObj c Z)
    exact ⟨(HasZeroObject.zero' _).zero⟩
  choose χ _ using fun c => (⟨(hh c).some, trivial⟩ : ∃ f : A.actObj c Z ⟶ Z, True)
  let F : ModuleTwoFunctor A A :=
    { toPseudofunctor := constZero Z hZ
      χ :=
        { app := fun p => χ p.1
          naturality := fun _ => (hs _).iso (hs _)
          naturality_naturality := fun _ => (hs _).eq_of_src _ _
          naturality_id := fun _ => (hs _).eq_of_src _ _
          naturality_comp := fun _ _ => (hs _).eq_of_src _ _ }
      χ_isEquivalence := fun p => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := χ p.1)
        (g := (hi p.1).some) ((hact p.1).iso (isZero_hom_of_isZero_id (k := k) (hact p.1) _))
        ((hs _).iso hZ), rfl⟩
      ω := fun _ _ _ => (hs _).iso (hs _)
      ω_naturality := fun _ _ _ => (hs _).eq_of_src _ _
      γ := fun _ => (hs _).iso (hs _)
      γ_naturality := fun _ => (hs _).eq_of_src _ _
      assoc_axiom := fun _ _ _ _ => (hs _).eq_of_src _ _
      unit_axiom := fun _ _ => (hs _).eq_of_src _ _ }
  let X : LinearModuleEnd k A := ⟨F, ⟨fun _ _ => { map_add := hZ.eq_of_src _ _ },
    fun _ _ => { map_smul := fun _ _ => hZ.eq_of_src _ _ }⟩⟩
  exact ⟨X, isZero_end fun _ => hZ⟩

end Zero

section Equivalence

/-- An object whose image under a linear biequivalence has zero identity has zero identity. -/
theorem isZero_id_of_map {B B' : Type*} [Bicategory B] [Bicategory B']
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)]
    {F : B ⥤ᵖ B'} (hF : IsLinearBiequivalence k F) (d : B) (h : IsZero (𝟙 (F.obj d))) :
    IsZero (𝟙 d) := by
  obtain ⟨-, G, -, ⟨σ, τ, ⟨η⟩, -⟩⟩ := hF
  let e : σ.app d ≫ τ.app d ≅ 𝟙 d :=
    ⟨η.inv.as.app d, η.hom.as.app d, congrArg (fun m => m.as.app d) η.inv_hom_id,
      congrArg (fun m => m.as.app d) η.hom_inv_id⟩
  have key : (𝟙 (𝟙 d)) ▷ σ.app d = (0 : 𝟙 d ⟶ 𝟙 d) ▷ σ.app d := by
    change (Pseudofunctor.id B).map₂ (𝟙 (𝟙 d)) ▷ σ.app d =
      (Pseudofunctor.id B).map₂ (0 : 𝟙 d ⟶ 𝟙 d) ▷ σ.app d
    rw [← cancel_mono (σ.naturality (𝟙 d)).hom, σ.naturality_naturality (𝟙 (𝟙 d)),
      σ.naturality_naturality (0 : 𝟙 d ⟶ 𝟙 d)]
    exact congrArg (fun t => (σ.naturality (𝟙 d)).hom ≫ σ.app d ◁ G.map₂ t)
      ((h.of_iso (F.mapId d)).eq_of_src _ _)
  have inj : ∀ {a b : B} (s : a ⟶ b) (t : b ⟶ a) (_ : s ≫ t ≅ 𝟙 a) (x y : 𝟙 a ⟶ 𝟙 a),
      x ▷ s = y ▷ s → x = y := fun {a _} s t e x y hxy => by
    refine (whiskerRight_iff _ _).1 ((cancel_epi (whiskerLeftIso (𝟙 a) e).hom).1 ?_)
    rw [whiskerLeftIso_hom, whisker_exchange, whisker_exchange, whiskerRight_comp,
      whiskerRight_comp, hxy]
  exact (IsZero.iff_id_eq_zero _).2 (inj (σ.app d) (τ.app d) e _ _ key)

end Equivalence

section Criteria

variable [IsAlgClosed k] [CharZero k]

/-- Morita equivalence needs a nonzero unit on the left. -/
theorem not_isZero_unit (h : AreMoritaEquivalent k MC MD) : ¬ IsZero (𝟙 MC.tensorUnit.unit) := by
  obtain ⟨-, M, _, _, _, _, A, _, -, ⟨⟨m, hm⟩, -⟩, -⟩ := h
  intro hI
  have hz := isZero_id_actObj_left (k := k) (A := A) m hI
  have hu := isZero_hom_of_isZero_id (k := k) hz (A.unit.inv.app m)
  exact hm ((isZero_comp_left k hu (A.unit.hom.app m)).of_iso
    ⟨A.unit.counit.inv.as.app m, A.unit.counit.hom.as.app m,
      congrArg (fun t => t.as.app m) A.unit.counit.inv_hom_id,
      congrArg (fun t => t.as.app m) A.unit.counit.hom_inv_id⟩)

/-- Morita equivalence needs an object with zero identity on the right. -/
theorem exists_isZero_of_areMoritaEquivalent
    (h : AreMoritaEquivalent k MC MD) : ∃ d : D, IsZero (𝟙 d) := by
  obtain ⟨-, M, _, _, _, _, A, _, hM, -, H, hH⟩ := h
  obtain ⟨Z, hZ⟩ := exists_isZero_end (A := A) hM
  have hF := hH
  obtain ⟨-, G, ⟨σ, τ, ⟨η⟩, ⟨ε⟩⟩, -⟩ := hH
  refine ⟨G.obj Z, isZero_id_of_map hF _ ?_⟩
  have hz : IsZero (τ.app Z) :=
    isZero_end fun m => isZero_hom_of_isZero_id (k := k) (isZero_app hZ m) _
  exact (isZero_end fun m => isZero_comp_left k (isZero_app hz m) _ :
    IsZero (τ.app Z ≫ σ.app Z)).of_iso
    ⟨ε.inv.as.app Z, ε.hom.as.app Z, congrArg (fun m => m.as.app Z) ε.inv_hom_id,
      congrArg (fun m => m.as.app Z) ε.hom_inv_id⟩

/-- Morita equivalence needs an object with nonzero identity on the right. -/
theorem exists_not_isZero_of_areMoritaEquivalent
    (h : AreMoritaEquivalent k MC MD) : ∃ d : D, ¬ IsZero (𝟙 d) := by
  obtain ⟨-, M, _, _, _, _, A, _, -, ⟨⟨m, hm⟩, -⟩, H, hH⟩ := h
  obtain ⟨hlin, G, ⟨σ, τ, ⟨η⟩, -⟩, -⟩ := hH
  let e := LinearModuleEnd.unit k A
  refine ⟨G.obj e, fun hd => hm ?_⟩
  have hFd : IsZero (H.map (𝟙 (G.obj e))) := by
    have := hlin.additive (G.obj e) (G.obj e)
    exact (H.mapFunctor (G.obj e) (G.obj e)).map_isZero hd
  have hs : IsZero (σ.app e) := isZero_end fun m =>
    isZero_hom_of_isZero_id (k := k) (isZero_app (hFd.of_iso (H.mapId (G.obj e)).symm) m) _
  exact (((isZero_end fun m => isZero_comp_left k (isZero_app hs m) _) :
    IsZero (σ.app e ≫ τ.app e)).of_iso
    ⟨η.hom.as.app e, η.inv.as.app e, congrArg (fun m => m.as.app e) η.hom_inv_id,
      congrArg (fun m => m.as.app e) η.inv_hom_id⟩ : IsZero (𝟙 e)) |> fun he =>
    (IsZero.iff_id_eq_zero _).2 (congrArg (fun Γ => Γ.hom.1.as.app m) ((IsZero.iff_id_eq_zero _).1 he))

/-- Morita equivalence needs a nonzero unit on the right. -/
theorem not_isZero_unit_right (h : AreMoritaEquivalent k MC MD) :
    ¬ IsZero (𝟙 MD.tensorUnit.unit) := by
  obtain ⟨-, M, _, _, _, _, A, _, -, ⟨⟨m, hm⟩, -⟩, H, hH⟩ := h
  intro hI
  have := hH.isLinear.additive MD.tensorUnit.unit MD.tensorUnit.unit
  have hι := isZero_end fun m' => isZero_hom_of_isZero_id (k := k)
    (isZero_app ((((H.mapFunctor MD.tensorUnit.unit MD.tensorUnit.unit).map_isZero hI).of_iso
      (H.mapId MD.tensorUnit.unit).symm)) m') (H.ι.hom.hom.trans.app m')
  exact hm (isZero_app (((isZero_end fun m' => isZero_comp_left k (isZero_app hι m') _) :
    IsZero (H.ι.hom ≫ H.ι.inv)).of_iso H.ι.unit) m)

/-- On the right of a Morita equivalence idempotent 2-morphisms split. -/
theorem isIdempotentComplete_of_areMoritaEquivalent (h : AreMoritaEquivalent k MC MD) (d d' : D) :
    IsIdempotentComplete (d ⟶ d') := by
  obtain ⟨-, M, _, _, _, _, A, _, hM, -, H, hH⟩ := h
  have (a b : M) : IsIdempotentComplete (a ⟶ b) :=
    have := (hM.isFiniteSemisimple a b).1
    inferInstance
  have := (Pseudofunctor.IsEquivalence.isBiequivalence hH.isEquivalence).2 d d'
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence
    ((H.mapFunctor d d').asEquivalence.trans
      (Reduction.FreeRetraction.homEquivalence (H.obj d) (H.obj d')))).2
    (ModuleTwoFunctor.isIdempotentComplete_hom k _ _)

/-- A fusion 2-category is Morita equivalent to the monoidally opposite endomorphisms of its
regular module. -/
theorem areMoritaEquivalent_endRegular {C : Type (max u₁ v₁ w₁)}
    [Bicategory.{w₁, max v₁ w₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C} (h : IsFusionTwoCategory k MC) :
    haveI := h.isLinear.toLocallyLinear
    haveI := isLinear_regular k h.isLinear
    AreMoritaEquivalent k MC (LinearModuleEnd.monoidal k (ModuleTwoCategory.regular MC)) := by
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular k h.isLinear
  exact ⟨h, C, inferInstance, inferInstance, inferInstance, inferInstance,
    ModuleTwoCategory.regular MC, this, h.isFiniteSemisimpleTwoCategory,
    isIndecomposable_regular k h, areMonoidallyEquivalent_refl k _⟩

end Criteria

section Self

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (max u₁ v₁ w₁)}
  [Bicategory.{w₁, max v₁ w₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

/-- Monoidally equivalent 2-categories are Morita equivalent, for a fusion 2-category that is
connected: its unit has a nonzero 1-morphism to every nonzero object. -/
theorem areMoritaEquivalent_of_areMonoidallyEquivalent (h : IsFusionTwoCategory k MC)
    (hconn : ∀ d : C, ¬ IsZero (𝟙 d) → ∃ f : MC.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (hD : AreMonoidallyEquivalent k MD MC) : AreMoritaEquivalent k MC MD := by
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular k h.isLinear
  exact ⟨h, C, inferInstance, inferInstance, inferInstance, inferInstance,
    ModuleTwoCategory.regular MC, this, h.isFiniteSemisimpleTwoCategory,
    isIndecomposable_regular k h, FurtherTheory.areMonoidallyEquivalent_trans hD
      (FurtherTheory.areMonoidallyEquivalent_regularEnd h hconn)⟩

/-- A connected fusion 2-category is Morita equivalent to itself. -/
theorem areMoritaEquivalent_self (h : IsFusionTwoCategory k MC)
    (hconn : ∀ d : C, ¬ IsZero (𝟙 d) → ∃ f : MC.tensorUnit.unit ⟶ d, ¬ IsZero f) :
    AreMoritaEquivalent k MC MC :=
  areMoritaEquivalent_of_areMonoidallyEquivalent.{w, w₁, v₁, u₁} h hconn
    (areMonoidallyEquivalent_refl k MC)

end Self

section Examples

open FinSemisimpleLinCat FinSemisimpleLinCat.Deligne Semisimple

/-- Real example: the finite semisimple complex categories are Morita equivalent to themselves. -/
theorem areMoritaEquivalent_complex :
    AreMoritaEquivalent ℂ (monoidalBicategory.{0, 0} ℂ) (monoidalBicategory.{0, 0} ℂ) := by
  refine areMoritaEquivalent_self FusionTwoCategorySanity.isFusionTwoCategory_complex
    fun X hX => ?_
  obtain ⟨x, hx⟩ : ∃ x : X.carrier, ¬ IsZero x := by
    by_contra! h
    exact hX ((IsZero.iff_id_eq_zero _).2 (by ext x; exact (h x).eq_of_src _ _))
  have h1 : 𝟙 (one.{0, 0} ℂ) ≠ 0 := fun h => one_ne_zero ((smul_id_one_bijective.{0, 0} ℂ).1
    (show (1 : ℂ) • 𝟙 (one.{0, 0} ℂ) = (0 : ℂ) • 𝟙 _ by rw [h, smul_zero, smul_zero]))
  obtain ⟨F, hF, hl, e⟩ := exists_linearFunctor_of_family (k := ℂ)
    (X := fun _ : PUnit.{1} => one.{0, 0} ℂ) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => h1) (fun _ => one_hom_eq_smul ℂ) (fun M => by
      obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := exists_biproduct_one ℂ M
      exact ⟨{ n := n, idx := fun _ => PUnit.unit, ι := fun j => b.ι j ≫ e.hom
               π := fun j => e.inv ≫ b.π j
               ι_π := fun j => by simp
               ι_π_ne := fun i j h => by simp [b.ι_π, h]
               total := by
                 have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
                 simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h }⟩) (fun _ => x)
  let f : unitCat.{0, 0} ℂ ⟶ X := { functor := F, additive := hF, linear := hl }
  refine ⟨f, fun h => hx (((IsZero.iff_id_eq_zero _).2 ?_).of_iso (e ⟨⟩).some.symm)⟩
  exact congrArg (fun t => t.app (one.{0, 0} ℂ)) ((IsZero.iff_id_eq_zero f).1 h)

/-- Real example: the finite semisimple complex categories are Morita equivalent to the
monoidally opposite endomorphisms of their regular module. -/
theorem exists_areMoritaEquivalent_complex :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear ℂ (a ⟶ b)) (MD : MonoidalBicategory D),
      AreMoritaEquivalent ℂ (monoidalBicategory.{0, 0} ℂ) MD := by
  have h := FusionTwoCategorySanity.isFusionTwoCategory_complex
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular ℂ h.isLinear
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, areMoritaEquivalent_endRegular h⟩

section Order

open ThinMonoidBicat

/-- The zero groups of 2-cells of a thin model. -/
abbrev thinPreadditive {X : Type} (a b : ThinPt X) : Preadditive (a ⟶ b) where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)

attribute [local instance] thinPreadditive

/-- The zero vector spaces of 2-cells of a thin model. -/
abbrev thinLinear {X : Type} (a b : ThinPt X) : Linear ℂ (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module ℂ PUnit)

attribute [local instance] thinLinear

/-- Right translation by a permutation, an endofunctor of the regular module of the
permutations. -/
def translation (a : Additive (Equiv.Perm (Fin 3))) :
    LinearModuleEnd ℂ (ModuleTwoCategory.regular (tM (Additive (Equiv.Perm (Fin 3))))) :=
  ⟨ModuleTwoFunctorSanity.ofEquivariant (fun x => x + a) fun c x =>
      ThinPt.ext (add_assoc c.val x a).symm,
    ⟨fun _ _ => { map_add := rfl }, fun _ _ => { map_smul := fun _ _ => rfl }⟩⟩

/-- The order of the tensor product is seen at two transpositions: translating by `a` first is
not translating by `b` first. -/
theorem endMonoidal_tensorObj_ne :
    let a := Additive.ofMul (Equiv.swap (0 : Fin 3) 1)
    let b := Additive.ofMul (Equiv.swap (1 : Fin 3) 2)
    ((LinearModuleEnd.monoidal ℂ _).tensorObj (translation a) (translation b)).1.obj ⟨0⟩ =
        ⟨a + b⟩ ∧
      ((LinearModuleEnd.monoidal ℂ _).tensorObj (translation b) (translation a)).1.obj ⟨0⟩ ≠
        ⟨a + b⟩ := by
  intro a b
  refine ⟨ThinPt.ext (congrArg (· + b) (zero_add a)), fun h => ?_⟩
  have h' : (0 + b) + a = a + b := congrArg ThinPt.val h
  exact absurd h' (by decide)

end Order

attribute [local instance] LocallyDiscrete.preadditiveHomPUnit LocallyDiscrete.linearHomPUnit

/-- Non-example: the zero 2-category is Morita equivalent to no linear monoidal 2-category. -/
theorem not_areMoritaEquivalent_punit {D' : Type u₂} [Bicategory.{w₂, v₂} D']
    [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)]
    (MD' : MonoidalBicategory D') :
    ¬ AreMoritaEquivalent ℂ (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) MD' :=
  fun h => not_isZero_unit h (LocallyDiscrete.isZero_hom _)

/-- Non-example: the 2-vector spaces graded by the monoid `{0, 1}` are linear, finite semisimple and
have a simple unit, but not all of them have duals, so they are Morita equivalent to no linear
monoidal 2-category, not even to the dual with respect to their regular module. -/
theorem not_areMoritaEquivalent_monoidGraded {D' : Type u₂} [Bicategory.{w₂, v₂} D']
    [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)]
    (MD' : MonoidalBicategory D') :
    ¬ AreMoritaEquivalent ℂ (Checks.MonoidGraded.convolution ℂ (ZMod 2)) MD' :=
  fun h => (Checks.MonoidGraded.not_isFusionTwoCategory_zmod_two ℂ).2.2.2 h.1

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- Non-example: the delooping of the finite-dimensional complex vector spaces has a nonzero unit
and no object with zero identity, and no linear monoidal 2-category is Morita equivalent to it. -/
theorem not_areMoritaEquivalent_delooping {C' : Type u₁} [Bicategory.{w₁, v₁} C']
    [∀ a b : C', Preadditive (a ⟶ b)] [∀ a b : C', Linear ℂ (a ⟶ b)]
    (MC' : MonoidalBicategory C') :
    ¬ AreMoritaEquivalent ℂ MC' (braidedDelooping (FGModuleCat ℂ)) := by
  intro h
  obtain ⟨d, hd⟩ := exists_isZero_of_areMoritaEquivalent h
  have h1 : (𝟙 (FGModuleCat.of ℂ ℂ) : FGModuleCat.of ℂ ℂ ⟶ _) = 0 :=
    (IsZero.iff_id_eq_zero _).1 hd
  have h2 := congrArg (fun f => f.hom.hom (1 : ℂ)) h1
  exact one_ne_zero h2

section ZeroModule

open ZeroModule

/-- Non-example: the endomorphisms of the zero module, which is finite semisimple and is acted on
linearly but is not indecomposable, are Morita equivalent to no fusion 2-category. -/
theorem not_areMoritaEquivalent_endZero {C : Type 1} [Bicategory.{0, 1} C]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear ℂ (a ⟶ b)]
    (MC : MonoidalBicategory C) :
    have := ZeroModule.locallyLinear ℂ
    have := isLinear_zeroAction MC ℂ
    ¬ AreMoritaEquivalent ℂ MC (LinearModuleEnd.monoidal ℂ (zeroAction MC)) := by
  intro hl hA h
  refine not_isZero_unit_right h ((IsZero.iff_id_eq_zero _).2 ?_)
  exact InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext
    fun _ => Subsingleton.elim _ _)

end ZeroModule

section DoubledModule

open Checks

/-- The 2-vector spaces are a fusion 2-category. -/
theorem isFusionTwoCategory_twoVect :
    IsFusionTwoCategory ℂ (GradedTwoVect.untwisted ℂ PUnit.{1}) :=
  GradedTwoVect.isFusionTwoCategory _ (GradedTwoVect.isNormalizedCocycle_one ℂ PUnit)

/-- Non-example: the 2-vector spaces act on themselves with pairs of 2-morphisms as 2-morphisms.
This module is linear and indecomposable but not finite semisimple, and its endomorphisms, in which
the identity of the first copy does not split, are Morita equivalent to no fusion 2-category. -/
theorem not_areMoritaEquivalent_endDoubled {C : Type 1} [Bicategory.{0, 1} C]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear ℂ (a ⟶ b)] (MC : MonoidalBicategory C) :
    have := isFusionTwoCategory_twoVect.isLinear.toLocallyLinear
    have := Doubled.locallyLinear (k := ℂ) (C := GradedTwoVect ℂ PUnit.{1})
    have := Doubled.isLinear isFusionTwoCategory_twoVect.isLinear
    ¬ AreMoritaEquivalent ℂ MC (LinearModuleEnd.monoidal ℂ
      (Doubled.module (GradedTwoVect.untwisted ℂ PUnit.{1}))) := by
  intro _ _ _ h
  have := isFusionTwoCategory_twoVect.simple_unit
  exact Doubled.not_isIdempotentComplete isFusionTwoCategory_twoVect.isLinear
    ⟨_, Simple.not_isZero (𝟙 (GradedTwoVect.untwisted ℂ PUnit.{1}).tensorUnit.unit)⟩
    (isIdempotentComplete_of_areMoritaEquivalent h)

end DoubledModule

section GradedDual

/-- A dual other than the 2-category itself: the 2-vector spaces graded by a group of two elements
are Morita equivalent to a linear monoidal 2-category that is not monoidally equivalent to them,
having nonzero 1-morphisms from the unit to every nonzero object. -/
theorem exists_areMoritaEquivalent_not_areMonoidallyEquivalent :
    ∃ (E : Type 1) (_ : Bicategory.{1, 1} E) (_ : ∀ a b : E, Preadditive (a ⟶ b))
      (_ : ∀ a b : E, Linear ℂ (a ⟶ b)) (ME : MonoidalBicategory E),
      AreMoritaEquivalent ℂ (GradedTwoVect.untwisted ℂ (Multiplicative (ZMod 2))) ME ∧
        ¬ AreMonoidallyEquivalent ℂ ME
          (GradedTwoVect.untwisted ℂ (Multiplicative (ZMod 2))) := by
  have hω := GradedTwoVect.isNormalizedCocycle_one ℂ (Multiplicative (ZMod 2))
  obtain ⟨E, _, _, _, _, ME, hM, -, hconn⟩ :=
    Reduction.exists_connected_areMoritaEquivalent
      (GradedTwoVect.isFusionTwoCategory (fun _ => 1) hω)
  refine ⟨E, inferInstance, inferInstance, inferInstance, ME, hM, fun h => ?_⟩
  have := (GradedTwoVect.monoidal_isLinear (fun _ => 1) hω).toLocallyLinear
  obtain ⟨X, hX, hX'⟩ := GradedTwoVect.exists_forall_isZero_hom
    (g := Multiplicative.ofAdd (1 : ZMod 2)) (by decide) (fun _ => (1 : ℂˣ)) hω
  obtain ⟨f, hf⟩ := exists_hom_of_areMonoidallyEquivalent h hconn X hX
  exact hf (hX' f)

/-- Example that is not connected: the 2-vector spaces graded by a group of two elements are Morita
equivalent to themselves and to every 2-category monoidally equivalent to them, through their
regular module, whose simple objects lie in two components. -/
theorem areMoritaEquivalent_gradedTwo [∀ a b : D, Linear ℂ (a ⟶ b)]
    (hD : AreMonoidallyEquivalent ℂ MD (GradedTwoVect.untwisted ℂ (Multiplicative (ZMod 2)))) :
    AreMoritaEquivalent ℂ (GradedTwoVect.untwisted ℂ (Multiplicative (ZMod 2))) MD := by
  have hω := GradedTwoVect.isNormalizedCocycle_one ℂ (Multiplicative (ZMod 2))
  have h := GradedTwoVect.isFusionTwoCategory (fun _ => (1 : ℂˣ)) hω
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular ℂ h.isLinear
  exact ⟨h, GradedTwoVect ℂ (Multiplicative (ZMod 2)), inferInstance, inferInstance,
    inferInstance, inferInstance, ModuleTwoCategory.regular _, this,
    h.isFiniteSemisimpleTwoCategory, isIndecomposable_regular ℂ h,
    FurtherTheory.areMonoidallyEquivalent_trans hD
      (FurtherNotions.areMonoidallyEquivalent_regularDual_of_two hω)⟩

end GradedDual

end Examples

end HigherFusion.MoritaEquivalenceSanity

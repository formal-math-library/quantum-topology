/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.RingTheory.FiniteLength

/-!
# Finite length from an affine cover

A subobject of a quasi-coherent `D_X`-module is determined by its sections over the members of an
affine open cover, so a module whose sections over the members of a finite affine cover have
finite length has finite length.

## Main results

* `ClassicalLanglands.hasFiniteLengthDModule_of_cover`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A quasi-coherent `D_X`-module without sections on the members of an affine cover is zero. -/
theorem isZero_of_subsingleton_dSections {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, Subsingleton (dSections M (U i))) : IsZero M := by
  let F := (forgetAction X).obj M
  have : F.IsQuasicoherent := hM
  have hzero (V : X.left.Opens) (s : Γ(F, V)) : s = 0 := by
    have hloc : ∀ x : V, ∃ W : X.left.Opens, ∃ hW : W ≤ V, x.1 ∈ W ∧ F.res hW s = 0 := by
      intro x
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (show x.1 ∈ (⊤ : X.left.Opens) from trivial))
      obtain ⟨g, hgV, hxg⟩ := (hU i).exists_basicOpen_le (V := V) ⟨x.1, x.2⟩ hi
      refine ⟨_, hgV, hxg, ?_⟩
      obtain ⟨j, t, ht⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen (hU i)).exists_lift g
        (F.res hgV s)
      have ht0 : t = 0 := @Subsingleton.elim _ (h i) _ _
      rw [ht0] at ht
      have hu : IsUnit (X.left.presheaf.map (homOfLE (X.left.basicOpen_le g)).op g) :=
        X.left.toRingedSpace.isUnit_res_basicOpen g
      exact (hu.pow j).smul_eq_zero.1 (ht.symm.trans (map_zero _))
    choose W hW hxW hsW using hloc
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, F.isSheaf⟩ W V (fun x => homOfLE (hW x))
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s 0 fun x => ?_
    exact (hsW x).trans (map_zero (F.presheaf.map (homOfLE (hW x)).op).hom).symm
  rw [IsZero.iff_id_eq_zero]
  ext V s
  exact (hzero V.unop s).trans (hzero V.unop _).symm

variable {M : DModule X}

private theorem exists_app_arrow_eq {P Q : Subobject M} (h : P ≤ Q) (U : X.left.Opens)
    (y : (P : DModule X).obj.val.obj (op U)) :
    ∃ z, Q.arrow.hom.val.app (op U) z = P.arrow.hom.val.app (op U) y :=
  ⟨(P.ofLE Q h).hom.val.app (op U) y,
    congrArg (fun f : (P : DModule X) ⟶ M => f.hom.val.app (op U) y) (Subobject.ofLE_arrow h)⟩

/-- A subobject is determined by the images of its sections over an affine cover. -/
private theorem eq_of_forall_exists {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) {P Q : Subobject M} (hPQ : P ≤ Q)
    (h : ∀ i (y : (Q : DModule X).obj.val.obj (op (U i))),
      ∃ z, P.arrow.hom.val.app (op (U i)) z = Q.arrow.hom.val.app (op (U i)) y) : P = Q := by
  let φ := P.ofLE Q hPQ
  have : Mono φ.hom := (isQuasicoherentDModule X).ι.map_mono φ
  have : Mono Q.arrow.hom := (isQuasicoherentDModule X).ι.map_mono Q.arrow
  have : Epi φ.hom := by
    refine Preadditive.epi_of_isZero_cokernel _ (isZero_of_subsingleton_dSections
      (isQuasicoherentDModule_cokernel φ.hom (P : DModule X).property (Q : DModule X).property)
      U hU hcov fun i => subsingleton_of_forall_eq 0 fun c => ?_)
    obtain ⟨y, rfl⟩ := app_surjective_of_epi (hU i) (cokernel.π φ.hom) (Q : DModule X).property
      (isQuasicoherentDModule_cokernel φ.hom (P : DModule X).property (Q : DModule X).property) c
    obtain ⟨z, hz⟩ := h i y
    have hy : φ.hom.val.app (op (U i)) z = y := app_injective_of_mono Q.arrow.hom (U i)
      ((congrArg (fun f : (P : DModule X) ⟶ M => f.hom.val.app (op (U i)) z)
        (Subobject.ofLE_arrow hPQ)).trans hz)
    rw [← hy]
    exact congrArg (fun f : (P : DModule X).obj ⟶ cokernel φ.hom => f.val.app (op (U i)) z)
      (cokernel.condition φ.hom)
  have : IsIso φ.hom := isIso_of_mono_of_epi _
  have : IsIso ((isQuasicoherentDModule X).ι.map φ) := ‹IsIso φ.hom›
  have : IsIso φ := isIso_of_reflects_iso φ (isQuasicoherentDModule X).ι
  exact Subobject.eq_of_comm (asIso φ) (Subobject.ofLE_arrow hPQ)

/-- The sections of a subobject, as a submodule of the sections. -/
def subobjectSections (P : Subobject M) (U : X.left.Opens) :
    Submodule (differentialOperatorsOn X U) (dSections M.obj U) :=
  LinearMap.range (dSectionsMap P.arrow.hom U)

theorem subobjectSections_mono (U : X.left.Opens) :
    Monotone fun P : Subobject M => subobjectSections P U := by
  intro P Q h
  rintro _ ⟨y, rfl⟩
  exact exists_app_arrow_eq h U y

/-- A subobject is determined by its sections over an affine cover. -/
theorem eq_of_subobjectSections_eq {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) {P Q : Subobject M} (hPQ : P ≤ Q)
    (h : ∀ i, subobjectSections Q (U i) ≤ subobjectSections P (U i)) : P = Q :=
  eq_of_forall_exists U hU hcov hPQ fun i y => h i ⟨y, rfl⟩

/-- Sections of subobjects on the members of an affine cover increase strictly. -/
theorem strictMono_subobjectSections {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) :
    StrictMono fun (P : Subobject M) i => subobjectSections P (U i) := by
  intro P Q h
  refine lt_of_le_not_ge (fun i => subobjectSections_mono (U i) h.le) fun hle => ?_
  exact h.ne (eq_of_subobjectSections_eq U hU hcov h.le hle)

/-- Modules over two names of one ring. The two names are compared as rings only. -/
private theorem isFiniteLength_of_ringCat_eq {D : Type u} [Ring D] {C : RingCat.{u}}
    (hC : RingCat.of D = C) {M : ModuleCat.{u} D} {N : ModuleCat.{u} C}
    (hN : M = Eq.rec (motive := fun (C : RingCat.{u}) _ => ModuleCat.{u} C → ModuleCat.{u} D)
      id hC N)
    (h : IsFiniteLength D M) : IsFiniteLength C N := by
  subst hC hN
  exact h

/-- An order is well-founded in both directions if its members are told apart by their images in
finitely many modules of finite length. -/
private theorem wellFounded_of_isFiniteLength {P ι : Type*} [PartialOrder P] [Finite ι]
    {C : ι → RingCat.{u}} {A : ∀ i, ModuleCat.{u} (C i)} (h : ∀ i, IsFiniteLength (C i) (A i))
    {B : P → ∀ i, ModuleCat.{u} (C i)} (g : ∀ p i, B p i ⟶ A i)
    (hle : ∀ p q, p ≤ q → ∀ i y, ∃ z, g q i z = g p i y)
    (heq : ∀ p q, p ≤ q → (∀ i y, ∃ z, g p i z = g q i y) → p = q) :
    WellFoundedGT P ∧ WellFoundedLT P := by
  have hf : StrictMono fun (p : P) i => LinearMap.range (g p i).hom := fun p q hpq => by
    refine lt_of_le_not_ge (fun i => ?_) fun hqp =>
      hpq.ne (heq p q hpq.le fun i y => hqp i ⟨y, rfl⟩)
    rintro _ ⟨y, rfl⟩
    exact hle p q hpq.le i y
  have hi i := isFiniteLength_iff_isNoetherian_isArtinian.1 (h i)
  have hn (i : ι) : WellFoundedGT (Submodule (C i) (A i)) :=
    haveI := (hi i).1
    inferInstance
  have ha (i : ι) : WellFoundedLT (Submodule (C i) (A i)) :=
    haveI := (hi i).2
    inferInstance
  have : WellFoundedGT (∀ i, Submodule (C i) (A i)) :=
    ⟨(inferInstance : WellFoundedLT (∀ i, (Submodule (C i) (A i))ᵒᵈ)).wf⟩
  have : WellFoundedLT (∀ i, Submodule (C i) (A i)) := Pi.wellFoundedLT
  exact ⟨hf.wellFoundedGT, hf.wellFoundedLT⟩

/-- A quasi-coherent `D_X`-module has finite length if its sections over the members of a finite
affine cover do. -/
theorem hasFiniteLengthDModule_of_cover {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : isQuasicoherentDModule X N) {ι : Type*} [Finite ι] (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, IsFiniteLength (differentialOperatorsOn X (U i)) (dSections N (U i))) :
    HasFiniteLengthDModule N := by
  have hf := wellFounded_of_isFiniteLength (P := Subobject (⟨N, hN⟩ : DModule X))
    (A := fun i => N.val.obj (op (U i)))
    (fun i => isFiniteLength_of_ringCat_eq (by rfl) (by rfl) (h i))
    (fun P i => P.arrow.hom.val.app (op (U i))) (fun _ _ hPQ i => exists_app_arrow_eq hPQ (U i))
    fun _ _ => eq_of_forall_exists U hU hcov
  exact ⟨hN, ⟨hf.1⟩, ⟨hf.2⟩⟩

end ClassicalLanglands

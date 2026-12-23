/-
Maps of modules with a generalised inverse, and the splitting of the cobar resolution of a comodule.
-/
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Splittings of sequences of modules

An exact sequence of modules splits when each of its maps `f` has a map `h` backwards with
`f ∘ h ∘ f = f`.  Every map over a semisimple ring, such as a field, has one, and so have the maps
of the cobar resolution `N → C ⊗ N → C ⊗ (C ⊗ N) → ⋯` of a comodule over any commutative ring.

## Main results

* `AdditionalLemmas.exists_comp_comp_eq`: the maps over a semisimple ring.
* `AdditionalLemmas.exists_comp_comp_eq_of_cobar`: the maps of the cobar resolution.
-/

open CategoryTheory Coalgebra
open scoped TensorProduct

universe u v w

noncomputable section

namespace AdditionalLemmas

/-- Every map `f` of modules over a semisimple ring has a map `h` backwards with
`f ∘ h ∘ f = f`. -/
theorem exists_comp_comp_eq {R : Type u} [CommRing R] [IsSemisimpleRing R] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    ∃ h : N →ₗ[R] M, f ∘ₗ h ∘ₗ f = f := by
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property f.rangeRestrict f.surjective_rangeRestrict
    LinearMap.id
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (LinearMap.range f).subtype
    (LinearMap.range f).injective_subtype LinearMap.id
  refine ⟨s ∘ₗ r, LinearMap.ext fun x => ?_⟩
  have h1 : r (f x) = f.rangeRestrict x := LinearMap.congr_fun hr (f.rangeRestrict x)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  simpa [h1] using h2

section Extended

variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]

variable (C) in
/-- The coaction of the comodule `C ⊗ X` that comes from the comultiplication of `C`. -/
def extCoact (X : Type w) [AddCommGroup X] [Module R X] : C ⊗[R] X →ₗ[R] C ⊗[R] (C ⊗[R] X) :=
  (TensorProduct.assoc R C C X).toLinearMap ∘ₗ (comul (R := R) (A := C)).rTensor X

variable (C) in
/-- The map `C ⊗ X → X` given by the counit of `C`. -/
def contr (X : Type w) [AddCommGroup X] [Module R X] : C ⊗[R] X →ₗ[R] X :=
  (TensorProduct.lid R X).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor X

/-- The coaction of `C ⊗ X` is natural in `X`. -/
theorem extCoact_comp_lTensor {X Y : Type w} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (f : X →ₗ[R] Y) :
    extCoact C Y ∘ₗ f.lTensor C = (f.lTensor C).lTensor C ∘ₗ extCoact C X := by
  refine TensorProduct.ext' fun c x => ?_
  simp only [extCoact, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe]
  induction comul (R := R) c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp_all [TensorProduct.add_tmul]
  | tmul a b => simp

/-- The coaction of `C ⊗ X` is coassociative. -/
theorem extCoact_comp_extCoact (X : Type w) [AddCommGroup X] [Module R X] :
    extCoact C (C ⊗[R] X) ∘ₗ extCoact C X = (extCoact C X).lTensor C ∘ₗ extCoact C X := by
  refine TensorProduct.ext' fun c x => ?_
  let Ψ : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] (C ⊗[R] (C ⊗[R] X)) :=
    (((TensorProduct.mk R C X).flip x).lTensor C).lTensor C
  have hL (t : C ⊗[R] C) : extCoact C (C ⊗[R] X) (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      Ψ (TensorProduct.assoc R C C C (comul.rTensor C t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [TensorProduct.add_tmul]
    | tmul a b =>
      simp only [extCoact, TensorProduct.assoc_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.rTensor_tmul, Ψ]
      induction comul (R := R) a using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [TensorProduct.add_tmul]
      | tmul a b => simp
  have hR (t : C ⊗[R] C) : (extCoact C X).lTensor C (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      Ψ (comul.lTensor C t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [TensorProduct.add_tmul]
    | tmul a b =>
      simp only [extCoact, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.rTensor_tmul, Ψ]
      congr 1
      induction comul (R := R) b using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [TensorProduct.add_tmul]
      | tmul a b => simp
  have h := congrArg Ψ (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := C)) c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  simp only [LinearMap.comp_apply]
  rw [show extCoact C X (c ⊗ₜ x) = TensorProduct.assoc R C C X (comul c ⊗ₜ x) from rfl,
    hL, hR, h]

/-- The counit undoes the coaction of `C ⊗ X`. -/
theorem contr_comp_extCoact (X : Type w) [AddCommGroup X] [Module R X] :
    contr C (C ⊗[R] X) ∘ₗ extCoact C X = LinearMap.id := by
  refine TensorProduct.ext' fun c x => ?_
  have key (t : C ⊗[R] C) : contr C (C ⊗[R] X) (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      TensorProduct.lid R C (counit.rTensor C t) ⊗ₜ x := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [TensorProduct.add_tmul]
    | tmul a b => simp [contr, TensorProduct.smul_tmul']
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [show extCoact C X (c ⊗ₜ x) = TensorProduct.assoc R C C X (comul c ⊗ₜ x) from rfl,
    key, Coalgebra.rTensor_counit_comul]
  simp

/-- The map given by the counit is natural. -/
theorem contr_comp_lTensor {X Y : Type w} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (f : X →ₗ[R] Y) : contr C Y ∘ₗ f.lTensor C = f ∘ₗ contr C X := by
  refine TensorProduct.ext' fun c x => ?_
  simp [contr]

/-- The counit of the second factor undoes the comultiplication. -/
theorem lTensor_contr_comp_extCoact (X : Type w) [AddCommGroup X] [Module R X] :
    (contr (R := R) C X).lTensor C ∘ₗ extCoact C X = LinearMap.id := by
  refine TensorProduct.ext' fun c x => ?_
  have key (t : C ⊗[R] C) : (contr (R := R) C X).lTensor C (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      TensorProduct.rid R C (counit.lTensor C t) ⊗ₜ x := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [TensorProduct.add_tmul]
    | tmul a b => simp [contr, TensorProduct.smul_tmul]
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [show extCoact C X (c ⊗ₜ x) = TensorProduct.assoc R C C X (comul c ⊗ₜ x) from rfl,
    key, Coalgebra.lTensor_counit_comul]
  simp

end Extended

section Cobar

variable {R : Type u} [CommRing R] {C : Type w} [AddCommGroup C] [Module R C] [Coalgebra R C]

variable (R C) in
/-- The module `C ⊗ (C ⊗ (⋯ ⊗ N))` with `s` factors `C`. -/
@[reducible] def cobarTens (N : Type w) [AddCommGroup N] [Module R N] (s : ℕ) : ModuleCat.{w} R :=
  Nat.rec (ModuleCat.of R N) (fun _ X => ModuleCat.of R (C ⊗[R] X)) s

variable {N : Type w} [AddCommGroup N] [Module R N] (Q : LeftComodule R C N)

variable {D : ∀ s, cobarTens R C N s →ₗ[R] cobarTens R C N (s + 1)} (h0 : D 0 = Q.coact)
  (hD : ∀ s, D (s + 1) = extCoact C (cobarTens R C N s) - (D s).lTensor C)

include h0 hD

/-- Maps given by the recursion of the cobar complex form a complex. -/
theorem cobar_comp_eq_zero (s : ℕ) : D (s + 1) ∘ₗ D s = 0 := by
  induction s with
  | zero =>
    rw [hD, h0, LinearMap.sub_comp, sub_eq_zero]
    exact Q.coassoc
  | succ s ih =>
    have h1 : (D (s + 1)).lTensor C ∘ₗ (D s).lTensor C = 0 := by
      rw [← LinearMap.lTensor_comp, ih, LinearMap.lTensor_zero]
    have h2 : (D (s + 1)).lTensor C =
        (extCoact C (cobarTens R C N s)).lTensor C - ((D s).lTensor C).lTensor C := by
      rw [hD, LinearMap.lTensor_sub]
    rw [hD (s + 1), LinearMap.sub_comp, hD s, LinearMap.comp_sub, LinearMap.comp_sub, ← hD s,
      h1, extCoact_comp_lTensor (D s), extCoact_comp_extCoact, h2, LinearMap.sub_comp]
    abel

/-- **The cobar resolution splits**: the differentials of the complex `C ⊗ N → C ⊗ (C ⊗ N) → ⋯`,
given by recursion, have maps backwards, which come from the counit. -/
theorem exists_comp_comp_eq_of_cobar (s : ℕ) :
    let X := CochainComplex.of (fun s => cobarTens R C N (s + 1))
      (fun s => ModuleCat.ofHom (D (s + 1)))
      (fun s => ModuleCat.hom_ext (cobar_comp_eq_zero Q h0 hD (s + 1)))
    ∃ h : X.X (s + 1) →ₗ[R] X.X s,
      (X.d s (s + 1)).hom ∘ₗ h ∘ₗ (X.d s (s + 1)).hom = (X.d s (s + 1)).hom := by
  intro X
  have hd : (X.d s (s + 1)).hom = D (s + 1) :=
    congrArg ModuleCat.Hom.hom (CochainComplex.of_d (fun s => cobarTens R C N (s + 1))
      (fun s => ModuleCat.ofHom (D (s + 1))) s)
  have h2 : contr C (cobarTens R C N (s + 1)) ∘ₗ D (s + 1) =
      LinearMap.id - D s ∘ₗ contr C (cobarTens R C N s) := by
    rw [hD, LinearMap.comp_sub, contr_comp_lTensor, contr_comp_extCoact]
  refine ⟨contr C (cobarTens R C N (s + 1)), ?_⟩
  rw [hd]
  refine (congrArg (D (s + 1) ∘ₗ ·) h2).trans ?_
  rw [LinearMap.comp_sub, LinearMap.comp_id, ← LinearMap.comp_assoc,
    cobar_comp_eq_zero Q h0 hD s, LinearMap.zero_comp, sub_zero]

end Cobar

end AdditionalLemmas

end

/-
The projectives of the weights of `T^λ` and the projective modules over one content.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.WordProjective
import Canon.Bridge.Proofs.Stendhal.GeneralLift
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Projective modules over one content

A module over all contents with a weight is projective among those of this weight when maps
into targets of surjections of such modules lift. When the roots are independent this is
projectivity over the algebra of the content of the weight.

## Main statements

* `Canon.Stendhal.Components.isProjectiveOfWeight_iff`: the lifting property.
* `Canon.Stendhal.Components.isProjectiveOfWeight_restrictScalars`: projective modules have it.
* `Canon.Stendhal.Components.finite_and_projective_of_isProjectiveOfWeight`: it gives
  finitely generated projective modules.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody (act Letter)
open KacMoody.ActionBridge (IsProjectiveOfWeight)
open PresentedBicategory (wordObj wordAct)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {Λ : X} {M N N' : ModuleCat.{max u v} (Components P lam)} {x : X}

/-- An image of a module of a weight has that weight. -/
lemma inWeight_of_surjective (hN : InWeight P lam α Λ N x) (p : N ⟶ N')
    (hp : Function.Surjective p) : InWeight P lam α Λ N' x := by
  rcases hN with h | ⟨y, hy, h⟩
  · exact Or.inl hp.subsingleton
  · refine Or.inr ⟨y, hy, fun m => ?_⟩
    obtain ⟨n, rfl⟩ := hp m
    exact (map_smul p.hom _ n).symm.trans (congrArg p.hom (h n))

/-- The epimorphisms of modules of a weight are surjective. -/
theorem surjective_of_epi
    {A B : (KacMoody.ActionBridge.weightProperty (InWeight P lam α Λ) x).FullSubcategory}
    (p : A ⟶ B) [Epi p] : Function.Surjective p.hom := by
  let q := ModuleCat.ofHom (LinearMap.range p.hom.hom).mkQ
  let Z : (KacMoody.ActionBridge.weightProperty (InWeight P lam α Λ) x).FullSubcategory :=
    ⟨_, inWeight_of_surjective B.property q (Submodule.mkQ_surjective _)⟩
  have h : (ObjectProperty.homMk q : B ⟶ Z) = ObjectProperty.homMk 0 := by
    rw [← cancel_epi p]
    refine ObjectProperty.hom_ext _ ?_
    show p.hom ≫ q = p.hom ≫ 0
    rw [Limits.comp_zero]
    exact ModuleCat.hom_ext (LinearMap.ext fun a =>
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ a))
  intro b
  have hb : q.hom b = 0 := by
    rw [show q = 0 from congrArg (fun f => f.hom) h]
    rfl
  exact LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero _).1 hb)

/-- Projectivity among the modules of a weight is lifting along surjections of such modules. -/
theorem isProjectiveOfWeight_iff (hM : InWeight P lam α Λ M x) :
    IsProjectiveOfWeight (InWeight P lam α Λ) M x ↔
      ∀ ⦃N N' : ModuleCat.{max u v} (Components P lam)⦄, InWeight P lam α Λ N x →
        InWeight P lam α Λ N' x → ∀ p : N ⟶ N', Function.Surjective p → ∀ g : M ⟶ N',
          ∃ g' : M ⟶ N, g' ≫ p = g := by
  refine ⟨fun ⟨_, hP⟩ N N' hN hN' p hp g => ?_, fun H => ⟨hM, ⟨fun {E B} g p _ => ?_⟩⟩⟩
  · let A : (KacMoody.ActionBridge.weightProperty (InWeight P lam α Λ) x).FullSubcategory :=
      ⟨N, hN⟩
    let B : (KacMoody.ActionBridge.weightProperty (InWeight P lam α Λ) x).FullSubcategory :=
      ⟨N', hN'⟩
    have : Epi p := (ModuleCat.epi_iff_surjective p).2 hp
    have : Epi (ObjectProperty.homMk p : A ⟶ B) :=
      (ObjectProperty.ι _).epi_of_epi_map this
    obtain ⟨g', hg⟩ := hP.factors (ObjectProperty.homMk g) (ObjectProperty.homMk p : A ⟶ B)
    exact ⟨g'.hom, congrArg (fun f => f.hom) hg⟩
  · obtain ⟨g', hg⟩ := H E.property B.property p.hom (surjective_of_epi p) g.hom
    exact ⟨ObjectProperty.homMk g', ObjectProperty.hom_ext _ hg⟩

variable {h : I → X →+ ℤ}

variable {ν : I →₀ ℕ} (hroot : LinearIndependent ℤ α)
  (hx : generalWeight α Λ (contentBlock ν) = x)
include hroot hx

/-- Only the component of the content acts on a module of its weight. -/
lemma single_smul_of_inWeight (hN : InWeight P lam α Λ N x) (b : Components P lam) (n : N) :
    (Pi.single ν (b ν) : Components P lam) • n = b • n := by
  rcases hN with h | ⟨y, hy, h⟩
  · exact Subsingleton.elim _ _
  obtain rfl := generalWeight_injective (Λ := Λ) hroot (hy.trans hx.symm)
  rw [← blockIdem_contentBlock, mul_smul, h]

/-- A projective module over a content is projective among the modules of its weight. -/
theorem isProjectiveOfWeight_restrictScalars
    (M₀ : ModuleCat.{max u v} (TensorProductAlgebra P lam ν))
    [Module.Projective (TensorProductAlgebra P lam ν) M₀] :
    IsProjectiveOfWeight (InWeight P lam α Λ)
      ((ModuleCat.restrictScalars
        (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj M₀) x := by
  have hM : InWeight P lam α Λ ((ModuleCat.restrictScalars
      (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj M₀) x :=
    inWeight_restrictScalars hx M₀
  refine (isProjectiveOfWeight_iff hM).2 fun N N' hN hN' p hp g => ?_
  let inc : M₀ → ((ModuleCat.restrictScalars
      (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj M₀ :) := fun m => m
  let mod : ∀ {L : ModuleCat.{max u v} (Components P lam)}, InWeight P lam α Λ L x →
      Module (TensorProductAlgebra P lam ν) L := fun {L} hL =>
    { smul := fun a m => (Pi.single ν a : Components P lam) • m
      one_smul := fun m => (single_smul_of_inWeight hroot hx hL 1 m).trans (one_smul _ m)
      mul_smul := fun a a' m => by
        show (Pi.single ν (a * a') : Components P lam) • m =
          (Pi.single ν a : Components P lam) • (Pi.single ν a' : Components P lam) • m
        rw [Pi.single_mul, mul_smul]
      smul_zero := fun a => smul_zero (Pi.single ν a : Components P lam)
      smul_add := fun a m m' => smul_add (Pi.single ν a : Components P lam) m m'
      add_smul := fun a a' m => by
        show (Pi.single ν (a + a') : Components P lam) • m = _
        rw [Pi.single_add, add_smul]
        rfl
      zero_smul := fun m => by
        show (Pi.single ν (0 : TensorProductAlgebra P lam ν) : Components P lam) • m = 0
        rw [Pi.single_zero, zero_smul] }
  let := mod hN
  let := mod hN'
  let p' : N →ₗ[TensorProductAlgebra P lam ν] N' :=
    { toFun := p, map_add' := map_add p.hom,
      map_smul' := fun a n => map_smul p.hom (Pi.single ν a : Components P lam) n }
  let g₀ : M₀ →ₗ[TensorProductAlgebra P lam ν] N' :=
    { toFun := fun m => g.hom m, map_add' := map_add g.hom,
      map_smul' := fun a m => (congrArg (fun c => g.hom (inc (c • m)))
        (Pi.single_eq_same ν a).symm).trans
          (map_smul g.hom (Pi.single ν a : Components P lam) (inc m)) }
  obtain ⟨f, hf⟩ := Module.projective_lifting_property p' g₀ hp
  refine ⟨ModuleCat.ofHom
    (X := ((ModuleCat.restrictScalars
      (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj M₀ :))
    { toFun := fun m => f m
      map_add' := fun m m' => map_add f m m'
      map_smul' := fun b m =>
        (map_smul f (b ν) m).trans (single_smul_of_inWeight hroot hx hN b (f m)) }, ?_⟩
  exact ModuleCat.hom_ext (LinearMap.ext fun m => LinearMap.congr_fun hf m)

omit hroot hx in
/-- The left ideal of an idempotent is projective. -/
lemma projective_span_singleton {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e) :
    Module.Projective A ↥(Submodule.span A {e}) :=
  Module.Projective.of_split (Submodule.span A {e}).subtype
    ((LinearMap.toSpanSingleton A A e).codRestrict _ fun a =>
      Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e))
    (LinearMap.ext fun ⟨m, hm⟩ => Subtype.ext (by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
      show (a • e) • e = a • e
      rw [smul_assoc, smul_eq_mul e e, he]))

/-- A finite dimensional projective of a weight is a finitely generated projective module over
the content, for any module structure that is the action of the component. -/
theorem finite_and_projective_of_isProjectiveOfWeight [Module.Finite k M]
    [Module (TensorProductAlgebra P lam ν) M]
    (hsmul : ∀ (a : TensorProductAlgebra P lam ν) (m : M),
      a • m = (Pi.single ν a : Components P lam) • m)
    (hM : IsProjectiveOfWeight (InWeight P lam α Λ) M x) :
    Module.Finite (TensorProductAlgebra P lam ν) M ∧
      Module.Projective (TensorProductAlgebra P lam ν) M := by
  have : IsScalarTower k (TensorProductAlgebra P lam ν) M :=
    ⟨fun c a m => by rw [hsmul, hsmul, Pi.single_smul, smul_assoc]⟩
  refine ⟨Module.Finite.of_restrictScalars_finite k _ M, ?_⟩
  obtain ⟨hx', hP⟩ := hM
  let F : ModuleCat.{max u v} (Components P lam) :=
    (ModuleCat.restrictScalars (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν) (M →₀ TensorProductAlgebra P lam ν))
  have hF : InWeight P lam α Λ F x :=
    inWeight_restrictScalars hx _
  let p₀ := Finsupp.linearCombination (TensorProductAlgebra P lam ν) (id : M → M)
  let p : F ⟶ M := ModuleCat.ofHom (X := F)
    { toFun := fun m => p₀ m
      map_add' := fun m m' => map_add p₀ m m'
      map_smul' := fun b m => ((map_smul p₀ (b ν) m).trans (hsmul _ _)).trans
        (single_smul_of_inWeight hroot hx hx' b _) }
  have hp : Function.Surjective p := fun m =>
    ⟨(Finsupp.single m 1 : M →₀ TensorProductAlgebra P lam ν),
      show p₀ (Finsupp.single m 1) = m from
      (Finsupp.linearCombination_single _ _ _).trans (one_smul _ m)⟩
  obtain ⟨s, hs⟩ := (isProjectiveOfWeight_iff hx').1 ⟨hx', hP⟩ hF hx' p hp (𝟙 M)
  refine Module.Projective.of_split (M := M →₀ TensorProductAlgebra P lam ν)
    { toFun := fun m => (s.hom m : M →₀ TensorProductAlgebra P lam ν)
      map_add' := map_add s.hom
      map_smul' := fun a m => ?_ } p₀ (LinearMap.ext fun m => ?_)
  · rw [hsmul]
    exact (map_smul s.hom (Pi.single ν a : Components P lam) m).trans
      (congrArg (· • (show M →₀ TensorProductAlgebra P lam ν from s.hom m))
        (Pi.single_eq_same ν a))
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) m

end Canon.Stendhal.Components

end

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Derivation.Basic

/-!
# Morphisms from a square-zero thickening into a chart are derivations

Let `j : Spec B ⟶ Y` be an open immersion of `k`-schemes, `A` an algebra over `B` and `M` an
`A`-module. A `k`-morphism from `Spec (A ⊕ M)` to `Y` restricting on `Spec A` to the composite
`Spec A ⟶ Spec B ⟶ Y` is the same as a `k`-derivation of `B` with values in `M`, naturally in `M`.

## Main results

* `AlgebraicGeometry.sqZeroLiftEquiv`: the bijection.
* `AlgebraicGeometry.sqZeroLiftEquiv_map`: its naturality in the module.
-/

noncomputable section

open CategoryTheory Opposite TrivSqZeroExt

universe u

namespace AlgebraicGeometry

variable (k A M : Type u) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module k M] [IsScalarTower k A M]

/-- The spectrum of the square-zero extension `A ⊕ M`, as a scheme over `k`. -/
abbrev sqZeroSpec : Over (Spec (CommRingCat.of k)) :=
  (algSpec (.of k)).obj (op (CommAlgCat.of k (TrivSqZeroExt A M)))

/-- The closed immersion `Spec A ⟶ Spec (A ⊕ M)`. -/
abbrev sqZeroIncl : (algSpec (.of k)).obj (op (CommAlgCat.of k A)) ⟶ sqZeroSpec k A M :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (fstHom k A M)).op

/-- The retraction `Spec (A ⊕ M) ⟶ Spec A`. -/
abbrev sqZeroProj : sqZeroSpec k A M ⟶ (algSpec (.of k)).obj (op (CommAlgCat.of k A)) :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (inlAlgHom k A M)).op

/-- The retraction is one. -/
@[reassoc (attr := simp)]
theorem sqZeroIncl_proj : sqZeroIncl k A M ≫ sqZeroProj k A M = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
  exact (algSpec (.of k)).map_id _

variable {k A M}

section Map

variable {N : Type u} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
  [Module k N] [IsScalarTower k A N]

/-- The morphism of thickenings induced by a linear map of modules. -/
abbrev sqZeroMap (f : M →ₗ[A] N) : sqZeroSpec k A N ⟶ sqZeroSpec k A M :=
  (algSpec (.of k)).map (CommAlgCat.ofHom ((TrivSqZeroExt.map f).restrictScalars k)).op

/-- The inclusions of `Spec A` are compatible with maps of thickenings. -/
@[reassoc (attr := simp)]
theorem sqZeroIncl_map (f : M →ₗ[A] N) : sqZeroIncl k A N ≫ sqZeroMap f = sqZeroIncl k A M := by
  rw [← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
  congr 3
  exact AlgHom.ext fun x => TrivSqZeroExt.fst_map f x

/-- The retractions to `Spec A` are compatible with maps of thickenings. -/
@[reassoc (attr := simp)]
theorem sqZeroMap_proj (f : M →ₗ[A] N) : sqZeroMap f ≫ sqZeroProj k A M = sqZeroProj k A N := by
  rw [← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
  congr 3
  exact AlgHom.ext fun x => TrivSqZeroExt.map_inl f x

end Map

/-- `Spec A ⟶ Spec (A ⊕ M)` is surjective on points. -/
theorem sqZeroIncl_surjective : Function.Surjective (sqZeroIncl k A M).left := by
  suffices h : ∀ p : PrimeSpectrum (TrivSqZeroExt A M),
      p ∈ Set.range (PrimeSpectrum.comap (fstHom k A M).toRingHom) from h
  intro p
  rw [range_comap_of_surjective _ _ fun a => ⟨inl a, fst_inl M a⟩]
  intro x hx
  have h : x.fst = 0 := hx
  have h2 : x * x = 0 := TrivSqZeroExt.ext (by simp [h]) (by simp [h])
  exact (p.isPrime.mem_or_mem (h2 ▸ p.asIdeal.zero_mem)).elim id id

variable (B : Type u) [CommRing B] [Algebra k B] [Algebra B A] [IsScalarTower k B A] [Module B M]
  [IsScalarTower B A M] {Y : Over (Spec (CommRingCat.of k))}
  (j : (algSpec (.of k)).obj (op (CommAlgCat.of k B)) ⟶ Y)

variable (A) in
/-- The `A`-point of a chart. -/
abbrev chartPoint : (algSpec (.of k)).obj (op (CommAlgCat.of k A)) ⟶ Y :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B A)).op ≫ j

variable {B}

/-- The algebra map `b ↦ φ b + d b` of a derivation. -/
def derivationLift (d : Derivation k B M) : B →ₐ[k] TrivSqZeroExt A M where
  toFun b := inl (algebraMap B A b) + inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' b c := TrivSqZeroExt.ext (by simp) (by simp [add_comm])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' b c := TrivSqZeroExt.ext (by simp) (by simp)
  commutes' r := TrivSqZeroExt.ext
    (by simp [algebraMap_eq_inl', ← IsScalarTower.algebraMap_apply])
    (by simp [algebraMap_eq_inl'])

/-- The derivation of a lift of the point of a chart. -/
def derivationOfLift (ψ : B →ₐ[k] TrivSqZeroExt A M) (h : ∀ b, (ψ b).fst = algebraMap B A b) :
    Derivation k B M where
  toFun b := (ψ b).snd
  map_add' b c := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' b c := by simp [h, add_comm]

variable [IsOpenImmersion j.left]

omit [Module B M] [IsScalarTower B A M] in
/-- Every lift of the point of a chart factors through the chart. -/
theorem exists_sqZeroLift_eq (q : sqZeroSpec k A M ⟶ Y)
    (hq : sqZeroIncl k A M ≫ q = chartPoint A B j) :
    ∃ ψ : B →ₐ[k] TrivSqZeroExt A M,
      (∀ b, (ψ b).fst = algebraMap B A b) ∧
        (algSpec (.of k)).map (CommAlgCat.ofHom ψ).op ≫ j = q := by
  have hrange : Set.range q.left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := sqZeroIncl_surjective x
    refine ⟨((algSpec (.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B A)).op).left a, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left, hq]
  let l : sqZeroSpec k A M ⟶ (algSpec (.of k)).obj (op (CommAlgCat.of k B)) :=
    Over.homMk (IsOpenImmersion.lift j.left q.left hrange) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w q])
  obtain ⟨ψ, hψ⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_bijective _ _ |>.2 l
  have hl : l ≫ j = q := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hrange)
  refine ⟨ψ.unop.hom, fun b => ?_, by rw [← hl, ← hψ]; rfl⟩
  have e : (algSpec (.of k)).map (ψ.unop ≫ CommAlgCat.ofHom (fstHom k A M)).op =
      (algSpec (.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B A)).op := by
    refine Over.OverMorphism.ext ((cancel_mono j.left).1 ?_)
    rw [← Over.comp_left, ← Over.comp_left, op_comp, Quiver.Hom.op_unop, Functor.map_comp,
      Category.assoc, hψ, hl, hq]
  have e' := congrArg (fun g => g.unop.hom b) (algSpec.fullyFaithful.map_injective e)
  exact e'

variable (A M) in
/-- The lifts of the point of a chart to a square-zero thickening. -/
abbrev SqZeroLift {X : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (.of k)).obj (op (CommAlgCat.of k A)) ⟶ X) : Type u :=
  {q : sqZeroSpec k A M ⟶ X // sqZeroIncl k A M ≫ q = p}

/-- Derivations into `M` are the lifts of the point of a chart to `Spec (A ⊕ M)`. -/
def sqZeroLiftEquiv : Derivation k B M ≃ SqZeroLift A M (chartPoint A B j) :=
  Equiv.ofBijective
    (fun d => ⟨(algSpec (.of k)).map (CommAlgCat.ofHom (derivationLift d)).op ≫ j, by
      rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
      congr 4
      exact AlgHom.ext fun b => by simp [derivationLift]⟩)
    ⟨fun d e h => by
      have h' : (algSpec (.of k)).map (CommAlgCat.ofHom (derivationLift (A := A) d)).op =
          (algSpec (.of k)).map (CommAlgCat.ofHom (derivationLift (A := A) e)).op :=
        Over.OverMorphism.ext ((cancel_mono j.left).1
          (congrArg CommaMorphism.left (congrArg Subtype.val h)))
      refine Derivation.ext fun b => ?_
      have h'' := congrArg (fun g => (g.unop.hom b).snd) (algSpec.fullyFaithful.map_injective h')
      simpa [derivationLift] using h'',
    fun q => by
      obtain ⟨ψ, hψ, hq⟩ := exists_sqZeroLift_eq j q.1 q.2
      refine ⟨derivationOfLift ψ hψ, Subtype.ext ?_⟩
      convert hq using 5
      exact AlgHom.ext fun b => TrivSqZeroExt.ext (by simp [derivationLift, hψ])
        (by simp [derivationLift, derivationOfLift])⟩

/-- The lift attached to a derivation. -/
theorem sqZeroLiftEquiv_apply (d : Derivation k B M) :
    (sqZeroLiftEquiv (A := A) j d).1 =
      (algSpec (.of k)).map (CommAlgCat.ofHom (derivationLift d)).op ≫ j :=
  rfl

/-- Derivations and lifts correspond naturally in the module. -/
theorem sqZeroLiftEquiv_map {N : Type u} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N]
    [IsCentralScalar A N] [Module k N] [IsScalarTower k A N] [Module B N] [IsScalarTower B A N]
    [IsScalarTower k B M] [IsScalarTower k B N] (f : M →ₗ[A] N) (d : Derivation k B M) :
    (sqZeroLiftEquiv (A := A) j ((f.restrictScalars B).compDer d)).1 =
      sqZeroMap f ≫ (sqZeroLiftEquiv (A := A) j d).1 := by
  rw [sqZeroLiftEquiv_apply, sqZeroLiftEquiv_apply, ← Category.assoc, ← Functor.map_comp,
    ← op_comp, ← CommAlgCat.ofHom_comp]
  congr 4
  exact AlgHom.ext fun b => by simp [derivationLift]

end AlgebraicGeometry

end

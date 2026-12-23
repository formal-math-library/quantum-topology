import Canon.AlgebraicGeometry.Variety.Descent
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u v

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Model

variable {k k₀ : Type u} [Field k] [Field k₀] [Algebra k₀ k]

/-- `Spec k₀` is a model of `Spec k` over `k₀`: `Spec k₀ ×_{k₀} k ≅ Spec k`. -/
theorem nonempty_spec : Nonempty (Scheme.Model k₀ (𝟙 (Spec (.of k)))) :=
  ⟨⟨Spec (.of k₀), 𝟙 _, Over.isoMk (asIso (pullback.snd (𝟙 _) _)) (by simp)⟩⟩

/-- A model of a nonempty scheme is nonempty; in particular the empty scheme is not a model of
`Spec k`. -/
theorem nonempty_X₀ {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (M : Scheme.Model k₀ f) [Nonempty X] :
    Nonempty M.X₀ :=
  ⟨(M.iso.inv.left ≫ pullback.fst M.f₀ _).base (Classical.arbitrary X)⟩

end AlgebraicGeometry.Scheme.Model

namespace ContinuousCrossedHom

section Abelian

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A] [MulDistribMulAction Γ A]

/-- For commutative `A`, a locally constant map is a crossed homomorphism exactly when it is a
multiplicative 1-cocycle in Mathlib's (abelian) sense. -/
theorem exists_toFun_eq_iff_isMulCocycle₁ (f : Γ → A) (hf : IsLocallyConstant f) :
    (∃ a : ContinuousCrossedHom Γ A, a.toFun = f) ↔ groupCohomology.IsMulCocycle₁ f := by
  constructor
  · rintro ⟨a, rfl⟩ σ τ
    rw [a.map_mul', mul_comm]
  · intro h
    exact ⟨⟨f, fun σ τ => by rw [h, mul_comm], hf⟩, rfl⟩

/-- For commutative `A`, two cocycles are cohomologous exactly when their quotient is a
1-coboundary in Mathlib's (abelian) sense. -/
theorem cohomologous_iff_isMulCoboundary₁ (a b : ContinuousCrossedHom Γ A) :
    a.Cohomologous b ↔ groupCohomology.IsMulCoboundary₁ (fun σ => b.toFun σ / a.toFun σ) := by
  refine exists_congr fun α => forall_congr' fun σ => ?_
  rw [eq_comm (a := σ • α / α), div_eq_iff_eq_mul, div_eq_mul_inv]
  have : σ • α * α⁻¹ * a.toFun σ = α⁻¹ * a.toFun σ * σ • α := by ac_rfl
  rw [this]

end Abelian

end ContinuousCrossedHom

namespace NonAbelianH1

variable {Γ : Type u} {A : Type v} [Group Γ] [TopologicalSpace Γ] [Group A]
  [MulDistribMulAction Γ A]

/-- `H¹(1, A)` is a single point, for every (possibly non-abelian) group `A`. -/
theorem subsingleton_of_subsingleton_left [Subsingleton Γ] : Subsingleton (NonAbelianH1 Γ A) := by
  have key : ∀ (c : ContinuousCrossedHom Γ A) (σ : Γ), c.toFun σ = 1 := fun c σ => by
    obtain rfl := Subsingleton.elim σ 1
    simpa using c.map_mul' 1 1
  refine ⟨fun x y => Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_⟩
  exact (show a.Cohomologous b from ⟨1, fun σ => by rw [key a, key b]; simp⟩)

/-- `H¹(Γ, 1)` is a single point. -/
theorem subsingleton_of_subsingleton_right [Subsingleton A] : Subsingleton (NonAbelianH1 Γ A) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (show a.Cohomologous b from ⟨1, fun _ => Subsingleton.elim _ _⟩)⟩

/-- The discrete cyclic group of order two. -/
def C2 : Type := Multiplicative (ZMod 2)

instance : Group C2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))
instance : DecidableEq C2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
instance : Fintype C2 := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))
instance : TopologicalSpace C2 := ⊥
instance : DiscreteTopology C2 := ⟨rfl⟩

/-- `C2` acting trivially on `ℤˣ = {±1}`. -/
instance : MulDistribMulAction C2 ℤˣ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- The sign character `C2 → ℤˣ`, a crossed homomorphism for the trivial action. -/
def sign : ContinuousCrossedHom C2 ℤˣ :=
  ⟨fun g => if Multiplicative.toAdd (g : Multiplicative (ZMod 2)) = 0 then 1 else -1,
    by decide, IsLocallyConstant.of_discrete _⟩

/-- `H¹(C₂, {±1}) = Hom(C₂, {±1})` for the trivial action has a class besides the trivial one:
the sign character is not cohomologous to `1`. -/
theorem nontrivial_C2_units : Nontrivial (NonAbelianH1 C2 ℤˣ) := by
  refine ⟨⟨1, Quotient.mk _ sign, fun h => ?_⟩⟩
  obtain ⟨α, hα⟩ : (1 : ContinuousCrossedHom C2 ℤˣ).Cohomologous sign := Quotient.exact h
  have h1 : sign.toFun (Multiplicative.ofAdd 1) = α⁻¹ * 1 * α := hα _
  rw [mul_one, inv_mul_cancel] at h1
  exact absurd h1 (by decide)

end NonAbelianH1

namespace CategoryTheory.Functor

variable (k : Type u) [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{v})

/-- If `G(kˢ)` is trivial then `H¹(k, G)` is a point. -/
theorem galoisH1_subsingleton [Subsingleton (G.obj (.of k (SeparableClosure k)))] :
    Subsingleton (G.galoisH1 k) :=
  NonAbelianH1.subsingleton_of_subsingleton_right

end CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme.Model

open Polynomial TensorProduct

section Witness

variable {k₀ k A B : Type u} [Field k₀] [Field k] [Algebra k₀ k] [CommRing A] [Algebra k₀ A]
  [CommRing B] [Algebra k B]

/-- Milne's model: if `B ≅ k ⊗_{k₀} A` as `k`-algebras, then `Spec A` (over `k₀`) is a model of
`Spec B` (over `k`) over `k₀`, via `Spec A ×_{k₀} k ≅ Spec (A ⊗_{k₀} k) ≅ Spec B`.

Catalogue: nt-def-model-of-a-variety. -/
noncomputable def ofAlgEquiv_prep (e : B ≃ₐ[k] k ⊗[k₀] A) :
    Scheme.Model k₀ (Spec.map (CommRingCat.ofHom (algebraMap k B))) where
  X₀ := Spec (.of A)
  f₀ := Spec.map (CommRingCat.ofHom (algebraMap k₀ A))
  iso := Over.isoMk (pullbackSpecIso k₀ A k ≪≫ Scheme.Spec.mapIso
      (e.toRingEquiv.trans (Algebra.TensorProduct.comm k₀ k A).toRingEquiv).toCommRingCatIso.op)
    (by
      dsimp
      rw [Category.assoc, ← Spec.map_comp, ← pullbackSpecIso_hom_snd]
      congr 2
      ext c
      simp [Algebra.TensorProduct.comm_tmul])

end Witness

/-- The affine line `𝔸¹_ℝ = Spec ℝ[X]` is a model over `ℝ` of the affine line
`𝔸¹_ℂ = Spec ℂ[X]`, via `ℂ[X] ≅ ℂ ⊗_ℝ ℝ[X]`, in the sense of the definition of a model in
Milne, Modular functions and modular forms, p. 92 (pdf p. 92).
Here `k₀ = ℝ`, `k = ℂ`, `A = ℝ[X]`. This example is not taken from the source.
The ideal `a₀` is `0`, and no two models are compared here.

Catalogue: nt-def-model-of-a-variety. -/
noncomputable def affineLineReal_prepWitness :
    Scheme.Model ℝ (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) :=
  ofAlgEquiv_prep (polyEquivTensor' ℝ ℂ)

/-- Identification (a projection of the constructor): the underlying scheme of the witness model
is `Spec ℝ[X]`. -/
theorem affineLineReal_prepWitness_X₀ :
    affineLineReal_prepWitness.X₀ = Spec (.of ℝ[X]) := rfl

section Over

variable {k k₀ : Type u} [Field k] [Field k₀] [Algebra k₀ k]

/-- The identification `X₀ ×_{k₀} k ≅ X` of a model is an isomorphism of `k`-schemes: composed
with the structure morphism `f : X ⟶ Spec k` it is the base change of `f₀`. Catches a model
whose identification is only an isomorphism of schemes, forgetting the `k`-structure. Holds of
every model (the triangle of a morphism of `Over`).

Catalogue: nt-def-model-of-a-variety. -/
theorem iso_hom_left_comp {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (M : Scheme.Model k₀ f) :
    M.iso.hom.left ≫ f = pullback.snd M.f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))) :=
  Over.w M.iso.hom

end Over

/-- Identification of the descent map of the witness model: `𝔸¹_ℂ ≅ 𝔸¹_ℝ ×_ℝ ℂ → 𝔸¹_ℝ` is
`Spec` of the inclusion `ℝ[X] → ℂ[X]`. -/
theorem affineLineReal_prepWitness_descend :
    affineLineReal_prepWitness.iso.inv.left ≫
        pullback.fst affineLineReal_prepWitness.f₀
          (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) =
      Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap ℝ ℂ))) := by
  simp only [affineLineReal_prepWitness, ofAlgEquiv_prep, Over.isoMk_inv_left, Iso.trans_inv,
    Category.assoc, pullbackSpecIso_inv_fst]
  rw [Functor.mapIso_inv, Scheme.Spec_map, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
  change (polyEquivTensor ℝ ℂ).symm ((Algebra.TensorProduct.comm ℝ ℂ ℝ[X]).symm
    (p ⊗ₜ[ℝ] (1 : ℂ))) = p.map (algebraMap ℝ ℂ)
  rw [Algebra.TensorProduct.comm_symm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]

/-- The closed point `(X - z)` of the affine line `𝔸¹_ℂ = Spec ℂ[X]`, for `z ∈ ℂ`. -/
noncomputable def affineLineComplexPoint (z : ℂ) : Spec (CommRingCat.of ℂ[X]) :=
  (⟨Ideal.span {X - C z}, (Ideal.span_singleton_prime (X_sub_C_ne_zero z)).mpr
    (prime_X_sub_C z)⟩ : PrimeSpectrum ℂ[X])

/-- Distinct complex numbers give distinct points `(X - z)` of `𝔸¹_ℂ`. -/
theorem affineLineComplexPoint_injective : Function.Injective affineLineComplexPoint := by
  intro z w h
  have hz : X - C z ∈ Ideal.span {X - C w} := by
    have h' := congrArg PrimeSpectrum.asIdeal h
    change Ideal.span {X - C z} = Ideal.span {X - C w} at h'
    exact h' ▸ Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot, eval_sub, eval_X, eval_C,
    sub_eq_zero] at hz
  exact hz.symm

/-- One orbit of Milne's correspondence (not the bijection), for the model
`affineLineReal_prepWitness`: the points `(X - i)` and `(X + i)` of `𝔸¹_ℂ`, exchanged by complex
conjugation, lie over one point of `𝔸¹_ℝ` (this point is `(X² + 1)`, which is not stated here).

Original citation: Milne, Modular Functions and Modular Forms, p. 93.
See more: Poonen, Lectures on rational points on curves, Remark 2.2.2, on the correspondence between
points of the model and orbits of points over the larger field. -/
theorem affineLineReal_prepWitness_descend_I :
    (affineLineReal_prepWitness.iso.inv.left ≫
        pullback.fst affineLineReal_prepWitness.f₀
          (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))))
        (affineLineComplexPoint Complex.I) =
      (affineLineReal_prepWitness.iso.inv.left ≫
        pullback.fst affineLineReal_prepWitness.f₀
          (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))))
        (affineLineComplexPoint (-Complex.I)) := by
  rw [affineLineReal_prepWitness_descend]
  refine PrimeSpectrum.ext (Ideal.ext fun p => ?_)
  change p.map (algebraMap ℝ ℂ) ∈ Ideal.span {X - C Complex.I} ↔
    p.map (algebraMap ℝ ℂ) ∈ Ideal.span {X - C (-Complex.I)}
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, dvd_iff_isRoot, dvd_iff_isRoot, IsRoot,
    IsRoot, eval_map_algebraMap, eval_map_algebraMap,
    show -Complex.I = Complex.conjAe Complex.I by rw [Complex.conjAe_coe, Complex.conj_I],
    aeval_algHom_apply, map_eq_zero_iff _ Complex.conjAe.injective]

/-- Separation: the descent map `𝔸¹_ℂ → 𝔸¹_ℝ` of the witness model is not injective on points,
so `k₀ ≠ k` is in earnest there. -/
theorem affineLineReal_prepWitness_descend_not_injective :
    ¬ Function.Injective (affineLineReal_prepWitness.iso.inv.left ≫
        pullback.fst affineLineReal_prepWitness.f₀
          (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))) := fun h => by
  have := affineLineComplexPoint_injective (h affineLineReal_prepWitness_descend_I)
  norm_num [Complex.ext_iff] at this

section SpecModel

variable {k k₀ : Type u} [Field k] [Field k₀] [Algebra k₀ k]

/-- The model `Spec k₀` of `Spec k` over `k₀`, with `Spec k₀ ×_{k₀} k ≅ Spec k` the second
projection. -/
noncomputable def specModel : Scheme.Model k₀ (𝟙 (Spec (.of k))) :=
  ⟨Spec (.of k₀), 𝟙 _, Over.isoMk (asIso (pullback.snd (𝟙 _) _)) (Category.comp_id _)⟩

/-- At the model `Spec k₀` of `Spec k` the descent map is injective on points (`Spec k` has one
point): the separation `affineLineReal_prepWitness_descend_not_injective` fails here. -/
theorem specModel_descend_injective :
    Function.Injective ((specModel (k := k) (k₀ := k₀)).iso.inv.left ≫
        pullback.fst specModel.f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))) :=
  fun x y _ => Subsingleton.elim (α := Spec (CommRingCat.of k)) x y

end SpecModel

end AlgebraicGeometry.Scheme.Model

namespace ContinuousCrossedHom

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [MulDistribMulAction Γ A]

/-- A locally constant map satisfying the cocycle identity `a(στ) = a(σ) · σ(a(τ))` is a
continuous crossed homomorphism, with that underlying map. A projection of the constructor, true
of any such `f`.

Catalogue: nt-def-non-abelian-galois-cohomology. -/
theorem mk_toFun (f : Γ → A) (h : ∀ σ τ : Γ, f (σ * τ) = f σ * σ • f τ)
    (hf : IsLocallyConstant f) : (⟨f, h, hf⟩ : ContinuousCrossedHom Γ A).toFun = f :=
  rfl

end ContinuousCrossedHom

namespace ContinuousCrossedHom

section GalComplexReal

attribute [local instance] Units.mulDistribMulActionRight

/-- The principal crossed homomorphism `σ ↦ α⁻¹ · σ(α)` of an element `α` of a group `A`, for a
discrete topological group `Γ` acting on `A`. See Milne, Introduction to Shimura varieties,
p. 53, on the distinguished element of `H¹`. -/
def principal {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Group A]
    [MulDistribMulAction Γ A] (α : A) : ContinuousCrossedHom Γ A where
  toFun σ := α⁻¹ * σ • α
  map_mul' σ τ := by
    rw [smul_mul', smul_inv', mul_smul]
    group
  isLocallyConstant' := IsLocallyConstant.of_discrete _

/-- Milne's first assertion at a principal crossed homomorphism: it is cohomologous to the
trivial one, so it represents the distinguished element `e` of `H¹(Γ, A)`. -/
theorem principal_cohomologous_one {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [Group A] [MulDistribMulAction Γ A] (α : A) :
    (1 : ContinuousCrossedHom Γ A).Cohomologous (principal α) :=
  ⟨α, fun σ => by
    change α⁻¹ * σ • α = α⁻¹ * (1 : A) * σ • α
    rw [mul_one]⟩

/-- The class of a principal crossed homomorphism in `H¹(Γ, A)` is the distinguished
element `e`. -/
theorem mk_principal {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [Group A] [MulDistribMulAction Γ A] (α : A) :
    @Eq (NonAbelianH1 Γ A) (Quotient.mk _ (principal α)) 1 :=
  (Quotient.sound (s := cohomologousSetoid Γ A) (principal_cohomologous_one α)).symm

/-- The crossed homomorphism `Gal(ℂ/ℝ) → ℂˣ`, `σ ↦ i⁻¹ σ(i)`, for the Galois action of
`Gal(ℂ/ℝ)` (discrete Krull topology) on `ℂˣ`: the principal crossed homomorphism of `i`. Its
values `±1` are fixed by the Galois group, so on it the twisted identity
`a(στ) = a(σ) · σ(a(τ))` is the identity of a homomorphism. -/
noncomputable def galComplexRealUnits : ContinuousCrossedHom (ℂ ≃ₐ[ℝ] ℂ) ℂˣ :=
  principal (Units.mk0 Complex.I Complex.I_ne_zero)

/-- The crossed homomorphism `galComplexRealUnits` sends complex conjugation to `-1`; in
particular it is not the trivial crossed homomorphism. -/
theorem galComplexRealUnits_conj :
    (galComplexRealUnits.toFun Complex.conjAe : ℂ) = -1 := by
  simp [galComplexRealUnits, principal, Complex.conjAe_coe]

/-- Complex conjugation is an involution in `Gal(ℂ/ℝ)`. -/
theorem conjAe_mul_conjAe : Complex.conjAe * Complex.conjAe = 1 :=
  AlgEquiv.ext fun z => by simp [Complex.conjAe_coe]

/-- On `galComplexRealUnits` the twist is idle at complex conjugation: its value there squares to
its value at `conj² = 1`, as for a plain homomorphism `Gal(ℂ/ℝ) → ℂˣ`. -/
theorem galComplexRealUnits_conj_mul_conj :
    galComplexRealUnits.toFun (Complex.conjAe * Complex.conjAe) =
      galComplexRealUnits.toFun Complex.conjAe * galComplexRealUnits.toFun Complex.conjAe := by
  ext
  rw [conjAe_mul_conjAe, Units.val_mul, galComplexRealUnits_conj]
  simp [galComplexRealUnits, principal]

/-- `1 + i` is a nonzero complex number. -/
theorem one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  norm_num at this

/-- The crossed homomorphism `Gal(ℂ/ℝ) → ℂˣ`, `σ ↦ (1 + i)⁻¹ σ(1 + i)`, for the Galois action of
`Gal(ℂ/ℝ)` (discrete Krull topology) on `ℂˣ`: the principal crossed homomorphism of `1 + i`. It
sends the identity to `1` and complex conjugation to `-i`, a value the Galois group moves.

See more: Milne, Introduction to Shimura varieties, §5, p. 53 (pdf p. 53), where crossed
homomorphisms and principal crossed homomorphisms are defined. -/
noncomputable def galComplexRealOnePlusI : ContinuousCrossedHom (ℂ ≃ₐ[ℝ] ℂ) ℂˣ :=
  principal (Units.mk0 (1 + Complex.I) one_add_I_ne_zero)

/-- Identification: `galComplexRealOnePlusI` sends `σ` to `(1 + i)⁻¹ σ(1 + i)`. -/
theorem galComplexRealOnePlusI_apply (σ : ℂ ≃ₐ[ℝ] ℂ) :
    (galComplexRealOnePlusI.toFun σ : ℂ) = (1 + Complex.I)⁻¹ * σ (1 + Complex.I) := by
  simp [galComplexRealOnePlusI, principal]

/-- Identification: `galComplexRealOnePlusI` sends the identity of `Gal(ℂ/ℝ)` to `1`. -/
theorem galComplexRealOnePlusI_one : galComplexRealOnePlusI.toFun 1 = 1 := by
  ext
  rw [galComplexRealOnePlusI_apply, AlgEquiv.one_apply, inv_mul_cancel₀ one_add_I_ne_zero,
    Units.val_one]

/-- Identification: `galComplexRealOnePlusI` sends complex conjugation to `-i`. -/
theorem galComplexRealOnePlusI_conj :
    (galComplexRealOnePlusI.toFun Complex.conjAe : ℂ) = -Complex.I := by
  rw [galComplexRealOnePlusI_apply, Complex.conjAe_coe, map_add, map_one, Complex.conj_I,
    inv_mul_eq_iff_eq_mul₀ one_add_I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Milne's sentence on `e`, an instance of `mk_principal` (`galComplexRealUnits` and `1` pass it
too): `galComplexRealOnePlusI` is principal, so its class in
`H¹(Gal(ℂ/ℝ), ℂˣ)` is the distinguished element `e`. -/
theorem mk_galComplexRealOnePlusI :
    @Eq (NonAbelianH1 (ℂ ≃ₐ[ℝ] ℂ) ℂˣ) (Quotient.mk _ galComplexRealOnePlusI) 1 :=
  mk_principal _

/-- Separation from the trivial crossed homomorphism `1`: `galComplexRealOnePlusI` is not `1`. -/
theorem galComplexRealOnePlusI_ne_one : galComplexRealOnePlusI ≠ 1 := fun h => by
  have := congrArg (fun a => (a.toFun Complex.conjAe : ℂ)) h
  simp only [galComplexRealOnePlusI_conj] at this
  change -Complex.I = ((1 : ℂˣ) : ℂ) at this
  norm_num [Complex.ext_iff] at this

/-- The twist is in earnest at `galComplexRealOnePlusI`: at complex conjugation it fails the
untwisted identity `a(στ) = a(σ) · a(τ)`, so it is not a homomorphism `Gal(ℂ/ℝ) → ℂˣ`. This
separates it from `galComplexRealUnits`, which satisfies that identity there. -/
theorem galComplexRealOnePlusI_conj_mul_conj_ne :
    galComplexRealOnePlusI.toFun (Complex.conjAe * Complex.conjAe) ≠
      galComplexRealOnePlusI.toFun Complex.conjAe *
        galComplexRealOnePlusI.toFun Complex.conjAe := fun h => by
  have h' := congrArg Units.val h
  rw [conjAe_mul_conjAe, galComplexRealOnePlusI_one, Units.val_mul,
    galComplexRealOnePlusI_conj] at h'
  norm_num [Complex.ext_iff] at h'

end GalComplexReal

section GalComplexRealMuFour

/-- The Galois action of `Gal(ℂ/ℝ)` on the group `μ₄ ⊂ ℂˣ` of fourth roots of unity:
`σ · ζ = σ(ζ)`. -/
noncomputable abbrev galRootsOfUnityFour :
    MulDistribMulAction (ℂ ≃ₐ[ℝ] ℂ) (rootsOfUnity 4 ℂ) where
  smul σ ζ := restrictRootsOfUnity σ 4 ζ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul σ := map_mul (restrictRootsOfUnity σ 4)
  smul_one σ := map_one (restrictRootsOfUnity σ 4)

attribute [local instance] galRootsOfUnityFour

/-- `(1 + i)⁴ = -4`. -/
theorem one_add_I_pow_four : (1 + Complex.I : ℂ) ^ 4 = -4 := by
  have h2 : (1 + Complex.I : ℂ) ^ 2 = 2 * Complex.I := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [show 4 = 2 * 2 from rfl, pow_mul, h2, mul_pow, Complex.I_sq]
  norm_num

/-- Each value `(1 + i)⁻¹ σ(1 + i)` of `galComplexRealOnePlusI` is a fourth root of unity. -/
theorem galComplexRealOnePlusI_mem_rootsOfUnity (σ : ℂ ≃ₐ[ℝ] ℂ) :
    galComplexRealOnePlusI.toFun σ ∈ rootsOfUnity 4 ℂ := by
  rw [mem_rootsOfUnity']
  rw [galComplexRealOnePlusI_apply, mul_pow, inv_pow, ← map_pow, one_add_I_pow_four]
  have h4 : σ (-4 : ℂ) = -4 := by
    rw [show (-4 : ℂ) = algebraMap ℝ ℂ (-4) by simp only [map_neg, map_ofNat], AlgEquiv.commutes]
  rw [h4]
  norm_num

/-- The crossed homomorphism `Gal(ℂ/ℝ) → μ₄`, `σ ↦ (1 + i)⁻¹ σ(1 + i)`, for the Galois action of
`Gal(ℂ/ℝ)` (discrete Krull topology) on the fourth roots of unity `μ₄ ⊂ ℂˣ`. It sends the
identity to `1` and complex conjugation to `-i`. It is `galComplexRealOnePlusI` with values
in `μ₄`, where it is not principal: for `β ∈ μ₄`, `β⁻¹ · conj β = (conj β)² = ±1 ≠ -i`
(`mk_galComplexRealMuFour_ne_one`).

`Gal(ℂ/ℝ)` is discrete, so `isLocallyConstant'` is free here; `μ₄` is commutative and the group
has order 2, so the order of the factors in `map_mul'` is not tested; only the twist is in
earnest. The source writes out no crossed homomorphism; the passages cited below are the
definitions.

See more: Milne, Introduction to Shimura varieties, §5, p. 53 (pdf p. 53), where the Galois
action, crossed homomorphisms and principal crossed homomorphisms are defined.

 -/
noncomputable def galComplexRealMuFour :
    ContinuousCrossedHom (ℂ ≃ₐ[ℝ] ℂ) (rootsOfUnity 4 ℂ) where
  toFun σ := ⟨galComplexRealOnePlusI.toFun σ, galComplexRealOnePlusI_mem_rootsOfUnity σ⟩
  map_mul' σ τ := Subtype.ext (galComplexRealOnePlusI.map_mul' σ τ)
  isLocallyConstant' := IsLocallyConstant.of_discrete _

/-- Identification: `galComplexRealMuFour` sends `σ` to `(1 + i)⁻¹ σ(1 + i)`. -/
theorem galComplexRealMuFour_apply (σ : ℂ ≃ₐ[ℝ] ℂ) :
    (((galComplexRealMuFour.toFun σ : rootsOfUnity 4 ℂ) : ℂˣ) : ℂ) =
      (1 + Complex.I)⁻¹ * σ (1 + Complex.I) :=
  galComplexRealOnePlusI_apply σ

/-- Identification: `galComplexRealMuFour` sends complex conjugation to `-i`. -/
theorem galComplexRealMuFour_conj :
    (((galComplexRealMuFour.toFun Complex.conjAe : rootsOfUnity 4 ℂ) : ℂˣ) : ℂ) =
      -Complex.I :=
  galComplexRealOnePlusI_conj

/-- Separation from the distinguished element (not printed by the source):
`galComplexRealMuFour` is not cohomologous to the trivial crossed homomorphism, so it is not
principal and its class in `H¹(Gal(ℂ/ℝ), μ₄)` is not `e` (`galComplexRealMuFour_ne_principal`).
(Its image in `ℂˣ` is principal, of class `e` there: `galComplexRealMuFour_coe`,
`mk_galComplexRealOnePlusI`.) -/
theorem mk_galComplexRealMuFour_ne_one :
    @Ne (NonAbelianH1 (ℂ ≃ₐ[ℝ] ℂ) (rootsOfUnity 4 ℂ)) (Quotient.mk _ galComplexRealMuFour) 1 :=
  fun h => by
  obtain ⟨β, hβ⟩ : (1 : ContinuousCrossedHom (ℂ ≃ₐ[ℝ] ℂ) (rootsOfUnity 4 ℂ)).Cohomologous
      galComplexRealMuFour := Quotient.exact h.symm
  have h1 : -Complex.I = (((β : ℂˣ)⁻¹ : ℂˣ) : ℂ) * 1 * Complex.conjAe ((β : ℂˣ) : ℂ) := by
    rw [← galComplexRealMuFour_conj, hβ]
    rfl
  set z : ℂ := ((β : ℂˣ) : ℂ) with hz
  have hz4 : z ^ 4 = 1 := (mem_rootsOfUnity' 4 (β : ℂˣ)).mp β.2
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz4 (by norm_num)
  have hinv : (((β : ℂˣ)⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ) z := by
    rw [Units.val_inv_eq_inv_val, ← hz, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    norm_num
  rw [hinv, mul_one, Complex.conjAe_coe, ← map_mul] at h1
  have h2 := congrArg (· ^ 2) h1
  simp only [← map_pow] at h2
  rw [show (z * z) ^ 2 = z ^ 4 by ring, hz4] at h2
  norm_num [Complex.ext_iff] at h2

/-- Separation from the trivial crossed homomorphism `1`: `galComplexRealMuFour` is not `1`. -/
theorem galComplexRealMuFour_ne_one : galComplexRealMuFour ≠ 1 := fun h =>
  mk_galComplexRealMuFour_ne_one (congrArg (Quotient.mk _) h)

/-- The twist is in earnest at `galComplexRealMuFour`: at complex conjugation it fails the
untwisted identity `a(στ) = a(σ) · a(τ)`, so it is not a homomorphism `Gal(ℂ/ℝ) → μ₄`. It
thereby differs from `galComplexRealUnits`, which satisfies that identity there. -/
theorem galComplexRealMuFour_conj_mul_conj_ne :
    galComplexRealMuFour.toFun (Complex.conjAe * Complex.conjAe) ≠
      galComplexRealMuFour.toFun Complex.conjAe * galComplexRealMuFour.toFun Complex.conjAe :=
  fun h => galComplexRealOnePlusI_conj_mul_conj_ne (congrArg Subtype.val h)

/-- Identification: the values of `galComplexRealMuFour`, read in `ℂˣ`, are those of
`galComplexRealOnePlusI`. -/
theorem galComplexRealMuFour_coe (σ : ℂ ≃ₐ[ℝ] ℂ) :
    ((galComplexRealMuFour.toFun σ : rootsOfUnity 4 ℂ) : ℂˣ) = galComplexRealOnePlusI.toFun σ :=
  rfl

/-- Separation from the principal crossed homomorphisms: `galComplexRealMuFour` is not the
principal crossed homomorphism of any `β ∈ μ₄`. -/
theorem galComplexRealMuFour_ne_principal (β : rootsOfUnity 4 ℂ) :
    galComplexRealMuFour ≠ principal β :=
  fun h => mk_galComplexRealMuFour_ne_one (h ▸ mk_principal β)

end GalComplexRealMuFour

section GalRatBar

attribute [local instance] Units.mulDistribMulActionRight

attribute [local instance high] AlgebraicClosure.instAlgebra

open IntermediateField Pointwise

/-- A square root of `-1` in `ℚ̄`. -/
noncomputable def ratBarI : AlgebraicClosure ℚ :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose

/-- `i² = -1` in `ℚ̄`. -/
theorem ratBarI_sq : ratBarI ^ 2 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos).choose_spec

/-- For `x ∈ ℚ̄`, the map `σ ↦ σ(x)` is locally constant on `Gal(ℚ̄/ℚ)` (Krull topology). -/
theorem isLocallyConstant_apply (x : AlgebraicClosure ℚ) :
    IsLocallyConstant fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => σ x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  refine (IsLocallyConstant.iff_exists_open _).mpr fun σ => ⟨σ • (ℚ⟮x⟯.fixingSubgroup :
    Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)),
    (IntermediateField.fixingSubgroup_isOpen ℚ⟮x⟯).smul σ, ⟨1, Subgroup.one_mem _, mul_one σ⟩,
    fun τ hτ => ?_⟩
  obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp hτ
  have : h x = x := (IntermediateField.mem_fixingSubgroup_iff _ h).mp hh x
    (IntermediateField.mem_adjoin_simple_self ℚ x)
  change σ (h x) = σ x
  rw [this]

/-- `1 + i` is nonzero in `ℚ̄`. -/
theorem one_add_ratBarI_ne_zero : (1 + ratBarI : AlgebraicClosure ℚ) ≠ 0 := fun h => by
  have h1 : ratBarI = -1 := by linear_combination h
  have h2 := ratBarI_sq
  rw [h1] at h2
  norm_num at h2

/-- The crossed homomorphism `Gal(ℚ̄/ℚ) → ℚ̄ˣ`, `σ ↦ (1 + i)⁻¹ σ(1 + i)`, for the Krull
topology on `Gal(ℚ̄/ℚ)`. -/
noncomputable def galRatBarOnePlusI :
    ContinuousCrossedHom (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ)ˣ where
  toFun σ := (Units.mk0 _ one_add_ratBarI_ne_zero)⁻¹ * σ • Units.mk0 _ one_add_ratBarI_ne_zero
  map_mul' σ τ := by
    rw [smul_mul', smul_inv', mul_smul]
    group
  isLocallyConstant' := IsLocallyConstant.desc _ Units.val
    (((isLocallyConstant_apply (1 + ratBarI)).comp
      fun y => ((Units.mk0 _ one_add_ratBarI_ne_zero)⁻¹ : (AlgebraicClosure ℚ)ˣ) * y))
    Units.val_injective

/-- Identification: `galRatBarOnePlusI` sends `σ` to `(1 + i)⁻¹ σ(1 + i)`. -/
theorem galRatBarOnePlusI_apply (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (galRatBarOnePlusI.toFun σ : AlgebraicClosure ℚ) = (1 + ratBarI)⁻¹ * σ (1 + ratBarI) :=
  rfl

/-- The Galois action of `Gal(ℚ̄/ℚ)` on the fourth roots of unity `μ₄ ⊂ ℚ̄ˣ`. -/
noncomputable abbrev galRatBarRootsOfUnityFour :
    MulDistribMulAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (rootsOfUnity 4 (AlgebraicClosure ℚ)) where
  smul σ ζ := restrictRootsOfUnity σ 4 ζ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul σ := map_mul (restrictRootsOfUnity σ 4)
  smul_one σ := map_one (restrictRootsOfUnity σ 4)

attribute [local instance] galRatBarRootsOfUnityFour

/-- Each value of `galRatBarOnePlusI` is a fourth root of unity, as `(1 + i)⁴ = -4 ∈ ℚ`. -/
theorem galRatBarOnePlusI_mem_rootsOfUnity (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galRatBarOnePlusI.toFun σ ∈ rootsOfUnity 4 (AlgebraicClosure ℚ) := by
  have h4 : (1 + ratBarI : AlgebraicClosure ℚ) ^ 4 = -4 := by
    linear_combination (ratBarI ^ 2 + 4 * ratBarI + 5) * ratBarI_sq
  rw [mem_rootsOfUnity', galRatBarOnePlusI_apply, mul_pow, inv_pow, ← map_pow, h4]
  have : σ (-4 : AlgebraicClosure ℚ) = -4 := by
    rw [show (-4 : AlgebraicClosure ℚ) = algebraMap ℚ _ (-4) by simp only [map_neg, map_ofNat],
      AlgEquiv.commutes]
  rw [this, inv_mul_cancel₀ (by norm_num)]

/-- The crossed homomorphism `Gal(ℚ̄/ℚ) → μ₄`, `σ ↦ (1 + i)⁻¹ σ(1 + i)`, for the Krull topology
on `Gal(ℚ̄/ℚ)` and the Galois action on `μ₄ ⊂ ℚ̄ˣ`. Here continuity is in earnest: the group is
not discrete (not proved here), and local constancy holds because `σ ↦ σ(1 + i)` is constant on
the cosets of the open subgroup fixing `ℚ(i)`. `μ₄` is commutative, so the order of the factors
in `map_mul'` is not tested. The failure of the untwisted identity and the source's theorems are
not formalized here. The source writes out no crossed homomorphism; the passage cited below is
the definition, read in the setting of `Gal(ℚ̄/ℚ)`.

See more: Milne, Introduction to Shimura varieties, §5, p. 53 (pdf p. 53), where the Galois
action is defined. -/
noncomputable def galRatBarMuFour :
    ContinuousCrossedHom (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (rootsOfUnity 4 (AlgebraicClosure ℚ)) where
  toFun σ := ⟨galRatBarOnePlusI.toFun σ, galRatBarOnePlusI_mem_rootsOfUnity σ⟩
  map_mul' σ τ := Subtype.ext (galRatBarOnePlusI.map_mul' σ τ)
  isLocallyConstant' := IsLocallyConstant.desc _ Subtype.val
    galRatBarOnePlusI.isLocallyConstant' Subtype.val_injective

/-- There is `σ ∈ Gal(ℚ̄/ℚ)` with `σ(i) = -i`. -/
theorem exists_ratBarI_eq_neg :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ratBarI = -ratBarI := by
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-1 : ℚ)) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => by nlinarith [sq_nonneg b]
  have hmin : Polynomial.X ^ 2 - Polynomial.C (-1 : ℚ) = minpoly ℚ ratBarI :=
    minpoly.eq_of_irreducible_of_monic hirr
      (by rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ratBarI_sq, map_neg,
        map_one, sub_self])
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
  refine minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic ratBarI) ?_
  rw [← hmin, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq, ratBarI_sq,
    map_neg, map_one, sub_self]

/-- Identification: `galRatBarMuFour` sends `σ` to `(1 + i)⁻¹ σ(1 + i)`. -/
theorem galRatBarMuFour_apply (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (((galRatBarMuFour.toFun σ : rootsOfUnity 4 (AlgebraicClosure ℚ)) :
      (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = (1 + ratBarI)⁻¹ * σ (1 + ratBarI) :=
  rfl

/-- Identification: `galRatBarMuFour` sends each `σ` with `σ(i) = -i` to `-i`. -/
theorem galRatBarMuFour_of_eq_neg {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hσ : σ ratBarI = -ratBarI) :
    (((galRatBarMuFour.toFun σ : rootsOfUnity 4 (AlgebraicClosure ℚ)) :
      (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = -ratBarI := by
  rw [galRatBarMuFour_apply, map_add, map_one, hσ,
    inv_mul_eq_iff_eq_mul₀ one_add_ratBarI_ne_zero]
  linear_combination ratBarI_sq

/-- Separation from the distinguished element (not printed by the source): the class of
`galRatBarMuFour` in `H¹(Gal(ℚ̄/ℚ), μ₄)` is not `e`. For `β ∈ μ₄`, `β² = ±1` is fixed by
`Gal(ℚ̄/ℚ)`, so `(β⁻¹ σ(β))² = 1`, while `(-i)² = -1`. -/
theorem mk_galRatBarMuFour_ne_one :
    @Ne (NonAbelianH1 (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (rootsOfUnity 4 (AlgebraicClosure ℚ))) (Quotient.mk _ galRatBarMuFour) 1 := fun h => by
  obtain ⟨σ, hσ⟩ := exists_ratBarI_eq_neg
  obtain ⟨β, hβ⟩ : (1 : ContinuousCrossedHom (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (rootsOfUnity 4 (AlgebraicClosure ℚ))).Cohomologous galRatBarMuFour :=
    Quotient.exact h.symm
  have h1 : -ratBarI = ((((β : (AlgebraicClosure ℚ)ˣ))⁻¹ : (AlgebraicClosure ℚ)ˣ) :
      AlgebraicClosure ℚ) * 1 * σ ((β : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) := by
    rw [← galRatBarMuFour_of_eq_neg hσ, hβ]
    rfl
  set z : AlgebraicClosure ℚ := ((β : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) with hz
  have hz4 : z ^ 4 = 1 := (mem_rootsOfUnity' 4 (β : (AlgebraicClosure ℚ)ˣ)).mp β.2
  have hz2 : σ (z ^ 2) = z ^ 2 := by
    have : z ^ 2 = 1 ∨ z ^ 2 = -1 := mul_self_eq_one_iff.mp (by rw [← hz4]; ring)
    rcases this with h | h <;> rw [h] <;> simp only [map_one, map_neg]
  have hzne : z ≠ 0 := (β : (AlgebraicClosure ℚ)ˣ).ne_zero
  have h2 : (-ratBarI) ^ 2 = 1 := by
    rw [h1, mul_one, mul_pow, ← map_pow, hz2, Units.val_inv_eq_inv_val, ← hz, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hzne)]
  rw [neg_sq, ratBarI_sq] at h2
  norm_num at h2

end GalRatBar

end ContinuousCrossedHom

namespace algebraicClosure

/-- Agreement with the source: the field of constants of `K / k₀`, Mathlib's
`algebraicClosure k₀ K`, is the set of elements of `K` algebraic over `k₀`.

Catalogue: nt-def-field-of-constants. -/
theorem coe_eq_setOf_isAlgebraic (k₀ K : Type*) [Field k₀] [Field K] [Algebra k₀ K] :
    (algebraicClosure k₀ K : Set K) = {x | IsAlgebraic k₀ x} :=
  Set.ext fun _ => mem_algebraicClosure_iff

end algebraicClosure

namespace AlgebraicGeometry.Scheme

/-- Agreement with the source: for an integral scheme `X` and any nonempty affine open `U ⊆ X`,
Mathlib's `Scheme.functionField X` is the field of fractions of `𝒪_X(U)`.

Catalogue: nt-def-function-field-of-a-variety. -/
theorem isFractionRing_functionField_of_isAffineOpen (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsFractionRing Γ(X, U) (Scheme.functionField X) :=
  functionField_isFractionRing_of_isAffineOpen X U hU

/-- Milne's example: for a domain `A`, the function field of `Spec A` is the field of fractions
of `A`.

Catalogue: nt-def-function-field-of-a-variety. -/
theorem isFractionRing_functionField_spec (R : CommRingCat.{u}) [IsDomain R] :
    IsFractionRing R (Scheme.functionField (Spec R)) :=
  inferInstance

end AlgebraicGeometry.Scheme


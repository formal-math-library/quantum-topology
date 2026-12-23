import Canon.ClassicalLanglands.AffineDModule
import Canon.ClassicalLanglands.Hypercohomology
import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian

/-!
# The de Rham complex of a D-module on affine space

The differential forms with values in a D-module `M` on `𝔸^σ` are the alternating forms on the
constant vector fields `k^σ` with values in `M`, and the differential alternates the covariant
derivative. Each differential is an operator of first order, so extends to localisations; this
gives the de Rham complex of sheaves of `k`-modules on `Spec k[X_i]`.
-/

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace FirstOrder

open DerivedGeometry (IsDifferentialOperatorLE)

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  {A B C : ModuleCat.{u} R} [Module k A] [IsScalarTower k R A] [Module k B] [IsScalarTower k R B]
  [Module k C] [IsScalarTower k R C]

/-- The commutator of a linear map with multiplication by `r`. -/
def commutator (D : A →ₗ[k] B) (r : R) (a : A) : B := D (r • a) - r • D a

theorem commutator_smul {D : A →ₗ[k] B} (hD : IsDifferentialOperatorLE R 1 D) (r s : R) (a : A) :
    commutator D r (s • a) = s • commutator D r a :=
  hD r s a

/-- The numerator of the derivative of the fraction `a / s`. -/
def numerator (D : A →ₗ[k] B) (a : A) (s : R) : B := s • D a - commutator D s a

omit [Algebra k R] [IsScalarTower k R A] [IsScalarTower k R B] in
theorem map_smul_eq (D : A →ₗ[k] B) (r : R) (a : A) :
    D (r • a) = commutator D r a + r • D a := by simp [commutator]

omit [Algebra k R] [IsScalarTower k R A] [IsScalarTower k R B] in
theorem commutator_add (D : A →ₗ[k] B) (r : R) (a b : A) :
    commutator D r (a + b) = commutator D r a + commutator D r b := by
  simp only [commutator, smul_add, map_add]; abel

theorem commutator_mul {D : A →ₗ[k] B} (hD : IsDifferentialOperatorLE R 1 D) (r s : R) (a : A) :
    commutator D (r * s) a = s • commutator D r a + r • commutator D s a := by
  rw [← commutator_smul hD r s a]
  simp only [commutator, smul_sub, mul_smul]
  abel

theorem numerator_smul {D : A →ₗ[k] B} (hD : IsDifferentialOperatorLE R 1 D) (t s : R) (a : A) :
    numerator D (t • a) (t * s) = (t * t) • numerator D a s := by
  simp only [numerator, commutator_mul hD, map_smul_eq D t a, commutator_smul hD]
  module

omit [Algebra k R] [IsScalarTower k R A] [IsScalarTower k R B] in
theorem numerator_add (D : A →ₗ[k] B) (a b : A) (s : R) :
    numerator D (a + b) s = numerator D a s + numerator D b s := by
  simp only [numerator, commutator, map_add, smul_add]; abel

variable (S : Submonoid R)

/-- The extension of a first-order operator to a localisation: the quotient rule. -/
def localize (D : A →ₗ[k] B) (hD : IsDifferentialOperatorLE R 1 D) : LocalizedModule S A →+ LocalizedModule S B :=
  AddMonoidHom.mk' (fun x => x.liftOn
    (fun p => LocalizedModule.mk (numerator D p.1 p.2) (p.2 * p.2)) (by
      rintro ⟨a, s⟩ ⟨b, t⟩ ⟨u, hu⟩
      simp only [Submonoid.smul_def, smul_smul] at hu
      have e := numerator_smul hD ((u : R) * t) s a
      rw [hu, show ((u : R) * t) * s = ((u : R) * s) * t by ring,
        numerator_smul hD ((u : R) * s) t b] at e
      refine LocalizedModule.mk_eq.2 ⟨u * u, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_smul]
      calc ((u : R) * u * (t * t)) • numerator D a s
          = ((u : R) * t * (u * t)) • numerator D a s := by ring_nf
        _ = ((u : R) * s * (u * s)) • numerator D b t := e.symm
        _ = ((u : R) * u * (s * s)) • numerator D b t := by ring_nf))
    (fun x y => by
      induction x with
      | h a s =>
        induction y with
        | h b t =>
          simp only [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, Submonoid.smul_def,
            Submonoid.coe_mul, numerator_add]
          rw [numerator_smul hD, mul_comm (s : R) t, numerator_smul hD]
          exact congrArg₂ LocalizedModule.mk rfl (by ext; simp only [Submonoid.coe_mul]; ring))

theorem localize_mk (D : A →ₗ[k] B) (hD : IsDifferentialOperatorLE R 1 D) (a : A) (s : S) :
    localize S D hD (LocalizedModule.mk a s) =
      LocalizedModule.mk (numerator D a s) (s * s) :=
  rfl

theorem localize_const_smul (D : A →ₗ[k] B) (hD : IsDifferentialOperatorLE R 1 D) (c : k)
    (x : LocalizedModule S A) :
    localize S D hD (algebraMap k R c • x) = algebraMap k R c • localize S D hD x := by
  induction x with
  | h a s =>
    simp only [LocalizedModule.smul'_mk, localize_mk]
    congr 1
    simp only [numerator, commutator, algebraMap_smul, map_smul, smul_comm (s : R) c, smul_sub]

theorem localize_localize {D : A →ₗ[k] B} {D' : B →ₗ[k] C} (hD : IsDifferentialOperatorLE R 1 D)
    (hD' : IsDifferentialOperatorLE R 1 D') (h : ∀ a, D' (D a) = 0) (x : LocalizedModule S A) :
    localize S D' hD' (localize S D hD x) = 0 := by
  induction x with
  | h a s =>
    rw [localize_mk, localize_mk]
    refine (congrArg (fun b => LocalizedModule.mk b _) ?_).trans (LocalizedModule.zero_mk _)
    have hc : ∀ b, D' (commutator D s b) = -commutator D' s (D b) := fun b => by
      simp only [commutator, map_sub, h, zero_sub, smul_zero, sub_zero]
    have hσ : commutator D' s (commutator D s a) + commutator D' s (commutator D s a) = 0 := by
      have e := hc ((s : R) • a)
      rw [commutator_smul hD, map_smul_eq D' _ (commutator D s a), hc a, map_smul_eq D _ a,
        commutator_add, commutator_smul hD', neg_add] at e
      linear_combination (norm := module) e
    simp only [Submonoid.coe_mul, numerator, commutator_mul hD', map_sub, map_smul_eq D' _ (D a),
      h, hc, smul_zero, add_zero]
    have hlin : commutator D' s ((s : R) • D a - commutator D s a) =
        (s : R) • commutator D' s (D a) - commutator D' s (commutator D s a) := by
      rw [← commutator_smul hD']
      simp only [commutator, map_sub, smul_sub]
      abel
    rw [hlin]
    linear_combination (norm := module) (s : R) • hσ

section Sheaf

open AlgebraicGeometry AlgebraicGeometry.StructureSheaf

variable (k)

/-- The sheaf of `k`-modules associated to an `R`-module on `Spec R`. -/
def moduleSheaf (A : ModuleCat.{u} R) :
    TopCat.Sheaf (ModuleCat.{u} k) (PrimeSpectrum.Top R) :=
  ⟨structurePresheafInModuleCat R A ⋙ ModuleCat.restrictScalars (algebraMap k R),
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} k)) _).2
      (structureSheafInType R A).2⟩

variable {k}

/-- The extension of a first-order operator to the local ring at a point. -/
def localizeAt (D : A →ₗ[k] B) (hD : IsDifferentialOperatorLE R 1 D) (x : PrimeSpectrum R) :
    Localizations A x →+ Localizations B x :=
  localize x.asIdeal.primeCompl D hD

/-- The map of sheaves of `k`-modules induced by a first-order operator. -/
def sheafMap (D : A →ₗ[k] B) (hD : IsDifferentialOperatorLE R 1 D) : moduleSheaf k A ⟶ moduleSheaf k B :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := ((moduleSheaf k A).obj.obj U : Type u)) (Y := ((moduleSheaf k B).obj.obj U : Type u))
      { toFun := fun f => ⟨fun x => localizeAt D hD x.1 (f.1 x), fun x => by
          obtain ⟨V, hx, i, a, s, h⟩ := f.2 x
          refine ⟨V, hx, i, numerator D a s, s * s, fun y => ?_⟩
          obtain ⟨hs, hy⟩ := h y
          let z : PrimeSpectrum R := y.1
          refine ⟨z.asIdeal.primeCompl.mul_mem hs hs, ?_⟩
          exact (congrArg (localizeAt D hD z) hy).trans (localize_mk ..)⟩
        map_add' := fun f g => Subtype.ext (funext fun x => map_add _ _ _)
        map_smul' := fun c f => Subtype.ext (funext fun x =>
          localize_const_smul _ D hD c (f.1 x)) }
     naturality := fun _ _ _ => rfl }⟩

theorem sheafMap_comp {D : A →ₗ[k] B} {D' : B →ₗ[k] C} (hD : IsDifferentialOperatorLE R 1 D)
    (hD' : IsDifferentialOperatorLE R 1 D') (h : ∀ a, D' (D a) = 0) :
    sheafMap D hD ≫ sheafMap D' hD' = 0 := by
  apply (sheafToPresheaf _ _).map_injective
  ext U f
  exact Subtype.ext (funext fun x => localize_localize _ hD hD' h _)

end Sheaf

end FirstOrder

namespace AffineDModule

open MvPolynomial (pderiv)

variable {k : Type u} [CommRing k] {σ : Type} (M : ModuleCat.{u} (WeylAlgebra k σ))

/-- The action of the constants on the module underlying a D-module. -/
@[instance_reducible]
def functionsModule : Module k (functions M) :=
  Module.restrictScalars k (MvPolynomial σ k) (functions M)

attribute [local instance] functionsModule

theorem functions_isScalarTower : IsScalarTower k (MvPolynomial σ k) (functions M) :=
  IsScalarTower.restrictScalars k (MvPolynomial σ k) (functions M)

attribute [local instance] functions_isScalarTower

variable [Fintype σ]

/-- The covariant derivative along a constant vector field. -/
def nabla : (σ → k) →ₗ[k] Module.End k (functions M) :=
  Fintype.linearCombination k fun i =>
    { toFun := del M i
      map_add' := map_add _
      map_smul' := fun a m => by
        rw [RingHom.id_apply, ← algebraMap_smul (MvPolynomial σ k) a m, del_smul,
          MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, zero_smul, zero_add,
          ← MvPolynomial.algebraMap_eq, algebraMap_smul] }

theorem nabla_apply (v : σ → k) (m : functions M) :
    nabla M v m = ∑ i, v i • del M i m := by
  simp [nabla, Fintype.linearCombination_apply]

theorem nabla_smul (v : σ → k) (p : MvPolynomial σ k) (m : functions M) :
    nabla M v (p • m) = (∑ i, v i • pderiv i p) • m + p • nabla M v m := by
  simp only [nabla_apply, del_smul, smul_add, Finset.sum_add_distrib, Finset.sum_smul,
    Finset.smul_sum, smul_assoc, smul_comm p]

theorem nabla_comm (v w : σ → k) (m : functions M) :
    nabla M v (nabla M w m) = nabla M w (nabla M v m) := by
  have h : ∀ (v : σ → k) (i : σ) (m : functions M), del M i (nabla M v m) =
      ∑ j, v j • del M i (del M j m) := by
    intro v i m
    rw [nabla_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul (MvPolynomial σ k) (v j), del_smul, MvPolynomial.algebraMap_eq,
      MvPolynomial.pderiv_C, zero_smul, zero_add, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  rw [nabla_apply M v (nabla M w m), nabla_apply M w (nabla M v m)]
  simp only [h, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [del_comm M, smul_comm]

/-- The `p`-forms with values in `M`. -/
abbrev forms (p : ℕ) : ModuleCat.{u} (MvPolynomial σ k) :=
  ModuleCat.of (MvPolynomial σ k) ((σ → k) [⋀^Fin p]→ₗ[k] functions M)

/-- The covariant derivative of a `p`-form as a function of the vector field. -/
def formDerivative (p : ℕ) :
    forms M p →ₗ[k] (σ → k) →ₗ[k] ((σ → k) [⋀^Fin p]→ₗ[k] functions M) :=
  LinearMap.mk₂ k (fun ω v => (nabla M v).compAlternatingMap ω)
    (fun ω ω' v => by ext; simp) (fun c ω v => by ext; simp)
    (fun ω v v' => by ext; simp) (fun c ω v => by ext; simp)

/-- The de Rham differential: `(d ω)(v_0, …, v_p) = ∑ (-1)^a ∇_{v_a} ω(…, v̂_a, …)`. -/
def deRhamDifferential (p : ℕ) : forms M p →ₗ[k] forms M (p + 1) :=
  AlternatingMap.alternatizeUncurryFinLM.comp (formDerivative M p)

theorem deRhamDifferential_apply (p : ℕ) (ω : forms M p) (v : Fin (p + 1) → σ → k) :
    deRhamDifferential M p ω v =
      ∑ a : Fin (p + 1), (-1) ^ (a : ℕ) • nabla M (v a) (ω (a.removeNth v)) := by
  exact AlternatingMap.alternatizeUncurryFin_apply _ v

theorem deRhamDifferential_comp (p : ℕ) (ω : forms M p) :
    deRhamDifferential M (p + 1) (deRhamDifferential M p ω) = 0 := by
  have e : formDerivative M (p + 1) (AlternatingMap.alternatizeUncurryFin
      (formDerivative M p ω)) = AlternatingMap.alternatizeUncurryFinLM ∘ₗ
        LinearMap.mk₂ k (fun v w => (nabla M v ∘ₗ nabla M w).compAlternatingMap ω)
          (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
          (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) := by
    ext v w
    simp [formDerivative, AlternatingMap.alternatizeUncurryFin_apply]
  show AlternatingMap.alternatizeUncurryFin (formDerivative M (p + 1)
    (AlternatingMap.alternatizeUncurryFin (formDerivative M p ω))) = 0
  rw [e]
  exact AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    fun v w => by ext x; exact nabla_comm M v w (ω x)

omit [Fintype σ] in
theorem forms_isScalarTower (p : ℕ) : IsScalarTower k (MvPolynomial σ k) (forms M p) :=
  ⟨fun c q ω => AlternatingMap.ext fun v => smul_assoc c q (ω v)⟩

attribute [local instance] forms_isScalarTower

theorem isFirstOrder_deRhamDifferential (p : ℕ) :
    DerivedGeometry.IsDifferentialOperatorLE (MvPolynomial σ k) 1 (deRhamDifferential M p) :=
  fun r s ω => by
    refine AlternatingMap.ext fun v => ?_
    change deRhamDifferential M p (r • s • ω) v - r • deRhamDifferential M p (s • ω) v =
      s • (deRhamDifferential M p (r • ω) v - r • deRhamDifferential M p ω v)
    rw [deRhamDifferential_apply M p (r • s • ω) v, deRhamDifferential_apply M p (s • ω) v,
      deRhamDifferential_apply M p (r • ω) v, deRhamDifferential_apply M p ω v, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ • nabla M (v a) (r • s • ω (a.removeNth v)) -
        r • _ • nabla M (v a) (s • ω (a.removeNth v)) =
      s • (_ • nabla M (v a) (r • ω (a.removeNth v)) - r • _ • nabla M (v a) (ω (a.removeNth v)))
    simp only [nabla_smul]
    module

/-- The de Rham complex of global sections of a left D-module `M` on `𝔸^σ`: in degree `p` the
alternating `p`-forms on constant vector fields with values in `M`, in degrees `0` to `|σ|`.
See more: standard textbooks
Convention: the complex starts in degree 0, with no shift by the dimension. -/
def deRhamComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of k ((σ → k) [⋀^Fin p]→ₗ[k] functions M))
    (fun p => ModuleCat.ofHom (deRhamDifferential M p))
    fun p => by
      ext ω : 2
      exact deRhamDifferential_comp M p ω

/-- The de Rham complex of a left D-module `M` on `𝔸^σ` as a complex of sheaves of `k`-modules on
`Spec k[X_i]`: in degree `p ≥ 0` the quasi-coherent sheaf of `p`-forms with values in `M`, with
differentials the extensions of the de Rham differential to fractions.
See more: standard textbooks
Convention: the complex starts in degree 0, with no shift by the dimension. -/
def deRhamSheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (AlgebraicGeometry.PrimeSpectrum.Top (MvPolynomial σ k))) ℤ :=
  (CochainComplex.of (fun p => FirstOrder.moduleSheaf k (forms M p))
    (fun p => FirstOrder.sheafMap (deRhamDifferential M p) (isFirstOrder_deRhamDifferential M p))
    fun p => FirstOrder.sheafMap_comp _ _ (deRhamDifferential_comp M p)).extend
      ComplexShape.embeddingUpNat

/-- The de Rham cohomology `Hⁿ` of a left D-module `M` on `𝔸^σ`: the `n`-th hypercohomology of
its de Rham complex of sheaves on `Spec k[X_i]`.
See more: standard textbooks
Convention: the de Rham complex starts in degree 0, so `H⁰` is the horizontal sections, with no shift by the dimension. -/
def deRhamCohomology (n : ℤ) : ModuleCat.{u} k :=
  (ClassicalLanglands.hypercohomology k
      (AlgebraicGeometry.PrimeSpectrum.Top (MvPolynomial σ k)) n).obj
    ⟨deRhamSheafComplex M, 0, inferInstanceAs
      (CochainComplex.IsStrictlyGE (HomologicalComplex.extend _ ComplexShape.embeddingUpNat) 0)⟩

end AffineDModule

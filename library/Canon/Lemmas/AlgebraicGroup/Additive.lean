/-
The additive group as a group functor: its coordinate ring, its representations, and the closed
subgroups of an affine group that it parametrizes.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The additive group

The additive group `𝔾_a` over a field `K` is the group functor `R ↦ (R, +)`, corepresented by the
polynomial ring `K[T]`.

* `AlgebraicGroup.Ga.isNilpotent_sub_one`: every point of `𝔾_a` over the algebraic closure acts
  unipotently in every finite-dimensional representation of `𝔾_a`.
* `AlgebraicGroup.Ga.exists_ideal_of_hom`: a morphism of group functors from `𝔾_a` to an affine
  group `G` whose image is the zero set of the kernel of a map from the coordinate ring of `G` to
  `K[T]` is a closed subgroup of `G` that is connected and geometrically reduced.
* `AlgebraicGroup.Ga.isNilpotent_sub_one_of_mem_range`: the points of the image over the
  algebraic closure act unipotently in every finite-dimensional representation of `G`.
-/

universe v u

open CategoryTheory TensorProduct

noncomputable section

namespace CategoryTheory.Functor.CorepresentableBy

variable {C : Type u} [Category.{v} C]

/-- The chosen corepresentation of a corepresentable functor, in terms of any corepresentation
`r` of it: the morphism of a point `g` is that of `r`, composed with the comparison
isomorphism. -/
theorem homEquiv_symm_eq_isoCoreprX_inv_comp {F : C ⥤ Type v} [F.IsCorepresentable] {Y : C}
    (r : F.CorepresentableBy Y) {Z : C} (g : F.obj Z) :
    F.corepresentableBy.homEquiv.symm g = r.isoCoreprX.inv ≫ r.homEquiv.symm g := by
  apply F.corepresentableBy.homEquiv.injective
  rw [Equiv.apply_symm_apply, Functor.CorepresentableBy.homEquiv_comp]
  have h : F.corepresentableBy.homEquiv r.isoCoreprX.inv = r.homEquiv (𝟙 Y) :=
    F.corepresentableBy.homEquiv.apply_symm_apply _
  rw [h, ← Functor.CorepresentableBy.homEquiv_eq, Equiv.apply_symm_apply]

end CategoryTheory.Functor.CorepresentableBy

namespace AlgebraicGroup.Ga

variable (K : Type u) [Field K]

/-- If `p(m) = μ^m c` for all `m ∈ ℕ` with `c ≠ 0`, then `μ = 1`. -/
theorem eq_one_of_eval_natCast {F : Type*} [Field F] (p : Polynomial F) (μ c : F) (hc : c ≠ 0)
    (hp : ∀ m : ℕ, p.eval (m : F) = μ ^ m * c) : μ = 1 := by
  obtain ⟨q, hq⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F q with hprime | rfl
  · have := Fact.mk hprime
    have h1 := hp q
    rw [CharP.cast_eq_zero, ← Nat.cast_zero, hp 0, pow_zero, one_mul] at h1
    have h2 : μ ^ q = 1 := by
      have := mul_right_cancel₀ hc (h1.symm.trans (one_mul c).symm)
      exact this
    have h3 : (μ - 1) ^ q = 0 := by rw [sub_pow_char, h2, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff hprime.ne_zero |>.mp h3)
  · have := CharP.charP_to_charZero F
    have hp0 : p ≠ 0 := by
      intro h
      have := hp 0
      rw [h, Polynomial.eval_zero, pow_zero, one_mul] at this
      exact hc this.symm
    have heq : p.comp (Polynomial.X + Polynomial.C 1) = Polynomial.C μ * p := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := F))).mono
      rintro _ ⟨m, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul]
      rw [← Nat.cast_one, ← Nat.cast_add, hp, hp, pow_succ]
      ring
    have hlc := congrArg Polynomial.leadingCoeff heq
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C] at hlc
    have := Polynomial.leadingCoeff_ne_zero.mpr hp0
    exact (mul_right_cancel₀ this (hlc.symm.trans (one_mul _).symm))

/-- An endomorphism of a finite-dimensional space over an algebraically closed field all of
whose eigenvalues are `1` is unipotent. -/
theorem isNilpotent_sub_one_of_eigen {F W : Type*} [Field F] [IsAlgClosed F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] (M : Module.End F W)
    (h : ∀ (μ : F) (w : W), w ≠ 0 → M w = μ • w → μ = 1) : IsNilpotent (M - 1) := by
  set N := M - 1
  have hN : ∀ μ : F, μ ≠ 0 → N.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    have hev : N.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasGenEigenvalue
      (k := N.maxGenEigenspaceIndex μ)
      (Module.End.hasGenEigenvalue_iff.mpr (Module.End.maxGenEigenspace_eq N μ ▸ hne))
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hv' := hv.apply_eq_smul
    have : M v = (μ + 1) • v := by
      have : M v = N v + v := by simp [N]
      rw [this, hv', add_smul, one_smul]
    have := h _ v hv.2 this
    exact hμ (by linear_combination this)
  have htop : N.maxGenEigenspace 0 = ⊤ := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top N]
    refine le_antisymm (le_iSup (fun μ => N.maxGenEigenspace μ) 0) (iSup_le fun μ => ?_)
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [hN μ hμ]; exact bot_le
  rw [LinearMap.isNilpotent_iff_charpoly, LinearMap.charpoly_eq_X_pow_iff]
  intro m
  have hm : m ∈ N.maxGenEigenspace 0 := htop ▸ Submodule.mem_top
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace N 0 m).mp hm
  exact ⟨k, by simpa using hk⟩

/-- The additive group `𝔾_a`, `R ↦ (R, +)` (written multiplicatively). -/
def functor : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Multiplicative A)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_a` is corepresented by the polynomial ring `K[T]`. -/
def corep :
    (functor K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (Polynomial K)) where
  homEquiv {Y} :=
    { toFun := fun f => Multiplicative.ofAdd (f.hom Polynomial.X)
      invFun := fun y => CommAlgCat.ofHom (Polynomial.aeval (R := K) (Multiplicative.toAdd y))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext
        (by rw [CommAlgCat.hom_ofHom, Polynomial.aeval_X]; rfl))
      right_inv := fun y => by
        change Multiplicative.ofAdd (Polynomial.aeval (R := K) (A := Y) (Multiplicative.toAdd y)
          Polynomial.X) = y
        rw [Polynomial.aeval_X]; rfl }
  homEquiv_comp _ _ := rfl

instance : (functor K ⋙ forget GrpCat).IsCorepresentable := (corep K).isCorepresentable

/-- Every finite-dimensional representation of `𝔾_a` is unipotent on `K̄`-points. -/
theorem isNilpotent_sub_one {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation (functor K) V)
    (h : (functor K).obj (CommAlgCat.of K (AlgebraicClosure K))) :
    IsNilpotent (((ρ.app (CommAlgCat.of K (AlgebraicClosure K))).hom h).1 - 1) := by
  apply isNilpotent_sub_one_of_eigen
  intro μ w hw hMw
  set M := ((ρ.app (CommAlgCat.of K (AlgebraicClosure K))).hom h).1 with hM
  let a : AlgebraicClosure K :=
    Multiplicative.toAdd (show Multiplicative (AlgebraicClosure K) from h)
  let R : CommAlgCat.{u} K := CommAlgCat.of K (Polynomial (AlgebraicClosure K))
  let g₀ : (functor K).obj R :=
    Multiplicative.ofAdd (Polynomial.C a * Polynomial.X)
  let A := ((ρ.app R).hom g₀).1
  let ev : AlgebraicClosure K → (R ⟶ CommAlgCat.of K (AlgebraicClosure K)) := fun t =>
    CommAlgCat.ofHom ((Polynomial.aeval t).restrictScalars K)
  have hnat : ∀ t, ((ρ.app (CommAlgCat.of K (AlgebraicClosure K))).hom
      (((functor K).map (ev t)).hom g₀)).1 =
      Module.End.baseChangeAlgHom (ev t).hom A := by
    intro t
    exact congrArg (fun φ => (φ.hom g₀).1) (ρ.naturality (ev t))
  have hmap : ∀ m : ℕ, ((functor K).map (ev (m : AlgebraicClosure K))).hom g₀ = h ^ m := by
    intro m
    change Multiplicative.ofAdd ((ev (m : AlgebraicClosure K)).hom
      (Polynomial.C a * Polynomial.X)) = (show Multiplicative (AlgebraicClosure K) from h) ^ m
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    change (Polynomial.aeval (m : AlgebraicClosure K)) (Polynomial.C a * Polynomial.X) = m • a
    rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, nsmul_eq_mul, mul_comm]
  have hpow : ∀ m : ℕ, (M ^ m) w = μ ^ m • w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hMw, pow_succ, mul_smul]
  have hpowM : ∀ m : ℕ,
      ((ρ.app (CommAlgCat.of K (AlgebraicClosure K))).hom (h ^ m)).1 = M ^ m := by
    intro m; rw [map_pow]; exact Units.val_pow_eq_pow_val _ _
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] V),
      ℓ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw ((Module.forall_dual_apply_eq_zero_iff (AlgebraicClosure K) w).mp hcon)
  have inner : ∀ y : R ⊗[K] V, ∃ p : Polynomial (AlgebraicClosure K), ∀ t,
      ℓ ((ev t).hom.toLinearMap.rTensor V y) = p.eval t := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, fun t => by simp⟩
    | tmul q v =>
      refine ⟨q * Polynomial.C (ℓ (1 ⊗ₜ v)), fun t => ?_⟩
      have e : ((ev t).hom.toLinearMap.rTensor V (q ⊗ₜ[K] v) : AlgebraicClosure K ⊗[K] V) =
          q.eval t • ((1 : AlgebraicClosure K) ⊗ₜ[K] v) := by
        rw [LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul, mul_one]
        simp [ev]; rfl
      rw [e, map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]
    | add x y hx hy =>
      obtain ⟨p₁, h₁⟩ := hx
      obtain ⟨p₂, h₂⟩ := hy
      exact ⟨p₁ + p₂, fun t => by simp [h₁, h₂]⟩
  have key : ∀ x : AlgebraicClosure K ⊗[K] V, ∃ p : Polynomial (AlgebraicClosure K), ∀ t,
      ℓ (Module.End.baseChangeAlgHom (ev t).hom A x) = p.eval t := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, fun t => by simp⟩
    | tmul c v =>
      obtain ⟨p, hp⟩ := inner (A (1 ⊗ₜ v))
      refine ⟨Polynomial.C c * p, fun t => ?_⟩
      simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.mk_apply, LinearMap.coe_restrictScalars, map_smul, smul_eq_mul,
        Polynomial.eval_mul, Polynomial.eval_C]
      rw [hp t]
    | add x y hx hy =>
      obtain ⟨p₁, h₁⟩ := hx
      obtain ⟨p₂, h₂⟩ := hy
      exact ⟨p₁ + p₂, fun t => by simp [h₁, h₂]⟩
  obtain ⟨p, hp⟩ := key w
  refine eq_one_of_eval_natCast p μ (ℓ w) hℓ fun m => ?_
  rw [← hp, ← hnat, hmap, hpowM, hpow, map_smul, smul_eq_mul]

/-- `K[T]` is geometrically reduced (`K̄ ⊗ K[T] ≅ K̄[T]`, a domain). -/
theorem isGeometricallyReduced_polynomial : Algebra.IsGeometricallyReduced K (Polynomial K) :=
  (Algebra.isGeometricallyReduced_field_iff K _).mpr
    (isReduced_of_injective (polyEquivTensor K (AlgebraicClosure K)).symm
      (polyEquivTensor K (AlgebraicClosure K)).symm.injective)

variable {K}

/-- The points of the image of a morphism of group functors from `𝔾_a` to `G` over the algebraic
closure act unipotently in every finite-dimensional representation of `G`. -/
theorem isNilpotent_sub_one_of_mem_range {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    (ι : functor K ⟶ G) {h : G.obj (CommAlgCat.of K (AlgebraicClosure K))}
    (hh : h ∈ (ι.app (CommAlgCat.of K (AlgebraicClosure K))).hom.range) (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V) :
    IsNilpotent (((ρ.app (CommAlgCat.of K (AlgebraicClosure K))).hom h).1 - 1) := by
  obtain ⟨x, rfl⟩ := hh
  exact isNilpotent_sub_one K (ι ≫ ρ) x

/-- Let `G` be a group functor corepresented by the `K`-algebra `A₀`, let `ι` be a morphism of
group functors from `𝔾_a` to `G` and `ψ : A₀ → K[T]` a map of `K`-algebras such that a point of
`G` lies in the image of `ι` exactly when its algebra map kills the kernel of `ψ`.  Then the
image of `ι` is a closed subgroup of `G`, the zero set of an ideal `I` of the chosen coordinate
ring of `G`, and the quotient by `I` embeds in `K[T]`: its spectrum is connected and it is
geometrically reduced. -/
theorem exists_ideal_of_hom {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] {A₀ : Type u} [CommRing A₀] [Algebra K A₀]
    (r : (G ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K A₀)) (ι : functor K ⟶ G)
    (ψ : A₀ →ₐ[K] Polynomial K)
    (hψ : ∀ (R : CommAlgCat.{u} K) (g : G.obj R), g ∈ (ι.app R).hom.range ↔
      RingHom.ker ψ ≤ RingHom.ker (r.homEquiv.symm g).hom) :
    ∃ I : Ideal (G ⋙ forget GrpCat).coreprX,
      (∀ (R : CommAlgCat.{u} K) (g : G.obj R), g ∈ (ι.app R).hom.range ↔
        I ≤ RingHom.ker ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom) ∧
      ConnectedSpace (PrimeSpectrum ((G ⋙ forget GrpCat).coreprX ⧸ I)) ∧
      Algebra.IsGeometricallyReduced K ((G ⋙ forget GrpCat).coreprX ⧸ I) := by
  set A := (G ⋙ forget GrpCat).coreprX
  let e : A →ₐ[K] A₀ := r.isoCoreprX.inv.hom
  let e' : A₀ →ₐ[K] A := r.isoCoreprX.hom.hom
  have hee' : ∀ y : A₀, e (e' y) = y := fun y =>
    congrArg (fun φ : CommAlgCat.of K A₀ ⟶ CommAlgCat.of K A₀ => φ.hom y) r.isoCoreprX.hom_inv_id
  let f : A ⧸ RingHom.ker (ψ.comp e) →ₐ[K] Polynomial K := Ideal.kerLiftAlg (ψ.comp e)
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective (ψ.comp e)
  refine ⟨RingHom.ker (ψ.comp e), fun R g => ?_, ?_, ?_⟩
  · rw [hψ R g, Functor.CorepresentableBy.homEquiv_symm_eq_isoCoreprX_inv_comp r]
    constructor
    · intro h x hx
      exact h (show ψ (e x) = 0 from hx)
    · intro h y hy
      have h1 : e' y ∈ RingHom.ker (ψ.comp e) := by
        change ψ (e (e' y)) = 0
        rw [hee']
        exact hy
      have h2 := h h1
      change (r.homEquiv.symm g).hom (e (e' y)) = 0 at h2
      rwa [hee'] at h2
  · have : IsDomain (A ⧸ RingHom.ker (ψ.comp e)) := hf.isDomain f.toRingHom
    exact connectedSpace_iff_univ.mpr (IrreducibleSpace.isIrreducible_univ _).isConnected
  · have := isGeometricallyReduced_polynomial K
    exact Algebra.IsGeometricallyReduced.of_injective f hf

end AlgebraicGroup.Ga

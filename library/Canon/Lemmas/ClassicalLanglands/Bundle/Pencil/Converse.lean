/-
A pencil injective at every point has a projective cokernel.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Pencils injective at every point

* `Module.exists_retraction_of_forall_maximal`: a map between finite projective modules that is
  injective modulo every maximal ideal is a split injection.
* `ClassicalLanglands.Pencil.exists_retraction_pencil`: for finite projective `R`-modules `W`,
  `V` and `a, b : W → V` such that `x a - b` is injective at every point `x` of the affine line,
  the pencil `R[X] ⊗ W → R[X] ⊗ V`, `X a - b`, is a split injection.
* `ClassicalLanglands.Pencil.projective_cokernel`: its cokernel, a bundle on the affine line, is
  finite projective.

With the same facts for `a` and `b` exchanged this is the converse of the pencil presentation of
bundles on the projective line without first cohomology after one negative twist.
-/

noncomputable section

open TensorProduct Polynomial

namespace Module

variable {S M N : Type*} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- A map of finite projective modules that is injective modulo every maximal ideal has a
retraction. -/
theorem exists_retraction_of_forall_maximal [Module.Finite S M] [Module.Projective S M]
    [Module.Projective S N] (f : M →ₗ[S] N)
    (hf : ∀ m : Ideal S, m.IsMaximal → Function.Injective (f.baseChange (S ⧸ m))) :
    ∃ r : N →ₗ[S] M, r ∘ₗ f = LinearMap.id := by
  obtain ⟨n, g, σ, -, -, hgσ⟩ := Module.Finite.exists_comp_eq_id_of_projective S M
  let x : Fin n → Module.Dual S M := fun i ↦ LinearMap.proj i ∘ₗ σ
  have hexpand : ∀ (φ : Module.Dual S M), φ = ∑ i, φ (g (Pi.single i 1)) • x i := fun φ ↦ by
    ext y
    conv_lhs => rw [show y = g (σ y) from (LinearMap.congr_fun hgσ y).symm]
    conv_lhs => rw [show σ y = ∑ i, σ y i • Pi.single i (1 : S) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, x, mul_comm]
  let D : Submodule S (Module.Dual S M) := LinearMap.range f.dualMap
  have : Module.Finite S (Module.Dual S M) :=
    Module.Finite.of_surjective (Fintype.linearCombination S x) fun φ ↦
      ⟨fun i ↦ φ (g (Pi.single i 1)), by rw [Fintype.linearCombination_apply]; exact (hexpand φ).symm⟩
  -- every functional agrees modulo a maximal ideal with one that comes from `N`
  have key : ∀ m : Ideal S, m.IsMaximal →
      (⊤ : Submodule S (Module.Dual S M)) ≤ D ⊔ m • ⊤ := by
    intro m hm φ _
    let : Field (S ⧸ m) := Ideal.Quotient.field m
    obtain ⟨l, hl⟩ := (f.baseChange (S ⧸ m)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hf m hm))
    let φ' : (S ⧸ m) ⊗[S] M →ₗ[S ⧸ m] S ⧸ m :=
      (AlgebraTensorModule.rid S (S ⧸ m) (S ⧸ m)).toLinearMap ∘ₗ φ.baseChange (S ⧸ m)
    obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap S (S ⧸ m))
      (((φ' ∘ₗ l).restrictScalars S) ∘ₗ TensorProduct.mk S (S ⧸ m) N 1) Ideal.Quotient.mk_surjective
    have hmem : ∀ y, φ y - ψ (f y) ∈ m := fun y ↦ by
      have h₁ := LinearMap.congr_fun hψ (f y)
      have h₂ := LinearMap.congr_fun hl ((1 : S ⧸ m) ⊗ₜ[S] y)
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.id_apply] at h₂
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, TensorProduct.mk_apply,
        LinearMap.restrictScalars_apply, h₂] at h₁
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        show Ideal.Quotient.mk m (ψ (f y)) = φ' (1 ⊗ₜ y) from h₁]
      simp [φ', Algebra.smul_def]
    refine Submodule.mem_sup.2 ⟨f.dualMap ψ, LinearMap.mem_range_self _ _, φ - f.dualMap ψ, ?_,
      add_sub_cancel _ _⟩
    rw [hexpand (φ - f.dualMap ψ)]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hmem _) trivial
  have hD : D = ⊤ := by
    by_contra hne
    have hann : (⊤ : Submodule S (Module.Dual S M ⧸ D)).annihilator ≠ ⊤ := fun h ↦ hne (by
      refine eq_top_iff.2 fun φ _ ↦ (Submodule.Quotient.mk_eq_zero D).1 ?_
      have := Submodule.mem_annihilator.1 ((Ideal.eq_top_iff_one _).1 h)
        (Submodule.Quotient.mk φ) trivial
      rwa [one_smul] at this)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hann
    have htop : (⊤ : Submodule S (Module.Dual S M ⧸ D)) ≤ m • ⊤ := by
      rw [← (Submodule.range_mkQ D), LinearMap.range_eq_map, ← Submodule.map_smul'']
      refine le_trans (Submodule.map_mono (key m hm)) ?_
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
    obtain ⟨r, hr, hr'⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤ Module.Finite.fg_top htop
    have : r ∈ m := hle (Submodule.mem_annihilator.2 hr')
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using sub_mem this hr))
  choose ψ hψ using fun i ↦ show x i ∈ D from hD ▸ trivial
  refine ⟨g ∘ₗ LinearMap.pi ψ, ?_⟩
  ext y
  conv_rhs => rw [LinearMap.id_apply, show y = g (σ y) from (LinearMap.congr_fun hgσ y).symm]
  simp only [LinearMap.comp_apply]
  congr 1
  funext i
  exact LinearMap.congr_fun (hψ i) y

end Module

namespace ClassicalLanglands.Pencil

variable {R W V : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
  (a b : W →ₗ[R] V)

/-- The pencil `X a - b` on the affine line. -/
def affinePencil : R[X] ⊗[R] W →ₗ[R[X]] R[X] ⊗[R] V :=
  (X : R[X]) • a.baseChange R[X] - b.baseChange R[X]

/-- The pencil on a pure tensor. -/
theorem affinePencil_tmul (p : R[X]) (w : W) :
    affinePencil a b (p ⊗ₜ w) = (X * p) ⊗ₜ a w - p ⊗ₜ b w := by
  simp [affinePencil, smul_tmul']

universe u

variable {R : Type u} [CommRing R] {W V : Type*} [AddCommGroup W] [Module R W] [AddCommGroup V]
  [Module R V] [Module.Finite R W] [Module.Projective R W] [Module.Finite R V]
  [Module.Projective R V] (a b : W →ₗ[R] V)

omit [Module.Finite R V] in
/-- A pencil injective at every point of the affine line is a split injection. -/
theorem exists_retraction_pencil
    (hpt : ∀ (K : Type u) [Field K] [Algebra R K] (x : K),
      Function.Injective (x • a.baseChange K - b.baseChange K)) :
    ∃ r, r ∘ₗ affinePencil a b = LinearMap.id := by
  refine Module.exists_retraction_of_forall_maximal _ fun m hm ↦ ?_
  let : Field (R[X] ⧸ m) := Ideal.Quotient.field m
  let eW := AlgebraTensorModule.cancelBaseChange R R[X] (R[X] ⧸ m) (R[X] ⧸ m) W
  let eV := AlgebraTensorModule.cancelBaseChange R R[X] (R[X] ⧸ m) (R[X] ⧸ m) V
  let g : (R[X] ⧸ m) ⊗[R] W →ₗ[R[X] ⧸ m] (R[X] ⧸ m) ⊗[R] V :=
    Ideal.Quotient.mk m X • a.baseChange (R[X] ⧸ m) - b.baseChange (R[X] ⧸ m)
  have heq : ∀ z, g (eW z) = eV ((affinePencil a b).baseChange (R[X] ⧸ m) z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add z z' hz hz' => rw [map_add, map_add, map_add, map_add, hz, hz']
    | tmul c y =>
      induction y using TensorProduct.induction_on with
      | zero => rw [tmul_zero, map_zero, map_zero, map_zero, map_zero]
      | add y y' hy hy' => rw [tmul_add, map_add, map_add, map_add, map_add, hy, hy']
      | tmul p w =>
        simp only [eW, eV, g, LinearMap.baseChange_tmul, affinePencil_tmul, tmul_sub, map_sub,
          AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_tmul', smul_eq_mul]
        congr 2
        rw [mul_smul, ← Ideal.Quotient.algebraMap_eq]
        exact (Algebra.smul_def _ _).symm
  intro z z' hz
  exact eW.injective (hpt (R[X] ⧸ m) (Ideal.Quotient.mk m X)
    ((heq z).trans ((congrArg eV hz).trans (heq z').symm)))

/-- The cokernel of a pencil injective at every point of the affine line is finite projective. -/
theorem projective_cokernel
    (hpt : ∀ (K : Type u) [Field K] [Algebra R K] (x : K),
      Function.Injective (x • a.baseChange K - b.baseChange K)) :
    Module.Projective R[X] ((R[X] ⊗[R] V) ⧸ LinearMap.range (affinePencil a b)) ∧
      Module.Finite R[X] ((R[X] ⊗[R] V) ⧸ LinearMap.range (affinePencil a b)) := by
  obtain ⟨r, hr⟩ := exists_retraction_pencil a b hpt
  refine ⟨?_, inferInstance⟩
  let p := LinearMap.id - affinePencil a b ∘ₗ r
  have hp : LinearMap.range (affinePencil a b) ≤ LinearMap.ker p := by
    rintro _ ⟨w, rfl⟩
    have := LinearMap.congr_fun hr w
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    simp [p, this]
  refine Module.Projective.of_split ((LinearMap.range (affinePencil a b)).liftQ p hp)
    (LinearMap.range (affinePencil a b)).mkQ (LinearMap.ext fun z ↦ ?_)
  induction z using Submodule.Quotient.induction_on with
  | _ z => simp [p, Submodule.Quotient.mk_sub]

end ClassicalLanglands.Pencil

import Canon.Lemmas.ClassicalLanglands.Connection.KernelLocus
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.BaseChange
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.LocalRing.Module

/-!
# The ideal of the locus where a one-dimensional space of degree zero cycles extends

Let `C` be a bounded complex of flat modules in non-negative degrees with finitely generated
cohomology over a Noetherian local ring `R`, whose reduction has a one-dimensional space of cycles
in degree zero. There is a proper ideal `I` which kills every cycle in degree zero over every
`R`-algebra, while over `R ⧸ I` there is a cycle with non-zero reduction. For the Čech complex of a flat family of line bundles `V(I)` is the
seesaw subscheme at the point.

## Main results

* `LinearMap.exists_kernelLocus`: a map of finite free modules.
* `CochainComplex.exists_kernelLocus`: a complex.
-/

universe u

open TensorProduct CategoryTheory IsLocalRing
open scoped Matrix

noncomputable section

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The ideal of the locus where a map of finite free modules whose reduction has a
one-dimensional kernel keeps a kernel vector. -/
theorem LinearMap.exists_kernelLocus {P Q : Type u} [AddCommGroup P] [Module R P]
    [Module.Free R P] [Module.Finite R P] [AddCommGroup Q] [Module R Q] [Module.Free R Q]
    [Module.Finite R Q] (d : P →ₗ[R] Q) {v : ResidueField R ⊗[R] P} (hv : v ≠ 0)
    (hdv : d.baseChange (ResidueField R) v = 0)
    (hker : ∀ w, d.baseChange (ResidueField R) w = 0 → ∃ c : ResidueField R, w = c • v) :
    ∃ I : Ideal R, I ≤ IsLocalRing.maximalIdeal R ∧
      (∃ x : P, (1 : R ⧸ I) ⊗ₜ[R] d x = 0 ∧ (1 : ResidueField R) ⊗ₜ[R] x ≠ 0) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] P),
        d.baseChange S x = 0 → ∀ a ∈ I, a • x = 0 := by
  classical
  let b := Module.Free.chooseBasis R P
  let c := Module.Free.chooseBasis R Q
  let A := LinearMap.toMatrix b c d
  have hcoord : ∀ (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] P),
      ⇑((c.baseChange S).repr (d.baseChange S x)) =
        A.map (algebraMap R S) *ᵥ ⇑((b.baseChange S).repr x) := by
    intro S _ _ x
    rw [← LinearMap.toMatrix_mulVec_repr (b.baseChange S) (c.baseChange S)]
    congr 1
    ext a i
    simp [A, LinearMap.toMatrix_apply, Algebra.smul_def]
  have hzero : ∀ (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] P),
      d.baseChange S x = 0 → A.map (algebraMap R S) *ᵥ ⇑((b.baseChange S).repr x) = 0 := by
    intro S _ _ x hx
    rw [← hcoord, hx, map_zero]
    rfl
  -- normalise the kernel vector of the reduction at a coordinate `j`
  let v' := ⇑((b.baseChange (ResidueField R)).repr v)
  obtain ⟨j, hj⟩ : ∃ j, v' j ≠ 0 := by
    by_contra! h
    exact hv ((b.baseChange (ResidueField R)).repr.injective (by ext i; simpa [v'] using h i))
  choose u hu using fun i => IsLocalRing.residue_surjective (R := R) ((v' j)⁻¹ * v' i)
  have hv' : A.map (algebraMap R (ResidueField R)) *ᵥ v' = 0 := hzero (ResidueField R) v hdv
  have h₁ : ∃ w : _ → R, w j = 1 ∧ ∀ a, (A *ᵥ w) a ∈ IsLocalRing.maximalIdeal R := by
    refine ⟨Function.update u j 1, Function.update_self j 1 u, fun a => ?_⟩
    have hres : ∀ i, IsLocalRing.residue R (Function.update u j 1 i) = (v' j)⁻¹ * v' i := by
      intro i
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self, map_one, inv_mul_cancel₀ hj]
      · rw [Function.update_of_ne hij, hu]
    rw [← IsLocalRing.residue_eq_zero_iff]
    have h := congrFun hv' a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h ⊢
    rw [map_sum]
    simp only [map_mul, hres, mul_left_comm _ (v' j)⁻¹, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h
  have h₂ : ∀ w : _ → ResidueField R, A.map (residue R) *ᵥ w = 0 → w j = 0 → w = 0 := by
    intro w hw hwj
    let w₀ := (b.baseChange (ResidueField R)).repr.symm (Finsupp.equivFunOnFinite.symm w)
    have hw₀ : ⇑((b.baseChange (ResidueField R)).repr w₀) = w := by simp [w₀]
    obtain ⟨t, ht⟩ := hker w₀ ((c.baseChange (ResidueField R)).repr.injective (Finsupp.ext
      fun a => by
      rw [map_zero]
      exact (congrFun (hcoord (ResidueField R) w₀) a).trans (congrFun (hw₀.symm ▸ hw) a)))
    have hwi : ∀ i, w i = t * v' i := fun i => by
      rw [← hw₀, ht, map_smul]
      rfl
    have ht0 : t = 0 := by
      simpa [hwi, hj] using hwj
    funext i
    rw [hwi, ht0, zero_mul]
    rfl
  obtain ⟨I, w, -, hIm, hwj, hwI, hI⟩ := A.exists_kernelLocus j h₁ h₂
  refine ⟨I, hIm, ⟨∑ i, w i • b i, ?_, ?_⟩, fun S _ _ x hx a ha => ?_⟩
  · apply (c.baseChange (R ⧸ I)).repr.injective
    ext a
    rw [Module.Basis.baseChange_repr_tmul, map_zero, Finsupp.zero_apply, Algebra.smul_def,
      mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    have : c.repr (d (∑ i, w i • b i)) a = (A *ᵥ w) a := by
      simp [A, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, mul_comm]
    exact this ▸ hwI a
  · intro h
    have h' := DFunLike.congr_fun (congrArg (b.baseChange (ResidueField R)).repr h) j
    simp [hwj, Finsupp.single_apply] at h'
  · refine (b.baseChange S).repr.injective (Finsupp.ext fun i => ?_)
    rw [← algebraMap_smul S a x, map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.zero_apply]
    exact hI S (algebraMap R S) _ (hzero S x hx) a ha i

namespace CochainComplex

variable [IsNoetherianRing R]

/-- The ideal of the locus where a one-dimensional space of cycles in degree zero of the
reduction of a complex of flat modules extends. -/
theorem exists_kernelLocus (C : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) [C.IsStrictlyGE 0]
    [C.IsStrictlyLE n] (hflat : ∀ i, Module.Flat R (C.X i))
    (hfin : ∀ i, Module.Finite R (C.homology i)) {v : ResidueField R ⊗[R] C.X 0} (hv : v ≠ 0)
    (hdv : (C.d 0 1).hom.baseChange (ResidueField R) v = 0)
    (hker : ∀ w, (C.d 0 1).hom.baseChange (ResidueField R) w = 0 →
      ∃ c : ResidueField R, w = c • v) :
    ∃ I : Ideal R, I ≤ IsLocalRing.maximalIdeal R ∧
      (∃ x : C.X 0, (1 : R ⧸ I) ⊗ₜ[R] (C.d 0 1).hom x = 0 ∧ (1 : ResidueField R) ⊗ₜ[R] x ≠ 0) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] C.X 0),
        (C.d 0 1).hom.baseChange S x = 0 → ∀ a ∈ I, a • x = 0 := by
  obtain ⟨K, φ, _, _, hK, _⟩ := C.exists_finite_projective_quasiIso n hflat hfin
  let q := (φ.f 0).hom
  -- the model has the same cycles in degree zero over every algebra
  have hcycles : ∀ (S : Type u) [CommRing S] [Algebra R S],
      (∀ z : S ⊗[R] C.X 0, (C.d 0 1).hom.baseChange S z = 0 →
        ∃ x : S ⊗[R] K.X 0, (K.d 0 1).hom.baseChange S x = 0 ∧ q.baseChange S x = z) ∧
      ∀ x : S ⊗[R] K.X 0, (K.d 0 1).hom.baseChange S x = 0 → q.baseChange S x = 0 → x = 0 := by
    intro S _ hS
    obtain ⟨f, rfl⟩ : ∃ f : R →+* S, hS = f.toAlgebra :=
      ⟨algebraMap R S, Algebra.algebra_ext _ _ fun _ => rfl⟩
    have := quasiIso_map_extendScalars f φ n
      (fun i => have := (hK i).2; inferInstance) hflat
    let F := ModuleCat.extendScalars.{u, u, u} f
    have hzero : ∀ (L : CochainComplex (ModuleCat.{u} R) ℤ) [L.IsStrictlyGE 0]
        (y : ((F.mapHomologicalComplex _).obj L).X (-1)), y = 0 := fun L _ y =>
      @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
        (F.map_isZero (L.isZero_of_isStrictlyGE 0 (-1) (by norm_num)))) _ _
    obtain ⟨hsurj, hinj⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff
      ((F.mapHomologicalComplex _).map φ) (-1) 0 1 (by simp) (by simp)).1 inferInstance
    refine ⟨fun z hz => ?_, fun x hx hq => ?_⟩
    · obtain ⟨x, w, hx, e⟩ := hsurj z hz
      rw [hzero C w, map_zero, add_zero] at e
      exact ⟨x, hx, e.symm⟩
    · obtain ⟨y, hy⟩ := hinj x 0 hx (by rw [map_zero]; exact hq)
      rwa [hzero K y, map_zero] at hy
  have := (hK 0).1
  have := (hK 0).2
  have := (hK 1).1
  have := (hK 1).2
  have : Module.Free R (K.X 0) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R (K.X 1) := Module.free_of_flat_of_isLocalRing
  obtain ⟨v', hdv', rfl⟩ := (hcycles (ResidueField R)).1 v hdv
  have hcomm : ∀ (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] K.X 0),
      (C.d 0 1).hom.baseChange S (q.baseChange S x) =
        (φ.f 1).hom.baseChange S ((K.d 0 1).hom.baseChange S x) := by
    intro S _ _ x
    have e : (C.d 0 1).hom ∘ₗ q = (φ.f 1).hom ∘ₗ (K.d 0 1).hom :=
      congrArg ModuleCat.Hom.hom (φ.comm 0 1)
    exact (LinearMap.congr_fun (LinearMap.baseChange_comp (A := S) q (C.d 0 1).hom) x).symm.trans
      ((congrArg (fun l : K.X 0 →ₗ[R] C.X 1 => l.baseChange S x) e).trans
        (LinearMap.congr_fun (LinearMap.baseChange_comp (A := S) (K.d 0 1).hom (φ.f 1).hom) x))
  obtain ⟨I, hIm, ⟨x, hx, hx0⟩, hI⟩ := (K.d 0 1).hom.exists_kernelLocus (v := v')
    (fun h => hv (by rw [h, map_zero])) hdv' fun w hw => by
      obtain ⟨t, ht⟩ := hker (q.baseChange (ResidueField R) w) (by rw [hcomm, hw, map_zero])
      refine ⟨t, sub_eq_zero.1 ((hcycles (ResidueField R)).2 _ ?_ ?_)⟩
      · rw [map_sub, map_smul, hw, hdv', smul_zero, sub_zero]
      · rw [map_sub, map_smul, ht, sub_self]
  refine ⟨I, hIm, ⟨q x, ?_, fun h => hx0 ?_⟩, fun S _ _ z hz a ha => ?_⟩
  · have h := hcomm (R ⧸ I) (1 ⊗ₜ x)
    simp only [LinearMap.baseChange_tmul, hx, map_zero] at h
    exact h
  · refine (hcycles (ResidueField R)).2 _ ?_ (by rw [LinearMap.baseChange_tmul]; exact h)
    have h' := congrArg (LinearMap.rTensor (K.X 1)
      (Ideal.Quotient.factorₐ R hIm : R ⧸ I →ₐ[R] (ResidueField R)).toLinearMap) hx
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, map_zero] at h'
    exact h'
  · obtain ⟨y, hy, rfl⟩ := (hcycles S).1 z hz
    rw [← algebraMap_smul S a, ← map_smul, algebraMap_smul, hI S y hy a ha, map_zero]

end CochainComplex

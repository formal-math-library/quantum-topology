/-
Over a field, split up to homology is split on homology.
-/
import Canon.ChainFactorization.CalabiYau.Extended
import Canon.Lemmas.ChainFactorization.ClosedSector.Tensor
import Canon.Lemmas.ChainFactorization.DerivedExtension.Kunneth
import Canon.Lemmas.ChainFactorization.HomologySplit

/-!
# Künneth for functors on sequences of intervals

Over a field the comparison maps of such a functor induce bijections on the tensor products of
homologies, and being split up to homology passes along quasi-isomorphisms in both directions.

* `ChainFactorization.IntervalFunctor.exists_bijective_homologyProduct`: split on homology.
* `ChainFactorization.isHomologyIso_iff_of_quasiIso`: invariance under quasi-isomorphisms.
-/

universe w u v

noncomputable section

namespace ChainFactorization

open CategoryTheory
open scoped TensorProduct

variable {K : Type w} [Field K]

/-- A pairing of complexes and one quasi-isomorphic to it are quasi-isomorphisms together. -/
theorem isHomologyIso_iff_of_quasiIso {ι : Type u} (M N : ComplexFamily.{w, v} K ι) (a b c : ι)
    (φ : ∀ i, M.obj i →ₗ[K] N.obj i)
    (hdeg : ∀ {i p x}, x ∈ M.deg i p → φ i x ∈ N.deg i p)
    (hφ : ∀ i, IsHomologyIso (M.d i) (N.d i) (φ i))
    {g : M.obj a ⊗[K] M.obj b →ₗ[K] M.obj c} {g' : N.obj a ⊗[K] N.obj b →ₗ[K] N.obj c}
    (hg : g ∘ₗ tensorD M M a b = M.d c ∘ₗ g) (hg' : g' ∘ₗ tensorD N N a b = N.d c ∘ₗ g')
    (h : g' ∘ₗ TensorProduct.map (φ a) (φ b) = φ c ∘ₗ g) :
    IsHomologyIso (tensorD M M a b) (M.d c) g ↔ IsHomologyIso (tensorD N N a b) (N.d c) g' := by
  have hsq : ∀ (P : ComplexFamily.{w, v} K ι), degreeSign P a ∘ₗ degreeSign P a = LinearMap.id :=
    fun P => LinearMap.ext (degreeSign_degreeSign P a)
  have hanti : ∀ (P : ComplexFamily.{w, v} K ι),
      P.d a ∘ₗ degreeSign P a + degreeSign P a ∘ₗ P.d a = 0 := fun P =>
    LinearMap.ext fun x => by simp [degreeSign_d]
  have hsign : φ a ∘ₗ degreeSign M a = degreeSign N a ∘ₗ φ a := LinearMap.ext fun x => by
    let := M.decomposition a
    induction x using DirectSum.Decomposition.inductionOn (ℳ := M.deg a) with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous n y =>
      simp [degreeSign_apply M y.2, degreeSign_apply N (hdeg y.2), Units.smul_def]
  have hT : IsHomologyIso (tensorD M M a b) (tensorD N N a b) (TensorProduct.map (φ a) (φ b)) :=
    IsHomologyIso.tensorMap (LinearMap.ext M.d_d) (LinearMap.ext N.d_d) (LinearMap.ext M.d_d)
      (LinearMap.ext N.d_d) (hanti M) (hanti N) (hsq N) hsign (hφ a) (hφ b)
  constructor
  · intro hM
    exact IsHomologyIso.of_comp_right hg' hT (by rw [h]; exact hM.comp (hφ c))
  · intro hN
    exact IsHomologyIso.of_comp_left hg (hφ c) (by rw [← h]; exact hT.comp hN)

namespace IntervalFunctor

variable {Λ : Type u} (F : IntervalFunctor.{w, u, v} K Λ)

/-- Over a field the comparison map at two sequences induces a bijection from the tensor product
of the homologies to the homology at the concatenation: the classes of two cycles go to the class
of their product. -/
theorem exists_bijective_homologyProduct (α β : List (Λ × Λ)) :
    ∃ f : totalHomology (F.d α) ⊗[K] totalHomology (F.d β) →ₗ[K] totalHomology (F.d (α ++ β)),
      (∀ (x : LinearMap.ker (F.d α)) (y : LinearMap.ker (F.d β)),
        ∃ h : F.comparison α β ((x : F.obj α) ⊗ₜ (y : F.obj β)) ∈ LinearMap.ker (F.d (α ++ β)),
          f (Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y) =
            Submodule.Quotient.mk ⟨_, h⟩) ∧
      Function.Bijective f := by
  obtain ⟨i, i', hx, hy, hi, hi', hK⟩ := exists_kunneth F.toComplexFamily F.toComplexFamily α β
  have hc := hK.comp (F.isHomologyIso_comparison α β)
  have comm : ∀ t, F.d (α ++ β) (F.comparison α β t) =
      F.comparison α β (tensorD F.toComplexFamily F.toComplexFamily α β t) :=
    fun t => (LinearMap.congr_fun (F.isHomologyIso_comparison α β).1 t).symm
  have hG : ∀ t, (F.comparison α β ∘ₗ TensorProduct.map i i') t ∈
      LinearMap.ker (F.d (α ++ β)) := fun t => by
    rw [LinearMap.mem_ker]
    have := LinearMap.congr_fun hc.1 t
    simpa using this.symm
  refine ⟨_, fun x y => ?_, (DerivedExtension.isHomologyIso_zero_iff_bijective hG).1 hc⟩
  have hxy : F.comparison α β ((x : F.obj α) ⊗ₜ (y : F.obj β)) ∈
      LinearMap.ker (F.d (α ++ β)) := by
    rw [LinearMap.mem_ker, comm]
    simp [tensorD, LinearMap.mem_ker.1 x.2, LinearMap.mem_ker.1 y.2]
  refine ⟨hxy, (Submodule.Quotient.eq _).2 ?_⟩
  obtain ⟨u, hu⟩ := hx x
  obtain ⟨w, hw⟩ := hy y
  refine ⟨-F.comparison α β (u ⊗ₜ (y : F.obj β) +
    degreeSign F.toComplexFamily α (i (Submodule.Quotient.mk x)) ⊗ₜ w), ?_⟩
  have hs : F.d α (degreeSign F.toComplexFamily α (i (Submodule.Quotient.mk x))) = 0 := by
    have := degreeSign_d F.toComplexFamily α (i (Submodule.Quotient.mk x))
    rw [hi, map_zero] at this
    exact neg_eq_zero.1 this.symm
  rw [map_neg, comm]
  simp only [Submodule.subtype_apply, Submodule.coe_sub, LinearMap.codRestrict_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, map_add, tensorD, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.mem_ker.1 y.2, TensorProduct.tmul_zero, add_zero, hs,
    TensorProduct.zero_tmul, zero_add, degreeSign_degreeSign, ← hu, ← hw]
  rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, map_sub]
  abel

end IntervalFunctor

end ChainFactorization

end

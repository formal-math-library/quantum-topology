import Canon.Lemmas.ClassicalLanglands.PerfectComplex.BaseChange
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Maps

/-!
# The amplitude of a perfect complex

If a bounded above complex of finitely generated projective modules is exact above degree `d`
modulo every maximal ideal, its canonical truncation at `d` is again a complex of finitely
generated projective modules, and it computes the same cohomology.
-/

universe v u

open CategoryTheory Limits
open scoped TensorProduct

namespace Module

variable {R : Type u} [CommRing R]

/-- A map into a finitely generated module that is surjective modulo every maximal ideal is
surjective. -/
theorem surjective_of_forall_lTensor_quotient {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (f : M →ₗ[R] N)
    (h : ∀ m : Ideal R, m.IsMaximal → Function.Surjective (f.lTensor (R ⧸ m))) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  let Q := N ⧸ LinearMap.range f
  let I : Ideal R := Module.annihilator R Q
  have hI : I ≠ ⊤ := fun hI => hne <| by
    rw [eq_top_iff]
    intro y _
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    have h1 : (1 : R) ∈ I := hI ▸ Submodule.mem_top
    exact (one_smul R _).symm.trans (Module.mem_annihilator.mp h1 (Submodule.Quotient.mk y : Q))
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hI
  have hq : Function.Surjective ((LinearMap.range f).mkQ.lTensor (R ⧸ m)) :=
    LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
  have hzero : ∀ z : (R ⧸ m) ⊗[R] Q, z = 0 := fun z => by
    obtain ⟨y, rfl⟩ := hq z
    obtain ⟨x, rfl⟩ := h m hm y
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp]
    simp
  have htop : (⊤ : Submodule R Q) ≤ m • ⊤ := fun q _ => by
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    rw [← (TensorProduct.quotTensorEquivQuotSMul Q m).apply_symm_apply (Submodule.Quotient.mk q),
      hzero ((TensorProduct.quotTensorEquivQuotSMul Q m).symm _), map_zero]
  obtain ⟨r, hr, hrQ⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
    (⊤ : Submodule R Q) Module.Finite.fg_top htop
  have hrI : r ∈ m := hle (Module.mem_annihilator.mpr fun q => hrQ q trivial)
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by simpa using m.sub_mem hrI hr))

/-- The kernel of a surjection onto a projective module from a finitely generated projective one
is finitely generated projective. -/
theorem finite_projective_ker_of_surjective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Projective R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Module.Finite R (LinearMap.ker f) ∧ Module.Projective R (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hmem : ∀ x, ((LinearMap.id : M →ₗ[R] M) - s ∘ₗ f) x ∈ LinearMap.ker f := fun x => by
    have : f (s (f x)) = f x := LinearMap.congr_fun hs (f x)
    simp [this]
  let r : M →ₗ[R] LinearMap.ker f := LinearMap.codRestrict _ _ hmem
  have hr : r ∘ₗ (LinearMap.ker f).subtype = LinearMap.id := by
    ext x
    have : f x.1 = 0 := x.2
    simp [r, this]
  exact ⟨Module.Finite.of_surjective r fun x => ⟨x.1, LinearMap.congr_fun hr x⟩,
    Module.Projective.of_split _ r hr⟩

/-- The inclusion of the kernel of a surjection onto a projective module has a left inverse. -/
theorem exists_leftInverse_ker_subtype {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) :
    ∃ r : M →ₗ[R] LinearMap.ker f, r ∘ₗ (LinearMap.ker f).subtype = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hmem : ∀ x, ((LinearMap.id : M →ₗ[R] M) - s ∘ₗ f) x ∈ LinearMap.ker f := fun x => by
    have : f (s (f x)) = f x := LinearMap.congr_fun hs (f x)
    simp [this]
  refine ⟨LinearMap.codRestrict _ _ hmem, ?_⟩
  ext x
  have : f x.1 = 0 := x.2
  simp [this]

end Module

namespace CochainComplex

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{v} R) ℤ)

/-- If a bounded above complex of finitely generated projective modules is exact above degree
`d` modulo every maximal ideal, its cycles in every degree `≥ d` are finitely generated
projective and it is exact above `d`. -/
theorem finite_projective_ker_of_exact_quotient (n d : ℤ) [K.IsStrictlyLE n]
    (hK : ∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (hred : ∀ (m : Ideal R), m.IsMaximal → ∀ i, d ≤ i →
      Function.Exact ((K.d i (i + 1)).hom.lTensor (R ⧸ m))
        ((K.d (i + 1) (i + 1 + 1)).hom.lTensor (R ⧸ m)))
    (i : ℤ) (hi : d ≤ i) :
    (Module.Finite R (LinearMap.ker (K.d i (i + 1)).hom) ∧
        Module.Projective R (LinearMap.ker (K.d i (i + 1)).hom)) ∧
      Function.Exact (K.d i (i + 1)).hom (K.d (i + 1) (i + 1 + 1)).hom ∧
      ∃ r : K.X i →ₗ[R] LinearMap.ker (K.d i (i + 1)).hom,
        r ∘ₗ (LinearMap.ker (K.d i (i + 1)).hom).subtype = LinearMap.id := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n + 1 ≤ i + k := ⟨(n + 1 - i).toNat, by lia⟩
  induction k generalizing i with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE n i (by lia))
    have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE n (i + 1) (by lia))
    exact ⟨⟨inferInstance, inferInstance⟩, fun y => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
      fun _ => ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE n (i + 1 + 1) (by lia))
        |>.elim _ _⟩,
      0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    obtain ⟨⟨hfin, hproj⟩, -, r, hr⟩ := ih (i + 1) (by lia) (by lia)
    obtain ⟨_, _⟩ := hK i
    have hd : ∀ x, (K.d i (i + 1)).hom x ∈ LinearMap.ker (K.d (i + 1) (i + 1 + 1)).hom :=
      fun x => ConcreteCategory.congr_hom (K.d_comp_d i (i + 1) (i + 1 + 1)) x
    let ι := (LinearMap.ker (K.d (i + 1) (i + 1 + 1)).hom).subtype
    let p := LinearMap.codRestrict _ (K.d i (i + 1)).hom hd
    have hp : Function.Surjective p := by
      refine Module.surjective_of_forall_lTensor_quotient p fun m hm z => ?_
      have hz : (K.d (i + 1) (i + 1 + 1)).hom.lTensor (R ⧸ m) (ι.lTensor (R ⧸ m) z) = 0 := by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          show (K.d (i + 1) (i + 1 + 1)).hom ∘ₗ ι = 0 from LinearMap.ext fun x => x.2]
        simp
      obtain ⟨y, hy⟩ := (hred m hm i hi _).mp hz
      refine ⟨y, ?_⟩
      have hinj : Function.Injective (ι.lTensor (R ⧸ m)) := by
        refine Function.LeftInverse.injective (g := r.lTensor (R ⧸ m)) fun w => ?_
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id]
        rfl
      apply hinj
      rw [← hy, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      rfl
    have hker : LinearMap.ker p = LinearMap.ker (K.d i (i + 1)).hom :=
      LinearMap.ker_codRestrict ..
    rw [← hker]
    refine ⟨Module.finite_projective_ker_of_surjective p hp, fun y => ⟨fun hy => ?_, ?_⟩,
      Module.exists_leftInverse_ker_subtype p hp⟩
    · obtain ⟨x, hx⟩ := hp ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, rfl⟩
      exact hd x

/-- If a bounded above complex of finitely generated projective modules is exact above degree
`d` modulo every maximal ideal, it receives a quasi-isomorphism from a complex of finitely
generated projective modules that vanishes above `d`, with no new nonzero degrees below. -/
theorem exists_finite_projective_quasiIso_truncation (n a d : ℤ) [K.IsStrictlyLE n]
    [K.IsStrictlyGE a] (hK : ∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (hred : ∀ (m : Ideal R), m.IsMaximal → ∀ i, d ≤ i →
      Function.Exact ((K.d i (i + 1)).hom.lTensor (R ⧸ m))
        ((K.d (i + 1) (i + 1 + 1)).hom.lTensor (R ⧸ m))) :
    ∃ (L : CochainComplex (ModuleCat.{v} R) ℤ) (φ : L ⟶ K), L.IsStrictlyGE a ∧
      L.IsStrictlyLE d ∧ (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        QuasiIso φ := by
  let e := ComplexShape.embeddingUpIntLE d
  refine ⟨K.truncLE d, K.ιTruncLE d, inferInstance, inferInstance, fun i => ?_, ?_⟩
  · by_cases hi : ∃ j, e.f j = i
    · obtain ⟨j, rfl⟩ := hi
      by_cases hj : e.BoundaryLE j
      · obtain ⟨hfp, -, -⟩ := finite_projective_ker_of_exact_quotient K n d hK hred d le_rfl
        obtain rfl : j = 0 := (ComplexShape.boundaryLE_embeddingUpIntLE_iff d j).mp hj
        have e₀ : e.f 0 = d := by simp [e]
        have hd' : (ComplexShape.up ℤ).next (e.f 0) = d + 1 := by simp [e₀]
        have hfp' : Module.Finite R (LinearMap.ker (K.d (e.f 0) (d + 1)).hom) ∧
            Module.Projective R (LinearMap.ker (K.d (e.f 0) (d + 1)).hom) := by
          rw [e₀]; exact hfp
        let η : (K.truncLE d).X (e.f 0) ≅
            ModuleCat.of R (LinearMap.ker ((K.sc' (e.f 0 - 1) (e.f 0) (d + 1)).g).hom) :=
          HomologicalComplex.truncLEXIsoCycles K e rfl hj ≪≫
            K.cyclesIsoSc' (e.f 0 - 1) (e.f 0) (d + 1) (by simp) hd' ≪≫
              (K.sc' (e.f 0 - 1) (e.f 0) (d + 1)).moduleCatCyclesIso
        have hfin : Module.Finite R (ModuleCat.of R
            (LinearMap.ker ((K.sc' (e.f 0 - 1) (e.f 0) (d + 1)).g).hom)) := hfp'.1
        have hproj : Module.Projective R (ModuleCat.of R
            (LinearMap.ker ((K.sc' (e.f 0 - 1) (e.f 0) (d + 1)).g).hom)) := hfp'.2
        exact ⟨Module.Finite.equiv η.symm.toLinearEquiv,
          Module.Projective.of_equiv η.symm.toLinearEquiv⟩
      · obtain ⟨_, _⟩ := hK (e.f j)
        exact ⟨Module.Finite.equiv (HomologicalComplex.truncLEXIso K e rfl hj).symm.toLinearEquiv,
          Module.Projective.of_equiv (HomologicalComplex.truncLEXIso K e rfl hj).symm.toLinearEquiv⟩
    · have := ModuleCat.subsingleton_of_isZero
        ((K.truncLE d).isZero_X_of_isStrictlySupported e i (not_exists.mp hi))
      exact ⟨inferInstance, inferInstance⟩
  · refine (K.quasiIso_ιTruncLE_iff_isSupported e).mpr ?_
    change K.IsLE d
    rw [isLE_iff]
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by lia⟩
    rw [K.exactAt_iff' j (j + 1) (j + 1 + 1) (by simp) (by simp)]
    exact ModuleCat.shortComplex_exact _
      (finite_projective_ker_of_exact_quotient K n d hK hred j (by lia)).2.1

end CochainComplex

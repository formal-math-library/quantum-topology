import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.TrivialRadical
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# Complexes of infinite dimension for the cohomology of a finite variety

The traces on the terms of a complex of representations say nothing if the terms have infinite
dimension: for the Deligne–Lusztig variety of the trivial subgroup there is such a complex whose
traces are all zero (`exists_forall_trace_eq_zero`).
-/

noncomputable section

universe u v w

open CategoryTheory Limits HopfAlgebra

namespace ComplementaryLemmas.TrivialRadical

open DeligneLusztig

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The complex `W = W` in the degrees `0` and `1`. -/
abbrev identityComplex (W : A) : CochainComplex A ℤ :=
  HomologicalComplex.double (𝟙 W) (c := .up ℤ) (i₀ := 0) (i₁ := 1) rfl

theorem acyclic_identityComplex (W : A) : (identityComplex W).Acyclic := fun i => by
  have hd : IsIso ((identityComplex W).d 0 1) := by
    rw [HomologicalComplex.double_d (𝟙 W) (c := .up ℤ) (i₀ := 0) (i₁ := 1) rfl zero_ne_one]
    infer_instance
  have hz (a b : ℤ) (ha : a ≠ 0) : (identityComplex W).d a b = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (𝟙 W) (c := .up ℤ) (i₀ := 0) (i₁ := 1) rfl a b ha
  by_cases h0 : i = 0
  · subst h0
    rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
      ShortComplex.exact_iff_mono _ (hz _ _ (by simp))]
    exact hd.mono_of_iso
  by_cases h1 : i = 1
  · subst h1
    rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
      ShortComplex.exact_iff_epi _ (hz _ _ (by simp))]
    exact hd.epi_of_iso
  exact .of_isZero (HomologicalComplex.isZero_double_X (𝟙 W) (c := .up ℤ) (i₀ := 0) rfl i h0 h1)

theorem quasiIso_biprod_fst (K : CochainComplex A ℤ) {T : CochainComplex A ℤ} (hT : T.Acyclic) :
    QuasiIso (biprod.fst : K ⊞ T ⟶ K) where
  quasiIsoAt i := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    refine ⟨HomologicalComplex.homologyMap biprod.inl i, ?_, ?_⟩
    · have h := HomologicalComplex.homologyMap_id (K ⊞ T) i
      rw [← biprod.total, HomologicalComplex.homologyMap_add,
        HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
        (hT i).isZero_homology.eq_of_src (HomologicalComplex.homologyMap biprod.inr i) 0,
        comp_zero, add_zero] at h
      exact h
    · rw [← HomologicalComplex.homologyMap_comp, biprod.inl_fst, HomologicalComplex.homologyMap_id]

end Abelian

section Trace

variable {K : Type u} [Field K] {Γ : Type v} [Group Γ]

/-- The traces on the terms of `V ⊞ (W = W)` are zero for `W` of infinite dimension. -/
theorem trace_biprod_identityComplex (V W : Rep.{w} K Γ) (hW : ¬FiniteDimensional K W) (i : ℤ) :
    LinearMap.trace K
      (((HomologicalComplex.single _ (.up ℤ) 0).obj V ⊞ identityComplex W).X i) = 0 := by
  let S := (HomologicalComplex.single _ (.up ℤ) 0).obj V
  let T := identityComplex W
  have hT (m : W ⟶ T.X i) [IsIso m] : LinearMap.trace K ((S ⊞ T).X i) = 0 := by
    let m' := m ≫ (biprod.inr : T ⟶ S ⊞ T).f i
    exact dif_neg fun ⟨_, ⟨b⟩⟩ => hW <| by
      have := Module.Finite.of_basis b
      exact .of_injective m'.hom.toLinearMap ((Rep.mono_iff_injective m').1 inferInstance)
  by_cases h0 : i = 0
  · subst h0
    exact hT (HomologicalComplex.doubleXIso₀ (𝟙 W) rfl).inv
  by_cases h1 : i = 1
  · subst h1
    exact hT (HomologicalComplex.doubleXIso₁ (𝟙 W) rfl zero_ne_one).inv
  have h : IsZero ((S ⊞ T).X i) := ((biprod_isZero_iff _ _).2
    ⟨HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V i h0,
      HomologicalComplex.isZero_double_X (𝟙 W) (c := .up ℤ) (i₀ := 0) rfl i h0 h1⟩).of_iso
        (HomologicalComplex.biprodXIso S T i)
  have hx (x : (S ⊞ T).X i) : x = 0 := congrArg (fun f => f.hom x) (h.eq_of_src (𝟙 _) 0)
  refine LinearMap.ext fun f => ?_
  rw [show f = 0 from LinearMap.ext fun x => hx _, map_zero, map_zero]

end Trace

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (F : Points k H k →* Points k H k) {U L : Subgroup (Points k H k)}

/-- The cohomology can be computed by a complex with an acyclic summand. -/
theorem computesCohomology_biprod {hU : L ≤ Subgroup.normalizer (U : Set (Points k H k))}
    {Λ : Type u} [CommRing Λ] {C T : CochainComplex (Rep.{u} Λ (ActingGroup F L)) ℤ}
    (hC : ComputesCohomology F hU C) (hT : T.Acyclic) : ComputesCohomology F hU (C ⊞ T) := by
  obtain ⟨hΛ, Y, j, f, hj, hf, I, h, hjf, hh⟩ := hC
  have := quasiIso_biprod_fst C hT
  let M := Rep.toModuleMonoidAlgebra.{u} (k := Λ) (G := ActingGroup F L)
  have : M.Additive := Functor.additive_of_preserves_binary_products M
  let b : toModules (C ⊞ T) ⟶ toModules C := (M.mapHomologicalComplex (.up ℤ)).map biprod.fst
  have hb : QuasiIso b := HomologicalComplex.quasiIso_map_of_preservesHomology biprod.fst M
  exact ⟨hΛ, Y, j, f, hj, hf, I, b ≫ h, hjf, quasiIso_comp b h⟩

/-- For the variety of the trivial subgroup there is a complex for the cohomology whose traces are
all zero. -/
theorem exists_forall_trace_eq_zero [IsSepClosed k] [Finite (F.eqLocus (MonoidHom.id _))]
    (hU : L ≤ Subgroup.normalizer ((⊥ : Subgroup (Points k H k)) : Set (Points k H k)))
    {K : Type u} [Field K] (hK : ∃ ℓ n : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 ∧ (ℓ : K) ^ n = 0) :
    ∃ C : CochainComplex (Rep.{u} K (ActingGroup F L)) ℤ, ComputesCohomology F hU C ∧
      ∀ i, LinearMap.trace K (C.X i) = 0 :=
  let W : Rep.{u} K (ActingGroup F L) := Rep.trivial K _ (ℕ →₀ K)
  have hW : ¬FiniteDimensional K W := fun _ => not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := ℕ)))
  ⟨_, computesCohomology_biprod F (computesCohomology_pointRep F hU K hK)
    (acyclic_identityComplex W), trace_biprod_identityComplex _ W hW⟩

end ComplementaryLemmas.TrivialRadical

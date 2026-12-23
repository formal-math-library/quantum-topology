import Canon.Lemmas.ComplementaryLemmas.LefschetzCharacter.AlternatingSum
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# The Lefschetz character of a complex of representations

For a bounded complex of finite dimensional representations of `Γ`, the alternating sum of the
traces of `γ ∈ Γ` on the terms depends only on the cohomology.
-/

noncomputable section

open CategoryTheory Limits

universe u v w

namespace ComplementaryLemmas.AlternatingSum

variable {K : Type u} [Field K] {Γ : Type v} [Group Γ]

/-- The trace of a group element is additive on short exact sequences of representations. -/
theorem trace_of_shortExact {S : ShortComplex (Rep.{w} K Γ)} (hS : S.ShortExact)
    [FiniteDimensional K S.X₂] (γ : Γ) : LinearMap.trace K S.X₂ (S.X₂.ρ γ) =
      LinearMap.trace K S.X₁ (S.X₁.ρ γ) + LinearMap.trace K S.X₃ (S.X₃.ρ γ) := by
  let σ := (hS.map_of_exact (forget₂ (Rep.{w} K Γ) (ModuleCat.{w} K))).splittingOfProjective
  let f : S.X₁ →ₗ[K] S.X₂ := S.f.hom.toLinearMap
  let g : S.X₂ →ₗ[K] S.X₃ := S.g.hom.toLinearMap
  let r : S.X₂ →ₗ[K] S.X₁ := σ.r.hom
  let s : S.X₃ →ₗ[K] S.X₂ := σ.s.hom
  have hrf : r ∘ₗ f = LinearMap.id := congrArg ModuleCat.Hom.hom σ.f_r
  have hgs : g ∘ₗ s = LinearMap.id := congrArg ModuleCat.Hom.hom σ.s_g
  have hid : f ∘ₗ r + s ∘ₗ g = LinearMap.id := congrArg ModuleCat.Hom.hom σ.id
  have hf : S.X₂.ρ γ ∘ₗ f = f ∘ₗ S.X₁.ρ γ := (S.f.hom.isIntertwining' γ).symm
  have hg : g ∘ₗ S.X₂.ρ γ = S.X₃.ρ γ ∘ₗ g := S.g.hom.isIntertwining' γ
  have : FiniteDimensional K S.X₁ := Module.Finite.of_injective f
    (Function.LeftInverse.injective (g := r) (LinearMap.congr_fun hrf))
  have : FiniteDimensional K S.X₃ := Module.Finite.of_surjective g
    (Function.RightInverse.surjective (g := s) (LinearMap.congr_fun hgs))
  rw [← LinearMap.comp_id (S.X₂.ρ γ), ← hid, LinearMap.comp_add, map_add, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' g, hf,
    ← LinearMap.comp_assoc, hrf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hgs,
    LinearMap.id_comp, LinearMap.comp_id]

instance : ObjectProperty.IsClosedUnderSubobjects fun V : Rep.{w} K Γ => FiniteDimensional K V where
  prop_of_mono f _ _ :=
    Module.Finite.of_injective f.hom.toLinearMap ((Rep.mono_iff_injective f).1 inferInstance)

/-- The Lefschetz character of a complex is that of its cohomology. -/
theorem finsum_trace_eq_finsum_homology {C : CochainComplex (Rep.{w} K Γ) ℤ}
    (hC : ∀ i, FiniteDimensional K (C.X i)) (hC' : {i | ¬IsZero (C.X i)}.Finite) (γ : Γ) :
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : K) * LinearMap.trace K (C.X i) ((C.X i).ρ γ) =
      ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : K) *
        LinearMap.trace K (C.homology i) ((C.homology i).ρ γ) := by
  have h := finsum_eq_finsum_homology (P := fun V : Rep.{w} K Γ => FiniteDimensional K V)
    (t := fun V => LinearMap.trace K V (V.ρ γ))
    (fun S hS (h : FiniteDimensional K S.X₂) => trace_of_shortExact hS γ) C hC hC'
  simpa only [zsmul_eq_mul] using h

theorem trace_eq_of_iso {V W : Rep.{w} K Γ} (e : V ≅ W) (γ : Γ) :
    LinearMap.trace K V (V.ρ γ) = LinearMap.trace K W (W.ρ γ) := by
  let f := Representation.equivOfIso e
  have h : f.toLinearEquiv.conj (V.ρ γ) = W.ρ γ := LinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := f.toLinearEquiv.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (f.isIntertwining' γ) v
  rw [← h, LinearMap.trace_conj']

/-- Complexes of representations that are quasi-isomorphic to the same complex of modules over the
group ring have the same cohomology. -/
theorem nonempty_homology_iso {Λ Γ : Type u} [CommRing Λ] [Group Γ]
    {C D : CochainComplex (Rep.{u} Λ Γ) ℤ}
    {E : CochainComplex (ModuleCat.{u} (MonoidAlgebra Λ Γ)) ℤ}
    (f : (Rep.toModuleMonoidAlgebra.{u}.mapHomologicalComplex (.up ℤ)).obj C ⟶ E)
    (g : (Rep.toModuleMonoidAlgebra.{u}.mapHomologicalComplex (.up ℤ)).obj D ⟶ E)
    (hf : QuasiIso f) (hg : QuasiIso g) (i : ℤ) : Nonempty (C.homology i ≅ D.homology i) :=
  let F := Rep.toModuleMonoidAlgebra.{u} (k := Λ) (G := Γ)
  ⟨F.preimageIso (((C.sc i).mapHomologyIso F).symm ≪≫ isoOfQuasiIsoAt f i ≪≫
    (isoOfQuasiIsoAt g i).symm ≪≫ (D.sc i).mapHomologyIso F)⟩

/-- Complexes with the same cohomology have the same Lefschetz character. -/
theorem finsum_trace_eq_of_homology {C D : CochainComplex (Rep.{w} K Γ) ℤ}
    (hC : ∀ i, FiniteDimensional K (C.X i)) (hC' : {i | ¬IsZero (C.X i)}.Finite)
    (hD : ∀ i, FiniteDimensional K (D.X i)) (hD' : {i | ¬IsZero (D.X i)}.Finite)
    (e : ∀ i, Nonempty (C.homology i ≅ D.homology i)) (γ : Γ) :
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : K) * LinearMap.trace K (C.X i) ((C.X i).ρ γ) =
      ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : K) * LinearMap.trace K (D.X i) ((D.X i).ρ γ) := by
  rw [finsum_trace_eq_finsum_homology hC hC', finsum_trace_eq_finsum_homology hD hD']
  exact finsum_congr fun i => congrArg _ (trace_eq_of_iso (e i).some γ)

theorem trace_of_isZero {V : Rep.{w} K Γ} (hV : IsZero V) (γ : Γ) :
    LinearMap.trace K V (V.ρ γ) = 0 := by
  have h (v : V) : v = 0 := congrArg (fun f : V ⟶ V => f.hom v) (hV.eq_of_src (𝟙 V) 0)
  rw [show V.ρ γ = 0 from LinearMap.ext fun v => h _, map_zero]

/-- The Lefschetz character of a representation in degree `0` is its character. -/
theorem finsum_trace_single (V : Rep.{w} K Γ) (γ : Γ) :
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : K) *
      LinearMap.trace K (((HomologicalComplex.single _ (.up ℤ) 0).obj V).X i)
        ((((HomologicalComplex.single _ (.up ℤ) 0).obj V).X i).ρ γ) =
      LinearMap.trace K V (V.ρ γ) := by
  rw [finsum_eq_single _ 0 fun i hi => ?_]
  · rw [trace_eq_of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 V)]
    simp
  · rw [trace_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi), mul_zero]

/-- The trace on a finite permutation module is the number of fixed points. -/
theorem trace_ofMulAction {Ω : Type*} [Finite Ω] [MulAction Γ Ω] (γ : Γ) :
    LinearMap.trace K _ (Representation.ofMulAction K Γ Ω γ) =
      Nat.card {ω : Ω // γ • ω = ω} := by
  classical
  cases nonempty_fintype Ω
  let b : Module.Basis Ω K (MonoidAlgebra K Ω) := .ofRepr (MonoidAlgebra.coeffLinearEquiv K)
  have hb (ω : Ω) : b ω = MonoidAlgebra.single ω 1 := rfl
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, Representation.ofMulAction_single]
  change (MonoidAlgebra.single (γ • ω) (1 : K)).coeff ω = _
  simp [Finsupp.single_apply]

end ComplementaryLemmas.AlternatingSum

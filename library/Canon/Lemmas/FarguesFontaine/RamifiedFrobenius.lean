import Canon.AlgebraicGeometry.FarguesFontaine.Construction
import Canon.Lemmas.AdicSpace.AdicTopology

/-!
# The Frobenius of the ramified Witt vectors on `π` and on Teichmüller lifts

`RamifiedWittVector.frobenius` fixes the coefficient ring, raises Teichmüller lifts to the `q`-th
power and, together with its inverse, is continuous for the `(π, [ϖ])`-adic topology.
-/

noncomputable section

open TensorProduct WittVector

namespace FarguesFontaine.RamifiedWittVector

variable (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] [Fintype k₀] [CharP k₀ p] (O : Type)
  [CommRing O] [Algebra (WittVector p k₀) O] (π : O) (R : Type) [CommRing R] [Algebra k₀ R]
  [PerfectRing R p]

attribute [local instance] WittVector.algebraOfAlgebra

/-- The coefficient map `O → W_O(R)`. -/
abbrev coeffHom : O →+* RamifiedWittVector p k₀ O π R :=
  (algebraMap (O ⊗[WittVector p k₀] WittVector p R) (RamifiedWittVector p k₀ O π R)).comp
    Algebra.TensorProduct.includeLeftRingHom

/-- The Frobenius on a pure tensor. -/
theorem frobenius_algebraMap (s : O ⊗[WittVector p k₀] WittVector p R) :
    FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R (algebraMap _ _ s) =
      algebraMap _ _ (Algebra.TensorProduct.map (AlgHom.id (WittVector p k₀) O)
        (WittVector.frobeniusAlgHom p (k₀ := k₀) (R := R)) s) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  simp only [FarguesFontaine.RamifiedWittVector.frobenius, RingEquiv.ofRingHom_apply]
  refine (AdicCompletion.evalₐ_liftRingHom _ _ _ _ _).trans ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]

/-- The Frobenius fixes the coefficients. -/
theorem frobenius_coeffHom (a : O) :
    FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R (coeffHom p k₀ O π R a) =
      coeffHom p k₀ O π R a := by
  have e : coeffHom p k₀ O π R a = algebraMap (O ⊗[WittVector p k₀] WittVector p R)
      (RamifiedWittVector p k₀ O π R) (a ⊗ₜ 1) := rfl
  rw [e, frobenius_algebraMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- The Frobenius raises a Teichmüller lift to the power `q`. -/
theorem frobenius_teichmuller (x : R) :
    FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R
        (WittVector.RamifiedWittVector.teichmuller p k₀ O π R x) =
      WittVector.RamifiedWittVector.teichmuller p k₀ O π R x ^ Fintype.card k₀ := by
  rw [← map_pow]
  show FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R
      (algebraMap _ _ ((1 : O) ⊗ₜ[WittVector p k₀] WittVector.teichmuller p x)) =
    algebraMap _ _ ((1 : O) ⊗ₜ[WittVector p k₀] WittVector.teichmuller p (x ^ Fintype.card k₀))
  rw [frobenius_algebraMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  congr 2
  exact WittVector.map_teichmuller p _ x

/-- The ideal `(π, [ϖ])`. -/
abbrev definingIdeal (ϖ : R) : Ideal (RamifiedWittVector p k₀ O π R) :=
  Ideal.span {coeffHom p k₀ O π R π, WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ}

/-- The element `π[ϖ]`. -/
abbrev puncture (ϖ : R) : RamifiedWittVector p k₀ O π R :=
  coeffHom p k₀ O π R π * WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ

/-- The Frobenius does not change the radical of `(π[ϖ])`. -/
theorem radical_frobenius_puncture (ϖ : R) :
    (Ideal.span {FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R
        (puncture p k₀ O π R ϖ)}).radical =
      (Ideal.span {puncture p k₀ O π R ϖ}).radical := by
  have hq : 0 < Fintype.card k₀ := Fintype.card_pos
  have h : FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R (puncture p k₀ O π R ϖ) =
      coeffHom p k₀ O π R π *
        WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ ^ Fintype.card k₀ := by
    rw [puncture, map_mul, frobenius_coeffHom, frobenius_teichmuller]
  apply le_antisymm <;> refine (Ideal.radical_isRadical _).radical_le_iff.2
    ((Ideal.span_singleton_le_iff_mem _).2 ?_) <;> rw [h]
  · refine Ideal.le_radical (Ideal.mem_span_singleton'.2
      ⟨WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ ^ (Fintype.card k₀ - 1), ?_⟩)
    rw [puncture, mul_left_comm, ← pow_succ, Nat.sub_add_cancel hq]
  · refine ⟨Fintype.card k₀, Ideal.mem_span_singleton'.2
      ⟨coeffHom p k₀ O π R π ^ (Fintype.card k₀ - 1), ?_⟩⟩
    rw [puncture, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hq, mul_pow]

/-- A ring automorphism that maps `(π, [ϖ])` into its radical is continuous. -/
theorem continuous_of_map_le {A : Type} [CommRing A] {J : Ideal A} (hJ : J.FG) (G : A ≃+* A)
    (hG : J.map (G : A →+* A) ≤ J.radical) : @Continuous A A J.adicTopology J.adicTopology G := by
  let := J.adicTopology
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hG (Ideal.FG.map hJ (G : A →+* A))
  refine continuous_iff_continuousAt.2 fun a =>
    ((J.hasBasis_nhds_adic a).tendsto_iff (J.hasBasis_nhds_adic _)).2 fun n _ =>
      ⟨k * n, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨G y, Ideal.pow_right_mono hk n ?_, (map_add _ _ _).symm⟩
  rw [← pow_mul, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hy

/-- The Frobenius is continuous for the `(π, [ϖ])`-adic topology. -/
theorem continuous_frobenius (ϖ : R) :
    @Continuous _ _ (definingIdeal p k₀ O π R ϖ).adicTopology
      (definingIdeal p k₀ O π R ϖ).adicTopology
      (FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R) := by
  refine continuous_of_map_le (Submodule.fg_span (Set.toFinite _))
    (FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R)
    (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_))
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    RingEquiv.coe_toRingHom, frobenius_coeffHom,
    frobenius_teichmuller]
  refine ⟨Ideal.le_radical ?_, Ideal.le_radical ?_⟩
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _
      Fintype.card_pos

/-- The inverse of the Frobenius is continuous for the `(π, [ϖ])`-adic topology. -/
theorem continuous_frobenius_symm (ϖ : R) :
    @Continuous _ _ (definingIdeal p k₀ O π R ϖ).adicTopology
      (definingIdeal p k₀ O π R ϖ).adicTopology
      (FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R).symm := by
  obtain ⟨n, -, hqn⟩ := FiniteField.card k₀ p
  have hb := (PerfectRing.bijective_frobenius (R := R) (p := p)).iterate n
  rw [pow_iterate] at hb
  obtain ⟨r, hr⟩ := hb.2 ϖ
  have hr' : r ^ Fintype.card k₀ = ϖ := by rw [← hr]; simp [hqn]
  refine continuous_of_map_le (Submodule.fg_span (Set.toFinite _))
    (FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R).symm
    (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_))
  rintro _ (rfl | rfl)
  · refine Ideal.le_radical (I := definingIdeal p k₀ O π R ϖ) ?_
    show (FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R).symm _ ∈ _
    rw [(RingEquiv.symm_apply_eq _).2 (frobenius_coeffHom p k₀ O π R π).symm]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · show (FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R).symm _ ∈
      (definingIdeal p k₀ O π R ϖ).radical
    have h1 : (FarguesFontaine.RamifiedWittVector.frobenius p k₀ O π R).symm
        (WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ) =
          WittVector.RamifiedWittVector.teichmuller p k₀ O π R r :=
      (RingEquiv.symm_apply_eq _).2 (by rw [frobenius_teichmuller, ← map_pow, hr'])
    rw [h1]
    exact ⟨Fintype.card k₀, by
      rw [← map_pow, hr']; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩

end FarguesFontaine.RamifiedWittVector

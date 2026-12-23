import Canon.Lemmas.ComplementaryLemmas.EtalePoint.CompactSupport
import Canon.Lemmas.ComplementaryLemmas.EtalePoint.Completion
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.FiniteVariety
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.WholeGroup
import Canon.Lemmas.ComplementaryLemmas.LefschetzCharacter.Representation

/-!
# The cohomology of the Deligne–Lusztig variety of the trivial subgroup

For `U = 1` the Deligne–Lusztig variety is the finite set `G^F`, and its quotient by `G^F × L^F` is
a point. The permutation module of `G^F × (L^F)ᵒᵖ` on `G^F` in degree `0` computes its cohomology
(`computesCohomology_pointRep`). Every complex that does so has this module as its cohomology
(`nonempty_homology_zero_iso`) and the character `(g, l) ↦ #{x ∈ G^F | g x l = x}`
(`finsum_trace_eq_deligneLusztigTrace`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry HopfAlgebra

namespace ComplementaryLemmas.TrivialRadical

open DeligneLusztig FiniteVariety

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (F : Points k H k →* Points k H k) {L : Subgroup (Points k H k)}
  (hU : L ≤ Subgroup.normalizer ((⊥ : Subgroup (Points k H k)) : Set (Points k H k)))

theorem quotientRing_bot : quotientRing F hU = ⊥ :=
  quotientRing_eq_bot F hU ⟨1, (mem_deligneLusztigVariety_bot F).2 (map_one F)⟩ fun y =>
    ⟨(⟨y, (mem_deligneLusztigVariety_bot F).1 y.2⟩, 1), (mul_one _).trans (mul_one _)⟩

/-- The quotient of the variety is a point. -/
instance isIso_structureMap :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (quotientRing F hU)))) := by
  let x : F.deligneLusztigVariety ⊥ := ⟨1, (mem_deligneLusztigVariety_bot F).2 (map_one F)⟩
  have : Nontrivial (VarietyRing F (⊥ : Subgroup (Points k H k))) :=
    (eval x).toRingHom.domain_nontrivial
  have : IsIso (CommRingCat.ofHom (algebraMap k (quotientRing F hU))) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨RingHom.injective _, fun a => ?_⟩
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 ((quotientRing_bot F hU).le a.2)
    exact ⟨c, Subtype.ext hc⟩
  infer_instance

instance [Finite (F.eqLocus (MonoidHom.id _))] : Finite (F.deligneLusztigVariety ⊥) :=
  .of_equiv (F.eqLocus (MonoidHom.id _))
    (Equiv.subtypeEquivRight fun _ => (mem_deligneLusztigVariety_bot F).symm)

/-- The permutation module of `G^F × (L^F)ᵒᵖ` on `G^F`. -/
def pointRep (Λ : Type u) [CommRing Λ] : Rep.{u} Λ (ActingGroup F L) :=
  letI := varietyAction F hU
  Rep.ofMulAction Λ (ActingGroup F L) (F.deligneLusztigVariety ⊥)

variable [Finite (F.eqLocus (MonoidHom.id _))] (Λ : Type u) [CommRing Λ]

theorem isPermutationComplex_pointRep : IsPermutationComplex F ⊥ L
    ((HomologicalComplex.single _ (.up ℤ) 0).obj (pointRep F hU Λ)) := by
  let _ := varietyAction F hU
  refine ⟨⟨0, fun i hi => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩, fun i =>
    ⟨F.deligneLusztigVariety ⊥, inferInstance, inferInstance,
      fun x => ⟨x, x.2, fun γ => Subtype.ext_iff⟩, ?_⟩⟩
  by_cases hi : i = 0
  · subst hi
    exact ⟨.ofIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _)⟩
  · exact ⟨⟨0, 0, (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _⟩⟩

variable [IsSepClosed k]

attribute [local instance] hasLeftKanExtension_of_isOpenImmersion in
theorem exists_quasiIso_pointRep {Y : Scheme.{u}} (j : Spec (.of (quotientRing F hU)) ⟶ Y)
    [IsIso j] (f : Y ⟶ Spec (.of k)) [IsCompletion j f] (I : InjectiveResolution
      ((j.etaleExtensionByZero _).obj (EquivariantImage.sheaf (quotientMap F hU) (deck F hU) Λ))) :
    ∃ h : toModules ((HomologicalComplex.single _ (.up ℤ) 0).obj (pointRep F hU Λ)) ⟶
      j.compactSupportSectionsComplex f I, QuasiIso h := by
  let e := asIso (Spec.map (CommRingCat.ofHom (algebraMap k (quotientRing F hU))))
  let M := Rep.toModuleMonoidAlgebra.{u} (k := Λ) (G := ActingGroup F L)
  obtain ⟨h, hh⟩ := EtalePoint.exists_quasiIso_compactSupport e.symm j f
    (EquivariantImage.presheaf (quotientMap F hU) (deck F hU) Λ ⋙ M) I
  let b : toModules ((HomologicalComplex.single _ (.up ℤ) 0).obj (pointRep F hU Λ)) ≅
      (HomologicalComplex.single _ (.up ℤ) 0).obj _ :=
    (HomologicalComplex.singleMapHomologicalComplex M (.up ℤ) 0).app _ ≪≫
      (HomologicalComplex.single _ (.up ℤ) 0).mapIso (M.mapIso (sectionsIso F hU Λ))
  exact ⟨b.hom ≫ h, quasiIso_comp b.hom h⟩

/-- The permutation module computes the cohomology of the variety. -/
theorem computesCohomology_pointRep (hΛ : ∃ ℓ n : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 ∧ (ℓ : Λ) ^ n = 0) :
    ComputesCohomology F hU
      ((HomologicalComplex.single _ (.up ℤ) 0).obj (pointRep F hU Λ)) := by
  let Q := Spec (.of (quotientRing F hU))
  let f : Q ⟶ _ := Spec.map (CommRingCat.ofHom (algebraMap k (quotientRing F hU)))
  have : IsCompletion (𝟙 Q) f :=
    ⟨inferInstance, EtalePoint.isCompleteVariety_of_isIso f, Function.surjective_id.denseRange⟩
  let _ := hasLeftKanExtension_of_isOpenImmersion (𝟙 Q)
    (A := ModuleCat.{u} (MonoidAlgebra Λ (ActingGroup F L)))
  let I := InjectiveResolution.of ((Scheme.Hom.etaleExtensionByZero _ (𝟙 Q)).obj
    (EquivariantImage.sheaf (quotientMap F hU) (deck F hU) Λ))
  obtain ⟨h, hh⟩ := exists_quasiIso_pointRep F hU Λ (𝟙 Q) f I
  exact ⟨hΛ, Q, 𝟙 Q, f, inferInstance, this, I, h, Category.id_comp _, hh⟩

section Cohomology

variable {Λ F hU} {C : CochainComplex (Rep.{u} Λ (ActingGroup F L)) ℤ}
  (hC : ComputesCohomology F hU C)

include hC

theorem nonempty_homology_iso (i : ℤ) : Nonempty (C.homology i ≅
    ((HomologicalComplex.single _ (.up ℤ) 0).obj (pointRep F hU Λ)).homology i) := by
  obtain ⟨-, Y, j, f, _, _, I, h, hj, hh⟩ := hC
  have : IsIso (j ≫ f) := by
    rw [hj]
    infer_instance
  have := EtalePoint.isIso_of_isCompletion j f
  have hI := exists_quasiIso_pointRep F hU Λ j f I
  obtain ⟨h', hh'⟩ := hI
  exact AlternatingSum.nonempty_homology_iso h h' hh hh' i

/-- The cohomology of the variety in degree `0` is the permutation module. -/
theorem nonempty_homology_zero_iso : Nonempty (C.homology 0 ≅ pointRep F hU Λ) :=
  (nonempty_homology_iso hC 0).map fun e =>
    e ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _

/-- The variety has no cohomology in the other degrees. -/
theorem isZero_homology {i : ℤ} (hi : i ≠ 0) : IsZero (C.homology i) :=
  (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi).of_iso
    (nonempty_homology_iso hC i).some

end Cohomology

omit [Finite (F.eqLocus (MonoidHom.id _))] [IsSepClosed k] in
theorem finite_of_isPermutationComplex {K : Type u} [Field K] {U : Subgroup (Points k H k)}
    {C : CochainComplex (Rep.{u} K (ActingGroup F L)) ℤ} (hC : IsPermutationComplex F U L C) :
    (∀ i, FiniteDimensional K (C.X i)) ∧ {i | ¬IsZero (C.X i)}.Finite := by
  obtain ⟨⟨n, hn⟩, h⟩ := hC
  refine ⟨fun i => ?_, (Set.finite_Icc 0 (n : ℤ)).subset fun i hi => ?_⟩
  · obtain ⟨Ω, _, _, -, ⟨r⟩⟩ := h i
    have : FiniteDimensional K (Rep.ofMulAction K (ActingGroup F L) Ω) :=
      Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv K).symm
    exact .of_injective r.i.hom.toLinearMap ((Rep.mono_iff_injective r.i).1 inferInstance)
  · by_contra h0
    exact hi (hn i (by rw [Set.mem_Icc] at h0; lia))

/-- Every complex for the cohomology of the variety has the character
`(g, l) ↦ #{x ∈ G^F | g x l = x}`. -/
theorem finsum_trace_eq_deligneLusztigTrace {K : Type u} [Field K]
    {C : CochainComplex (Rep.{u} K (ActingGroup F L)) ℤ} (hC : IsPermutationComplex F ⊥ L C)
    (hC' : ComputesCohomology F hU C) (γ : ActingGroup F L) :
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : K) * LinearMap.trace K (C.X i) ((C.X i).ρ γ) =
      ((deligneLusztigTrace F ⊥ (γ.1 : Points k H k)
        (γ.2.unop : F.eqLocus (MonoidHom.id _)) : ℤ) : K) := by
  have hC := finite_of_isPermutationComplex F hC
  have hV := finite_of_isPermutationComplex F (isPermutationComplex_pointRep F hU K)
  rw [AlternatingSum.finsum_trace_eq_of_homology hC.1 hC.2 hV.1 hV.2 (nonempty_homology_iso hC'),
    AlternatingSum.finsum_trace_single]
  let _ := varietyAction F hU
  refine (AlternatingSum.trace_ofMulAction γ).trans ?_
  rw [deligneLusztigTrace_bot, Int.cast_natCast]
  congr 1
  exact Nat.card_congr
    { toFun x := ⟨x.1, (mem_deligneLusztigVariety_bot F).1 x.1.2, Subtype.ext_iff.1 x.2⟩
      invFun x := ⟨⟨x, (mem_deligneLusztigVariety_bot F).2 x.2.1⟩, Subtype.ext x.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end ComplementaryLemmas.TrivialRadical

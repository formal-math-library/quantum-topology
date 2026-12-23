import Canon.Lemmas.ComplementaryLemmas.Automorphic.CharacterRepresentation
import Canon.Lemmas.ComplementaryLemmas.Automorphic.IdempotentFinite
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Unitary characters are automorphic

A unitary character `χ ψ` of `G(𝔸) = G(F_∞) × G(𝔸^∞)` that is trivial on `G(F)` and on `A_G` is an
automorphic form, and its one-dimensional module is an automorphic representation. It is cuspidal
when `G` has no proper parabolic subgroups, as for `G = GL_1`.

## Main results

* `ComplementaryLemmas.isAutomorphicForm_characterFunction`: the character is an automorphic form.
* `ComplementaryLemmas.isAutomorphicRepresentation_character`: its module over the global Hecke algebra is
  an automorphic representation, for finite `K_∞`.
* `ComplementaryLemmas.isAutomorphicGKRepresentation_character`,
  `ComplementaryLemmas.isCuspidalAutomorphicRepresentation_character`: the same for its
  `(𝔤, K_∞) × G(𝔸^∞)`-module.
-/

open MeasureTheory TensorProduct AutomorphicRepresentation
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

section Form

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf]
  (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)

/-- If every `X ∈ 𝔤` takes `f` to a multiple of `f`, so does every `z ∈ U(𝔤)`. -/
theorem lift_apply_mem_span (f : smoothComplexFunctions 𝓜 Ginf) (hf : ∀ X, D.deriv X f ∈ ℂ ∙ f)
    (z : UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf)) :
    UniversalEnvelopingAlgebra.lift ℝ D.deriv z f ∈ ℂ ∙ f := by
  induction z using Quotient.inductionOn' with
  | h t =>
  change UniversalEnvelopingAlgebra.lift ℝ D.deriv
    (UniversalEnvelopingAlgebra.mkAlgHom ℝ (GroupLieAlgebra 𝓜 Ginf) t) f ∈ ℂ ∙ f
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_of_tower_mem _ r (Submodule.mem_span_singleton_self f)
  | ι X => rw [UniversalEnvelopingAlgebra.lift_ι_apply']; exact hf X
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
    rw [← hc, map_smul]
    exact Submodule.smul_mem _ c ha
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact add_mem ha hb

variable {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] {χ : Ginf →* Circle}
  (hχ : (fun x => (χ x : ℂ)) ∈ smoothComplexFunctions 𝓜 Ginf) {ψ : Gfin →* Circle}
  (hψ : IsLocallyConstant ψ) {Γ : Subgroup (Ginf × Gfin)} {A Kinf : Subgroup Ginf}
  {Kfin : Subgroup Gfin}

include hχ hψ in
/-- A unitary character of `G(𝔸)` that is trivial on `G(F)` and on `A_G` is an automorphic form. -/
theorem isAutomorphicForm_characterFunction (hΓ : ∀ γ ∈ Γ, χ γ.1 * ψ γ.2 = 1)
    (hA : ∀ a ∈ A, χ a = 1) (hKinf : Kinf.IsMaximalCompact)
    (hht : ∃ ht, AutomorphicForm.IsNorm Kinf ht) (hc : IsCompact (Kfin : Set Gfin))
    (ho : IsOpen (Kfin : Set Gfin)) :
    IsAutomorphicForm D Γ A Kinf Kfin (characterFunction χ ψ) where
  isMaximalCompact_Kinf := hKinf
  isCompact_Kfin := hc
  isOpen_Kfin := ho
  smoothInf y := by
    have h := Submodule.smul_mem (smoothComplexFunctions 𝓜 Ginf) (ψ y : ℂ) hχ
    exact h.congr fun x => mul_comm _ _
  smoothFin x := hψ.comp fun z : Circle => (χ x * z : ℂ)
  slowlyIncreasing _ := hht.imp fun _ h => ⟨h, 1, 0, fun _ => by
    rw [characterFunction, ← Circle.coe_mul, Circle.norm_coe, pow_zero, one_mul]⟩
  invariant γ hγ g := by
    rw [characterFunction, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, ← Circle.coe_mul,
      mul_mul_mul_comm, hΓ γ hγ, one_mul, Circle.coe_mul, characterFunction]
  kFinite := by
    refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ characterFunction χ ψ)
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨characterFunction χ ψ k, funext fun g => ?_⟩
    simp only [characterFunction, Pi.smul_apply, Prod.fst_mul, Prod.snd_mul, map_mul,
      Circle.coe_mul, smul_eq_mul]
    ring
  zFinite := by
    refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ characterFunction χ ψ)
      (Submodule.span_le.2 ?_)
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (lift_apply_mem_span D ⟨_, hχ⟩
      (fun X => Submodule.mem_span_singleton.2 ⟨_, (deriv_character D χ hχ X).symm⟩) z)
    refine Submodule.mem_span_singleton.2 ⟨a, funext fun g => ?_⟩
    let L := UniversalEnvelopingAlgebra.lift ℝ D.deriv
      (z : UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓜 Ginf))
    have h : ∀ hs, (L ⟨fun x => characterFunction χ ψ (x, g.2), hs⟩).1 g.1 =
        (L ((ψ g.2 : ℂ) • ⟨_, hχ⟩)).1 g.1 := fun _ =>
      congrArg (fun F => (L F).1 g.1) (Subtype.ext (funext fun x => mul_comm _ _))
    refine Eq.trans ?_ (h _).symm
    rw [map_smul, ← ha]
    change a * (χ g.1 * ψ g.2) = ψ g.2 * (a * χ g.1)
    ring
  centralInvariant a ha g := by
    rw [characterFunction, Prod.fst_mul, Prod.snd_mul, map_mul, hA a ha, one_mul, one_mul,
      characterFunction]

end Form

section Hecke

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] (Kinf : Subgroup Ginf) [CompactSpace Kinf] [Finite Kinf]
  [T2Space Ginf] [MeasurableSpace Ginf] [BorelSpace Kinf] (μK : Measure Kinf) [μK.IsHaarMeasure]
  (χ : Ginf →* Circle) (hχ : (fun x => (χ x : ℂ)) ∈ smoothComplexFunctions 𝓜 Ginf)

/-- The module of a character over the archimedean Hecke algebra is admissible, for finite `K_∞`. -/
theorem isAdmissible_characterArchimedean : (characterArchimedean Kinf χ hχ).IsAdmissible μK := by
  refine ⟨fun v => ⟨pointMass 1, ⟨pointMass_one_mul_self, exists_density_pointMass_one μK⟩, ?_⟩,
    fun _ _ => inferInstance⟩
  change (χ (1 : Kinf) : ℂ) • v = v
  rw [Subgroup.coe_one, map_one, Circle.coe_one, one_smul]

variable [CompleteSpace E] (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] [IsTopologicalGroup Gfin] [MeasureSpace Gfin] [BorelSpace Gfin]
  [(volume : Measure Gfin).IsHaarMeasure] (ψ : Gfin →* Circle) (hψ : IsLocallyConstant ψ)
  {Γ : Subgroup (Ginf × Gfin)} {A : Subgroup Ginf} {Kfin : Subgroup Gfin}

/-- The module over the global Hecke algebra of a unitary character of `G(𝔸)` that is trivial on
`G(F)` and on `A_G` is an automorphic representation, for finite `K_∞`. -/
theorem isAutomorphicRepresentation_character (hΓ : ∀ γ ∈ Γ, χ γ.1 * ψ γ.2 = 1)
    (hA : ∀ a ∈ A, χ a = 1) (hKinf : Kinf.IsMaximalCompact)
    (hht : ∃ ht, AutomorphicForm.IsNorm Kinf ht) (hc : IsCompact (Kfin : Set Gfin))
    (ho : IsOpen (Kfin : Set Gfin)) (hK : ∀ k ∈ Kfin, ψ k = 1) :
    IsAutomorphicRepresentation D μK Γ A (characterHeckeRep Kinf χ hχ ψ hψ) := by
  refine ⟨hKinf, ⟨isAdmissible_characterArchimedean Kinf μK χ hχ,
    isAdmissible_characterHecke volume ψ hψ hc ho hK⟩,
    (isSimpleModule_iff ..).2 (is_simple_module_of_finrank_eq_one (K := ℂ) (by simp)),
    isSubquotientOf_of_isSubrepresentationOf ?_⟩
  refine isSubrepresentationOf_of_scalar (TensorProduct.lid ℂ ℂ) (c := fun p => ?_) (fun p => ?_)
    (characterFunction_ne_zero χ ψ) (fun p z => ?_) (Submodule.subset_span
      ⟨Kfin, isAutomorphicForm_characterFunction D hχ hψ hΓ hA hKinf hht hc ho⟩)
  · exact p.1.1 ⟨_, hχ⟩ * ∫ h, p.2.1 h * (ψ h : ℂ)
  · exact characterHeckeRep_act Kinf χ hχ ψ hψ p.1 p.2
  · exact heckeAction_characterFunction Kinf χ hχ ψ p z

end Hecke

section GK

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf]
  (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (χ : Ginf →* Circle)
  (hχ : (fun x => (χ x : ℂ)) ∈ smoothComplexFunctions 𝓜 Ginf) (Kinf : Subgroup Ginf)
  [CompactSpace Kinf] {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf}
  {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] (ψ : Gfin →* Circle)
  {Γ : Subgroup (Ginf × Gfin)} {A : Subgroup Ginf} {Kfin : Subgroup Gfin}

/-- The `(𝔤, K_∞) × G(𝔸^∞)`-module of a unitary character of `G(𝔸)` that is trivial on `G(F)` and on
`A_G` is an automorphic representation. -/
theorem isAutomorphicGKRepresentation_character (hψ : IsLocallyConstant ψ)
    (hexp : ∀ (X : 𝔨) (t : ℝ),
      ((expK (t • X) : Kinf) : Ginf) = D.exp (t • (X : GroupLieAlgebra 𝓜 Ginf)))
    (h𝔨 : ∀ X : GroupLieAlgebra 𝓜 Ginf, X ∈ 𝔨 ↔ ∀ t : ℝ, D.exp (t • X) ∈ Kinf)
    (hAd : ∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf) (t : ℝ),
      D.exp (t • Ad k X) = (k : Ginf) * D.exp (t • X) * (k : Ginf)⁻¹)
    (hΓ : ∀ γ ∈ Γ, χ γ.1 * ψ γ.2 = 1) (hA : ∀ a ∈ A, χ a = 1) (hKinf : Kinf.IsMaximalCompact)
    (hht : ∃ ht, AutomorphicForm.IsNorm Kinf ht) (hG : Subgroup.CompactOpenBasis Gfin)
    (hc : IsCompact (Kfin : Set Gfin)) (ho : IsOpen (Kfin : Set Gfin)) :
    IsAutomorphicGKRepresentation D (characterGK D χ hχ Kinf hexp hAd) (characterRep ψ) Γ A :=
  ⟨hKinf, hexp, h𝔨, hAd, fun _ => inferInstance, isAdmissible_characterRep ψ hG hψ,
    (isSimpleModule_iff ..).2 (is_simple_module_of_finrank_eq_one (K := ℂ) (by simp)),
    isSubquotientOf_of_isSubrepresentationOf (isSubrepresentationOf_of_scalar
      (TensorProduct.lid ℂ ℂ) (gkTensorAction_characterGK D χ hχ Kinf ψ hexp hAd)
      (characterFunction_ne_zero χ ψ) (gkAction_characterFunction D χ hχ Kinf ψ)
      (Submodule.subset_span
        ⟨Kfin, isAutomorphicForm_characterFunction D hχ hψ hΓ hA hKinf hht hc ho⟩))⟩

variable [MeasurableSpace Ginf] [MeasurableSpace Gfin] [BorelSpace Ginf] [BorelSpace Gfin]
  [SecondCountableTopologyEither Ginf Gfin]
  {μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥)))}
  (hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ)
  (μN : ∀ N : Subgroup (Ginf × Gfin), Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (ν : Measure (Ginf × Gfin)) [ν.IsHaarMeasure]

/-- When `G` has no proper parabolic subgroups, a unitary character of `G(𝔸)` that is trivial on
`G(F)` and on `A_G` is a cuspidal automorphic representation. -/
theorem isCuspidalAutomorphicRepresentation_character (hψ : IsLocallyConstant ψ)
    (hexp : ∀ (X : 𝔨) (t : ℝ),
      ((expK (t • X) : Kinf) : Ginf) = D.exp (t • (X : GroupLieAlgebra 𝓜 Ginf)))
    (h𝔨 : ∀ X : GroupLieAlgebra 𝓜 Ginf, X ∈ 𝔨 ↔ ∀ t : ℝ, D.exp (t • X) ∈ Kinf)
    (hAd : ∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf) (t : ℝ),
      D.exp (t • Ad k X) = (k : Ginf) * D.exp (t • X) * (k : Ginf)⁻¹)
    (hΓ : ∀ γ ∈ Γ, χ γ.1 * ψ γ.2 = 1) (hA : ∀ a ∈ A, χ a = 1) (hKinf : Kinf.IsMaximalCompact)
    (hht : ∃ ht, AutomorphicForm.IsNorm Kinf ht) (hG : Subgroup.CompactOpenBasis Gfin)
    (hc : IsCompact (Kfin : Set Gfin)) (ho : IsOpen (Kfin : Set Gfin)) :
    IsCuspidalAutomorphicRepresentation D (characterGK D χ hχ Kinf hexp hAd) (characterRep ψ) Γ A
      μ hμ ∅ μN (fun _ h => h.elim) ν := by
  refine ⟨isAutomorphicGKRepresentation_character D χ hχ Kinf ψ hψ hexp h𝔨 hAd hΓ hA hKinf hht hG hc
    ho, ?_⟩
  have h : AutomorphicForm.cuspidalL2 Γ (A.prod ⊥) μ ∅ μN (fun _ h => h.elim) ν =
      automorphicL2 Γ (A.prod ⊥) μ := inf_eq_left.2 fun φ _ _ hN => hN.elim
  have := hμ.isFiniteMeasure
  rw [h]
  exact isSubrepresentationOf_characterGK D χ hχ Kinf ψ hψ hexp hAd hΓ hA μ

end GK

end ComplementaryLemmas

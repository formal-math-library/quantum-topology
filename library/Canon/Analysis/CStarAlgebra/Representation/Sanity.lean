import Canon.Analysis.CStarAlgebra.Representation
import Canon.Hopf.Irreducible
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for representations, pure states and quasi-equivalence

* Pure states: the characters of `ℂ × ℂ` are pure; a mixture of the two is a state that is not.
* Irreducibility: all bounded operators act irreducibly; scalars on a plane and the zero space do
  not.
* GNS triples: every state has one; two of them are intertwined by a unitary; a vector that is
  not cyclic gives none.
* Generated algebras: they contain the image and lie in every von Neumann algebra that does.
* A representation that generates all operators is irreducible.
* Quasi-equivalence of functionals is transitive, does not depend on the GNS triples chosen, and
  holds for a vector state and the tracial state of `M₂(ℂ)`, whose GNS spaces differ.
* Quasi-equivalence: an equivalence relation, implied by unitary equivalence; scalars on a line
  and on a plane are quasi-equivalent; different characters are not.
-/

namespace CStarAlgebra.RepresentationSanity

open scoped ComplexOrder InnerProductSpace
open StarAlgHom

universe u v w

section pure

/-- A character of a C*-algebra is a state. -/
theorem isState_character {A : Type u} [CStarAlgebra A] (χ : A →⋆ₐ[ℂ] ℂ) :
    IsState χ.toAlgHom.toLinearMap :=
  ⟨fun a => by simpa [map_mul, map_star] using star_mul_self_nonneg (χ a), map_one χ⟩

/-- The two coordinates of `ℂ × ℂ`. -/
noncomputable def coord (i : Bool) : ℂ × ℂ →⋆ₐ[ℂ] ℂ :=
  if i then StarAlgHom.fst ℂ ℂ ℂ else StarAlgHom.snd ℂ ℂ ℂ

/-- The mixture with weight `1/2` of the two coordinates. -/
noncomputable def half : ℂ × ℂ →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • ((coord true).toAlgHom.toLinearMap + (coord false).toAlgHom.toLinearMap)

/-- A mixture of two states is a state. -/
theorem isState_mix {A : Type u} [CStarAlgebra A] {φ ψ : A →ₗ[ℂ] ℂ} (hφ : IsState φ)
    (hψ : IsState ψ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    IsState ((s : ℂ) • φ + (t : ℂ) • ψ) := by
  refine ⟨fun a => ?_, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hs) (hφ.1 a))
      (mul_nonneg (by exact_mod_cast ht) (hψ.1 a))
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hφ.2, hψ.2, mul_one]
    exact_mod_cast h

/-- The mixture is a state that is not pure. -/
theorem half_state_not_pure : IsState half ∧ ¬ IsPureState half := by
  have e : half = ((1 / 2 : ℝ) : ℂ) • (coord true).toAlgHom.toLinearMap +
      ((1 / 2 : ℝ) : ℂ) • (coord false).toAlgHom.toLinearMap := by
    simp [half, smul_add]
  refine ⟨e ▸ isState_mix (isState_character _) (isState_character _) (by norm_num) (by norm_num)
    (by norm_num), fun h => ?_⟩
  have := h.2 (isState_character (coord true)) (isState_character (coord false))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      rw [e]; ext <;> simp [Complex.real_smul]⟩
  simpa [half, coord] using LinearMap.congr_fun this ((1, 0) : ℂ × ℂ)

/-- A coordinate of `ℂ × ℂ` is a pure state. -/
theorem isPureState_fst : IsPureState (coord true).toAlgHom.toLinearMap := by
  refine ⟨isState_character _, fun φ hφ ψ hψ ⟨s, t, hs, ht, hst, h⟩ => ?_⟩
  have key : ∀ χ : ℂ × ℂ →ₗ[ℂ] ℂ, IsState χ → 0 ≤ (χ (0, 1)).re := fun χ hχ => by
    simpa [show star ((0, 1) : ℂ × ℂ) * (0, 1) = (0, 1) by ext <;> simp] using
      (Complex.nonneg_iff.1 (hχ.1 (0, 1))).1
  have h01 : s * (φ (0, 1)).re + t * (ψ (0, 1)).re = 0 := by
    simpa [coord, Complex.real_smul] using congrArg Complex.re (LinearMap.congr_fun h (0, 1))
  have hre : (φ (0, 1)).re = 0 := by nlinarith [key φ hφ, key ψ hψ]
  have hz : φ (0, 1) = 0 := by
    have := Complex.nonneg_iff.1 (hφ.1 (0, 1))
    rw [show star ((0, 1) : ℂ × ℂ) * (0, 1) = (0, 1) by ext <;> simp] at this
    exact Complex.ext hre this.2.symm
  have h10 : φ (1, 0) = 1 := by
    refine Eq.trans ?_ hφ.2
    rw [show (1 : ℂ × ℂ) = (1, 0) + (0, 1) from Prod.ext (add_zero _).symm (zero_add _).symm,
      map_add, hz, add_zero]
  ext <;> simp [coord, h10, hz]

end pure

section irreducible

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- All bounded operators act irreducibly on a nonzero space. -/
theorem isIrreducibleRep_id [Nontrivial H] :
    (StarAlgHom.id ℂ (H →L[ℂ] H)).IsIrreducibleRep := by
  refine ⟨inferInstance, fun S _ hS => or_iff_not_imp_left.2 fun h => eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).1 h
  have := hS ((innerSL ℂ x).smulRight ((⟪x, x⟫_ℂ)⁻¹ • y)) x hx
  change ⟪x, x⟫_ℂ • (⟪x, x⟫_ℂ)⁻¹ • y ∈ S at this
  rwa [smul_inv_smul₀ (inner_self_ne_zero.2 hx0)] at this

/-- The scalars on a space. -/
noncomputable def scalars (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  StarAlgHom.ofId ℂ (H →L[ℂ] H)

/-- The scalars on a plane are not irreducible. -/
theorem not_isIrreducibleRep_scalars :
    ¬ (scalars (EuclideanSpace ℂ (Fin 2))).IsIrreducibleRep := by
  rintro ⟨_, h⟩
  obtain h | h := h (ℂ ∙ EuclideanSpace.single 0 1) (Submodule.closed_of_finiteDimensional _)
    fun b x hx => by
      simpa [scalars, Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ b hx
  · simp at h
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_top : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ _)
    simpa using congrArg (fun v => v 1) hc

/-- The zero space carries no irreducible representation. -/
theorem not_isIrreducibleRep_of_subsingleton {B : Type u} [Semiring B] [Algebra ℂ B] [Star B]
    [Subsingleton H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) : ¬ π.IsIrreducibleRep :=
  fun h => not_nontrivial H h.1

/-- On a finite-dimensional space irreducibility of a representation is that of the underlying
representation of the algebra, `Hopf.IsIrreducibleRep`: every subspace is closed. -/
theorem isIrreducibleRep_iff_hopf [FiniteDimensional ℂ H] {B : Type u} [Ring B] [Algebra ℂ B]
    [Star B] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : B →ₐ[ℂ] Module.End ℂ H) (h : ∀ b x, ρ b x = π b x) :
    π.IsIrreducibleRep ↔ Hopf.IsIrreducibleRep ρ :=
  ⟨fun hπ => ⟨hπ.1, fun S hS => hπ.2 S (Submodule.closed_of_finiteDimensional S)
      fun b x hx => h b x ▸ hS b x hx⟩,
    fun hρ => ⟨hρ.1, fun S _ hS => hρ.2 S fun b x hx => (h b x).symm ▸ hS b x hx⟩⟩

end irreducible

section gns

/-- Every state of a unital C*-algebra has a GNS triple. -/
theorem exists_isGNSTriple {A : Type u} [CStarAlgebra A] {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), π.IsGNSTriple φ Ω := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let f : A →ₚ[ℂ] ℂ := .mk₀ φ fun x hx => by
    obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact hφ.1 s
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, f.gnsStarAlgHom,
    ((f.toPreGNS 1 : f.PreGNS) : f.GNS), fun a => ?_, ?_⟩
  · simp [PositiveLinearMap.gnsStarAlgHom, PositiveLinearMap.preGNS_inner_def, f]
    rfl
  · have : (fun a => f.gnsStarAlgHom a ((f.toPreGNS 1 : f.PreGNS) : f.GNS)) =
        (fun a : A => ((f.toPreGNS a : f.PreGNS) : f.GNS)) := funext fun a => by
      simp [PositiveLinearMap.gnsStarAlgHom]
    rw [this]
    exact UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)

variable {A : Type u} [CStarAlgebra A] {φ : A →ₗ[ℂ] ℂ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}

/-- Inner products of the vectors `π a Ω` are values of the functional. -/
theorem inner_apply_apply (h : π.IsGNSTriple φ Ω) (a b : A) :
    ⟪π a Ω, π b Ω⟫_ℂ = φ (star a * b) := by
  rw [← h.inner_apply, map_mul, map_star, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The vector has norm one when the functional is unital. -/
theorem norm_vector (h : π.IsGNSTriple φ Ω) (h1 : φ 1 = 1) : ‖Ω‖ = 1 := by
  have : ((‖Ω‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, ← h.inner_apply, map_one]
    simp [inner_self_eq_norm_sq_to_K]
  have : ‖Ω‖ ^ 2 = 1 := by exact_mod_cast this
  nlinarith [norm_nonneg Ω]

/-- Two GNS triples of one functional are intertwined by a unitary matching the vectors. -/
theorem exists_intertwiner (h : π.IsGNSTriple φ Ω) (h' : ρ.IsGNSTriple φ Θ) :
    ∃ W : H ≃ₗᵢ[ℂ] K, W Ω = Θ ∧ ∀ a x, W (π a x) = ρ a (W x) := by
  let p : A →ₗ[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H Ω).toLinearMap ∘ₗ π.toAlgHom.toLinearMap
  let q : A →ₗ[ℂ] K :=
    (ContinuousLinearMap.apply ℂ K Θ).toLinearMap ∘ₗ ρ.toAlgHom.toLinearMap
  have hp : ∀ a, p a = π a Ω := fun _ => rfl
  have hq : ∀ a, q a = ρ a Θ := fun _ => rfl
  have hn : ∀ a, ‖q a‖ = ‖p a‖ := fun a => by
    rw [hp, hq, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_apply_apply h, inner_apply_apply h']
  let T := q.extendOfNorm p
  have hT : ∀ a, T (p a) = q a := fun a =>
    LinearMap.extendOfNorm_eq h.denseRange ⟨1, fun x => by rw [hn, one_mul]⟩ a
  have hiso : ∀ x, ‖T x‖ = ‖x‖ := fun x => by
    induction x using h.denseRange.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => rw [show π a Ω = p a from rfl, hT, hn]
  let L : H →ₗᵢ[ℂ] K := ⟨T.toLinearMap, hiso⟩
  have hsurj : Function.Surjective L := by
    rw [← Set.range_eq_univ]
    refine Set.eq_univ_of_univ_subset ?_
    rw [← h'.denseRange.closure_eq]
    exact L.isometry.isClosedEmbedding.isClosed_range.closure_subset_iff.2
      (Set.range_subset_iff.2 fun a => ⟨p a, hT a⟩)
  refine ⟨LinearIsometryEquiv.ofSurjective L hsurj, ?_, fun a x => ?_⟩
  · simpa [L, p, q] using hT 1
  · change T (π a x) = ρ a (T x)
    induction x using h.denseRange.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih b =>
      have e : π a (π b Ω) = p (a * b) := by rw [hp, map_mul]; rfl
      rw [e, show π b Ω = p b from rfl, hT, hT, hq, hq, map_mul]; rfl

/-- A character is the functional of itself on a line, and of no vector of a plane on which it
acts by scalars. -/
theorem gns_scalars :
    (scalars ℂ).IsGNSTriple LinearMap.id 1 ∧
      ∀ Ω, ¬ (scalars (EuclideanSpace ℂ (Fin 2))).IsGNSTriple LinearMap.id Ω := by
  refine ⟨⟨fun b => by simp [scalars, Algebra.algebraMap_eq_smul_one], ?_⟩, fun Ω h => ?_⟩
  · exact Function.Surjective.denseRange fun x =>
      ⟨x, by simp [scalars, Algebra.algebraMap_eq_smul_one]⟩
  · have hr : Set.range (fun b => scalars (EuclideanSpace ℂ (Fin 2)) b Ω) ⊆
        (ℂ ∙ Ω : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) := Set.range_subset_iff.2 fun b => by
      simpa [scalars, Algebra.algebraMap_eq_smul_one] using
        Submodule.smul_mem _ b (Submodule.mem_span_singleton_self Ω)
    have htop : (ℂ ∙ Ω : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) = ⊤ := SetLike.coe_injective
      (((Submodule.closed_of_finiteDimensional (ℂ ∙ Ω)).closure_eq).symm.trans
        (h.denseRange.mono hr).closure_eq)
    have := finrank_span_le_card ({Ω} : Set (EuclideanSpace ℂ (Fin 2))) (R := ℂ)
    rw [htop] at this
    simp at this

/-- A unit vector of a plane has the character as its functional and is still no GNS vector. -/
theorem not_gns_unit_vector :
    ¬ (StarAlgHom.ofId ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).IsGNSTriple
      LinearMap.id (EuclideanSpace.single 0 1) :=
  gns_scalars.2 _

/-- On a line the vector `1` is no GNS vector of the zero functional. -/
theorem not_gns_zero :
    ¬ (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).IsGNSTriple (0 : ℂ →ₗ[ℂ] ℂ) 1 := fun h => by
  simpa [scalars] using h.inner_apply 1

end gns

section generated

variable {B : Type u} [Semiring B] [Algebra ℂ B] [Star B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : B →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- The generated algebra contains the image. -/
theorem mem_generated (b : B) : π b ∈ (π.generatedVonNeumannAlgebra : Set (H →L[ℂ] H)) := by
  change π b ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range π) : Set (H →L[ℂ] H))
  rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer_centralizer]
  exact Set.subset_centralizer_centralizer (Or.inl (Set.mem_range_self b))

/-- The generated algebra lies in every von Neumann algebra containing the image. -/
theorem generated_le (M : VonNeumannAlgebra H) (h : ∀ b, π b ∈ M) :
    (π.generatedVonNeumannAlgebra : Set (H →L[ℂ] H)) ⊆ M := by
  change ((StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range π) : Set (H →L[ℂ] H))) : Set (H →L[ℂ] H)) ⊆ _
  rw [StarSubalgebra.coe_centralizer_centralizer]
  refine (Set.centralizer_subset (Set.centralizer_subset ?_)).trans M.centralizer_centralizer.le
  rintro x (⟨b, rfl⟩ | ⟨b, hb⟩)
  · exact h b
  · rw [← star_star x, ← hb]
    exact star_mem (h b)

/-- The scalars generate only themselves, and all operators generate all operators. -/
theorem generated_scalars_and_id :
    ((scalars H).generatedVonNeumannAlgebra : Set (H →L[ℂ] H)) =
        Set.range (algebraMap ℂ (H →L[ℂ] H)) ∧
      ∀ x, x ∈ (StarAlgHom.id ℂ (H →L[ℂ] H)).generatedVonNeumannAlgebra := by
  refine ⟨Set.Subset.antisymm (fun x hx => ?_)
    (Set.range_subset_iff.2 (mem_generated (scalars H))), fun x => mem_generated _ x⟩
  · have hc : ∀ y : H →L[ℂ] H, y * x = x * y := fun y => by
      refine (StarSubalgebra.mem_centralizer_iff ℂ |>.1 hx y ?_).1
      rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
      rintro _ ⟨c, rfl⟩
      simp only [scalars, StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one, star_smul,
        star_one, smul_one_mul, mul_smul_one, and_self]
    rcases subsingleton_or_nontrivial H with hH | hH
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨e, he⟩ := exists_ne (0 : H)
    refine ⟨⟪e, x e⟫_ℂ / ⟪e, e⟫_ℂ, ContinuousLinearMap.ext fun y => ?_⟩
    have := congrArg (fun T => T e) (hc ((innerSL ℂ e).smulRight y))
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul] at this
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, div_eq_inv_mul, mul_smul, this,
      inv_smul_smul₀ ((inner_self_ne_zero (𝕜 := ℂ)).2 he)]

end generated

section quasi

variable {B : Type u} [Semiring B] [Algebra ℂ B] [Star B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Quasi-equivalence is reflexive. -/
theorem quasi_refl (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) : π.IsQuasiEquivalent π :=
  ⟨StarAlgEquiv.refl _ _, fun _ _ h => h⟩

/-- Quasi-equivalence is symmetric. -/
theorem quasi_symm {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (h : π.IsQuasiEquivalent ρ) : ρ.IsQuasiEquivalent π := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun b x hx => ?_⟩
  have : e ⟨π b, mem_generated π b⟩ = x := Subtype.ext ((he b _ rfl).trans hx.symm)
  rw [← this, StarAlgEquiv.symm_apply_apply]

/-- Quasi-equivalence is transitive. -/
theorem quasi_trans {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)} {σ : B →⋆ₐ[ℂ] (L →L[ℂ] L)}
    (h : π.IsQuasiEquivalent ρ) (h' : ρ.IsQuasiEquivalent σ) : π.IsQuasiEquivalent σ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun b x hx => hf b (e x) (he b x hx)⟩

/-- Unitarily equivalent representations are quasi-equivalent. -/
theorem quasi_of_unitary {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)} (W : H ≃ₗᵢ[ℂ] K)
    (h : ∀ b x, W (π b x) = ρ b (W x)) : π.IsQuasiEquivalent ρ := by
  let c := W.conjStarAlgEquiv
  have hb : ∀ b, c (π b) = ρ b := fun b => ContinuousLinearMap.ext fun y => by
    simp [c, h]
  have hcc : ∀ (S : Set (H →L[ℂ] H)), c '' S.centralizer = (c '' S).centralizer := fun S => by
    ext y
    obtain ⟨x, rfl⟩ := c.surjective y
    refine ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ⟨x, fun m hm => c.injective ?_, rfl⟩⟩
    · rintro _ ⟨m, hm, rfl⟩
      change c m * c x = c x * c m
      rw [← map_mul, ← map_mul, ← c.injective e, hz m hm]
    · rw [map_mul, map_mul]
      exact hy (c m) ⟨m, hm, rfl⟩
  have hgen : c '' (π.generatedVonNeumannAlgebra : Set (H →L[ℂ] H)) =
      ρ.generatedVonNeumannAlgebra := by
    change c '' (StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range π) : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
      (StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range ρ) : Set (K →L[ℂ] K)) : Set (K →L[ℂ] K))
    simp only [StarSubalgebra.coe_centralizer_centralizer, hcc, Set.image_union, ← Set.range_comp]
    have hr : Set.range (c ∘ π) = Set.range ρ := congrArg Set.range (funext hb)
    have hs : c '' star (Set.range π) = star (Set.range ρ) := by
      ext y
      simp only [Set.mem_image, Set.mem_star, Set.mem_range]
      exact ⟨fun ⟨x, ⟨b, hb'⟩, e⟩ => ⟨b, by rw [← hb, hb', map_star, e]⟩,
        fun ⟨b, hb'⟩ => ⟨star (π b), ⟨b, (star_star _).symm⟩, by
          rw [map_star, hb, hb', star_star]⟩⟩
    rw [hr, hs]
  refine ⟨StarAlgEquiv.ofBijective ((c.toStarAlgHom.comp
      π.generatedVonNeumannAlgebra.toStarSubalgebra.subtype).codRestrict _ fun x => ?_) ⟨?_, ?_⟩,
    fun b x hx => ?_⟩
  · exact hgen.le ⟨x, x.2, rfl⟩
  · exact fun x y hxy => Subtype.ext (c.injective (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨x, hx, hxy⟩ := hgen.ge y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · change c (x : H →L[ℂ] H) = ρ b
    rw [hx, hb]

/-- The scalars on a line and on a plane are quasi-equivalent, and not unitarily equivalent. -/
theorem quasi_scalars :
    (scalars ℂ).IsQuasiEquivalent (scalars (EuclideanSpace ℂ (Fin 2))) ∧
      IsEmpty (ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  refine ⟨?_, ⟨fun e => by simpa using e.toLinearEquiv.finrank_eq⟩⟩
  suffices ∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
      [Nontrivial L], Function.Bijective fun z : ℂ =>
        (⟨scalars L z, mem_generated _ z⟩ :
          (scalars L).generatedVonNeumannAlgebra.toStarSubalgebra) by
    let f : ∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
        [Nontrivial L], ℂ ≃⋆ₐ[ℂ] (scalars L).generatedVonNeumannAlgebra.toStarSubalgebra :=
      fun L _ _ _ _ => StarAlgEquiv.ofBijective
        ((scalars L).codRestrict _ (mem_generated (scalars L))) (this L)
    refine ⟨(f ℂ).symm.trans (f (EuclideanSpace ℂ (Fin 2))), fun z x hx => ?_⟩
    have : x = f ℂ z := Subtype.ext hx
    rw [this, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]
    rfl
  intro L _ _ _ _
  refine ⟨fun a b h => (algebraMap ℂ (L →L[ℂ] L)).injective (congrArg Subtype.val h), fun x => ?_⟩
  obtain ⟨z, hz⟩ := (generated_scalars_and_id (H := L)).1.le x.2
  exact ⟨z, Subtype.ext hz⟩

/-- The two characters of `ℂ × ℂ`, on lines, are not quasi-equivalent. -/
theorem not_quasi_coord :
    ¬ ((scalars ℂ).comp (coord true)).IsQuasiEquivalent ((scalars ℂ).comp (coord false)) := by
  rintro ⟨e, he⟩
  have h0 := he (0, 1) 0 (by simp [coord])
  simp [coord, scalars] at h0
  have := congrArg Subtype.val (h0.symm.trans (map_zero e))
  exact one_ne_zero (α := ℂ →L[ℂ] ℂ) this

/-- A state is quasi-equivalent to itself, and the two characters of `ℂ × ℂ` are not. -/
theorem areQuasiEquivalent_states :
    (∀ {A : Type u} [CStarAlgebra A] {φ : A →ₗ[ℂ] ℂ}, IsState φ → φ.AreQuasiEquivalent φ) ∧
      ¬ (coord true).toAlgHom.toLinearMap.AreQuasiEquivalent
        (coord false).toAlgHom.toLinearMap := by
  refine ⟨fun {A} _ {φ} hφ => ?_, ?_⟩
  · obtain ⟨H, i₁, i₂, i₃, π, Ω, h⟩ := exists_isGNSTriple hφ
    exact ⟨H, i₁, i₂, i₃, π, Ω, H, i₁, i₂, i₃, π, Ω, h, h, quasi_refl π⟩
  rintro ⟨H, _, _, _, π, Ω, K, _, _, _, ρ, Θ, hπ, hρ, e, he⟩
  have char : ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
      {σ : ℂ × ℂ →⋆ₐ[ℂ] (L →L[ℂ] L)} {Ψ : L} {i : Bool},
      σ.IsGNSTriple (coord i).toAlgHom.toLinearMap Ψ → coord i (0, 1) = 0 → σ (0, 1) = 0 := by
    intro L _ _ _ σ Ψ i hσ h0
    refine ContinuousLinearMap.ext fun x => ?_
    induction x using hσ.denseRange.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        zero_apply, ← inner_self_eq_zero (𝕜 := ℂ), inner_apply_apply hσ]
              simp [map_mul, map_star, h0]
  have hρ0 : ρ (0, 1) = 0 := by
    simpa using (he (0, 1) 0 (by simpa using (char hπ (by simp [coord])).symm)).symm
  have := hρ.inner_apply (0, 1)
  simp [hρ0, coord] at this

/-- Two mixtures of the coordinates with different positive weights are different and
quasi-equivalent. -/
theorem areQuasiEquivalent_mixtures :
    ∃ φ ψ : ℂ × ℂ →ₗ[ℂ] ℂ, φ ≠ ψ ∧ φ.AreQuasiEquivalent ψ := by
  let f : Fin 2 → (ℂ × ℂ →⋆ₐ[ℂ] ℂ) := ![coord true, coord false]
  let π : ℂ × ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).toStarAlgHom.comp
      { Matrix.diagonalAlgHom ℂ |>.comp (AlgHom.pi fun i => (f i).toAlgHom) with
        map_star' := fun x => by
          simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
          exact ⟨map_star (f 0) x, map_star (f 1) x⟩ }
  let vec : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun a b => WithLp.toLp 2 ![a, b]
  have app : ∀ x a b, π x (vec a b) = vec (x.1 * a) (x.2 * b) := fun x a b => by
    ext i; fin_cases i <;> simp [π, vec, f, coord, Matrix.mulVec_diagonal]
  let st : ℂ → ℂ → ℂ × ℂ →ₗ[ℂ] ℂ := fun a b =>
    (starRingEnd ℂ a * a) • (coord true).toAlgHom.toLinearMap +
      (starRingEnd ℂ b * b) • (coord false).toAlgHom.toLinearMap
  have gns : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → π.IsGNSTriple (st a b) (vec a b) := fun a b ha hb =>
    ⟨fun x => by rw [app]; simp [vec, st, coord, PiLp.inner_apply, Fin.sum_univ_two]; ring,
      Function.Surjective.denseRange fun v => ⟨(v 0 / a, v 1 / b), by
        rw [app]; ext i; fin_cases i <;> simp [vec, ha, hb]⟩⟩
  refine ⟨st 1 1, st 2 1, fun h => ?_, _, _, _, _, π, vec 1 1, _, _, _, _, π, vec 2 1,
    gns 1 1 one_ne_zero one_ne_zero, gns 2 1 two_ne_zero one_ne_zero, quasi_refl π⟩
  have := LinearMap.congr_fun h ((1, 0) : ℂ × ℂ)
  simp [st, coord, map_ofNat] at this
  norm_num at this

end quasi

section schur

/-- Schur: a representation whose generated algebra is all bounded operators is irreducible. -/
theorem isIrreducibleRep_of_generated {B : Type u} [Semiring B] [Algebra ℂ B] [Star B]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (h : ∀ x, x ∈ π.generatedVonNeumannAlgebra) :
    π.IsIrreducibleRep := by
  refine ⟨inferInstance, fun S hS hinv => ?_⟩
  have : CompleteSpace S := hS.completeSpace_coe
  set P := S.starProjection with hP
  have hcomm : ∀ b, π b * P = P * π b := fun b => by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hinv b _ (Submodule.starProjection_apply_mem S x)) fun w hw => ?_).symm
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    exact Submodule.starProjection_inner_eq_zero x _ (hinv (star b) w hw)
  have hmem : P ∈ StarSubalgebra.centralizer ℂ (Set.range π) := by
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    exact ⟨hcomm b, by rw [← map_star]; exact hcomm (star b)⟩
  have hall : ∀ y, P * y = y * P := fun y =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 (h y) P hmem).1
  refine (isIrreducibleRep_id (H := H)).2 S hS fun y x hx => ?_
  have := congrArg (fun T => T x) (hall y)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hP,
    Submodule.starProjection_eq_self_iff.2 hx] at this
  exact Submodule.starProjection_eq_self_iff.1 this

end schur

section states

variable {A : Type u} [CStarAlgebra A] {φ ψ χ : A →ₗ[ℂ] ℂ}

/-- Any two GNS triples of quasi-equivalent functionals give quasi-equivalent representations. -/
theorem isQuasiEquivalent_of_gns (hφψ : φ.AreQuasiEquivalent ψ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hπ : π.IsGNSTriple φ Ω) (hρ : ρ.IsGNSTriple ψ Θ) : π.IsQuasiEquivalent ρ := by
  obtain ⟨H', _, _, _, π', Ω', K', _, _, _, ρ', Θ', h1, h2, h12⟩ := hφψ
  obtain ⟨W, -, hW⟩ := exists_intertwiner hπ h1
  obtain ⟨V, -, hV⟩ := exists_intertwiner h2 hρ
  exact quasi_trans (quasi_of_unitary W hW) (quasi_trans h12 (quasi_of_unitary V hV))

/-- Quasi-equivalence of functionals is symmetric and transitive. -/
theorem areQuasiEquivalent_symm_trans :
    (φ.AreQuasiEquivalent ψ → ψ.AreQuasiEquivalent φ) ∧
      (φ.AreQuasiEquivalent ψ → ψ.AreQuasiEquivalent χ → φ.AreQuasiEquivalent χ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨H, _, _, _, π, Ω, K, _, _, _, ρ, Θ, h1, h2, h12⟩
    exact ⟨K, _, _, _, ρ, Θ, H, _, _, _, π, Ω, h2, h1, quasi_symm h12⟩
  · rintro hφψ ⟨K, _, _, _, ρ, Θ, L, _, _, _, σ, Ξ, h2, h3, h23⟩
    obtain ⟨H, _, _, _, π, Ω, -, -, -, -, -, -, h1, -⟩ := id hφψ
    exact ⟨H, _, _, _, π, Ω, L, _, _, _, σ, Ξ, h1, h3,
      quasi_trans (isQuasiEquivalent_of_gns hφψ h1 h2) h23⟩

end states

section tracial

open scoped Matrix Kronecker

/-- The vector state `m ↦ m₀₀` of `M₂(ℂ)`. -/
noncomputable def vectorState : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ 0 0

/-- The tracial state of `M₂(ℂ)`. -/
noncomputable def tracialState : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ

/-- The matrices on the plane. -/
noncomputable def onPlane : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ]
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).toStarAlgHom

/-- Two copies of the matrices on the plane. -/
noncomputable def doubled : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ]
    (EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × Fin 2)).toStarAlgHom.comp
    { toFun := fun m => m ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun a b => by rw [← Matrix.mul_kronecker_mul, one_mul]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun a b => Matrix.add_kronecker a b 1
      commutes' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker]
      map_star' := fun a => by
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker] }

/-- The algebra generated by two copies is the image. -/
theorem generated_doubled (x : EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ]
    EuclideanSpace ℂ (Fin 2 × Fin 2)) (hx : x ∈ doubled.generatedVonNeumannAlgebra) :
    ∃ m, doubled m = x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2 × Fin 2)
  obtain ⟨X, rfl⟩ := T.surjective x
  have hc : ∀ E : Matrix (Fin 2) (Fin 2) ℂ, (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ E * X =
      X * (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ E := fun E => by
    have hE : ∀ E', T ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ E') ∈
        StarSubalgebra.centralizer ℂ (Set.range doubled) := fun E' => by
      rw [StarSubalgebra.mem_centralizer_iff]
      rintro _ ⟨m, rfl⟩
      refine ⟨?_, ?_⟩
      · change T (m ⊗ₖ 1) * T _ = T _ * T (m ⊗ₖ 1)
        rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp
      · rw [← map_star]
        change T (star m ⊗ₖ 1) * T _ = T _ * T (star m ⊗ₖ 1)
        rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp
    refine T.injective ?_
    rw [map_mul, map_mul]
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ (hE E)).1
  refine ⟨Matrix.of fun i j => X (i, 0) (j, 0), ?_⟩
  change T _ = T X
  congr 1
  ext ⟨i, k⟩ ⟨j, l⟩
  have h := congrFun (congrFun (hc (Matrix.single 0 k 1)) (i, 0)) (j, l)
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
    Fintype.sum_prod_type] at h ⊢
  fin_cases k <;> fin_cases l <;> simp_all

/-- The vector state and the tracial state of `M₂(ℂ)` have GNS spaces of dimension two and four,
so no unitary intertwines their GNS representations, and still they are quasi-equivalent. -/
theorem areQuasiEquivalent_tracial :
    vectorState.AreQuasiEquivalent tracialState ∧
      IsEmpty (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)) ∧
      onPlane.IsGNSTriple vectorState (EuclideanSpace.single 0 1) := by
  have g1 : onPlane.IsGNSTriple vectorState (EuclideanSpace.single 0 1) :=
    ⟨fun m => by simp [onPlane, vectorState, EuclideanSpace.inner_single_left],
      Function.Surjective.denseRange fun v => ⟨Matrix.of fun i j => if j = 0 then v i else 0, by
        ext i; fin_cases i <;> simp [onPlane, EuclideanSpace.single]⟩⟩
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc : (starRingEnd ℂ) c * c = 1 / 2 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hc0 : c ≠ 0 := by simp [c]
  let Θ : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 fun p => if p.1 = p.2 then c else 0
  have g2 : doubled.IsGNSTriple tracialState Θ :=
    ⟨fun m => by
      simp [doubled, tracialState, Θ, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.trace_fin_two, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      linear_combination (m 0 0 + m 1 1) * hc,
      Function.Surjective.denseRange fun v => ⟨Matrix.of fun i j => v (i, j) / c, by
        ext ⟨i, k⟩
        fin_cases i <;> fin_cases k <;>
          simp [doubled, Θ, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
            Matrix.kroneckerMap_apply, hc0]⟩⟩
  refine ⟨⟨_, _, _, _, onPlane, _, _, _, _, _, doubled, Θ, g1, g2, ?_⟩,
    ⟨fun e => by simpa using e.toLinearEquiv.finrank_eq⟩, g1⟩
  have hd : Function.Injective doubled := fun a b h => by
    ext i j
    have := congrFun (congrFun ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Fin 2 × Fin 2)).injective h) (i, 0)) (j, 0)
    simpa [Matrix.kroneckerMap_apply] using this
  let f₁ : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] onPlane.generatedVonNeumannAlgebra.toStarSubalgebra :=
    StarAlgEquiv.ofBijective (onPlane.codRestrict _ (mem_generated onPlane))
      ⟨fun a b h => (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).injective
        (congrArg Subtype.val h),
      fun x => ⟨(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).symm x,
        Subtype.ext ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).apply_symm_apply x.1)⟩⟩
  let f₂ : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] doubled.generatedVonNeumannAlgebra.toStarSubalgebra :=
    StarAlgEquiv.ofBijective (doubled.codRestrict _ (mem_generated doubled))
      ⟨fun a b h => hd (congrArg Subtype.val h),
      fun x => by
        obtain ⟨m, hm⟩ := generated_doubled x x.2
        exact ⟨m, Subtype.ext hm⟩⟩
  refine ⟨f₁.symm.trans f₂, fun b x hx => ?_⟩
  have : x = f₁ b := Subtype.ext hx
  rw [this, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]
  rfl

/-- The vector state and the tracial state of `M₂(ℂ)` are quasi-equivalent. -/
theorem areQuasiEquivalent_vector_tracial :
    (Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2)).AreQuasiEquivalent
      ((1 / 2 : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ) :=
  areQuasiEquivalent_tracial.1

end tracial

/-- The even mixture of the coordinates is not pure. -/
theorem not_pure_average :
    ¬ IsPureState ((1 / 2 : ℂ) • ((StarAlgHom.fst ℂ ℂ ℂ).toAlgHom.toLinearMap +
      (StarAlgHom.snd ℂ ℂ ℂ).toAlgHom.toLinearMap)) :=
  by
  simpa [half, coord] using half_state_not_pure.2

/-- The zero space is not irreducible. -/
theorem not_irreducible_zero_space :
    ¬ (StarAlgHom.ofId ℂ
      (EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0))).IsIrreducibleRep :=
  not_isIrreducibleRep_of_subsingleton _

/-- All operators of the plane generate all operators. -/
theorem generated_all_operators :
    ∀ x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      x ∈ (StarAlgHom.id ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))).generatedVonNeumannAlgebra :=
  generated_scalars_and_id.2

/-- The two coordinates, on lines, are not quasi-equivalent. -/
theorem not_quasi_lines :
    ¬ ((StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (StarAlgHom.fst ℂ ℂ ℂ)).IsQuasiEquivalent
      ((StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (StarAlgHom.snd ℂ ℂ ℂ)) :=
  not_quasi_coord

/-- The two coordinates are not quasi-equivalent as states. -/
theorem not_quasi_coordinates :
    ¬ (StarAlgHom.fst ℂ ℂ ℂ).toAlgHom.toLinearMap.AreQuasiEquivalent
      (StarAlgHom.snd ℂ ℂ ℂ).toAlgHom.toLinearMap :=
  areQuasiEquivalent_states.{0}.2

end CStarAlgebra.RepresentationSanity

/-
Unitaries implementing invariant automorphisms in GNS and irreducible representations.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.RestrictedRepresentation

/-!
# Implementing unitaries

An automorphism that keeps a functional is implemented in each GNS representation by exactly one
unitary fixing the cyclic vector, whose conjugation preserves the generated von Neumann algebra.
An isomorphism of this algebra with all bounded operators turns this conjugation into the
conjugation by a unitary, unique up to a phase, and the representation into an irreducible one
quasi-equivalent to the GNS representation.

## Main results

* `StarAlgHom.IsGNSTriple.existsUnique_implementer`: the canonical unitary.
* `StarAlgHom.exists_unitary_of_starAlgEquiv`: the unitary on the space of type I.
* `StarAlgHom.exists_isIrreducibleRep_of_starAlgEquiv`: the irreducible representation.
* `StarAlgHom.IsIrreducibleRep.exists_implementer`: implementers on irreducible representations.
* `StarAlgHom.IsIrreducibleRep.exists_circle_smul`: they are unique up to phases.
* `StarAlgHom.IsIrreducibleRep.exists_starAlgEquiv`: quasi-equivalent irreducible
  representations are equivalent.
-/

open scoped InnerProductSpace

universe u v w

namespace StarAlgHom

section Triples

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {φ : B →ₗ[ℂ] ℂ} {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}

/-- An automorphism that keeps the functional of a GNS triple is given on the orbit of the cyclic
vector by exactly one unitary. -/
theorem IsGNSTriple.existsUnique_implementer (h : π.IsGNSTriple φ Ω) (f : B ≃⋆ₐ[ℂ] B)
    (hf : ∀ a, φ (f a) = φ a) :
    ∃! V : unitary (H →L[ℂ] H), ∀ a, (V : H →L[ℂ] H) (π a Ω) = π (f a) Ω := by
  have h' : (π.comp f.toStarAlgHom).IsGNSTriple φ Ω := ⟨fun a => by
      show ⟪Ω, π (f a) Ω⟫_ℂ = φ a
      rw [h.inner_apply, hf], by
      show DenseRange ((fun b => π b Ω) ∘ f)
      rw [DenseRange, (EquivLike.surjective f).range_comp]
      exact h.denseRange⟩
  obtain ⟨U, hUΩ, hU⟩ := h.exists_unitary h'
  have hV : ∀ a, (Unitary.linearIsometryEquiv.symm U : H →L[ℂ] H) (π a Ω) = π (f a) Ω :=
    fun a => by
      rw [Unitary.coe_symm_linearIsometryEquiv_apply]
      show U (π a Ω) = _
      rw [hU, hUΩ]
      rfl
  refine ⟨Unitary.linearIsometryEquiv.symm U, hV, fun V hV' => Subtype.ext ?_⟩
  exact ContinuousLinearMap.ext fun x => by
    induction x using h.denseRange.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => rw [hV', hV]

/-- The canonical unitary implements the automorphism in the representation. -/
theorem IsGNSTriple.conj_apply (h : π.IsGNSTriple φ Ω) {f : B ≃⋆ₐ[ℂ] B}
    {V : unitary (H →L[ℂ] H)} (hV : ∀ a, (V : H →L[ℂ] H) (π a Ω) = π (f a) Ω) (a : B) :
    (V : H →L[ℂ] H) * π a * star (V : H →L[ℂ] H) = π (f a) := by
  have h1 : (V : H →L[ℂ] H) * π a = π (f a) * (V : H →L[ℂ] H) :=
    ContinuousLinearMap.ext fun x => by
      induction x using h.denseRange.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih b =>
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (π a), ← map_mul, hV, hV,
          map_mul f, map_mul π, mul_apply_eq_comp]
  rw [h1, mul_assoc, Unitary.mul_star_self_of_mem (SetLike.coe_mem _), mul_one]

/-- A unitary that carries the image of a representation into itself carries the generated
algebra into itself. -/
theorem conj_mem_generatedVonNeumannAlgebra (V : unitary (H →L[ℂ] H))
    (hV : ∀ b, ∃ b', (V : H →L[ℂ] H) * π b * star (V : H →L[ℂ] H) = π b') {x : H →L[ℂ] H}
    (hx : x ∈ π.generatedVonNeumannAlgebra) :
    (V : H →L[ℂ] H) * x * star (V : H →L[ℂ] H) ∈ π.generatedVonNeumannAlgebra := by
  let C := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) V
  have hC : ∀ z, C z = (V : H →L[ℂ] H) * z * star (V : H →L[ℂ] H) := fun z =>
    Unitary.conjStarAlgAut_apply _ _
  rw [← hC]
  rw [← SetLike.mem_coe, coe_generatedVonNeumannAlgebra] at hx ⊢
  intro y hy
  have hy' : C.symm y ∈ Set.centralizer (Set.range π) := by
    rintro _ ⟨b, rfl⟩
    apply EquivLike.injective C
    rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, hC]
    obtain ⟨b', hb'⟩ := hV b
    rw [hb']
    exact hy _ ⟨b', rfl⟩
  have h3 := congrArg C (hx _ hy')
  rwa [map_mul, map_mul, StarAlgEquiv.apply_symm_apply] at h3

/-- The inverse of a unitary implementing an automorphism carries the image into itself. -/
theorem exists_star_conj_eq {V : unitary (H →L[ℂ] H)} {f : B ≃⋆ₐ[ℂ] B}
    (hV : ∀ a, (V : H →L[ℂ] H) * π a * star (V : H →L[ℂ] H) = π (f a)) (b : B) :
    ∃ b', ((star V : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * π b *
      star ((star V : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = π b' := by
  refine ⟨f.symm b, ?_⟩
  have h1 := hV (f.symm b)
  rw [StarAlgEquiv.apply_symm_apply] at h1
  rw [Unitary.coe_star, star_star, ← h1]
  simp only [← mul_assoc, Unitary.star_mul_self_of_mem (SetLike.coe_mem _), one_mul]
  rw [mul_assoc, Unitary.star_mul_self_of_mem (SetLike.coe_mem _), mul_one]

/-- A unitary implementing an automorphism carries the generated algebra onto itself. -/
theorem image_conj_generatedVonNeumannAlgebra {V : unitary (H →L[ℂ] H)} {f : B ≃⋆ₐ[ℂ] B}
    (hV : ∀ a, (V : H →L[ℂ] H) * π a * star (V : H →L[ℂ] H) = π (f a)) :
    (fun x => (V : H →L[ℂ] H) * x * star (V : H →L[ℂ] H)) ''
      (π.generatedVonNeumannAlgebra : Set (H →L[ℂ] H)) = π.generatedVonNeumannAlgebra := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx =>
    conj_mem_generatedVonNeumannAlgebra V (fun b => ⟨_, hV b⟩) hx) fun y hy =>
    ⟨_, conj_mem_generatedVonNeumannAlgebra (star V) (exists_star_conj_eq hV) hy, ?_⟩
  show (V : H →L[ℂ] H) * _ * star (V : H →L[ℂ] H) = y
  rw [Unitary.coe_star, star_star]
  simp only [← mul_assoc, Unitary.mul_star_self_of_mem (SetLike.coe_mem _), one_mul]
  rw [mul_assoc, Unitary.mul_star_self_of_mem (SetLike.coe_mem _), mul_one]

/-- An isomorphism of the generated algebra with all bounded operators turns the conjugation by
an implementing unitary into the conjugation by a unitary. -/
theorem exists_unitary_of_starAlgEquiv {V : unitary (H →L[ℂ] H)} {f : B ≃⋆ₐ[ℂ] B}
    (hV : ∀ a, (V : H →L[ℂ] H) * π a * star (V : H →L[ℂ] H) = π (f a))
    (e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ v : unitary (K →L[ℂ] K), ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
      (y : H →L[ℂ] H) = (V : H →L[ℂ] H) * x * star (V : H →L[ℂ] H) →
        e y = v * e x * star (v : K →L[ℂ] K) := by
  let M := π.generatedVonNeumannAlgebra.toStarSubalgebra
  let c : ∀ W : unitary (H →L[ℂ] H),
      (∀ b, ∃ b', (W : H →L[ℂ] H) * π b * star (W : H →L[ℂ] H) = π b') → (M →⋆ₐ[ℂ] M) :=
    fun W hW => ((Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) W).toStarAlgHom.comp M.subtype).codRestrict
      M fun x => by
        show Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) W x ∈ M
        rw [Unitary.conjStarAlgAut_apply]
        exact conj_mem_generatedVonNeumannAlgebra W hW x.2
  have hc : ∀ W hW (x : M), ((c W hW x : M) : H →L[ℂ] H) =
      (W : H →L[ℂ] H) * x * star (W : H →L[ℂ] H) := fun W hW x =>
    Unitary.conjStarAlgAut_apply (S := ℂ) W (x : H →L[ℂ] H)
  let θ : M ≃⋆ₐ[ℂ] M := StarAlgEquiv.ofStarAlgHom (c V fun b => ⟨_, hV b⟩)
    (c (star V) (exists_star_conj_eq hV))
    (StarAlgHom.ext fun x => Subtype.ext (by
      simp only [StarAlgHom.comp_apply, hc, Unitary.coe_star, star_star, ← mul_assoc,
        Unitary.star_mul_self_of_mem (SetLike.coe_mem _), one_mul]
      rw [mul_assoc, Unitary.star_mul_self_of_mem (SetLike.coe_mem _), mul_one]
      rfl))
    (StarAlgHom.ext fun x => Subtype.ext (by
      simp only [StarAlgHom.comp_apply, hc, Unitary.coe_star, star_star, ← mul_assoc,
        Unitary.mul_star_self_of_mem (SetLike.coe_mem _), one_mul]
      rw [mul_assoc, Unitary.mul_star_self_of_mem (SetLike.coe_mem _), mul_one]
      rfl))
  obtain ⟨v, hv⟩ := ((e.symm.trans θ).trans e).exists_unitary_apply_eq_conj
  refine ⟨v, fun x y hxy => ?_⟩
  have hy : y = θ x := Subtype.ext (hxy.trans (hc V (fun b => ⟨_, hV b⟩) x).symm)
  rw [hy, ← hv (e x)]
  simp

/-- Two unitaries that turn the same conjugation of the generated algebra into conjugations
differ by a phase. -/
theorem exists_circle_smul_of_starAlgEquiv {V : unitary (H →L[ℂ] H)} {f : B ≃⋆ₐ[ℂ] B}
    (hV : ∀ a, (V : H →L[ℂ] H) * π a * star (V : H →L[ℂ] H) = π (f a))
    (e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    {v v' : unitary (K →L[ℂ] K)}
    (h : ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
      (y : H →L[ℂ] H) = (V : H →L[ℂ] H) * x * star (V : H →L[ℂ] H) →
        e y = v * e x * star (v : K →L[ℂ] K) ∧ e y = v' * e x * star (v' : K →L[ℂ] K)) :
    ∃ z : Circle, (v' : K →L[ℂ] K) = (z : ℂ) • (v : K →L[ℂ] K) := by
  refine Unitary.exists_circle_smul_eq_of_conj_eq fun T => ?_
  obtain ⟨x, rfl⟩ := EquivLike.surjective e T
  obtain ⟨h1, h2⟩ := h x ⟨_, conj_mem_generatedVonNeumannAlgebra V (fun b => ⟨_, hV b⟩) x.2⟩ rfl
  exact h1.symm.trans h2

/-- Two GNS representations of one functional are quasi-equivalent. -/
theorem IsGNSTriple.isQuasiEquivalent (h : π.IsGNSTriple φ Ω) {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {Θ : K} (h' : ρ.IsGNSTriple φ Θ) : π.IsQuasiEquivalent ρ := by
  obtain ⟨U, -, hU⟩ := h.exists_unitary h'
  let M := π.generatedVonNeumannAlgebra.toStarSubalgebra
  let N := ρ.generatedVonNeumannAlgebra.toStarSubalgebra
  have hC : ∀ b, U.conjStarAlgEquiv (π b) = ρ b := fun b => ContinuousLinearMap.ext fun x => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hU, LinearIsometryEquiv.apply_symm_apply]
  have hmem : ∀ T, U.conjStarAlgEquiv T ∈ ρ.generatedVonNeumannAlgebra ↔
      T ∈ π.generatedVonNeumannAlgebra := by
    intro T
    simp only [← SetLike.mem_coe, coe_generatedVonNeumannAlgebra]
    refine ⟨fun hT y hy => EquivLike.injective U.conjStarAlgEquiv ?_, fun hT y hy => ?_⟩
    · rw [map_mul, map_mul]
      refine hT _ ?_
      rintro _ ⟨b, rfl⟩
      rw [← hC, ← map_mul, ← map_mul, hy _ ⟨b, rfl⟩]
    · obtain ⟨y', rfl⟩ := EquivLike.surjective U.conjStarAlgEquiv y
      rw [← map_mul, ← map_mul, hT y' ?_]
      rintro _ ⟨b, rfl⟩
      apply EquivLike.injective U.conjStarAlgEquiv
      rw [map_mul, map_mul, hC]
      exact hy _ ⟨b, rfl⟩
  let C₁ : M →⋆ₐ[ℂ] N := ((U.conjStarAlgEquiv.toStarAlgHom).comp M.subtype).codRestrict N
    fun x => (hmem _).2 x.2
  let C₂ : N →⋆ₐ[ℂ] M := ((U.conjStarAlgEquiv.symm.toStarAlgHom).comp N.subtype).codRestrict M
    fun y => (hmem _).1 (by
      show U.conjStarAlgEquiv (U.conjStarAlgEquiv.symm _) ∈ _
      rw [StarAlgEquiv.apply_symm_apply]
      exact y.2)
  exact ⟨StarAlgEquiv.ofStarAlgHom C₁ C₂
    (StarAlgHom.ext fun x => Subtype.ext (U.conjStarAlgEquiv.symm_apply_apply _))
    (StarAlgHom.ext fun y => Subtype.ext (U.conjStarAlgEquiv.apply_symm_apply _)),
    fun b x hx => (congrArg U.conjStarAlgEquiv hx).trans (hC b)⟩

end Triples

section Irreducible

variable {B : Type u} [CStarAlgebra B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- An isomorphism of the generated algebra with all bounded operators gives an irreducible
representation quasi-equivalent to the representation. -/
theorem exists_isIrreducibleRep_of_starAlgEquiv [Nontrivial H]
    (e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K),
      (∀ b, e ⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩ = ρ b) ∧ ρ.IsIrreducibleRep ∧
        ρ.IsQuasiEquivalent π := by
  let ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    e.toStarAlgHom.comp (π.codRestrict _ π.apply_mem_generatedVonNeumannAlgebra)
  have hρ : ∀ b, e ⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩ = ρ b := fun b => rfl
  have hK : Nontrivial K := by
    by_contra hK
    rw [not_nontrivial_iff_subsingleton] at hK
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h01 : (1 : π.generatedVonNeumannAlgebra.toStarSubalgebra) = 0 :=
      EquivLike.injective e (Subsingleton.elim _ _)
    exact hx (congrArg (fun T : π.generatedVonNeumannAlgebra.toStarSubalgebra =>
      (T : H →L[ℂ] H) x) h01)
  have hirr : ρ.IsIrreducibleRep := by
    refine ⟨hK, fun S hS hinv => ?_⟩
    have : CompleteSpace S := hS.completeSpace_coe
    set P := S.starProjection with hP
    have hPs : star P = P := isSelfAdjoint_starProjection _
    have key : ∀ b, ρ b * P = P * ρ b * P := fun b => ContinuousLinearMap.ext fun v =>
      ((Submodule.starProjection_eq_self_iff).mpr (hinv b _
        (Submodule.starProjection_apply_mem _ v))).symm
    have hcomm : ∀ b, ρ b * P = P * ρ b := fun b => by
      have := congrArg star (key (star b))
      rw [star_mul, star_mul, star_mul, hPs, ← map_star, star_star, ← mul_assoc] at this
      rw [key b, ← this]
    -- the preimage of `P` is central in the generated algebra
    obtain ⟨p, hp⟩ := EquivLike.surjective e P
    have hpπ : ∀ b, Commute (π b) (p : H →L[ℂ] H) := fun b => by
      have h1 : (⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩ :
          π.generatedVonNeumannAlgebra.toStarSubalgebra) * p =
          p * ⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩ := by
        apply EquivLike.injective e
        rw [map_mul, map_mul, hρ, hp, hcomm]
      exact congrArg Subtype.val h1
    have hPc : ∀ T, P * T = T * P := fun T => by
      obtain ⟨t, rfl⟩ := EquivLike.surjective e T
      rw [← hp, ← map_mul, ← map_mul]
      exact congrArg e
        (Subtype.ext (commute_of_mem_generatedVonNeumannAlgebra t.2 hpπ).eq.symm)
    by_cases hSb : S = ⊥
    · exact Or.inl hSb
    right
    obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).1 hSb
    refine Submodule.eq_top_iff'.2 fun y => ?_
    -- a central projection fixing `s ≠ 0` fixes `rankOne y s s`, a multiple of `y`
    have h1 := congrArg (fun T : K →L[ℂ] K => T s) (hPc (InnerProductSpace.rankOne ℂ y s))
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul] at h1
    rw [show P s = s from Submodule.starProjection_eq_self_iff.2 hs] at h1
    have hy : P y = y := by
      refine smul_right_injective _ ?_ h1
      exact fun h => hs0 (inner_self_eq_zero.1 h)
    exact Submodule.starProjection_eq_self_iff.1 hy
  refine ⟨ρ, hρ, hirr, IsQuasiEquivalent.symm ⟨?_, fun b x hx => ?_⟩⟩
  · exact e.trans (StarAlgEquiv.ofStarAlgHom
      ((StarAlgHom.id ℂ _).codRestrict ρ.generatedVonNeumannAlgebra.toStarSubalgebra
        hirr.mem_generatedVonNeumannAlgebra)
      ρ.generatedVonNeumannAlgebra.toStarSubalgebra.subtype rfl rfl)
  · show e x = ρ b
    rw [← hρ]
    exact congrArg e (Subtype.ext hx)

/-- An irreducible representation quasi-equivalent to `π` identifies the generated algebra of `π`
with all bounded operators. -/
theorem IsIrreducibleRep.exists_equiv_generated (hρ : ρ.IsIrreducibleRep)
    (h : ρ.IsQuasiEquivalent π) :
    ∃ e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K),
      ∀ b, e ⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩ = ρ b := by
  obtain ⟨e, he⟩ := h.symm
  exact ⟨e.trans (StarAlgEquiv.ofStarAlgHom
      ρ.generatedVonNeumannAlgebra.toStarSubalgebra.subtype
      ((StarAlgHom.id ℂ _).codRestrict ρ.generatedVonNeumannAlgebra.toStarSubalgebra
        hρ.mem_generatedVonNeumannAlgebra) rfl rfl), fun b => he b _ rfl⟩

/-- An automorphism keeping the functional of a GNS triple is implemented in every irreducible
representation quasi-equivalent to the GNS representation. -/
theorem IsIrreducibleRep.exists_implementer (hρ : ρ.IsIrreducibleRep) {φ : B →ₗ[ℂ] ℂ} {Ω : H}
    (hπ : π.IsGNSTriple φ Ω) (h : ρ.IsQuasiEquivalent π) (f : B ≃⋆ₐ[ℂ] B)
    (hf : ∀ a, φ (f a) = φ a) :
    ∃ u : unitary (K →L[ℂ] K), ∀ a, ρ (f a) = u * ρ a * star (u : K →L[ℂ] K) := by
  obtain ⟨e, he⟩ := hρ.exists_equiv_generated h
  obtain ⟨V, hV, -⟩ := hπ.existsUnique_implementer f hf
  obtain ⟨v, hv⟩ := exists_unitary_of_starAlgEquiv (hπ.conj_apply hV) e
  refine ⟨v, fun a => ?_⟩
  rw [← he, ← he]
  exact hv _ _ (hπ.conj_apply hV a).symm

/-- Unitaries with the same conjugation on the image of an irreducible representation differ by a
phase. -/
theorem IsIrreducibleRep.exists_circle_smul (hρ : ρ.IsIrreducibleRep)
    {u u' : unitary (K →L[ℂ] K)}
    (h : ∀ a, (u : K →L[ℂ] K) * ρ a * star (u : K →L[ℂ] K) =
      (u' : K →L[ℂ] K) * ρ a * star (u' : K →L[ℂ] K)) :
    ∃ z : Circle, (u' : K →L[ℂ] K) = (z : ℂ) • (u : K →L[ℂ] K) := by
  obtain ⟨c, hc⟩ := hρ.exists_eq_smul_one (y := star (u : K →L[ℂ] K) * (u' : K →L[ℂ] K))
    fun a => by
      have h1 := congrArg (fun T => star (u : K →L[ℂ] K) * T * (u' : K →L[ℂ] K)) (h a)
      simp only [← mul_assoc, Unitary.star_mul_self_of_mem (SetLike.coe_mem _), one_mul] at h1
      simp only [mul_assoc, Unitary.star_mul_self_of_mem (SetLike.coe_mem _), mul_one] at h1
      exact h1
  have hu' : (u' : K →L[ℂ] K) = c • (u : K →L[ℂ] K) := by
    rw [← one_mul (u' : K →L[ℂ] K), ← Unitary.mul_star_self_of_mem u.2, mul_assoc, hc, mul_smul_comm,
      mul_one]
  have := hρ.1
  have hnorm : ‖c‖ = 1 := by
    have h1 := congrArg norm hu'
    rwa [norm_smul, CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary, mul_one,
      eq_comm] at h1
  exact ⟨⟨c, mem_sphere_zero_iff_norm.2 hnorm⟩, hu'⟩

/-- Quasi-equivalent irreducible representations are carried into one another by an isomorphism
of the algebras of all bounded operators. -/
theorem IsIrreducibleRep.exists_starAlgEquiv {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {σ : B →⋆ₐ[ℂ] (L →L[ℂ] L)}
    (hρ : ρ.IsIrreducibleRep) (hσ : σ.IsIrreducibleRep) (h : ρ.IsQuasiEquivalent σ) :
    ∃ F : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (L →L[ℂ] L), ∀ b, F (ρ b) = σ b := by
  obtain ⟨e, he⟩ := hσ.exists_equiv_generated h.symm
  refine ⟨(StarAlgEquiv.ofStarAlgHom
      ((StarAlgHom.id ℂ _).codRestrict ρ.generatedVonNeumannAlgebra.toStarSubalgebra
        hρ.mem_generatedVonNeumannAlgebra)
      ρ.generatedVonNeumannAlgebra.toStarSubalgebra.subtype rfl rfl).trans e, fun b => he b⟩

end Irreducible

end StarAlgHom

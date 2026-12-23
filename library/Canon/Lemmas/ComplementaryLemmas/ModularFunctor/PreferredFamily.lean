/-
Preferred elements of the spaces of the standard spheres with all labels trivial.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface

/-!
# Preferred elements are unique up to sign

* `ComplementaryLemmas.exists_sign`: two families of preferred elements differ by the signs `c ^ (n + 1)`.
* `ComplementaryLemmas.preferred_eq`: the preferred element of a sphere with an even number of holes is
  unique.
* `ComplementaryLemmas.injective_capMap`: capping a hole with the trivial label by a disc loses nothing.
* `ComplementaryLemmas.preferred_ne_zero`: preferred elements are not zero.
-/

open ModularFunctor ModularFunctor.LabelSet TensorProduct

noncomputable section

namespace ComplementaryLemmas

/-- If one of two surfaces has the zero space then so has a disjoint union of both. -/
theorem subsingleton_of_isDisjointUnionVia {L : Type} [LabelSet L] [Finite L] (V : ModularFunctor L)
    {Y₁ Y₂ Z : LabeledExtendedSurface L} {e : _ ≃ₜ _ ⊕ _} (h : Y₁.IsDisjointUnionVia Y₂ Z e)
    (hY : Subsingleton (V.space Y₂)) : Subsingleton (V.space Z) :=
  have : Subsingleton (V.space Y₁ ⊗[ℂ] V.space Y₂) := inferInstance
  (V.disjointUnion.iso e h).toEquiv.subsingleton

open scoped Classical in
/-- Capping a hole with the trivial label by a disc loses nothing. -/
theorem injective_capMap {L : Type} [LabelSet L] [Finite L] (V : ModularFunctor L)
    {Q : ∀ n, StandardSurface (n + 1)} (hD : (Q 0).toExtendedSurface.IsDisk) {n : ℕ}
    (C : StandardSurface.Capping L Q n) : Function.Injective (C.capMap V) := by
  let t₀ : stdPLCircle := (Q 0).circle.symm 1
  have hpar {Y : ExtendedSurface} {i j : Y.boundaryIndex} (h : Y.param i t₀ = Y.param j t₀) :
      i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨t₀, rfl⟩ ⟨t₀, h.symm⟩
  have hlc : C.last ≠ C.cap := fun h => by
    have := C.disjointUnion_last t₀
    rw [h, C.disjointUnion_cap t₀] at this
    exact Sum.inr_ne_inl this
  have hQ (i : (Q 0).boundaryIndex) : i = (Q 0).numbering 0 := by
    rw [← (Q 0).numbering.apply_symm_apply i]
    exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)
  -- a labelling that is trivial on the disc is trivial
  have key (m : C.surface.GluingLabelings (Equiv.swap C.last C.cap)
      ((Q n).labeled fun _ => (one : L)) C.gluing) (hm : m.1 C.cap = one) : m = C.oneLabeling := by
    refine Subtype.ext (funext fun i => ?_)
    show m.1 i = one
    by_cases hi : i = C.cap
    · rw [hi, hm]
    by_cases hi' : i = C.last
    · have := m.2.1 C.cap (by rwa [Equiv.swap_apply_right])
      rw [Equiv.swap_apply_right, hm, dual_one] at this
      rw [hi', this]
    have hτ : Equiv.swap C.last C.cap i = i := Equiv.swap_apply_of_ne_of_ne hi' hi
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := C.isDisjointUnionVia.1.2.2.2.2.2.2.1 i
    · obtain ⟨k, rfl⟩ := (Q (n + 1)).numbering.surjective j
      induction k using Fin.lastCases with
      | last => exact absurd (hpar (C.disjointUnion.injective
          ((hj t₀).trans (C.disjointUnion_last t₀).symm))) hi'
      | cast k =>
        obtain ⟨i', h₁, h₂⟩ := C.gluing_param k
        obtain rfl : i' = i := hpar (C.disjointUnion.injective ((h₂ t₀).trans (hj t₀).symm))
        exact m.2.2 ((Q n).numbering k) i' hτ h₁
    · rw [hQ j] at hj
      exact absurd (hpar (C.disjointUnion.injective
        ((hj t₀).trans (C.disjointUnion_cap t₀).symm))) hi
  -- all other labellings have the zero space
  have hzero (m : C.surface.GluingLabelings (Equiv.swap C.last C.cap)
      ((Q n).labeled fun _ => (one : L)) C.gluing) (hm : m.1 C.cap ≠ one) :
      Subsingleton (V.space ⟨C.surface, m.1⟩) := by
    choose f₁ hf₁ using C.isDisjointUnionVia.1.2.2.2.2.2.2.2.1
    let Y₁ : LabeledExtendedSurface L := ⟨(Q (n + 1)).toExtendedSurface, m.1 ∘ f₁⟩
    let Y₂ : LabeledExtendedSurface L := ⟨(Q 0).toExtendedSurface, fun _ => m.1 C.cap⟩
    have h : Y₁.IsDisjointUnionVia Y₂ ⟨C.surface, m.1⟩ C.disjointUnion := by
      refine ⟨C.isDisjointUnionVia.1, fun j i hi => ?_, fun j i hi => ?_⟩
      · exact congrArg m.1 (hpar (C.disjointUnion.injective ((hi t₀).trans (hf₁ i t₀).symm)))
      · rw [hQ i] at hi
        exact congrArg m.1 (hpar (C.disjointUnion.injective
          ((hi t₀).trans (C.disjointUnion_cap t₀).symm)))
    exact subsingleton_of_isDisjointUnionVia V h
      (Module.finrank_zero_iff.1 ((V.disk Y₂ hD ((Q 0).numbering 0)).2 hm))
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (V.gluing.iso (Z := (Q n).labeled fun _ => (one : L)) C.gluing
    C.isGluingVia).map_eq_zero_iff.1 (DFinsupp.ext fun m => ?_)
  by_cases hm : m.1 C.cap = one
  · rw [key m hm]
    exact (V.disjointUnion.iso (Y₁ := (Q (n + 1)).labeled fun _ => one)
      (Y₂ := (Q 0).labeled fun _ => one) (Z := ⟨C.surface, fun _ => one⟩) C.disjointUnion
        C.isDisjointUnionVia).map_eq_zero_iff.1 hx
  · exact (hzero m hm).elim _ _

variable {L : Type} [LabelSet L] [Finite L] {V : ModularFunctor.WithDuality L}
  {Q : ∀ n, StandardSurface (n + 1)}
  {ψ : ((Q 0).labeled fun _ => (one : L)).Hom ((Q 0).labeled fun _ => (one : L)).reverse}
  {C : ∀ n, StandardSurface.Capping L Q n}
  {β β' : ∀ n, V.space ((Q n).labeled fun _ => (one : L))}

/-- Two families of preferred elements differ by the signs `c ^ (n + 1)`, where `c ^ 2 = 1`. -/
theorem exists_sign (hD : (Q 0).toExtendedSurface.IsDisk) (hβ : IsPreferredFamily V Q ψ C β)
    (hβ' : IsPreferredFamily V Q ψ C β') :
    ∃ c : ℂ, c ^ 2 = 1 ∧ ∀ n, β' n = c ^ (n + 1) • β n := by
  have h1 : Module.finrank ℂ (V.space ((Q 0).labeled fun _ => (one : L))) = 1 :=
    (V.disk _ hD ((Q 0).numbering 0)).1 rfl
  have h0 : β 0 ≠ 0 := by
    intro h
    have := hβ.1.2
    rw [h] at this
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 h1 (β' 0)
  have hc2 : c ^ 2 = 1 := by
    have := hβ'.1.2
    rw [← hc, map_smul, map_smul, LinearMap.smul_apply, map_smul, hβ.1.2] at this
    simpa [sq] using this
  refine ⟨c, hc2, fun n => ?_⟩
  induction n with
  | zero => simpa using hc.symm
  | succ n ih =>
    have h := hβ'.2 n
    rw [ih, map_smul, hβ.2 n, ← hc, TensorProduct.tmul_smul] at h
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ h0
    have h' := congrArg (TensorProduct.rid ℂ _ ∘ LinearMap.lTensor _ f) h
    simp only [Function.comp_apply, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h'
    rw [smul_comm, smul_comm c] at h'
    have h'' := congrArg (c • ·) (smul_right_injective _ hf h')
    simp only [smul_smul, ← sq, hc2, one_smul] at h''
    rw [← h'', pow_succ' c (n + 1)]

/-- The preferred element of a sphere with an even number of holes is unique. -/
theorem preferred_eq (hD : (Q 0).toExtendedSurface.IsDisk) (hβ : IsPreferredFamily V Q ψ C β)
    (hβ' : IsPreferredFamily V Q ψ C β') {n : ℕ} (hn : Odd n) : β' n = β n := by
  obtain ⟨c, hc, h⟩ := exists_sign hD hβ hβ'
  obtain ⟨k, rfl⟩ := hn
  have : c ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, hc, one_pow]
  rw [h, this, one_smul]

/-- Preferred elements are not zero. -/
theorem preferred_ne_zero (hD : (Q 0).toExtendedSurface.IsDisk) (hβ : IsPreferredFamily V Q ψ C β)
    (n : ℕ) : β n ≠ 0 := by
  induction n with
  | zero =>
    intro h
    have := hβ.1.2
    rw [h] at this
    simp at this
  | succ n ih =>
    intro h
    refine ih (injective_capMap V.toModularFunctor hD (C n) ?_)
    rw [hβ.2, h, TensorProduct.zero_tmul, map_zero]

end ComplementaryLemmas

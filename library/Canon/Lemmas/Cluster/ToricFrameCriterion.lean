import Canon.Cluster.ToricFrame
import Canon.Lemmas.QuantumTorus.FractionField

/-!
# A criterion for toric frames

Everything here is a helper for proofs; no notion of the library is defined in this file.

A map `M` from `ι → ℤ` to the skew field of fractions of a quantum torus is a toric frame exactly
when, for some isomorphism `η` of `ι → ℤ` with the lattice of the quantum torus, its values
multiply by the rule of the quantum torus of the form transported by `η`, they are linearly
independent over the ground ring, and every element of the skew field is a fraction of two
elements of their span.

## Main results

* `Cluster.IsToricFrame.mul`, `Cluster.IsToricFrame.linearIndependent`,
  `Cluster.IsToricFrame.exists_fraction`: the three properties of a toric frame.
* `Cluster.isToricFrame_of_mul`: the three properties make a toric frame.
* `Cluster.isToricFrame_iff`: the criterion.
-/

namespace Cluster

open Skein

variable {R : Type*} [CommRing R] [IsDomain R] {v : Rˣ} {L : Type*} [AddCommGroup L]
  [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*}
  {M : (ι → ℤ) → QuantumTorus.FractionField R v ω}

/-- The values of a map presented by an automorphism `φ` and a lattice isomorphism `η` multiply
by the rule of the quantum torus of the form transported by `η`. -/
theorem IsToricFrame.mul
    {φ : QuantumTorus.FractionField R v ω ≃ₐ[R] QuantumTorus.FractionField R v ω}
    {η : (ι → ℤ) ≃+ L}
    (h : ∀ c, M c = φ (QuantumTorus.toFractionField v ω (QuantumTorus.e v ω (η c))))
    (c d : ι → ℤ) : M c * M d = (v ^ ω (η c) (η d)) • M (c + d) := by
  rw [h c, h d, h (c + d), ← map_mul, QuantumTorus.FractionField.toFractionField_e_mul, map_smul,
    map_add, Units.smul_def]

/-- A toric frame multiplies by the rule of the quantum torus of the form transported by a
lattice isomorphism. -/
theorem IsToricFrame.exists_mul (h : IsToricFrame v ω M) :
    ∃ η : (ι → ℤ) ≃+ L, ∀ c d, M c * M d = (v ^ ω (η c) (η d)) • M (c + d) := by
  obtain ⟨φ, η, hM⟩ := h
  exact ⟨η, IsToricFrame.mul hM⟩

/-- The values of a toric frame are linearly independent over the ground ring. -/
theorem IsToricFrame.linearIndependent (h : IsToricFrame v ω M) : LinearIndependent R M := by
  obtain ⟨φ, η, hM⟩ := h
  have h1 : LinearIndependent R (fun c : ι → ℤ => QuantumTorus.e v ω (η c)) :=
    (QuantumTorus.linearIndependent_e (q := v) (ω := ω)).comp η η.injective
  have h2 := h1.map' (φ.toLinearMap ∘ₗ (QuantumTorus.toFractionField v ω).toLinearMap)
    (LinearMap.ker_eq_bot.2 (φ.injective.comp QuantumTorus.toFractionField_injective))
  have h3 : M = (φ.toLinearMap ∘ₗ (QuantumTorus.toFractionField v ω).toLinearMap) ∘
      fun c : ι → ℤ => QuantumTorus.e v ω (η c) := funext hM
  rw [h3]
  exact h2

/-- The values of a toric frame are not zero. -/
theorem IsToricFrame.ne_zero (h : IsToricFrame v ω M) (c : ι → ℤ) : M c ≠ 0 :=
  h.linearIndependent.ne_zero c

/-- A toric frame takes the value `1` at the zero vector. -/
theorem IsToricFrame.apply_zero (h : IsToricFrame v ω M) : M 0 = 1 := by
  obtain ⟨φ, η, hM⟩ := h
  rw [hM 0, map_zero, QuantumTorus.e_zero, map_one, map_one]

/-- The image of the quantum torus under the automorphism of a presentation of a toric frame
lies in the span of the values of the frame. -/
theorem IsToricFrame.apply_mem_span
    {φ : QuantumTorus.FractionField R v ω ≃ₐ[R] QuantumTorus.FractionField R v ω}
    {η : (ι → ℤ) ≃+ L}
    (h : ∀ c, M c = φ (QuantumTorus.toFractionField v ω (QuantumTorus.e v ω (η c))))
    (t : QuantumTorus R v ω) :
    φ (QuantumTorus.toFractionField v ω t) ∈ Submodule.span R (Set.range M) := by
  have ht : t ∈ Submodule.span R (Set.range (QuantumTorus.e v ω)) := by
    rw [QuantumTorus.span_e]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun t _ =>
    φ (QuantumTorus.toFractionField v ω t) ∈ Submodule.span R (Set.range M)) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨η.symm a, ?_⟩
    rw [h, AddEquiv.apply_symm_apply]
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ r hx

/-- Every element of the skew field is a left fraction of two elements of the span of the values
of a toric frame. -/
theorem IsToricFrame.exists_fraction (h : IsToricFrame v ω M)
    (x : QuantumTorus.FractionField R v ω) :
    ∃ a ∈ Submodule.span R (Set.range M), ∃ b ∈ Submodule.span R (Set.range M),
      a ≠ 0 ∧ x = a⁻¹ * b := by
  obtain ⟨φ, η, hM⟩ := h
  obtain ⟨P, Q, hQ, hx⟩ := QuantumTorus.FractionField.exists_eq_inv_mul (φ.symm x)
  refine ⟨φ (QuantumTorus.toFractionField v ω Q), IsToricFrame.apply_mem_span hM Q,
    φ (QuantumTorus.toFractionField v ω P), IsToricFrame.apply_mem_span hM P, ?_, ?_⟩
  · rw [Ne, EmbeddingLike.map_eq_zero_iff]
    exact QuantumTorus.toFractionField_ne_zero hQ
  · rw [← map_inv₀, ← map_mul, ← hx, AlgEquiv.apply_symm_apply]

/-- A map whose values multiply by the rule of the quantum torus of the form transported by a
lattice isomorphism, are linearly independent and have every element of the skew field as a
left fraction of two elements of their span is a toric frame. -/
theorem isToricFrame_of_mul (η : (ι → ℤ) ≃+ L)
    (hmul : ∀ c d, M c * M d = (v ^ ω (η c) (η d)) • M (c + d)) (hli : LinearIndependent R M)
    (hfrac : ∀ x : QuantumTorus.FractionField R v ω, ∃ a ∈ Submodule.span R (Set.range M),
      ∃ b ∈ Submodule.span R (Set.range M), a ≠ 0 ∧ x = a⁻¹ * b) :
    IsToricFrame v ω M := by
  have h0 : M 0 = 1 := by
    have h1 : M 0 * M 0 = M 0 := by simpa using hmul 0 0
    exact mul_left_cancel₀ (hli.ne_zero 0) (h1.trans (mul_one _).symm)
  let f : QuantumTorus R v ω →ₐ[R] QuantumTorus.FractionField R v ω :=
    QuantumTorus.lift (fun a => M (η.symm a))
      (fun a b => by
        have h1 := hmul (η.symm a) (η.symm b)
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, Units.smul_def] at h1
        rw [h1, map_add])
      (by rw [map_zero, h0])
  have hf : ∀ a, f (QuantumTorus.e v ω a) = M (η.symm a) := QuantumTorus.lift_e _ _ _
  have hli' : LinearIndependent R (fun a : L => M (η.symm a)) :=
    hli.comp η.symm η.symm.injective
  have hfl : ∀ x, f x = Finsupp.linearCombination R (fun a : L => M (η.symm a))
      ((QuantumTorus.basis v ω).repr x) := by
    intro x
    have h : f.toLinearMap = Finsupp.linearCombination R (fun a : L => M (η.symm a)) ∘ₗ
        (QuantumTorus.basis v ω).repr.toLinearMap := by
      apply QuantumTorus.linearMap_ext
      intro a
      simp [hf, QuantumTorus.repr_e]
    exact LinearMap.congr_fun h x
  have hinj : Function.Injective f := by
    intro x y hxy
    rw [hfl, hfl] at hxy
    exact (QuantumTorus.basis v ω).repr.injective (hli' hxy)
  have hrange : ∀ a ∈ Submodule.span R (Set.range M), ∃ t, f t = a := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ => ∃ t, f t = a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨c, rfl⟩
      exact ⟨QuantumTorus.e v ω (η c), by rw [hf, AddEquiv.symm_apply_apply]⟩
    · exact ⟨0, map_zero f⟩
    · rintro x y _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, map_add f s t⟩
    · rintro r x _ ⟨t, rfl⟩
      exact ⟨r • t, map_smul f r t⟩
  have hsurj : Function.Surjective (QuantumTorus.FractionField.lift f hinj) := by
    refine QuantumTorus.FractionField.lift_surjective f hinj fun d => ?_
    obtain ⟨a, ha, b, hb, ha0, rfl⟩ := hfrac d
    obtain ⟨Q, rfl⟩ := hrange a ha
    obtain ⟨P, rfl⟩ := hrange b hb
    exact ⟨P, Q, fun hQ => ha0 (by rw [hQ, map_zero]), rfl⟩
  refine ⟨AlgEquiv.ofBijective (QuantumTorus.FractionField.lift f hinj)
    ⟨QuantumTorus.FractionField.lift_injective f hinj, hsurj⟩, η, fun c => ?_⟩
  have h1 : QuantumTorus.FractionField.lift f hinj
      (QuantumTorus.toFractionField v ω (QuantumTorus.e v ω (η c))) = M c := by
    rw [QuantumTorus.FractionField.lift_toFractionField, hf, AddEquiv.symm_apply_apply]
  exact h1.symm

/-- A criterion for toric frames without automorphisms: a map is a toric frame exactly when,
for some lattice isomorphism `η`, its values multiply by the rule of the quantum torus of the
form transported by `η`, they are linearly independent, and every element of the skew field is
a left fraction of two elements of their span. -/
theorem isToricFrame_iff :
    IsToricFrame v ω M ↔ ∃ η : (ι → ℤ) ≃+ L,
      (∀ c d, M c * M d = (v ^ ω (η c) (η d)) • M (c + d)) ∧ LinearIndependent R M ∧
      ∀ x : QuantumTorus.FractionField R v ω, ∃ a ∈ Submodule.span R (Set.range M),
        ∃ b ∈ Submodule.span R (Set.range M), a ≠ 0 ∧ x = a⁻¹ * b := by
  constructor
  · intro h
    obtain ⟨η, hη⟩ := h.exists_mul
    exact ⟨η, hη, h.linearIndependent, h.exists_fraction⟩
  · rintro ⟨η, hmul, hli, hfrac⟩
    exact isToricFrame_of_mul η hmul hli hfrac

end Cluster

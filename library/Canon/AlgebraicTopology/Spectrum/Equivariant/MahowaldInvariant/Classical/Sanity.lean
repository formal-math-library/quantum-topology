import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.Classical
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.MahowaldTwo
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.NullClasses
import Canon.Lemmas.ComplementaryLemmas.EulerClassExact

namespace ComplementaryLemmas.ClassicalMahowaldSanity

open OnePoint SignSphere SymmetricSpectrum

/-- On fixed points `a_σ` is the identity of `S⁰`. -/
theorem fixedPoints_eulerClass : C2SphereMap.eulerClass.fixedPoints = .id (sphere 0) := by
  refine ContinuousMap.ext fun z => ?_
  refine (isEmbedding_incl 0 1).injective ((C2SphereMap.exists_incl_eq _ z).choose_spec.trans ?_)
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (Prod.ext (Subsingleton.elim _ _) rfl)

/-- The constant map of `S⁰` does not represent the unit. -/
theorem toStem_const_ne_one :
    C2SphereMap.toStem ⟨0, 0, 0, 0, .const _ ∞, rfl, fun _ => rfl⟩ ≠ 1 := fun h =>
  C2SphereMap.not_null_of_toStem_eq_one h (.refl _ rfl)

/-- A class of `π_★^{C₂}(S⁰)` is a multiple of `a_σ` exactly if its underlying map is stably
null-homotopic. -/
theorem exists_eq_mul_eulerClass_iff (x : C2Stem) :
    (∃ γ : C2Stem, x = γ * C2SphereMap.eulerClass.toStem) ↔ ∃ f : C2SphereMap, f.toStem = x ∧
      f.map.HomotopicWith (.const _ ∞) fun g => g ∞ = ∞ :=
  C2SphereMap.exists_eq_mul_eulerClass_iff x

/-- The fixed-point map is the restriction to the fixed points. -/
theorem incl_fixedPoints (f : C2SphereMap) (z : sphere f.p) :
    incl f.m f.n (f.fixedPoints z) = f.map (incl f.p f.q z) :=
  (f.exists_incl_eq z).choose_spec

/-- `M(1)` in degree `0`: the unit of `π_★^{C₂}(S⁰)` is an equivariant Mahowald invariant of a
preimage of the class of the identity of `S²`. -/
theorem one_mem_mahowaldCandidates {α : stableStem 0}
    (hα : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) α) :
    (1 : C2Stem) ∈ mahowaldCandidates α := by
  let f : C2SphereMap := ⟨2, 0, 2, 0, .id _, rfl, fun _ => rfl⟩
  have hf : f.toStem = 1 := congrArg ((↑) : C2StableMap → C2Stem) (Subtype.ext
    (Prod.ext rfl extend_id))
  refine ⟨f, rfl, ?_, hf ▸ C2SphereMap.one_mem_mahowaldInvariant⟩
  have : f.fixedPoints = .id (sphere 2) := ContinuousMap.ext fun z =>
    (isEmbedding_incl 2 0).injective (f.exists_incl_eq z).choose_spec
  exact this ▸ hα

/-- The equivariant invariants that belong to a class of `π_l(S⁰)` have degree `l + kσ` with
`k ≥ 0`. -/
theorem degree_of_mem_mahowaldCandidates {l : ℤ} {α : stableStem l} {f : C2SphereMap}
    (h : f.toStem ∈ mahowaldCandidates α) :
    (f.p - f.m : ℤ) = l ∧ (f.n : ℤ) ≤ f.q := by
  obtain ⟨g, hg, ⟨j, hp, hm, -⟩, h⟩ := h
  obtain ⟨k, hk⟩ := C2SphereMap.exists_degree_eq h
  rw [C2SphereMap.degree_toStem, C2SphereMap.degree_toStem] at hk
  have h₁ : (f.p - f.m : ℤ) = g.p - g.m + 0 := congrArg (fun v : ℤ × ℤ => v.1) hk
  have h₂ : (f.q - f.n : ℤ) = g.q - g.n + k := congrArg (fun v : ℤ × ℤ => v.2) hk
  constructor <;> omega

/-- The Mahowald invariant does not lower the stem: `M(α) ⊆ π_{l+k}(S⁰)` with `k ≥ 0` for
`α ∈ π_l(S⁰)`. -/
theorem le_of_mem_classicalMahowaldInvariant {l k : ℤ} {α : stableStem l} {x : stableStem k}
    (h : ⟨k, x⟩ ∈ classicalMahowaldInvariant α) : l ≤ k := by
  obtain ⟨f, hf, -, j, hd, he, -⟩ := h
  obtain ⟨h₁, h₂⟩ := degree_of_mem_mahowaldCandidates hf
  simp only at hd he
  omega

/-- The Mahowald invariant does not contain `0`. -/
theorem ne_zero_of_mem_classicalMahowaldInvariant {l k : ℤ} {α : stableStem l} {x : stableStem k}
    (h : ⟨k, x⟩ ∈ classicalMahowaldInvariant α) : x ≠ 0 := by
  rintro rfl
  obtain ⟨g, ⟨f, -, -, hg⟩, -, hx⟩ := h
  obtain ⟨g', h', hnull⟩ := EquivariantStems.exists_null_of_isStableClass hx
  exact C2SphereMap.not_null_of_mem_mahowaldInvariant (h' ▸ hg) hnull

/-- The unit of `π_0(S⁰)`, in the form in which it occurs here, exists. -/
theorem exists_isStableClass_id :
    ∃ u : stableStem 0, IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u :=
  ⟨_, 0, rfl, rfl, rfl, rfl⟩

/-- **`M(2) = η`**: the Mahowald invariant of twice the unit is the class of the Hopf map. -/
theorem classicalMahowaldInvariant_two {u : stableStem 0}
    (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u) :
    classicalMahowaldInvariant (u + u) = {⟨1, stableStem.eta⟩} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨EquivariantStems.hopfData,
    EquivariantStems.exists_hopfData_mem hu,
    fun g ⟨_, hq, hf, h⟩ => EquivariantStems.sub_le_one_of_mem hu hq hf h,
    EquivariantStems.isStableClass_hopf⟩, ?_⟩
  rintro x ⟨g, ⟨f, hq, hf, h⟩, hmax, hx⟩
  exact EquivariantStems.eq_eta_of_mem hu hq hf h
    (hmax EquivariantStems.hopfData (EquivariantStems.exists_hopfData_mem hu)) hx

/-- The candidates of highest degree matter: `2` is its own equivariant invariant, in degree `0`. -/
theorem exists_mem_mahowaldCandidates_two {u : stableStem 0}
    (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u) :
    ∃ g : C2SphereMap, g.q = g.n ∧ g.toStem ∈ mahowaldCandidates (u + u) :=
  EquivariantStems.exists_double_mem hu

end ComplementaryLemmas.ClassicalMahowaldSanity

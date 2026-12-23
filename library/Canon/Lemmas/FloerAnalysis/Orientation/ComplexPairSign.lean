/-
The sign of a path from a pair of operators on the strip to a complex linear one.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ComplexPath
import Canon.Lemmas.FloerAnalysis.Orientation.PairSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings

/-!
# Pairs of operators and second complex structures

Let the fibre have a second complex structure, which commutes with `i` and keeps the real vectors,
such as `(u, v) ↦ (-v, u)` on pairs.  The operators of the potentials that commute with it have one
complex orientation.  Hence a path from a pair of operators to such an operator computes the
official sign of the second operator of the pair, up to one constant.

## Main definitions

* `FloerAnalysis.Orientation.IsRealStructure`: the second complex structures.
* `FloerAnalysis.Orientation.exchange`: the exchange of the parts of a pair.

## Main results

* `FloerAnalysis.Orientation.IsModelSign.eq_of_isComplexFraming`: the complex orientation.
* `FloerAnalysis.Orientation.IsModelSign.exists_forall_transportSign_eq`: the sign of a path.
-/

open Set SingularInstanton HeegaardFloer FarFloer.Signs SeidelSmith
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ} {S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a' b' : Fin d → ℝ}
  {a b : Fin n → ℝ}

section ComplexStructure

variable {m : ℕ}

/-- A linear map of the fibre applied to the values of a section. -/
def mapSection (j : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) :
    (ℝ × ℝ → Fin m → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin m → ℂ) :=
  j.toLinearMap.compLeft (ℝ × ℝ)

/-- A second complex structure of the fibre that commutes with `i` and keeps the real vectors. -/
structure IsRealStructure (j : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) : Prop where
  map_map : ∀ z, j (j z) = -z
  map_smul_I : ∀ z, j (Complex.I • z) = Complex.I • j z
  map_mem : ∀ v ∈ realVectors m, j v ∈ realVectors m

variable {j : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {T : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
  {A B : Fin m → ℝ}

/-- The operator of a potential that commutes with the structure commutes with it. -/
theorem IsRealStructure.modelOperator_map (hj : IsRealStructure j)
    (hT : ∀ p ∈ strip, ∀ z, T p (j z) = j (T p z)) {u : ℝ × ℝ → Fin m → ℂ}
    (hu : u ∈ stripSections m) :
    modelOperator T (mapSection j u) = mapSection j (modelOperator T u) :=
  fieldOperator_comp j (fun _ _ v => hj.map_smul_I v) (fun p hp v => (hT p hp v).symm)
    hu.1.2.1

/-- Forms are kept by the structure. -/
theorem map_mem_stripForms {q : (ℝ × ℝ → Fin m → ℂ) → ℝ} (hq : q ∈ stripForms m) :
    (fun u => -q (mapSection j u)) ∈ stripForms m := by
  obtain ⟨p, ℓ, hp, rfl⟩ := hq
  exact ⟨p, -ℓ.comp j, hp, rfl⟩

/-- **Complex framings exist** if the potential commutes with the structure. -/
theorem IsRealStructure.exists_isComplexFraming (hj : IsRealStructure j) (hA : IsGeneric A)
    (hB : IsGeneric B) (hTp : IsPotential A B T) (hT : ∀ p ∈ strip, ∀ z, T p (j z) = j (T p z)) :
    ∃ g : StripBorder m, g.IsComplexFraming (modelOperator T) (mapSection j) (mapSection j)
      (stripSections m) (stripTargets m) (stripForms m) := by
  have hM := stripModel m
  have hR := hM.realises _ _ _ hA hB hTp
  obtain ⟨f, hf⟩ := (realisation m).exists_framing hR (hM.isFredholm _ _ _ hA hB hTp)
  have hJJ (u : ℝ × ℝ → Fin m → ℂ) : mapSection j (mapSection j u) = -u :=
    funext fun p => hj.map_map (u p)
  have hJT : ∀ f ∈ targetSubmodule m, mapSection j f ∈ targetSubmodule m :=
    fun f hf => comp_mem_stripTargets j hf
  have hQ (q) (hq : q ∈ stripForms m) : IsLinearMap ℝ fun u : sectionSubmodule m => q u := by
    obtain ⟨p, ℓ, -, rfl⟩ := hq
    exact ⟨fun u v => map_add ℓ _ _, fun c u => map_smul ℓ c _⟩
  have hsep (u) (hu : u ∈ sectionSubmodule m) (h : ∀ q ∈ stripForms m, q u = 0) : u = 0 := by
    funext p
    by_cases hp : p ∈ strip
    · by_contra hne
      obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (u p) (norm_ne_zero_iff.2 hne)
      exact hne (norm_eq_zero.1 (hℓ.symm.trans (h _ ⟨p, ℓ, hp, rfl⟩)))
    · exact hu.1.1 p hp
  obtain ⟨g, hg, -⟩ := FurtherProofs.InstantonKnot.exists_isComplexFraming_of_isFraming
    (J := mapSection j) (J' := mapSection j) hf hf.1 hR.isLinearMap
    ((mapSection j).comp (sectionSubmodule m).subtype).isLinear
    (fun u hu => comp_mem_stripSections j hj.map_mem hu) (fun u _ => hJJ u)
    ((mapSection j).comp (targetSubmodule m).subtype).isLinear hJT (fun f _ => hJJ f) hJT
    (fun u hu => hj.modelOperator_map hT hu) hQ hsep (fun q hq => map_mem_stripForms hq)
  exact ⟨g, hg⟩

/-- **The complex orientation**: complex framings of all potentials that commute with the structure
have the same sign. -/
theorem IsModelSign.eq_of_isComplexFraming (hA : IsGeneric A) (hB : IsGeneric B)
    {sgn : (ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) → StripBorder m → ℤ}
    (h : IsModelSign A B sgn) (hj : IsRealStructure j)
    {T : Fin 2 → ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} (hTp : ∀ i, IsPotential A B (T i))
    (hT : ∀ i, ∀ p ∈ strip, ∀ z, T i p (j z) = j (T i p z)) {g : Fin 2 → StripBorder m}
    (hg : ∀ i, (g i).IsComplexFraming (modelOperator (T i)) (mapSection j) (mapSection j)
      (stripSections m) (stripTargets m) (stripForms m)) :
    sgn (T 1) (g 1) = sgn (T 0) (g 0) := by
  have hM := stripModel m
  let γ : ℝ → ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) := fun τ p => (1 - τ) • T 0 p + τ • T 1 p
  have hγ : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential A B (γ τ) := fun τ hτ =>
    convex_isPotential A B (hTp 0) (hTp 1) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hγc : IsSupContinuous γ (Icc 0 1) := by
    obtain ⟨C, hC⟩ := (hTp 0).exists_bound
    obtain ⟨C', hC'⟩ := (hTp 1).exists_bound
    exact isSupContinuous_segment continuousOn_id fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))
  have hγj (τ) : ∀ p ∈ strip, ∀ z, γ τ p (j z) = j (γ τ p z) := fun p hp z => by
    simp only [γ, add_apply, smul_apply, map_add, map_smul, hT 0 p hp, hT 1 p hp]
  have e0 : γ 0 = T 0 := funext fun p => by simp only [γ]; module
  have e1 : γ 1 = T 1 := funext fun p => by simp only [γ]; module
  have hex (τ : ℝ) : ∃ f : StripBorder m, (τ ∈ Icc (0 : ℝ) 1 →
      f.IsComplexFraming (modelOperator (γ τ)) (mapSection j) (mapSection j) (stripSections m)
        (stripTargets m) (stripForms m)) ∧ (τ = 0 → f = g 0) ∧ (τ = 1 → f = g 1) := by
    by_cases h0 : τ = 0
    · exact ⟨g 0, fun _ => by rw [h0, e0]; exact hg 0, fun _ => rfl, fun h1 => by simp_all⟩
    by_cases h1 : τ = 1
    · exact ⟨g 1, fun _ => by rw [h1, e1]; exact hg 1, fun h0 => by simp_all, fun _ => rfl⟩
    by_cases hτ : τ ∈ Icc (0 : ℝ) 1
    · obtain ⟨f, hf⟩ := hj.exists_isComplexFraming hA hB (hγ τ hτ) (hγj τ)
      exact ⟨f, fun _ => hf, fun h => (h0 h).elim, fun h => (h1 h).elim⟩
    · exact ⟨g 0, fun h => (hτ h).elim, fun h => (h0 h).elim, fun h => (h1 h).elim⟩
  choose f hf hf0 hf1 using hex
  have hJT : ∀ f ∈ targetSubmodule m, mapSection j f ∈ targetSubmodule m :=
    fun f hf => comp_mem_stripTargets j hf
  have key := (realisation m).transportSign_of_isComplexFraming (D := fun τ => modelOperator (γ τ))
    (L := fun τ => modelMap m (γ τ)) (J := fun _ => mapSection j) (JT := fun _ => mapSection j)
    (fun τ hτ => hM.realises _ _ _ hA hB (hγ τ hτ))
    (fun τ hτ => hM.isFredholm _ _ _ hA hB (hγ τ hτ))
    (hM.continuousOn _ _ _ _ hA hB hγ hγc)
    (fun τ _ u hu => ⟨comp_mem_stripSections j hj.map_mem hu, funext fun p => hj.map_map (u p),
      hj.modelOperator_map (hγj τ) hu⟩)
    (fun _ _ => ⟨mapSection j, fun _ _ => rfl, fun f => funext fun p => hj.map_map (f p)⟩)
    (fun f hf => ⟨fun _ => (realisation m).tgt ⟨_, hJT f hf⟩, continuousOn_const,
      fun _ _ => ⟨hJT f hf, rfl⟩⟩)
    (fun q hq => by
      obtain ⟨ℓ, hℓ⟩ := (realisation m).exists_form _ (map_mem_stripForms (j := j) hq)
      exact ⟨fun _ => ℓ, continuousOn_const, fun _ _ => ⟨map_mem_stripForms hq, hℓ⟩⟩)
    (f := f) hf
  rw [hf0 0 rfl, hf1 1 rfl] at key
  have hfr (i) : IsModelFraming (g i) (T i) := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hg i
    exact h
  have := h.transport γ (g 0) (g 1) 1 hγ hγc (e0 ▸ hfr 0) (e1 ▸ hfr 1) key
  rwa [e0, e1, one_mul] at this

end ComplexStructure

/-- The exchange `(u, v) ↦ (-v, u)`. -/
def exchange (d : ℕ) : (Fin (d + d) → ℂ) →L[ℝ] (Fin (d + d) → ℂ) :=
  (joinSplitting d d).inr.comp (joinSplitting d d).fst -
    (joinSplitting d d).inl.comp (joinSplitting d d).snd

/-- The exchange is a complex structure of the pairs. -/
theorem isRealStructure_exchange : IsRealStructure (exchange d) where
  map_map z := by
    have h : exchange d (exchange d z) = -((joinSplitting d d).inl ((joinSplitting d d).fst z) +
        (joinSplitting d d).inr ((joinSplitting d d).snd z)) := by
      simp only [exchange, sub_apply, ContinuousLinearMap.comp_apply, map_sub,
        FibreSplitting.fst_inl, FibreSplitting.fst_inr, FibreSplitting.snd_inl,
        FibreSplitting.snd_inr, map_zero]
      abel
    rw [h, (joinSplitting d d).inl_add_inr]
  map_smul_I z := by
    have h1 : (joinSplitting d d).fst (Complex.I • z) = Complex.I • (joinSplitting d d).fst z := rfl
    have h2 : (joinSplitting d d).snd (Complex.I • z) = Complex.I • (joinSplitting d d).snd z := rfl
    simp [exchange, h1, h2, FibreSplitting.inl_smul_I, FibreSplitting.inr_smul_I, smul_sub]
  map_mem v hv := by
    obtain ⟨h1, h2⟩ := (joinSplitting d d).fst_snd_mem_realVectors hv
    exact fun k => by
      have h3 := (joinSplitting d d).inr_mem_realVectors h1 k
      have h4 := (joinSplitting d d).inl_mem_realVectors h2 k
      simp [exchange, h3, h4]

/-- **The sign of a path to a complex linear operator.**  Let a fixed operator stand beside a second
one.  Along every path from the pair to an operator that commutes with a second complex structure,
the sign between the framing of the pair and a complex framing is the official sign of the second
operator, up to one constant. -/
theorem IsModelSign.exists_forall_transportSign_eq (ha' : IsGeneric a') (hb' : IsGeneric b')
    (ha : IsGeneric a) (hb : IsGeneric b) (hS' : IsPotential a' b' S') {f' : StripBorder d}
    (hf' : IsModelFraming f' S')
    {sgn : (ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) → StripBorder n → ℤ}
    (hs : IsModelSign a b sgn) {j : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)}
    (hj : IsRealStructure j) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ (S : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (f : StripBorder n)
      (T : ℝ → ℝ × ℝ → (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) (g : StripBorder (d + n)) (σ : ℤ),
      IsPotential a b S → IsModelFraming f S →
      (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential (Fin.append a' a) (Fin.append b' b) (T τ)) →
      IsSupContinuous T (Icc 0 1) → T 0 = pairPotential S' S →
      (∀ p ∈ strip, ∀ z, T 1 p (j z) = j (T 1 p z)) →
      g.IsComplexFraming (modelOperator (T 1)) (mapSection j) (mapSection j)
        (stripSections (d + n)) (stripTargets (d + n)) (stripForms (d + n)) →
      TransportSign (fun τ => modelOperator (T τ)) (stripSections (d + n)) (stripTargets (d + n))
        (stripForms (d + n)) (pairBorder f' f) g σ → σ = c * sgn S f := by
  have hA := ha'.append ha
  have hB := hb'.append hb
  obtain ⟨sgn₂, h₂⟩ := (stripModel (d + n)).exists_isModelSign hA hB
  obtain ⟨η, hη, hκ⟩ := hs.exists_eq_mul (stripModel n) ha hb (h₂.pair ha' hb' ha hb hS' hf')
  -- the sign of the complex framings
  obtain ⟨c, hc, h⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ (T : ℝ × ℝ → (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) (g : StripBorder (d + n)),
        IsPotential (Fin.append a' a) (Fin.append b' b) T →
        (∀ p ∈ strip, ∀ z, T p (j z) = j (T p z)) →
        g.IsComplexFraming (modelOperator T) (mapSection j) (mapSection j)
          (stripSections (d + n)) (stripTargets (d + n)) (stripForms (d + n)) → sgn₂ T g = c := by
    by_cases hne : ∃ (T : ℝ × ℝ → (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ))
      (g : StripBorder (d + n)), IsPotential (Fin.append a' a) (Fin.append b' b) T ∧
        (∀ p ∈ strip, ∀ z, T p (j z) = j (T p z)) ∧
        g.IsComplexFraming (modelOperator T) (mapSection j) (mapSection j)
          (stripSections (d + n)) (stripTargets (d + n)) (stripForms (d + n))
    · obtain ⟨T₀, g₀, hT₀, hTj₀, hg₀⟩ := hne
      refine ⟨sgn₂ T₀ g₀, h₂.eq_one_or _ _ hT₀ ?_, fun T g hT hTj hg => ?_⟩
      · obtain ⟨-, -, -, -, -, -, -, h⟩ := hg₀
        exact h
      · exact h₂.eq_of_isComplexFraming hA hB hj (T := ![T₀, T]) (g := ![g₀, g])
          (Fin.forall_fin_two.2 ⟨hT₀, hT⟩) (Fin.forall_fin_two.2 ⟨hTj₀, hTj⟩)
          (Fin.forall_fin_two.2 ⟨hg₀, hg⟩)
    · push Not at hne
      exact ⟨1, .inl rfl, fun T g hT hTj hg => (hne T g hT hTj hg).elim⟩
  refine ⟨c * η, ?_, fun S f T g σ hS hf hT hTc hT0 hTj hg hσ => ?_⟩
  · rcases hc with rfl | rfl <;> rcases hη with rfl | rfl <;> simp
  have hgf : IsModelFraming g (T 1) := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hg
    exact h
  have e := h₂.transport T _ _ σ hT hTc (hT0 ▸ isModelFraming_pairBorder hf' hf) hgf hσ
  rw [h _ _ (hT 1 (right_mem_Icc.2 zero_le_one)) hTj hg, hT0, hκ S f hS hf] at e
  rw [e]
  rcases hη with rfl | rfl <;> rcases hs.eq_one_or _ _ hS hf with e' | e' <;> simp [e']

end FloerAnalysis.Orientation

/-
Curve diagrams that differ by a homeomorphism of the surface and a change of parameters.
-/
import Canon.Skein.Diagram.Curve
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Diagrams that differ by a homeomorphism and a change of parameters

Let `D` and `D'` be curve diagrams on a marked surface and `φ` a map of the surface such that
`D'` is a reparametrization of `φ ∘ D`, in the sense of `CurveDiagram.IsReparam`. This is what
an ambient isotopy from `D` to `D'` leaves of itself at its end.

* `CurveDiagram.IsReparam.image_cross_subset` : `φ` sends the crossings of `D` to crossings of
  `D'`.
* `CurveDiagram.IsReparam.symm_homeomorph` : if `φ` is a homeomorphism, then `D` is a
  reparametrization of `φ⁻¹ ∘ D'`.
* `CurveDiagram.IsReparam.cross_eq` : if `φ` is a homeomorphism, the crossings of `D'` are the
  images of the crossings of `D`.
* `CurveDiagram.IsReparam.exists_equiv` : the components of `D` and `D'` correspond, and `φ`
  sends each component of `D` onto the corresponding component of `D'`.
* `CurveDiagram.IsReparam.support_eq` : the diagram `D'` covers the image of `D`.
* `CurveDiagram.AmbientIsotopic.nA_eq`, `CurveDiagram.AmbientIsotopic.nL_eq`,
  `CurveDiagram.AmbientIsotopic.ncard_cross_eq` : ambient isotopic diagrams have the same number
  of arcs, of loops and of crossings.
* `CurveDiagram.support_empty_eq`, `CurveDiagram.cross_empty_eq`,
  `CurveDiagram.support_eq_empty_of_eqvGen` : the empty diagram covers nothing and has no
  crossing, and so does every diagram joined to it by a chain of ambient isotopies.
-/

open Set

namespace CurveDiagram

/-- A homeomorphism `ρ` of the line which commutes with the translation by `1`, or turns it into
the translation by `-1`, is injective on `[0, 1)` modulo `1`. -/
theorem fract_injOn_Ico_of_add_one (ρ : ℝ ≃ₜ ℝ)
    (h : (∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1) :
    InjOn (fun s ↦ Int.fract (ρ s)) (Ico (0 : ℝ) 1) := by
  have key : ∀ s t : ℝ, s < t → t < s + 1 → Int.fract (ρ s) ≠ Int.fract (ρ t) := by
    intro s t hst ht1 heq
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 heq
    rcases ρ.continuous.strictMono_of_inj ρ.injective with hm | ha
    · have h1 := hm hst
      have h2 := hm ht1
      rcases h with h | h
      · rw [h s] at h2
        have hz1 : (z : ℝ) < 0 := by linarith
        have hz2 : (-1 : ℝ) < z := by linarith
        have hz1' : z < 0 := by exact_mod_cast hz1
        have hz2' : -1 < z := by exact_mod_cast hz2
        omega
      · rw [h s] at h2
        linarith
    · have h1 := ha hst
      have h2 := ha ht1
      rcases h with h | h
      · rw [h s] at h2
        linarith
      · rw [h s] at h2
        have hz1 : (0 : ℝ) < z := by linarith
        have hz2 : (z : ℝ) < 1 := by linarith
        have hz1' : 0 < z := by exact_mod_cast hz1
        have hz2' : z < 1 := by exact_mod_cast hz2
        omega
  intro s hs t ht heq
  rcases lt_trichotomy s t with hst | hst | hst
  · exact absurd heq (key s t hst (by linarith [hs.1, ht.2]))
  · exact hst
  · exact absurd heq.symm (key t s hst (by linarith [hs.2, ht.1]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- A change of parameters between a component `c` of a family of curves `γ` and the
corresponding component of the diagram `D'` gives an injective map from the interior parameters
of `c` to those of the corresponding component, which respects the curves. -/
theorem exists_param_of_reparam (γ : Fin D.nA ⊕ Fin D.nL → ℝ → S) (σA : Fin D.nA ≃ Fin D'.nA)
    (σL : Fin D.nL ≃ Fin D'.nL) (c : Fin D.nA ⊕ Fin D.nL) (ρ : ℝ ≃ₜ ℝ)
    (hdom : ρ '' dom c = dom (Equiv.sumCongr σA σL c))
    (hshift : c.isRight → (∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1)
    (hpath : ∀ s ∈ dom c, γ c s = D'.path (Equiv.sumCongr σA σL c) (ρ s)) :
    ∃ τ : ℝ → ℝ, (∀ s ∈ openDom c, τ s ∈ openDom (Equiv.sumCongr σA σL c)) ∧
      InjOn τ (openDom c) ∧ ∀ s ∈ openDom c, D'.path (Equiv.sumCongr σA σL c) (τ s) = γ c s := by
  rcases c with i | j
  · refine ⟨ρ, fun s hs ↦ ?_, ρ.injective.injOn, fun s hs ↦
      (hpath s (Ioo_subset_Icc_self hs)).symm⟩
    have h1 : ρ '' interior (Icc (0 : ℝ) 1) = interior (Icc (0 : ℝ) 1) := by
      rw [ρ.image_interior]
      exact congrArg interior hdom
    rw [interior_Icc] at h1
    have h2 : ρ s ∈ ρ '' Ioo (0 : ℝ) 1 := mem_image_of_mem ρ hs
    rw [h1] at h2
    exact h2
  · refine ⟨fun s ↦ Int.fract (ρ s), fun s _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      fract_injOn_Ico_of_add_one ρ (hshift rfl), fun s _ ↦ ?_⟩
    rw [hpath s (mem_univ s)]
    have h1 := (D'.periodic (σL j)).sub_int_mul_eq (x := ρ s) ⌊ρ s⌋
    rw [mul_one] at h1
    exact h1

/-- If `D'` is a reparametrization of `φ ∘ D`, then `φ` sends the crossings of `D` to crossings
of `D'`. -/
theorem IsReparam.image_cross_subset {φ : S → S}
    (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') : φ '' D.cross ⊆ D'.cross := by
  obtain ⟨σA, σL, hρ⟩ := h
  have key : ∀ c, ∃ τ : ℝ → ℝ, (∀ s ∈ openDom c, τ s ∈ openDom (Equiv.sumCongr σA σL c)) ∧
      InjOn τ (openDom c) ∧
      ∀ s ∈ openDom c, D'.path (Equiv.sumCongr σA σL c) (τ s) = φ (D.path c s) := fun c ↦ by
    obtain ⟨ρ, h1, h2, h3⟩ := hρ c
    exact exists_param_of_reparam (fun c s ↦ φ (D.path c s)) σA σL c ρ h1 h2 h3
  choose τ hτmem hτinj hτpath using key
  rintro _ ⟨x, ⟨a, b, hne, ha, hb, hax, hbx⟩, rfl⟩
  refine ⟨(Equiv.sumCongr σA σL a.1, τ a.1 a.2), (Equiv.sumCongr σA σL b.1, τ b.1 b.2), ?_,
    hτmem _ _ ha, hτmem _ _ hb, ?_, ?_⟩
  · intro heq
    have h1 : a.1 = b.1 := (Equiv.sumCongr σA σL).injective (congrArg Prod.fst heq)
    obtain ⟨c, s⟩ := a
    obtain ⟨c', t⟩ := b
    change c = c' at h1
    subst h1
    have h2 : τ c s = τ c t := congrArg Prod.snd heq
    exact hne (congrArg (Prod.mk c) (hτinj c ha hb h2))
  · change D'.path (Equiv.sumCongr σA σL a.1) (τ a.1 a.2) = φ x
    rw [hτpath _ _ ha, hax]
  · change D'.path (Equiv.sumCongr σA σL b.1) (τ b.1 b.2) = φ x
    rw [hτpath _ _ hb, hbx]

/-- If `D'` is a reparametrization of `φ ∘ D` for a homeomorphism `φ` of the surface, then `D`
is a reparametrization of `φ⁻¹ ∘ D'`. -/
theorem IsReparam.symm_homeomorph (φ : S ≃ₜ S)
    (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') :
    D'.IsReparam (fun c s ↦ φ.symm (D'.path c s)) D := by
  obtain ⟨σA, σL, hρ⟩ := h
  refine ⟨σA.symm, σL.symm, fun c' ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Equiv.sumCongr σA σL).surjective c'
  obtain ⟨ρ, h1, h2, h3⟩ := hρ c
  have hc : Equiv.sumCongr σA.symm σL.symm (Equiv.sumCongr σA σL c) = c := by
    rcases c with i | j <;> simp
  refine ⟨ρ.symm, ?_, ?_, ?_⟩
  · rw [hc, ← h1]
    exact ρ.toEquiv.symm_image_image _
  · intro hr
    have hr' : c.isRight := by
      rcases c with i | j
      · exact absurd hr (by simp)
      · rfl
    rcases h2 hr' with h | h
    · refine Or.inl fun u ↦ ρ.injective ?_
      rw [h, ρ.apply_symm_apply, ρ.apply_symm_apply]
    · refine Or.inr fun u ↦ ρ.injective ?_
      have h4 := h (ρ.symm u - 1)
      rw [sub_add_cancel, ρ.apply_symm_apply] at h4
      rw [ρ.apply_symm_apply]
      linarith
  · intro s' hs'
    rw [← h1] at hs'
    obtain ⟨s, hs, rfl⟩ := hs'
    rw [hc, ρ.symm_apply_apply]
    change φ.symm (D'.path (Equiv.sumCongr σA σL c) (ρ s)) = D.path c s
    rw [← h3 s hs]
    exact φ.symm_apply_apply _

/-- If `D'` is a reparametrization of `φ ∘ D` for a homeomorphism `φ` of the surface, then the
crossings of `D'` are the images of the crossings of `D`. -/
theorem IsReparam.cross_eq (φ : S ≃ₜ S) (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') :
    D'.cross = φ '' D.cross := by
  refine Subset.antisymm (fun x hx ↦ ?_) h.image_cross_subset
  exact ⟨φ.symm x, (h.symm_homeomorph φ).image_cross_subset (mem_image_of_mem _ hx),
    φ.apply_symm_apply x⟩

/-- If `D'` is a reparametrization of `φ ∘ D`, then the components of `D` and of `D'`
correspond, arcs to arcs and loops to loops, and `φ` sends each component of `D` onto the
corresponding component of `D'`. -/
theorem IsReparam.exists_equiv {φ : S → S} (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') :
    ∃ σ : Fin D.nA ⊕ Fin D.nL ≃ Fin D'.nA ⊕ Fin D'.nL,
      ∀ c, D'.path (σ c) '' dom (σ c) = φ '' (D.path c '' dom c) := by
  obtain ⟨σA, σL, hρ⟩ := h
  refine ⟨Equiv.sumCongr σA σL, fun c ↦ ?_⟩
  obtain ⟨ρ, h1, -, h3⟩ := hρ c
  rw [← h1, image_image, image_image]
  exact image_congr fun s hs ↦ (h3 s hs).symm

/-- If `D'` is a reparametrization of `φ ∘ D`, then `D'` covers the image under `φ` of the set
that `D` covers. -/
theorem IsReparam.support_eq {φ : S → S} (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') :
    D'.support = φ '' D.support := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv
  rw [support, support, image_iUnion, ← σ.surjective.iUnion_comp]
  exact iUnion_congr hσ

/-- If `D'` is a reparametrization of a family of curves indexed by the components of `D`, then
`D` and `D'` have the same number of arcs. -/
theorem IsReparam.nA_eq {γ : Fin D.nA ⊕ Fin D.nL → ℝ → S} (h : D.IsReparam γ D') :
    D.nA = D'.nA := by
  obtain ⟨σA, -, -⟩ := h
  simpa using Fintype.card_congr σA

/-- If `D'` is a reparametrization of a family of curves indexed by the components of `D`, then
`D` and `D'` have the same number of loops. -/
theorem IsReparam.nL_eq {γ : Fin D.nA ⊕ Fin D.nL → ℝ → S} (h : D.IsReparam γ D') :
    D.nL = D'.nL := by
  obtain ⟨-, σL, -⟩ := h
  simpa using Fintype.card_congr σL

/-- Ambient isotopic diagrams have the same number of arcs. -/
theorem AmbientIsotopic.nA_eq (h : D.AmbientIsotopic D') : D.nA = D'.nA := by
  obtain ⟨h, -, -, -, hr⟩ := h
  exact hr.nA_eq

/-- Ambient isotopic diagrams have the same number of loops. -/
theorem AmbientIsotopic.nL_eq (h : D.AmbientIsotopic D') : D.nL = D'.nL := by
  obtain ⟨h, -, -, -, hr⟩ := h
  exact hr.nL_eq

/-- Ambient isotopic diagrams have the same number of crossings. -/
theorem AmbientIsotopic.ncard_cross_eq (h : D.AmbientIsotopic D') :
    D.cross.ncard = D'.cross.ncard := by
  obtain ⟨h, -, -, -, hr⟩ := h
  rw [hr.cross_eq (h 1), ncard_image_of_injective _ (h 1).injective]

/-! ### The empty diagram -/

/-- The empty diagram covers nothing. -/
theorem support_empty_eq : (empty I S P).support = ∅ := by
  rw [support, iUnion_eq_empty]
  exact fun c ↦ c.elim Fin.elim0 Fin.elim0

/-- The empty diagram has no crossing. -/
theorem cross_empty_eq : (empty I S P).cross = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨a, _⟩ ↦ a.1.elim Fin.elim0 Fin.elim0

/-- A diagram without components covers nothing. -/
theorem support_eq_empty_of_nA_nL (h0 : D.nA = 0) (h1 : D.nL = 0) : D.support = ∅ := by
  rw [support, iUnion_eq_empty]
  rintro (i | j)
  · exact (Fin.cast h0 i).elim0
  · exact (Fin.cast h1 j).elim0

/-- Diagrams related by a chain of ambient isotopies, in either direction, have the same number
of arcs and the same number of loops. -/
theorem nA_nL_eq_of_eqvGen (h : Relation.EqvGen AmbientIsotopic D D') :
    D.nA = D'.nA ∧ D.nL = D'.nL := by
  induction h with
  | rel _ _ h => exact ⟨h.nA_eq, h.nL_eq⟩
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

/-- Diagrams related by a chain of ambient isotopies, in either direction, have the same number
of crossings. -/
theorem ncard_cross_eq_of_eqvGen (h : Relation.EqvGen AmbientIsotopic D D') :
    D.cross.ncard = D'.cross.ncard := by
  induction h with
  | rel _ _ h => exact h.ncard_cross_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A diagram related to the empty diagram by a chain of ambient isotopies covers nothing. -/
theorem support_eq_empty_of_eqvGen (h : Relation.EqvGen AmbientIsotopic D (empty I S P)) :
    D.support = ∅ :=
  support_eq_empty_of_nA_nL (nA_nL_eq_of_eqvGen h).1 (nA_nL_eq_of_eqvGen h).2

end CurveDiagram

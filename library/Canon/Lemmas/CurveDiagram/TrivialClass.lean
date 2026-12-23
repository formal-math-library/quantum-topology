/-
Trivial components of a curve diagram and ambient isotopy.
-/
import Canon.Lemmas.CurveDiagram.HomotopicTrans
import Canon.Lemmas.CurveDiagram.Reparam

/-!
# Trivial components and ambient isotopy

A component of a curve diagram on a marked surface is trivial if it contracts in the complement
of the marked points: a loop to a point, an arc, with its ends fixed, to a marked point. A
homeomorphism of the surface which fixes the marked points carries such a contraction to a
contraction, so that ambient isotopic diagrams have trivial components together.

* `CurveDiagram.IsReparam.exists_isTrivialComponent` : if a homeomorphism which fixes the marked
  points carries `D` to `D'`, up to a change of parameters, and `D'` has a trivial component,
  then `D` has a trivial component.
* `CurveDiagram.AmbientIsotopic.exists_isTrivialComponent_iff`,
  `CurveDiagram.exists_isTrivialComponent_iff_of_eqvGen` : ambient isotopic diagrams, and
  diagrams joined by a chain of ambient isotopies, have trivial components together.
-/

open Set

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- If a homeomorphism `φ` of the surface which fixes the marked points carries `D` to `D'`, up
to a change of parameters, and `D'` has a trivial component, then `D` has a trivial component:
the contraction of the component of `D'` is carried back by `φ⁻¹`. -/
theorem IsReparam.exists_isTrivialComponent (φ : S ≃ₜ S) (hφ : ∀ x ∈ P, φ x = x)
    (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') {c' : Fin D'.nA ⊕ Fin D'.nL}
    (hc' : D'.IsTrivialComponent c') : ∃ c, D.IsTrivialComponent c := by
  obtain ⟨σA, σL, hσ⟩ := h
  choose ρ hρdom hρshift hρpath using hσ
  have hρpath : ∀ c, ∀ s ∈ dom c, φ (D.path c s) = D'.path (Equiv.sumCongr σA σL c) (ρ c s) :=
    hρpath
  obtain ⟨c, rfl⟩ := (Equiv.sumCongr σA σL).surjective c'
  obtain ⟨F', x, hF'c, hF'01, ⟨hF'P, hxP⟩, hF'e⟩ := hc'
  have hmaps : MapsTo (ρ c) (dom c) (dom (Equiv.sumCongr σA σL c)) := fun s hs ↦
    hρdom c ▸ mem_image_of_mem _ hs
  have hφP : ∀ y, φ.symm y ∈ P → y ∈ P := fun y hy ↦ by
    have h1 := hφ _ hy
    rw [φ.apply_symm_apply] at h1
    exact h1 ▸ hy
  refine ⟨c, fun q ↦ φ.symm (F' (q.1, ρ c q.2)), φ.symm x, ?_, fun s hs ↦ ⟨?_, ?_⟩,
    ⟨fun t ht s hs hP ↦ ?_, fun hc hP ↦ ?_⟩, ?_⟩
  · refine φ.symm.continuous.comp_continuousOn (hF'c.comp ?_ fun q hq ↦ ⟨hq.1, hmaps hq.2⟩)
    exact (continuous_fst.prodMk ((ρ c).continuous.comp continuous_snd)).continuousOn
  · change φ.symm (F' (0, ρ c s)) = D.path c s
    rw [(hF'01 _ (hmaps hs)).1, ← hρpath c s hs, φ.symm_apply_apply]
  · change φ.symm (F' (1, ρ c s)) = φ.symm x
    rw [(hF'01 _ (hmaps hs)).2]
  · have hP' := hφP _ hP
    rcases c with i | j
    · exact hF'P t ht _ (mem_Ioo_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) hs) hP'
    · have hper : ∀ t, Function.Periodic (fun s ↦ F' (t, s)) 1 := hF'e
      have h1 := (hper t).sub_int_mul_eq (x := ρ (.inr j) s) ⌊ρ (.inr j) s⌋
      rw [mul_one] at h1
      exact hF'P t ht (ρ (.inr j) s - ⌊ρ (.inr j) s⌋) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        (h1 ▸ hP')
  · refine hxP ?_ (hφP _ hP)
    rcases c with i | j
    · simp at hc
    · rfl
  · rcases c with i | j
    · have hends : ∀ t ∈ Icc (0 : ℝ) 1, F' (t, 0) = D'.path (.inl (σA i)) 0 ∧
          F' (t, 1) = D'.path (.inl (σA i)) 1 := hF'e
      have key : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
          φ.symm (F' (t, ρ (.inl i) a)) = D.path (.inl i) a := by
        intro a ha t ht
        have ha' : a ∈ dom (.inl i : Fin D.nA ⊕ Fin D.nL) := by
          rcases ha with rfl | rfl
          · exact left_mem_Icc.2 zero_le_one
          · exact right_mem_Icc.2 zero_le_one
        have h1 : F' (t, ρ (.inl i) a) = D'.path (.inl (σA i)) (ρ (.inl i) a) := by
          rcases eq_zero_or_one_of_image_Icc (ρ (.inl i)) (hρdom (.inl i)) ha with h2 | h2
          · rw [h2]
            exact (hends t ht).1
          · rw [h2]
            exact (hends t ht).2
        rw [h1]
        exact φ.symm_apply_eq.2 (hρpath (.inl i) a ha').symm
      exact fun t ht ↦ ⟨key 0 (Or.inl rfl) t ht, key 1 (Or.inr rfl) t ht⟩
    · have hper : ∀ t, Function.Periodic (fun s ↦ F' (t, s)) 1 := hF'e
      change ∀ t, Function.Periodic _ 1
      intro t s
      change φ.symm (F' (t, ρ (.inr j) (s + 1))) = φ.symm (F' (t, ρ (.inr j) s))
      rcases hρshift (.inr j) rfl with h1 | h1
      · rw [h1]
        exact congrArg φ.symm (hper t _)
      · rw [h1]
        exact congrArg φ.symm ((hper t).sub_eq _)

/-- Ambient isotopic diagrams have trivial components together: the end of the isotopy is a
homeomorphism of the surface which fixes the marked points. -/
theorem AmbientIsotopic.exists_isTrivialComponent_iff (h : D.AmbientIsotopic D') :
    (∃ c, D.IsTrivialComponent c) ↔ ∃ c', D'.IsTrivialComponent c' := by
  obtain ⟨h, -, -, hP, hr⟩ := h
  have hP' : ∀ x ∈ P, (h 1).symm x = x := fun x hx ↦ by
    rw [Homeomorph.symm_apply_eq, hP 1 x hx]
  exact ⟨fun ⟨_, hc⟩ ↦ (hr.symm_homeomorph (h 1)).exists_isTrivialComponent (h 1).symm hP' hc,
    fun ⟨_, hc'⟩ ↦ hr.exists_isTrivialComponent (h 1) (hP 1) hc'⟩

/-- Diagrams joined by a chain of ambient isotopies, in either direction, have trivial
components together. -/
theorem exists_isTrivialComponent_iff_of_eqvGen (h : Relation.EqvGen AmbientIsotopic D D') :
    (∃ c, D.IsTrivialComponent c) ↔ ∃ c', D'.IsTrivialComponent c' := by
  induction h with
  | rel _ _ h => exact h.exists_isTrivialComponent_iff
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end CurveDiagram

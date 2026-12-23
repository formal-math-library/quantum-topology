import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Units split by the maps out of a generator

Let `F ⊣ R` with `F` commuting with shifts and let `e` detect zero objects and have no maps to
its non-trivial shifts.  If `F` is bijective on the endomorphisms of `e`, a class `ε` in degree
`1` on `F e` freely generates them over the endomorphisms of `e` and no other degree occurs, then
`R (F e)` is the sum of `e` and its desuspension, the unit being the inclusion of `e`.

## Main results

* `CategoryTheory.Adjunction.exists_splitting_unit_of_hom_bijective`: the splitting.
-/

namespace CategoryTheory.Adjunction

open Category Limits Pretriangulated

variable {A B : Type*} [Category* A] [Category* B] [HasZeroObject A] [Preadditive A]
  [HasShift A ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasShift B ℤ] {F : A ⥤ B} [F.CommShift ℤ] {R : B ⥤ A} (adj : F ⊣ R) {e : A}

omit [HasZeroObject A] [Pretriangulated A] in
/-- Shifts of an object without maps to its non-trivial shifts have none between different
degrees. -/
theorem hom_shift_eq_zero (h₂ : ∀ n : ℤ, n ≠ 0 → ∀ f : e⟦n⟧ ⟶ e, f = 0) {n m : ℤ} (hnm : n ≠ m)
    (f : e⟦n⟧ ⟶ e⟦m⟧) : f = 0 := by
  let a : e⟦n + -m⟧ ≅ e⟦n⟧⟦-m⟧ := (shiftFunctorAdd A n (-m)).app e
  let b : e⟦m⟧⟦-m⟧ ≅ e := (shiftFunctorCompIsoId A m (-m) (add_neg_cancel m)).app e
  refine (shiftFunctor A (-m)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi a.hom, ← cancel_mono b.hom, comp_zero, zero_comp]
  exact h₂ (n + -m) (by omega) _

include adj in
/-- **The unit at `e` is split, with complement the desuspension of `e`.** -/
theorem exists_splitting_unit_of_hom_bijective
    (hdet : ∀ x : A, (∀ (n : ℤ) (g : e⟦n⟧ ⟶ x), g = 0) → IsZero x)
    (h₂ : ∀ n : ℤ, n ≠ 0 → ∀ f : e⟦n⟧ ⟶ e, f = 0)
    (h₃ : Function.Bijective fun a : e ⟶ e => F.map a)
    (h₄ : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → Subsingleton ((F.obj e)⟦n⟧ ⟶ F.obj e))
    (ε : F.obj e ⟶ (F.obj e)⟦(1 : ℤ)⟧) (h₅ : Function.Bijective fun a : e ⟶ e => F.map a ≫ ε) :
    ∃ (p : R.obj (F.obj e) ⟶ e) (s : R.obj (F.obj e) ⟶ e⟦(-1 : ℤ)⟧)
      (j : e⟦(-1 : ℤ)⟧ ⟶ R.obj (F.obj e)),
      adj.unit.app e ≫ p = 𝟙 e ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj.unit.app e : _ ⟶ R.obj (F.obj e)) + s ≫ j = 𝟙 _ := by
  let c := (F.commShiftIso (-1 : ℤ)).app e
  let ψ : (F.obj e)⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧ ≅ F.obj e :=
    (shiftFunctorCompIsoId B (1 : ℤ) (-1) (add_neg_cancel 1)).app (F.obj e)
  let j : e⟦(-1 : ℤ)⟧ ⟶ R.obj (F.obj e) :=
    adj.homEquiv _ _ (c.hom ≫ ε⟦(-1 : ℤ)⟧' ≫ ψ.hom)
  let η : e ⟶ R.obj (F.obj e) := adj.unit.app e
  let θ : e ⊞ e⟦(-1 : ℤ)⟧ ⟶ R.obj (F.obj e) := biprod.desc η j
  -- maps out of `e` and out of its desuspension
  have hu : Function.Bijective fun a : e ⟶ e =>
      a ≫ η := by
    rw [show (fun a : e ⟶ e => a ≫ η) =
      adj.homEquiv e (F.obj e) ∘ fun a => F.map a from funext fun a =>
        (adj.unit_naturality a).symm.trans (adj.homEquiv_unit _ _ _).symm]
    exact (Equiv.bijective _).comp h₃
  have hj : Function.Bijective fun b : e⟦(-1 : ℤ)⟧ ⟶ e⟦(-1 : ℤ)⟧ => b ≫ j := by
    let φ : (e ⟶ e) ≃ (e⟦(-1 : ℤ)⟧ ⟶ e⟦(-1 : ℤ)⟧) :=
      Functor.FullyFaithful.homEquiv (Functor.FullyFaithful.ofFullyFaithful _)
    let μ : (F.obj e ⟶ (F.obj e)⟦(1 : ℤ)⟧) ≃ (F.obj (e⟦(-1 : ℤ)⟧) ⟶ F.obj e) :=
      (Functor.FullyFaithful.homEquiv
        (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor B (-1 : ℤ)))).trans
          (Iso.homCongr c.symm ψ)
    rw [← Function.Bijective.of_comp_iff _ φ.bijective,
      show (fun b : e⟦(-1 : ℤ)⟧ ⟶ e⟦(-1 : ℤ)⟧ => b ≫ j) ∘ φ =
        (adj.homEquiv _ _ ∘ μ) ∘ fun a => F.map a ≫ ε from funext fun a => by
        have h := F.commShiftIso_hom_naturality a (-1 : ℤ)
        simp only [Function.comp_apply, φ, μ, j, Equiv.trans_apply, Iso.homCongr_apply,
          Iso.symm_inv, Functor.FullyFaithful.homEquiv_apply, Functor.map_comp, assoc, c,
          Iso.app_hom, ← adj.homEquiv_naturality_left]
        rw [reassoc_of% h]]
    exact (((Equiv.bijective _).comp (Equiv.bijective _)).comp h₅)
  have hθ : ∀ {z : A} (γ : z ⟶ e ⊞ e⟦(-1 : ℤ)⟧),
      γ ≫ θ = (γ ≫ biprod.fst) ≫ η + (γ ≫ biprod.snd) ≫ j := fun γ => by
    rw [assoc, assoc, ← Preadditive.comp_add]
    congr 1
    ext <;> simp [θ]
  have hbij : ∀ n : ℤ, Function.Bijective fun γ : e⟦n⟧ ⟶ e ⊞ e⟦(-1 : ℤ)⟧ => γ ≫ θ := by
    intro n
    by_cases hn₀ : n = 0
    · subst hn₀
      let z : e⟦(0 : ℤ)⟧ ≅ e := (shiftFunctorZero A ℤ).app e
      have he : ∀ γ : e⟦(0 : ℤ)⟧ ⟶ e ⊞ e⟦(-1 : ℤ)⟧,
          γ ≫ θ = z.hom ≫ (z.inv ≫ γ ≫ biprod.fst) ≫ η := fun γ => by
        rw [hθ, hom_shift_eq_zero h₂ (by omega) (γ ≫ biprod.snd), zero_comp, add_zero]
        simp
      refine ⟨fun γ γ' h => ?_, fun δ => ?_⟩
      · dsimp only at h
        rw [he, he, cancel_epi] at h
        have h' := hu.1 h
        rw [cancel_epi] at h'
        refine biprod.hom_ext _ _ h' ?_
        rw [hom_shift_eq_zero h₂ (by omega) (γ ≫ biprod.snd),
          hom_shift_eq_zero h₂ (by omega) (γ' ≫ biprod.snd)]
      · obtain ⟨a, ha⟩ := hu.2 (z.inv ≫ δ)
        dsimp only at ha
        exact ⟨(z.hom ≫ a) ≫ biprod.inl, by dsimp only; simp [θ, ha]⟩
    by_cases hn₁ : n = -1
    · subst hn₁
      have hz : ∀ f : e⟦(-1 : ℤ)⟧ ⟶ e, f = 0 := fun f => h₂ (-1) (by omega) f
      refine ⟨fun γ γ' h => ?_, fun δ => ?_⟩
      · dsimp only at h
        rw [hθ, hθ, hz (γ ≫ biprod.fst), hz (γ' ≫ biprod.fst), zero_comp, zero_add,
          zero_add] at h
        exact biprod.hom_ext _ _ ((hz _).trans (hz _).symm) (hj.1 h)
      · obtain ⟨b, hb⟩ := hj.2 δ
        dsimp only at hb
        exact ⟨b ≫ biprod.inr, by dsimp only; simp [θ, hb]⟩
    have := h₄ n hn₀ hn₁
    let cn : F.obj (e⟦n⟧) ≅ (F.obj e)⟦n⟧ := (F.commShiftIso n).app e
    have : Subsingleton (e⟦n⟧ ⟶ R.obj (F.obj e)) :=
      ((adj.homEquiv _ _).symm.trans (Iso.homCongr cn (Iso.refl _))).subsingleton
    refine ⟨fun γ γ' _ => biprod.hom_ext _ _ ((h₂ n hn₀ _).trans (h₂ n hn₀ _).symm)
      ((hom_shift_eq_zero h₂ hn₁ _).trans (hom_shift_eq_zero h₂ hn₁ _).symm),
      fun δ => ⟨0, Subsingleton.elim _ _⟩⟩
  have : IsIso θ := Triangulated.isIso_of_bijective_of_detects (fun n : ℤ => e⟦n⟧)
    (fun i n => ⟨i + n, ⟨(shiftFunctorAdd A i n).app e⟩⟩) hdet θ hbij
  refine ⟨inv θ ≫ biprod.fst, inv θ ≫ biprod.snd, j, ?_, ?_, ?_⟩
  · change η ≫ inv θ ≫ biprod.fst = _
    rw [← assoc, show η ≫ inv θ = biprod.inl from (IsIso.comp_inv_eq θ).2 (by simp [θ])]
    exact biprod.inl_fst
  · rw [← assoc, show j ≫ inv θ = biprod.inr from (IsIso.comp_inv_eq θ).2 (by simp [θ])]
    exact biprod.inr_snd
  · change (inv θ ≫ biprod.fst) ≫ η + _ = _
    rw [← cancel_epi θ, Preadditive.comp_add, comp_id]
    simpa using (hθ (𝟙 _)).symm

end CategoryTheory.Adjunction

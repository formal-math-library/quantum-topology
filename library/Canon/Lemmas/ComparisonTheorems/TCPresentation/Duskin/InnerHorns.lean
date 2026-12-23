/-
Inner horns of the Duskin nerve have at most one filler from dimension three on.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Coskeletal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Faces
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalForms

/-!
# Unique fillers of inner horns in the Duskin nerve

* `ComparisonTheorems.TCPresentation.ext_of_faces`: simplices of dimension at least three are determined
  by their faces.
* `ComparisonTheorems.TCPresentation.eq_of_innerHorn`: simplices of dimension at least three are
  determined by an inner horn.
* `ComparisonTheorems.TCPresentation.innerFibration_of_unique`: a map from a quasicategory to a simplicial
  set where the simplices of dimension at least three are determined by an inner horn is an inner
  fibration as soon as it lifts inner horns of dimension two.
* `ComparisonTheorems.TCPresentation.innerFibration_of_triangles`: so is a map to the Duskin nerve.
-/

open CategoryTheory Simplicial SSet Opposite Bicategory Published2.DuskinNerve stdSimplex

universe w v u w'

namespace ComparisonTheorems.TCPresentation

/-- The faces of the missing face of two simplices with the same other faces agree. -/
theorem δ_δ_eq {X : SSet.{u}} {n : ℕ} {s s' : X _⦋n + 2⦌} {i : Fin (n + 3)}
    (h : ∀ j, j ≠ i → X.δ j s = X.δ j s') (a : Fin (n + 2)) :
    X.δ a (X.δ i s) = X.δ a (X.δ i s') := by
  rcases lt_or_ge a.castSucc i with ha | ha
  · obtain ⟨k, rfl⟩ := i.eq_succ_of_ne_zero (Fin.ne_zero_of_lt ha)
    have hk : a ≤ k := Fin.castSucc_lt_succ_iff.1 ha
    rw [SSet.δ_comp_δ_apply hk, SSet.δ_comp_δ_apply hk, h _ ha.ne]
  · obtain ⟨k, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (ha.trans_lt a.castSucc_lt_succ))
    have hk : k ≤ a := ha
    rw [← SSet.δ_comp_δ_apply hk, ← SSet.δ_comp_δ_apply hk,
      h _ (Fin.castSucc_lt_succ_iff.2 hk).ne']

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ}

/-- Simplices of the Duskin nerve of dimension at least three with the same faces are equal. -/
theorem ext_of_faces {s s' : (duskinNerve B) _⦋n + 3⦌}
    (h : ∀ j, (duskinNerve B).δ j s = (duskinNerve B).δ j s') : s = s' := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext_of_boundary (by omega)
    ((InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun j => ?_))
  rw [Equiv.apply_symm_apply, h, boundary.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]

/-- Tetrahedra of the Duskin nerve that agree on an inner horn are equal. -/
theorem eq_of_innerHorn_three {s s' : (duskinNerve B) _⦋3⦌} {i : Fin 4} (h₀ : 0 < i)
    (h₃ : i < Fin.last 3) (h : ∀ j, j ≠ i → (duskinNerve B).δ j s = (duskinNerve B).δ j s') :
    s = s' := by
  have h01 : (0 : Fin 4) ≤ 1 := by decide
  have h12 : (1 : Fin 4) ≤ 2 := by decide
  have h23 : (2 : Fin 4) ≤ 3 := by decide
  obtain ⟨S, rfl⟩ : ∃ S : Diagram (Δ[3] : SSet.{max v w w'}) B, S = s := ⟨s, rfl⟩
  have k₃ := δ_eq_cellTriangle S h01 h12 3 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have k₁ := δ_eq_cellTriangle S (h01.trans h12) h23 1
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have k₀ := δ_eq_cellTriangle S h12 h23 0 (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have k₂ := δ_eq_cellTriangle S h01 (h12.trans h23) 2
    (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
  have e := isTetrahedron_of_faces k₃ k₁ k₀ k₂
  -- the missing face of the other simplex is a 2-cell between the same 1-cells
  have key : ∀ {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} {t : f ≫ g ≅ k},
      (duskinNerve B).δ i S = cellTriangle t →
        ∃ t' : f ≫ g ≅ k, cellTriangle t' = (duskinNerve B).δ i s' := fun {a b c f g k t} ht => by
    obtain ⟨p₂, p₀, p₁⟩ := δ_cellTriangle t
    exact exists_cellTriangle_eq ((δ_δ_eq h 2).symm.trans ((congrArg _ ht).trans p₂))
      ((δ_δ_eq h 0).symm.trans ((congrArg _ ht).trans p₀))
      ((δ_δ_eq h 1).symm.trans ((congrArg _ ht).trans p₁))
  refine ext_of_faces fun j => ?_
  by_cases hj : j = i
  swap
  · exact h j hj
  subst hj
  have inner : ∀ i : Fin 4, 0 < i → i < Fin.last 3 → i = 1 ∨ i = 2 := by decide
  obtain rfl | rfl := inner j h₀ h₃
  · obtain ⟨t', ht'⟩ := key k₁
    have e' := isTetrahedron_of_faces ((h 3 (by decide)).symm.trans k₃) ht'.symm
      ((h 0 (by decide)).symm.trans k₀) ((h 2 (by decide)).symm.trans k₂)
    rw [k₁, ← ht']
    exact congrArg cellTriangle (Iso.ext ((cancel_epi _).1 (Eq.trans e e'.symm)))
  · obtain ⟨t', ht'⟩ := key k₂
    have e' := isTetrahedron_of_faces ((h 3 (by decide)).symm.trans k₃)
      ((h 1 (by decide)).symm.trans k₁) ((h 0 (by decide)).symm.trans k₀) ht'.symm
    rw [k₂, ← ht']
    exact congrArg cellTriangle (Iso.ext ((cancel_epi _).1 ((cancel_epi _).1
      (Eq.trans (Eq.symm e) e'))))

/-- Simplices of the Duskin nerve of dimension at least three that agree on an inner horn are equal.
-/
theorem eq_of_innerHorn {s s' : (duskinNerve B) _⦋n + 3⦌} {i : Fin (n + 4)} (h₀ : 0 < i)
    (hn : i < Fin.last (n + 3)) (h : ∀ j, j ≠ i → (duskinNerve B).δ j s = (duskinNerve B).δ j s') :
    s = s' := by
  cases n with
  | zero => exact eq_of_innerHorn_three h₀ hn h
  | succ n =>
    refine ext_of_faces fun j => ?_
    by_cases hj : j = i
    · subst hj
      exact ext_of_faces (δ_δ_eq h)
    · exact h j hj

/-- A map from a quasicategory to a simplicial set where simplices of dimension at least three are
determined by an inner horn is an inner fibration if triangles lift with two given sides. -/
theorem innerFibration_of_unique {S Z : SSet.{u}} [Quasicategory S]
    (hZ : ∀ {n : ℕ} {s s' : Z _⦋n + 3⦌} {i : Fin (n + 4)}, 0 < i → i < Fin.last (n + 3) →
      (∀ j, j ≠ i → Z.δ j s = Z.δ j s') → s = s')
    (p : S ⟶ Z) (h : ∀ (a b : S _⦋1⦌) (t : Z _⦋2⦌), S.δ 0 a = S.δ 1 b →
      Z.δ 2 t = p.app _ a → Z.δ 0 t = p.app _ b →
        ∃ s : S _⦋2⦌, S.δ 2 s = a ∧ S.δ 0 s = b ∧ p.app _ s = t) : InnerFibration p := by
  refine ⟨fun {K L} j hj => ?_⟩
  obtain @⟨n, i, h₀, hn⟩ := hj
  refine ⟨fun {σ τ} sq => ?_⟩
  have hτ : ∀ j (hj : j ≠ i), Z.δ j (SSet.yonedaEquiv τ) = p.app _ (hornFace σ j hj) :=
    fun j hj => by
      rw [← InfinityCat.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc i j hj, ← sq.w, ← Category.assoc,
        SSet.yonedaEquiv_comp]
      rfl
  suffices key : ∃ s : S _⦋n + 2⦌, (∀ j (hj : j ≠ i), S.δ j s = hornFace σ j hj) ∧
      p.app _ s = SSet.yonedaEquiv τ by
    obtain ⟨s, hs, hp⟩ := key
    refine ⟨⟨⟨SSet.yonedaEquiv.symm s, horn_ι_comp_eq hs, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hp]
  cases n with
  | zero =>
    obtain rfl := eq_one_of_inner h₀ hn
    obtain ⟨s, h₂, h₀, hp⟩ := h (hornFace σ 2 (by decide)) (hornFace σ 0 (by decide))
      (SSet.yonedaEquiv τ) (δ_hornFace σ (a := 0) (b := 1) (by decide) (by decide) (by decide))
      (hτ 2 _) (hτ 0 _)
    refine ⟨s, fun j hj => ?_, hp⟩
    fin_cases j
    · exact h₀
    · exact absurd rfl hj
    · exact h₂
  | succ n =>
    obtain ⟨s, hs⟩ := Quasicategory.hornFilling h₀ hn σ
    refine ⟨SSet.yonedaEquiv s, δ_eq_hornFace hs.symm, hZ h₀ hn fun j hj => ?_⟩
    exact (SSet.δ_naturality_apply p j _).symm.trans
      ((congrArg (p.app _) (δ_eq_hornFace hs.symm j hj)).trans (hτ j hj).symm)

/-- A map from a quasicategory to the Duskin nerve of a bicategory is an inner fibration if
triangles lift with two given sides. -/
theorem innerFibration_of_triangles {S : SSet.{max v w w'}} [Quasicategory S]
    (p : S ⟶ duskinNerve B) (h : ∀ (a b : S _⦋1⦌) (t : (duskinNerve B) _⦋2⦌), S.δ 0 a = S.δ 1 b →
      (duskinNerve B).δ 2 t = p.app _ a → (duskinNerve B).δ 0 t = p.app _ b →
        ∃ s : S _⦋2⦌, S.δ 2 s = a ∧ S.δ 0 s = b ∧ p.app _ s = t) : InnerFibration p :=
  innerFibration_of_unique eq_of_innerHorn p h

end ComparisonTheorems.TCPresentation

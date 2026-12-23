/-
Rows of arcs as tagged bands.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafRows
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SlotRows
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandWords

/-!
# Rows of arcs as tagged bands

The legs of a row of arcs are bands, tagged by the number of the arc: the arc of number `t` has
the tags `2 t` and `2 t + 1`.  The passes of a slot are words of crossings of such bands.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.Bands.arc`, `Bands.arcs`.

## Main results

* `FiniteTypeFoundations.LinkedRings.carries_insArc`, `carries_passLeaf`, `carries_rowsIso`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tags of the legs of arcs with numbers. -/
def arcTags {n : ℕ} (τ : Fin n → ℕ) : List ℕ :=
  (List.ofFn τ).flatMap fun t => [2 * t, 2 * t + 1]

theorem length_arcTags : ∀ {n : ℕ} (τ : Fin n → ℕ), (arcTags τ).length = 2 * n
  | 0, τ => by simp [arcTags]
  | n + 1, τ => by
    have h := length_arcTags fun i => τ i.succ
    simp only [arcTags, List.ofFn_succ, List.flatMap_cons, List.length_append] at h ⊢
    rw [h]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The leg `r` of the arc `j` has its tag. -/
theorem getElem?_arcTags : ∀ {n : ℕ} (τ : Fin n → ℕ) (j : Fin n) (r : ℕ), r < 2 →
    (arcTags τ)[2 * j.val + r]? = some (2 * τ j + r)
  | n + 1, τ, ⟨0, _⟩, r, hr => by
    simp only [arcTags, List.ofFn_succ, List.flatMap_cons]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
  | n + 1, τ, ⟨j + 1, h⟩, r, hr => by
    have h := getElem?_arcTags (fun i => τ i.succ) ⟨j, by omega⟩ r hr
    simp only [arcTags, List.ofFn_succ, List.flatMap_cons] at h ⊢
    rw [show 2 * (j + 1) + r = (2 * j + r) + 2 by omega]
    exact h

/-- Legs of arcs numbered `0` have tags below `2`. -/
theorem lt_two_of_mem_arcTags {n t : ℕ} (h : t ∈ arcTags fun _ : Fin n => 0) : t < 2 := by
  obtain ⟨x, hx, ht⟩ := List.mem_flatMap.1 h
  obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx
  simp at ht
  omega

/-- One arc with its number. -/
def Bands.arc (s s' : C) (t : ℕ) : Bands (s ⊗ s') :=
  (Bands.single s (2 * t)).tensor (Bands.single s' (2 * t + 1))

/-- A row of arcs with their numbers. -/
def Bands.arcs (s s' : C) {n : ℕ} (τ : Fin n → ℕ) : Bands (arcsObj s s' n) :=
  ⟨legsList s s' n, arcTags τ, by rw [length_arcTags, length_legsList], legsIso s s' n⟩

variable [BraidedCategory C] {s s' : C}

/-- A first arc before a row. -/
theorem carries_arcs_succ {n : ℕ} (τ : Fin (n + 1) → ℕ) :
    Carries ((Bands.arc s s' (τ 0)).tensor (Bands.arcs s s' fun i => τ i.succ))
      (Bands.arcs s s' τ) (𝟙 ((s ⊗ s') ⊗ arcsObj s s' n)) := by
  refine .of_eq (show _ = legsList s s' (n + 1) from rfl) ?_ ?_
  · show _ = arcTags τ
    simp only [arcTags, List.ofFn_succ, List.flatMap_cons]
    rfl
  · show (((appendIso [s, s'] (legsList s s' n)).inv) ≫
        (((appendIso [s] [s']).inv ≫ ((ρ_ s).hom ⊗ₘ (ρ_ s').hom)) ⊗ₘ (legsIso s s' n).hom)) ≫
          𝟙 ((s ⊗ s') ⊗ arcsObj s s' n) =
      𝟙 _ ≫ s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv
    show ((s ◁ (s' ◁ (λ_ (prodList (legsList s s' n))).inv ≫
        (α_ s' (𝟙_ C) (prodList (legsList s s' n))).inv) ≫
          (α_ s (s' ⊗ 𝟙_ C) (prodList (legsList s s' n))).inv) ≫
        (((s ◁ (λ_ (s' ⊗ 𝟙_ C)).inv ≫ (α_ s (𝟙_ C) (s' ⊗ 𝟙_ C)).inv) ≫
          ((ρ_ s).hom ⊗ₘ (ρ_ s').hom)) ⊗ₘ (legsIso s s' n).hom)) ≫
          𝟙 ((s ⊗ s') ⊗ arcsObj s s' n) =
      𝟙 (s ⊗ (s' ⊗ prodList (legsList s s' n))) ≫
        s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv
    simp only [MonoidalCategory.tensorHom_def]
    monoidal

/-- A row from a first arc and the others. -/
theorem carries_arcs_succ' {n : ℕ} (τ : Fin (n + 1) → ℕ) :
    Carries (Bands.arcs s s' τ)
      ((Bands.arc s s' (τ 0)).tensor (Bands.arcs s s' fun i => τ i.succ))
      (𝟙 ((s ⊗ s') ⊗ arcsObj s s' n)) :=
  Carries.inv (e := Iso.refl _) (carries_arcs_succ τ)

/-- An arc which passes to its place takes its number there. -/
theorem carries_insArc : ∀ {n : ℕ} (i : Fin (n + 1)) (τ : Fin (n + 1) → ℕ),
    Carries ((Bands.arc s s' (τ i)).tensor (Bands.arcs s s' fun j => τ (i.succAbove j)))
      (Bands.arcs s s' τ) (insArc s s' i)
  | n, ⟨0, h⟩, τ => by
    rw [show insArc s s' (⟨0, h⟩ : Fin (n + 1)) = 𝟙 ((s ⊗ s') ⊗ arcsObj s s' n) by
      cases n <;> rfl]
    exact carries_arcs_succ τ
  | n + 1, ⟨i + 1, h⟩, τ => by
    have ih := carries_insArc (⟨i, by omega⟩ : Fin (n + 1)) fun j => τ j.succ
    have hsa : (fun j : Fin n => τ ((⟨i + 1, h⟩ : Fin (n + 1 + 1)).succAbove j.succ)) =
        fun j => τ ((⟨i, by omega⟩ : Fin (n + 1)).succAbove j).succ :=
      funext fun j => congrArg τ (Fin.succ_succAbove_succ (⟨i, by omega⟩ : Fin (n + 1)) j)
    have h0 : τ ((⟨i + 1, h⟩ : Fin (n + 1 + 1)).succAbove 0) = τ 0 :=
      congrArg τ (Fin.succ_succAbove_zero (⟨i, by omega⟩ : Fin (n + 1)))
    have h₁ := (carries_arcs_succ' (s := s) (s' := s')
      fun j : Fin (n + 1) => τ ((⟨i + 1, h⟩ : Fin (n + 1 + 1)).succAbove j)).whiskerLeft
      (Bands.arc s s' (τ ⟨i + 1, h⟩))
    rw [h0, hsa] at h₁
    have h₂ := ((Carries.associator (Bands.arc s s' (τ ⟨i + 1, h⟩)) (Bands.arc s s' (τ 0))
        (Bands.arcs s s' fun j : Fin n =>
          τ ((⟨i, by omega⟩ : Fin (n + 1)).succAbove j).succ)).inv.comp
      ((Carries.crossPair false (Bands.arc s s' (τ ⟨i + 1, h⟩))
        (Bands.arc s s' (τ 0))).whiskerRight _)).comp
      ((Carries.associator _ _ _).comp (ih.whiskerLeft (Bands.arc s s' (τ 0))))
    refine ((h₁.comp h₂).comp (carries_arcs_succ τ)).congr ?_
    show ((s ⊗ s') ◁ 𝟙 ((s ⊗ s') ⊗ arcsObj s s' n) ≫
      ((α_ _ _ _).inv ≫ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ arcsObj s s' n) ≫
        (α_ _ _ _).hom ≫ (s ⊗ s') ◁ insArc s s' (⟨i, by omega⟩ : Fin (n + 1))) ≫
      𝟙 ((s ⊗ s') ⊗ arcsObj s s' (n + 1)) =
      (α_ _ _ _).inv ≫ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ arcsObj s s' n ≫ (α_ _ _ _).hom ≫
        (s ⊗ s') ◁ insArc s s' (⟨i, by omega⟩ : Fin (n + 1))
    simp

/-- An arc which passes two objects. -/
theorem carries_passLeaf {D E : C} (a : Bands (s ⊗ s')) (d : Bands D) (e : Bands E) :
    Carries (a.tensor (d.tensor e)) ((d.tensor e).tensor a) (passLeaf s s' D E) :=
  (Carries.associator a d e).inv.comp <| ((Carries.crossPair true a d).whiskerRight e).comp <|
    (Carries.associator d a e).comp <| ((Carries.crossPair false a e).whiskerLeft d).comp <|
      (Carries.associator d e a).inv

/-- Two rows as one. -/
theorem carries_rowsIso {m n : ℕ} (τ : Fin m → ℕ) (τ' : Fin n → ℕ) :
    Carries ((Bands.arcs s s' τ).tensor (Bands.arcs s s' τ')) (Bands.arcs s s' (Fin.append τ τ'))
      (rowsIso s s' m n).hom := by
  refine .of_eq (legsList_add s s' m n).symm ?_ ?_
  · show arcTags τ ++ arcTags τ' = arcTags (Fin.append τ τ')
    simp only [arcTags, List.ofFn_fin_append, List.flatMap_append]
  · show ((appendIso _ _).inv ≫ ((legsIso s s' m).hom ⊗ₘ (legsIso s s' n).hom)) ≫
        (((legsIso s s' m).inv ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso _ _).hom ≫
          eqToHom (congrArg prodList (legsList_add s s' m n).symm) ≫ (legsIso s s' (m + n)).hom) =
      eqToHom (congrArg prodList (legsList_add s s' m n).symm) ≫ (legsIso s s' (m + n)).hom
    simp [tensorHom_comp_tensorHom_assoc]

end FiniteTypeFoundations.LinkedRings

end

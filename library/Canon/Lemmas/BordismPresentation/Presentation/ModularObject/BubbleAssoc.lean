/-
Nested bubbles, and the inverse anomaly on the cylinder.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.TensorAdjunction
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Nested bubbles

The Rigidity relations identify the two mates of the associator of the multiplication, so the
two ways of opening three tubes by nested holes agree.  With Modularity and Pivotality this makes
the bubbles with an inverse twist trivial in an anomaly-free modular object (Lemma 46 of Bartlett,
Douglas, Schommer-Pries and Vicary).

## Main results

* `BordismPresentation.hole_hole`: nested holes do not depend on the bracketing.
* `BordismPresentation.bubble_assoc`: nested bubbles are associative.
* `BordismPresentation.bubble_twistInv_eq_id`, `bubble_twistInv_eq_id'`: the inverse anomaly on
  the cylinder is the identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation

open Planar

section Nested

variable {B : Type u} [Bicategory.{w, v} B] {a b s t : B} {m : b ⟶ a} {d : a ⟶ b}
  {dr : b ⟶ s} {mr : s ⟶ b} {dl : b ⟶ t} {ml : t ⟶ b} {a₀ : s ⟶ t} {a₁ : t ⟶ s}

/-- The mate of an associator which compares the two ways of opening three tubes after `d`. -/
def seamMate (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a) (ηr : 𝟙 s ⟶ mr ≫ dr)
    (cl : dl ≫ ml ⟶ 𝟙 b) (β : ml ≫ m ≅ a₁ ≫ mr ≫ m) (k : a₁ ≫ a₀ ≅ 𝟙 t) :
    d ≫ dl ⟶ d ≫ dr ≫ a₀ :=
  𝟙 _ ⊗≫ (d ≫ dl) ◁ k.inv ⊗≫ (d ≫ dl ≫ a₁) ◁ ηr ▷ a₀ ⊗≫
    d ◁ closeSeam η cl β.inv ▷ (dr ≫ a₀) ⊗≫ ε ▷ (d ≫ dr ≫ a₀) ⊗≫ 𝟙 _

/-- The mate followed by the associator and the closing of a hole on its side. -/
theorem seamMate_cap (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a) (ηr : 𝟙 s ⟶ mr ≫ dr)
    (cr : dr ≫ mr ⟶ 𝟙 b) (hzr : leftZigzag ηr cr = (λ_ mr).hom ≫ (ρ_ mr).inv)
    (cl : dl ≫ ml ⟶ 𝟙 b) (α : mr ≫ m ≅ a₀ ≫ ml ≫ m) (β : ml ≫ m ≅ a₁ ≫ mr ≫ m)
    (k : a₁ ≫ a₀ ≅ 𝟙 t) (hβ : β.hom = 𝟙 _ ⊗≫ k.inv ▷ (ml ≫ m) ⊗≫ a₁ ◁ α.inv) :
    (𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ seamMate η ε ηr cl β k ▷ (ml ≫ m) ⊗≫ (d ≫ dr) ◁ α.inv ⊗≫
      d ◁ cr ▷ m ⊗≫ 𝟙 (d ≫ m)) =
      𝟙 _ ⊗≫ (d ≫ dl) ◁ β.hom ⊗≫ d ◁ closeSeam η cl β.inv ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ (d ≫ dl) ◁ k.inv ▷ (ml ≫ m) ⊗≫
          (d ≫ dl ≫ a₁) ◁ ηr ▷ (a₀ ≫ ml ≫ m) ⊗≫
          d ◁ closeSeam η cl β.inv ▷ (dr ≫ a₀ ≫ ml ≫ m) ⊗≫
            (ε ▷ ((d ≫ dr) ≫ a₀ ≫ ml ≫ m) ≫ 𝟙 a ◁ ((d ≫ dr) ◁ α.inv ⊗≫ d ◁ cr ▷ m)) ⊗≫
              𝟙 (d ≫ m) := by simp only [seamMate]; bicategory
    _ = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ (d ≫ dl) ◁ k.inv ▷ (ml ≫ m) ⊗≫
            (d ≫ dl ≫ a₁) ◁ ηr ▷ (a₀ ≫ ml ≫ m) ⊗≫
          d ◁ (closeSeam η cl β.inv ▷ (dr ≫ a₀ ≫ ml ≫ m) ≫
            (m ≫ d) ◁ (dr ◁ α.inv ⊗≫ cr ▷ m)) ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) := by
          rw [← whisker_exchange]; bicategory
    _ = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ (d ≫ dl) ◁ k.inv ▷ (ml ≫ m) ⊗≫
          (d ≫ dl ≫ a₁) ◁ (ηr ▷ (a₀ ≫ ml ≫ m) ≫ (mr ≫ dr) ◁ α.inv) ⊗≫
            (d ≫ dl ≫ a₁) ◁ (mr ◁ cr) ▷ m ⊗≫
              d ◁ closeSeam η cl β.inv ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) := by
          rw [← whisker_exchange]; bicategory
    _ = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ (d ≫ dl) ◁ (𝟙 (ml ≫ m) ⊗≫ k.inv ▷ (ml ≫ m) ⊗≫ a₁ ◁ α.inv) ⊗≫
          (d ≫ dl ≫ a₁) ◁ leftZigzag ηr cr ▷ m ⊗≫
            d ◁ closeSeam η cl β.inv ▷ m ⊗≫ ε ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by rw [← hβ, hzr]; bicategory

/-- A hole opened before the mate, next to the counit, then closed by the seam of the other
side. -/
theorem seamMate_closeSeam (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
    (ηr : 𝟙 s ⟶ mr ≫ dr) (cr : dr ≫ mr ⟶ 𝟙 b)
    (hzr : leftZigzag ηr cr = (λ_ mr).hom ≫ (ρ_ mr).inv) (cl : dl ≫ ml ⟶ 𝟙 b)
    (α : mr ≫ m ≅ a₀ ≫ ml ≫ m) (β : ml ≫ m ≅ a₁ ≫ mr ≫ m) (k : a₁ ≫ a₀ ≅ 𝟙 t)
    (hβ : β.hom = 𝟙 _ ⊗≫ k.inv ▷ (ml ≫ m) ⊗≫ a₁ ◁ α.inv) (u : 𝟙 b ⟶ dl ≫ ml) :
    (𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ u ⊗≫ m ◁ seamMate η ε ηr cl β k ▷ ml ⊗≫
        ηd ▷ (dr ≫ a₀ ≫ ml) ⊗≫ 𝟙 (dr ≫ a₀ ≫ ml)) ≫ closeSeam η cr α.inv =
      𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ η ⊗≫
        (m ≫ d) ◁ (𝟙 m ⊗≫ u ▷ m ⊗≫ dl ◁ β.hom ⊗≫ 𝟙 ((dl ≫ a₁ ≫ mr) ≫ m)) ▷ d ⊗≫
          (m ≫ d) ◁ closeSeam η cl β.inv ▷ m ▷ d ⊗≫
            m ◁ ε ▷ (d ≫ m ≫ d) ⊗≫ ηd ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d) := by
  have hcap := seamMate_cap η ε ηr cr hzr cl α β k hβ
  generalize seamMate η ε ηr cl β k = σ at hcap
  calc _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ u ⊗≫ m ◁ σ ▷ ml ⊗≫
            (ηd ▷ ((dr ≫ a₀ ≫ ml) ≫ 𝟙 b) ≫ 𝟙 b ◁
              ((dr ≫ a₀ ≫ ml) ◁ η ⊗≫ dr ◁ α.inv ▷ d ⊗≫ cr ▷ (m ≫ d))) ⊗≫ 𝟙 (m ≫ d) := by
            simp only [closeSeam]; bicategory
    _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ u ⊗≫ m ◁ (σ ▷ (ml ≫ 𝟙 b) ≫ (d ≫ dr ≫ a₀) ◁ (ml ◁ η)) ⊗≫
            (m ≫ d) ◁ (dr ◁ α.inv ▷ d ⊗≫ cr ▷ (m ≫ d)) ⊗≫ ηd ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d) := by
            rw [← whisker_exchange]; bicategory
    _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ (u ▷ 𝟙 b ≫ (dl ≫ ml) ◁ η) ⊗≫ m ◁
            (𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ σ ▷ (ml ≫ m) ⊗≫ (d ≫ dr) ◁ α.inv ⊗≫
              d ◁ cr ▷ m ⊗≫ 𝟙 (d ≫ m)) ▷ d ⊗≫ ηd ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d) := by
            rw [← whisker_exchange]; bicategory
    _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ η ⊗≫
            (m ≫ d) ◁ (𝟙 m ⊗≫ u ▷ m ⊗≫ dl ◁ β.hom ⊗≫ 𝟙 ((dl ≫ a₁ ≫ mr) ≫ m)) ▷ d ⊗≫
              (m ≫ d) ◁ closeSeam η cl β.inv ▷ m ▷ d ⊗≫
                m ◁ ε ▷ (d ≫ m ≫ d) ⊗≫ ηd ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d) := by
            rw [hcap, ← whisker_exchange]; bicategory

/-- The opening seam of one side is made of the closing seam of the other. -/
theorem openSeam_eq_seamMate (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d)
    (ε : d ≫ m ⟶ 𝟙 a) (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (ur : 𝟙 b ⟶ dr ≫ mr) (cr : dr ≫ mr ⟶ 𝟙 b) (ηr : 𝟙 s ⟶ mr ≫ dr)
    (hzr : leftZigzag ηr cr = (λ_ mr).hom ≫ (ρ_ mr).inv)
    (ul : 𝟙 b ⟶ dl ≫ ml) (cl : dl ≫ ml ⟶ 𝟙 b)
    (α : mr ≫ m ≅ a₀ ≫ ml ≫ m) (β : ml ≫ m ≅ a₁ ≫ mr ≫ m) (k : a₁ ≫ a₀ ≅ 𝟙 t)
    (hβ : β.hom = 𝟙 _ ⊗≫ k.inv ▷ (ml ≫ m) ⊗≫ a₁ ◁ α.inv)
    (hr : closeSeam η cr α.inv ≫ openSeam ηd ur α.hom = 𝟙 _)
    (hl : openSeam ηd ul β.hom ≫ closeSeam η cl β.inv = 𝟙 _) :
    openSeam ηd ur α.hom = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ ul ⊗≫ m ◁ seamMate η ε ηr cl β k ▷ ml ⊗≫
        ηd ▷ (dr ≫ a₀ ≫ ml) ⊗≫ 𝟙 (dr ≫ a₀ ≫ ml) := by
  have h1 : (𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ ul ⊗≫ m ◁ seamMate η ε ηr cl β k ▷ ml ⊗≫
      ηd ▷ (dr ≫ a₀ ≫ ml) ⊗≫ 𝟙 (dr ≫ a₀ ≫ ml)) ≫ closeSeam η cr α.inv = 𝟙 _ := by
    rw [seamMate_closeSeam ηd η ε ηr cr hzr cl α β k hβ]
    calc _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ η ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ d ⊗≫
          (m ≫ d) ◁ (openSeam ηd ul β.hom ≫ closeSeam η cl β.inv) ▷ m ▷ d ⊗≫
            m ◁ ε ▷ (d ≫ m ≫ d) ⊗≫ ηd ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d) := by
          rw [← openSeam_whiskerRight εd ηd hd]; bicategory
      _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ η ⊗≫ m ◁ ((d ≫ m) ◁ εd ≫ ε ▷ (d ≫ m)) ▷ d ⊗≫
            ηd ▷ (m ≫ d) ⊗≫ 𝟙 (m ≫ d) := by rw [hl]; bicategory
      _ = 𝟙 (m ≫ d) ⊗≫ m ◁ rightZigzag η ε ⊗≫ rightZigzag εd ηd ▷ d ⊗≫ 𝟙 (m ≫ d) := by
          rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = _ := by rw [hd, h']; bicategory
  have h2 := congrArg (· ≫ openSeam ηd ur α.hom) h1
  simp only [Category.assoc, hr, Category.comp_id, Category.id_comp] at h2
  exact h2.symm

/-- Two ways of opening a hole in a hole agree when the seams which they open are inverse to the
seams which they close. -/
theorem hole_hole (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d)
    (ε : d ≫ m ⟶ 𝟙 a) (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (hd' : leftZigzag εd ηd = (λ_ d).hom ≫ (ρ_ d).inv)
    (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (ur : 𝟙 b ⟶ dr ≫ mr) (cr : dr ≫ mr ⟶ 𝟙 b) (ηr : 𝟙 s ⟶ mr ≫ dr)
    (hzr : leftZigzag ηr cr = (λ_ mr).hom ≫ (ρ_ mr).inv)
    (ul : 𝟙 b ⟶ dl ≫ ml) (cl : dl ≫ ml ⟶ 𝟙 b)
    (α : mr ≫ m ≅ a₀ ≫ ml ≫ m) (β : ml ≫ m ≅ a₁ ≫ mr ≫ m) (k : a₁ ≫ a₀ ≅ 𝟙 t)
    (hβ : β.hom = 𝟙 _ ⊗≫ k.inv ▷ (ml ≫ m) ⊗≫ a₁ ◁ α.inv)
    (hr : closeSeam η cr α.inv ≫ openSeam ηd ur α.hom = 𝟙 _)
    (hl : openSeam ηd ul β.hom ≫ closeSeam η cl β.inv = 𝟙 _)
    {e : 𝟙 t ⟶ 𝟙 t} {e' : 𝟙 s ⟶ 𝟙 s} (hmove : inLoop e' a₀ = outLoop a₀ e) :
    εd ≫ d ◁ inLoop (ur ≫ dr ◁ inLoop e' mr ≫ cr) m ≫ ε =
      εd ≫ d ◁ inLoop (ul ≫ dl ◁ inLoop e ml ≫ cl) m ≫ ε := by
  have hcap := seamMate_cap η ε ηr cr hzr cl α β k hβ
  have hG := openSeam_eq_seamMate εd ηd η ε hd h' ur cr ηr hzr ul cl α β k hβ hr hl
  generalize seamMate η ε ηr cl β k = σ at hcap hG
  have hC : (𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ σ ▷ (ml ≫ m) ⊗≫ (d ≫ dr) ◁ α.inv ⊗≫
      d ◁ cr ▷ m ⊗≫ ε) = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ d ◁ cl ▷ m ⊗≫ ε := by
    calc _ = (𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ σ ▷ (ml ≫ m) ⊗≫ (d ≫ dr) ◁ α.inv ⊗≫
          d ◁ cr ▷ m ⊗≫ 𝟙 (d ≫ m)) ⊗≫ ε := by bicategory
      _ = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ (d ≫ dl) ◁ β.hom ⊗≫ d ◁ closeSeam η cl β.inv ▷ m ⊗≫
          (ε ▷ (d ≫ m) ≫ 𝟙 a ◁ ε) ⊗≫ 𝟙 (𝟙 a) := by rw [hcap]; bicategory
      _ = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ (d ≫ dl) ◁ β.hom ⊗≫
          d ◁ (𝟙 ((dl ≫ a₁ ≫ mr) ≫ m) ⊗≫ closeSeam η cl β.inv ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m) ⊗≫ ε := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ (d ≫ dl) ◁ (β.hom ≫ β.inv) ⊗≫ d ◁ cl ▷ m ⊗≫ ε := by
          rw [closeSeam_whiskerRight η ε h]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hO : (εd ⊗≫ d ◁ ul ▷ m ⊗≫ σ ▷ (ml ≫ m) ⊗≫ 𝟙 ((d ≫ dr ≫ a₀) ≫ ml ≫ m)) =
      εd ⊗≫ d ◁ ur ▷ m ⊗≫ (d ≫ dr) ◁ α.hom ⊗≫ 𝟙 ((d ≫ dr ≫ a₀) ≫ ml ≫ m) := by
    symm
    calc _ = εd ⊗≫ d ◁ (𝟙 m ⊗≫ ur ▷ m ⊗≫ dr ◁ α.hom ⊗≫ 𝟙 ((dr ≫ a₀ ≫ ml) ≫ m)) ⊗≫
        𝟙 ((d ≫ dr ≫ a₀) ≫ ml ≫ m) := by
          bicategory
      _ = 𝟙 (𝟙 a) ⊗≫ (εd ▷ 𝟙 a ≫ (d ≫ m) ◁ (εd ⊗≫ d ◁ ul ▷ m ⊗≫ σ ▷ (ml ≫ m))) ⊗≫
          d ◁ ηd ▷ (dr ≫ a₀ ≫ ml ≫ m) ⊗≫ 𝟙 ((d ≫ dr ≫ a₀) ≫ ml ≫ m) := by
          rw [← openSeam_whiskerRight εd ηd hd, hG]; bicategory
      _ = εd ⊗≫ d ◁ ul ▷ m ⊗≫ σ ▷ (ml ≫ m) ⊗≫
          leftZigzag εd ηd ▷ (dr ≫ a₀ ≫ ml ≫ m) ⊗≫ 𝟙 ((d ≫ dr ≫ a₀) ≫ ml ≫ m) := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [hd']; bicategory
  have hin : inLoop e' (mr ≫ m) = α.hom ≫ a₀ ◁ inLoop e (ml ≫ m) ≫ α.inv := by
    rw [← outLoop_whiskerRight, ← hmove, ← inLoop_comp₁, ← inLoop_natural_assoc,
      Iso.hom_inv_id, Category.comp_id]
  calc εd ≫ d ◁ inLoop (ur ≫ dr ◁ inLoop e' mr ≫ cr) m ≫ ε
      = εd ⊗≫ d ◁ ur ▷ m ⊗≫ (d ≫ dr) ◁ inLoop e' (mr ≫ m) ⊗≫ d ◁ cr ▷ m ⊗≫ ε := by
        simp only [inLoop]; bicategory
    _ = (εd ⊗≫ d ◁ ur ▷ m ⊗≫ (d ≫ dr) ◁ α.hom ⊗≫ 𝟙 ((d ≫ dr ≫ a₀) ≫ ml ≫ m)) ⊗≫
        (d ≫ dr ≫ a₀) ◁ inLoop e (ml ≫ m) ⊗≫ (d ≫ dr) ◁ α.inv ⊗≫ d ◁ cr ▷ m ⊗≫ ε := by
        rw [hin]; bicategory
    _ = εd ⊗≫ d ◁ ul ▷ m ⊗≫ (σ ▷ (ml ≫ m) ≫ (d ≫ dr ≫ a₀) ◁ inLoop e (ml ≫ m)) ⊗≫
        (d ≫ dr) ◁ α.inv ⊗≫ d ◁ cr ▷ m ⊗≫ ε := by rw [← hO]; bicategory
    _ = εd ⊗≫ d ◁ ul ▷ m ⊗≫ (d ≫ dl) ◁ inLoop e (ml ≫ m) ⊗≫
        (𝟙 ((d ≫ dl) ≫ ml ≫ m) ⊗≫ σ ▷ (ml ≫ m) ⊗≫ (d ≫ dr) ◁ α.inv ⊗≫ d ◁ cr ▷ m ⊗≫ ε) := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hC]; simp only [inLoop]; bicategory

end Nested

section Bubble

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- A hole on the first factor with loops in it and beside it. -/
theorem rightTensor_hole_pairLoop (x y z : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    pairLoop N.monoidal.toTensorAssociator (D.bubble x y) z =
      N.monoidal.rightTensorUnit D.epsilonDagger D.obj ≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁
            inLoop (pairLoop _ (pairLoop _ x y) z) (N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
          N.monoidal.rightTensorCounit D.epsilon D.obj := by
  conv_lhs => rw [← Category.comp_id (D.bubble x y), ← Category.id_comp z, pairLoop_comp]
  conv_rhs => rw [← Category.comp_id (pairLoop _ x y), ← Category.id_comp z, pairLoop_comp,
    inLoop_comp, ← outLoop_tensor_second, whiskerLeft_comp, ← outLoop_comp₂, Category.assoc,
    outLoop_natural, outLoop_one, inLoop_one]
  rw [bubble_eq_inLoop, ← rightTensor_hole]
  simp only [Category.assoc]

/-- A hole on the second factor with loops in it and beside it. -/
theorem leftTensor_hole_pairLoop (x y z : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    pairLoop N.monoidal.toTensorAssociator x (D.bubble y z) =
      N.monoidal.leftTensorUnit D.obj D.epsilonDagger ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
            inLoop (pairLoop _ x (pairLoop _ y z)) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
          N.monoidal.leftTensorCounit D.obj D.epsilon := by
  conv_lhs => rw [← Category.id_comp x, ← Category.comp_id (D.bubble y z), pairLoop_comp]
  conv_rhs => rw [← Category.id_comp x, ← Category.comp_id (pairLoop _ y z), pairLoop_comp,
    inLoop_comp, ← outLoop_tensor_first, whiskerLeft_comp, ← outLoop_comp₂, Category.assoc,
    outLoop_natural, outLoop_one, inLoop_one]
  rw [bubble_eq_inLoop, ← leftTensor_hole]
  simp only [Category.assoc]

/-- **Nested bubbles are associative.** -/
theorem bubble_assoc (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (x y z : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.bubble (D.bubble x y) z = D.bubble x (D.bubble y z) := by
  obtain ⟨⟨hm, hm'⟩, -, ⟨hd', hd⟩, -, -⟩ := hB
  rw [bubble_eq_inLoop D (D.bubble x y) z, bubble_eq_inLoop D x (D.bubble y z),
    rightTensor_hole_pairLoop, leftTensor_hole_pairLoop]
  refine hole_hole D.epsilonDagger D.etaDagger D.eta D.epsilon hd hd' hm hm' _ _
    (N.monoidal.rightTensorUnit D.eta D.obj)
    (rightTensorAdjunction _ ⟨D.eta, D.epsilon, hm, hm'⟩ _).left_triangle _ _
    D.assoc (Pseudomonoid.assocInv D.mul D.assoc) (N.monoidal.assocCounitIso D.obj D.obj D.obj)
    ?_ hR.2.1 ?_ (inLoop_assocApp _ x y z)
  · simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  · rw [← frobeniusatorLeftInv_eq_openSeam, ← frobeniusatorLeft_eq_closeSeam]
    exact hR.1.2

/-- **The inverse anomaly on the cylinder is the identity** in an anomaly-free modular object. -/
theorem bubble_twistInv_eq_id (h : D.IsAnomalyFree) : D.bubble D.twist.inv (𝟙 _) = 𝟙 _ := by
  have h₁ := bubble_twist_eq_id D h
  have hR := rigidityLaw_of_isRibbon h.1.1
  have hB := biadjointLaw_of_isRibbon h.1.1
  have hP := pivotalityLaw_of_isRibbon h.1.1
  have hM := h.1.2
  calc D.bubble D.twist.inv (𝟙 _) = D.bubble D.twist.inv (D.bubble D.twist.hom (𝟙 _)) := by
        rw [h₁]
    _ = D.bubble (D.bubble D.twist.inv D.twist.hom) (𝟙 _) := (bubble_assoc D hR hB _ _ _).symm
    _ = 𝟙 _ := by rw [hM.2, hP.1]

/-- **The inverse anomaly on the cylinder is the identity**, with the twist on the second
factor. -/
theorem bubble_twistInv_eq_id' (h : D.IsAnomalyFree) : D.bubble (𝟙 _) D.twist.inv = 𝟙 _ := by
  have h₁ := bubble_twist_eq_id' D h
  have hR := rigidityLaw_of_isRibbon h.1.1
  have hB := biadjointLaw_of_isRibbon h.1.1
  have hP := pivotalityLaw_of_isRibbon h.1.1
  have hM := h.1.2
  calc D.bubble (𝟙 _) D.twist.inv = D.bubble (D.bubble (𝟙 _) D.twist.hom) D.twist.inv := by
        rw [h₁]
    _ = D.bubble (𝟙 _) (D.bubble D.twist.hom D.twist.inv) := bubble_assoc D hR hB _ _ _
    _ = 𝟙 _ := by rw [hM.1, hP.2]

end Bubble

end BordismPresentation

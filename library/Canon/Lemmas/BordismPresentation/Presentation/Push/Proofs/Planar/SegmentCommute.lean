/-
Twists of nested or disjoint segments of a row commute.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Intervals

/-!
# Segments which do not cross

A loop at a letter commutes with every automorphism of the product, and merges carry the loop of a
letter to the twist of a segment.  So the twists of two segments one inside the other or apart
commute.

## Main results

* `Push.commute_behindLetter_letterLoop`: a loop at the second letter is central.
* `Push.HasSegmentLaws.commute_intervalTwist`: nested or disjoint segments commute.
-/

universe o w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}

/-- A loop at the source of a 1-cell behind a further factor is a loop at the source. -/
theorem tensorHom₂_inLoop_right {g : Y ⟶ X} (l : 𝟙 Y ⟶ 𝟙 Y) :
    tensorHom₂ (𝟙 (𝟙 a)) (inLoop l g) =
      inLoop ((tensorId a Y).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) l ≫ (tensorId a Y).hom)
        (tensorHom (𝟙 a) g) := by
  have h := HomFunctor.tensorComp_natural (𝟙 (𝟙 a)) l (𝟙 (𝟙 a)) (𝟙 g)
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.comp_id] at h
  have hl : (tensorComp (𝟙 a) (𝟙 Y) (𝟙 a) g).hom ≫ tensorHom₂ (λ_ (𝟙 a)).hom (λ_ g).hom =
      (tensorId a Y).hom ▷ tensorHom (𝟙 a) g ≫ (λ_ _).hom := by
    show _ ≫ tensor.map₂ (λ_ (𝟙 a ×ₘ g)).hom = _
    rw [tensor.map₂_left_unitor (𝟙 a ×ₘ g)]
    exact Iso.inv_hom_id_assoc _ _
  have hx : tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) (l ▷ g) ≫ tensorHom₂ (λ_ (𝟙 a)).hom (λ_ g).hom =
      tensorHom₂ (λ_ (𝟙 a)).hom (λ_ g).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (inLoop l g) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [inLoop]
  have e : (tensorHom₂ (𝟙 (𝟙 a)) l) ▷ tensorHom (𝟙 a) g ≫
        (tensorId a Y).hom ▷ tensorHom (𝟙 a) g ≫ (λ_ _).hom =
      ((tensorId a Y).hom ▷ tensorHom (𝟙 a) g ≫ (λ_ _).hom) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (inLoop l g) := by
    rw [← hl, reassoc_of% h, hx, Category.assoc]
  conv_rhs => rw [inLoop, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, e]
  simp

/-- A loop at the second letter commutes with every automorphism of the product. -/
theorem commute_behindLetter_letterLoop (p p' : tensorObj a X ⟶ X) (f : Y ⟶ X) (x : Aut (𝟙 a))
    (y : Aut (cons p (cons p' f))) :
    Commute (behindLetter p (cons p' f) (letterLoop p' f x)) y :=
  Iso.ext (by
    simp only [aut_mul_hom, behindLetter_hom, letterLoop_hom, tensorHom₂_inLoop_right,
      ← inLoop_comp₁, inLoop_natural])

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ} {c : Fin q}
  {μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c)}
  {σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d)}
  {θ : Aut (𝟙 a)}

/-- The initial segment longer by one is merged. -/
theorem intervalTwist_zero_succ (x : PUnit.{o + 1}) (L : List PUnit.{o + 1}) (t : ℕ) :
    intervalTwist m i c μ σ θ (x :: x :: L) 0 (t + 2) =
      (Move.merge (row m i c L) (μ c)).pull (intervalTwist m i c μ σ θ (x :: L) 0 (t + 1)) :=
  headSegment_cons_self c x L _ t

/-- A segment commutes with a segment from the first letter which has it inside or ends before
it. -/
theorem HasSegmentLaws.commute_headSegment (hl : HasSegmentLaws m c θ (μ c) (σ c c)) :
    ∀ (n : ℕ) (L : List PUnit.{o + 1}) (s t : ℕ), t ≤ n + 1 ∨ n + 1 ≤ s →
      Commute (intervalTwist m i c μ σ θ (PUnit.unit :: L) 0 (n + 1))
        (intervalTwist m i c μ σ θ (PUnit.unit :: L) s t)
  | 0, L, _, _, _ => by
    rw [intervalTwist, headSegment]
    exact commute_letterLoop _ _ θ _
  | _ + 1, [], _, _, _ => by
    rw [intervalTwist, headSegment_eq_one [] _ (by simp)]
    exact Commute.one_left _
  | n + 1, x :: L, s, 0, _ => by
    cases x
    rw [intervalTwist]
    exact Commute.one_right _
  | n + 1, x :: L, 0, t + 1, h => by
    cases x
    rcases t with _ | t
    · rw [show intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: L) 0 1 =
        letterLoop _ _ θ by rw [intervalTwist, headSegment]]
      exact (commute_letterLoop _ _ θ _).symm
    · rw [intervalTwist_zero_succ, intervalTwist_zero_succ]
      exact (hl.commute_headSegment n L 0 (t + 1) (by omega)).map _
  | n + 1, x :: L, s + 2, t + 1, h => by
    cases x
    rcases t with _ | t
    · rw [show intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: L) (s + 2) 1 = 1 by
        simp [intervalTwist]]
      exact Commute.one_right _
    · rw [intervalTwist_zero_succ]
      rw [show intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: L) (s + 2) (t + 2) =
        (Move.merge (row m i c L) (μ c)).pull
          (intervalTwist m i c μ σ θ (PUnit.unit :: L) (s + 1) (t + 1)) from
          (Move.pull_merge_behind (μ c) _).symm]
      exact (hl.commute_headSegment n L (s + 1) (t + 1) (by omega)).map _
  | n + 1, x :: L, 1, t + 1, h => by
    cases x
    rcases t with _ | _ | t
    · rw [show intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: L) 1 1 = 1 by
        simp [intervalTwist]]
      exact Commute.one_right _
    · rw [show intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: L) 1 2 =
        behindLetter _ _ (letterLoop _ _ θ) by rw [intervalTwist, intervalTwist, headSegment]]
      exact (commute_behindLetter_letterLoop _ _ _ θ _).symm
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rcases L with _ | ⟨y, L⟩
      · rw [intervalTwist, headSegment_eq_one [PUnit.unit] _ (by simp)]
        exact Commute.one_left _
      · cases y
        have e : intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: PUnit.unit :: L) 1
              (t + 2 + 1) =
            ((Move.merge (row m i c L) (μ c)).lift (p := Forest.act m q c)).pull
              (intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: L) 1 (t + 2)) := by
          rw [intervalTwist, intervalTwist_zero_succ, ← Move.pull_lift]
          rfl
        rw [e, intervalTwist_zero_succ, intervalTwist_zero_succ, ← hl.merge_assoc,
          ← intervalTwist_zero_succ]
        exact (hl.commute_headSegment (k + 1) (PUnit.unit :: L) 1 (t + 2) (by omega)).map _

/-- **The twists of segments which do not cross commute.** -/
theorem HasSegmentLaws.commute_intervalTwist (hl : HasSegmentLaws m c θ (μ c) (σ c c)) :
    ∀ (L : List PUnit.{o + 1}) (s t s' t' : ℕ),
      (s' ≤ s ∧ t ≤ t') ∨ t ≤ s' →
      Commute (intervalTwist m i c μ σ θ L s t) (intervalTwist m i c μ σ θ L s' t')
  | [], _, _, _, _, _ => Commute.one_left _
  | _ :: _, _, 0, _, _, _ => by
    rw [intervalTwist]
    exact Commute.one_left _
  | _ :: _, _, _ + 1, _, 0, _ => by
    rw [intervalTwist]
    exact Commute.one_right _
  | x :: L, s, t + 1, 0, t' + 1, h => by
    cases x
    exact (hl.commute_headSegment t' L s (t + 1) (by omega)).symm
  | x :: L, 0, t + 1, s' + 1, t' + 1, h => by
    cases x
    exact hl.commute_headSegment t L (s' + 1) (t' + 1) (by omega)
  | x :: L, s + 1, t + 1, s' + 1, t' + 1, h => by
    rw [intervalTwist, intervalTwist]
    exact (hl.commute_intervalTwist L s t s' t' (by omega)).map _

end BordismPresentation.Push

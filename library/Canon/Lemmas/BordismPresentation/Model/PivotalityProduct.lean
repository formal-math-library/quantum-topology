/-
The three pieces of an opened leg fill a product.
-/
import Canon.Lemmas.BordismPresentation.Model.PivotalityCone

/-!
# The pieces of an opened leg

Let the spaces `A` and `B` cover the product `[0, 1] × C` by maps `J` and `K`, meeting along the
images of `C` by `a` and `b`, with `a' : C → A` the end `{1} × C`.  Then `[0, 1] × A`,
`[0, 1] × B` and the product of a square with `C` cover the cube `[0, 1] × ([0, 1] × C)`, the
first coordinate being the height: the first two by the collar of the three edges, the last as
the smaller square.  They meet along `a` and `b`, and along `a'` and the three lower edges of the
square.

## Main results

* `BordismPresentation.Model.exists_opened_pieces`: the three maps.
-/

open Set Function
open BordismPresentation.Fold

noncomputable section

namespace BordismPresentation.Model

/-- A point of the square, abscissa first, and a point of `C`, as a point of the cube, height
first. -/
private def cubePoint {C : Type*} (z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (w : C) :
    Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × C :=
  (z.2, z.1, w)

private theorem cubePoint_inj {C : Type*} {z z' : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} {w w' : C} :
    cubePoint z w = cubePoint z' w' ↔ z = z' ∧ w = w' := by
  simp [cubePoint, Prod.ext_iff]
  tauto

/-- **The pieces of an opened leg.** -/
theorem exists_opened_pieces {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {J : A → Icc (0 : ℝ) 1 × C} {K : B → Icc (0 : ℝ) 1 × C}
    (hJ : Continuous J) (hK : Continuous K) (hJi : Injective J) (hKi : Injective K)
    (hcover : range J ∪ range K = univ) {a a' : C → A} {b : C → B}
    (hmeet : ∀ p d, J p = K d ↔ ∃ w, p = a w ∧ d = b w)
    (ha' : ∀ w, J (a' w) = (⟨1, right_mem_Icc.2 zero_le_one⟩, w))
    (hne : ∀ w w', a w ≠ a' w') :
    ∃ (j : Icc (0 : ℝ) 1 × A → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × C)
      (k : Icc (0 : ℝ) 1 × B → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × C)
      (l : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × C → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × C),
      Continuous j ∧ Continuous k ∧ Continuous l ∧ Injective j ∧ Injective k ∧ Injective l ∧
      range j ∪ (range k ∪ range l) = univ ∧
      (∀ s p s' d, j (s, p) = k (s', d) ↔ s = s' ∧ ∃ w, p = a w ∧ d = b w) ∧
      (∀ s p h x w, j (s, p) = l (h, x, w) ↔
        p = a' w ∧ (x : ℝ) = coneEdgeWidth s ∧ (h : ℝ) = coneEdgeHeight s) ∧
      (∀ c e, k c ≠ l e) ∧
      ((∀ (s : Icc (0 : ℝ) 1) p, (s : ℝ) = 0 ∨ (s : ℝ) = 1 → ((j (s, p)).1 : ℝ) = 1) ∧
        (∀ (s : Icc (0 : ℝ) 1) d, (s : ℝ) = 0 ∨ (s : ℝ) = 1 → ((k (s, d)).1 : ℝ) = 1) ∧
        ∀ e, ((l e).1 : ℝ) = 1 / 2 + (e.1 : ℝ) / 2) ∧
      ∀ s p w, J p = (⟨0, left_mem_Icc.2 zero_le_one⟩, w) →
        ((j (s, p)).1 : ℝ) = coneEdgeHeight s ∧ ((j (s, p)).2.1 : ℝ) = coneEdgeWidth s ∧
          (j (s, p)).2.2 = w := by
  let j := fun c : Icc (0 : ℝ) 1 × A => cubePoint (collarPart (c.1, (J c.2).1)) (J c.2).2
  let k := fun c : Icc (0 : ℝ) 1 × B => cubePoint (collarPart (c.1, (K c.2).1)) (K c.2).2
  let l := fun c : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × C =>
    cubePoint (innerPart (c.2.1, c.1)) c.2.2
  have hone : ∀ p, ((J p).1 : ℝ) = 1 → p = a' (J p).2 := fun p h =>
    hJi (((ha' (J p).2).trans (Prod.ext (Subtype.ext h.symm) rfl)).symm)
  have hKone : ∀ d, ((K d).1 : ℝ) ≠ 1 := fun d h => by
    obtain ⟨w, hw, -⟩ := (hmeet (a' (K d).2) d).1
      ((ha' (K d).2).trans (Prod.ext (Subtype.ext h.symm) rfl))
    exact hne w _ hw.symm
  have hc : Continuous fun z : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × C => cubePoint z.1 z.2 := by
    unfold cubePoint; fun_prop
  refine ⟨j, k, l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s p s' d => ?_, fun s p h x w => ?_,
    fun c e he => ?_, ⟨fun s p hs => ?_, fun s d hs => ?_, fun e => rfl⟩, fun s p w hp => ?_⟩
  · exact hc.comp ((continuous_collarPart.comp (continuous_fst.prodMk
      (hJ.comp continuous_snd).fst)).prodMk (hJ.comp continuous_snd).snd)
  · exact hc.comp ((continuous_collarPart.comp (continuous_fst.prodMk
      (hK.comp continuous_snd).fst)).prodMk (hK.comp continuous_snd).snd)
  · exact hc.comp ((continuous_innerPart.comp (continuous_snd.fst.prodMk
      continuous_fst)).prodMk continuous_snd.snd)
  · rintro ⟨s, p⟩ ⟨s', p'⟩ h
    obtain ⟨h1, h2⟩ := cubePoint_inj.1 h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injective_collarPart h1)
    exact Prod.ext e1 (hJi (Prod.ext e2 h2))
  · rintro ⟨s, d⟩ ⟨s', d'⟩ h
    obtain ⟨h1, h2⟩ := cubePoint_inj.1 h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injective_collarPart h1)
    exact Prod.ext e1 (hKi (Prod.ext e2 h2))
  · rintro ⟨x, y, w⟩ ⟨x', y', w'⟩ h
    obtain ⟨h1, h2⟩ := cubePoint_inj.1 h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injective_innerPart h1)
    exact Prod.ext e2 (Prod.ext e1 h2)
  · refine eq_univ_of_forall fun ⟨y, x, w⟩ => ?_
    rcases exists_collarPart_or_innerPart (x, y) with ⟨⟨s, t⟩, ht⟩ | ⟨⟨u, v⟩, hv⟩
    · rcases (hcover.symm ▸ mem_univ (t, w) : (t, w) ∈ range J ∪ range K) with ⟨p, hp⟩ | ⟨d, hd⟩
      · exact Or.inl ⟨(s, p), by simp [j, hp, ht, cubePoint]⟩
      · exact Or.inr (Or.inl ⟨(s, d), by simp [k, hd, ht, cubePoint]⟩)
    · exact Or.inr (Or.inr ⟨(v, u, w), by simp [l, hv, cubePoint]⟩)
  · rw [← hmeet]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := cubePoint_inj.1 h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injective_collarPart h1)
      exact ⟨e1, Prod.ext e2 h2⟩
    · rintro ⟨rfl, h⟩
      simp [j, k, h]
  · constructor
    · intro he
      obtain ⟨h1, h2⟩ := cubePoint_inj.1 he
      obtain ⟨h3, h4, h5⟩ := collarPart_eq_innerPart_iff.1 h1
      refine ⟨(hone p h3).trans (congrArg a' ?_), h4, h5⟩
      exact h2
    · rintro ⟨rfl, h4, h5⟩
      refine cubePoint_inj.2 ⟨?_, by rw [ha']⟩
      rw [ha']
      exact collarPart_eq_innerPart_iff.2 ⟨rfl, h4, h5⟩
  · obtain ⟨h1, -⟩ := cubePoint_inj.1 he
    exact hKone c.2 (collarPart_eq_innerPart_iff.1 h1).1
  · exact collarPart_height s hs (J p).1
  · exact collarPart_height s hs (K d).1
  · simp [j, hp, cubePoint, collarPart_zero]

end BordismPresentation.Model

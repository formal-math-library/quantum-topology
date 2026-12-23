/-
Handle slides of trisection diagrams can be undone.
-/
import Canon.Lemmas.ComplementaryLemmas.TrisectionMoves.PantsMaps
import Canon.Lemmas.HandleCalculus.DiagramMoveLaws

/-!
# Undoing a handle slide

The curve that is slid, the curve it is slid over and the band sum bound a pair of pants.  Since
every permutation of the boundary circles of the standard pair of pants comes from an embedding of
it into itself, the band sum slid back over the same curve gives the old curve.

## Main results

* `ComplementaryLemmas.TrisectionMoves.exists_numbering`: the curves of the slid system, numbered by those
  of the old one.
* `ComplementaryLemmas.TrisectionMoves.isHandleSlide_symm`: the slide back.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.TrisectionMoves

open HandleCalculus.DiagramMoves

/-- If the union of one family of disjoint curves is that of another with one curve `i` replaced
by the curve `C`, then the first family is the second with this curve replaced, up to the
numbering. -/
theorem exists_numbering {X ι κ : Type*} [TopologicalSpace X] [Finite ι] [Finite κ]
    {A : ι → Set X} {B : κ → Set X} {i : ι} {C : Set X}
    (hA : ∀ l, IsClosed (A l) ∧ IsConnected (A l)) (hB : ∀ l, IsClosed (B l) ∧ IsConnected (B l))
    (hC : IsClosed C ∧ IsConnected C) (hdA : Pairwise (Disjoint on A))
    (hdB : Pairwise (Disjoint on B)) (hd : ∀ l, l ≠ i → Disjoint C (A l))
    (h : ⋃ l, B l = (⋃ (l) (_ : l ≠ i), A l) ∪ C) :
    ∃ σ : ι ≃ κ, B (σ i) = C ∧ ∀ l, l ≠ i → B (σ l) = A l := by
  classical
  have hi : update A i C i = C := update_self i C A
  have hl : ∀ {l}, l ≠ i → update A i C l = A l := fun hl => update_of_ne hl C A
  obtain ⟨σ, hσ⟩ := exists_equiv_of_iUnion_eq (A := update A i C) (B := B)
    (fun l => by
      by_cases e : l = i
      · rwa [e, hi]
      · rw [hl e]
        exact hA l) hB
    (fun l l' hll => by
      by_cases e : l = i
      · subst e
        rw [onFun, hi, hl hll.symm]
        exact hd l' hll.symm
      · by_cases e' : l' = i
        · subst e'
          rw [onFun, hi, hl e]
          exact (hd l e).symm
        · rw [onFun, hl e, hl e']
          exact hdA hll) hdB
    (by
      rw [h]
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨l, hx⟩
        by_cases e : l = i
        · rw [e, hi] at hx
          exact .inr hx
        · rw [hl e] at hx
          exact .inl ⟨l, e, hx⟩
      · rintro (⟨l, e, hx⟩ | hx)
        · exact ⟨l, by rwa [hl e]⟩
        · exact ⟨i, by rwa [hi]⟩)
  exact ⟨σ, (hσ i).trans hi, fun l e => (hσ l).trans (hl e)⟩

/-- The curves of a slid system: the band sum, which is the outer circle of the pair of pants `P`,
in place of the curve `i`, and the other curves as before. -/
theorem exists_slid_numbering {X : Type*} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {α : Fin n → Circle → X} {β : Fin m → Circle → X} (hα : ∀ l, Continuous (α l))
    (hβ : ∀ l, Continuous (β l)) (hdα : Pairwise fun l l' => Disjoint (range (α l)) (range (α l')))
    (hdβ : Pairwise fun l l' => Disjoint (range (β l)) (range (β l'))) {P : ℂ → X} {i j : Fin n}
    (hP : ContinuousOn P (Manifold3.discWithHoles 2)) (hinj : InjOn P (Manifold3.discWithHoles 2))
    (hPj : P '' sphere 1 (1 / 4) = range (α j))
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (α l)))
    (h : ⋃ l, range (β l) = (⋃ (l) (_ : l ≠ i), range (α l)) ∪ P '' sphere 0 3) :
    ∃ σ : Fin n ≃ Fin m, range (β (σ i)) = P '' sphere 0 3 ∧
      ∀ l, l ≠ i → range (β (σ l)) = range (α l) := by
  have := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨-, hs1, hs3⟩ := sphere_subset_discWithHoles_two
  refine exists_numbering (A := fun l => range (α l)) (B := fun l => range (β l))
    (fun l => ⟨(isCompact_range (hα l)).isClosed, isConnected_range (hα l)⟩)
    (fun l => ⟨(isCompact_range (hβ l)).isClosed, isConnected_range (hβ l)⟩)
    ⟨((isCompact_sphere _ _).image_of_continuousOn (hP.mono hs3)).isClosed,
      (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 (by norm_num)).image P
        (hP.mono hs3)⟩ hdα hdβ (fun l hl => ?_) h
  by_cases hlj : l = j
  · subst hlj
    rw [← hPj]
    refine Disjoint.image (disjoint_left.2 fun z hz hz' => ?_) hinj hs3 hs1
    rw [mem_sphere_iff_norm] at hz hz'
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    rw [sub_zero] at hz
    linarith
  · exact (hdis l hl hlj).mono_left (image_mono hs3)

/-- **A handle slide can be undone** by a handle slide. -/
theorem isHandleSlide_symm {T T' : Trisection.Diagram} (h : Trisection.IsHandleSlide T T') :
    Trisection.IsHandleSlide T' T := by
  obtain ⟨⟨S, g, _, k, γ, hγ, _, hdγ, _⟩, _, _⟩ := T'
  obtain ⟨hS, c, i, j, P, hij, hoth, hP, hinj, hPi, hPj, hdis, hsys⟩ := h
  change S = T.surface at hS
  subst hS
  obtain ⟨σ, hσi, hσ⟩ := exists_slid_numbering
    (fun l => (T.isSmoothEmbedding c l).isEmbedding.continuous)
    (fun l => (hγ c l).isEmbedding.continuous) (T.disjoint c) (hdγ c)
    (fun x hx => (hP ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt) hinj hPj hdis hsys
  obtain ⟨f, hf⟩ := exists_isPantsMap (Equiv.swap 0 1)
  have himg : ∀ k, (P ∘ f) '' pantsCircle k = P '' pantsCircle (Equiv.swap 0 1 k) := fun k => by
    rw [image_comp, hf.image_circle]
  refine ⟨rfl, c, σ i, σ j, P ∘ f, σ.injective.ne hij, fun c' hc' => (hoth c' hc').symm,
    fun x => (hf.isLocalDiffeomorphOn x).comp _ _ (hP ⟨f x, hf.mapsTo x.2⟩),
    hinj.comp hf.injOn hf.mapsTo, (himg 1).trans hσi.symm,
    (himg 2).trans (hPj.trans (hσ j hij.symm).symm), fun l hli hlj => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := σ.surjective l
    have hl : l ≠ i := fun e => hli (congrArg σ e)
    show Disjoint _ (range (γ c (σ l)))
    rw [hσ l hl, image_comp]
    exact (hdis l hl fun e => hlj (congrArg σ e)).mono_left (image_mono hf.mapsTo.image_subset)
  · show ⋃ l, range (T.curve c l) = (⋃ (l) (_ : l ≠ σ i), range (γ c l)) ∪ _
    rw [show (P ∘ f) '' sphere 0 3 = range (T.curve c i) from (himg 0).trans hPi]
    ext x
    simp only [mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨l, hx⟩
      by_cases e : l = i
      · exact .inr (e ▸ hx)
      · exact .inl ⟨σ l, σ.injective.ne e, (hσ l e).symm ▸ hx⟩
    · rintro (⟨l, hl, hx⟩ | hx)
      · obtain ⟨l, rfl⟩ := σ.surjective l
        exact ⟨l, hσ l (fun e => hl (congrArg σ e)) ▸ hx⟩
      · exact ⟨i, hx⟩

end ComplementaryLemmas.TrisectionMoves

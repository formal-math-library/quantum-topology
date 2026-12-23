/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookFlipDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookWindowSteps

/-!
# The flips of a letter of an open book on colourings of the rows

The nine flips of a letter, summed over the colours of the stages between, carry the trees of its
window after the letter back to the tree before it.  The labels of a new diagonal are all those of
its degree, so they resolve the products of the labels of two sides.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sum_bookStep_window`: a flip seen in a window.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sum_letterKernel_false`,
  `sum_letterKernel_true`: the two letters.
-/

open Set Function
open CategoryTheory MonoidalCategory StateSum TensorNetwork
open scoped Manifold ContDiff

universe w' v' u u₁ v₁

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open Model (Vertex rename)

namespace Stages

/-- Colours put in at places turned are the turned colours put in. -/
theorem extend_comp_perm {α β γ : Type*} {π : α → β} (hπ : Function.Injective π) (e : Equiv.Perm α)
    (c : α → γ) (σ : β → γ) : extend (π ∘ e) c σ = extend π (c ∘ e.symm) σ := by
  funext y
  by_cases h : ∃ i, π i = y
  · obtain ⟨i, rfl⟩ := h
    rw [hπ.extend_apply]
    conv_lhs => rw [← e.apply_symm_apply i]
    exact (hπ.comp e.injective).extend_apply _ _ _
  · exact (extend_apply' _ _ _ fun ⟨i, hi⟩ => h ⟨e i, hi⟩).trans (extend_apply' _ _ _ h).symm

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **The places after a letter**: colours put in at the window of a letter are, by the places of
the row after it, the turned colours put in. -/
theorem extend_comp_rowPlace_succ {j : ℕ} (hj : j < (bookWord w).length) {α : Type*}
    (c : Fin 10 → α) (σ : Index n → α) :
    extend (rowPlace w j ∘ windowIndex (bookWord w)[j].1) c (σ ∘ (rowPlace w j).symm) ∘
        rowPlace w (j + 1) =
      windowRowColours (bookWord w)[j].1 (c ∘ turnPlace (!(bookWord w)[j].2)) σ := by
  set a := (bookWord w)[j]
  have hinj := (rowPlace w j).injective.comp (windowIndex_injective a.1)
  have hsucc : ∀ y, rowPlace w (j + 1) y =
      (wordIndex ((bookWord w).take j)).symm ((closeIndex a).symm (number n y)) := fun y => by
    simp only [rowPlace, Equiv.trans_apply, List.take_succ_eq_append_getElem hj, wordIndex_append,
      wordIndex, one_mul]
    rfl
  funext y
  by_cases h : ∃ i, windowIndex a.1 i = y
  · obtain ⟨i, rfl⟩ := h
    rw [windowRowColours_windowIndex, comp_apply, hsucc, ← place_apply, closeIndex_symm_place,
      place_apply]
    exact hinj.extend_apply _ _ _
  · rw [not_exists] at h
    have hy : ∀ i, place a.1 i ≠ number n y := fun i e => h i ((number n).injective e)
    have hkeep : rowPlace w (j + 1) y = rowPlace w j y := by
      rw [hsucc, closeIndex_symm_of_notMem _ hy]
      rfl
    rw [windowRowColours_of_notMem _ _ _ h, comp_apply, hkeep]
    exact (extend_apply' _ _ _ fun ⟨i, hi⟩ => h i ((rowPlace w j).injective hi)).trans
      (congrArg σ ((rowPlace w j).symm_apply_apply y))

namespace Flip

variable {V : Type*} {N : ℕ} (f : Flip V N) {K : Type u} [Field K] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
  [MonoidalLinear K C] {tr : ∀ X : C, (X ⟶ X) →ₗ[K] K} {I I₀ : Type*} [Fintype I₀] {S : I → C}
  {B : ∀ a b c : I, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : I, I₀ → (S a ⊗ S c ⟶ S b)}

/-- **A tetrahedron weighs nothing off the states.** -/
theorem edgeWeight_eq_zero_of_notMem
    (hB : ∀ a b c : I, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    {st : I → I → I → Finset I₀} (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
    (e : Fin 4 → Fin 4 → I) (s : Fin 4 → I₀) {q : Fin 4}
    (h : s q ∉ st (faceSides e q 0) (faceSides e q 1) (faceSides e q 2)) :
    f.edgeWeight (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn e s =
      0 := by
  unfold edgeWeight
  cases f.positive
  · show negWeight tr (S (e 0 1)) (S (e 0 2)) (S (e 1 2)) (S (e 2 3)) (S (e 1 3)) (S (e 0 3))
      (B (e 2 3) (e 1 3) (e 1 2) (s 0)) (B (e 1 3) (e 0 3) (e 0 1) (s 2))
      (B' (e 2 3) (e 0 3) (e 0 2) (s 1)) (B' (e 1 2) (e 0 2) (e 0 1) (s 3)) = 0
    fin_cases q
    · simp [negWeight, (hst (e 2 3) (e 1 3) (e 1 2) (s 0) h).1]
    · simp [negWeight, (hst (e 2 3) (e 0 3) (e 0 2) (s 1) h).2]
    · simp [negWeight, (hst (e 1 3) (e 0 3) (e 0 1) (s 2) h).1]
    · simp [negWeight, (hst (e 1 2) (e 0 2) (e 0 1) (s 3) h).2]
  · show posWeight tr (S (e 0 1)) (S (e 0 2)) (S (e 1 2)) (S (e 2 3)) (S (e 1 3)) (S (e 0 3))
      (B (e 2 3) (e 0 3) (e 0 2) (s 1)) (B (e 1 2) (e 0 2) (e 0 1) (s 3))
      (B' (e 2 3) (e 1 3) (e 1 2) (s 0)) (B' (e 1 3) (e 0 3) (e 0 1) (s 2)) = 0
    fin_cases q
    · simp [posWeight, (hst (e 2 3) (e 1 3) (e 1 2) (s 0) h).2]
    · simp [posWeight, (hst (e 2 3) (e 0 3) (e 0 2) (s 1) h).1]
    · simp [posWeight, (hst (e 1 3) (e 0 3) (e 0 1) (s 2) h).2]
    · simp [posWeight, (hst (e 1 2) (e 0 2) (e 0 1) (s 3) h).1]

end Flip

end Stages

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t₀ d₀ o g) [T2Space M] {cuts : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) cuts h) {A : Set M}
  (hA : A = ∅) (ρ : PathDegree M G) {K : Type u} [Field K] {I I₀ : Type*}
  (gp gn : TetWeights K I I₀) (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K)
  (β : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → I)
  {Q : Type*} [AddCommMonoid Q] [Module K Q]

/-- **A flip of the book seen in a window**: the sum over a label of the new diagonal and all
states of the two new triangles, when the tetrahedron weighs nothing off the states. -/
theorem sum_bookStep_window [Fintype I₀] (k : Fin (bookFlips w).length) (f : Flip Local 10)
    (π : Fin 10 → Fin (4 * (n + 1))) (hπ : Function.Injective π)
    (hp : ∀ b, (bookFlips w)[k.val].pair b = π (f.pair b))
    (ho : (bookFlips w)[k.val].order = f.order)
    (hs : (bookFlips w)[k.val].positive = f.positive)
    (hzero : ∀ e s q, s q ∉ st (faceSides e q 0) (faceSides e q 1) (faceSides e q 2) →
      f.edgeWeight gp gn e s = 0)
    (c : Fin 10 → (Fin 3 → I) × I₀) (σ₀ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀)
    (hc : extend π c σ₀ ∈ P.bookColourings hh ρ col st β k) (e : Fin 4 → Fin 4 → I)
    (hlow : ∀ b, (c (f.pair b)).1 = faceSides e (lowerFace f.order b))
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Q) (Ψ : I → I₀ → I₀ → Q)
    (hΦ : ∀ j i l,
      let c' := update (update c (f.pair false)
          (faceSides (f.newLabels e j) (upperFace f.order false), i))
        (f.pair true) (faceSides (f.newLabels e j) (upperFace f.order true), l)
      extend π c' σ₀ ∈ P.bookColourings hh ρ col st β (k + 1) →
        Φ (extend π c' σ₀) = Ψ j i l) :
    ∑ σ' ∈ P.bookColourings hh ρ col st β (k + 1),
        bookStep hh gp gn dim k (extend π c σ₀) σ' • Φ σ' =
      ∑ j ∈ P.diagColours hh ρ col k, dim j • ∑ i, ∑ l,
        f.edgeWeight gp gn (f.newLabels e j) (f.colours (Prod.snd ∘ c)
          (update (update (Prod.snd ∘ c) (f.pair false) i) (f.pair true) l)) • Ψ j i l := by
  classical
  have hlow' : ∀ b, (extend π c σ₀ ((bookFlips w)[k.val].pair b)).1 =
      faceSides e (lowerFace (bookFlips w)[k.val].order b) := fun b => by
    rw [hp, hπ.extend_apply, ho]
    exact hlow b
  have hnl : ∀ j, (bookFlips w)[k.val].newLabels e j = f.newLabels e j := fun j => by
    funext a b
    simp only [Flip.newLabels, ho]
  have hup : ∀ v v', update (update (extend π c σ₀) (π (f.pair false)) v) (π (f.pair true)) v' =
      extend π (update (update c (f.pair false) v) (f.pair true) v') σ₀ := fun v v' => by
    funext y
    by_cases hy : ∃ i, π i = y
    · obtain ⟨i, rfl⟩ := hy
      simp only [update_apply, hπ.extend_apply, hπ.eq_iff]
    · rw [not_exists] at hy
      rw [update_of_ne (Ne.symm (hy _)), update_of_ne (Ne.symm (hy _)),
        extend_apply' _ _ _ fun ⟨i, hi⟩ => hy i hi, extend_apply' _ _ _ fun ⟨i, hi⟩ => hy i hi]
  have hne : f.pair false ≠ f.pair true := fun h =>
    ((bookSchedule w).valid k.isLt).pair_ne ((hp false).trans ((congrArg π h).trans (hp true).symm))
  refine (P.sum_bookStep_smul hh ρ gp gn col st dim β k hc e hlow' Φ).trans
    (Finset.sum_congr rfl fun j hj => congrArg (dim j • ·) ?_)
  have hterm : ∀ i l,
      let c' := update (update c (f.pair false)
          (faceSides (f.newLabels e j) (upperFace f.order false), i))
        (f.pair true) (faceSides (f.newLabels e j) (upperFace f.order true), l)
      (bookFlips w)[k.val].edgeWeight gp gn (f.newLabels e j)
          ((bookFlips w)[k.val].colours (Prod.snd ∘ extend π c σ₀) (Prod.snd ∘ extend π c' σ₀)) =
        f.edgeWeight gp gn (f.newLabels e j) (f.colours (Prod.snd ∘ c)
          (update (update (Prod.snd ∘ c) (f.pair false) i) (f.pair true) l)) := fun i l => by
    simp only [Flip.edgeWeight, Flip.colours, hs, ho, hp, comp_apply, hπ.extend_apply]
    cases f.positive <;> simp [hne]
  have hst₀ : ∀ i l,
      i ∉ st (faceSides (f.newLabels e j) (upperFace f.order false) 0)
        (faceSides (f.newLabels e j) (upperFace f.order false) 1)
        (faceSides (f.newLabels e j) (upperFace f.order false) 2) ∨
      l ∉ st (faceSides (f.newLabels e j) (upperFace f.order true) 0)
        (faceSides (f.newLabels e j) (upperFace f.order true) 1)
        (faceSides (f.newLabels e j) (upperFace f.order true) 2) →
      f.edgeWeight gp gn (f.newLabels e j) (f.colours (Prod.snd ∘ c)
          (update (update (Prod.snd ∘ c) (f.pair false) i) (f.pair true) l)) = 0 := by
    rintro i l (h | h)
    · refine hzero _ _ (upperFace f.order false) ?_
      rwa [Flip.colours_upper, update_of_ne hne, update_self]
    · refine hzero _ _ (upperFace f.order true) ?_
      rwa [Flip.colours_upper, update_self]
  simp only [hnl, ho, hp, hup]
  refine (Finset.sum_congr rfl fun i hi => ?_).trans
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_)
  · refine (Finset.sum_congr rfl fun l hl => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_)
    · refine (congrArg₂ (fun (u : K) (v : Q) => u • v) (hterm i l) (hΦ j i l ?_))
      have := P.update_mem_bookColourings hh ρ col st β k hc e hlow' hj (i := i) (l := l)
        (by rw [hnl, ho]; exact hi) (by rw [hnl, ho]; exact hl)
      rwa [hp, hp, hnl, ho, hup] at this
    · rw [hst₀ i l (.inr hl), zero_smul]
  · exact Finset.sum_eq_zero fun l _ => by rw [hst₀ i l (.inl hi), zero_smul]

section Category

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] {tr : ∀ X : C, (X ⟶ X) →ₗ[K] K} {S S' : I → C}
  (D : ∀ j, TraceDual tr (S j) (S' j)) [Fintype I₀] {B : ∀ a b c : I, I₀ → (S b ⟶ S a ⊗ S c)}
  {B' : ∀ a b c : I, I₀ → (S a ⊗ S c ⟶ S b)}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : I, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hc : CornerComplete (tr := tr) S S' D B B' col)
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hβ : ∀ z, β z ∈ col (P.bindingDegree ρ (classEdge w z))⁻¹)
  (k : Fin (bookFlips w).length) (q : Fin 9) (π : Fin 10 → Fin (4 * (n + 1)))
  (hπ : Function.Injective π)
  (hp : ∀ b, (bookFlips w)[k.val].pair b = π ((lowFlip q).pair b))
  (L : WindowLabels I) (σ₀ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀)
  (T : (S L.pt ⟶ L.sides S S') →ₗ[K] Q) (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Q)

include hA hcyc hsep hc hst hβ hπ hp

/-- **A flip of a crossing in the book**. -/
theorem sum_bookStep_lowFlip (ho : (bookFlips w)[k.val].order = (lowFlip q).order)
    (hs : (bookFlips w)[k.val].positive = (lowFlip q).positive)
    (z : (Fin 9 → I) × (Fin 10 → I₀))
    (hz : extend π (windowColours L z.1 z.2 q.castSucc) σ₀ ∈ P.bookColourings hh ρ col st β k)
    (hΦ : ∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z'.1 z'.2 q.succ) σ₀ ∈ P.bookColourings hh ρ col st β (k + 1) →
        Φ (extend π (windowColours L z'.1 z'.2 q.succ) σ₀) =
          T (windowTree S S' D B B' L z'.1 z'.2 q.succ)) :
    ∑ σ' ∈ P.bookColourings hh ρ col st β (k + 1),
        bookStep hh (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) k (extend π (windowColours L z.1 z.2 q.castSucc) σ₀) σ' •
          Φ σ' =
      T (windowTree S S' D B B' L z.1 z.2 q.castSucc) := by
  have hlow := windowSides_lower L z.1 q
  rw [P.sum_bookStep_window hh ρ _ _ col st _ β k (lowFlip q) π hπ hp ho hs
    (fun e s _ h => (lowFlip q).edgeWeight_eq_zero_of_notMem hB hst e s h) _ σ₀ hz
    (windowEdges L z.1 q) hlow Φ (fun j i l => T (windowTree S S' D B B' L
      (update z.1 (windowDiag q) j)
      (update (update z.2 ((lowFlip q).pair false) i) ((lowFlip q).pair true) l) q.succ))
    fun j i l => by
      rw [← (windowColours_update L z.1 z.2 q j i l).1]
      exact hΦ (_, _)]
  have hlow' : ∀ b, (extend π (windowColours L z.1 z.2 q.castSucc) σ₀
      ((bookFlips w)[k.val].pair b)).1 =
      faceSides (windowEdges L z.1 q) (lowerFace (bookFlips w)[k.val].order b) := fun b => by
    rw [hp, hπ.extend_apply, ho]
    exact hlow b
  rw [windowTree_eq_sum S S' D B B' hcyc hB hsep hc (P.flipDegree hh ρ k)
    (P.isFlipDegree_bookDegree hh ρ k).trans L z.1 z.2 q (P.diagColours hh ρ col k)
    (fun a b hab hd => P.diagColours_eq_flipDegree hh hA ρ col k hab (by rwa [ho]))
    (fun a b hab hd => P.mem_col_edge hh hA ρ col st β hβ k hz _ hlow' hab (by rwa [ho]))]
  simp only [map_sum, map_smul]
  rfl

/-- **A flip of a crossing undone in the book**. -/
theorem sum_bookStep_back (ho : (bookFlips w)[k.val].order = (lowFlip q).back.order)
    (hs : (bookFlips w)[k.val].positive = (lowFlip q).back.positive)
    (z : (Fin 9 → I) × (Fin 10 → I₀))
    (hz : extend π (windowColours L z.1 z.2 q.succ) σ₀ ∈ P.bookColourings hh ρ col st β k)
    (hΦ : ∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z'.1 z'.2 q.castSucc) σ₀ ∈
          P.bookColourings hh ρ col st β (k + 1) →
        Φ (extend π (windowColours L z'.1 z'.2 q.castSucc) σ₀) =
          T (windowTree S S' D B B' L z'.1 z'.2 q.castSucc)) :
    ∑ σ' ∈ P.bookColourings hh ρ col st β (k + 1),
        bookStep hh (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) k (extend π (windowColours L z.1 z.2 q.succ) σ₀) σ' •
          Φ σ' =
      T (windowTree S S' D B B' L z.1 z.2 q.succ) := by
  have hlow : ∀ b, (windowColours L z.1 z.2 q.succ ((lowFlip q).back.pair b)).1 =
      faceSides (windowEdges L z.1 q) (lowerFace (lowFlip q).back.order b) := fun b => by
    rw [((lowFlip q).back_faces b).1]
    exact windowSides_upper L z.1 q b
  rw [P.sum_bookStep_window hh ρ _ _ col st _ β k (lowFlip q).back π hπ hp ho hs
    (fun e s _ h => (lowFlip q).back.edgeWeight_eq_zero_of_notMem hB hst e s h) _ σ₀ hz
    (windowEdges L z.1 q) hlow Φ (fun j i l => T (windowTree S S' D B B' L
      (update z.1 (windowDiag q) j)
      (update (update z.2 ((lowFlip q).pair false) i) ((lowFlip q).pair true) l) q.castSucc))
    fun j i l => by
      intro c' hm
      have e := (windowColours_update L z.1 z.2 q j i l).2
      exact (congrArg (fun c => Φ (extend π c σ₀)) e.symm).trans
        (hΦ (_, _) ((congrArg (fun c => extend π c σ₀ ∈ _) e).mpr hm))]
  have hlow' : ∀ b, (extend π (windowColours L z.1 z.2 q.succ) σ₀
      ((bookFlips w)[k.val].pair b)).1 =
      faceSides (windowEdges L z.1 q) (lowerFace (bookFlips w)[k.val].order b) := fun b => by
    rw [hp, hπ.extend_apply, ho]
    exact hlow b
  rw [windowTree_eq_sum_back S S' D B B' hcyc hB hsep hc (P.flipDegree hh ρ k)
    (P.isFlipDegree_bookDegree hh ρ k).trans L z.1 z.2 q (P.diagColours hh ρ col k)
    (fun a b hab hd => P.diagColours_eq_flipDegree hh hA ρ col k hab (by rwa [ho]))
    (fun a b hab hd => P.mem_col_edge hh hA ρ col st β hβ k hz _ hlow' hab (by rwa [ho]))]
  simp only [map_sum, map_smul]
  rfl

end Category

/-- A sum along a letter over colourings of the row after it. -/
theorem sum_letterKernel_eq {j : ℕ} (hj : j < (bookWord w).length)
    (σ : Index n → (Fin 3 → I) × I₀) (F : (Index n → (Fin 3 → I) × I₀) → Q) :
    ∑ τ ∈ P.rowColourings hh ρ col st β (j + 1),
        P.letterKernel hh ρ gp gn col st dim β j σ τ • F τ =
      ∑ y ∈ P.bookColourings hh ρ col st β (letterStart n j + 9),
        stepSum (P.bookColourings hh ρ col st β) (bookStep hh gp gn dim) (letterStart n j) 9
          (σ ∘ (rowPlace w j).symm) y • F (y ∘ rowPlace w (j + 1)) := by
  have hst : letterStart n (j + 1) = letterStart n j + 9 := by
    simp only [letterStart]
    omega
  refine Finset.sum_nbij' (fun τ => τ ∘ (rowPlace w (j + 1)).symm)
    (fun y => y ∘ rowPlace w (j + 1)) (fun τ hτ => ?_) (fun y hy => ?_)
    (fun τ _ => by simp [comp_assoc]) (fun y _ => by simp [comp_assoc]) (fun τ _ => ?_)
  · rw [← hst]
    exact (P.mem_rowColourings_iff hh ρ col st β (Nat.succ_le_of_lt hj)).2 hτ
  · refine (P.mem_rowColourings_iff hh ρ col st β (Nat.succ_le_of_lt hj)).1 ?_
    rw [hst]
    simpa [comp_assoc] using hy
  · simp [letterKernel, comp_assoc]

section Letters

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] {tr : ∀ X : C, (X ⟶ X) →ₗ[K] K} {S S' : I → C}
  (D : ∀ j, TraceDual tr (S j) (S' j)) [Fintype I₀] {B : ∀ a b c : I, I₀ → (S b ⟶ S a ⊗ S c)}
  {B' : ∀ a b c : I, I₀ → (S a ⊗ S c ⟶ S b)}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : I, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hc : CornerComplete (tr := tr) S S' D B B' col)
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hβ : ∀ z, β z ∈ col (P.bindingDegree ρ (classEdge w z))⁻¹)
  {j : ℕ} (hj : j < (bookWord w).length)
  {σ : Index n → (Fin 3 → I) × I₀} (hσ : σ ∈ P.rowColourings hh ρ col st β j)
  (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀)
  (T : (S L.pt ⟶ L.sides S S') →ₗ[K] Q) (F : (Index n → (Fin 3 → I) × I₀) → Q)

include hA hcyc hsep hc hst hβ hσ

/-- **The letter with the left slit below carries the trees after it back to the tree before
it.** -/
theorem sum_letterKernel_false (hb : (bookWord w)[j].2 = false)
    (hw : ∀ i, σ (windowIndex (bookWord w)[j].1 i) = windowStartColours L ℓ r i)
    (hF : ∀ p : (Fin 9 → I) × (Fin 10 → I₀),
      windowRowColours (bookWord w)[j].1 (windowEndColours L p.1 p.2) σ ∈
          P.rowColourings hh ρ col st β (j + 1) →
        F (windowRowColours (bookWord w)[j].1 (windowEndColours L p.1 p.2) σ) =
          T (windowTree9 S S' D B B' L p.1 p.2)) :
    ∑ τ ∈ P.rowColourings hh ρ col st β (j + 1),
        P.letterKernel hh ρ (categoryLabelModel tr S B B' hB).gp
            (categoryLabelModel tr S B B' hB).gn col st (fun i => tr (S i) (𝟙 (S i))) β j σ τ •
          F τ =
      T (windowTree0 S S' D B B' L ℓ r) := by
  set π := rowPlace w j ∘ windowIndex (bookWord w)[j].1 with hπdef
  have hπ : Function.Injective π := (rowPlace w j).injective.comp (windowIndex_injective _)
  set σ₀ := σ ∘ (rowPlace w j).symm with hσ₀
  have hmem := (P.mem_rowColourings_iff hh ρ col st β hj.le).2 hσ
  have h0 : extend π (windowColours L ℓ r 0) σ₀ = σ₀ := by
    funext y
    by_cases hy : ∃ i, π i = y
    · obtain ⟨i, rfl⟩ := hy
      rw [hπ.extend_apply]
      simp [σ₀, π, hw, windowColours, windowSides, windowStartColours]
    · exact extend_apply' _ _ _ hy
  have hsteps : ∀ t < 9, ∀ z : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t)) σ₀ ∈
          P.bookColourings hh ρ col st β (letterStart n j + t) → ∀ Φ : _ → Q,
      (∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
        extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1))) σ₀ ∈
            P.bookColourings hh ρ col st β (letterStart n j + t + 1) →
          Φ (extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1))) σ₀) =
            T (windowTree S S' D B B' L z'.1 z'.2 (Fin.ofNat 10 (t + 1)))) →
      ∑ y ∈ P.bookColourings hh ρ col st β (letterStart n j + t + 1),
        bookStep hh (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) (letterStart n j + t)
            (extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t)) σ₀) y • Φ y =
        T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t)) := by
    intro t ht z hz Φ hΦ
    obtain ⟨e₁, e₂⟩ : Fin.ofNat 10 t = (⟨t, ht⟩ : Fin 9).castSucc ∧
        Fin.ofNat 10 (t + 1) = (⟨t, ht⟩ : Fin 9).succ := by
      constructor <;> ext <;> simp <;> omega
    rw [e₁] at hz ⊢
    rw [e₂] at hΦ
    have hk := getElem_bookFlips hj ht (letterFlip_lt hj ⟨t, ht⟩)
    simp only [letterFlips, List.getElem_map, hb, windowFlips, List.getElem_ofFn] at hk
    exact P.sum_bookStep_lowFlip hh hA ρ col st β D hcyc hB hsep hc hst hβ
      ⟨_, letterFlip_lt hj ⟨t, ht⟩⟩ ⟨t, ht⟩ π hπ
      (fun b => by simp only [hk, π]; rfl) L σ₀ T Φ
      (by simp only [hk]; rfl) (by simp only [hk]; rfl) z hz hΦ
  rw [P.sum_letterKernel_eq hh ρ _ _ col st _ β hj σ F]
  have key := sum_stepSum_smul_eq _ _ 9 (letterStart n j)
    (fun t z => extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t)) σ₀)
    (fun t z => T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t))) hsteps (ℓ, r)
    (h0.symm ▸ hmem) (fun y => F (y ∘ rowPlace w (j + 1))) fun p hp => by
      have e : extend π (windowColours L p.1 p.2 (Fin.ofNat 10 9)) σ₀ ∘ rowPlace w (j + 1) =
          windowRowColours (bookWord w)[j].1 (windowEndColours L p.1 p.2) σ := by
        rw [extend_comp_rowPlace_succ w hj, hb]
        refine congrArg (windowRowColours _ · σ) (funext fun i => ?_)
        exact Prod.ext (windowSides_nine L p.1 i) rfl
      show F (_ ∘ _) = _
      rw [e]
      refine hF p ?_
      rw [← e]
      refine (P.mem_rowColourings_iff hh ρ col st β (Nat.succ_le_of_lt hj)).1 ?_
      simpa [comp_assoc, letterStart, Nat.mul_succ, Nat.add_assoc] using hp
  simp only [show Fin.ofNat 10 0 = 0 from rfl, h0] at key
  exact key

/-- **The letter with the left slit above carries the trees before the crossing back to the tree
after it.** -/
theorem sum_letterKernel_true (hb : (bookWord w)[j].2 = true)
    (hw : ∀ i, σ (windowIndex (bookWord w)[j].1 i) = windowEndColours L ℓ r i)
    (hF : ∀ p : (Fin 9 → I) × (Fin 10 → I₀),
      windowRowColours (bookWord w)[j].1 (windowStartColours L p.1 p.2) σ ∈
          P.rowColourings hh ρ col st β (j + 1) →
        F (windowRowColours (bookWord w)[j].1 (windowStartColours L p.1 p.2) σ) =
          T (windowTree0 S S' D B B' L p.1 p.2)) :
    ∑ τ ∈ P.rowColourings hh ρ col st β (j + 1),
        P.letterKernel hh ρ (categoryLabelModel tr S B B' hB).gp
            (categoryLabelModel tr S B B' hB).gn col st (fun i => tr (S i) (𝟙 (S i))) β j σ τ •
          F τ =
      T (windowTree9 S S' D B B' L ℓ r) := by
  set π₀ := rowPlace w j ∘ windowIndex (bookWord w)[j].1 with hπdef
  have hπ₀ : Function.Injective π₀ := (rowPlace w j).injective.comp (windowIndex_injective _)
  set π := π₀ ∘ turnPlace false with hπ'
  have hπ : Function.Injective π := hπ₀.comp (turnPlace false).injective
  set σ₀ := σ ∘ (rowPlace w j).symm with hσ₀
  have hmem := (P.mem_rowColourings_iff hh ρ col st β hj.le).2 hσ
  have hturn : ∀ i, (turnPlace false).symm i = turnPlace true i := fun i => rfl
  have h0 : extend π (windowColours L ℓ r 9) σ₀ = σ₀ := by
    rw [hπ', extend_comp_perm hπ₀]
    funext y
    by_cases hy : ∃ i, π₀ i = y
    · obtain ⟨i, rfl⟩ := hy
      rw [hπ₀.extend_apply, comp_apply, hturn]
      simp only [σ₀, π₀, comp_apply, Equiv.symm_apply_apply, hw]
      exact Prod.ext (windowSides_nine L ℓ i) rfl
    · exact extend_apply' _ _ _ hy
  have hsteps : ∀ t < 9, ∀ z : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t).rev) σ₀ ∈
          P.bookColourings hh ρ col st β (letterStart n j + t) → ∀ Φ : _ → Q,
      (∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
        extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1)).rev) σ₀ ∈
            P.bookColourings hh ρ col st β (letterStart n j + t + 1) →
          Φ (extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1)).rev) σ₀) =
            T (windowTree S S' D B B' L z'.1 z'.2 (Fin.ofNat 10 (t + 1)).rev)) →
      ∑ y ∈ P.bookColourings hh ρ col st β (letterStart n j + t + 1),
        bookStep hh (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) (letterStart n j + t)
            (extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t).rev) σ₀) y • Φ y =
        T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t).rev) := by
    intro t ht z hz Φ hΦ
    obtain ⟨e₁, e₂⟩ : (Fin.ofNat 10 t).rev = (⟨t, ht⟩ : Fin 9).rev.succ ∧
        (Fin.ofNat 10 (t + 1)).rev = (⟨t, ht⟩ : Fin 9).rev.castSucc := by
      constructor <;> ext <;> simp [Fin.val_rev] <;> omega
    rw [e₁] at hz ⊢
    rw [e₂] at hΦ
    have hk := getElem_bookFlips hj ht (letterFlip_lt hj ⟨t, ht⟩)
    simp only [letterFlips, List.getElem_map, hb, windowFlips, List.getElem_ofFn] at hk
    exact P.sum_bookStep_back hh hA ρ col st β D hcyc hB hsep hc hst hβ
      ⟨_, letterFlip_lt hj ⟨t, ht⟩⟩ (⟨t, ht⟩ : Fin 9).rev π hπ
      (fun b => by simp only [hk, π, π₀]; rfl) L σ₀ T Φ
      (by simp only [hk]; rfl) (by simp only [hk]; rfl) z hz hΦ
  rw [P.sum_letterKernel_eq hh ρ _ _ col st _ β hj σ F]
  have key := sum_stepSum_smul_eq _ _ 9 (letterStart n j)
    (fun t z => extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t).rev) σ₀)
    (fun t z => T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t).rev)) hsteps (ℓ, r)
    (h0.symm ▸ hmem) (fun y => F (y ∘ rowPlace w (j + 1))) fun p hp => by
      have e : extend π (windowColours L p.1 p.2 (Fin.ofNat 10 9).rev) σ₀ ∘ rowPlace w (j + 1) =
          windowRowColours (bookWord w)[j].1 (windowStartColours L p.1 p.2) σ := by
        rw [hπ', extend_comp_perm hπ₀, extend_comp_rowPlace_succ w hj, hb]
        refine congrArg (windowRowColours _ · σ) (funext fun i => ?_)
        show windowColours L p.1 p.2 0 ((turnPlace false).symm (turnPlace false i)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      show F (_ ∘ _) = _
      rw [e]
      refine hF p ?_
      rw [← e]
      refine (P.mem_rowColourings_iff hh ρ col st β (Nat.succ_le_of_lt hj)).1 ?_
      simpa [comp_assoc, letterStart, Nat.mul_succ, Nat.add_assoc] using hp
  simp only [show (Fin.ofNat 10 0).rev = 9 from rfl, h0] at key
  exact key

end Letters

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end

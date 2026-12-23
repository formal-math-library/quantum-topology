/-
The sheets of a surface near a vertex, read off coordinates of a model.
-/
import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Germs

/-!
# The index of a sheet

If at every surface point of a model exactly one of some coordinates is positive, an isomorphism
with the model gives every edge of a surface an index, which does not change within a surface.

## Main results

* `DefectTQFT.exists_sheetIndex`: the index, its invariance, and how it is read off a point.
-/

open Finset Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {P : Type (u + 1)}
  {A B : StratifiedComplex (trivialRTLabels k P) 1}

/-- The index of the edges of surfaces by a family of coordinates of a model. -/
theorem exists_sheetIndex {ι : Type*} (Φ : A.Iso B) (pick : ι → ℕ)
    (hB : ∀ (y : B.Space) (σ : SurfaceLabel k), B.labelAt y = some ⟨2, σ⟩ →
      ∃! i, 0 < y.1 (pick i)) :
    ∃ f : SurfaceCell A → ι,
      (∀ t t', SurfaceJoined A ∅ t t' → f t = f t') ∧
      (∀ (t : SurfaceCell A) (x : A.Space) (σ : SurfaceLabel k) (i : ι),
        A.support x.1 ⊆ t.cell → A.labelAt x = some ⟨2, σ⟩ →
        0 < (Φ.toHomeomorph x).1 (pick i) → f t = i) ∧
      ∀ (t : SurfaceCell A) (u : ℕ) (s : Finset ℕ) (i : ι), u ∈ t.cell →
        Φ.GermMapsTo u t.cell s → pick i ∈ s → f t = i := by
  classical
  have hsurf : ∀ (t : SurfaceCell A), ∃ i : ι, ∀ (x : A.Space) (σ : SurfaceLabel k) (j : ι),
      A.support x.1 ⊆ t.cell → A.labelAt x = some ⟨2, σ⟩ →
      0 < (Φ.toHomeomorph x).1 (pick j) → i = j := by
    intro t
    obtain ⟨a, b, hab, hcell⟩ :=
      card_eq_two.1 (show t.cell.card = 2 by have := t.card_eq; omega)
    have h : ({a, b} : Finset ℕ) ∈ A.faces := by rw [← hcell, mem_faces, t.label_eq]; rfl
    let γ : ℝ → ℕ → ℝ := fun r => (Φ.toHomeomorph (edgePoint hab h r)).1
    have hγ : Continuous γ :=
      continuous_subtype_val.comp (Φ.toHomeomorph.continuous.comp continuous_edgePoint)
    have hint : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃! j, 0 < γ r (pick j) := fun r hr => by
      refine hB _ t.label ?_
      rw [Φ.labelAt_eq, labelAt, support_edgePoint hr.1 hr.2, ← hcell]
      exact t.label_eq
    let U : ι → Set ℝ := fun j => {r | 0 < γ r (pick j)}
    have hU : ∀ j, IsOpen (U j) := fun j =>
      isOpen_lt continuous_const ((continuous_apply _).comp hγ)
    obtain ⟨i, hi, -⟩ := hint (1 / 2) ⟨by norm_num, by norm_num⟩
    have hall : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ j, 0 < γ r (pick j) → i = j := by
      intro r hr j hj
      by_contra hne
      have hV : IsOpen (⋃ l ∈ {l | l ≠ i}, U l) := isOpen_biUnion fun l _ => hU l
      obtain ⟨q, hq, hq1, hq2⟩ := isPreconnected_Ioo (U i) _ (hU i) hV (fun q hq => by
          obtain ⟨l, hl, -⟩ := hint q hq
          by_cases hli : l = i
          · exact Or.inl (hli ▸ hl)
          · exact Or.inr (Set.mem_iUnion₂.2 ⟨l, hli, hl⟩))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hi⟩
        ⟨r, hr, Set.mem_iUnion₂.2 ⟨j, Ne.symm hne, hj⟩⟩
      obtain ⟨l, hl, hlq⟩ := Set.mem_iUnion₂.1 hq2
      exact hl ((hint q hq).unique hlq hq1)
    refine ⟨i, fun x σ j hx hσ hj => ?_⟩
    have hx' := eq_edgePoint (hab := hab) (h := h) x (hcell ▸ hx)
    set r := x.1 b
    have hj' : 0 < γ r (pick j) := by
      show 0 < (Φ.toHomeomorph (edgePoint hab h r)).1 (pick j)
      rwa [← hx']
    have hr1 : r ≤ 1 := by
      have hs := sum_eq_one A x (subset_vertexFinset h) (hcell ▸ hx)
      rw [sum_pair hab] at hs
      linarith [x.2.1 a]
    have hev : ∀ᶠ q in 𝓝 r, 0 < γ q (pick j) :=
      (((continuous_apply (pick j)).comp hγ).tendsto r).eventually (lt_mem_nhds hj')
    rcases eq_or_lt_of_le hr1 with hr | hr
    · obtain ⟨q, hq, hqI⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Iio r))).and
        (Ioo_mem_nhdsLT (show (0 : ℝ) < r by linarith))).exists
      exact hall q ⟨hqI.1, by linarith [hqI.2]⟩ j hq
    rcases eq_or_lt_of_le (show 0 ≤ r from x.2.1 b) with hr0 | hr0
    · obtain ⟨q, hq, hqI⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi r))).and
        (Ioo_mem_nhdsGT hr)).exists
      exact hall q ⟨by linarith [hqI.1], hqI.2⟩ j hq
    · exact hall r ⟨hr0, hr⟩ j hj'
  choose f hf using hsurf
  refine ⟨f, fun t t' h => ?_, fun t x σ i => hf t x σ i, fun t u s i hu hg hi => ?_⟩
  · induction h with
    | refl => rfl
    | @tail t₁ t₂ _ hst ih =>
      obtain ⟨g, σ, -, hg₁, hg₂, -, hlab⟩ := hst
      obtain ⟨x, hx⟩ := exists_support_eq (P := A) (s := g) (mem_faces.2 (by rw [hlab]; rfl))
      have hxl : A.labelAt x = some ⟨2, σ⟩ := by rw [labelAt, hx, hlab]
      obtain ⟨j, hj, -⟩ := hB _ σ ((Φ.labelAt_eq x).trans hxl)
      rw [ih, hf t₁ x σ j (hx ▸ hg₁) hxl hj, hf t₂ x σ j (hx ▸ hg₂) hxl hj]
  · obtain ⟨δ, hδ, hg⟩ := hg
    obtain ⟨x, hx, hxu⟩ := exists_support_eq_near (P := A) (mem_faces.2 (by rw [t.label_eq]; rfl))
      (show t.cell.card = 2 by have := t.card_eq; omega) hu hδ
    refine hf t x t.label i hx.subset (by rw [labelAt, hx, t.label_eq]) ?_
    exact lt_of_le_of_ne ((Φ.toHomeomorph x).2.1 _) (Ne.symm
      ((ne_zero_iff_mem_support _ _).2 ((hg x hx hxu).symm ▸ hi)))

end DefectTQFT

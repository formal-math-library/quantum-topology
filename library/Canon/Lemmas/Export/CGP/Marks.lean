import Canon.RibbonGraph.Deformation
import Canon.RibbonGraph.EmptyBoundary
import Canon.Lemmas.RibbonGraph.Juxtaposition

/-!
# Colours that mark annuli of a closed diagram

An annulus whose colour colours nothing else is seen by the figure of a closed diagram, and stays
such an annulus along deformations.

## Main results

* `Export.HasMarks.of_figure_eq`, `Export.hasMarks_iff_of_isDeformableTo`: marks are kept.
* `Export.HasMarks.exists_numbering`: marks number annuli.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Export

open RibbonGraphB

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- Each of the colours `c i` colours one ribbon, an annulus. -/
def HasMarks (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (c : Fin n → C) : Prop :=
  ∀ i, ∃ ρ, D.graph.annular ρ = true ∧ ∀ ρ', D.colouring.ribbon ρ' = c i ↔ ρ' = ρ

variable {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {c : Fin n → C}

/-- A point of a ribbon lies on a ribbon of the same colour of any diagram with the same figure. -/
theorem exists_strand_eq_of_figure_eq (h : D.figure = D'.figure) (ρ : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ ρ', ∃ s' ∈ Icc (0 : ℝ) 1, D'.colouring.ribbon ρ' = D.colouring.ribbon ρ ∧
      D'.strand ρ' s' = D.strand ρ s := by
  have hz : (D.strand ρ s, ((1 : ℝ) * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s,
      (1 : ℝ) • D.framing ρ s + (0 : ℝ) • deriv (D.strand ρ) s, D.colouring.ribbon ρ) ∈
        D'.figure.1 := h ▸ ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨ρ', s', hs', a, -, b, -, e, heq⟩ := hz
  simp only [Prod.mk.injEq] at heq
  exact ⟨ρ', s', hs', heq.2.2.2.symm, heq.1.symm⟩

/-- Marks are seen by the figure. -/
theorem HasMarks.of_figure_eq (hD : HasMarks D c) (h : D.figure = D'.figure) : HasMarks D' c := by
  intro i
  obtain ⟨ρ, hρ, hc⟩ := hD i
  obtain ⟨ρ₁, s₁, hs₁, hcol₁, he₁⟩ := exists_strand_eq_of_figure_eq h ρ
    (left_mem_Icc.2 zero_le_one)
  rw [(hc ρ).2 rfl] at hcol₁
  -- the ribbons of the colour lie on the annulus
  have hsub : ∀ ρ', D'.colouring.ribbon ρ' = c i → ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (0 : ℝ) 1, D.strand ρ t = D'.strand ρ' s := fun ρ' hρ' s hs => by
    obtain ⟨ρ₀, t, ht, hcol, he⟩ := exists_strand_eq_of_figure_eq h.symm ρ' hs
    obtain rfl := (hc ρ₀).1 (hcol.trans hρ')
    exact ⟨t, ht, he⟩
  have hann : ∀ ρ', D'.colouring.ribbon ρ' = c i → D'.graph.annular ρ' = true := fun ρ' hρ' => by
    by_contra hna
    have hna : D'.graph.annular ρ' = false := Bool.eq_false_iff.2 hna
    obtain ⟨k, top, hleg⟩ : ∃ k top, (ρ', false) ∈ D'.graph.legs k top := by
      by_contra hno
      push Not at hno
      obtain ⟨top, a, ha, -⟩ := D'.free_end _ ⟨hna, hno⟩
      cases top <;> simp [Boundary.empty] at ha
    obtain ⟨xs, -, hxs, hall⟩ := D'.legs_attached k top
    obtain ⟨x, hx, hatt⟩ : ∃ x ∈ xs,
        IsLegAt (D'.strand ρ') (D'.framing ρ') (D'.plaque k) false top x := by
      clear hxs
      generalize D'.graph.legs k top = l at hleg hall
      induction hall with
      | nil => cases hleg
      | cons hh _ ih =>
        rcases List.mem_cons.1 hleg with e | e
        · subst e
          exact ⟨_, List.mem_cons_self, hh⟩
        · obtain ⟨x, hx, hx'⟩ := ih e
          exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
    have hq : (x, level top) ∈ unitSquare :=
      ⟨⟨(hxs x hx).1.le, (hxs x hx).2.le⟩, by cases top <;> simp [level]⟩
    obtain ⟨t, ht, he⟩ := hsub ρ' hρ' (level false) (by simp [level])
    have hpl : (unitSquare.domRestrict (D'.plaque k), Arrow.mk (D'.colouring.coupon k)) ∈
        D.figure.2 := h ▸ ⟨k, rfl⟩
    obtain ⟨k₀, hk₀⟩ := hpl
    have hp : D.plaque k₀ (x, level top) = D'.plaque k (x, level top) :=
      congrFun (congrArg Prod.fst hk₀) ⟨_, hq⟩
    obtain ⟨e, top', hl, -⟩ := D.strand_plaque ρ k₀ t _ ht hq
      (he.trans (hatt.1.trans hp.symm))
    exact D.graph.annular_not_leg _ _ _ _ hρ hl
  -- one ribbon covers it
  refine ⟨ρ₁, hann ρ₁ hcol₁, fun ρ' => ⟨fun hρ' => ?_, fun e => e ▸ hcol₁⟩⟩
  by_contra hne
  let S : Fin D'.graph.ribbons → Set (ℝ × ℝ × ℝ) := fun k => D'.strand k '' Icc 0 1
  let A := S ρ₁
  let B := ⋃ k ∈ {k | D'.colouring.ribbon k = c i ∧ k ≠ ρ₁}, S k
  have hSc : ∀ k, IsClosed (S k) := fun k =>
    (isCompact_Icc.image (D'.strand_contDiff k).continuous).isClosed
  have hconn : _root_.IsPreconnected (D.strand ρ '' Icc 0 1) :=
    isPreconnected_Icc.image _ (D.strand_contDiff ρ).continuous.continuousOn
  have hcover : D.strand ρ '' Icc 0 1 ⊆ A ∪ B := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, s, hs, hk, he⟩ := exists_strand_eq_of_figure_eq h ρ ht
    rw [(hc ρ).2 rfl] at hk
    by_cases hk₁ : k = ρ₁
    · exact Or.inl ⟨s, hs, hk₁ ▸ he⟩
    · exact Or.inr (mem_biUnion (show k ∈ {k | D'.colouring.ribbon k = c i ∧ k ≠ ρ₁} from
        ⟨hk, hk₁⟩) ⟨s, hs, he⟩)
  obtain ⟨p, -, hpA, hpB⟩ := isPreconnected_closed_iff.1 hconn A B (hSc ρ₁)
    (Set.toFinite _ |>.isClosed_biUnion fun k _ => hSc k) hcover
    ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, ⟨s₁, hs₁, he₁⟩⟩
    (by
      obtain ⟨t, ht, he⟩ := hsub ρ' hρ' 0 (left_mem_Icc.2 zero_le_one)
      exact ⟨_, ⟨t, ht, rfl⟩, mem_biUnion (show ρ' ∈ {k | D'.colouring.ribbon k = c i ∧ k ≠ ρ₁}
        from ⟨hρ', hne⟩) ⟨0, left_mem_Icc.2 zero_le_one, he.symm⟩⟩)
  obtain ⟨s, hs, rfl⟩ := hpA
  simp only [B, mem_iUnion] at hpB
  obtain ⟨k, ⟨-, hk⟩, t, ht, e⟩ := hpB
  exact hk (D'.strand_injective _ _ _ _ ht hs e).1

/-- A smooth deformation keeps the coloured graph, so the marks. -/
theorem hasMarks_iff_of_isDeformationStep (h : D.IsDeformationStep D') :
    HasMarks D c ↔ HasMarks D' c := by
  obtain ⟨γ, ν, κ, -, -, -, -, -, h1⟩ := h
  let P : (Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) → Prop :=
    fun x => ∀ i, ∃ ρ, x.1.annular ρ = true ∧ ∀ ρ', x.2.1.ribbon ρ' = c i ↔ ρ' = ρ
  show P D.data ↔ P D'.data
  rw [h1]
  rfl

/-- Marks are kept by deformations. -/
theorem hasMarks_iff_of_isDeformableTo (h : D.IsDeformableTo D') :
    HasMarks D c ↔ HasMarks D' c := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · exact ⟨fun hm => hm.of_figure_eq h, fun hm => hm.of_figure_eq h.symm⟩
    · exact hasMarks_iff_of_isDeformationStep h
  | refl E => rfl
  | symm E E' _ ih => exact ih.symm
  | trans E E' E'' _ _ ih ih' => exact ih.trans ih'

/-- Marks number annuli. -/
theorem HasMarks.exists_numbering (hD : HasMarks D c) (hc : Function.Injective c) :
    ∃ κ : Fin n → Fin D.graph.ribbons, Function.Injective κ ∧
      ∀ i, D.graph.annular (κ i) = true ∧ D.colouring.ribbon (κ i) = c i ∧
        ∀ ρ, D.colouring.ribbon ρ = c i → ρ = κ i := by
  choose κ hκ hκc using hD
  exact ⟨κ, fun i j e => hc (((hκc i (κ i)).2 rfl).symm.trans ((hκc j (κ i)).2 e)),
    fun i => ⟨hκ i, (hκc i _).2 rfl, fun ρ => (hκc i ρ).1⟩⟩

end Export

end

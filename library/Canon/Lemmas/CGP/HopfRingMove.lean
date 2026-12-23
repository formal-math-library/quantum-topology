/-
Deformations of an open Hopf link relative to the ends of its strand.
-/
import Canon.Lemmas.CGP.HopfRingElements

/-!
# Deformations of an open Hopf link

A move of an open Hopf link keeps the strand a graph over the height, straight near the two faces,
and moves the ring by a family of maps of space with a family of fields framing it.  The moves
lead from the open Hopf link to a straight strand with a small horizontal circle around it.

## Main definitions

* `RibbonDiagramB.HopfRing.IsMove`: a move, from the coloured points of one ring to another.
* `RibbonDiagramB.HopfRing.IsRingElem`, `RibbonDiagramB.HopfRing.IsCircleElem`: the points,
  directions and framings of the ring of the open Hopf link and of a small horizontal circle.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-- A move of an open Hopf link: `P t` is the strand at the time `t`, a graph over the height
which rests in the centre at the two faces, `g t` moves the ring and `f t` frames it.  The ring
elements (point, direction, framing) in `R` become ring elements in `R'`. -/
structure IsMove (P : ℝ → ℝ → ℝ × ℝ) (g f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (R R' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop) : Prop where
  contDiff_strand : ContDiff ℝ ∞ fun z : ℝ × ℝ => P z.1 z.2
  contDiff_ring : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => g z.1 z.2
  contDiff_field : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2
  strand_rest : ∀ t τ, τ ≤ 0 ∨ 1 ≤ τ → P t τ = (1 / 2, 1 / 2)
  strand_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ τ, P t τ ∈ openSquare
  ring_zero : ∀ p, g 0 p = p
  field_zero : ∀ p v n, R p v n → ∃ b > (0 : ℝ), ∃ e : ℝ, n = b • f 0 p + e • v
  ring_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p v n, R p v n → g t p ∈ openCube
  ring_injective : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p v n p' v' n', R p v n → R p' v' n' →
    g t p = g t p' → p = p'
  ring_off_strand : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p v n, R p v n →
    P t (g t p).2.2 ≠ ((g t p).1, (g t p).2.1)
  independent : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p v n, R p v n →
    LinearIndependent ℝ ![fderiv ℝ (g t) p v, f t p]
  arrive : ∀ p v n, R p v n → R' (g 1 p) (fderiv ℝ (g 1) p v) (f 1 p)

/-- The element (point, direction, framing) lies on the ring of the open Hopf link of sign
`ε`. -/
def IsRingElem (ε : ℝ) (p v n : ℝ × ℝ × ℝ) : Prop :=
  IsColumnElem (upX ε) upY upFraming 1 (3 / 4) (251 / 256) () (p, v, n, ()) ∨
    IsColumnElem downX downY (fun _ => (1, 0)) (-1) (3 / 4) (251 / 256) () (p, v, n, ()) ∨
    IsArcElem lowArc () (p, v, n, ()) ∨ IsArcElem highArc () (p, v, n, ())

/-- The element (point, direction, framing) lies on the horizontal circle of radius `r` around
the centre of the square at the height `29 / 32`, turning as the sign `ε` says and framed by the
vertical. -/
def IsCircleElem (ε r : ℝ) (p v n : ℝ × ℝ × ℝ) : Prop :=
  ∃ θ : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    p = (1 / 2 + r * Real.cos θ, 1 / 2 + ε * r * Real.sin θ, 29 / 32) ∧
      v = a • (-Real.sin θ, ε * Real.cos θ, (0 : ℝ)) ∧
      n = b • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + e • v

/-! ### Rings -/

/-- The elements over the points and directions in `S`, framed by the field `F` up to a positive
factor and a multiple of the direction. -/
def Framed (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop) (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (p v n : ℝ × ℝ × ℝ) : Prop :=
  S p v ∧ ∃ b > (0 : ℝ), ∃ e : ℝ, n = b • F p + e • v

theorem framed_self {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {p v n : ℝ × ℝ × ℝ} (h : S p v) (hn : n = F p) : Framed S F p v n :=
  ⟨h, 1, one_pos, 0, by simp [hn]⟩

/-- The point `p` lies on the ring made of the graphs of `(X, Y)`, upwards, and `(X', Y')`,
downwards, of the lower arc and of the upper arc `P`; `v` is its direction there. -/
def IsRingPoint (X Y X' Y' : ℝ → ℝ) (P : ℝ → ℝ × ℝ × ℝ) (p v : ℝ × ℝ × ℝ) : Prop :=
  (∃ τ ∈ Icc (3 / 4 : ℝ) (251 / 256), ∃ a > (0 : ℝ),
      p = (X τ, Y τ, τ) ∧ v = a • (deriv X τ, deriv Y τ, (1 : ℝ))) ∨
    (∃ τ ∈ Icc (3 / 4 : ℝ) (251 / 256), ∃ a > (0 : ℝ),
      p = (X' τ, Y' τ, τ) ∧ v = (-a) • (deriv X' τ, deriv Y' τ, (1 : ℝ))) ∨
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), p = lowArc s ∧ v = (-a) • deriv lowArc s) ∨
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), p = P s ∧ v = (-a) • deriv P s

theorem deriv_graph {X Y : ℝ → ℝ} (hX : Differentiable ℝ X) (hY : Differentiable ℝ Y) (τ : ℝ) :
    deriv (fun τ => (X τ, Y τ, τ)) τ = (deriv X τ, deriv Y τ, 1) :=
  ((hX τ).hasDerivAt.prodMk ((hY τ).hasDerivAt.prodMk (hasDerivAt_id τ))).deriv

/-- A map that carries one curve to another on an interval carries the velocities. -/
theorem fderiv_of_eqOn {γ δ : ℝ → ℝ × ℝ × ℝ} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ}
    (hlt : lo < hi) (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) (hg : Differentiable ℝ g)
    (h : ∀ u ∈ Icc lo hi, g (γ u) = δ u) {u : ℝ} (hu : u ∈ Icc lo hi) :
    fderiv ℝ g (γ u) (deriv γ u) = deriv δ u := by
  rw [← fderiv_comp_deriv u (hg _) (hγ u)]
  exact deriv_eq_of_eqOn_Icc hlt ((hg _).comp u (hγ u)) (hδ u) h hu

/-- A map of space that carries the four pieces of a ring to those of another carries points and
directions. -/
theorem IsRingPoint.map {X Y X' Y' X₁ Y₁ X₁' Y₁' : ℝ → ℝ} {P P₁ : ℝ → ℝ × ℝ × ℝ}
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : Differentiable ℝ g) (hX : Differentiable ℝ X)
    (hY : Differentiable ℝ Y) (hX' : Differentiable ℝ X') (hY' : Differentiable ℝ Y')
    (hX₁ : Differentiable ℝ X₁) (hY₁ : Differentiable ℝ Y₁) (hX₁' : Differentiable ℝ X₁')
    (hY₁' : Differentiable ℝ Y₁') (hP : Differentiable ℝ P) (hP₁ : Differentiable ℝ P₁)
    (hlow : Differentiable ℝ lowArc)
    (hup : ∀ τ ∈ Icc (3 / 4 : ℝ) (251 / 256), g (X τ, Y τ, τ) = (X₁ τ, Y₁ τ, τ))
    (hdown : ∀ τ ∈ Icc (3 / 4 : ℝ) (251 / 256), g (X' τ, Y' τ, τ) = (X₁' τ, Y₁' τ, τ))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, g (lowArc s) = lowArc s)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, g (P s) = P₁ s)
    {p v : ℝ × ℝ × ℝ} (h : IsRingPoint X Y X' Y' P p v) :
    IsRingPoint X₁ Y₁ X₁' Y₁' P₁ (g p) (fderiv ℝ g p v) := by
  have hgr : ∀ {A B : ℝ → ℝ}, Differentiable ℝ A → Differentiable ℝ B →
      Differentiable ℝ fun τ => (A τ, B τ, τ) := fun hA hB =>
    hA.prodMk (hB.prodMk differentiable_id)
  rcases h with ⟨τ, hτ, a, ha, rfl, rfl⟩ | ⟨τ, hτ, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩ |
    ⟨s, hs, a, ha, rfl, rfl⟩
  · refine Or.inl ⟨τ, hτ, a, ha, hup τ hτ, ?_⟩
    rw [map_smul, ← deriv_graph hX hY, ← deriv_graph hX₁ hY₁]
    exact congrArg _ (fderiv_of_eqOn (by norm_num) (hgr hX hY) (hgr hX₁ hY₁) hg hup hτ)
  · refine Or.inr (Or.inl ⟨τ, hτ, a, ha, hdown τ hτ, ?_⟩)
    rw [map_smul, ← deriv_graph hX' hY', ← deriv_graph hX₁' hY₁']
    exact congrArg _ (fderiv_of_eqOn (by norm_num) (hgr hX' hY') (hgr hX₁' hY₁') hg hdown hτ)
  · refine Or.inr (Or.inr (Or.inl ⟨s, hs, a, ha, hl s hs, ?_⟩))
    rw [map_smul]
    exact congrArg _ (fderiv_of_eqOn zero_lt_one hlow hlow hg hl hs)
  · refine Or.inr (Or.inr (Or.inr ⟨s, hs, a, ha, hh s hs, ?_⟩))
    rw [map_smul]
    exact congrArg _ (fderiv_of_eqOn (by norm_num) hP hP₁ hg hh hs)

/-- The ring of the open Hopf link, as a framed ring. -/
theorem IsRingElem.framed {ε : ℝ} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hup : ∀ τ ∈ Icc (3 / 4 : ℝ) (251 / 256),
      F (upX ε τ, upY τ, τ) = ((upFraming τ).1, (upFraming τ).2, 0))
    (hdown : ∀ τ ∈ Icc (3 / 4 : ℝ) (251 / 256), F (downX τ, downY τ, τ) = (1, 0, 0))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, F (lowArc s) = (1, 0, 0))
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, F (highArc s) = (1, 0, 0))
    {p v n : ℝ × ℝ × ℝ} (h : IsRingElem ε p v n) :
    Framed (IsRingPoint (upX ε) upY downX downY highArc) F p v n := by
  rcases h with ⟨τ, hτ, a, ha, b, hb, e, h⟩ | ⟨τ, hτ, a, ha, b, hb, e, h⟩ |
    ⟨s, hs, a, ha, b, hb, e, h⟩ | ⟨s, hs, a, ha, b, hb, e, h⟩ <;>
    simp only [Prod.mk.injEq, and_true] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · exact ⟨Or.inl ⟨τ, hτ, a, ha, rfl, by rw [mul_one]⟩, b, hb, e / a, by
      rw [hup τ hτ, mul_one, smul_smul, div_mul_cancel₀ _ ha.ne']⟩
  · exact ⟨Or.inr (Or.inl ⟨τ, hτ, a, ha, rfl, by rw [mul_neg_one]⟩), b, hb, -(e / a), by
      rw [hdown τ hτ, mul_neg_one, smul_smul, neg_mul_neg, div_mul_cancel₀ _ ha.ne']⟩
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨s, hs, a, ha, rfl, rfl⟩)), b, hb, -(e / a), by
      rw [hl s hs, smul_smul, neg_mul_neg, div_mul_cancel₀ _ ha.ne']⟩
  · exact ⟨Or.inr (Or.inr (Or.inr ⟨s, hs, a, ha, rfl, rfl⟩)), b, hb, -(e / a), by
      rw [hh s hs, smul_smul, neg_mul_neg, div_mul_cancel₀ _ ha.ne']⟩

end RibbonDiagramB.HopfRing

end

/-
The evaluation of Murakami, Ohtsuki and Yamada is determined by its relations.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsDigon
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchEvaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebZero
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamSubdivision

/-!
# The relations determine the evaluation of plane webs

The evaluation of Murakami, Ohtsuki and Yamada is the only value of plane webs in the Laurent
polynomials that is invariant under isotopies and cycle moves, is `1` on the empty web and obeys
the associativity relation, the digon relation and the square relation. The library defines it by
a state sum instead. Here the state sum obeys all these rules
(`Checks.MOYUniqueness.isRelationValue_moyEvaluation`), and every value that obeys them is the
state sum (`Checks.MOYUniqueness.IsRelationValue.eq_moyEvaluation`), in particular on all
resolutions of link diagrams.

The relations are stated for webs drawn along the edges of a wall of bricks, given by the heights
of its bricks; every web that is swept by a height function has such a drawing.
-/

open LaurentPolynomial

namespace Checks.MOYUniqueness

open GlFoam GlFoam.Brick

/-- The rules that characterise the evaluation of plane webs for `gl_N`, for a function `f` from
webs to Laurent polynomials. -/
structure IsRelationValue (N : ℕ) (f : PlaneWeb → LaurentPolynomial ℤ) : Prop where
  /-- Isotopies: points may be inserted on edges. -/
  subdivision : ∀ {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges},
    IsSubdivision Γ Γ' parent → f Γ = f Γ'
  /-- Isotopies: the points may be moved as long as the order of their levels, and the order on
  every level, stays the same. -/
  move : ∀ {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {g : ℝ × ℝ → ℝ × ℝ} {ε : ℝ},
    IsLevelMove Γ Γ' σ g ε → f Γ = f Γ'
  /-- The empty web has the value `1`. -/
  empty : f PlaneWeb.empty = 1
  /-- The cycle move around a brick: the thicknesses `a` on one side of it become `N - a`, with
  the opposite direction. -/
  cycle : ∀ H p, IsBounded N H → IsLow H p → f (web (H + Finsupp.single p (N : ℤ))) = f (web H)
  /-- The associativity relation. -/
  associativity : ∀ H i j, IsBounded N H → CanSlide H i j → f (web (slid H i j)) = f (web H)
  /-- The digon relation: a digon with sides of thicknesses `m` and `1` costs `[m + 1]`. -/
  digon : ∀ H i j δ m, IsBounded N H → CanMerge H i j δ m →
    f (web H) = f (web (merged H i j)) * ∑ t ∈ Finset.range (m + 1), T (δ * (2 * (t : ℤ) - m))
  /-- The square relation for rungs of thickness `1`: the two squares differ by the quantum
  integer of the difference of the strands. -/
  square : ∀ H p, IsBounded N H → IsSwitchWindow N H p → H (lowerRight p) < H p →
    H (lowerLeft p) - H p < N → ∀ n m : ℕ,
    (n : ℤ) - m = (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) → n = 0 ∨ m = 0 →
    f (web (H + Finsupp.single p 1)) + switchWeight m * f (web H) =
      f (web (H + Finsupp.single p (-1))) + switchWeight n * f (web H)
  /-- The square relation where one of the two squares is absent. -/
  square_edge : ∀ H p, IsBounded N H → IsSwitchWindow N H p →
    ¬ (H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N) → ∀ n : ℕ,
    (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) →
    f (web (H + Finsupp.single p 1)) = switchWeight n * f (web H)

/-- Inserting points on edges keeps the state sum. -/
theorem moyEvaluation_subdivision {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
    (h : IsSubdivision Γ Γ' parent) (N : ℕ) : Γ.moyEvaluation N = Γ'.moyEvaluation N := by
  classical
  refine Finset.sum_bij' (fun γ _ => γ ∘ parent) (fun γ' _ => h.pushforward γ')
    (fun γ hγ => ?_) (fun γ' hγ' => ?_) (fun γ _ => h.pushforward_pullback γ)
    (fun γ' hγ' => ?_) fun γ _ => by rw [h.colouringDegree_pullback]
  · simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact h.isColouring_comp hγ
  · simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
    exact h.isColouring_pushforward hγ'
  · simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hγ'
    exact h.pullback_pushforward hγ'

/-- Moving points without changing the order of the levels keeps the state sum. -/
theorem moyEvaluation_move {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges}
    {g : ℝ × ℝ → ℝ × ℝ} {ε : ℝ} (h : IsLevelMove Γ Γ' σ g ε) (N : ℕ) :
    Γ.moyEvaluation N = Γ'.moyEvaluation N := by
  classical
  refine (Finset.sum_bij' (fun γ' _ e => γ' (σ e)) (fun γ _ => γ ∘ σ.symm)
    (fun γ' hγ' => ?_) (fun γ hγ => ?_) (fun γ' _ => funext fun e => by simp)
    (fun γ _ => funext fun e => by simp) fun γ' hγ' => ?_).symm
  · simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
    exact (h.isColouring_iff γ').1 hγ'
  · simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact (h.isColouring_iff _).2 (by simpa using hγ)
  · simp only [PlaneWeb.colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hγ'
    rw [h.colouringDegree_eq hγ']

/-- **The state sum obeys the rules.** -/
theorem isRelationValue_moyEvaluation (N : ℕ) :
    IsRelationValue N fun Γ => Γ.moyEvaluation N where
  subdivision h := moyEvaluation_subdivision h N
  move h := moyEvaluation_move h N
  empty := moyEvaluation_empty N
  cycle _ _ hb hp := moyEvaluation_web_lift hp hb
  associativity _ _ _ _ hc := moyEvaluation_slid hc
  digon _ _ _ _ _ _ hc := moyEvaluation_merged hc
  square _ _ _ hw hl hk _ _ hn h0 := hw.moyEvaluation_switch hl hk hn h0
  square_edge _ _ _ hw hv _ hn := hw.moyEvaluation_switch_empty hv hn

/-- The quantum integer of a digon is not zero. -/
theorem digon_ne_zero {δ : ℤ} (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), (T (δ * (2 * (t : ℤ) - m)) : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (eval₂ (RingHom.id ℤ) 1) h
  simp at h1
  omega

/-- The property of heights that a value of their webs is the state sum passes through all moves
of brick webs. -/
theorem IsRelationValue.brickMoves {N : ℕ} {f : PlaneWeb → LaurentPolynomial ℤ}
    (h : IsRelationValue N f) :
    ColumnWord.BrickMoves N fun H => f (web H) = (web H).moyEvaluation N where
  zero := by rw [web_zero, h.empty, moyEvaluation_empty]
  lift H p hb hp := by rw [h.cycle H p hb hp, moyEvaluation_web_lift hp hb]
  slide H i j hb hc := by rw [h.associativity H i j hb hc, moyEvaluation_slid hc]
  merge H i j δ m hb hc hQ := by
    rw [h.digon H i j δ m hb hc, moyEvaluation_merged hc] at hQ
    exact mul_right_cancel₀ (digon_ne_zero m) hQ
  switch H p hb hw hl hQ := by
    by_cases hv : H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N
    · set d := (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) with hd
      have hn : ((d.toNat : ℕ) : ℤ) - ((-d).toNat : ℕ) = d := by omega
      have h0 : d.toNat = 0 ∨ (-d).toNat = 0 := by omega
      have e1 := h.square H p hb hw hv.1 hv.2 _ _ hn h0
      have e2 := hw.moyEvaluation_switch hv.1 hv.2 hn h0
      rw [hl hv.1 hv.2, hQ, ← e2] at e1
      exact add_right_cancel e1
    · have hp := hw.pos
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) =
          (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) :=
        Int.eq_ofNat_of_zero_le (by have := hw.nonneg; have := hw.lt; omega) |>.imp
          fun _ h => h.symm
      rw [h.square_edge H p hb hw hv n hn, hw.moyEvaluation_switch_empty hv hn, hQ]

/-- **The relations determine the evaluation.** A value of plane webs that obeys the rules is the
state sum on every web with thicknesses up to `N` that is swept by a height function. -/
theorem IsRelationValue.eq_moyEvaluation {N : ℕ} {f : PlaneWeb → LaurentPolynomial ℤ}
    (h : IsRelationValue N f) {Γ : PlaneWeb} (hgl : Γ.IsGl N) {ε : ℝ} (hε : 0 < ε)
    (hs : Γ.IsSweep ε) : f Γ = Γ.moyEvaluation N := by
  obtain ⟨es, hes⟩ := hs.exists_hasSweep
  refine h.brickMoves.of_hasSweep (P := fun Γ => f Γ = Γ.moyEvaluation N) ⟨fun hd => ?_, ?_⟩
    hε hes hgl
  · rw [h.subdivision hd, moyEvaluation_subdivision hd N]
  · intro Γ Γ' σ g δ ht hh hth hne hcons hord
    have hm : IsLevelMove Γ Γ' σ g δ := ⟨ht, hh, hth, hne, hcons, hord⟩
    rw [h.move hm, moyEvaluation_move hm N]

/-- A value of plane webs that obeys the rules is the state sum on all webs that resolve a link
diagram, when their thicknesses are at most `N`. -/
theorem IsRelationValue.eq_moyEvaluation_resolution {N : ℕ}
    {f : PlaneWeb → LaurentPolynomial ℤ} (h : IsRelationValue N f) (D : DrawnDiagram)
    (r : D.State) (hgl : (D.resolution r).IsGl N) :
    f (D.resolution r) = (D.resolution r).moyEvaluation N := by
  obtain ⟨ε, hε, hs⟩ := D.exists_isSweep_resolution r
  exact h.eq_moyEvaluation hgl hε hs

end Checks.MOYUniqueness

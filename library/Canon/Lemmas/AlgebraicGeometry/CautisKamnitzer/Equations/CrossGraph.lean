/-
The crossing correspondence inside products of stack charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapUniversal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CrossSwap

/-!
# The crossing correspondence inside products of stack charts

In two copies of the chart of a word `w` the crossing at `a` is cut out by `y k = x k` for `k ≠ a`
and `(y a - x a) r = 0`, `r` being the equation of the cap at `a`.  Between the charts of `w` and of
`w` with different letters at `a`, `a + 1` exchanged it is cut out by `y k = x k` off these places,
`y (a+1) = P` for one polynomial `P` in the `x`, and `(1 - x a y a) r = 0`.

## Main results

* `CautisKamnitzer.crossRel_map_iff_crossGraph`: two copies of a chart.
* `CautisKamnitzer.exists_crossGraph_swap`: exchanged charts.
-/

noncomputable section

namespace CautisKamnitzer

open MvPolynomial Submodule

variable {N n a : ℕ} {w w' : ℕ → Fin 2}

/-- **The equations of a crossing in two copies of a stack chart.** -/
theorem crossRel_map_iff_crossGraph (w : ℕ → Fin 2) (hn : n ≤ N) (ha : a + 2 ≤ n)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (hL : IsStackUniversal w hn L)
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i))
    {M : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin n) ℂ)}
    (hM : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M)
    (A : Type) [CommRing A] [Algebra ℂ A] (φ ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) :
    Chain.CrossRel a (L.map φ.toRingHom) (L.map ψ.toRingHom) ↔
      (∀ k : Fin n, (k : ℕ) ≠ a → ψ (X k) = φ (X k)) ∧
        (ψ (X ⟨a, by omega⟩) - φ (X ⟨a, by omega⟩)) *
          φ (capEquation w (show a < N by omega) M (X ⟨a + 1, by omega⟩)) = 0 := by
  have hr := capEquation_map φ.toRingHom w (show a < N by omega) M (X ⟨a + 1, by omega⟩)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr
  rw [← hr]
  have hframe := hL.1.map φ.toRingHom
  have heq := Chain.exists_crossRel_iff (hn := hn) hframe ha (hM.coordMap φ.toRingHom)
    ((hX ⟨a, by omega⟩).map φ.toRingHom) ((hX ⟨a + 1, by omega⟩).map φ.toRingHom)
    (ψ (X ⟨a, by omega⟩))
  constructor
  · intro h
    exact ⟨fun k hk => ((hX k).map ψ.toRingHom).unique
      (h.isStepCoord (hL.1.map ψ.toRingHom) ha k.2 hk ((hX k).map φ.toRingHom)),
      heq.1 ⟨_, h, (hX ⟨a, by omega⟩).map ψ.toRingHom⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨L', h, hu⟩ := heq.2 h2
    have hL' : L'.IsFramedBy (stackFrame w hn) :=
      h.isFramedBy hframe (by omega) (Chain.isFramed_succ_of_isStepCoord hu)
    rwa [show L.map ψ.toRingHom = L' from Chain.eq_of_forall_isStepCoord hn (w := w)
      (fun k => (hX k).map ψ.toRingHom) fun k => by
        rcases eq_or_ne (k : ℕ) a with hk | hk
        · have ha' : a < n := by omega
          obtain rfl : k = ⟨a, ha'⟩ := Fin.ext hk
          exact hu
        · show IsStepCoord w _ L' (ψ (X k))
          rw [h1 k hk]
          exact h.isStepCoord hL' ha k.2 hk ((hX k).map φ.toRingHom)]

/-- **The equations of a crossing between exchanged stack charts.** -/
theorem exists_crossGraph_swap (hw : IsLetterSwap a w w') (hn : n ≤ N) (ha : a + 2 ≤ n)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (hL : IsStackUniversal w hn L)
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i))
    {L₁ : Chain (MvPolynomial (Fin n) ℂ) N n} (hL₁ : IsStackUniversal w' hn L₁)
    (hY : ∀ i : Fin n, IsStepCoord w' (i.2.trans_le hn) L₁ (X i))
    {M : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin n) ℂ)}
    (hM : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
        Chain.CrossRel a (L.map φ.toRingHom) (L₁.map ψ.toRingHom) ↔
          (∀ k : Fin n, (k : ℕ) ≠ a → (k : ℕ) ≠ a + 1 → ψ (X k) = φ (X k)) ∧
            ψ (X ⟨a + 1, by omega⟩) = φ P ∧
            (1 - φ (X ⟨a, by omega⟩) * ψ (X ⟨a, by omega⟩)) *
              φ (capEquation w (show a < N by omega) M (X ⟨a + 1, by omega⟩)) = 0 := by
  obtain ⟨M₂, hM₂⟩ := hL.1.isFramed_member ha
  refine ⟨M₂ (top (isStack_stack w' (show a + 1 < N by omega)) (1 - w' (a + 1)))
    ⟨a, by omega⟩, fun A _ _ φ ψ => ?_⟩
  have hr := capEquation_map φ.toRingHom w (show a < N by omega) M (X ⟨a + 1, by omega⟩)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr
  rw [← hr]
  have hframe := hL.1.map φ.toRingHom
  have heq := Chain.exists_crossRel_swap_iff (hn := hn) hw hframe ha (hM.coordMap φ.toRingHom)
    ((hX ⟨a, by omega⟩).map φ.toRingHom) ((hX ⟨a + 1, by omega⟩).map φ.toRingHom)
    (ψ (X ⟨a, by omega⟩))
  constructor
  · intro h
    have hψ := hL₁.1.map ψ.toRingHom
    refine ⟨fun k hk hk' => ((hY k).map ψ.toRingHom).unique
      (h.isStepCoord_swap hw hψ k.2 hk hk' ((hX k).map φ.toRingHom)), ?_,
      heq.1 ⟨_, h, (hY ⟨a, by omega⟩).map ψ.toRingHom⟩⟩
    have hP := h.isStepCoord_swap_succ hw hψ ha (hM₂.coordMap φ.toRingHom)
    exact ((hY ⟨a + 1, by omega⟩).map ψ.toRingHom).unique hP
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨L', h, hu⟩ := heq.2 h3
    have hL' : L'.IsFramedBy (stackFrame w' hn) := h.isFramedBy_swap hw hframe (by omega) hu
    rwa [show L₁.map ψ.toRingHom = L' from Chain.eq_of_forall_isStepCoord hn (w := w')
      (fun k => (hY k).map ψ.toRingHom) fun k => by
        show IsStepCoord w' _ L' (ψ (X k))
        rcases eq_or_ne (k : ℕ) a with hk | hk
        · have ha' : a < n := by omega
          obtain rfl : k = ⟨a, ha'⟩ := Fin.ext hk
          exact hu
        rcases eq_or_ne (k : ℕ) (a + 1) with hk1 | hk1
        · have ha' : a + 1 < n := by omega
          obtain rfl : k = ⟨a + 1, ha'⟩ := Fin.ext hk1
          rw [h2]
          have hP := h.isStepCoord_swap_succ hw hL' ha (hM₂.coordMap φ.toRingHom)
          exact hP
        · rw [h1 k hk hk1]
          exact h.isStepCoord_swap hw hL' k.2 hk hk1 ((hX k).map φ.toRingHom)]

end CautisKamnitzer

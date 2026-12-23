/-
The value of a Kirby colour on a link with diagonal linking as a quotient of box sums.
-/
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.WRT.OhtsukiCongruence.BoxQuotient
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveValue

/-!
# Normalised values of links with diagonal linking

Let the coefficient of a colour times the coloured number of a link be a function of the colours
whose sums over the colours of the support are, up to a constant for each component, sums over a
box. Then the normalised value of a link with diagonal linking, times the power of the Legendre
symbol, is the quotient of the box sums of the link and of the curls of the signs of its framings.

## Main results

* `Canon.SpatialFramedLink.sigmaPos_sigmaNeg_of_diagonal`
* `Canon.SpatialFramedLink.IsKirbyColourValue.jacobiSym_pow_mul_eq_boxSum_div`
-/

noncomputable section

open Finset CyclotomicAdic OhtsukiGauss

namespace Canon.SpatialFramedLink

/-- The indices of inertia of a link with diagonal linking are those of the diagonal matrix. -/
theorem sigmaPos_sigmaNeg_of_diagonal {F : SpatialFramedLink} {g : Fin F.numComponents → ℤ}
    (hg : F.linkingMatrix = Matrix.diagonal g) :
    F.sigmaPos = (Matrix.diagonal fun i => (g i : ℝ)).posInertia ∧
      F.sigmaNeg = (Matrix.diagonal fun i => (g i : ℝ)).negInertia := by
  have hm : F.linkingMatrix.map (Int.cast : ℤ → ℝ) = Matrix.diagonal fun i => (g i : ℝ) := by
    rw [hg, Matrix.diagonal_map (by simp)]
  obtain ⟨hp, hn⟩ := (Matrix.diagonal fun i => (g i : ℝ)).posInertia_eq_sigPos_toQuadraticForm
    (Matrix.isSymm_diagonal _)
  rw [sigmaPos, sigmaNeg, IntegralForm.realForm, hm, hp, hn]
  exact ⟨rfl, rfl⟩

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {s : ℂˣ}
  {Ω : CartanDatum.Colour I ℂ} {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

/-- **The normalised value of a link with diagonal linking is a quotient of box sums.**  For the
link `G` gives the products of the coefficients and the values of the colours, for the curl of
each framing sign `G' i` does, and `c` times a sum over the colours is a sum over the box.  The
functions under the box sums are `G`, `G' i` divided by the characters of the quadratic forms
`g i T j (a² + a)`. -/
theorem IsKirbyColourValue.jacobiSym_pow_mul_eq_boxSum_div (hζ : IsPrimitiveRoot ζ p)
    (hp2 : p ≠ 2) {F : SpatialFramedLink} {g : Fin F.numComponents → ℤ}
    (hgd : F.linkingMatrix = Matrix.diagonal g) (hg : ∀ i, (g i : ZMod p) ≠ 0) {T : I → ℤ}
    (hT : ∀ j, (T j : ZMod p) ≠ 0) {v : ℂ} (hv : F.IsKirbyColourValue D s Ω v)
    {pt : (I → ℤ) → I → ℤ} {shift : (I → ℕ) → I → ℤ} {c : ℂ} (hc : c ≠ 0)
    {G : (Fin F.numComponents → I → ℤ) → ℂ} {G' : ℤˣ → (Unit → I → ℤ) → ℂ}
    (hG : ∀ h ∈ Fintype.piFinset fun _ : Fin F.numComponents => Ω.support, ∀ x : ℂ,
      D.IsLinkColourValue s F (fun j => Finsupp.single (h j) 1) x →
        (∏ j, Ω (h j)) * x = G fun j => shift (h j))
    (hbox : c ^ Fintype.card (Fin F.numComponents) *
        ∑ h ∈ Fintype.piFinset fun _ : Fin F.numComponents => Ω.support, G (fun j => shift (h j)) =
      ∑ a : Fin F.numComponents → I → Fin p, G fun i => pt fun j => ((a i j : ℕ) : ℤ))
    (hG' : ∀ (ε : ℤˣ), ∀ h ∈ Fintype.piFinset fun _ : Unit => Ω.support, ∀ x : ℂ,
      LusztigSpecialisation.IsColouredInvariant D (D.quantumParameter s) (D.rMatrixRoot s)
          (fun j => LusztigSpecialisation.WeylModule D (D.quantumParameter s) (h j))
          (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ()) x →
        (∏ j, Ω (h j)) * x = G' ε fun j => shift (h j))
    (hbox' : ∀ ε : ℤˣ, c * ∑ h ∈ Fintype.piFinset fun _ : Unit => Ω.support,
        G' ε (fun j => shift (h j)) =
      ∑ a : Unit → I → Fin p, G' ε fun i => pt fun j => ((a i j : ℕ) : ℤ)) :
    (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ Fintype.card I * v =
      boxSum hζ (fun x : Fin F.numComponents × I => g x.1 * T x.2) (fun x => g x.1 * T x.2)
          (fun a => character hζ
              ((-∑ x, (g x.1 * T x.2 * a x ^ 2 + g x.1 * T x.2 * a x) : ℤ) : ZMod p) *
            G fun i => pt fun j => a (i, j)) /
        ∏ i, boxSum hζ (fun x : Unit × I => (g i).sign * T x.2) (fun x => (g i).sign * T x.2)
          (fun a => character hζ
              ((-∑ x, ((g i).sign * T x.2 * a x ^ 2 + (g i).sign * T x.2 * a x) : ℤ) : ZMod p) *
            G' (if 0 < g i then 1 else -1) fun u => pt fun j => a (u, j)) := by
  classical
  obtain ⟨S, U, hS, hU, rfl⟩ := hv
  have hg0 : ∀ i, g i ≠ 0 := fun i h => hg i (by rw [h, Int.cast_zero])
  have hden : U 1 ^ F.sigmaPos * U (-1) ^ F.sigmaNeg =
      ∏ i, U (if 0 < g i then 1 else -1) := by
    obtain ⟨hpos, hneg⟩ := sigmaPos_sigmaNeg_of_diagonal hgd
    rw [hpos, hneg, Matrix.pow_posInertia_mul_pow_negInertia_diagonal hg0]
    exact prod_congr rfl fun i _ => (apply_ite U _ _ _).symm
  rw [hden]
  refine jacobiSym_pow_mul_div_eq_boxSum_div_of_sum hζ hp2 hg hT (μ := fun _ => Unit) hc
    (G := fun a => G fun i => pt (a i))
    (G' := fun i a => G' (if 0 < g i then 1 else -1) fun u => pt (a u)) ?_ fun i => ?_
  · refine Eq.trans ?_ hbox
    obtain ⟨hD, n, β, f, hl, -, value, hvalue, rfl⟩ := hS
    congr 1
    refine sum_congr (Finset.ext fun _ => by simp) fun h hh => ?_
    obtain ⟨x, hx⟩ := CartanDatum.exists_isLinkColourValue hD s F fun j => Finsupp.single (h j) 1
    rw [← hG h hh x hx, (hx.isColouredInvariant_of_single hl).unique hD
      (hvalue h (by simpa [Fintype.mem_piFinset] using hh))]
  · refine Eq.trans ?_ (hbox' _)
    obtain ⟨-, value, hvalue, he⟩ := (hU (if 0 < g i then 1 else -1)).2
    rw [he]
    congr 1
    exact sum_congr (Finset.ext fun _ => by simp) fun h hh =>
      hG' _ h hh _ (hvalue h (by simpa [Fintype.mem_piFinset] using hh))

end Canon.SpatialFramedLink

end

/-
Products of two deformed diagrams as thickenings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLocus
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismClosed
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProductMap

/-!
# Products of two deformed diagrams as thickenings

The product of two varieties `Y` is closed in the product of their deformations: setting both
parameters to zero is onto on every open.  Modulo an ideal which contains the difference of the two
parameters the functions killed by it are the multiples of one of them, a function of weight `-d`
with square zero which restriction keeps.

## Main definitions and results

* `CautisKamnitzer.deformedProductImage`: the closed immersion, as an affine morphism.
* `CautisKamnitzer.exists_sub_epsLeft_mul_mem`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram LaurentCoaction
  LaurentPolynomial Algebra.TensorProduct

open scoped TensorProduct

namespace CautisKamnitzer

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] {N a b : ℕ}

/-- The parameter of the first factor has square zero. -/
theorem epsLeft_mul_self : epsLeft R R' * epsLeft R R' = 0 := by
  rw [epsLeft, Algebra.TensorProduct.tmul_mul_tmul, eps_mul_eps, TensorProduct.zero_tmul]

/-- What vanishes on the special fibre of an ideal with equal parameters is a multiple of the
parameter modulo it. -/
theorem exists_sub_epsLeft_mul_mem {J : Ideal (R[ε] ⊗[ℂ] R'[ε])}
    (hJ : epsLeft R R' - epsRight R R' ∈ J) {x : R[ε] ⊗[ℂ] R'[ε]}
    (hx : reduceBoth R R' x ∈ J.map (reduceBoth R R')) :
    ∃ y, x - epsLeft R R' * y ∈ J := by
  obtain ⟨x', hx', hxx⟩ :=
    (Ideal.mem_map_iff_of_surjective (reduceBoth R R') reduceBoth_surjective).1 hx
  have hker : x - x' ∈ RingHom.ker (reduceBoth R R') := by
    rw [RingHom.mem_ker, map_sub, hxx, sub_self]
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (ker_reduceBoth_le hker)
  refine ⟨u + v, ?_⟩
  rw [show x - epsLeft R R' * (u + v) = x' - v * (epsLeft R R' - epsRight R R') by
    linear_combination -huv]
  exact sub_mem hx' (Ideal.mul_mem_left _ v hJ)

variable (ha : a < N) (hb : b < N) (c : Fin a → ℂ) (c' : Fin b → ℂ) (d : ℤ) (w : Fin 2 → ℤ)

/-- **Setting both parameters to zero**, as an affine morphism of the product into the product of
the deformations. -/
def deformedProductImage :
    Comorphism ((chartDeformation ha c d w).prod (chartDeformation hb c' d w))
      ((chartDiagram ha.le d w).prod (chartDiagram hb.le d w)) :=
  Comorphism.ofMap (Map.prodMap (chartDeformationIncl ha c d w) (chartDeformationIncl hb c' d w))
    id monotone_id fun _ => le_rfl

/-- Its map of functions forgets the parameters. -/
theorem deformedProductImage_app (U : ChartSet a × ChartSet b)
    (x : (chartOverlap ha.le U.1)[ε] ⊗[ℂ] (chartOverlap hb.le U.2)[ε]) :
    (deformedProductImage ha hb c c' d w).app U x =
      reduceBoth (chartOverlap ha.le U.1) (chartOverlap hb.le U.2) x := by
  refine (congrArg
    ((Map.prodMap (chartDeformationIncl ha c d w) (chartDeformationIncl hb c' d w)).app U)
    (((chartDeformation ha c d w).prod (chartDeformation hb c' d w)).res_self U x)).trans ?_
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero (reduceBoth _ _)).symm
  | tmul r s =>
    exact Map.prodMap_app_tmul (chartDeformationIncl ha c d w) (chartDeformationIncl hb c' d w)
      U r s
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- It is onto on every open. -/
theorem surjective_deformedProductImage (U : ChartSet a × ChartSet b) :
    Function.Surjective ((deformedProductImage ha hb c c' d w).app U) := fun y => by
  obtain ⟨x, hx⟩ := reduceBoth_surjective (R := chartOverlap ha.le U.1)
    (R' := chartOverlap hb.le U.2) y
  exact ⟨x, (deformedProductImage_app ha hb c c' d w U x).trans hx⟩

/-- The parameter has weight `-d`. -/
theorem epsLeft_mem_piece (U : ChartSet a × ChartSet b) :
    epsLeft (chartOverlap ha.le U.1) (chartOverlap hb.le U.2) ∈
      ((chartDeformation ha c d w).prod (chartDeformation hb c' d w)).piece U (-d) := by
  refine (mem_piece (prodCoaction (chartDeformation ha c d w) (chartDeformation hb c' d w) U)).2 ?_
  refine (prodCoaction_tmul (eps_mem_piece ha c d w U.1)
    ((chartDeformation hb c' d w).one_mem_piece U.2)).trans ?_
  rw [add_zero]
  rfl

/-- Restriction keeps the parameter. -/
theorem res_epsLeft {U V : ChartSet a × ChartSet b} (h : U ≤ V) :
    Algebra.TensorProduct.map (deformedRes ha c h.1) (deformedRes hb c' h.2)
        (epsLeft (chartOverlap ha.le U.1) (chartOverlap hb.le U.2)) =
      epsLeft (chartOverlap ha.le V.1) (chartOverlap hb.le V.2) := by
  rw [epsLeft, Algebra.TensorProduct.map_tmul, deformedRes_eps, map_one]

/-- It vanishes on the product. -/
theorem deformedProductImage_epsLeft (U : ChartSet a × ChartSet b) :
    (deformedProductImage ha hb c c' d w).app U
      (epsLeft (chartOverlap ha.le U.1) (chartOverlap hb.le U.2)) = 0 :=
  (deformedProductImage_app ha hb c c' d w U _).trans
    ((congrArg (fun y => y ⊗ₜ[ℂ] fstHom ℂ (chartOverlap hb.le U.2) (chartOverlap hb.le U.2) 1)
      (show fstHom ℂ (chartOverlap ha.le U.1) (chartOverlap ha.le U.1) ε = 0 from fst_eps)).trans
        (TensorProduct.zero_tmul _ _))

end CautisKamnitzer

end

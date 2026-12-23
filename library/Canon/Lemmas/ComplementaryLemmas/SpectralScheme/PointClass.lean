import Canon.AlgebraicGeometry.Spectral.MonoidAlgebra
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Flat

/-!
# Products with points of a ring spectrum

The class in `π₀A` of a point `x` of the space `A₀` of a ring spectrum `A` acts on the homotopy
groups of `A` by the products `t ↦ x q(t)` with loops `q`.
-/

open CategoryTheory DirectSum FurtherNotions FurtherTheory

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

open HomotopyPiece StableConjugation

variable {A B : CommutativeRingSpectrum}

/-- A point of `A₀` as a loop `I⁰ → A₀`. -/
def pointLoop (x : strictPoints.obj A) : GenLoop (Fin 0) (A.obj.X 0) (A.obj.base 0) :=
  ⟨.const _ x, fun _ ⟨i, _⟩ => i.elim0⟩

/-- The product of a point of `A₀` with a loop in `A_n`. -/
def mulPoint (x : strictPoints.obj A) {d n : ℕ} (q : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
    GenLoop (Fin d) (A.obj.X n) (A.obj.base n) :=
  ⟨⟨fun t => A.obj.μ 0 n n (Nat.zero_add n) x (q t),
    A.obj.continuous_mul _ continuous_const q.1.continuous⟩, fun t ht =>
      (congrArg (A.obj.μ 0 n n _ x ·) (q.2 t ht)).trans (A.obj.μ_base 0 n n _ x (A.obj.base n)).2⟩

/-- The class of a point acts by products with this point. -/
theorem pointClass_smul_ofLoop (x : strictPoints.obj A) {k : ℤ} {d n : ℕ} (hd : (d : ℤ) = k + n)
    (hn : (-k).toNat + 2 ≤ n) (q : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
    pointClass x • (ofLoop hd hn q : HomotopyPiece A.obj k) = ofLoop hd hn (mulPoint x q) := by
  have h1 : mulLeft (pointLoop x) k k (by omega) (ofLoop hd hn q) =
      ofLoop hd hn (mulPoint x q) := by
    rw [mulLeft_ofLoop]
    refine StableSign.naiveClass_congr (X := A.obj.toMatrixGroupSpectrum) (zero_add d)
      (zero_add n) _ (mulPoint x q) fun t =>
        (mul_heq A.obj (zero_add n) rfl (zero_add n) _ _).trans (heq_of_eq ?_)
    exact congrArg (A.obj.μ 0 n n (Nat.zero_add n) x ·)
      (congrArg q (funext fun i => congrArg t (Fin.ext (zero_add _))))
  have h2 : GradedMonoid.mk k (pointClass x • (ofLoop hd hn q : HomotopyPiece A.obj k)) =
      GradedMonoid.mk k (ofLoop hd hn (mulPoint x q)) := by
    rw [GradedMonoid.mk_zero_smul]
    refine (congrArg (GradedMonoid.mk (0 + k))
      (pairing_ofLoop (zero_add _).symm le_rfl hd hn _ q)).trans ?_
    refine (mk_smul (mk_ofLoop (zero_add k) _ _ _) _).trans (congrArg (GradedMonoid.mk k) ?_)
    rw [← mulLeft_ofLoop _ (by omega) hd hn q, mulLeft_stabilize _ (by omega),
      mulLeft_stabilize _ (by omega), ← pointLoop, h1, smul_smul, smul_smul, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    rw [Int.negOnePow_even _ ⟨2 * k, by push_cast; ring⟩, one_smul]
  exact eq_of_heq (Sigma.mk.inj h2).2

theorem mulPoint_stabilize (x : strictPoints.obj A) {d n : ℕ}
    (q : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
    mulPoint x (stabilize A.obj.toMatrixGroupSpectrum q) =
      stabilize A.obj.toMatrixGroupSpectrum (mulPoint x q) := by
  refine GenLoop.ext _ _ fun t => ?_
  refine (congrArg (A.obj.μ 0 (n + 1) (n + 1) _ x) (A.obj.σ_eq_μ n 1 (n + 1) rfl _ _)).trans ?_
  exact (A.obj.μ_assoc 0 n 1 n (n + 1) (Nat.zero_add n) rfl x _ _).symm.trans
    (A.obj.σ_eq_μ n 1 (n + 1) rfl _ _).symm

theorem pointClass_mul (x y : strictPoints.obj A) :
    pointClass (x * y) = pointClass x * pointClass y := by
  refine Eq.symm ((pointClass_smul_ofLoop x _ _ _).trans (congrArg (ofLoop _ _) ?_))
  rw [mulPoint_stabilize, mulPoint_stabilize]
  rfl

theorem pointClass_one : pointClass (1 : strictPoints.obj A) = 1 :=
  rfl

theorem homotopyPieceMap_pointClass (φ : A ⟶ B) (x : strictPoints.obj A) :
    homotopyPieceMap φ 0 (pointClass x) = pointClass ((strictPoints.map φ).hom x) := by
  refine (homotopyPieceMap_ofLoop φ _ _ _).trans (congrArg (ofLoop _ _) ?_)
  rw [mapLoop_stabilize, mapLoop_stabilize]
  rfl

end ComplementaryLemmas.SpectralScheme

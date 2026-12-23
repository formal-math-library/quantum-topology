import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.Topology.Category.CompactlyGenerated.Closed
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Orthogonal ring spectra with a central map inverted

A central map `x : Sᵈ → A_b` to a level of an orthogonal ring spectrum `A` can be inverted. The
result is a symmetric ring spectrum `A[1/x]`, whose level `p` is the space of based maps
`Sᵈ ∧ ⋯ ∧ Sᵈ → A_{bp+p}` with `p` factors `Sᵈ`.

## Main definitions

* `ComplementaryLemmas.IsCentralLoop`: the central maps `Sᵈ → A_b`.
* `ComplementaryLemmas.InvertedRingSpectrum`: the ring spectrum `A[1/x]`.
-/

open KTop Equiv.Perm

namespace ComplementaryLemmas

/-- The orthogonal matrix of a permutation `γ`. It sends the basis vector `e_i` to `e_{γ i}`. -/
def permOrthogonal {n : ℕ} (γ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.permMatrixHom γ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.permMatrixHom_apply,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]⟩

/-- The permutation of `p` blocks of `b` letters that permutes the blocks as `γ` does. -/
def blockPerm (b : ℕ) {p : ℕ} (γ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (b * p)) :=
  (finProdFinEquiv.trans (finCongr (Nat.mul_comm p b))).permCongr
    (γ.prodCongr (Equiv.refl (Fin b)))

/-- The permutation of four blocks of `a`, `p`, `c` and `q` letters that exchanges the two blocks in
the middle. -/
def middleExchange (a p c q : ℕ) {k : ℕ} (h : a + (p + c + q) = k) : Equiv.Perm (Fin k) :=
  (finCongr h).permCongr (blockSum a (p + c + q) (1, blockSum (p + c) q (blockShuffle p c, 1)))

/-- A based map `x : Sᵈ → A_b` is central if it commutes with all elements of `A`, up to the
exchange of the two blocks of coordinates. The sphere is the cube with its boundary as one point. -/
def IsCentralLoop (A : OrthogonalRingSpectrum.{0}) {d b : ℕ}
    (x : GenLoop (Fin d) (A.X b) (A.base b)) : Prop :=
  ∀ m (y : A.X m) s, A.act (m + b) (permOrthogonal (blockShuffle m b))
    (A.μ m b (m + b) rfl y (x s)) = A.μ b m (m + b) (Nat.add_comm b m) (x s) y

/-- The symmetric ring spectrum `A[1/x]` for an orthogonal ring spectrum `A` and a central map
`x : Sᵈ → A_b`. Its level `p` is the space of based maps `Sᵈ ∧ ⋯ ∧ Sᵈ → A_{bp+p}`, with the topology
of a mapping space of compactly generated spaces.

See more: schwede-symmetric-spectra p.138 -/
structure InvertedRingSpectrum (A : OrthogonalRingSpectrum.{0}) {d b : ℕ}
    (x : GenLoop (Fin d) (A.X b) (A.base b)) extends SymmetricRingSpectrum.{0} where
  central : IsCentralLoop A x
  /-- The points of level `p` are the based maps from the product of `p` spheres. -/
  level : ∀ p, R p ≃ GenLoop (Fin (d * p)) (A.X (b * p + p)) (A.base (b * p + p))
  isHomeomorph_level : ∀ p, IsHomeomorph fun f => toK (level p f)
  /-- The symmetric group permutes the `p` spheres, the `p` blocks of `b` coordinates and the last
  `p` coordinates. -/
  level_act : ∀ p (γ : Equiv.Perm (Fin p)) f s, level p (act p γ f) s =
    A.act _ (permOrthogonal (blockSum (b * p) p (blockPerm b γ, γ)))
      (level p f fun i => s (blockPerm d γ i))
  level_μ : ∀ p q f g s, level (p + q) (μ p q (p + q) rfl f g) s =
    A.act _ (permOrthogonal (middleExchange (b * p) p (b * q) q (by ring)))
      (A.μ (b * p + p) (b * q + q) _ (by ring)
        (level p f fun i => s (Fin.cast (Nat.mul_add d p q).symm (Fin.castAdd _ i)))
        (level q g fun i => s (Fin.cast (Nat.mul_add d p q).symm (Fin.natAdd _ i))))
  /-- The unit map of level one is the product of `x` and the unit map of `A`. -/
  level_ι₁ : ∀ t s, level 1 (ι₁ t) s = A.μ b 1 (b * 1 + 1) (by ring)
    (x fun i => s (Fin.cast (Nat.mul_one d).symm i)) (A.σ 0 1 1 rfl A.ι t)

end ComplementaryLemmas

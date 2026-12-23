import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.Topology.VectorBundle.Framing

/-!
# The Thom spectrum of the negative of a vector bundle

For a real vector bundle `V → X` of rank `n`, the Thom spectrum `X^{-V}` has as its `q`-th space
the Thom space of a complement of `V` in a trivial bundle of rank `q`. A complement needs an
embedding of `V` in the trivial bundle, which in general exists only after `X` is replaced by a
highly connected cover of it: the space `X_q` of pairs of a point `x` and a linear injection
`ψ : V_x → ℝ^q`, whose projection to `X` is a fibre bundle with fibre the Stiefel manifold of `n`
linearly independent vectors of `ℝ^q`, which is `(q - n - 1)`-connected. Over `X_q` the bundle `V`
has the complement with fibre `ψ(V_x)^⊥` at `(x, ψ)`.

A linear injection `ψ` is the same as a class of pairs of a basis `e` of `V_x` and an orthonormal
frame `A` of `n` vectors of `ℝ^q`, for the action `g • (e, A) = (e g⁻¹, A g⁻¹)` of `O(n)`: the
class of `(e, A)` is the map that takes the basis to the frame. So no inner product on `V` is
chosen, and the spectrum is an instance of `StiefelThom.spectrum`.

## Main definitions

* `PrincipalBundle.orthogonalAction`: the left action of `O(n)` on a principal `GL(n, ℝ)`-bundle.
* `Bundle.negThomSpectrum`: the spectrum `X^{-V}`.
-/

open Bundle Matrix MulOpposite StiefelThom

/-- The action of `O(n)` from the left on the total space of a principal `GL(n, ℝ)`-bundle,
`g • p = p · g⁻¹`. -/
noncomputable instance PrincipalBundle.orthogonalAction {B : Type*} [TopologicalSpace B] {n : ℕ}
    (P : PrincipalBundle (GL (Fin n) ℝ) B) : MulAction (orthogonalGroup (Fin n) ℝ) P.E :=
  MulAction.compHom P.E
    ((MulEquiv.inv' (GL (Fin n) ℝ)).toMonoidHom.comp
      (orthogonalGroup (Fin n) ℝ).subtype.toHomUnits)

/-- The Thom spectrum `X^{-V}` of the negative of a real vector bundle `V = E` of rank `n` over a
space `X`. Its `q`-th space is the Thom space of the complement bundle, of rank `q - n`, of `V`
over the space `X_q` of pairs `(x, ψ)` of a point of `X` and a linear injection `ψ : E x → ℝ^q`,
the fibre of the complement at `(x, ψ)` being `ψ(E x)^⊥`; the structure maps come from the
inclusions `ℝ^q ⊂ ℝ^{q+1}`, which add a trivial line to the complements. Thus it is a point in
the levels below `n`, and the `q`-th space stands for the `q`-th suspension of `X^{-V}`.

See more: nikolaus-scholze-tc p.108
See more: nikolaus-scholze-tc p.109
See more: nikolaus-scholze-tc p.108
See more: nikolaus-scholze-tc p.109
Convention: the spectrum is given in the classical point-set model of Nikolaus–Scholze's remark (4), `Σ^{-q} Σ^∞ X_q^W` for `V ⊕ W = ℝ^q` in the colimit over `q`, which they identify with `p_!(S^{-V})`; as `W` need not exist over `X` it is formed over the spaces `X_q`, whose maps to `X` are fibre bundles with `(q - n - 1)`-connected fibres. A pair `(x, ψ)` is the class of a basis `e` of `E x` and an orthonormal frame `A` of `ℝ^q` with `ψ e = A`, modulo `O(n)`; a Thom space is the unit disc bundle with the unit sphere bundle collapsed. The space and the fibres lie in the lowest universe, as the spectra of `StiefelThom` do. -/
noncomputable def Bundle.negThomSpectrum {X : Type} [TopologicalSpace X] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : X → Type)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) : SequentialSpectrum.{0} :=
  spectrum (MonoidHom.id (orthogonalGroup (Fin n) ℝ)) (Bundle.frameBundle F E h).E true 0

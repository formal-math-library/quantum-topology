/-
The bundle of frames of a family is a general linear group.
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinearSmooth
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameChange

/-!
# The bundle of frames of a family of torsors

Let `v` be a frame with `a` members of the sections of a twist of the bundle of a family `T`
over `R`.  For a family `T'` over an `R`-algebra `R'` with a map from `T` the frames of `T'` are
the `R`-algebra maps to `R'` from the coordinate ring of `GL_a`.  So the bundle of frames is
standard smooth of relative dimension `a²`
(`Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension`).

* `ClassicalLanglands.BunG.TwoChartTorsor.isFrame_framePoint`: the frame at a point.
* `ClassicalLanglands.BunG.TwoChartTorsor.existsUnique_framePoint`: every frame comes from
  exactly one point.
-/

noncomputable section

open TensorProduct Module.GeneralLinearBasis
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {m : ℤ}
  {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- The family of sections of `T'` given by the entries of a matrix and a family of `T`. -/
def combine (h : Hom (IsScalarTower.toAlgHom k R R') T T') (U : (Matrix (Fin a) (Fin a) R')ˣ)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) : Fin a → T'.P₀.rows c × T'.P₁.rows c :=
  fun i ↦ ∑ j, T'.baseSMul c ((U : Matrix (Fin a) (Fin a) R') i j) (h.mapPair (v j))

/-- Every point of `GL_a` gives a frame. -/
theorem isFrame_framePoint (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (hT : Function.Surjective (T.cech c m))
    (hv : T.IsFrame c m v) (U : (Matrix (Fin a) (Fin a) R')ˣ) :
    T'.IsFrame c m (combine h U v) :=
  (h.isFrame hc hT hv).changeFrame U

/-- Every frame of a family mapped to by `T` comes from exactly one point of `GL_a` over the
parameters of `T`. -/
theorem existsUnique_framePoint (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (hT : Function.Surjective (T.cech c m))
    (hv : T.IsFrame c m v) {v' : Fin a → T'.P₀.rows c × T'.P₁.rows c}
    (hv' : T'.IsFrame c m v') :
    ∃! ψ : CoordRing R a →ₐ[R] R', combine h (points R a R' ψ) v = v' := by
  obtain ⟨U, hU, hUu⟩ := (h.isFrame hc hT hv).existsUnique_changeFrame hv'
  refine ⟨(points R a R').symm U, ?_, fun ψ hψ ↦ ?_⟩
  · change combine h (points R a R' ((points R a R').symm U)) v = v'
    rw [Equiv.apply_symm_apply]
    exact funext hU
  · rw [← hUu _ (congr_fun hψ), Equiv.symm_apply_apply]

end ClassicalLanglands.BunG.TwoChartTorsor

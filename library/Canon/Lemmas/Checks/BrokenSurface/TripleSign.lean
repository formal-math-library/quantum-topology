/-
The sign of a triple point from any choice of normals of the three sheets.
-/
import Canon.Lemmas.Checks.BrokenSurface.Normal
import Canon.SurfaceKnot.StateSum

/-!
# The sign of a triple point

The sign of a triple point of a broken surface diagram compares the normals of its top, middle and
bottom sheets with the orientation of three-space.  A sheet has many normals by the rule of the
orientations; here the sign is computed with any choice of them.

* `Checks.BrokenSurface.sign_eq_iff_isPositiveFrame`: in general position a triple point is positive
  exactly when the chosen normals are a positive frame, and negative otherwise.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Module SurfaceKnot

namespace Checks.BrokenSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- The vectors `v` are a positive frame of three-space. -/
def IsPositiveFrame (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ⇑c = v ∧
    c.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

/-- The vector `n` is a normal of the projected surface at `a`: it is orthogonal to the surface and
completes the image of some positive frame of the surface to a positive frame of three-space. -/
def IsSheetNormal (a : M) (n : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) a),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a)
      (finCongr finrank_euclideanSpace_fin) (K.orientation.toFun a) ∧
    (∀ v, ⟪K.shadowDeriv a v, n⟫ = 0) ∧
    IsPositiveFrame ![K.shadowDeriv a (b 0), K.shadowDeriv a (b 1), n]

/-- A positive frame is one with positive determinant. -/
theorem isPositiveFrame_iff (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame v ↔ 0 < (Matrix.of fun i => ⇑(v i)).det := by
  set s : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    with hs
  have hdet : (Matrix.of fun i => ⇑(v i)).det = s.det v := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    rfl
  rw [hdet]
  constructor
  · rintro ⟨c, rfl, hc⟩
    exact (s.orientation_eq_iff_det_pos c).1 hc.symm
  · intro h
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det s).2 (isUnit_iff_ne_zero.2 h.ne')
    refine ⟨Basis.mk hli hsp.ge, Basis.coe_mk _ _, ?_⟩
    rw [eq_comm, s.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact h

variable {K}

/-- In general position a triple point is positive exactly when normals of its top, middle and
bottom sheets, in this order, are a positive frame of three-space, and otherwise it is negative. -/
theorem sign_eq_iff_isPositiveFrame (τ : K.TriplePoint) (hτ : K.IsGenericOver (K.shadow τ.bottom))
    {t m b : EuclideanSpace ℝ (Fin 3)} (ht : IsSheetNormal K τ.top t)
    (hm : IsSheetNormal K τ.middle m) (hb : IsSheetNormal K τ.bottom b) :
    (τ.sign = 1 ↔ IsPositiveFrame ![t, m, b]) ∧ (τ.sign = -1 ↔ ¬ IsPositiveFrame ![t, m, b]) := by
  obtain ⟨hmb, hlow⟩ := τ.middle_mem
  obtain ⟨htm, hhigh⟩ := τ.top_mem
  have hinj : ∀ c, K.shadow c = K.shadow τ.bottom → Function.Injective (K.shadowDeriv c) :=
    fun c hc => by
      by_contra h
      have h1 := hτ.branch_alone c τ.bottom hc rfl h
      have h2 := hτ.branch_alone c τ.middle hc hmb h
      exact (h1.trans h2.symm ▸ hlow).false
  have hmul : ∀ {c : M} {n : EuclideanSpace ℝ (Fin 3)}, K.shadow c = K.shadow τ.bottom →
      IsSheetNormal K c n → ∃ r : ℝ, 0 < r ∧ n = r • K.normal c := fun {c n} hc ⟨v, hv, hn⟩ =>
    (exists_eq_smul_normal_iff K (hinj c hc) v hv n).2 hn
  obtain ⟨r, hr, rfl⟩ := hmul (htm.trans hmb) ht
  obtain ⟨r', hr', rfl⟩ := hmul hmb hm
  obtain ⟨r'', hr'', rfl⟩ := hmul rfl hb
  have hli := hτ.triple τ.top τ.middle τ.bottom (fun e => (e ▸ hhigh).false)
    (fun e => (e ▸ hlow).false) (fun e => (e ▸ hlow.trans hhigh).false) (htm.trans hmb) hmb rfl
  have hdet : (Matrix.of fun i => ⇑((![r • K.normal τ.top, r' • K.normal τ.middle,
      r'' • K.normal τ.bottom] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i)).det =
        r * r' * r'' * (Matrix.of ![⇑(K.normal τ.top), ⇑(K.normal τ.middle),
          ⇑(K.normal τ.bottom)]).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  have hp : 0 < r * r' * r'' := by positivity
  have h0 : (Matrix.of ![⇑(K.normal τ.top), ⇑(K.normal τ.middle),
      ⇑(K.normal τ.bottom)]).det ≠ 0 := by
    have hu := ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).1
      ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero
    rw [Basis.det_apply, ← Matrix.det_transpose] at hu
    refine fun e => hu (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) e)
    fin_cases i <;> rfl
  rw [isPositiveFrame_iff, hdet, TriplePoint.sign]
  generalize (Matrix.of ![⇑(K.normal τ.top), ⇑(K.normal τ.middle), ⇑(K.normal τ.bottom)]).det = d
    at h0
  rcases h0.lt_or_gt with h | h
  · simp [sign_neg h, (mul_neg_of_pos_of_neg hp h).le]
  · simp [sign_pos h, mul_pos hp h]

end Checks.BrokenSurface

/-
Frames along the images of a subset under diffeomorphisms that move.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.EndFields

/-!
# Moving frames

Diffeomorphisms that move with a parameter carry a subset of a manifold to others.  Frames along
these move with them if they are the carried frame up to real matrices which are continuous in the
parameter.  Read in the frame of a representative that has the first frame on an edge they are
determined by these matrices and the pulled back complex structure.

## Main definitions

* `FarFloer.Signs.IsMovingFrame`: frames that move.

## Main results

* `FarFloer.Signs.IsMovingFrame.edge_apply`: the frame read in that of a representative.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Sutured

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Y : ℝ → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace (Fin d → ℂ) (Y a)]
  {Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a} {T : Set X}
  {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {f' : ∀ a, Y a → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
  {A : ℝ → X → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ}

/-- The frames `f' a` along the images of the subset `T` under the diffeomorphisms `Φ a` are at real
vectors the frame `f`, carried by `Φ a` and changed by the real matrices `A a`, which are continuous
in `a` and one for `a = t₀`. -/
structure IsMovingFrame (Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a) (T : Set X)
    (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (f' : ∀ a, Y a → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (A : ℝ → X → Matrix (Fin d) (Fin d) ℝ) (t₀ : ℝ) : Prop where
  apply_eq : ∀ a, ∀ q ∈ T, ∀ v : Fin d → ℝ, f' a (Φ a q) (fun k => (v k : ℂ)) =
    diffeoDeriv (Φ a) q (f q fun k => ((A a q).mulVec v k : ℂ))
  continuousOn : ContinuousOn (fun p : ℝ × X => A p.1 p.2) (univ ×ˢ T)
  eq_one : ∀ q ∈ T, A t₀ q = 1

/-- The real part of the frame in that of a representative, for a complex structure `S` there. -/
def realChange (M : Matrix (Fin d) (Fin d) ℝ) (S : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (w : Fin d → ℂ) :
    Fin d → ℂ :=
  (fun k => (M.mulVec (fun k => (w k).re) k : ℂ)) + S fun k => (M.mulVec (fun k => (w k).im) k : ℂ)

/-- For the matrix one and `i` nothing changes. -/
theorem realChange_one (w : Fin d → ℂ) : realChange 1 (Gauge.mulI d) w = w := by
  simpa only [realChange, Matrix.one_mulVec] using re_add_mulI_im w

/-- It is continuous in the matrix and the structure. -/
theorem ContinuousOn.realChange {P : Type*} [TopologicalSpace P] {s : Set P}
    {M : P → Matrix (Fin d) (Fin d) ℝ} {S : P → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ContinuousOn M s) (hS : ContinuousOn S s) (w : Fin d → ℂ) :
    ContinuousOn (fun p => FarFloer.Signs.realChange (M p) (S p) w) s := by
  have h : ∀ v : Fin d → ℝ, ContinuousOn (fun p => fun k => ((M p).mulVec v k : ℂ)) s := fun v =>
    (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply k)).comp_continuousOn
      ((continuous_id.matrix_mulVec continuous_const).comp_continuousOn hM)
  exact (h _).add (hS.clm_apply (h _))

/-- **A moving frame read in the frame of a representative** that has the first frame at a point. -/
theorem IsMovingFrame.edge_apply (h : IsMovingFrame Φ T f f' A t₀) {r : StripRep d X} {p : ℝ × ℝ}
    (hinv : r.coframe p * r.frame p = 1) (hT : r.map p ∈ T)
    (hf : ∀ w, r.frame p w = f (r.map p) w) (a : ℝ) {S : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : S * ((pushRep (Φ a) r).coframe p * (f' a (Φ a (r.map p))).restrictScalars ℝ) =
      (pushRep (Φ a) r).coframe p * (f' a (Φ a (r.map p))).restrictScalars ℝ * Gauge.mulI d)
    (w : Fin d → ℂ) :
    ((pushRep (Φ a) r).coframe p * (f' a (Φ a (r.map p))).restrictScalars ℝ) w =
      realChange (A a (r.map p)) S w := by
  refine apply_of_intertwines hS (fun v => ?_) w
  show r.coframe p (diffeoDeriv (Φ a).symm (Φ a (r.map p)) (f' a (Φ a (r.map p)) _)) = _
  rw [h.apply_eq a _ hT v, diffeoDeriv_symm_diffeoDeriv, ← hf]
  exact DFunLike.congr_fun hinv _

end FarFloer.Signs

/-
Symplectic orbifolds given by atlases of charts.
-/
import Canon.Geometry.Orbifold.Topological
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Symplectic orbifolds

A symplectic orbifold is a Hausdorff space covered by charts `Ũ / Γ`, each with a `Γ`-invariant
symplectic form on `Ũ`, such that near a point of two charts both receive a third chart by
smooth open embeddings that preserve the forms, and the isotropy group of a point is the same in
all charts.
-/

open scoped Manifold ContDiff
open TopologicalSpace

universe u

noncomputable section

/-- A **symplectic orbifold** structure of dimension `n` on the space `X`: charts that cover `X`,
on each of which the group acts by diffeomorphisms of the cover and preserves a symplectic form,
and for every point of the domains of two charts a chart round it that maps to both by smooth
open embeddings, equivariant along injective homomorphisms, that preserve the forms. The isotropy
group of a point is, up to isomorphism, the same in all charts round the point, so elements that
act trivially are counted in every chart or in none.

See more: standard textbooks
Convention: actions need not be effective nor covers connected, as in `TopologicalOrbifold.Chart`; compatibility is local, without closure under intersections; isotropy groups agree up to isomorphism; embeddings need only exist, so how the kernels of the actions are glued is no part of the structure. -/
structure SymplecticOrbifoldAtlas (n : ℕ) (X : Type u) [TopologicalSpace X] where
  /-- The space is Hausdorff. -/
  t2Space : T2Space X
  /-- The charts. -/
  charts : Set (TopologicalOrbifold.Chart n X)
  /-- They cover the space. -/
  exists_mem_domain : ∀ x : X, ∃ c ∈ charts, x ∈ c.domain
  /-- The symplectic form of a chart. -/
  form : ∀ c ∈ charts, SymplecticForm (𝓡 n) c.cover
  /-- The group acts smoothly. -/
  contMDiff_smul : ∀ c ∈ charts, ∀ γ : c.Γ,
    ContMDiff (𝓡 n) (𝓡 n) ∞ fun v : c.cover => γ • v
  /-- The group preserves the form. -/
  pullback_smul : ∀ c (hc : c ∈ charts), ∀ γ : c.Γ,
    Manifold.pullback (𝓡 n) (𝓡 n) (fun v : c.cover => γ • v) (form c hc).toFun =
      (form c hc).toFun
  /-- Two charts round a point receive a chart round it by symplectic embeddings. -/
  compatible : ∀ c (hc : c ∈ charts), ∀ d (hd : d ∈ charts), ∀ x, x ∈ c.domain → x ∈ d.domain →
    ∃ e, ∃ he : e ∈ charts, x ∈ e.domain ∧ ∃ (s : e.Transition c) (t : e.Transition d),
      (ContMDiff (𝓡 n) (𝓡 n) ∞ s.lift ∧ (∀ v, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) s.lift v)) ∧
        Manifold.pullback (𝓡 n) (𝓡 n) s.lift (form c hc).toFun = (form e he).toFun) ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift ∧ (∀ v, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) t.lift v)) ∧
        Manifold.pullback (𝓡 n) (𝓡 n) t.lift (form d hd).toFun = (form e he).toFun
  /-- The isotropy group of a point is the same in all charts round it. -/
  isotropy : ∀ c ∈ charts, ∀ d ∈ charts, ∀ (v : c.cover) (w : d.cover), c.proj v = d.proj w →
      Nonempty (MulAction.stabilizer c.Γ v ≃* MulAction.stabilizer d.Γ w) := by
    rintro c rfl d rfl v w h; exact TopologicalOrbifold.Chart.nonempty_stabilizer_mulEquiv _ h

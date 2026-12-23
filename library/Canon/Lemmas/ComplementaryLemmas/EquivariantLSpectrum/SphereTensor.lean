import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Comparison
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.ModuleColimit
import Canon.Lemmas.OrthogonalSpectrum.Hom

/-!
# Maps of orthogonal `G`-spectra that are continuous along compact Hausdorff spaces
-/

open CategoryTheory CoordinateFree CoordinateFreeOrthogonalSpectrum OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

/-- A map of orthogonal spectra, except that it need only be continuous along compact Hausdorff
spaces. -/
structure IsCompactlyContinuousHom (X Y : OrthogonalSpectrum.{0}) (f : ∀ n, X.X n → Y.X n) :
    Prop where
  continuous : ∀ n (C : Type) [TopologicalSpace C] [CompactSpace C] [T2Space C] (x : C(C, X.X n)),
    Continuous fun c => f n (x c)
  act : ∀ n A x, f n (X.act n A x) = Y.act n A (f n x)
  σ : ∀ n m k h x v, f k (X.σ n m k h x v) = Y.σ n m k h (f n x) v

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  (e : FixedUnitVector 𝒰) (X : OrthogonalGSpectrum.{0} G)

/-- A map that is continuous along compact Hausdorff spaces is a map of orthogonal spectra if the
spaces of the source are compactly generated. -/
def IsCompactlyContinuousHom.hom {X Y : OrthogonalSpectrum.{0}}
    [∀ n, CompactlyGeneratedSpace (X.X n)] {f : ∀ n, X.X n → Y.X n}
    (hf : IsCompactlyContinuousHom X Y f) : X ⟶ Y where
  f := f
  continuous_f n := continuous_from_compactlyGeneratedSpace _ fun C _ _ _ x hx =>
    hf.continuous n C ⟨x, hx⟩
  f_base n := by
    have h := hf.σ n 0 n rfl (X.base n) ∞
    rwa [X.σ_infty, Y.σ_infty] at h
  f_act := hf.act
  f_σ := hf.σ

end ComplementaryLemmas

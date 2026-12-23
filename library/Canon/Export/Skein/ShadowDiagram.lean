import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Skein.Module

/-!
# Regular projections, their diagrams, and framings counted against the surface

Let `p : M → F` be smoothly fibred: near every interior point of the oriented three-manifold `M`
it is, in oriented coordinates, the vertical projection of `ℝ³` to the plane.  The projection of
an interval bundle over a surface is of this kind.  A framed link whose cores have a regular
shadow has a link diagram on `F`, and its framing differs from the surface by a number of half
twists.

## Main definitions

* `Export.IsRegularProjection`: bands that present a framed link and have regular shadows.
* `Export.IsLinkDiagramOver`: the diagram of a system of curves with regular shadows.
* `Export.IsFramingHalfTwists`: the signed count of half twists of a framing against the surface.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Skein.Fibred (chartHeight cornerSet twistDet twistSign)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The map `ψ : ℝ³ → M` is a system of **vertical coordinates** of `p : M → F` over the chart
`e` of `F`: `e` maps onto the whole plane, `ψ` is a smooth injective map into the interior of
`M` which preserves orientation, `p` reads `(x, y, z) ↦ e⁻¹ (x, y)` in it, and its image holds
every interior point over the domain of `e`. -/
def IsVerticalChart (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  e.target = Set.univ ∧ ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ ∧
    (Manifold.Orientation.euclidean 3).Preserves o ψ ∧ Function.Injective ψ ∧
    (∀ q, I.IsInteriorPoint (ψ q)) ∧ (∀ q, p (ψ q) = e.symm !₂[q 0, q 1]) ∧
    ∀ x, I.IsInteriorPoint x → p x ∈ e.source → x ∈ Set.range ψ

/-- Every interior point of `M` has vertical coordinates of `p`, and the base charts of vertical
coordinates are smooth charts of the surface. -/
def IsVerticallyFibred (o : Manifold.Orientation I M) (p : M → F) : Prop :=
  (∀ x, I.IsInteriorPoint x → ∃ e ψ, IsVerticalChart o p e ψ ∧ p x ∈ e.source) ∧
    ∀ e ψ, IsVerticalChart o p e ψ → Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e

/-- The shadows of the curves `c i` are regular: in the base chart of any vertical coordinates
they have nonzero velocity, two parameter points with the same shadow have independent
velocities, and no three have the same shadow.  Parameters of one curve differing by an integer
are the same point. -/
def HasRegularShadows (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (c : Fin n → ℝ → M) : Prop :=
  (∀ e ψ, IsVerticalChart o p e ψ → ∀ i s, p (c i s) ∈ e.source →
    deriv (fun s => e (p (c i s))) s ≠ 0) ∧
  (∀ e ψ, IsVerticalChart o p e ψ → ∀ i j s s', p (c i s) ∈ e.source →
    p (c i s) = p (c j s') → ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) →
    LinearIndependent ℝ ![deriv (fun s => e (p (c i s))) s, deriv (fun s => e (p (c j s))) s']) ∧
  ∀ i j k s s' s'', p (c i s) = p (c j s') → p (c j s') = p (c k s'') →
    (i = j ∧ ∃ m : ℤ, s' = s + m) ∨ (j = k ∧ ∃ m : ℤ, s'' = s' + m) ∨
      (i = k ∧ ∃ m : ℤ, s'' = s + m)

/-- The band `g i` is vertical at the parameter `s` of its core: there its tangent plane contains
the direction of the fibre. -/
def IsVerticalPoint (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (g : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ) : Prop :=
  ∃ e ψ, IsVerticalChart o p e ψ ∧ p (g i (s, 0)) ∈ e.source ∧ twistDet p e g i s = 0

/-- The maps `G u i`, `0 ≤ u ≤ 1`, form a smooth deformation of germs of bands along disjoint
embedded closed cores in the interior, each band being an annulus or a Möbius band: once round
its core, the transverse parameter `t` comes back as itself or as `-t`. -/
def IsFramingDeformation (I : ModelWithCorners ℝ E H) {n : ℕ}
    (G : ℝ → Fin n → ℝ × ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) ∧
  ∀ u ∈ Set.Icc (0 : ℝ) 1, Skein.Fibred.IsCoreSystem I (fun i s => G u i (s, 0)) ∧
    (∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u i) (s, 0))) ∧
    ∀ i, (∀ s t, G u i (s + 1, t) = G u i (s, t)) ∨ ∀ s t, G u i (s + 1, t) = G u i (s, -t)

/-- The bands `b` present the framed link `L` with a **regular projection** on the surface `F`:
`p` is smoothly fibred, the bands sweep out `L`, and the shadows of their cores are immersed
closed curves whose only coincidences are transverse double points.

See more: przytycki-fundamentals-kbsm p.9
Convention: the projection is of the cores of the bands, in the interior of `M`; a smoothly fibred map (vertical projection in oriented coordinates near each interior point) stands for the projection of an interval bundle. -/
def IsRegularProjection (o : Manifold.Orientation I M) (p : M → F) (L : Skein.FramedLink I M)
    {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Prop :=
  IsVerticallyFibred o p ∧ Skein.IsBandFamily I b ∧ (L : Set M) = Skein.bandSet b ∧
    HasRegularShadows o p (fun i t => b i (t, 0))

/-- The marked diagram `D` on `F`, itself a `Skein.SurfaceDiagram`, is **the diagram of the
link** formed by the curves `c`, in the sense of the regular projection of a link and of the link
`g(D)` that a diagram describes: the shadows of the curves are regular, they make up the curves
of `D`, and at each crossing `D` marks the pair of
opposite corners swept counterclockwise from the upper branch to the lower one, height and sense
of rotation being read in any coordinates of `M` positive for `o` in which `p` is vertical
projection.  So the orientation of `M` near a crossing fixes its marked corners; `F` needs none.

See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-fundamentals-kbsm p.11
Convention: one marked corner and its opposite are recorded as a pair; the marked pair, the one joined by the smoothing with coefficient `A`, is the one swept counterclockwise by the over branch. -/
def IsLinkDiagramOver (o : Manifold.Orientation I M) (p : M → F) {n : ℕ} (c : Fin n → ℝ → M)
    (D : Skein.SurfaceDiagram (∅ : Set F)) : Prop :=
  IsVerticallyFibred o p ∧ Skein.Fibred.IsCoreSystem I c ∧ HasRegularShadows o p c ∧
    D.carrier = {y | ∃ i s, p (c i s) = y} ∧
    ∀ e ψ, IsVerticalChart o p e ψ → ∀ i j s s', p (c i s) = p (c j s') → p (c i s) ∈ e.source →
      ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) → chartHeight ψ (c j s') < chartHeight ψ (c i s) →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioo 0 η₀,
        D.mark (p (c i s)) = ((fun q => q ∈ cornerSet e (fun t => e (p (c i t)))
          (fun t => e (p (c j t))) s s' η : F → Prop) : Filter.Germ (𝓝 (p (c i s))) Prop)

/-- The integer `h` counts the **half twists of the framing** `b` against the surface, each band
being an annulus or a Möbius band: a smooth deformation of the bands which keeps every core fixed
makes them vertical at finitely many core points only, transversely, and `h` is the sum over
these points of `1` for a right-handed and `-1` for a left-handed half twist for the orientation
`o`.  A framing parallel to the surface has `h = 0`, a positive half twist adds `1`, and a
positive full twist adds `2`.

See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-fundamentals-kbsm p.11
Convention: only for `p` vertical projection near interior points, as blackboard needs a surface; bands are annuli or Möbius bands, zero is blackboard; `h` is the total over all components, so annuli over an odd number of one-sided shadows give odd `h`; positive means right-handed for `o`. -/
def IsFramingHalfTwists (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) (h : ℤ) : Prop :=
  IsVerticallyFibred o p ∧ ∃ G : ℝ → Fin n → ℝ × ℝ → M,
    IsFramingDeformation I G ∧ G 0 = b ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i s, G u i (s, 0) = b i (s, 0)) ∧
      HasRegularShadows o p (fun i s => b i (s, 0)) ∧
      (∀ e ψ, IsVerticalChart o p e ψ → ∀ i s, p (G 1 i (s, 0)) ∈ e.source →
        twistDet p e (G 1) i s = 0 → deriv (twistDet p e (G 1) i) s ≠ 0) ∧
      ∃ (V : Finset (Fin n × ℝ)) (σ : Fin n × ℝ → ℤ),
        (∀ x, x ∈ V ↔ x.2 ∈ Set.Ico (0 : ℝ) 1 ∧ IsVerticalPoint o p (G 1) x.1 x.2) ∧
        (∀ x ∈ V, ∀ e ψ, IsVerticalChart o p e ψ → p (G 1 x.1 (x.2, 0)) ∈ e.source →
          σ x = twistSign p e ψ (G 1) x.1 x.2) ∧
        h = ∑ x ∈ V, σ x

end Export

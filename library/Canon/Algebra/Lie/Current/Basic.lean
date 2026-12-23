import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Algebra.Lie.Extension.Cocycle
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

open Set Metric MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

/-- The pointwise Lie bracket `⁅f, g⁆ i = ⁅f i, g i⁆` on a product of Lie rings; the current
algebra `𝔤^M` is a Lie subalgebra of `M → 𝔤` with this bracket.
See more: frenkel-icm-1986, §9, unnumbered (p. 836).
Catalogue: qt-def-current-algebra-current-group-gauge-algebra-mapping-group. -/
instance Pi.instLieRingDep {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)] :
    LieRing (∀ i, L i) where
  bracket f g i := ⁅f i, g i⁆
  add_lie _ _ _ := funext fun _ => add_lie _ _ _
  lie_add _ _ _ := funext fun _ => lie_add _ _ _
  lie_self _ := funext fun _ => lie_self _
  leibniz_lie _ _ _ := funext fun _ => leibniz_lie _ _ _

/-- The pointwise Lie algebra structure on a product of Lie algebras over `R`.
See more: frenkel-icm-1986, §9, unnumbered (p. 836).
Catalogue: qt-def-current-algebra-current-group-gauge-algebra-mapping-group. -/
instance Pi.instLieAlgebraDep {R ι : Type*} [CommRing R] {L : ι → Type*} [∀ i, LieRing (L i)]
    [∀ i, LieAlgebra R (L i)] : LieAlgebra R (∀ i, L i) where
  lie_smul _ _ _ := funext fun _ => lie_smul _ _ _

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ F HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]

/-- The *current algebra* `𝔤^M`: smooth maps `M → 𝔤` into the Lie algebra of `G`, with pointwise
addition, scalars and bracket. The source takes `M` compact Riemannian and `𝔤` compact simple; only
finite-dimensionality (for smoothness of the bracket) is used.
See more: frenkel-icm-1986, §9, unnumbered (p. 836).
Catalogue: qt-def-current-algebra-current-group-gauge-algebra-mapping-group. -/
def currentAlgebra [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] :
    LieSubalgebra ℝ (M → GroupLieAlgebra I G) where
  carrier := {f | ContMDiff IM 𝓘(ℝ, E) ∞ (@id (M → E) f)}
  add_mem' hf hg := hf.add hg
  zero_mem' := contMDiff_const
  smul_mem' c _ hf := (c • ContinuousLinearMap.id ℝ E).contDiff.contMDiff.comp hf
  lie_mem' {f g} hf hg := by
    let B : E →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
        (fun a b : E =>
          (⁅·, ·⁆ : GroupLieAlgebra I G → GroupLieAlgebra I G → GroupLieAlgebra I G) a b)
        (fun a b c => add_lie (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) a b c)
        (fun t a b => smul_lie (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) t a b)
        (fun a b c => lie_add (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) a b c)
        (fun t a b => lie_smul (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) t a b))
    exact (B.contDiff.contMDiff.comp hf).clm_apply hg

/-- The closed unit ball `D = D^{d+1} ⊆ ℝ^{d+1}`, with boundary the unit sphere `S^d`. -/
local notation "𝔻" d => closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The group `G_D = C^∞(D^{d+1}, G)` of smooth maps on the closed ball, pointwise product: maps
`D → G` that are restrictions of maps `ℝ^{d+1} → G` smooth within `D`.
See more: frenkel-icm-1986, §9, unnumbered (p. 837).
Catalogue: qt-con-gauge-group. -/
def ballMapGroup [LieGroup I ∞ G] (d : ℕ) : Subgroup ((𝔻 d) → G) where
  carrier := {g | ∃ g' : EuclideanSpace ℝ (Fin (d + 1)) → G,
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I ∞ g' (𝔻 d) ∧ ∀ x : 𝔻 d, g' x = g x}
  one_mem' := ⟨fun _ => 1, contMDiffOn_const, fun _ => rfl⟩
  mul_mem' := fun ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ => ⟨a * b, ha.mul hb, fun x => by
    simp only [Pi.mul_apply, ha', hb']⟩
  inv_mem' := fun ⟨a, ha, ha'⟩ => ⟨fun x => (a x)⁻¹, ha.inv, fun x => by
    simp only [Pi.inv_apply, ha']⟩

/-- The *gauge group* `𝒢 = {g ∈ G_D : g|_{S^d} = 1}` of smooth maps on the ball `D^{d+1}` that are
the identity on the boundary sphere `S^d`.
See more: frenkel-icm-1986, §9, unnumbered (p. 837).
Catalogue: qt-con-gauge-group. -/
def gaugeGroup [LieGroup I ∞ G] (d : ℕ) : Subgroup ((𝔻 d) → G) where
  carrier := {g | g ∈ ballMapGroup I G d ∧
    ∀ x : 𝔻 d, ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 → g x = 1}
  one_mem' := ⟨(ballMapGroup I G d).one_mem, fun _ _ => rfl⟩
  mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
    ⟨(ballMapGroup I G d).mul_mem ha hb, fun x hx => by
      simp only [Pi.mul_apply, ha' x hx, hb' x hx, mul_one]⟩
  inv_mem' := fun ⟨ha, ha'⟩ => ⟨(ballMapGroup I G d).inv_mem ha, fun x hx => by
    simp only [Pi.inv_apply, ha' x hx, inv_one]⟩

/-- The right gauge action `A^g = Ad_{g⁻¹} A + g⁻¹ dg` of a map `g : D → G` on `𝔤`-valued 1-forms
on the ball, `dg` the derivative within `D` of the extension of `g` by `1` off `D`.
See more: frenkel-icm-1986, §9, unnumbered (p. 837).
Catalogue: qt-con-one-cocycle-on-the-gauge-group-from-the-chern-simons-form. -/
def gaugeAct [LieGroup I ∞ G] (d : ℕ) (g : (𝔻 d) → G)
    (A : (𝔻 d) → EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GroupLieAlgebra I G) :
    (𝔻 d) → EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GroupLieAlgebra I G :=
  fun x => adjoint I G (g x)⁻¹ ∘L A x +
    ((mfderiv I I (fun h : G => (g x)⁻¹ * h) (g x) : E →L[ℝ] E) ∘L
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I (Function.extend Subtype.val g 1)
        (𝔻 d) x : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] E) :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GroupLieAlgebra I G)

variable {I G} {k : ℕ} {HM' : Type*} [TopologicalSpace HM']
  {IM' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (2 * k + 3))) HM'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace HM' N] [IsManifold IM' ∞ N] [MeasurableSpace N]
  {o : HQFT.ManifoldOrientation IM' N}

/-- The *descent two-cocycle* on `𝔤^N`, `N` an oriented `d`-manifold, `d = 2m - 3`, `J` an invariant
polynomial of degree `m = k + 3`: `a(x, y; A) = c ∫_N ∫₀¹ J(dx, dy, A, F_t, …, F_t)(1 - t)² dt`,
`F_t = t dA + t² A ∧ A = t F + (t² - t) A ∧ A`, the `d`-form the alternating sum over `Sym(d)` of
`J` on the chart frame (its normalisation is absorbed in `c`), divided by the volume form.
See more: frenkel-icm-1986, §9, eq. (13) (p. 836).
Catalogue: qt-con-descent-method-transgression-descent-cocycle. -/
def descentCocycle [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup I ∞ G]
    [LieGroup I (minSmoothness ℝ 3) G] (J : invariantForms I G (k + 3)) (c : ℝ)
    (V : ChernSimons.OrientedVolumeN (2 * k + 3) IM' N o)
    (x y : currentAlgebra (IM := IM') (M := N) I G)
    (A : ∀ p : N, TangentSpace IM' p →L[ℝ] GroupLieAlgebra I G) : ℝ :=
  c * ∫ p, (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * ∑ σ : Equiv.Perm (Fin (2 * k + 3)),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * J.1 (Matrix.vecCons (α := GroupLieAlgebra I G)
      (mfderiv IM' 𝓘(ℝ, E) (@id (N → E) x.1) p (EuclideanSpace.single (σ ⟨0, by omega⟩) 1))
      (Matrix.vecCons (mfderiv IM' 𝓘(ℝ, E) (@id (N → E) y.1) p
        (EuclideanSpace.single (σ ⟨1, by omega⟩) 1))
      (Matrix.vecCons (A p (EuclideanSpace.single (σ ⟨2, by omega⟩) 1)) fun j : Fin k =>
        t • curvatureForm I IM' A p (EuclideanSpace.single (σ ⟨2 * j + 3, by omega⟩) 1)
            (EuclideanSpace.single (σ ⟨2 * j + 4, by omega⟩) 1) +
          (t ^ 2 - t) • ⁅A p (EuclideanSpace.single (σ ⟨2 * j + 3, by omega⟩) 1),
            A p (EuclideanSpace.single (σ ⟨2 * j + 4, by omega⟩) 1)⁆)))) /
    V.ν p (fun i => EuclideanSpace.single i 1) ∂V.μ

end LieGroup

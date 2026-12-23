/-
Nearly symmetric paths on the symmetric product of a stabilised surface that split on the product
piece.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FloerAnalysis.Stab.SplitChart
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Split paths of nearly symmetric structures

Let `f` identify an open set of `S` holomorphically with an open set of `S'` and `W` be an open
set disjoint from its image.  A path `J` on `Sym^d(S)` that is `Sym^d(j)` at the tuples with a
point outside a compact `K₀` in the domain, and a cut-off `χ` with support in a compact `K₁ ⊆ W`,
give a path on `Sym^{d+1}(S')`: the product of `J_s`, scaled towards `i` by `χ e`, with `i` on
the product piece, and `Sym^{d+1}(j')` elsewhere (Ozsváth–Szabó, the proof of Theorem 10.1).

## Main definitions and results

* `FloerAnalysis.Stab.splitPath`: the path.
* `FloerAnalysis.Stab.splitPath_apply`: it is the product on the piece.
* `FloerAnalysis.Stab.isNearlySymmetricPathFor_splitPath`: it is nearly symmetric for
  `FloerAnalysis.Stab.splitNearDiagonal`.
-/

open Topology Set SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis
namespace Stab

/-- A map into a product of copies of the plane has a derivative exactly when its components
do. -/
theorem hasMFDerivAt_pi_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {G : M → Fin n → S} {x : M} {L : E →L[ℝ] (Fin n → ℂ)} :
    HasMFDerivAt I (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) G x L ↔
      ∀ k, HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => G y k) x ((ContinuousLinearMap.proj k).comp L) := by
  constructor
  · intro h k
    exact ⟨(continuous_apply k).continuousAt.comp h.1, hasFDerivWithinAt_pi'.1 h.2 k⟩
  · intro h
    exact ⟨continuousAt_pi.2 fun k => (h k).1, hasFDerivWithinAt_pi'.2 fun k => (h k).2⟩

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The structures of a path scaled by every number of `[0, 1]` form one smooth family. -/
theorem contMDiffOn_scaleToI
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (Scaling.modelMap (J s x) + Scaling.mulI E) ∧
        IsUnit (1 + t • Scaling.deviation (Scaling.modelMap (J s x)))) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, Scaling.scaledPath (fun _ _ => a.1.2) J a.1.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, E) X))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  refine Scaling.contMDiffOn_of_coefficients_param
    (J := fun p : ℝ × ℝ => Scaling.scaledPath (fun _ _ => p.2) J p.1) fun x₀ => ?_
  have hc := PathCoefficients.contDiffOn_coefficients hJ.2 x₀
  rintro ⟨⟨s, t⟩, y⟩ ⟨⟨hs, ht⟩, hy⟩
  obtain ⟨h1, h2, -⟩ := Scaling.coefficients_scaledPath (ρ := fun _ _ => t) (J := J) x₀ hy
    (hu s hs t ht _).1 (hu s hs t ht _).2
  have hg : ContDiffAt ℝ ∞ (fun w : ℝ × (E →L[ℝ] E) => Scaling.scaleToI w.1 w.2)
      (t, PathCoefficients.coefficients J x₀ (s, y)) := Scaling.contDiffAt_scaleToI h1 h2
  have ht' : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × E => q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hsy : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × E => (q.1.1, q.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hc' : ContDiffWithinAt ℝ ∞
      (fun q : (ℝ × ℝ) × E => PathCoefficients.coefficients J x₀ (q.1.1, q.2))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) ((s, t), y) :=
    ContDiffWithinAt.comp (g := PathCoefficients.coefficients J x₀)
      (f := fun q : (ℝ × ℝ) × E => (q.1.1, q.2)) ((s, t), y) (hc (s, y) ⟨hs, hy⟩)
      hsy.contDiffAt.contDiffWithinAt fun q hq => ⟨hq.1.1, hq.2⟩
  have hcd := ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × (E →L[ℝ] E) => Scaling.scaleToI w.1 w.2)
    (f := fun q : (ℝ × ℝ) × E => (q.1.2, PathCoefficients.coefficients J x₀ (q.1.1, q.2)))
    ((s, t), y) hg (ht'.contDiffAt.contDiffWithinAt.prodMk hc')
  have key : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target,
      PathCoefficients.coefficients (fun _ => Scaling.scaledPath (fun _ _ => q.1.2) J q.1.1)
          x₀ ((0 : ℝ), q.2) =
        Scaling.scaleToI q.1.2 (PathCoefficients.coefficients J x₀ (q.1.1, q.2)) := fun q hq =>
    (Scaling.coefficients_scaledPath (ρ := fun _ _ => q.1.2) (J := J) x₀ hq.2
      (hu _ hq.1.1 _ hq.1.2 _).1 (hu _ hq.1.1 _ hq.1.2 _).2).2.2
  exact hcd.congr key (key _ ⟨⟨hs, ht⟩, hy⟩)

end Family

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W) (hd : Disjoint f.target W)

/-- The product of a real linear endomorphism with multiplication by `i`. -/
abbrev prodMulI {d : ℕ} (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin d → ℂ) × ℂ :=
  A.prodMap (Scaling.mulI ℂ)

/-- The derivative of the splitting, between the model spaces. -/
abbrev splitDeriv (p : SymmetricProductSpace S d × S') :
    ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (splitChart f hW hd) p

/-- The derivative of the inverse of the splitting, between the model spaces. -/
abbrev splitDerivInv (y : SymmetricProductSpace S' (d + 1)) :
    (Fin (d + 1) → ℂ) →L[ℝ] (Fin d → ℂ) × ℂ :=
  mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) (splitChart f hW hd).symm y

open Classical in
/-- The split path between the model spaces. -/
def splitMap (χ : S' → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (s : ℝ) (y : SymmetricProductSpace S' (d + 1)) : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  if y ∈ (splitChart (d := d) f hW hd).target then
    ((splitDeriv f hW hd ((splitChart f hW hd).symm y)).comp
      ((prodMulI (Scaling.scaleToI (χ ((splitChart f hW hd).symm y).2)
          (Scaling.modelMap (J s ((splitChart f hW hd).symm y).1)))).comp
        (splitDerivInv f hW hd y)))
  else Scaling.mulI (Fin (d + 1) → ℂ)

/-- The path that is, on the product piece, the product of the path `J` scaled towards `i` by
`χ` of the added point with `i`, and multiplication by `i` elsewhere. -/
def splitPath (χ : S' → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ℝ → ∀ y : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y :=
  fun s y => splitMap f hW hd χ J s y

/-- The open set for the split path: off the compact product it is everything, on it the tuples
whose part in `S` lies in `V`. -/
def splitNearDiagonal (K₀ : Set S) (K₁ : Set S') (V : Set (SymmetricProductSpace S d)) :
    Set (SymmetricProductSpace S' (d + 1)) :=
  (splitChart f hW hd '' ({x | ∀ a ∈ points x, a ∈ K₀} ×ˢ K₁))ᶜ ∪
    splitChart f hW hd '' ((V ×ˢ univ) ∩ (splitChart f hW hd).source)

variable (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
  (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

include hf hf' in
/-- The derivatives of the splitting and of its inverse are inverse to each other. -/
theorem splitDeriv_inverse {p : SymmetricProductSpace S d × S'}
    (hp : p ∈ (splitChart f hW hd).source) :
    (∀ u, splitDerivInv f hW hd (splitChart f hW hd p) (splitDeriv f hW hd p u) = u) ∧
      ∀ u, splitDeriv f hW hd p (splitDerivInv f hW hd (splitChart f hW hd p) u) = u := by
  have hmd : (splitChart (d := d) f hW hd).MDifferentiable
      ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) :=
    ⟨(contMDiffOn_splitChart f hW hd hf hf').mdifferentiableOn (by simp),
      (contMDiffOn_splitChart_symm f hW hd hf hf').mdifferentiableOn (by simp)⟩
  refine ⟨fun u => ContinuousLinearMap.ext_iff.1 (hmd.symm_comp_deriv hp) u, ?_⟩
  have h := hmd.comp_symm_deriv ((splitChart f hW hd).map_source hp)
  rw [(splitChart f hW hd).left_inv hp] at h
  exact fun u => ContinuousLinearMap.ext_iff.1 h u

include hf hf' in
/-- **On the product piece the split path is the product.** -/
theorem splitPath_apply {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (s : ℝ) {x : SymmetricProductSpace S d} {e : S'}
    (hp : (x, e) ∈ (splitChart f hW hd).source) (v : Fin d → ℂ) (τ : ℂ) :
    splitPath f hW hd χ J s (splitChart f hW hd (x, e)) (splitDeriv f hW hd (x, e) (v, τ)) =
      splitDeriv f hW hd (x, e)
        (Scaling.scaleToI (χ e) (Scaling.modelMap (J s x)) v, Complex.I * τ) := by
  have hinv := (splitDeriv_inverse f hW hd hf hf' hp).1 (v, τ)
  show splitMap f hW hd χ J s _ _ = _
  rw [splitMap, if_pos ((splitChart f hW hd).map_source hp)]
  have key : ∀ q : SymmetricProductSpace S d × S', q = (x, e) →
      ((splitDeriv f hW hd q).comp ((prodMulI (Scaling.scaleToI (χ q.2)
          (Scaling.modelMap (J s q.1)))).comp (splitDerivInv f hW hd (splitChart f hW hd (x, e)))))
        (splitDeriv f hW hd (x, e) (v, τ)) =
      splitDeriv f hW hd (x, e)
        (Scaling.scaleToI (χ e) (Scaling.modelMap (J s x)) v, Complex.I * τ) := by
    rintro q rfl
    show splitDeriv f hW hd (x, e) (prodMulI _ (splitDerivInv f hW hd _ _)) = _
    rw [hinv]
    rfl
  exact key _ ((splitChart f hW hd).left_inv hp)

include hf hf' in
/-- The split path is smooth over the product piece. -/
theorem contMDiffOn_splitPath_target {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (Scaling.modelMap (J s x) + Scaling.mulI (Fin d → ℂ)) ∧
        IsUnit (1 + t • Scaling.deviation (Scaling.modelMap (J s x))))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) =>
        (⟨a.2.1, splitPath f hW hd χ J a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))))
      ((Icc (0 : ℝ) 1 ×ˢ univ) ∩
        (fun a => a.2.1) ⁻¹' (splitChart (d := d) f hW hd).target) := by
  set Φ := splitChart (d := d) f hW hd with hΦ
  let IP := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)
  let Y := SymmetricProductSpace S' (d + 1)
  let T := TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) Y
  let e := equivTangentBundleProd 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) 𝓘(ℝ, ℂ) S'
  set D : Set (ℝ × T) := (Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Φ.target with hD
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) IP.tangent ∞
      (fun a : ℝ × T => tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2) D :=
    ((contMDiffOn_splitChart_symm f hW hd hf hf').contMDiffOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).comp contMDiff_snd.contMDiffOn fun a ha => ha.2
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent)
      (𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, ℂ).tangent) ∞
      (fun a : ℝ × T => e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2)) D :=
    contMDiff_equivTangentBundleProd.comp_contMDiffOn h1
  have hpt : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, ℂ) ∞
      (fun a : ℝ × T =>
        (e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2)).2.1) D :=
    ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).comp contMDiff_snd).comp_contMDiffOn h2
  have hst : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun a : ℝ × T => (a.1,
        χ (e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2)).2.1)) D :=
    contMDiff_fst.contMDiffOn.prodMk_space (hχ.comp_contMDiffOn hpt)
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent)
      𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℝ × T =>
        (fun w : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          (⟨w.2.1, Scaling.scaledPath (fun _ _ => w.1.2) J w.1.1 w.2.1 w.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
          ((a.1, χ (e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2)).2.1),
            (e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2)).1)) D :=
    (contMDiffOn_scaleToI hJ hu).comp (hst.prodMk (contMDiff_fst.comp_contMDiffOn h2))
      fun a ha => ⟨⟨ha.1.1, hχI _⟩, mem_univ _⟩
  have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, ℂ).tangent ∞
      (fun a : ℝ × T =>
        (⟨(e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2)).2.1,
          Scaling.mulI ℂ (e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2)).2.2⟩ :
          TangentBundle 𝓘(ℝ, ℂ) S')) D :=
    (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).comp_contMDiffOn h2
  have h5 := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓘(ℝ, Fin d → ℂ)) (M := SymmetricProductSpace S d) (I' := 𝓘(ℝ, ℂ)) (M' := S')
      (n := ∞)).comp_contMDiffOn (h3.prodMk h4)
  refine (((contMDiffOn_splitChart f hW hd hf hf').contMDiffOn_tangentMapWithin le_rfl
    Φ.open_source.uniqueMDiffOn).comp h5 fun a ha => ?_).congr fun a ha => ?_
  · exact Φ.map_target ha.2
  · have hy : a.2.1 ∈ Φ.target := ha.2
    have hd1 : mfderivWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2.1 =
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm a.2.1 :=
      mfderivWithin_of_isOpen Φ.open_target hy
    have hd2 : mfderivWithin IP 𝓘(ℝ, Fin (d + 1) → ℂ) Φ Φ.source (Φ.symm a.2.1) =
        mfderiv IP 𝓘(ℝ, Fin (d + 1) → ℂ) Φ (Φ.symm a.2.1) :=
      mfderivWithin_of_isOpen Φ.open_source (Φ.map_target hy)
    refine Bundle.TotalSpace.ext (Φ.right_inv hy).symm (heq_of_eq ?_)
    have hs : splitMap f hW hd χ J a.1 a.2.1 =
        (splitDeriv f hW hd (Φ.symm a.2.1)).comp
          ((prodMulI (Scaling.scaleToI (χ (Φ.symm a.2.1).2)
              (Scaling.modelMap (J a.1 (Φ.symm a.2.1).1)))).comp (splitDerivInv f hW hd a.2.1)) :=
      if_pos hy
    refine Eq.trans (ContinuousLinearMap.ext_iff.1 hs a.2.2) ?_
    show splitDeriv f hW hd (Φ.symm a.2.1)
        (prodMulI (Scaling.scaleToI (χ (Φ.symm a.2.1).2)
            (Scaling.modelMap (J a.1 (Φ.symm a.2.1).1)))
          (splitDerivInv f hW hd a.2.1 a.2.2)) =
      mfderivWithin IP 𝓘(ℝ, Fin (d + 1) → ℂ) Φ Φ.source (Φ.symm a.2.1)
        ((Scaling.scaleToI (χ (Φ.symm a.2.1).2) (Scaling.modelMap (J a.1 (Φ.symm a.2.1).1))
            (mfderivWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2.1 a.2.2).1,
          Scaling.mulI ℂ
            (mfderivWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2.1 a.2.2).2) :
          (Fin d → ℂ) × ℂ)
    rw [hd1, hd2]
    rfl

variable {K₀ : Set S} {K₁ : Set S'} {V : Set (SymmetricProductSpace S d)}
  {χ : S' → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hf hf' in
/-- Where the scaled structure is `i`, so is the split path. -/
theorem splitPath_apply_of_eq {s : ℝ} {y : SymmetricProductSpace S' (d + 1)}
    (h : y ∈ (splitChart f hW hd).target →
      Scaling.scaleToI (χ ((splitChart f hW hd).symm y).2)
        (Scaling.modelMap (J s ((splitChart f hW hd).symm y).1)) = Scaling.mulI (Fin d → ℂ))
    (u : Fin (d + 1) → ℂ) : splitPath f hW hd χ J s y u = Complex.I • u := by
  by_cases hy : y ∈ (splitChart f hW hd).target
  · have hp := (splitChart f hW hd).map_target hy
    have hu : splitDeriv f hW hd ((splitChart f hW hd).symm y) (splitDerivInv f hW hd y u) = u := by
      have := (splitDeriv_inverse f hW hd hf hf' hp).2 u
      rwa [(splitChart f hW hd).right_inv hy] at this
    show splitMap f hW hd χ J s y u = _
    rw [splitMap, if_pos hy]
    show splitDeriv f hW hd _ (prodMulI _ (splitDerivInv f hW hd y u)) = _
    rw [h hy]
    set w := splitDerivInv f hW hd y u
    have := mfderiv_splitChart_smul_I f hW hd hf hf' hp w.1 w.2
    exact this.trans (congrArg (Complex.I • ·) hu)
  · show splitMap f hW hd χ J s y u = _
    rw [splitMap, if_neg hy]
    rfl

variable (hK₀ : IsCompact K₀) (hK₀f : K₀ ⊆ f.source) (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
include hK₀ hK₀f hK₁ hK₁W in
/-- The compact product in the piece is closed. -/
theorem isClosed_splitCore :
    IsClosed (splitChart (d := d) f hW hd '' ({x | ∀ a ∈ points x, a ∈ K₀} ×ˢ K₁)) := by
  have hc : IsCompact {x : SymmetricProductSpace S d | ∀ a ∈ points x, a ∈ K₀} := by
    have h : {x : SymmetricProductSpace S d | ∀ a ∈ points x, a ∈ K₀} =
        SymmetricProductSpace.mk '' (Set.univ.pi fun _ : Fin d => K₀) := by
      ext x
      obtain ⟨p, rfl⟩ := mk_surjective x
      constructor
      · exact fun h => ⟨p, fun k _ => h _ (mem_points_mk.2 ⟨k, rfl⟩), rfl⟩
      · rintro ⟨r, hr, he⟩ a ha
        rw [← he] at ha
        obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
        exact hr k (mem_univ k)
    rw [h]
    exact (isCompact_univ_pi fun _ => hK₀).image SymmetricProductSpace.mk.continuous
  refine ((hc.prod hK₁).image_of_continuousOn ((splitChart f hW hd).continuousOn.mono ?_)).isClosed
  exact fun p hp => (mem_splitChart_source f hW hd).2
    ⟨fun a ha => hK₀f (hp.1 a ha), hK₁W hp.2⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
include hK₀ hK₀f hK₁ hK₁W in
/-- The set on which a split path is the complex structure is open. -/
theorem isOpen_splitNearDiagonal (hVo : IsOpen V) :
    IsOpen (splitNearDiagonal f hW hd K₀ K₁ V) :=
  (isClosed_splitCore f hW hd hK₀ hK₀f hK₁ hK₁W).isOpen_compl.union
    ((splitChart f hW hd).isOpen_image_of_subset_source
      ((hVo.prod isOpen_univ).inter (splitChart f hW hd).open_source) inter_subset_right)

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hVK : ∀ x, (∃ a ∈ points x, a ∉ K₀) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
  (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
  (hχ0 : ∀ e ∉ K₁, χ e = 0)

include hV hg hJ in
/-- The units that scaling a nearly symmetric path needs. -/
theorem isUnit_scaling {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : SymmetricProductSpace S d) :
    IsUnit (Scaling.modelMap (J s x) + Scaling.mulI (Fin d → ℂ)) ∧
      IsUnit (1 + t • Scaling.deviation (Scaling.modelMap (J s x))) := by
  by_cases hx : x ∈ V
  · have hxJ : Scaling.modelMap (J s x) = Scaling.mulI (Fin d → ℂ) :=
      ContinuousLinearMap.ext (hJ.2.1 s hs x hx)
    rw [hxJ, Scaling.deviation_mulI, smul_zero, add_zero]
    refine ⟨Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_),
      isUnit_one⟩
    have h2 : (2 * Complex.I) • v = 0 := by rw [mul_smul, two_smul]; exact hv
    exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨B, hs', hI', hp', hB, -⟩ := Scaling.exists_form hV hg hJ hs hx
    exact ⟨Scaling.isUnit_add_mulI_of_pos B hp' hB.2,
      Scaling.isUnit_one_add_smul_deviation B hs' hI' hp' hB.1 hB.2 ht⟩

include hf hf' hVK hJ hχ0 in
/-- The split path is `Sym^{d+1}(j')` on `splitNearDiagonal`. -/
theorem splitPath_apply_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace S' (d + 1)} (hy : y ∈ splitNearDiagonal f hW hd K₀ K₁ V)
    (u : Fin (d + 1) → ℂ) : splitPath f hW hd χ J s y u = Complex.I • u := by
  refine splitPath_apply_of_eq f hW hd hf hf' (fun hyt => ?_) u
  set p := (splitChart f hW hd).symm y with hp
  have hi : ∀ x, x ∈ V → Scaling.modelMap (J s x) = Scaling.mulI (Fin d → ℂ) := fun x hx =>
    ContinuousLinearMap.ext (hJ.2.1 s hs x hx)
  rcases hy with hy | ⟨q, ⟨⟨hqV, -⟩, hqs⟩, hq⟩
  · by_cases he : p.2 ∈ K₁
    · have hx : ∃ a ∈ points p.1, a ∉ K₀ := by
        by_contra h
        push Not at h
        exact hy ⟨p, ⟨h, he⟩, (splitChart f hW hd).right_inv hyt⟩
      rw [hi _ (hVK _ hx), Scaling.scaleToI_mulI]
    · rw [hχ0 _ he, Scaling.scaleToI_zero]
  · have : p = q := by rw [hp, ← hq, (splitChart f hW hd).left_inv hqs]
    rw [this, hi _ hqV, Scaling.scaleToI_mulI]

include hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hJ hχ hχI hχ0 in
/-- The split path is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_splitPath :
    IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) (splitPath f hW hd χ J) := by
  set Φ := splitChart (d := d) f hW hd with hΦ
  refine ⟨fun s hs y u => ?_, ?_⟩
  · suffices h : ∀ w : Fin (d + 1) → ℂ,
        splitMap f hW hd χ J s y (splitMap f hW hd χ J s y w) = -w from h u
    intro w
    by_cases hy : y ∈ Φ.target
    · have hp := Φ.map_target hy
      have hu : splitDeriv f hW hd (Φ.symm y) (splitDerivInv f hW hd y w) = w := by
        have := (splitDeriv_inverse f hW hd hf hf' hp).2 w
        rwa [Φ.right_inv hy] at this
      have hsq := fun v => ContinuousLinearMap.ext_iff.1
        (Scaling.scaleToI_mul_self (isUnit_scaling hV hg hJ hs (hχI (Φ.symm y).2)
          (Φ.symm y).1).2) v
      have hs' : splitMap f hW hd χ J s y = (splitDeriv f hW hd (Φ.symm y)).comp
          ((prodMulI (Scaling.scaleToI (χ (Φ.symm y).2)
              (Scaling.modelMap (J s (Φ.symm y).1)))).comp (splitDerivInv f hW hd y)) := if_pos hy
      have hinv : ∀ z, splitDerivInv f hW hd y (splitDeriv f hW hd (Φ.symm y) z) = z := by
        intro z
        have := (splitDeriv_inverse f hW hd hf hf' hp).1 z
        rwa [Φ.right_inv hy] at this
      rw [hs']
      simp only [ContinuousLinearMap.comp_apply]
      rw [hinv]
      refine Eq.trans ?_ (congrArg Neg.neg hu)
      rw [← map_neg]
      refine congrArg _ (Prod.ext (hsq _) ?_)
      show Complex.I • (Complex.I • (splitDerivInv f hW hd y w).2) =
        -(splitDerivInv f hW hd y w).2
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    · have h : ∀ z, splitMap f hW hd χ J s y z = Complex.I • z := fun z =>
        splitPath_apply_of_eq f hW hd hf hf' (fun h => absurd h hy) z
      rw [h, h, smul_smul, Complex.I_mul_I, neg_one_smul]
  · set N := (splitChart (d := d) f hW hd '' ({x | ∀ a ∈ points x, a ∈ K₀} ×ˢ K₁))ᶜ with hN
    have hNo : IsOpen N := (isClosed_splitCore f hW hd hK₀ hK₀f hK₁ hK₁W).isOpen_compl
    have hproj : Continuous (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ)
        (SymmetricProductSpace S' (d + 1)) => a.2.1) :=
      (FiberBundle.continuous_proj _ _).comp continuous_snd
    have hNpart : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent)
        𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) =>
          (⟨a.2.1, splitPath f hW hd χ J a.1 a.2.1 a.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))))
        ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' N) := by
      refine ((ComplexStructurePath.contMDiff_tangent_smul_I.comp
        contMDiff_snd).contMDiffOn).congr fun a ha => ?_
      exact Bundle.TotalSpace.ext rfl (heq_of_eq
        (splitPath_apply_of_mem f hW hd hf hf' hVK hJ hχ0 ha.1.1 (Or.inl ha.2) a.2.2))
    have hTpart : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent)
        𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) =>
          (⟨a.2.1, splitPath f hW hd χ J a.1 a.2.1 a.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))))
        ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Φ.target) :=
      contMDiffOn_splitPath_target f hW hd hf hf'
        (fun s hs t ht x => isUnit_scaling hV hg hJ hs ht x) hJ.1 hχ hχI
    intro a ha
    have hopen : ∀ {O : Set (SymmetricProductSpace S' (d + 1))}, IsOpen O → a.2.1 ∈ O →
        (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) =>
          a.2.1) ⁻¹' O ∈ 𝓝 a := fun hO hm => (hO.preimage hproj).mem_nhds hm
    by_cases hy : a.2.1 ∈ Φ.target
    · exact (contMDiffWithinAt_inter (hopen Φ.open_target hy)).1 (hTpart a ⟨ha, hy⟩)
    · have hyN : a.2.1 ∈ N := by
        rintro ⟨p, hp, he⟩
        exact hy (he ▸ Φ.map_source ((mem_splitChart_source f hW hd).2
          ⟨fun x hx => hK₀f (hp.1 x hx), hK₁W hp.2⟩))
      exact (contMDiffWithinAt_inter (hopen hNo hyN)).1 (hNpart a ⟨ha, hyN⟩)

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- A holomorphic map of surfaces is differentiable over the reals. -/
private theorem mdifferentiableOn_real {A B : Type*} [TopologicalSpace A] [ChartedSpace ℂ A]
    [TopologicalSpace B] [ChartedSpace ℂ B] {h : A → B} {o : Set A}
    (hh : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω h o) : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h o :=
  fun z hz => (show ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω h o z from
    ⟨(hh z hz).1, (hh z hz).2.restrict_scalars ℝ⟩).mdifferentiableWithinAt (by simp)

omit [Nonempty S] [Nonempty S'] in
/-- The quotient map onto a symmetric product has, over the reals, its derivative. -/
private theorem hasMFDerivAt_mk {A : Type*} [TopologicalSpace A] [ChartedSpace ℂ A]
    [RiemannSurface A] [Nonempty A] {n : ℕ} (q : Fin n → A) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ)
      (SymmetricProductSpace.mk : (Fin n → A) → SymmetricProductSpace A n) q (mkDeriv q) :=
  ((contMDiff_mk_real (S := A) (d := n) q).mdifferentiableAt one_ne_zero).hasMFDerivAt

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
include hf in
/-- The derivative of `f` at a point of its domain, over the reals, commutes with `i`. -/
theorem mfderiv_mul_I {x : S} (hx : x ∈ f.source) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (Complex.I * v : ℂ) =
      (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) : ℂ) :=
  ModuliTransport.mfderiv_real_smul_I
    ((hf.mdifferentiableOn (by simp)).mdifferentiableAt (f.open_source.mem_nhds hx)) v

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
include hf hf' in
/-- The derivative of `f` at a point of its domain, over the reals, is bijective. -/
theorem bijective_mfderiv {x : S} (hx : x ∈ f.source) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :=
  (show f.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) from
    ⟨mdifferentiableOn_real hf, mdifferentiableOn_real hf'⟩).mfderiv_bijective hx

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The coordinate of an ordered tuple has its derivative. -/
theorem hasMFDerivAt_apply (k : Fin d) (r : Fin d → S) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (fun q : Fin d → S => q k) r (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ) :=
  hasMFDerivAt_pi_iff.1
    (hasMFDerivAt_id (I := ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) r) k

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The derivative of adding a point to the image of an ordered tuple. -/
theorem hasMFDerivAt_cons {φ : S → S'} {r : Fin d → S} {e : S'} {df : Fin d → (ℂ →L[ℝ] ℂ)}
    (h : ∀ k, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (r k) (df k)) :
    HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℝ, ℂ))
      (fun q : (Fin d → S) × S' => (Fin.cons q.2 (fun k => φ (q.1 k)) : Fin (d + 1) → S')) (r, e)
      (ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ) fun k =>
        (df k).comp ((ContinuousLinearMap.proj k).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ)))) := by
  refine hasMFDerivAt_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · have h0 : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ) (fun q : (Fin d → S) × S' => q.2) (r, e)
        (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ) := hasMFDerivAt_snd (r, e)
    exact h0.congr_mfderiv (ContinuousLinearMap.ext fun z => rfl)
  · have h1 : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ) (fun q : (Fin d → S) × S' => φ (q.1 k)) (r, e)
        ((df k).comp ((ContinuousLinearMap.proj k).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ))) :=
      HasMFDerivAt.comp (r, e) (g := φ) (f := fun q : (Fin d → S) × S' => q.1 k) (h k)
      (HasMFDerivAt.comp (r, e) (g := fun q : Fin d → S => q k)
        (f := fun q : (Fin d → S) × S' => q.1) (hasMFDerivAt_apply k r)
        (hasMFDerivAt_fst (r, e)))
    exact h1.congr_mfderiv (ContinuousLinearMap.ext fun z => rfl)

include hf hf' in
/-- At an ordered tuple the derivative of the splitting is that of the quotient map. -/
theorem mkDeriv_cons {r : Fin d → S} {e : S'}
    (hp : ((SymmetricProductSpace.mk r, e) : SymmetricProductSpace S d × S') ∈
      (splitChart f hW hd).source) (v : Fin d → ℂ) (τ : ℂ) :
    mkDeriv (Fin.cons e (fun k => f (r k)))
        (Fin.cons τ (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (r k) (v k)))) =
      splitDeriv f hW hd (SymmetricProductSpace.mk r, e) (mkDeriv r v, τ) := by
  let IPi := ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)
  let IPi' := ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℝ, ℂ)
  let G : (Fin d → S) × S' → Fin (d + 1) → S' := fun q => Fin.cons q.2 (fun k => f (q.1 k))
  let df : Fin d → (ℂ →L[ℝ] ℂ) := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (r k)
  let P : Fin d → ((Fin d → ℂ) × ℂ →L[ℝ] ℂ) := fun k =>
    (df k).comp ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ))
  let L : (Fin d → ℂ) × ℂ →L[ℝ] (Fin (d + 1) → ℂ) :=
    ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ) P)
  have hr : ∀ k, r k ∈ f.source := fun k =>
    ((mem_splitChart_source f hW hd).1 hp).1 _ (mem_points_mk.2 ⟨k, rfl⟩)
  have hG : HasMFDerivAt (IPi.prod 𝓘(ℝ, ℂ)) IPi' G (r, e) L :=
    hasMFDerivAt_cons fun k => ((mdifferentiableOn_real hf).mdifferentiableAt
      (f.open_source.mem_nhds (hr k))).hasMFDerivAt
  have hl := HasMFDerivAt.comp (r, e) (hasMFDerivAt_mk (G (r, e))) hG
  have hΦ : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (splitChart f hW hd) (SymmetricProductSpace.mk r, e)
      (splitDeriv f hW hd (SymmetricProductSpace.mk r, e)) :=
    (((contMDiffOn_splitChart f hW hd hf hf').mdifferentiableOn (by simp)).mdifferentiableAt
      ((splitChart f hW hd).open_source.mem_nhds hp)).hasMFDerivAt
  have hin : HasMFDerivAt (IPi.prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (Prod.map (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d)
        (id : S' → S')) (r, e) ((mkDeriv r).prodMap (ContinuousLinearMap.id ℝ ℂ)) :=
    (HasMFDerivAt.prodMap (p := (r, e)) (hasMFDerivAt_mk r) (hasMFDerivAt_id e)).congr_mfderiv
      (by rw [(hasMFDerivAt_mk r).mfderiv, (hasMFDerivAt_id e).mfderiv]; rfl)
  have hrt := HasMFDerivAt.comp (r, e) hΦ hin
  have heq : (splitChart (d := d) f hW hd) ∘
      (Prod.map (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d)
        (id : S' → S')) =
      (SymmetricProductSpace.mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1)) ∘ G := by
    funext q
    show appendPoint (SymmetricProductSpace.map f (SymmetricProductSpace.mk q.1), q.2) = _
    rw [map_mk, appendPoint_mk]
    rfl
  have h := hasMFDerivAt_unique (heq ▸ hrt) hl
  have hv := ContinuousLinearMap.ext_iff.1 h ((v, τ) : (Fin d → ℂ) × ℂ)
  refine Eq.trans ?_ hv.symm
  show mkDeriv _ _ = mkDeriv _ (L (v, τ))
  congr 1
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> rfl

variable {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg' : ∀ (p : S') (v w : ℂ), g'.inner p (Complex.I * v) (Complex.I * w) = g'.inner p v w)
  (hgf : ∀ x ∈ K₀, ∀ v w : ℂ, g'.inner (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) = g.inner x v w)

include hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hJ hχ hχI hχ0 hg' hgf in
/-- **The split path is nearly symmetric.** -/
theorem isNearlySymmetricPathFor_splitPath :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (splitNearDiagonal f hW hd K₀ K₁ V) g'
      (splitPath f hW hd χ J) := by
  refine ⟨isAlmostComplexPath_splitPath f hW hd hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hJ hχ hχI hχ0,
    fun s hs y hy u => splitPath_apply_of_mem f hW hd hf hf' hVK hJ hχ0 hs hy u,
    fun s hs p hp v w hv hw => ?_⟩
  simp only [splitNearDiagonal, mem_union, not_or, mem_compl_iff, not_not] at hp
  obtain ⟨⟨⟨x, e⟩, ⟨hxK, heK⟩, hxe⟩, hnV⟩ := hp
  have hsrc : (x, e) ∈ (splitChart f hW hd).source :=
    (mem_splitChart_source f hW hd).2 ⟨fun a ha => hK₀f (hxK a ha), hK₁W heK⟩
  have hxV : x ∉ V := fun h => hnV ⟨(x, e), ⟨⟨h, mem_univ _⟩, hsrc⟩, hxe⟩
  obtain ⟨r, rfl⟩ := mk_surjective x
  have hrinj : Function.Injective r := by
    by_contra h
    exact hxV (hV ⟨r, h, rfl⟩)
  have hrK : ∀ k, r k ∈ K₀ := fun k => hxK _ (mem_points_mk.2 ⟨k, rfl⟩)
  set p' : Fin (d + 1) → S' := Fin.cons e (fun k => f (r k)) with hp'
  have hpp : SymmetricProductSpace.mk p' = (SymmetricProductSpace.mk p :
      SymmetricProductSpace S' (d + 1)) := by
    rw [← hxe, splitChart_apply, map_mk, appendPoint_mk]
    rfl
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p' p).1 hpp
  let df : Fin d → (ℂ →L[ℝ] ℂ) := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (r k)
  have hbij : ∀ k, Function.Bijective (df k) := fun k =>
    bijective_mfderiv f hf hf' (hK₀f (hrK k))
  have hdec : ∀ z : Fin (d + 1) → ℂ, ∃ (a : Fin d → ℂ) (τ : ℂ),
      z = (Fin.cons τ (fun k => df k (a k)) : Fin (d + 1) → ℂ) ∘ σ := by
    intro z
    choose a ha using fun k : Fin d => (hbij k).2 (z (σ.symm k.succ))
    refine ⟨a, z (σ.symm 0), funext fun i => ?_⟩
    obtain ⟨i, rfl⟩ := σ.symm.surjective i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp [ha]
  obtain ⟨a, τ, rfl⟩ := hdec v
  obtain ⟨b, τ', rfl⟩ := hdec w
  have hw' : mkDeriv p' (Fin.cons τ' (fun k => df k (b k))) =
      splitPath f hW hd χ J s (splitChart f hW hd (SymmetricProductSpace.mk r, e))
        (mkDeriv p' (Fin.cons τ (fun k => df k (a k)))) := by
    rw [← mkDeriv_comp_perm σ p', ← mkDeriv_comp_perm σ p', hxe]
    exact hw
  rw [show mkDeriv p' (Fin.cons τ (fun k => df k (a k))) = _ from
      mkDeriv_cons f hW hd hf hf' hsrc a τ,
    show mkDeriv p' (Fin.cons τ' (fun k => df k (b k))) = _ from
      mkDeriv_cons f hW hd hf hf' hsrc b τ',
    splitPath_apply f hW hd hf hf' s hsrc] at hw'
  have hpair : ((mkDeriv r b, τ') : (Fin d → ℂ) × ℂ) =
      (Scaling.scaleToI (χ e) (Scaling.modelMap (J s (SymmetricProductSpace.mk r))) (mkDeriv r a),
        Complex.I * τ) := by
    have h1 := (splitDeriv_inverse f hW hd hf hf' hsrc).1
    exact (h1 _).symm.trans ((congrArg _ hw').trans (h1 _))
  obtain ⟨hb, hτ⟩ := Prod.mk.inj hpair
  have hsum : (∑ k, g'.inner ((p' ∘ σ) k)
      (Complex.I * ((Fin.cons τ (fun k => df k (a k)) : Fin (d + 1) → ℂ) ∘ σ) k : ℂ)
      (((Fin.cons τ' (fun k => df k (b k)) : Fin (d + 1) → ℂ) ∘ σ) k) : ℝ) =
      g'.inner e (Complex.I * τ : ℂ) (Complex.I * τ : ℂ) + factorArea g r a b := by
    rw [← hτ]
    refine (factorArea_comp_perm g' σ p' (Fin.cons τ (fun k => df k (a k)))
      (Fin.cons τ' (fun k => df k (b k)))).trans ?_
    rw [factorArea, Fin.sum_univ_succ, factorArea]
    refine congrArg₂ (· + ·) (by simp only [hτ, Fin.cons_zero]; rfl)
      (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Fin.cons_succ]
    exact ((congrArg (fun z : ℂ => g'.inner (f (r k)) z (df k (b k)))
      (mfderiv_mul_I f hf (hK₀f (hrK k)) (a k))).symm).trans
      (hgf (r k) (hrK k) (Complex.I * a k) (b k))
  rw [hsum, hg']
  have hnn : ∀ (q : S') (c : ℂ), 0 ≤ g'.inner q c c := fun q c => by
    by_cases hc : c = 0
    · subst hc
      exact le_of_eq (map_zero (g'.inner q (0 : ℂ))).symm
    · exact (g'.pos q c hc).le
  by_cases ha : a = 0
  · subst ha
    have hτne : τ ≠ 0 := by
      rintro rfl
      refine hv (funext fun i => ?_)
      obtain ⟨i, rfl⟩ := σ.symm.surjective i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · simp
    have hb0 : b = 0 := by
      refine (bijective_mkDeriv hrinj).1 ?_
      rw [hb]
      simp
    rw [hb0, show factorArea g r (0 : Fin d → ℂ) 0 = 0 from by
      refine Finset.sum_eq_zero fun k _ => ?_
      exact map_zero (g.inner (r k) (Complex.I * (0 : ℂ))), add_zero]
    exact g'.pos e τ hτne
  · obtain ⟨B, hs', hI', hp'', hB, hBd⟩ := Scaling.exists_form hV hg hJ hs hxV
    have h2 : 0 < factorArea g r a b :=
      hBd _ (fun c hc => Scaling.scaleToI_pos B hs' hI' hp'' hB.1 hB.2 (hχI e) hc) a b ha hb
    linarith [hnn e τ]

end Stab
end FloerAnalysis

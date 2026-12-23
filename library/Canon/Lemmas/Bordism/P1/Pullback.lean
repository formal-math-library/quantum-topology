/-
Pull-backs of p₁-structures.
-/
import Canon.Lemmas.Manifold.P1Structure

/-!
# Pull-backs of p₁-structures

A map of tangent bundles that is an orientation-preserving isomorphism on every fibre pulls
p₁-structures back, and homotopies of p₁-structures with them.  The differential of a `C¹` map
that preserves orientations is the main case.

* `Manifold.IsOrientedBundleMap o o' f ρ`: the maps `ρ x : T_x M → T_(f x) M'` are isomorphisms that
  preserve orientation and depend continuously on `x`.
* `Manifold.P1Lift.bundlePullback`, `Manifold.P1Lift.comap`: the pull-backs along such a
  map and along a `C¹` map that preserves orientation.
* `Manifold.P1Lift.homotopic_bundlePullback`, `Manifold.P1Lift.Homotopic.comap`: the
  pull-backs of homotopic p₁-structures are homotopic.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']

/-- The linear maps `ρ x : T_x M → T_(f x) M'` are isomorphisms that carry the orientation of `M`
to that of `M'`, and together they are a continuous map of tangent bundles. -/
structure IsOrientedBundleMap (o : Orientation I M) (o' : Orientation I' M') (f : M → M')
    (ρ : ∀ x, TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)) : Prop where
  continuous : Continuous fun v : TangentBundle I M =>
    (⟨f v.proj, ρ v.proj v.2⟩ : TangentBundle I' M')
  preserves : ∀ x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (f x), (∀ v, A v = ρ x v) ∧
    _root_.Orientation.reindex ℝ (TangentSpace I' (f x)) (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o'.toFun (f x)

/-- The differential of a `C¹` map that preserves orientation. -/
theorem Orientation.Preserves.isOrientedBundleMap {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f) :
    IsOrientedBundleMap o o' f fun x => (mfderiv I I' f x).toLinearMap :=
  ⟨hc.continuous_tangentMap le_rfl, hf⟩

namespace P1Lift

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E'']
  {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''} {k : ℕ}
  {f : M → M'} {ρ : ∀ x, TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)}

/-- The pull-back of a p₁-structure along a map of tangent bundles that is an
orientation-preserving isomorphism on every fibre. -/
def bundlePullback (β : P1Lift o' k) (h : IsOrientedBundleMap o o' f ρ)
    (hk : k + finrank ℝ E = 3) : P1Lift o k where
  toFun x := β.toFun (f x) ∘ₗ LinearMap.id.prodMap (ρ x)
  continuous_toFun := β.continuous_toFun.comp
    (continuous_fst.prodMk (h.continuous.comp continuous_snd))
  add_finrank := hk
  det_sign x := by
    obtain ⟨A, hA, hAo⟩ := h.preserves x
    let c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace I' (f x)) := Module.finBasis ℝ E'
    have hn : finrank ℝ E = finrank ℝ E' := A.finrank_eq
    let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
      (c.map A.symm).reindex (finCongr hn.symm)
    obtain ⟨r, hr, hiff, hdet⟩ := β.det_sign (f x) c
    have hc : c = (b.map A).reindex (finCongr hn) := by
      ext j
      simp [b]
    refine det_sign_of_basis hk _ b hr (hiff.trans ?_) ?_
    · rw [← hAo, hc, Basis.orientation_reindex, Basis.orientation_map]
      exact (Equiv.injective _).eq_iff.trans (Equiv.injective _).eq_iff
    · rw [← hdet]
      congr 1
      ext i j
      refine congrArg (fun u => β.toFun (f x) u i) ?_
      obtain ⟨j, rfl⟩ := (finCongr hk).surjective j
      refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp [stabilizedFrame]
      · have : Fin.cast β.add_finrank.symm (Fin.cast hk (Fin.natAdd k a)) =
            Fin.natAdd k (Fin.cast hn a) := rfl
        simp [stabilizedFrame, b, ← hA, this]

/-- The values of a pull-back. -/
theorem bundlePullback_toFun (β : P1Lift o' k) (h : IsOrientedBundleMap o o' f ρ)
    (hk : k + finrank ℝ E = 3) (x : M) (u : (Fin k → ℝ) × TangentSpace I x) :
    (β.bundlePullback h hk).toFun x u = β.toFun (f x) (u.1, ρ x u.2) := rfl

/-- A family of p₁-structures that is constant over the images of the boundary points pulls back to
a homotopy relative to the boundary. -/
theorem homotopic_bundlePullback (F : unitInterval → P1Lift o' k)
    (hF : Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I' M' =>
      (F q.1).toFun q.2.2.proj (q.2.1, q.2.2.2))
    (h : IsOrientedBundleMap o o' f ρ) (hk : k + finrank ℝ E = 3)
    (hb : ∀ t, ∀ x ∈ I.boundary M, (F t).toFun (f x) = (F 0).toFun (f x)) :
    ((F 0).bundlePullback h hk).Homotopic ((F 1).bundlePullback h hk) :=
  ⟨fun t => (F t).bundlePullback h hk, rfl, rfl,
    hF.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (h.continuous.comp (continuous_snd.comp continuous_snd)))),
    fun t x hx => congrArg (· ∘ₗ LinearMap.id.prodMap (ρ x)) (hb t x hx)⟩

/-- The pull-back of a p₁-structure along a `C¹` map that preserves orientation. -/
def comap (β : P1Lift o' k) (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (hk : k + finrank ℝ E = 3) : P1Lift o k :=
  β.bundlePullback (hf.isOrientedBundleMap hc) hk

/-- The values of a pull-back. -/
theorem comap_toFun (β : P1Lift o' k) (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (hk : k + finrank ℝ E = 3) (x : M) (u : (Fin k → ℝ) × TangentSpace I x) :
    (β.comap hf hc hk).toFun x u = β.toFun (f x) (u.1, mfderiv I I' f x u.2) := rfl

/-- A p₁-structure with the values of a pull-back is that pull-back. -/
theorem eq_comap {α : P1Lift o k} {β : P1Lift o' k} (hf : o.Preserves o' f)
    (hc : ContMDiff I I' 1 f)
    (h : ∀ (x : M) (u : (Fin k → ℝ) × TangentSpace I x),
      α.toFun x u = β.toFun (f x) (u.1, mfderiv I I' f x u.2)) :
    α = β.comap hf hc α.add_finrank :=
  ext_toFun (funext fun x => LinearMap.ext (h x))

/-- Homotopic p₁-structures pull back to homotopic ones, if boundary points go to boundary
points. -/
theorem Homotopic.comap {β β' : P1Lift o' k} (h : β.Homotopic β') (hf : o.Preserves o' f)
    (hc : ContMDiff I I' 1 f) (hk : k + finrank ℝ E = 3)
    (hb : ∀ x ∈ I.boundary M, f x ∈ I'.boundary M') :
    (β.comap hf hc hk).Homotopic (β'.comap hf hc hk) := by
  obtain ⟨F, rfl, rfl, hF, hFb⟩ := h
  exact homotopic_bundlePullback F hF _ hk fun t x hx => hFb t _ (hb x hx)

/-- The pull-back along the identity. -/
theorem comap_id (α : P1Lift o k) (hf : o.Preserves o id) (hc : ContMDiff I I 1 (id : M → M)) :
    α.comap hf hc α.add_finrank = α :=
  (eq_comap hf hc fun x u => by rw [mfderiv_id]; rfl).symm

/-- The pull-back along a composite is the pull-back of the pull-back. -/
theorem comap_comap {g : M' → M''} (γ : P1Lift o'' k) (hf : o.Preserves o' f)
    (hg : o'.Preserves o'' g) (hgf : o.Preserves o'' (g ∘ f)) (hfc : ContMDiff I I' 1 f)
    (hgc : ContMDiff I' I'' 1 g) (hk : k + finrank ℝ E = 3) (hk' : k + finrank ℝ E' = 3) :
    (γ.comap hg hgc hk').comap hf hfc hk = γ.comap hgf (hgc.comp hfc) hk :=
  eq_comap hgf _ fun x u => by
    rw [mfderiv_comp x (hgc.mdifferentiableAt one_ne_zero) (hfc.mdifferentiableAt one_ne_zero)]
    rfl

end P1Lift

end Manifold

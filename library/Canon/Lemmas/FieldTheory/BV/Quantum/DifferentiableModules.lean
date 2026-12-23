/-
Differentiable modules over formal series, by sheaves with a flat connection.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SmoothModules
import Canon.Lemmas.FieldTheory.DifferentiableSpace.CauchyCurve
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Connection
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Line
import Canon.Lemmas.Manifold.StructuredSubmersionSurjective

/-!
# Differentiable modules over formal series

A differentiable `ℝ[[ħ]]`-module is given by a subspace of an `ℝ[[ħ]]`-module and linear forms on
it.  The maps from manifolds to it that are smooth under the forms are a sheaf of modules over the
smooth functions.  The subspace is a differentiable module exactly when this sheaf, with the
derivatives of the maps as its flat connection and the pointwise action of series, is one in the
sense of Costello and Gwilliam.

## Main definitions and results

* `BVTheory.seriesAction`: the action of formal series on a differentiable module.
* `BVTheory.isDifferentiableSeriesModule_iff_flatConnection`: **differentiable modules are those of
  Costello and Gwilliam**.
-/

open Set DifferentiableSpace SmallSmoothManifoldCat.Sanity
open scoped Manifold ContDiff

noncomputable section

namespace BVTheory

universe v

variable {ι : Type*} {V : Type v} [AddCommGroup V] [Module ℝ V] [Module (PowerSeries ℝ) V]
  {φ : ι → V → ℝ} {S : Set V} {M : SmallSmoothManifoldCat}

section Action

variable (h : IsDifferentiableSeriesModule φ S)

/-- Smooth families of series take smooth maps to smooth maps. -/
theorem contMDiff_series_smul (c : PowerSeries (Functions M))
    (s : Sections (smoothMaps (form h.toIsConvenientOn)) M) (i : ι) :
    ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ fun p =>
      φ i (c.map (ContMDiffMap.evalRingHom p) • (value s p).1) := by
  refine contMDiff_of_charts fun e he => ?_
  refine ((isDifferentiableSeriesModule_iff_contDiff φ S).1 h).2.2.2 _
    (fun q => c.map (ContMDiffMap.evalRingHom (e q))) (fun q => (value s (e q)).1) (fun k => ?_)
    (fun q => (value s (e q)).2) (fun j => ((component j s).contMDiff.comp he).contDiff) i
  exact ((PowerSeries.coeff k c).contMDiff.comp he).contDiff

/-- Series of smooth functions act on smooth maps. -/
def act (c : PowerSeries (Functions M)) (s : Sections (smoothMaps (form h.toIsConvenientOn)) M) :
    Sections (smoothMaps (form h.toIsConvenientOn)) M :=
  ofValue (fun p => ⟨c.map (ContMDiffMap.evalRingHom p) • (value s p).1,
    h.series_smul_mem _ _ (value s p).2⟩) (contMDiff_series_smul h c s)

@[simp]
theorem value_act (c : PowerSeries (Functions M))
    (s : Sections (smoothMaps (form h.toIsConvenientOn)) M) (p : M) :
    (value (act h c s) p).1 = c.map (ContMDiffMap.evalRingHom p) • (value s p).1 := rfl

include h in
theorem form_smul_left (i : ι) (r : ℝ) (c c' : PowerSeries ℝ) {x : V} (hx : x ∈ S) :
    φ i ((r • c + c') • x) = r * φ i (c • x) + φ i (c' • x) := by
  rw [add_smul, h.map_add i _ (h.series_smul_mem _ _ hx) _ (h.series_smul_mem _ _ hx),
    PowerSeries.smul_eq_C_mul, mul_smul, h.C_smul _ _ (h.series_smul_mem _ _ hx),
    h.map_smul i _ _ (h.series_smul_mem _ _ hx)]

include h in
theorem form_smul_right (i : ι) (r : ℝ) (c : PowerSeries ℝ) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    φ i (c • (r • x + y)) = r * φ i (c • x) + φ i (c • y) := by
  rw [smul_add, h.map_add i _ (h.series_smul_mem _ _ (h.smul_mem _ _ hx)) _
    (h.series_smul_mem _ _ hy), ← h.C_smul _ _ hx, smul_comm, h.C_smul _ _
    (h.series_smul_mem _ _ hx), h.map_smul i _ _ (h.series_smul_mem _ _ hx)]

/-- The product rule for the action. -/
theorem derivative_act (X : Derivation ℝ (Functions M) (Functions M))
    (c : PowerSeries (Functions M)) (s : Sections (smoothMaps (form h.toIsConvenientOn)) M) :
    derivative (isConvenientOn_form h.toIsConvenientOn) X (act h c s) =
      act h (PowerSeries.mk fun n => X (PowerSeries.coeff n c)) s +
        act h c (derivative (isConvenientOn_form h.toIsConvenientOn) X s) := by
  refine eq_of_component (isConvenientOn_form h.toIsConvenientOn) fun i =>
    ContMDiffMap.ext fun p => ?_
  rw [component_derivative, map_add]
  obtain ⟨γ, hγ, rfl, hX⟩ := Manifold.exists_curve_of_derivation X p
  rw [hX]
  refine (ConvenientCurves.hasDerivAt_bilinear isConvenientOn_coeff h.toIsConvenientOn
    (b := fun c x => φ i (c • x)) (fun r c _ c' _ x hx => form_smul_left h i r c c' hx)
    (fun r c _ x hx y hy => form_smul_right h i r c hx hy) (fun A _ hA B hB hBb => ?_)
    (u := fun t => c.map (ContMDiffMap.evalRingHom (γ t))) (v := fun t => (value s (γ t)).1)
    (fun _ => trivial) (fun t => (value s (γ t)).2) (fun k => ?_)
    (fun j => ((component j s).contMDiff.comp hγ).contDiff)
    (a := (PowerSeries.mk fun n => X (PowerSeries.coeff n c)).map (ContMDiffMap.evalRingHom (γ 0)))
    trivial (fun k => ?_)
    (value (derivative (isConvenientOn_form h.toIsConvenientOn) X s) (γ 0)).2 fun j => ?_).deriv
  · refine (h.isScalarlyBounded_smul A hA B hB hBb i).imp fun C hC x hx y hy => ?_
    exact hC _ (mem_image2_of_mem hx hy)
  · exact ((PowerSeries.coeff k c).contMDiff.comp hγ).contDiff
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact hX (PowerSeries.coeff k c)
  · exact (DFunLike.congr_fun (component_derivative _ X s j) (γ 0)).trans (hX (component j s))

theorem act_ext {s t : Sections (smoothMaps (form h.toIsConvenientOn)) M}
    (hst : ∀ p, (value s p).1 = (value t p).1) : s = t :=
  value_ext fun p => Subtype.ext (hst p)

/-- **The action of formal series on a differentiable module** is one of differentiable vector
spaces. -/
def seriesAction : SeriesAction (differentiation (isConvenientOn_form h.toIsConvenientOn)) where
  smul M :=
    { toFun c :=
        { toFun := act h c
          map_zero' := act_ext h fun p => smul_zero _
          map_add' s t := act_ext h fun p => smul_add _ (value s p).1 (value t p).1 }
      map_one' := AddMonoidHom.ext fun s => act_ext h fun p =>
        (congrArg (· • (value s p).1) (map_one _)).trans (one_smul _ _)
      map_mul' c c' := AddMonoidHom.ext fun s => act_ext h fun p =>
        (congrArg (· • (value s p).1) (map_mul _ c c')).trans (mul_smul _ _ _)
      map_zero' := AddMonoidHom.ext fun s => act_ext h fun p =>
        (congrArg (· • (value s p).1) (map_zero _)).trans (zero_smul _ _)
      map_add' c c' := AddMonoidHom.ext fun s => act_ext h fun p =>
        (congrArg (· • (value s p).1) (map_add _ c c')).trans (add_smul _ _ _) }
  smul_C M a s := act_ext h fun p =>
    (congrArg (· • (value s p).1) (PowerSeries.map_C _ a)).trans (h.C_smul _ _ (value s p).2)
  smul_restrict f c s := act_ext h fun p => congrArg (· • (value s (f p)).1) (by
    ext n
    simp only [PowerSeries.coeff_map]
    rfl)
  nabla_smul M X c s := derivative_act h X c s

end Action

/-- **Differentiable `ℝ[[ħ]]`-modules are those of Costello and Gwilliam.**  A subspace with linear
forms is one exactly when the maps from manifolds to it that are smooth under each form, a sheaf of
modules over the smooth functions, have a flat connection that differentiates them, and formal
series act on this differentiable vector space pointwise. -/
theorem isDifferentiableSeriesModule_iff_flatConnection (φ : ι → V → ℝ) (S : Set V) :
    IsDifferentiableSeriesModule φ S ↔
      ∃ (E : Submodule ℝ V) (l : ι → Module.Dual ℝ E), (E : Set V) = S ∧ (∀ i x, l i x = φ i x) ∧
        (∀ x, (∀ i, l i x = 0) → x = 0) ∧
        ∃ (D : FlatConnection (smoothMaps l)) (A : SeriesAction D),
          (∀ M X s i, component i (D.nabla M X s) = X (component i s)) ∧
          ∀ M c s p, (value (A.smul M c s) p).1 =
            c.map (ContMDiffMap.evalRingHom p) • (value s p).1 := by
  constructor
  · intro h
    exact ⟨carrier h.toIsConvenientOn, form h.toIsConvenientOn, rfl, fun _ _ => rfl,
      fun x hx => Subtype.ext (h.eq_zero _ x.2 hx), _, seriesAction h,
      fun M X s i => component_derivative (isConvenientOn_form h.toIsConvenientOn) X s i,
      fun _ _ _ _ => rfl⟩
  · rintro ⟨E, l, rfl, hl, hz, D, A, hD, hA⟩
    have hadd (i : ι) (x y : E) : φ i (x + y) = φ i x + φ i y := by
      rw [← hl, ← hl, ← map_add, hl]
      rfl
    have hsmul (i : ι) (r : ℝ) (x : E) : φ i (r • x) = r * φ i x := by
      rw [← hl, ← smul_eq_mul, ← map_smul, hl]
      rfl
    -- smooth families over a Euclidean space are sections on a manifold of the site
    have key (n : ℕ) : ∃ N : SmallSmoothManifoldCat,
        Nonempty (Diffeomorph (𝓡 N.dim) (𝓡 n) N (EuclideanSpace ℝ (Fin n)) ∞) :=
      (StructuredManifoldSite.Sanity.exists_dim_eq_diffeomorph n).imp fun _ h => h.2
    have hE : IsConvenientOn φ (E : Set V) := by
      refine ConvenientCurves.isConvenientOn_iff_exists_deriv.2 ⟨⟨E.zero_mem,
        fun x hx y hy => E.add_mem hx hy, fun c x hx => E.smul_mem c hx,
        fun i x hx y hy => hadd i ⟨x, hx⟩ ⟨y, hy⟩, fun i r x hx => hsmul i r ⟨x, hx⟩,
        fun x hx h => congrArg Subtype.val (hz ⟨x, hx⟩ fun i => (hl i _).trans (h i))⟩,
        fun c hc hs t => ?_⟩
      obtain ⟨N, ⟨e⟩⟩ := key 1
      obtain ⟨X, hX⟩ := Manifold.exists_derivation_line e
      have hcs (i : ι) : ContMDiff (𝓡 N.dim) 𝓘(ℝ, ℝ) ∞ fun p => φ i (c (e p 0)) :=
        (hs i).contMDiff.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp e.contMDiff)
      let s : Sections (smoothMaps l) N := ofValue (fun p => ⟨c (e p 0), hc _⟩) fun i =>
        (hcs i).congr fun p => hl i _
      refine ⟨_, (value (D.nabla N X s) (e.symm (EuclideanSpace.single 0 t))).2, fun i => ?_⟩
      rw [← hl, ← component_apply, hD, hX]
      have h1 (u : ℝ) :
          component i s (e.symm (EuclideanSpace.single 0 u)) = φ i (c u) := by
        rw [component_apply, hl, value_ofValue, e.apply_symm_apply]
        simp
      simp [h1]
    refine (isDifferentiableSeriesModule_iff_contDiff φ _).2 ⟨hE, fun c x hx => ?_,
      fun r x hx => ?_, fun n c x hc hx hxs i => ?_⟩
    · let s : Sections (smoothMaps l) point := ofValue (fun _ => ⟨x, hx⟩) fun i => contMDiff_const
      have h := hA point (c.map (algebraMap ℝ (Functions point))) s default
      have h1 : (c.map (algebraMap ℝ (Functions point))).map
          (ContMDiffMap.evalRingHom (default : point)) = c := by
        ext k
        simp only [PowerSeries.coeff_map]
        rfl
      rw [h1] at h
      exact h ▸ (value (A.smul point _ s) default).2
    · let s : Sections (smoothMaps l) point := ofValue (fun _ => ⟨x, hx⟩) fun i => contMDiff_const
      have h := hA point (PowerSeries.C (algebraMap ℝ (Functions point) r)) s default
      rw [A.smul_C, PowerSeries.map_C] at h
      exact h.symm
    · obtain ⟨N, ⟨e⟩⟩ := key n
      let s : Sections (smoothMaps l) N := ofValue (fun p => ⟨x (e p), hx _⟩) fun i =>
        ((hxs i).contMDiff.comp e.contMDiff).congr fun p => hl i _
      let c' : PowerSeries (Functions N) := PowerSeries.mk fun k =>
        ⟨fun p => PowerSeries.coeff k (c (e p)), (hc k).contMDiff.comp e.contMDiff⟩
      have h1 (p : N) : c'.map (ContMDiffMap.evalRingHom p) = c (e p) := by
        ext k
        rw [PowerSeries.coeff_map]
        exact congrArg (ContMDiffMap.evalRingHom p) (PowerSeries.coeff_mk k _)
      have h2 (q : EuclideanSpace ℝ (Fin n)) :
          component i (A.smul N c' s) (e.symm q) = φ i (c q • x q) := by
        rw [component_apply, hl, hA, h1, value_ofValue, e.apply_symm_apply]
      have h3 := ((component i (A.smul N c' s)).contMDiff.comp e.symm.contMDiff).contDiff
      simpa only [Function.comp_def, h2] using h3

end BVTheory

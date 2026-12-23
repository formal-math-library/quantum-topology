/-
The currents of index one of a thin change of a contact form.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Nearby.CloseCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSolutions
import Canon.Lemmas.EmbeddedContact.Nearby.IndexOneCurves
import Canon.Lemmas.EmbeddedContact.Nearby.PositiveIndex

/-!
# Currents of a thin change are graphs

Let the curves of the currents of index one of a regular structure be given, up to translation.
After a thin change of the contact form and of the structure the currents of index one are
translates of the graphs over these curves, with the same cylinders over closed orbits.

## Main result

* `EmbeddedContact.exists_forall_exists_eq_translate`
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat Filter Function Manifold3 Set
open FarFloer.Taubes MeasureTheory Topology
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The translates of a curve and cylinders over closed orbits. -/
theorem translate_single_add_cylinderCurrent {M : Type*} (u : Parametrisation M) (q : Set M →₀ ℕ)
    (c : ℝ) : translate c (.single u.image 1 + cylinderCurrent q) =
      .single (u.shift c).image 1 + cylinderCurrent q := by
  rw [translate, Finsupp.mapDomain_add, ← translate, ← translate, translate_cylinderCurrent,
    translate, Finsupp.mapDomain_single, image_shift]

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The component of a current that is no cylinder. -/
theorem image_eq_of_apply_ne_zero {v : Parametrisation M} {S : Set (ℝ × M)} {q : Set M →₀ ℕ}
    (hq : IsOrbitSet α q) (hv : ¬ IsOrbitCylinder α v)
    (h : (.single S 1 + cylinderCurrent q : Set (ℝ × M) →₀ ℕ) v.image ≠ 0) : v.image = S := by
  by_contra h1
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, zero_add] at h
  classical
  obtain ⟨C, hC, h2⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h))
  exact hv ⟨C, hq C hC, h2.symm⟩

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  [T2Space M] [CompactSpace M]
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {E : TangentBundle (𝓡 3) M → M} {L : ℝ}
  {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ} {r₀ K : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The currents of index one** of a thin change are graphs. -/
theorem exists_forall_exists_eq_translate (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n) (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hΨγ : ∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L)
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t))
    (hB0 : ∀ i t, B i (0, t) = hessian (H i) t) (hr₀ : 0 < r₀)
    (hG : ∀ i, HasNormalDiscs (tubeStructure (complexStructure α J) (Ψ i)) (T i) r₀ K (G i))
    (hE : IsLocalAddition E) {κ : Type*} [Finite κ]
    (C : κ → RegularCurve α J) (h0 : ∀ k, ¬ IsOrbitCylinder α (C k).curve)
    {z₀ : ∀ k, (C k).curve.Domain} {θ : κ → ℂ → ℂ}
    (hθ : ∀ k, ContDiff ℝ ∞ (θ k) ∧ HasCompactSupport (θ k) ∧ tsupport (θ k) ⊆
      (chartAt ℂ (z₀ k)).target ∩ (chartAt ℂ (z₀ k)).symm ⁻¹' (C k).curve.interior ∧
      chartPairing (z₀ k) (θ k)
        (fun z => normalQuotient α J (C k).curve (C k).frame z (1, 0)) ≠ 0)
    (hθ' : ∀ k (f : (C k).curve.Domain → ℂ), ContinuousOn f (C k).curve.interior →
      ∫ z : surface (C k).curve, ((C k).weight z * f z).re
        ∂(surfaceMetric (C k).isFramedCurve.isSurfaceField).volume = chartPairing (z₀ k) (θ k) f)
    {q : κ → Set M →₀ ℕ} {p m : Set M →₀ ℕ} (hp : IsAdmissibleOrbitSet α p)
    (hm : IsAdmissibleOrbitSet α m) (hpL : action α p < L)
    (hC : ∀ k, HasECHIndex α J p m (.single (C k).curve.image 1 + cylinderCurrent (q k)) 1)
    (hall : ∀ 𝒟 : Set (ℝ × M) →₀ ℕ, HasECHIndex α J p m 𝒟 1 →
      ∃ k c, 𝒟 = translate c (.single (C k).curve.image 1 + cylinderCurrent (q k))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X' : M → ℝ × Space →L[ℝ] ℝ × Space),
      IsThinChange o α J L T Ψ B G r₀ K δ α' X' → ∀ (f : ∀ k, (C k).curve.Domain → ℂ),
      (∀ k, IsOnlySolution (C k).isFramedCurve.isSurfaceField (C k).weight r
        (graphTerm α J X' E (C k).curve (C k).frame (C k).field) (f k)) →
      ∀ 𝒞 : Set (ℝ × M) →₀ ℕ, HasTamedIndex α J α' X' p m 𝒞 1 → ∃ k c, 𝒞 =
        translate c (.single ((C k).graph E (f k)).image 1 + cylinderCurrent (q k)) := by
  by_contra hcon
  choose P N hPN using fun k => Parametrisation.exists_hasEnds (α := α) (u := (C k).curve)
    (C k).isFramedCurve.isCurve.2.2.2.2.2.2.1
  have hq k := (hC k).eq_add hα hn he hreg (C k).isFramedCurve.isCurve (h0 k) (hPN k)
  have hiff := eventually_all.2 fun k =>
    exists_forall_isTermSolution_iff hα hn hJ hE (C k).isFramedCurve
  refine hcon ?_
  clear hcon
  filter_upwards [hiff, self_mem_nhdsWithin] with r hiff hr
  by_contra hcon
  obtain ⟨δ₀, hδ₀, h1⟩ := exists_forall_isCarried hα hJ hΨ hΨγ hL hd hB hB0 hr₀ hG hn he hreg hE
    (fun k => (C k).isFramedCurve) hθ hr hp hm hpL fun 𝒟 v h𝒟 hv hv0 hv𝒟 => by
      obtain ⟨k, c, rfl⟩ := hall 𝒟 h𝒟
      rw [translate_single_add_cylinderCurrent] at hv𝒟
      exact ⟨k, c, image_eq_of_apply_ne_zero (hq k).2.1 hv0 hv𝒟⟩
  refine hcon ?_
  clear hcon
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ α' X' h f hf 𝒞 h𝒞
  by_contra hcon
  rcases h1 δ hδ α' X' h 𝒞 1 le_rfl h𝒞 with ⟨rfl, rfl⟩ |
    ⟨k, q', v, c, g, φ, hv, rfl, hI, hg, hgr, hgθ, hφ, hφ'⟩
  · exact absurd rfl (h𝒞.ne_one hα hn hJ he hreg h.isContactForm h.isTamedStructure
      h.isReebOrbit_iff fun C => exists_isReebOrbit_lt hα hp.1 hpL)
  obtain rfl : q' = q k := add_left_cancel ((hI.eq_add hα hn he hreg (C k).isFramedCurve.isCurve
    (h0 k) (hPN k)).2.2.2.1.symm.trans (hq k).2.2.2.1)
  have h2 := hiff k X' g (fun x w => h.isTamedStructure.apply_apply x w) hg hgr
  have : T1Space (moved E (C k).curve (frameSection α J (C k).curve (C k).frame g ())).Domain :=
    inferInstanceAs (T1Space (C k).curve.Domain)
  have h3 := (hf k).eq_of_isTermSolution g (h2.1.1 (hφ'.hasComplexPlanes (hv.shift c) h2.2)) hgr
    ((hθ' k g hg.continuousOn).trans hgθ)
  have h4 : ((C k).graph E (f k)).image = (v.shift c).image := by
    rw [hφ'.image_eq hφ]
    refine image_congr fun z hz => ?_
    have h5 : frameSection α J (C k).curve (C k).frame (f k) () z =
        frameSection α J (C k).curve (C k).frame g () z :=
      congrArg (complexLine α J ((C k).curve.map z).2 ((C k).frame z)) (h3 z hz).symm
    change ((((C k).curve.map z).1 + _, E ⟨((C k).curve.map z).2, _⟩) : ℝ × M) = (_, E ⟨_, _⟩)
    rw [h5]
  refine hcon ⟨k, -c, ?_⟩
  rw [translate_single_add_cylinderCurrent, image_shift, h4, image_shift, image_image]
  simp

end EmbeddedContact

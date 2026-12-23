/-
Tests for the preferred closure of a knot exterior.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.Exists
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.Genus
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.OneAnnulus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AttachedProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertPreferred
import Canon.Models.GaugeAnalysis.PreferredClosure.GenusTwoClosure
import Canon.Models.GaugeAnalysis.PreferredClosure.NotPreferred
import Canon.Sutured.KnotClosure.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for the preferred closure of a knot exterior

Every knot has a preferred closure, and a preferred closure has genus one.  The closed manifold of
the source, the exterior with the product of a punctured torus and a circle attached, is one, with
the Seifert surface capped off by the punctured torus; on the exterior the dual class is always that
of the Seifert surfaces.  The great circle's closure is the three-torus; regluing that by a double
Dehn twist, or closing up with an auxiliary surface of genus one, gives closures that are not
preferred.  A circle is not freely homotopic in itself to a point, as it is in the plane.
-/

noncomputable section

namespace GaugeAnalysis.KnotHomologySanity

open scoped Manifold ContDiff Topology
open Set Topology
open FurtherProofs

/-- Example. The three-torus closing the exterior of the great circle is the preferred closure. -/
theorem isPreferredClosure_greatCircle :
    IsPreferredClosure Sutured.KnotClosureSanity.greatCircle := by
  refine ⟨rfl, fun i => ?_, Sutured.KnotClosureSanity.greatCircle.isSeifertCapping,
    Sutured.KnotClosureSanity.greatCircle.isKnotExterior⟩
  have e : ∀ z : Circle,
      Sutured.EuclideanTorus.torusClosure.inclM (Sutured.SolidTorus.sutures.collar i (z, -1)) =
        Sutured.EuclideanTorus.torusClosure.inclM (Sutured.SolidTorus.sutures.collar i (z, 1)) := by
    intro z
    change Sutured.EuclideanTorus.toTorus (Sutured.SolidTorus.inclM _) =
      Sutured.EuclideanTorus.toTorus (Sutured.SolidTorus.inclM _)
    obtain ⟨a1, a2⟩ := Sutured.SolidTorus.coords_collar i z (t := (-1 : ℝ)) (by norm_num)
    obtain ⟨b1, b2⟩ := Sutured.SolidTorus.coords_collar i z (t := (1 : ℝ)) (by norm_num)
    simp only [Sutured.SolidTorus.inclM]
    erw [a1, a2, b1, b2, Sutured.SolidTorus.longitude_collar]
    rw [Sutured.Test.exp_pi_mul_eq_exp_pi (σ := -1) (by norm_num),
      Sutured.Test.exp_pi_mul_eq_exp_pi (σ := 1) (by norm_num)]
  refine ⟨⟨fun p => Sutured.EuclideanTorus.torusClosure.inclM
    (Sutured.SolidTorus.sutures.collar i (p.2, 1)), ?_⟩, ?_, fun z => rfl, fun z => (e z).symm⟩
  · exact Sutured.EuclideanTorus.torusClosure.inclM.continuous.comp
      ((Sutured.SolidTorus.sutures.collar i).contMDiff.continuous.comp
        (continuous_snd.prodMk continuous_const))
  · rintro _ ⟨p, rfl⟩
    exact Or.inl ⟨_, (Sutured.SolidTorus.sutures.mem_rPlus_iff i _).2 le_rfl, rfl⟩

/-- Example. The great circle is preferably closed by an annulus, an auxiliary surface of genus
zero. -/
theorem exists_isPreferredClosure_annulus :
    ∃ G : Sutured.KnotClosure Knot.SphereTube.greatCircle,
      G.closure.genusT = 0 ∧ IsPreferredClosure G :=
  ⟨Sutured.KnotClosureSanity.greatCircle, rfl, isPreferredClosure_greatCircle⟩

/-- Example. Every knot has a preferred closure, of genus one. -/
theorem exists_isPreferredClosure
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ G : Sutured.KnotClosure K, G.closure.genus = 1 ∧ IsPreferredClosure G :=
  PreferredClosure.exists_isPreferredClosure K

/-- Non-example. The closure of the great circle with the bottom torus reglued by a double Dehn
twist has an annulus as auxiliary surface and genus one, and is not preferred. -/
theorem exists_not_isPreferredClosure :
    ∃ G : Sutured.KnotClosure Knot.SphereTube.greatCircle,
      G.closure.genusT = 0 ∧ G.closure.genus = 1 ∧ ¬ IsPreferredClosure G :=
  PreferredClosure.exists_not_isPreferredClosure

/-- Computed value. The closure of a knot has two annuli, so the condition on the meridians of a
preferred closure is about two pairs of loops. -/
theorem numAnnuli_eq_two
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (G : Sutured.KnotClosure K) : G.sutures.numAnnuli = 2 :=
  (Sutured.KnotClosureSanity.knot_position G 0).2.2

/-- Property. The auxiliary surface of a preferred closure is of the type of an annulus: genus zero,
two boundary circles and no punctures. -/
theorem isOfType_of_isPreferredClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Sutured.KnotClosure K} (h : IsPreferredClosure G) :
    Surface.IsOfType G.closure.T 0 2 0 :=
  (congrArg₂ (fun g n => Surface.IsOfType G.closure.T g n 0) h.1 (numAnnuli_eq_two G)).mp
    G.closure.isOfType

/-- Non-example. The great circle has a closure of genus two that keeps the meridian and caps the
Seifert surface; it is not preferred, its auxiliary surface being no annulus. -/
theorem exists_genusTwo_not_isPreferredClosure :
    ∃ G : Sutured.KnotClosure Knot.SphereTube.greatCircle,
      G.closure.genus = 2 ∧ G.closure.genusT ≠ 0 ∧ (∀ i, LoopsHomotopicIn G.closure.surface
        (fun z => G.closure.inclM (G.sutures.collar i (z, 1)))
        fun z => G.closure.inclM (G.sutures.collar i (z, -1))) ∧ ¬ IsPreferredClosure G :=
  let ⟨G, h0, h2, hh, _⟩ := GenusTwoModel.exists_genusT_ne_zero
  ⟨G, h2, h0, hh, fun h => h0 h.1⟩

/-- Property. The surface of a preferred closure is a torus, as the source says of `ν × S¹`: it has
genus one, the genus of a closure of a knot exterior being one more than that of the auxiliary
surface. -/
theorem genus_of_isPreferredClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Sutured.KnotClosure K} (h : IsPreferredClosure G) : G.closure.genus = 1 :=
  PreferredClosure.genus_eq_one h

/-- Property. A knot with a preferred closure bounds a surface: its Seifert surface is capped off in
the closure.  A circle factor of the three-torus bounds none, so no closure of it is preferred,
though an annulus closes up its exterior and keeps the meridian. -/
theorem isSeifertSurface_of_isPreferredClosure {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1}
    {oZ : Manifold.Orientation (𝓡 3) Z} {G : Sutured.KnotClosure K oZ}
    (h : IsPreferredClosure G) : Knot.IsSeifertSurface K G.seifertSurface :=
  let ⟨_, _, _, ⟨⟨_, hF⟩, _⟩, _⟩ := h.2.2.1
  hF

/-- Property. Keeping the meridian is one condition: with an annulus as auxiliary surface the
edges of one annulus are homotopic once those of the other are. -/
theorem isPreferredClosure_iff_exists
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (G : Sutured.KnotClosure K) :
    IsPreferredClosure G ↔ G.closure.genusT = 0 ∧ (∃ i, LoopsHomotopicIn G.closure.surface
      (fun z => G.closure.inclM (G.sutures.collar i (z, 1)))
      fun z => G.closure.inclM (G.sutures.collar i (z, -1))) ∧
      G.closure.IsSeifertCapping K G.inclusion G.seifertSurface G.cappedDual :=
  PreferredClosure.isPreferredClosure_iff_exists G

/-- Computed value. Both edges of an annulus are sent to loops in the surface of the closure, so
the homotopy of a preferred closure has its ends there. -/
theorem edges_mem_surface
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (G : Sutured.KnotClosure K) (i : Fin G.sutures.numAnnuli) (z : Circle) :
    G.closure.inclM (G.sutures.collar i (z, 1)) ∈ G.closure.surface ∧
      G.closure.inclM (G.sutures.collar i (z, -1)) ∈ G.closure.surface := by
  refine ⟨Or.inl ⟨_, (G.sutures.mem_rPlus_iff i _).2 le_rfl, rfl⟩, ?_⟩
  rw [Sutured.SuturedManifold.Closure.surface, G.closure.top_eq_bottom]
  exact Or.inl ⟨_, (G.sutures.mem_rMinus_iff i _).2 le_rfl, rfl⟩

/-- Example. The closed manifold of the source: every knot has a preferred closure that consists of
the exterior of the knot and of `S × S¹`, for a surface `S` of genus one with one boundary circle.
The circles `{p} × S¹` are attached to meridians and the boundary of `S` to the longitudes, which
are those of the Seifert surface.  The closed surface is the Seifert surface together with `S`. -/
theorem exists_isPreferredClosure_attached
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (G : Sutured.KnotClosure K) (T : Knot.Tube K) (S : Set (Circle × Circle)) (δ : Circle → S)
      (i : T.exterior → G.Y) (k : S × Circle → G.Y),
      IsPreferredClosure G ∧ Surface.IsOfType S 1 1 0 ∧ range δ = TopManifold.boundary 2 S ∧
        IsEmbedding i ∧ (∀ x h, G.closure.inclM x = i ⟨G.inclusion x, h⟩) ∧ IsEmbedding k ∧
        range i ∪ range k = univ ∧ range i ∩ range k = k '' (range δ ×ˢ univ) ∧
        (∀ t (z : Circle) h, i ⟨T 0 (t, z), h⟩ = k (δ (Circle.exp t), z)) ∧
        {y | G.cappedDual y = 1} = i '' {y | y.1 ∈ G.seifertSurface} ∪ range fun x => k (x, 1) := by
  obtain ⟨T, F, δ, θ, h⟩ := InstantonKnot.exists_isSeifertMap K
  exact ⟨InstantonKnot.seifertClosure h, _, _, InstantonKnot.puncturedTorusCircle,
    InstantonKnot.thinExterior T, InstantonKnot.attachedProduct T,
    InstantonKnot.isPreferredClosure_seifertClosure h, InstantonKnot.isOfType_puncturedTorus,
    InstantonKnot.range_puncturedTorusCircle, InstantonKnot.isEmbedding_thinExterior T,
    fun x hx => InstantonKnot.inclM_eq_thinExterior T x hx,
    (InstantonKnot.isClosedEmbedding_attachedProduct T).isEmbedding,
    InstantonKnot.range_thinExterior_union T, InstantonKnot.range_thinExterior_inter T,
    InstantonKnot.thinExterior_apply T, h.setOf_cappedDual_eq_union⟩

/-- Computed value. There the closed surface has genus one more than the Seifert surface, as the
source says for knots. -/
theorem exists_isPreferredClosure_genus
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ G : Sutured.KnotClosure K, IsPreferredClosure G ∧
      ∀ g, Surface.IsOfType G.seifertSurface g 1 0 →
        Surface.IsOfType {y | G.cappedDual y = 1} (g + 1) 0 0 :=
  let ⟨_, _, _, _, h⟩ := InstantonKnot.exists_isSeifertMap K
  ⟨InstantonKnot.seifertClosure h, InstantonKnot.isPreferredClosure_seifertClosure h,
    fun _ => h.isOfType_cappedDual⟩

/-- Property. The class of the closed surface extends one class of the exterior, that of the Seifert
surfaces: on the exterior of a knot the dual functions of two preferred closures differ by a
continuous angle. -/
theorem exists_angle_of_isPreferredClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G G' : Sutured.KnotClosure K} (h : IsPreferredClosure G) (h' : IsPreferredClosure G')
    (e : G.M ≃ₜ G'.M) (he : ∀ x, G'.inclusion (e x) = G.inclusion x) :
    ∃ f : G.M → ℝ, Continuous f ∧ ∀ x, G'.cappedDual (G'.closure.inclM (e x)) =
      G.cappedDual (G.closure.inclM x) * Complex.exp (f x * Complex.I) := by
  obtain ⟨T, -, ⟨hr, hT⟩, -, -, ⟨hs, hn, -⟩, ht⟩ := h.2.2.1
  obtain ⟨T', -, ⟨hr', hT'⟩, -, -, ⟨hs', hn', -⟩, ht'⟩ := h'.2.2.1
  obtain ⟨-, hi', -⟩ := h'.2.2.2
  obtain ⟨f, hf, hfe⟩ := InstantonKnot.sameClassOn_comp_of_turnsPositively (μ := e)
    (Ξ := .refl (𝓡 3) _ ∞) (Manifold.Orientation.Preserves.id _) (fun _ => rfl) he hi' hT hT' hr hr'
    (hs.continuous.comp G.closure.inclM.continuous) (fun _ => hn _)
    (hs'.continuous.comp G'.closure.inclM.continuous) (fun _ => hn' _) ht ht'
  exact ⟨f, continuousOn_univ.1 hf, fun x => hfe x trivial⟩

/-- The loop of the unit circle in the plane. -/
def unitLoop : Circle → ℂ := fun z => z

/-- Example. In the plane the unit circle is freely homotopic to a point. -/
theorem loopsHomotopicIn_plane : LoopsHomotopicIn (univ : Set ℂ) unitLoop fun _ => 1 :=
  ⟨⟨fun p => ((1 : ℝ) - p.1) • (p.2 : ℂ) + (p.1 : ℝ) • (1 : ℂ), by fun_prop⟩, subset_univ _,
    fun z => by simp [unitLoop], fun z => by simp⟩

/-- Non-example. Inside the unit circle it is not. -/
theorem not_loopsHomotopicIn_circle :
    ¬ LoopsHomotopicIn (Metric.sphere (0 : ℂ) 1) unitLoop fun _ => 1 := by
  rintro ⟨F, hF, h0, h1⟩
  let G : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => ⟨F (p.1, Circle.exp (2 * Real.pi * p.2)),
      hF ⟨(p.1, Circle.exp (2 * Real.pi * p.2)), rfl⟩⟩, by fun_prop⟩
  have hcov := Circle.isCoveringMap_exp
  have g0 : ∀ s, G (0, s) = Circle.exp (2 * Real.pi * s) := fun s =>
    Subtype.ext (h0 (Circle.exp (2 * Real.pi * s)))
  let L := hcov.liftHomotopy G ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ g0
  have hl : ∀ p, Circle.exp (L p) = G p := fun p =>
    congrFun (hcov.liftHomotopy_lifts G _ g0) p
  have hz : ∀ s, L (0, s) = 2 * Real.pi * s := fun s => hcov.liftHomotopy_zero G _ g0 s
  have hloop : ∀ r, G (r, 1) = G (r, 0) := fun r => Subtype.ext (by
    change F (r, Circle.exp (2 * Real.pi * ((1 : unitInterval) : ℝ))) =
      F (r, Circle.exp (2 * Real.pi * ((0 : unitInterval) : ℝ)))
    simp)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ r, L (r, 1) - L (r, 0) = k * (2 * Real.pi) := by
    refine ⟨1, fun r => ?_⟩
    have hd : ∀ r, ∃ k : ℤ, L (r, 1) - L (r, 0) = k * (2 * Real.pi) := fun r => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hl (r, 1)).trans ((hloop r).trans (hl (r, 0)).symm))
      exact ⟨k, by linarith⟩
    choose k hk using hd
    have hc : Continuous fun r => (k r : ℝ) := by
      have : (fun r => (k r : ℝ)) = fun r => (L (r, 1) - L (r, 0)) / (2 * Real.pi) :=
        funext fun r => by rw [hk r]; field_simp
      rw [this]
      fun_prop
    have hk' : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
    have he := PreconnectedSpace.constant inferInstance hk' (x := r) (y := 0)
    have h00 := hk 0
    rw [hz 1, hz 0] at h00
    have : (k 0 : ℝ) = 1 := mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) (by
      rw [← h00]; simp)
    rw [hk r, he, this]
    simp
  have g1 : ∀ s, G (1, s) = 1 := fun s =>
    Subtype.ext (h1 (Circle.exp (2 * Real.pi * s)))
  choose m hm using fun s => Circle.exp_eq_one.1 ((hl (1, s)).trans (g1 s))
  have hc : Continuous fun s => (m s : ℝ) := by
    have : (fun s => (m s : ℝ)) = fun s => L (1, s) / (2 * Real.pi) :=
      funext fun s => by rw [hm s]; field_simp
    rw [this]
    fun_prop
  have he := PreconnectedSpace.constant inferInstance
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc) (x := (1 : unitInterval))
    (y := 0)
  have h := hk 1
  rw [hm 1, hm 0, he, sub_self] at h
  have hk0 : (k : ℝ) = 0 :=
    (mul_eq_zero.1 h.symm).resolve_right (by positivity)
  have h00 := hk 0
  rw [hz 1, hz 0, hk0] at h00
  simp [Real.pi_ne_zero] at h00

end GaugeAnalysis.KnotHomologySanity

end

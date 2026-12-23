/-
Tests for the glueing of marked surfaces.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.GlueingHomeomorph
import Canon.Lemmas.Bordism.GlueingSecondSide
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.Bordism.SphereTorus.SeamRigidity
import Canon.Lemmas.Bordism.SphereTorus.NegatedSeam
import Canon.Lemmas.Bordism.IntegralLagrangianTorus
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Tests for the glueing of marked surfaces

General facts on glueing data: the collapse sends exactly the seam to the first point, the
glueing has two marked points fewer than the surface, and the classes of the induced Lagrangian
subgroup vanish along the seam, the dual form of the statement that the class of the seam
belongs to `L_c`.  Two glueings of the same marked surface, at the same pair and by the same
map, are related by exactly one bijection which matches the seams and the collapses, and this
bijection is a homeomorphism.  It matches the marked points, their rays and the Lagrangian
subgroups, and off the seams it is smooth with its inverse and preserves the orientation.  At
the seam the smooth structure is that of the blow-up: the collapse extends smoothly across the
seam from the side of the first point, and from that of the second.

The example is the sphere marked at its two poles, glued to the torus `ℝ² / ℤ²` by the collapse
of the circle `t = 0`: the torus with the Lagrangian subgroup spanned by the first winding class
is the glueing exactly when the ray at the south pole is the one which the glueing map
assigns to the ray at the north pole.  For glueing data with this collapse the seam, the
marked points, their rays and the Lagrangian subgroup are forced, and such data exist exactly
when the marked points and rays of the torus are those of the sphere.
-/

namespace BordismB.MarkedGlueingSanity

open scoped Manifold ContDiff
open Manifold AlgebraicTopology MarkedSurface SphereTorus

section General

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The collapse sends exactly the points of the seam to the first point. -/
theorem collapse_eq_left_iff (G : S.Glueing p q c S') (y : S'.surface.carrier) :
    G.collapse y = p ↔ y ∈ Set.range G.seam :=
  (G.mem_range_seam_iff y).symm

/-- The marked points of a glueing are the marked points of the surface other than the two
points of the glueing: there are two fewer. -/
theorem card_points_add_two (G : S.Glueing p q c S') :
    S'.points.card + 2 = S.points.card := by
  classical
  have himg : S'.points.image G.collapse =
      (S.points.erase (p : S.surface.carrier)).erase (q : S.surface.carrier) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy1, hy2⟩ := (G.mem_points_iff y).1 hy
      have h := G.bijOn_collapse.mapsTo hy1
      exact ⟨fun h' => h (by rw [h']; exact Set.mem_insert_of_mem _ rfl),
        fun h' => h (by rw [h']; exact Set.mem_insert _ _), hy2⟩
    · rintro ⟨hxq, hxp, hx⟩
      obtain ⟨y, hy, rfl⟩ := G.bijOn_collapse.surjOn
        (show x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set S.surface.carrier)
          from fun h => h.elim hxp hxq)
      exact ⟨y, (G.mem_points_iff y).2 ⟨hy, hx⟩, rfl⟩
  have hinj : Set.InjOn G.collapse (S'.points : Set S'.surface.carrier) := fun y hy y' hy' h =>
    G.bijOn_collapse.injOn ((G.mem_points_iff y).1 hy).1 ((G.mem_points_iff y').1 hy').1 h
  have hcard := Finset.card_image_of_injOn hinj
  have hq : (q : S.surface.carrier) ∈ S.points.erase (p : S.surface.carrier) :=
    Finset.mem_erase.2 ⟨fun h => G.isGlueingMap.1 (Subtype.ext h.symm), q.2⟩
  have hpos := Finset.card_pos.2 ⟨_, hq⟩
  rw [himg, Finset.card_erase_of_mem hq] at hcard
  rw [Finset.card_erase_of_mem p.2] at hcard hpos
  omega

/-- A marked surface is not a glueing of itself. -/
theorem not_isGlueing_self (S : MarkedSurface) (p q : S.points)
    (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))) :
    ¬ S.IsGlueing p q c S := fun ⟨G⟩ => by
  have h := card_points_add_two G
  omega

/-- Classes of the induced Lagrangian subgroup, pulled back along a map into the glued surface
whose composite with the collapse is continuous, are pull-backs of classes of the Lagrangian
subgroup of the surface. -/
theorem map_lagrangian_le (G : S.Glueing p q c S') {X : Type} [TopologicalSpace X]
    (f : C(X, S'.surface.carrier)) (g : C(X, S.surface.carrier))
    (hfg : ∀ x, G.collapse (f x) = g x) :
    S'.lagrangian.map (singularCohomologyB.map ℤ ℤ 1 f) ≤
      S.lagrangian.map (singularCohomologyB.map ℤ ℤ 1 g) := by
  rw [G.lagrangian_eq]
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b, hb, ?_⟩
  have h1 := LinearMap.congr_fun
    (singularCohomologyB.map_comp ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) g) b
  have h2 := LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 1
    (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
      C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) f) b
  have h3 : (pinchMap (p : S.surface.carrier) q).comp g =
      (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
        C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)).comp f :=
    ContinuousMap.ext fun x => congrArg (pinchMap (p : S.surface.carrier) q) (hfg x).symm
  rw [h3] at h1
  exact h1.symm.trans h2

/-- **The class of the seam belongs to `L_c`**, in the dual form: the classes of the Lagrangian
subgroup of a glueing, given in `H¹`, vanish along every map into the seam. -/
theorem map_eq_zero_of_mem_lagrangian (G : S.Glueing p q c S') {X : Type} [TopologicalSpace X]
    (f : C(X, S'.surface.carrier)) (hf : ∀ x, f x ∈ Set.range G.seam)
    {a : singularCohomologyB ℤ S'.surface.carrier ℤ 1} (ha : a ∈ S'.lagrangian) :
    singularCohomologyB.map ℤ ℤ 1 f a = 0 := by
  obtain ⟨b, -, hb⟩ := map_lagrangian_le G f (ContinuousMap.const X (p : S.surface.carrier))
    (fun x => (collapse_eq_left_iff G (f x)).2 (hf x)) ⟨a, ha, rfl⟩
  rw [← hb, singularCohomologyB.map_const ℤ ℤ one_ne_zero]
  rfl

/-- The relation is the existence of glueing data. -/
theorem isGlueing_iff_nonempty : S.IsGlueing p q c S' ↔ Nonempty (S.Glueing p q c S') :=
  Iff.rfl

/-- The surface of a glueing is, as a set, the circle of rays at the first point together with
the complement of the two points: the seam and the inverse of the collapse off the seam. -/
theorem exists_equiv_sum (G : S.Glueing p q c S') :
    ∃ e : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) ⊕
        ↥({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set S.surface.carrier) ≃
          S'.surface.carrier,
      (∀ u, e (Sum.inl u) = G.seam u) ∧
        ∀ x, e (Sum.inr x) ∉ Set.range G.seam ∧ G.collapse (e (Sum.inr x)) = x := by
  classical
  refine ⟨(Equiv.sumCongr (Equiv.ofInjective G.seam G.injective_seam)
    (Set.BijOn.equiv G.collapse G.bijOn_collapse).symm).trans
      (Equiv.Set.sumCompl (Set.range G.seam)), fun u => rfl, fun x => ⟨?_, ?_⟩⟩
  · exact ((Set.BijOn.equiv G.collapse G.bijOn_collapse).symm x).2
  · exact congrArg Subtype.val ((Set.BijOn.equiv G.collapse G.bijOn_collapse).apply_symm_apply x)

/-- **The glueing is determined as a set with its seam and its collapse**: between the
surfaces of two glueings of the same marked surface, at the same pair and by the same map, there
is exactly one bijection which matches the seams and the collapses. -/
theorem existsUnique_equiv {S₁ S₂ : MarkedSurface} (G₁ : S.Glueing p q c S₁)
    (G₂ : S.Glueing p q c S₂) :
    ∃! h : S₁.surface.carrier ≃ S₂.surface.carrier,
      (∀ u, h (G₁.seam u) = G₂.seam u) ∧ ∀ y, G₂.collapse (h y) = G₁.collapse y := by
  obtain ⟨e₁, h₁s, h₁c⟩ := exists_equiv_sum G₁
  obtain ⟨e₂, h₂s, h₂c⟩ := exists_equiv_sum G₂
  refine ⟨e₁.symm.trans e₂, ⟨fun u => ?_, fun y => ?_⟩, fun h' ⟨hs, hc⟩ => ?_⟩
  · rw [Equiv.trans_apply, ← h₁s u, Equiv.symm_apply_apply, h₂s]
  · obtain ⟨m, rfl⟩ := e₁.surjective y
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases m with
    | inl u => rw [h₁s, h₂s, G₁.collapse_seam, G₂.collapse_seam]
    | inr x => rw [(h₂c x).2, (h₁c x).2]
  · ext y
    obtain ⟨m, rfl⟩ := e₁.surjective y
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases m with
    | inl u => rw [h₁s, hs, h₂s]
    | inr x =>
      have hx : G₂.collapse (h' (e₁ (Sum.inr x))) = x := by rw [hc, (h₁c x).2]
      have hnot : h' (e₁ (Sum.inr x)) ∉ Set.range G₂.seam := fun hmem => by
        rw [← collapse_eq_left_iff G₂, hx] at hmem
        exact x.2 (by rw [hmem]; exact Set.mem_insert _ _)
      exact G₂.bijOn_collapse.injOn hnot (h₂c x).1 (hx.trans (h₂c x).2.symm)

/-- **The glueing is determined up to a unique homeomorphism**: between the surfaces of two
glueings of the same marked surface, at the same pair and by the same map, there is exactly one
homeomorphism which matches the seams and the collapses; it is the bijection above. -/
theorem existsUnique_homeomorph {S₁ S₂ : MarkedSurface} (G₁ : S.Glueing p q c S₁)
    (G₂ : S.Glueing p q c S₂) :
    ∃! h : S₁.surface.carrier ≃ₜ S₂.surface.carrier,
      (∀ u, h (G₁.seam u) = G₂.seam u) ∧ ∀ y, G₂.collapse (h y) = G₁.collapse y := by
  obtain ⟨e, ⟨hs, hc⟩, huniq⟩ := existsUnique_equiv G₁ G₂
  have hs' : ∀ u, e.symm (G₂.seam u) = G₁.seam u := fun u => by
    rw [← hs u, e.symm_apply_apply]
  have hc' : ∀ z, G₁.collapse (e.symm z) = G₂.collapse z := fun z => by
    rw [← hc (e.symm z), e.apply_symm_apply]
  refine ⟨⟨e, G₁.continuous_of_collapse_eq G₂ hs hc, G₂.continuous_of_collapse_eq G₁ hs' hc'⟩,
    ⟨hs, hc⟩, fun h' hh' => ?_⟩
  exact Homeomorph.toEquiv_injective (huniq h'.toEquiv hh')

/-- The bijection between two glueings which matches the seams and the collapses matches the
marked points. -/
theorem mem_points_iff_of_equiv {S₁ S₂ : MarkedSurface} (G₁ : S.Glueing p q c S₁)
    (G₂ : S.Glueing p q c S₂) (h : S₁.surface.carrier ≃ S₂.surface.carrier)
    (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y) (y : S₁.surface.carrier) :
    h y ∈ S₂.points ↔ y ∈ S₁.points := by
  rw [G₁.mem_points_iff, G₂.mem_points_iff, ← collapse_eq_left_iff G₁, ← collapse_eq_left_iff G₂,
    hc]

/-- **The glueing is determined off the seam as an oriented smooth surface**: a bijection
between the surfaces of two glueings which matches the collapses is smooth at every point off
the seam, its inverse is smooth at the image of the point, and its differential there is
invertible and carries the orientation of the first glueing to that of the second. -/
theorem contMDiffAt_equiv_of_collapse_eq {S₁ S₂ : MarkedSurface} (G₁ : S.Glueing p q c S₁)
    (G₂ : S.Glueing p q c S₂) (h : S₁.surface.carrier ≃ S₂.surface.carrier)
    (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y) {y : S₁.surface.carrier}
    (hy : y ∉ Set.range G₁.seam) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ h y ∧ ContMDiffAt (𝓡 2) (𝓡 2) ∞ h.symm (h y) ∧
      S₁.surface.orientation.PreservesAt S₂.surface.orientation h y :=
  ⟨G₁.contMDiffAt_of_collapse_eq G₂ hc hy,
    G₂.contMDiffAt_of_collapse_eq G₁ (fun z => by rw [← hc (h.symm z), h.apply_symm_apply])
      (G₁.notMem_range_seam_of_collapse_eq G₂ (hc y) hy),
    G₁.preservesAt_of_collapse_eq G₂ hc hy⟩

/-- **The rays of the glueing are determined**: the differential of a map between the surfaces
of two glueings which matches the collapses carries the ray of the first glueing at each marked
point to the ray of the second at its image. -/
theorem exists_rayMap_eq_of_collapse_eq {S₁ S₂ : MarkedSurface} (G₁ : S.Glueing p q c S₁)
    (G₂ : S.Glueing p q c S₂) {h : S₁.surface.carrier → S₂.surface.carrier}
    (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y) (y : S₁.points) (z : S₂.points)
    (hz : h y = z) :
    ∃ D : TangentSpace (𝓡 2) (y : S₁.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (z : S₂.surface.carrier),
      (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) h y v) ∧ Module.Ray.map D (S₁.ray y) = S₂.ray z :=
  G₁.exists_rayMap_eq_of_collapse_eq G₂ hc y z hz

/-- **The induced Lagrangian subgroup is determined**: a continuous map between the surfaces of
two glueings which matches the collapses, such as the homeomorphism which matches the seams and
the collapses, pulls the Lagrangian subgroup of the second glueing back onto that of the
first. -/
theorem lagrangian_eq_map_of_collapse_eq {S₁ S₂ : MarkedSurface} (G₁ : S.Glueing p q c S₁)
    (G₂ : S.Glueing p q c S₂) (h : C(S₁.surface.carrier, S₂.surface.carrier))
    (hc : ∀ y, G₂.collapse (h y) = G₁.collapse y) :
    S₁.lagrangian = S₂.lagrangian.map (singularCohomologyB.map ℤ ℤ 1 h) :=
  G₁.lagrangian_eq_map_of_collapse_eq G₂ h hc

/-- **The smooth structure across the seam**: near each point of the seam there is a smooth map
to the surface which agrees with the collapse at all the points which the collapse sends near
`p`.  So the collapse extends smoothly across the seam from the side of `p`. -/
theorem exists_contMDiffAt_eq_collapse (G : S.Glueing p q c S')
    (u : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))) :
    ∃ U ∈ nhds (p : S.surface.carrier), ∃ f : S'.surface.carrier → S.surface.carrier,
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ f (G.seam u) ∧
        ∀ᶠ y in nhds (G.seam u), G.collapse y ∈ U → f y = G.collapse y := by
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, -, hQ, hQ0, -, -, hΨ, hΨ0, hPlaw, hQlaw⟩ := G.exists_polar
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have hu : G.seam u = Ψ (0, θ) := by
    rw [hΨ0, hθ]
    exact congrArg G.seam ((Module.Ray.map A).apply_symm_apply u).symm
  have hpol : ContDiff ℝ ∞ fun x : ℝ × ℝ => polar x.1 x.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)
    · exact contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)
  have hpol0 : ∀ ϑ, polar 0 ϑ = 0 := fun ϑ => by
    ext i
    fin_cases i <;> simp [polar]
  have hinv : (hΨ θ).localInverse (Ψ (0, θ)) = (0, θ) :=
    (hΨ θ).localInverse_left_inv (hΨ θ).localInverse_mem_target
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation
    (show (p : S.surface.carrier) ≠ q from fun h => G.isGlueingMap.1 (Subtype.ext h))
  refine ⟨U, hU.mem_nhds hpU, fun y => P (polar ((hΨ θ).localInverse y).1
    ((hΨ θ).localInverse y).2), ?_, ?_⟩
  · rw [hu]
    exact (hP _).comp _ (hpol.contMDiff.contMDiffAt.comp _ (hΨ θ).localInverse_contMDiffAt)
  · have hQV : ∀ᶠ x : ℝ × ℝ in nhds (0, θ), Q (polar (-x.1) (-x.2)) ∈ V ∧ -ε < x.1 ∧ x.1 < ε := by
      have h1 : Continuous fun x : ℝ × ℝ => Q (polar (-x.1) (-x.2)) :=
        hQ.continuous.comp (hpol.continuous.comp (continuous_fst.neg.prodMk continuous_snd.neg))
      have h2 : Q (polar (-(0 : ℝ)) (-θ)) ∈ V := by rwa [neg_zero, hpol0, hQ0]
      exact (h1.continuousAt.eventually (hV.mem_nhds h2)).and
        ((continuous_fst.continuousAt.eventually (lt_mem_nhds (neg_lt_zero.2 hε))).and
          (continuous_fst.continuousAt.eventually (gt_mem_nhds hε)))
    have hlim : Filter.Tendsto (hΨ θ).localInverse (nhds (Ψ (0, θ))) (nhds (0, θ)) := by
      have h := (hΨ θ).localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hinv] at h
    rw [hu]
    filter_upwards [hlim.eventually hQV, (hΨ θ).localInverse_eventuallyEq_right] with y hy hy'
    have hy'' : Ψ (((hΨ θ).localInverse y).1, ((hΨ θ).localInverse y).2) = y := hy'
    intro hyU
    rw [← hy''] at hyU
    conv_rhs => rw [← hy'']
    rcases lt_trichotomy 0 ((hΨ θ).localInverse y).1 with h | h | h
    · exact (hPlaw _ _ h hy.2.2).symm
    · rw [← h, hpol0, hP0, hΨ0, G.collapse_seam]
    · rw [hQlaw _ _ hy.2.1 h] at hyU
      exact (Set.disjoint_left.1 hUV hyU hy.1).elim

/-- **The smooth structure on the second side of the seam**: near each point of the seam there is a
smooth map to the surface which agrees with the collapse at all the points which the collapse sends
near `q`, and whose value on the seam is `q`. -/
theorem exists_contMDiffAt_eq_collapse_right (G : S.Glueing p q c S')
    (u : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))) :
    ∃ U ∈ nhds (q : S.surface.carrier), ∃ f : S'.surface.carrier → S.surface.carrier,
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ f (G.seam u) ∧ f (G.seam u) = q ∧
        ∀ᶠ y in nhds (G.seam u), G.collapse y ∈ U → f y = G.collapse y :=
  G.exists_contMDiffAt_eq_collapse_right u

end General

section Example

variable (φ : ℝ) (X : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (Y : Finset (FlatTorus 2)) (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- **The example**: the torus without marked points, with the Lagrangian subgroup spanned by
the first winding class, is the glueing of the sphere marked at its two poles, with respect to
the glueing map at the poles, exactly when the ray at the south pole is the one which the map
assigns to the ray at the north pole. -/
theorem isGlueing_markedPoleSphere_iff :
    (markedPoleSphere φ ∅ r).IsGlueing (northPoint φ ∅ r) (southPoint φ ∅ r) poleGlueingMap
      (markedTorusWith ∅ r') ↔ planeRay φ = planeRay 0 :=
  ⟨fun ⟨G⟩ => (isGlueingMap_poleGlueingMap_iff φ ∅ r).1 G.isGlueingMap,
    fun h => isGlueing_markedPoleSphere φ ∅ r ∅ r' h (fun y => by simp)
      fun y hy => absurd hy (by simp)⟩

/-- The Lagrangian subgroup of the example is spanned by the first winding class, the class
with period one across the seam. -/
theorem lagrangian_markedTorusWith :
    (markedTorusWith Y r').lagrangian = Submodule.span ℤ {FlatTorus.windingClassOne ℤ} :=
  rfl

/-- With the opposite ray at the south pole the torus is not the glueing. -/
theorem not_isGlueing_markedPoleSphere_pi :
    ¬ (markedPoleSphere Real.pi ∅ r).IsGlueing (northPoint Real.pi ∅ r)
      (southPoint Real.pi ∅ r) poleGlueingMap (markedTorusWith ∅ r') := fun h => by
  obtain ⟨n, hn⟩ := (planeRay_eq_iff _ _).1 ((isGlueing_markedPoleSphere_iff Real.pi r r').1 h)
  have h1 : (-1 : ℝ) = n * 2 := by
    have h2 : Real.pi * (-1) = Real.pi * (n * 2) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero h2
  have h3 : (-1 : ℤ) = n * 2 := by exact_mod_cast h1
  omega

/-- The torus with a marked point is not the glueing of the sphere marked at its poles only. -/
theorem not_isGlueing_markedPoleSphere_singleton (y : FlatTorus 2) :
    ¬ (markedPoleSphere φ ∅ r).IsGlueing (northPoint φ ∅ r) (southPoint φ ∅ r) poleGlueingMap
      (markedTorusWith {y} r') := fun ⟨G⟩ => by
  have h := card_points_add_two G
  have h1 : (markedTorusWith {y} r').points.card = 1 := Finset.card_singleton y
  have h2 : (markedPoleSphere φ ∅ r).points.card = 2 := by
    change (poles ∪ ∅).card = 2
    rw [Finset.union_empty, poles, Finset.card_cons, Finset.card_singleton]
  omega

/-- **The collapse determines the seam**: glueing data on the torus for the sphere marked at
its poles whose collapse is the collapse of the circle `t = 0` have the seam of the example;
the rays at the north pole may not be assigned to the points of the circle in another way. -/
theorem seam_eq_of_collapse_eq
    (G : (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusWith Y r'))
    (h : G.collapse = collapse) : G.seam = seam := by
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, -, -, -, -, hΨ, hΨ0, hPlaw, -⟩ := G.exists_polar
  funext u
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have hu : u = Module.Ray.map A (planeRay θ) := by
    rw [hθ]
    exact ((Module.Ray.map A).apply_symm_apply u).symm
  rw [hu, ← hΨ0 θ]
  refine eq_seam_of_tendsto_of_collapse_eq hP hP0 hA θ (y := fun r => Ψ (r, θ)) ?_ ?_
  · have hc : ContinuousAt Ψ (0, θ) := (hΨ θ).contMDiffAt.continuousAt
    have hc2 : ContinuousAt (fun r : ℝ => Ψ (r, θ)) 0 :=
      ContinuousAt.comp (g := Ψ) (f := fun r : ℝ => (r, θ)) hc
        (Continuous.prodMk_left θ).continuousAt
    exact hc2.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    rw [← h]
    exact hPlaw r θ hr.1 hr.2

/-- **A wrong labelling of the seam**: the map which sends each ray at the north pole to the
point of the seam of the opposite ray has the image of the seam, but it is not the seam of
glueing data with the collapse of the circle `t = 0`. -/
theorem seam_ne_negSeam
    (G : (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusWith Y r'))
    (h : G.collapse = collapse) : G.seam ≠ negSeam := fun h' =>
  negSeam_ne_seam (planeRay 0)
    (congrFun (h'.symm.trans (seam_eq_of_collapse_eq φ X r Y r' G h)) (planeRay 0))

/-- **The rays correspond under the collapse**: for glueing data on the torus whose collapse is
the collapse of the circle `t = 0`, the differential of the collapse carries the ray of the
torus at each marked point to the ray of the sphere at its image. -/
theorem rayMap_collapseFrame_eq
    (G : (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusWith Y r'))
    (h : G.collapse = collapse) {y : FlatTorus 2} (hy : y ∈ Y) :
    Module.Ray.map (collapseFrame y) (r' y) = r (collapse y) := by
  have hy' : y ∈ (markedTorusWith Y r').points := hy
  obtain ⟨hy1, hy2⟩ := (G.mem_points_iff y).1 hy'
  rw [seam_eq_of_collapse_eq φ X r Y r' G h] at hy1
  rw [h] at hy2
  obtain ⟨D, hD, hray⟩ := G.ray_eq ⟨y, hy'⟩ ⟨collapse y, hy2⟩ (congrFun h y)
  have hD' : D = collapseFrame y := LinearEquiv.ext fun v => by
    have h1 := hD v
    rw [h] at h1
    exact h1.trans (collapseFrame_apply hy1 v).symm
  rw [hD', ray_markedPoleSphere_of_notMem_poles φ X r _ (collapse_notMem_poles hy1)] at hray
  exact hray

/-- **The marked points are carried along**: for glueing data on the torus whose collapse is
the collapse of the circle `t = 0`, the marked points of the torus are the points off the seam
over the further marked points of the sphere. -/
theorem mem_iff_of_collapse_eq
    (G : (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusWith Y r'))
    (h : G.collapse = collapse) (y : FlatTorus 2) :
    y ∈ Y ↔ y ∉ Set.range seam ∧ collapse y ∈ X := by
  have h1 := G.mem_points_iff y
  rw [seam_eq_of_collapse_eq φ X r Y r' G h, h] at h1
  exact h1.trans (and_congr_right fun hy => (mem_points_markedPoleSphere φ X r).trans
    (or_iff_right (collapse_notMem_poles hy)))

/-- **Glueing data with the collapse of the circle `t = 0`** exist on the torus exactly when the
ray at the south pole is the one which the glueing map assigns to the ray at the north pole,
the marked points of the torus are the points off the seam over the further marked points of
the sphere, and the differential of the collapse carries the rays of the torus to those of the
sphere. -/
theorem exists_glueing_collapse_eq_iff :
    (∃ G : (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r)
        poleGlueingMap (markedTorusWith Y r'), G.collapse = collapse) ↔
      planeRay φ = planeRay 0 ∧ (∀ y, y ∈ Y ↔ y ∉ Set.range seam ∧ collapse y ∈ X) ∧
        ∀ y ∈ Y, Module.Ray.map (collapseFrame y) (r' y) = r (collapse y) :=
  ⟨fun ⟨G, h⟩ => ⟨(isGlueingMap_poleGlueingMap_iff φ X r).1 G.isGlueingMap,
      mem_iff_of_collapse_eq φ X r Y r' G h,
      fun _ hy => rayMap_collapseFrame_eq φ X r Y r' G h hy⟩,
    fun ⟨hφ, hY, hr⟩ => ⟨torusGlueing φ X r Y r' hφ hY hr, rfl⟩⟩

/-- **The induced Lagrangian subgroup**: if the torus with a Lagrangian subgroup `L` carries
glueing data for the sphere marked at its poles whose collapse is the collapse of the circle
`t = 0`, then `L` is spanned by the first winding class. -/
theorem lagrangian_eq_span_of_collapse_eq
    {L : Submodule ℤ (singularCohomologyB ℤ (FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L)
    (G : (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusOf Y r' hL))
    (h : G.collapse = collapse) : L = Submodule.span ℤ {FlatTorus.windingClassOne ℤ} :=
  G.lagrangian_eq.trans (map_comap_pinch_eq_span _ (fun y => by rw [← h]; rfl) _)

/-- The torus with the Lagrangian subgroup spanned by the second winding class, the class with
period one along the seam, carries no glueing data with the collapse of the circle `t = 0`. -/
theorem collapse_ne_of_span_windingClassTwo
    (G : (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusOf Y r' isIntegralLagrangian_flatTorus_span_windingClassTwo)) :
    G.collapse ≠ collapse := fun h =>
  span_windingClassTwo_ne_span_windingClassOne
    (lagrangian_eq_span_of_collapse_eq φ X r Y r' _ G h)

/-- **A further marked point is carried along**: the torus marked at the point `(1/2, 0)` with
any ray is the glueing of the sphere marked at its poles and at the image of this point under
the collapse, with the image of the ray under the differential of the collapse. -/
theorem isGlueing_markedPoleSphere_midPoint :
    (markedPoleSphere 0 {collapse midPoint}
        fun _ => Module.Ray.map (collapseFrame midPoint) (r' midPoint)).IsGlueing
      (northPoint 0 _ _) (southPoint 0 _ _) poleGlueingMap (markedTorusWith {midPoint} r') := by
  refine isGlueing_markedPoleSphere 0 _ _ _ r' rfl (fun y => ?_) fun y hy => ?_
  · rw [Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨midPoint_notMem_range_seam, rfl⟩
    · rintro ⟨hy, hc⟩
      exact bijOn_collapse_compl_range_seam.injOn hy midPoint_notMem_range_seam hc
  · rw [Finset.mem_singleton.1 hy]

end Example

end BordismB.MarkedGlueingSanity

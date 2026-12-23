/-
Diffeomorphisms of marked surfaces and their isotopies.
-/
import Canon.Bordism.MarkedMorphism
import Canon.Lemmas.Bordism.MarkedTorus
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Surface.MarkedMappingClassGroup

/-!
# Diffeomorphisms of marked surfaces and their isotopies

The diffeomorphisms of marked surfaces, which preserve orientation and carry the marked points
and their rays onto the marked points and their rays, contain the identities and are closed
under composition and inversion.  Isotopy through them is an equivalence relation; isotopic
diffeomorphisms of marked surfaces agree on the marked points and are homotopic maps.

## Main results

* `BordismB.MarkedSurface.Morphism.isMarkedDiffeo_refl`,
  `BordismB.MarkedSurface.Morphism.IsMarkedDiffeo.trans`,
  `BordismB.MarkedSurface.Morphism.IsMarkedDiffeo.symm`: identities, composites and inverses.
* `BordismB.MarkedSurface.Morphism.isotopic_equivalence`: isotopy is an equivalence relation;
  `BordismB.MarkedSurface.Morphism.mk_eq_mk_iff`: two diffeomorphisms of marked surfaces have
  the same class exactly when they are isotopic;
  `BordismB.MarkedSurface.Morphism.Isotopic.inv`: the inverses of isotopic diffeomorphisms of
  marked surfaces are isotopic.
* `BordismB.MarkedSurface.Morphism.Isotopic.apply_eq`: isotopic diffeomorphisms of marked
  surfaces agree on the marked points;
  `BordismB.MarkedSurface.Morphism.Isotopic.homotopic`: they are homotopic.
* `BordismB.MarkedSurface.Morphism.isMarkedDiffeo_markedTorus_iff`: the diffeomorphisms of
  marked surfaces between marked tori.
* `BordismB.MarkedSurface.Morphism.Isotopic.smoothIsotopicThrough`: forgetting the rays, an
  isotopy is an isotopy through the group of the mapping class group of the surface with its
  marked points.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology

noncomputable section

namespace BordismB.MarkedSurface.Morphism

variable {S₁ S₂ S₃ : MarkedSurface}

/-- The differentiability class `∞` is not zero. -/
theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

/-- The identity is a diffeomorphism of marked surfaces. -/
theorem isMarkedDiffeo_refl (S : MarkedSurface) :
    IsMarkedDiffeo S S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) := by
  refine ⟨S.surface.orientation.preserves_diffeomorph_refl, Set.image_id _, fun p hp => ?_⟩
  change S.ray p = _
  generalize S.ray p = V
  induction V using Module.Ray.ind with
  | h v hv =>
    rw [Module.Ray.map_apply]
    congr 1
    change v = mfderiv (𝓡 2) (𝓡 2) id (p : S.surface.carrier) v
    rw [mfderiv_id]
    rfl

/-- The ray of a marked surface at a marked point does not depend on the way the point is
written. -/
theorem ray_congr (S : MarkedSurface) {x y : S.surface.carrier} (h : x = y) (hx : x ∈ S.points)
    (hy : y ∈ S.points) :
    (S.ray ⟨x, hx⟩ : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) = S.ray ⟨y, hy⟩ := by
  subst h
  rfl

/-- The ray condition of a diffeomorphism of marked surfaces, at a marked point. -/
theorem IsMarkedDiffeo.ray_eq {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    (hf : IsMarkedDiffeo S₁ S₂ f) (p : S₁.points) :
    ∃ hp : f p ∈ S₂.points, S₂.ray ⟨f p, hp⟩ =
      Module.Ray.map (f.mfderivToContinuousLinearEquiv infty_ne_zero p).toLinearEquiv
        (S₁.ray p) := by
  have hp : f p ∈ S₂.points := by
    have h := hf.2.1 ▸ Set.mem_image_of_mem f p.2
    exact h
  exact ⟨hp, hf.2.2 p hp⟩

/-- A diffeomorphism of marked surfaces maps marked points to marked points, and only them. -/
theorem IsMarkedDiffeo.apply_mem_points_iff
    {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    (hf : IsMarkedDiffeo S₁ S₂ f) (x : S₁.surface.carrier) :
    f x ∈ S₂.points ↔ x ∈ S₁.points := by
  have h : f x ∈ (S₂.points : Set S₂.surface.carrier) ↔
      f x ∈ f '' (S₁.points : Set S₁.surface.carrier) := by rw [hf.2.1]
  have hinj : Function.Injective (f : S₁.surface.carrier → S₂.surface.carrier) :=
    f.toEquiv.injective
  exact (Finset.mem_coe.symm.trans h).trans hinj.mem_set_image

/-- The composite of two diffeomorphisms of marked surfaces is one. -/
theorem IsMarkedDiffeo.trans {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    {g : S₂.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₃.surface.carrier}
    (hf : IsMarkedDiffeo S₁ S₂ f) (hg : IsMarkedDiffeo S₂ S₃ g) :
    IsMarkedDiffeo S₁ S₃ (f.trans g) := by
  refine ⟨hf.1.diffeomorph_trans hg.1, ?_, fun p hp => ?_⟩
  · rw [Diffeomorph.coe_trans, Set.image_comp, hf.2.1, hg.2.1]
  · obtain ⟨hq, hfq⟩ := hf.ray_eq p
    have hgq := hg.2.2 ⟨f p, hq⟩ hp
    refine hgq.trans ?_
    rw [hfq]
    generalize S₁.ray p = V
    induction V using Module.Ray.ind with
    | h v hv =>
      simp only [Module.Ray.map_apply]
      congr 1
      exact (mfderiv_comp_apply (x := (p : S₁.surface.carrier)) (g.mdifferentiable infty_ne_zero _)
        (f.mdifferentiable infty_ne_zero p) v).symm

/-- The inverse of a diffeomorphism of marked surfaces is one. -/
theorem IsMarkedDiffeo.symm {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    (hf : IsMarkedDiffeo S₁ S₂ f) : IsMarkedDiffeo S₂ S₁ f.symm := by
  refine ⟨hf.1.diffeomorph_symm, ?_, fun q hq => ?_⟩
  · rw [← hf.2.1, ← Set.image_comp]
    have h : (f.symm : S₂.surface.carrier → S₁.surface.carrier) ∘ f = id :=
      funext fun x => f.symm_apply_apply x
    rw [h, Set.image_id]
  · obtain ⟨q, hq2⟩ := q
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ S₁.points, f x = q := by
      have h : q ∈ f '' (S₁.points : Set S₁.surface.carrier) := by
        rw [hf.2.1]
        exact hq2
      obtain ⟨x, hx, h⟩ := h
      exact ⟨x, hx, h⟩
    rw [hf.2.2 ⟨x, hx⟩ hq2]
    refine (ray_congr S₁ (f.symm_apply_apply x) hq hx).trans ?_
    generalize S₁.ray ⟨x, hx⟩ = V
    induction V using Module.Ray.ind with
    | h v hv =>
      simp only [Module.Ray.map_apply]
      congr 1
      have h1 := mfderiv_comp_apply (x := x) (f.symm.mdifferentiable infty_ne_zero (f x))
        (f.mdifferentiable infty_ne_zero x) v
      have h2 : (f.symm : S₂.surface.carrier → S₁.surface.carrier) ∘ f = id :=
        funext fun y => f.symm_apply_apply y
      rw [h2, mfderiv_id] at h1
      exact h1

/-- Every diffeomorphism of marked surfaces is isotopic to itself. -/
theorem Isotopic.refl (f : MarkedDiffeo S₁ S₂) : Isotopic f f :=
  ⟨fun _ => f, f.1.contMDiff.comp contMDiff_snd, rfl, rfl⟩

/-- Isotopy of diffeomorphisms of marked surfaces is symmetric: run the isotopy backwards. -/
theorem Isotopic.symm {f g : MarkedDiffeo S₁ S₂} (h : Isotopic f g) : Isotopic g f := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine ⟨fun t => F (1 - t), ?_, (congrArg F (sub_zero 1)).trans h1,
    (congrArg F (sub_self 1)).trans h0⟩
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × S₁.surface.carrier => 1 - p.1) :=
    (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × S₁.surface.carrier => (1 - p.1, p.2)) :=
    h3.prodMk contMDiff_snd
  exact hF.comp h2

/-- Isotopy of diffeomorphisms of marked surfaces is transitive: if `F` joins `f` to `g` and
`F'` joins `g` to `k`, then `t ↦ F' t ∘ g⁻¹ ∘ F t` joins `f` to `k`. -/
theorem Isotopic.trans {f g k : MarkedDiffeo S₁ S₂} (h : Isotopic f g) (h' : Isotopic g k) :
    Isotopic f k := by
  obtain ⟨F, hF, h0, h1⟩ := h
  obtain ⟨F', hF', h0', h1'⟩ := h'
  refine ⟨fun t => ⟨((F t).1.trans g.1.symm).trans (F' t).1,
    ((F t).2.trans g.2.symm).trans (F' t).2⟩, ?_, ?_, ?_⟩
  · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℝ × S₁.surface.carrier => (p.1, g.1.symm ((F p.1).1 p.2))) :=
      contMDiff_fst.prodMk (g.1.symm.contMDiff.comp hF)
    exact hF'.comp h2
  · refine Subtype.ext (Diffeomorph.ext fun x => ?_)
    change (F' 0).1 (g.1.symm ((F 0).1 x)) = f.1 x
    rw [h0, h0']
    exact g.1.apply_symm_apply _
  · refine Subtype.ext (Diffeomorph.ext fun x => ?_)
    change (F' 1).1 (g.1.symm ((F 1).1 x)) = k.1 x
    rw [h1, h1', g.1.symm_apply_apply]

/-- The inverses of isotopic diffeomorphisms of marked surfaces are isotopic: if `F` joins `f`
to `g`, then `t ↦ g⁻¹ ∘ F (1 - t) ∘ f⁻¹` joins `f⁻¹` to `g⁻¹`. -/
theorem Isotopic.inv {f g : MarkedDiffeo S₁ S₂} (h : Isotopic f g) :
    Isotopic (⟨f.1.symm, f.2.symm⟩ : MarkedDiffeo S₂ S₁) ⟨g.1.symm, g.2.symm⟩ := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine ⟨fun t => ⟨(f.1.symm.trans (F (1 - t)).1).trans g.1.symm,
    (f.2.symm.trans (F (1 - t)).2).trans g.2.symm⟩, ?_, ?_, ?_⟩
  · have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × S₂.surface.carrier => 1 - p.1) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℝ × S₂.surface.carrier => (1 - p.1, f.1.symm p.2)) :=
      h3.prodMk (f.1.symm.contMDiff.comp contMDiff_snd)
    exact g.1.symm.contMDiff.comp (hF.comp h2)
  · refine Subtype.ext (Diffeomorph.ext fun y => ?_)
    change g.1.symm ((F (1 - 0)).1 (f.1.symm y)) = f.1.symm y
    rw [sub_zero, h1, g.1.symm_apply_apply]
  · refine Subtype.ext (Diffeomorph.ext fun y => ?_)
    change g.1.symm ((F (1 - 1)).1 (f.1.symm y)) = g.1.symm y
    rw [sub_self, h0, f.1.apply_symm_apply]

/-- Isotopy is an equivalence relation on the diffeomorphisms of marked surfaces from `S₁` to
`S₂`. -/
theorem isotopic_equivalence : Equivalence (Isotopic (S₁ := S₁) (S₂ := S₂)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- Two diffeomorphisms of marked surfaces have the same isotopy class exactly when they are
isotopic. -/
theorem mk_eq_mk_iff {f g : MarkedDiffeo S₁ S₂} :
    Quot.mk Isotopic f = Quot.mk Isotopic g ↔ Isotopic f g := by
  rw [Quot.eq]
  exact isotopic_equivalence.eqvGen_iff

/-- Isotopic diffeomorphisms of marked surfaces agree on the marked points: during an isotopy
a marked point moves continuously inside the finite set of marked points of the target. -/
theorem Isotopic.apply_eq {f g : MarkedDiffeo S₁ S₂} (h : Isotopic f g) {x : S₁.surface.carrier}
    (hx : x ∈ S₁.points) : f.1 x = g.1 x := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hc : Continuous (fun t : ℝ => (F t).1 x) :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hmem : Set.MapsTo (fun t : ℝ => (F t).1 x) Set.univ
      (S₂.points : Set S₂.surface.carrier) :=
    fun t _ => Finset.mem_coe.2 (((F t).2.apply_mem_points_iff x).2 hx)
  exact isPreconnected_univ.constant_of_mapsTo S₂.points.finite_toSet.isDiscrete hc.continuousOn
    hmem (Set.mem_univ 0) (Set.mem_univ 1)

/-- Isotopic diffeomorphisms of marked surfaces are homotopic maps. -/
theorem Isotopic.homotopic {f g : MarkedDiffeo S₁ S₂} (h : Isotopic f g) :
    ContinuousMap.Homotopic (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))
      ⟨g.1, g.1.continuous⟩ := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨{ toFun := fun p => (F (p.1 : ℝ)).1 p.2
           continuous_toFun := hF.continuous.comp
             ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
           map_zero_left := fun x => by
             change (F ((0 : unitInterval) : ℝ)).1 x = (F 0).1 x
             rw [Set.Icc.coe_zero]
           map_one_left := fun x => by
             change (F ((1 : unitInterval) : ℝ)).1 x = (F 1).1 x
             rw [Set.Icc.coe_one] }⟩

/-- **Diffeomorphisms of marked tori.**  Between two tori `ℝ² / ℤ²` marked at the points of `P`
with the ray of `v`, and at the points of `Q` with the ray of `w`, a diffeomorphism `f` is a
diffeomorphism of marked surfaces exactly when it preserves the standard orientation, maps `P`
onto `Q`, and its differential at each point of `P` maps `v` to a positive multiple of `w`. -/
theorem isMarkedDiffeo_markedTorus_iff
    (f : Manifold.FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Manifold.FlatTorus 2)
    (P Q : Finset (Manifold.FlatTorus 2)) {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hw : w ≠ 0) {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') :
    IsMarkedDiffeo (markedTorus P hv hL) (markedTorus Q hw hL') f ↔
      (Manifold.FlatTorus.orientation 2).Preserves (Manifold.FlatTorus.orientation 2) f ∧
        f '' (P : Set (Manifold.FlatTorus 2)) = Q ∧
          ∀ p ∈ P, SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) f p v) w := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun p hp => ?_⟩
    have h2' : f '' (P : Set (Manifold.FlatTorus 2)) = Q := h2
    have hq : f p ∈ Q := Finset.mem_coe.1 (h2' ▸ Set.mem_image_of_mem f hp)
    exact (Manifold.map_mfderiv_rayOfNeZero_eq_iff f infty_ne_zero p hv hw).1 (h3 ⟨p, hp⟩ hq).symm
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun p hp =>
      ((Manifold.map_mfderiv_rayOfNeZero_eq_iff f infty_ne_zero p.1 hv hw).2 (h3 p.1 p.2)).symm⟩

/-- The homeomorphism of a diffeomorphism of a marked surface onto itself belongs to the group
`Diff⁺(Σ, P)` of the orientation-preserving diffeomorphisms of the surface which map the set of
marked points onto itself. -/
theorem toHomeomorph_mem_markedDiffeoGroup {S : MarkedSurface} (f : MarkedDiffeo S S) :
    f.1.toHomeomorph ∈ Surface.markedDiffeoGroup S.surface.orientation
      (S.points : Set S.surface.carrier) :=
  ⟨⟨f.1.contMDiff, f.1.symm.contMDiff, f.2.1⟩, f.2.2.1⟩

/-- Isotopic diffeomorphisms of a marked surface onto itself are smoothly isotopic through the
group `Diff⁺(Σ, P)`: forgetting the rays carries isotopies to isotopies. -/
theorem Isotopic.smoothIsotopicThrough {S : MarkedSurface} {f g : MarkedDiffeo S S}
    (h : Isotopic f g) :
    Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.markedDiffeoGroup S.surface.orientation (S.points : Set S.surface.carrier))
      f.1.toHomeomorph g.1.toHomeomorph := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).1.toHomeomorph, fun t => toHomeomorph_mem_markedDiffeoGroup (F t), hF,
    rfl, rfl⟩

end BordismB.MarkedSurface.Morphism

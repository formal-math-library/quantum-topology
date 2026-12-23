/-
The decorated cobordism on the cylinder of a diffeomorphism of decorated surfaces.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CGP.CylinderGraph
import Canon.Lemmas.CGP.MarkDiscsLoop

/-!
# The decorated cobordism on a cylinder

For an orientation-preserving diffeomorphism `f` of the surfaces of two decorated surfaces `S`
and `S'` which carries the base points, the marked points and the cohomology class of `S` to
those of `S'`, the cylinder over the surface of `S'`, with its incoming end read through `f`,
carries a decorated cobordism from `S` to `S'`: the graph of the vertical ribbons over the
marked points, the pull-back of the class of `S'` along the projection, and the weight `0`.

## Main definitions and results

* `CGP.MarkDiscs.projCompl`, `CGP.MarkDiscs.cylinderClass`: the projection of the complement of
  the vertical ribbons onto the complement of the marked points, and the class of the cylinder.
* `CGP.MarkDiscs.isPullbackOn_inEnd`, `CGP.MarkDiscs.isPullbackOn_outEnd`: the restrictions of
  the class to the two ends.
* `CGP.MarkDiscs.exists_meridian`: every vertical ribbon has a meridian on which minus the value
  of the class is the degree of its colour.
* `CGP.not_disjoint_connectedComponent_inEnd`: every component of the cylinder meets the
  incoming end.
* `CGP.MarkDiscs.mappingCylinder`: the decorated cobordism.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

/-- The incoming end of a cylinder read through a diffeomorphism `f` is at the height `0`, over
the image under `f`. -/
theorem relabelIn_cylinder_inEnd {M N : ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (x : M.carrier) :
    ((BordismB.cylinder N).relabelIn f hf).inEnd x = cylinderPoint N 0 (f x) :=
  cylinder_inEnd_eq N (f x)

/-- The outgoing end of a cylinder read through a diffeomorphism is at the height `1`. -/
theorem relabelIn_cylinder_outEnd {M N : ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (x : N.carrier) :
    ((BordismB.cylinder N).relabelIn f hf).outEnd x = cylinderPoint N 1 x :=
  cylinder_outEnd_eq N x

/-- Every connected component of a cylinder meets the incoming end: the vertical segment through
a point joins it to the incoming end. -/
theorem not_disjoint_connectedComponent_inEnd {M N : ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (x : ((BordismB.cylinder N).relabelIn f hf).carrier) :
    ¬ Disjoint (connectedComponent x) (range ((BordismB.cylinder N).relabelIn f hf).inEnd) := by
  obtain ⟨t, ht, hx⟩ := exists_eq_cylinderPoint N x
  have hc : Continuous fun s : ℝ => cylinderPoint N s (cylinderProj N x) :=
    (cylinderDiffeomorph N).symm.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hpre : IsPreconnected ((fun s : ℝ => cylinderPoint N s (cylinderProj N x)) '' Icc 0 1) :=
    isPreconnected_Icc.image _ hc.continuousOn
  have hsub := hpre.subset_connectedComponent (x := x) ⟨t, ht, hx.symm⟩
  refine Set.not_disjoint_iff.2 ⟨cylinderPoint N 0 (cylinderProj N x),
    hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, f.symm (cylinderProj N x), ?_⟩
  rw [relabelIn_cylinder_inEnd, Diffeomorph.apply_symm_apply]

namespace MarkDiscs

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (hf : S.surface.orientation.Preserves S'.surface.orientation f)
  (hmarks : MarkedPoint.map f '' S.marks = S'.marks)

/-- The points of the graph of vertical ribbons are the points of the cylinder over the marked
points. -/
theorem mem_support_cylinderGraph (z : (BordismB.cylinder S'.surface).carrier) :
    z ∈ (D.cylinderGraph f hf hmarks).support ↔
      cylinderProj S'.surface z ∈ MarkedPoint.pt '' S'.marks := by
  constructor
  · rintro ((hz | hz) | hz)
    · obtain ⟨h, p, hp, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨i, s, -, rfl⟩ := D.mem_support_inter_openCube.1 hp
      have := D.nonempty_of_nhd h
      have h1 : (D.cylinderGraph f hf hmarks).chart h
          ((tubeCentre n i).1, (tubeCentre n i).2, s) =
          cylinderPoint S'.surface s (D.mark i).pt := D.chart_tubeCentre i s
      rw [h1, cylinderProj_cylinderPoint]
      exact ⟨D.mark i, D.mark_mem i, rfl⟩
    · obtain ⟨x, ⟨p, hp, rfl⟩, rfl⟩ := hz
      rw [relabelIn_cylinder_inEnd, cylinderProj_cylinderPoint]
      exact ⟨MarkedPoint.map f p, hmarks ▸ mem_image_of_mem _ hp, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [relabelIn_cylinder_outEnd, cylinderProj_cylinderPoint]
      exact hx
  · rintro ⟨p, hp, hpz⟩
    obtain ⟨i, rfl⟩ := D.exists_mark p hp
    obtain ⟨t, ht, hz⟩ := exists_eq_cylinderPoint S'.surface z
    rw [← hpz] at hz
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · left
      right
      have hm : D.mark i ∈ MarkedPoint.map f '' S.marks := hmarks ▸ D.mark_mem i
      obtain ⟨q, hq, hqm⟩ := hm
      refine ⟨q.pt, ⟨q, hq, rfl⟩, ?_⟩
      rw [relabelIn_cylinder_inEnd, hz, ← h0, ← hqm]
      rfl
    · rcases eq_or_lt_of_le ht.2 with h1 | h1
      · right
        refine ⟨(D.mark i).pt, ⟨D.mark i, D.mark_mem i, rfl⟩, ?_⟩
        rw [relabelIn_cylinder_outEnd, hz, h1]
      · left
        left
        have := D.nonempty_of_nhd (D.nhd_nonempty i)
        refine mem_iUnion.2 ⟨D.nhd_nonempty i, ((tubeCentre n i).1, (tubeCentre n i).2, t),
          D.mem_support_inter_openCube.2 ⟨i, t, ⟨h0, h1⟩, rfl⟩, ?_⟩
        rw [hz]
        exact D.chart_tubeCentre i t

/-- The projection of the complement of the graph of vertical ribbons onto the complement of
the marked points. -/
def projCompl : C(↥((D.cylinderGraph f hf hmarks).support)ᶜ, ↥(MarkedPoint.pt '' S'.marks)ᶜ) :=
  ⟨fun z => ⟨cylinderProj S'.surface z.1,
      fun h => z.2 ((D.mem_support_cylinderGraph f hf hmarks z.1).2 h)⟩,
    ((continuous_cylinderProj S'.surface).comp continuous_subtype_val).subtype_mk _⟩

/-- The projection carries the base points of the two ends to the base points of `S'`, when
`f` carries base points to base points. -/
theorem mapsTo_projCompl (hbase : ∀ i, f (S.base i) ∈ range S'.base) :
    MapsTo (D.projCompl f hf hmarks) (D.cylinderGraph f hf hmarks).basePoints
      (Subtype.val ⁻¹' range S'.base) := by
  rintro ⟨z, hz⟩ (⟨x, ⟨i, rfl⟩, hx⟩ | ⟨x, hx, hxz⟩)
  · show cylinderProj S'.surface z ∈ range S'.base
    rw [← show ((BordismB.cylinder S'.surface).relabelIn f hf).inEnd (S.base i) = z from hx,
      relabelIn_cylinder_inEnd, cylinderProj_cylinderPoint]
    exact hbase i
  · show cylinderProj S'.surface z ∈ range S'.base
    rw [← show ((BordismB.cylinder S'.surface).relabelIn f hf).outEnd x = z from hxz,
      relabelIn_cylinder_outEnd, cylinderProj_cylinderPoint]
    exact hx

/-- The class of the mapping cylinder: the pull-back of the class of `S'` along the projection
of the complement of the vertical ribbons. -/
def cylinderClass (hbase : ∀ i, f (S.base i) ∈ range S'.base) :
    relativeCohomology ℤ ↥((D.cylinderGraph f hf hmarks).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (D.cylinderGraph f hf hmarks).basePoints 1 :=
  relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (D.projCompl f hf hmarks)
    (D.mapsTo_projCompl f hf hmarks hbase) S'.cohomologyClass

/-- The restriction of the class of the mapping cylinder to the outgoing end is the class of
`S'`. -/
theorem isPullbackOn_outEnd (hbase : ∀ i, f (S.base i) ∈ range S'.base) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      ((BordismB.cylinder S'.surface).relabelIn f hf).outEnd S'.cohomologyClass
      (D.cylinderClass f hf hmarks hbase) := by
  have hnot : ∀ x : ↥(MarkedPoint.pt '' S'.marks)ᶜ,
      ((BordismB.cylinder S'.surface).relabelIn f hf).outEnd x.1 ∉
        (D.cylinderGraph f hf hmarks).support := by
    intro x h
    have h1 := (D.mem_support_cylinderGraph f hf hmarks _).1 h
    rw [relabelIn_cylinder_outEnd, cylinderProj_cylinderPoint] at h1
    exact x.2 h1
  let κ : C(↥(MarkedPoint.pt '' S'.marks)ᶜ, ↥((D.cylinderGraph f hf hmarks).support)ᶜ) :=
    ⟨fun x => ⟨((BordismB.cylinder S'.surface).relabelIn f hf).outEnd x.1, hnot x⟩,
      ((ContinuousMap.continuous _).comp continuous_subtype_val).subtype_mk _⟩
  have hκ : MapsTo κ (Subtype.val ⁻¹' range S'.base)
      (D.cylinderGraph f hf hmarks).basePoints := by
    intro x hx
    exact Or.inr ⟨x.1, hx, rfl⟩
  refine ⟨κ, hκ, fun x => rfl, ?_⟩
  have hcomp : (D.projCompl f hf hmarks).comp κ = ContinuousMap.id _ := by
    ext x
    show cylinderProj S'.surface (((BordismB.cylinder S'.surface).relabelIn f hf).outEnd x.1) = x.1
    rw [relabelIn_cylinder_outEnd, cylinderProj_cylinderPoint]
  have hgf : MapsTo ((D.projCompl f hf hmarks).comp κ) (Subtype.val ⁻¹' range S'.base)
      (Subtype.val ⁻¹' range S'.base) :=
    fun x hx => D.mapsTo_projCompl f hf hmarks hbase (hκ hx)
  have hid : MapsTo (ContinuousMap.id ↥(MarkedPoint.pt '' S'.marks)ᶜ)
      (Subtype.val ⁻¹' range S'.base) (Subtype.val ⁻¹' range S'.base) := fun _ hx => hx
  have e1 := relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (D.projCompl f hf hmarks) κ (D.mapsTo_projCompl f hf hmarks hbase) hκ S'.cohomologyClass hgf
  have e2 := LinearMap.congr_fun (relativeCohomology.map_congr ℤ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 hgf hid hcomp) S'.cohomologyClass
  have e3 := LinearMap.congr_fun (relativeCohomology.map_id ℤ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range S'.base) 1 hid)
    S'.cohomologyClass
  exact e1.trans (e2.trans e3)

/-- The restriction of the class of the mapping cylinder to the incoming end is the class of
`S`, when the class of `S` is the pull-back of the class of `S'` along `f`. -/
theorem isPullbackOn_inEnd (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      ((BordismB.cylinder S'.surface).relabelIn f hf).inEnd S.cohomologyClass
      (D.cylinderClass f hf hmarks hbase) := by
  obtain ⟨φ, hφ, hφf, hmap⟩ := hclass
  have hnot : ∀ x : ↥(MarkedPoint.pt '' S.marks)ᶜ,
      ((BordismB.cylinder S'.surface).relabelIn f hf).inEnd x.1 ∉
        (D.cylinderGraph f hf hmarks).support := by
    intro x h
    have h1 := (D.mem_support_cylinderGraph f hf hmarks _).1 h
    rw [relabelIn_cylinder_inEnd, cylinderProj_cylinderPoint] at h1
    exact (φ x).2 ((hφf x).symm ▸ h1)
  let κ : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥((D.cylinderGraph f hf hmarks).support)ᶜ) :=
    ⟨fun x => ⟨((BordismB.cylinder S'.surface).relabelIn f hf).inEnd x.1, hnot x⟩,
      ((ContinuousMap.continuous _).comp continuous_subtype_val).subtype_mk _⟩
  have hκ : MapsTo κ (Subtype.val ⁻¹' range S.base)
      (D.cylinderGraph f hf hmarks).basePoints := by
    intro x hx
    exact Or.inl ⟨x.1, hx, rfl⟩
  refine ⟨κ, hκ, fun x => rfl, ?_⟩
  have hcomp : (D.projCompl f hf hmarks).comp κ = φ := by
    ext x
    show cylinderProj S'.surface (((BordismB.cylinder S'.surface).relabelIn f hf).inEnd x.1) =
      (φ x : S'.surface.carrier)
    rw [relabelIn_cylinder_inEnd, cylinderProj_cylinderPoint, hφf]
  have hgf : MapsTo ((D.projCompl f hf hmarks).comp κ) (Subtype.val ⁻¹' range S.base)
      (Subtype.val ⁻¹' range S'.base) :=
    fun x hx => D.mapsTo_projCompl f hf hmarks hbase (hκ hx)
  have e1 := relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (D.projCompl f hf hmarks) κ (D.mapsTo_projCompl f hf hmarks hbase) hκ S'.cohomologyClass hgf
  have e2 := LinearMap.congr_fun (relativeCohomology.map_congr ℤ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 hgf hφ hcomp) S'.cohomologyClass
  exact e1.trans (e2.trans hmap)

end MarkDiscs

/-- The radius, in the cube, of the meridian discs of the vertical strands. -/
def meridianRadius (n : ℕ) : ℝ :=
  tubeWidth n / 2

/-- The radius of the meridian discs is positive. -/
theorem meridianRadius_pos (n : ℕ) : 0 < meridianRadius n :=
  half_pos (tubeWidth_pos n)

/-- The radius of the meridian discs is less than the half-width of the tubes. -/
theorem meridianRadius_lt (n : ℕ) : meridianRadius n < tubeWidth n :=
  half_lt_self (tubeWidth_pos n)

/-- The points of the flat disc around the middle of the `i`-th vertical strand. -/
theorem meridian_point {n : ℕ} (i : Fin n) (σ x y : ℝ) :
    (((tubeCentre n i).1, (tubeCentre n i).2, (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) +
        x • ((meridianRadius n, 0, 0) : ℝ × ℝ × ℝ) +
        y • ((0, σ * meridianRadius n, 0) : ℝ × ℝ × ℝ) =
      ((tubeCentre n i).1 + x * meridianRadius n,
        (tubeCentre n i).2 + y * (σ * meridianRadius n), 1 / 2) := by
  ext <;> simp

/-- A point of the circle, or of its mirror image, has norm one. -/
theorem norm_circle_point {σ : ℝ} (hσ : σ ^ 2 = 1) (θ : ℝ) :
    ‖(!₂[Real.cos θ, σ * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, hσ, one_mul, Real.cos_sq_add_sin_sq, Real.sqrt_one]

namespace MarkDiscs

variable {r : ℕ} {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)

/-- The radius, in the discs, of the meridian circles of the vertical strands. -/
theorem scale_mul_meridianRadius : D.scale * meridianRadius n = D.radius / 4 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold scale meridianRadius tubeWidth
  field_simp
  ring

/-- The rescaling of a square, in coordinates centred at the position of the point. -/
theorem planeCoord_add (i : Fin n) (a b : ℝ) :
    D.planeCoord i ((tubeCentre n i).1 + a, (tubeCentre n i).2 + b) =
      !₂[D.scale * a, D.scale * b] := by
  rw [planeCoord, planeEuclid_apply]
  simp

/-- The image in the disc of a point of the meridian circle of the `i`-th strand. -/
theorem planeCoord_meridian (i : Fin n) (σ θ : ℝ) :
    D.planeCoord i ((tubeCentre n i).1 + Real.cos θ * meridianRadius n,
        (tubeCentre n i).2 + Real.sin θ * (σ * meridianRadius n)) =
      (D.radius / 4) • !₂[Real.cos θ, σ * Real.sin θ] := by
  rw [D.planeCoord_add, ← D.scale_mul_meridianRadius]
  ext j
  fin_cases j
  · simp
    ring
  · simp
    ring

end MarkDiscs

namespace MarkDiscs

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (hf : S.surface.orientation.Preserves S'.surface.orientation f)
  (hmarks : MarkedPoint.map f '' S.marks = S'.marks)

/-- Every vertical ribbon of the mapping cylinder has a meridian on which minus the value of the
class is the degree of its colour. The projection of the loop to the surface is the small circle around the
marked point, run counterclockwise exactly when the point is positive. -/
theorem exists_meridian_apply (hbase : ∀ i, f (S.base i) ∈ range S'.base) (i : Fin n) :
    ∃ (h : (D.cylinderGraph f hf hmarks).nhd.Nonempty) (p u v : ℝ × ℝ × ℝ)
      (y : ↥((D.cylinderGraph f hf hmarks).support)ᶜ) (γ : Path y y),
      (D.cylinderGraph f hf hmarks).diagram.IsMeridianDisc i p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ (D.cylinderGraph f hf hmarks).nhd) ∧
      (∀ t : unitInterval, (γ t : ((BordismB.cylinder S'.surface).relabelIn f hf).carrier) =
        (D.cylinderGraph f hf hmarks).chart h
          (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      (∀ t : unitInterval, cylinderProj S'.surface
          (γ t : ((BordismB.cylinder S'.surface).relabelIn f hf).carrier) =
        D.disc i ((D.radius / 4) • !₂[Real.cos (2 * Real.pi * t),
          outward (D.mark i).positive * Real.sin (2 * Real.pi * t)])) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (D.cylinderClass f hf hmarks hbase))
        ((D.cylinderGraph f hf hmarks).diagram.colouring.ribbon i) := by
  have hne := D.nhd_nonempty i
  have hS := D.nonempty_of_nhd hne
  have hε := meridianRadius_pos n
  have hεw := meridianRadius_lt n
  have hδ := D.radius_pos
  have hδ1 := D.radius_le_one
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = outward (D.mark i).positive := ⟨_, rfl⟩
  have hσ : σ ^ 2 = 1 := by
    rw [hσdef]
    cases (D.mark i).positive <;> simp [outward]
  have hσabs : |σ| = 1 := by
    rw [hσdef]
    cases (D.mark i).positive <;> simp [outward]
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  -- the points of the meridian circle
  set q : ℝ → ℝ × ℝ × ℝ := fun θ =>
    ((tubeCentre n i).1 + Real.cos θ * meridianRadius n,
      (tubeCentre n i).2 + Real.sin θ * (σ * meridianRadius n), 1 / 2) with hq
  have hbound : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 →
      |x * meridianRadius n| < tubeWidth n ∧ |y * (σ * meridianRadius n)| < tubeWidth n := by
    intro x y hx hy
    constructor
    · rw [abs_mul, abs_of_pos hε]
      nlinarith
    · rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hε]
      nlinarith
  have hq_tube : ∀ θ, ((q θ).1, (q θ).2.1) ∈ tube n i := fun θ =>
    add_mem_tube i (hbound (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).1
      (hbound (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).2
  have hq_mem : ∀ θ, q θ ∈ D.nhd := fun θ => ⟨⟨i, hq_tube θ⟩, by norm_num [hq]⟩
  have hchart : ∀ θ, D.chart (q θ) = cylinderPoint S'.surface (1 / 2)
      (D.disc i ((D.radius / 4) • !₂[Real.cos θ, σ * Real.sin θ])) := by
    intro θ
    rw [D.chart_of_mem (p := q θ) (hq_tube θ)]
    show cylinderPoint S'.surface (1 / 2) (D.disc i (D.planeCoord i
      ((tubeCentre n i).1 + Real.cos θ * meridianRadius n,
        (tubeCentre n i).2 + Real.sin θ * (σ * meridianRadius n)))) = _
    rw [D.planeCoord_meridian]
  have hnorm : ∀ θ, ‖(D.radius / 4) • (!₂[Real.cos θ, σ * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ =
      D.radius / 4 := by
    intro θ
    rw [norm_smul, norm_circle_point hσ, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnot : ∀ θ, D.chart (q θ) ∉ (D.cylinderGraph f hf hmarks).support := by
    intro θ h
    have h1 := (D.mem_support_cylinderGraph f hf hmarks _).1 h
    rw [hchart, cylinderProj_cylinderPoint] at h1
    have h2 := D.eq_zero_of_disc_mem (by rw [hnorm]; linarith) h1
    have h3 := hnorm θ
    rw [h2, norm_zero] at h3
    linarith
  have hcont : Continuous fun t : unitInterval => D.chart (q (2 * Real.pi * t)) := by
    refine D.contMDiffOn_chart.continuousOn.comp_continuous ?_ fun t => hq_mem _
    rw [hq]
    fun_prop
  let y : ↥((D.cylinderGraph f hf hmarks).support)ᶜ :=
    ⟨D.chart (q (2 * Real.pi * ((0 : unitInterval) : ℝ))), hnot _⟩
  let γ : Path y y :=
    { toFun := fun t => ⟨D.chart (q (2 * Real.pi * t)), hnot _⟩
      continuous_toFun := hcont.subtype_mk _
      source' := rfl
      target' := by
        refine Subtype.ext ?_
        show D.chart (q (2 * Real.pi * ((1 : unitInterval) : ℝ))) =
          D.chart (q (2 * Real.pi * ((0 : unitInterval) : ℝ)))
        simp [hq] }
  refine ⟨hne, ((tubeCentre n i).1, (tubeCentre n i).2, 1 / 2), (meridianRadius n, 0, 0),
    (0, σ * meridianRadius n, 0), y, γ, ⟨1 / 2, by norm_num, rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- the disc meets the drawing at its centre only
    intro x y' hxy hmem
    rw [meridian_point] at hmem
    have hx : |x| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hy : |y'| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rcases hmem with hmem | hmem
    · obtain ⟨_, ⟨j, rfl⟩, s, -, hs⟩ := hmem
      have hs' : ((tubeCentre n j).1, (tubeCentre n j).2, s) =
          ((tubeCentre n i).1 + x * meridianRadius n,
            (tubeCentre n i).2 + y' * (σ * meridianRadius n), (1 / 2 : ℝ)) := hs
      rw [Prod.mk.injEq, Prod.mk.injEq] at hs'
      obtain ⟨h1, h2, -⟩ := hs'
      have hj : tubeCentre n j ∈ tube n i := by
        have := add_mem_tube i (hbound hx hy).1 (hbound hx hy).2
        rwa [← h1, ← h2] at this
      have hji : j = i := eq_of_mem_tube (tubeCentre_mem_tube n j) hj
      subst hji
      constructor
      · have : x * meridianRadius n = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hε.ne'
      · have : y' * (σ * meridianRadius n) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h (mul_ne_zero hσ0 hε.ne')
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hmem
      exact c.elim0
  · -- the orientation of the disc
    have hd : deriv ((D.cylinderGraph f hf hmarks).diagram.strand i) (1 / 2) = (0, 0, 1) := by
      show deriv (D.points.curve i) (1 / 2) = _
      rw [MovingPoints.deriv_curve]
      simp [MovingPoints.velocity, points]
    rw [hd]
    show 0 < det3 (meridianRadius n, 0, 0) (0, σ * meridianRadius n, 0)
      (outward (D.mark i).positive • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    rw [← hσdef]
    simp only [det3, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    have : meridianRadius n * (σ * meridianRadius n * σ) = meridianRadius n ^ 2 * σ ^ 2 := by ring
    rw [this, hσ, mul_one]
    positivity
  · -- the disc lies in the domain of the chart
    intro a b hab
    rw [meridian_point]
    have ha : |a| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hb : |b| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    exact ⟨⟨i, add_mem_tube i (hbound ha hb).1 (hbound ha hb).2⟩, by norm_num⟩
  · -- the loop is the image of the boundary of the disc
    intro t
    rw [meridian_point]
    rfl
  · -- the projection of the loop to the surface
    intro t
    show cylinderProj S'.surface (D.chart (q (2 * Real.pi * t))) = _
    rw [hchart, cylinderProj_cylinderPoint, hσdef]
  · -- the value of the class
    have hev := relativeCohomology.evalLoop_map (R := ℤ)
      (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (D.projCompl f hf hmarks)
      (D.mapsTo_projCompl f hf hmarks hbase) γ S'.cohomologyClass
    have hγ : ∀ t : unitInterval, ((γ.map (D.projCompl f hf hmarks).continuous t :
        ↥(MarkedPoint.pt '' S'.marks)ᶜ) : S'.surface.carrier) =
        D.disc i ((D.radius / 4) •
          !₂[Real.cos (2 * Real.pi * t), σ * Real.sin (2 * Real.pi * t)]) := by
      intro t
      show cylinderProj S'.surface (D.chart (q (2 * Real.pi * t))) = _
      rw [hchart, cylinderProj_cylinderPoint]
    show WeightModuleB.hasDegree r
      (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        (D.cylinderClass f hf hmarks hbase)) (D.mark i).colour
    rw [cylinderClass, hev]
    rcases hpos : (D.mark i).positive with _ | _
    · have hσ1 : σ = -1 := by rw [hσdef, hpos]; simp [outward]
      have hγ' : ∀ t : unitInterval, ((γ.map (D.projCompl f hf hmarks).continuous t :
          ↥(MarkedPoint.pt '' S'.marks)ᶜ) : S'.surface.carrier) =
          D.disc i ((D.radius / 4) •
            !₂[Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)]) := by
        intro t
        rw [hγ t, hσ1, neg_one_mul]
      rw [D.evalLoop_circle_neg i (by positivity) (by linarith) _ hγ', hpos]
      simp only [Bool.false_eq_true, if_false, neg_neg]
      exact (D.mark i).hasDegree
    · have hσ1 : σ = 1 := by rw [hσdef, hpos]; simp [outward]
      have hγ' : ∀ t : unitInterval, ((γ.map (D.projCompl f hf hmarks).continuous t :
          ↥(MarkedPoint.pt '' S'.marks)ᶜ) : S'.surface.carrier) =
          D.disc i ((D.radius / 4) •
            !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) := by
        intro t
        rw [hγ t, hσ1, one_mul]
      rw [D.evalLoop_circle i (by positivity) (by linarith) _ hγ', hpos]
      simp only [if_true, neg_neg]
      exact (D.mark i).hasDegree

/-- Every vertical ribbon of the mapping cylinder has a meridian on which minus the value of the
class is the degree of its colour. -/
theorem exists_meridian (hbase : ∀ i, f (S.base i) ∈ range S'.base) (i : Fin n) :
    ∃ (h : (D.cylinderGraph f hf hmarks).nhd.Nonempty) (p u v : ℝ × ℝ × ℝ)
      (y : ↥((D.cylinderGraph f hf hmarks).support)ᶜ) (γ : Path y y),
      (D.cylinderGraph f hf hmarks).diagram.IsMeridianDisc i p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ (D.cylinderGraph f hf hmarks).nhd) ∧
      (∀ t : unitInterval, (γ t : ((BordismB.cylinder S'.surface).relabelIn f hf).carrier) =
        (D.cylinderGraph f hf hmarks).chart h
          (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (D.cylinderClass f hf hmarks hbase))
        ((D.cylinderGraph f hf hmarks).diagram.colouring.ribbon i) := by
  obtain ⟨h, p, u, v, y, γ, h1, h2, h3, -, h4⟩ := D.exists_meridian_apply f hf hmarks hbase i
  exact ⟨h, p, u, v, y, γ, h1, h2, h3, h4⟩

/-- The mapping cylinder of a diffeomorphism `f` which preserves orientation and carries the
base points, the marked points and the class of `S` to those of `S'`: the cylinder over the
surface of `S'` with its incoming end read through `f`, the vertical ribbons over the marked
points, the pull-back of the class of `S'` along the projection, and the weight `0`. -/
def mappingCylinder (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass) : DecoratedCobordism S S' where
  toBordismB := (BordismB.cylinder S'.surface).relabelIn f hf
  graph := D.cylinderGraph f hf hmarks
  cohomologyClass := D.cylinderClass f hf hmarks hbase
  restrict_in := D.isPullbackOn_inEnd f hf hmarks hbase hclass
  restrict_out := D.isPullbackOn_outEnd f hf hmarks hbase
  compatible := D.exists_meridian f hf hmarks hbase
  weight := 0
  admissible := fun x hx => absurd hx (not_disjoint_connectedComponent_inEnd f hf x)

end MarkDiscs

end CGP

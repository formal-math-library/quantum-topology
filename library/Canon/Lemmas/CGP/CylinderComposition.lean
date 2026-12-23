/-
The gluing of the mapping cylinders of two diffeomorphisms of decorated surfaces.
-/
import Canon.Lemmas.CGP.CylinderGluing
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.Bordism.Cylinder

/-!
# Composition of mapping cylinders

For diffeomorphisms `f : S ≃ S'` and `g : S' ≃ S''` of decorated surfaces, the mapping cylinder
of `g ∘ f`, with the weight changed to `-μ(f_*(L), L', g^*(L''))`, is a gluing of the mapping
cylinders of `f` and of `g` along `S'`: the first cylinder is carried by `id × g` onto the
cylinder over `S''` and pushed below a middle level, and the second fills the part above it.

## Main results

* `BordismB.IsGluing.comp_left`: a gluing may be precomposed with an identification of its first
  bordism.
* `CGP.verticalFigure_map_image_marks`: vertical ribbons over marked points carried by a
  diffeomorphism.
* `CGP.DecoratedCobordism.exists_isGluing_mappingCylinders`: the composition law of mapping
  cylinders, with its weight.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Manifold Function QuantumGroup.UnrolledSl2

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- If `ψ` identifies the bordism `W'` with the bordism `W₁`, with the collars of the incoming
ends near the boundary and those of the outgoing ends near the boundary, then a gluing of `W₁`
and `W₂` is a gluing of `W'` and `W₂`, with the first map composed with `ψ`. -/
theorem IsGluing.comp_left {W₁ W' : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂)
    (ψ : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₁.carrier)
    (hψ : W'.orientation.Preserves W₁.orientation ψ)
    (hin : ∀ p, ψ (W'.inCollar p) = W₁.inCollar p)
    (hout : ∀ p, ψ (W'.outCollar p) = W₁.outCollar p) :
    IsGluing W' W₂ X (j₁ ∘ ψ) j₂ := by
  have himage : ∀ w, ψ w ∈ W₁.outCollar '' {p | p.1.1 0 = 0} →
      w ∈ W'.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w ⟨p, hp, hpw⟩
    exact ⟨p, hp, ψ.injective ((hout p).trans hpw)⟩
  have hbic : bicollar W' W₂ (j₁ ∘ ψ) j₂ = bicollar W₁ W₂ j₁ j₂ := by
    funext p
    simp only [bicollar, comp_apply, hout]
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  refine IsGluing.mk (h.continuous_left.comp ψ.continuous) h.continuous_right
    (h.injective_left.comp ψ.injective) h.injective_right ?_ (fun w₁ w₂ => ?_)
    (fun w hw => ?_) (fun w hw => ?_) h.isLocalDiffeomorphAt_right h.preservesAt_right
    (fun y => hbic ▸ h.isLocalDiffeomorphAt_bicollar y)
    ⟨ε, hε, fun p hp => (congrArg j₁ (hin p)).trans (hc p hp)⟩ h.exists_outCollar
  · rw [(show Surjective ψ from ψ.surjective).range_comp]
    exact h.range_union
  · rw [comp_apply, h.eq_iff]
    refine exists_congr fun y => and_congr_left' ?_
    rw [← hout, (show Injective ψ from ψ.injective).eq_iff]
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X.carrier (ψ.isLocalDiffeomorph w)
      (h.isLocalDiffeomorphAt_left _ fun hm => hw (himage w hm))
  · exact (h.preservesAt_left _ fun hm => hw (himage w hm)).comp (hψ w)
      ((h.isLocalDiffeomorphAt_left _ fun hm => hw (himage w hm)).mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) _)

end BordismB

namespace CGP

variable {r : ℕ}

/-- A composite of two diffeomorphisms which carry marked points onto marked points does so. -/
theorem MarkedPoint.map_trans_image {S S' S'' : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier}
    (hf : MarkedPoint.map f '' S.marks = S'.marks)
    (hg : MarkedPoint.map g '' S'.marks = S''.marks) :
    MarkedPoint.map (f.trans g) '' S.marks = S''.marks := by
  rw [image_congr fun p _ => MarkedPoint.map_trans f g p, ← hg, ← hf, image_image]

/-- If the diffeomorphism `g` carries the marked points of `S` onto those of `S'`, the vertical
ribbons of `S` for the parametrisation `j` read through `g` are those of `S'` for `j`. -/
theorem verticalFigure_map_image_marks {S S' : DecoratedSurface r} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hg : MarkedPoint.map g '' S.marks = S'.marks) (j : ℝ → S'.surface.carrier → X)
    (hj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y, MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) y) :
    verticalFigure S (fun t x => j t (g x)) = verticalFigure S' j := by
  have key : ∀ (p : MarkedPoint r S.surface) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → ∀ a b c : ℝ,
      (⟨j t (g p.pt),
        (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (g p.pt)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => j t (g x)) p.pt (-p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (g p.pt)) t 1,
        p.colour⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      ⟨j t (MarkedPoint.map g p).pt,
        (a * if (MarkedPoint.map g p).positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (MarkedPoint.map g p).pt) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) (MarkedPoint.map g p).pt
            (-(MarkedPoint.map g p).vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (MarkedPoint.map g p).pt) t 1,
        (MarkedPoint.map g p).colour⟩ := by
    intro p t ht a b c
    refine MarkDiscs.figurePoint_ext rfl rfl ?_ _
    have h := mfderiv_comp p.pt (hj t ht (g p.pt)) (g.mdifferentiable (by simp) p.pt)
    have h1 : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => j t (g x)) p.pt (-p.vec) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) (g p.pt)
          (-mfderiv (𝓡 2) (𝓡 2) g p.pt p.vec) := by
      refine (congrArg (fun A => A (-p.vec)) h).trans ?_
      exact congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) (g p.pt))
        ((mfderiv (𝓡 2) (𝓡 2) g p.pt).map_neg p.vec)
    rw [h1]
    rfl
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨MarkedPoint.map g p, hg ▸ mem_image_of_mem _ hp, t, ht, a, ha, b, hb, c,
      key p t ht a b c⟩
  · rintro ⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hg.symm ▸ hq
    exact ⟨p, hp, t, ht, a, ha, b, hb, c, (key p t ht a b c).symm⟩

/-- The class of a decorated surface pulled back along two diffeomorphisms is pulled back along
their composite. -/
theorem DecoratedSurface.isPullbackOn_trans {S S' S'' : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier}
    (hf : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass)
    (hg : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      S'.cohomologyClass S''.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (f.trans g)
      S.cohomologyClass S''.cohomologyClass := by
  obtain ⟨φ, hφ, hφf, hφc⟩ := hf
  obtain ⟨χ, hχ, hχg, hχc⟩ := hg
  refine ⟨χ.comp φ, hχ.comp hφ, fun x => (hχg (φ x)).trans (congrArg g (hφf x)), ?_⟩
  rw [← hφc, ← hχc]
  exact (relativeCohomology.map_map ℤ _ 1 χ φ hχ hφ _ _).symm

namespace MarkDiscs

variable [NeZero r] {S₁ S S' S'' : DecoratedSurface r} {n₁ n : ℕ} (D₁ : MarkDiscs S' n₁)
  (D : MarkDiscs S'' n) (a : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (ha : S₁.surface.orientation.Preserves S'.surface.orientation a)
  (hamarks : MarkedPoint.map a '' S₁.marks = S'.marks)
  (h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier)
  (hh : S.surface.orientation.Preserves S''.surface.orientation h)
  (hhmarks : MarkedPoint.map h '' S.marks = S''.marks)

/-- A continuous map between two cylinders which covers a diffeomorphism `k` of the surfaces
pulls the class of the projection of the second, relative to a set `T` of points over the base
points, back to the class of the first, when `k` pulls the class of the second surface back to
that of the first and the base points of the two ends go into `T`. -/
theorem isPullbackOn_cylinderClass_of_map (habase : ∀ i, a (S₁.base i) ∈ range S'.base)
    {k : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier}
    (hkmarks : MarkedPoint.map k '' S'.marks = S''.marks)
    (hk : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 k
      S'.cohomologyClass S''.cohomologyClass)
    {T : Set ↥((D.cylinderGraph h hh hhmarks).support)ᶜ}
    (hT : MapsTo (D.projCompl h hh hhmarks) T (Subtype.val ⁻¹' range S''.base))
    {j : (BordismB.cylinder S'.surface).carrier → (BordismB.cylinder S''.surface).carrier}
    (hj : Continuous j)
    (hproj : ∀ z, cylinderProj S''.surface (j z) = k (cylinderProj S'.surface z))
    (hjT : ∀ z ∈ (D₁.cylinderGraph a ha hamarks).basePoints,
      ∀ w : ↥((D.cylinderGraph h hh hhmarks).support)ᶜ, w.1 = j z.1 → w ∈ T) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j
      (D₁.cylinderClass a ha hamarks habase)
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (D.projCompl h hh hhmarks) hT S''.cohomologyClass) := by
  obtain ⟨χ, hχ, hχk, hχc⟩ := hk
  have hnot : ∀ z : ↥((D₁.cylinderGraph a ha hamarks).support)ᶜ,
      j z.1 ∉ (D.cylinderGraph h hh hhmarks).support := by
    intro z hz
    have h1 := (D.mem_support_cylinderGraph h hh hhmarks _).1 hz
    rw [hproj z.1, ← hkmarks] at h1
    obtain ⟨_, ⟨p, hp, rfl⟩, hpz⟩ := h1
    exact z.2 ((D₁.mem_support_cylinderGraph a ha hamarks _).2 ⟨p, hp, k.injective hpz⟩)
  let κ : C(↥((D₁.cylinderGraph a ha hamarks).support)ᶜ,
      ↥((D.cylinderGraph h hh hhmarks).support)ᶜ) :=
    ⟨fun z => ⟨j z.1, hnot z⟩, (hj.comp continuous_subtype_val).subtype_mk _⟩
  have hκ : MapsTo κ (D₁.cylinderGraph a ha hamarks).basePoints T :=
    fun z hz => hjT z hz (κ z) rfl
  refine ⟨κ, hκ, fun _ => rfl, ?_⟩
  have hcomp : (D.projCompl h hh hhmarks).comp κ = χ.comp (D₁.projCompl a ha hamarks) :=
    ContinuousMap.ext fun z => Subtype.ext
      ((hproj z.1).trans (hχk (D₁.projCompl a ha hamarks z)).symm)
  have hgf : MapsTo ((D.projCompl h hh hhmarks).comp κ)
      (D₁.cylinderGraph a ha hamarks).basePoints (Subtype.val ⁻¹' range S''.base) :=
    fun z hz => hT (hκ hz)
  have hpχ : MapsTo (χ.comp (D₁.projCompl a ha hamarks))
      (D₁.cylinderGraph a ha hamarks).basePoints (Subtype.val ⁻¹' range S''.base) :=
    fun z hz => hχ (D₁.mapsTo_projCompl a ha hamarks habase hz)
  have e1 := relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (D.projCompl h hh hhmarks) κ hT hκ S''.cohomologyClass hgf
  have e2 := LinearMap.congr_fun (relativeCohomology.map_congr ℤ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 hgf hpχ hcomp) S''.cohomologyClass
  have e3 := relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    χ (D₁.projCompl a ha hamarks) hχ (D₁.mapsTo_projCompl a ha hamarks habase)
    S''.cohomologyClass hpχ
  exact e1.trans (e2.trans (e3.symm.trans (congrArg _ hχc)))

end MarkDiscs

namespace DecoratedCobordism

variable [NeZero r] {S S' S'' : DecoratedSurface r}

/-- **Composition of mapping cylinders.**  If the diffeomorphisms `f` from `S` to `S'` and `g`
from `S'` to `S''` preserve orientation and carry base points, marked points and classes onto
those of the target, they have mapping cylinders with a gluing `X` along `S'`, whose weight is
`-μ(f_*(L), L', g^*(L''))` and which with the weight `0` is a mapping cylinder of `g ∘ f`. -/
theorem exists_isGluing_mappingCylinders
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hfbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hfmarks : MarkedPoint.map f '' S.marks = S'.marks)
    (hfclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass)
    (g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier)
    (hg : S'.surface.orientation.Preserves S''.surface.orientation g)
    (hgbase : ∀ i, g (S'.base i) ∈ range S''.base)
    (hgmarks : MarkedPoint.map g '' S'.marks = S''.marks)
    (hgclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      S'.cohomologyClass S''.cohomologyClass) :
    ∃ (M : DecoratedCobordism S S') (N : DecoratedCobordism S' S'')
      (X : DecoratedCobordism S S''),
      M.IsMappingCylinder f ∧ N.IsMappingCylinder g ∧ M.IsGluing N X ∧
        ({ X with weight := 0 } : DecoratedCobordism S S'').IsMappingCylinder (f.trans g) ∧
        ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1),
          S'.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
          X.weight = -β.maslovIndexB
            (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) S'.lagrangian
            (S''.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩)) := by
  obtain ⟨n', ⟨D'⟩⟩ := exists_markDiscs S'
  obtain ⟨n'', ⟨D⟩⟩ := exists_markDiscs S''
  -- the composite diffeomorphism
  have hh : S.surface.orientation.Preserves S''.surface.orientation (f.trans g) :=
    Manifold.Orientation.Preserves.diffeomorph_trans hf hg
  have hhbase : ∀ i, (f.trans g) (S.base i) ∈ range S''.base := by
    intro i
    obtain ⟨j, hj⟩ := hfbase i
    exact (congrArg g hj) ▸ hgbase j
  have hhmarks : MarkedPoint.map (f.trans g) '' S.marks = S''.marks :=
    MarkedPoint.map_trans_image hfmarks hgmarks
  have hhclass := DecoratedSurface.isPullbackOn_trans hfclass hgclass
  have hg' : S''.surface.orientation.Preserves S'.surface.orientation g.symm :=
    preserves_symm g hg
  obtain ⟨β, hβ, hL⟩ := S'.isLagrangian
  set μ := β.maslovIndexB
    (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) S'.lagrangian
    (S''.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩)) with hμ
  let M : DecoratedCobordism S S' := D'.mappingCylinder f hf hfmarks hfbase hfclass
  let N : DecoratedCobordism S' S'' := D.mappingCylinder g hg hgmarks hgbase hgclass
  let Y : DecoratedCobordism S S'' := D.mappingCylinder (f.trans g) hh hhmarks hhbase hhclass
  let X : DecoratedCobordism S S'' := { Y with weight := -μ }
  have hYc : Y.IsMappingCylinder (f.trans g) := ⟨cylinderDiffeomorph S''.surface,
    isCylinderMap_relabelIn_cylinder _ hh, D.figure_cylinderGraph _ hh hhmarks,
    ⟨D.projCompl _ hh hhmarks, D.mapsTo_projCompl _ hh hhmarks hhbase, fun _ => rfl, rfl⟩, rfl⟩
  refine ⟨M, N, X, ⟨cylinderDiffeomorph S'.surface, isCylinderMap_relabelIn_cylinder f hf,
    D'.figure_cylinderGraph f hf hfmarks,
    ⟨D'.projCompl f hf hfmarks, D'.mapsTo_projCompl f hf hfmarks hfbase, fun _ => rfl, rfl⟩,
    rfl⟩, ⟨cylinderDiffeomorph S''.surface, isCylinderMap_relabelIn_cylinder g hg,
    D.figure_cylinderGraph g hg hgmarks,
    ⟨D.projCompl g hg hgmarks, D.mapsTo_projCompl g hg hgmarks hgbase, fun _ => rfl, rfl⟩,
    rfl⟩, ?_, hYc, β, hβ, rfl⟩
  -- the gluing maps of the cylinder over `S''`
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨ρ, hρ⟩ := exists_isCylinderReparam
  obtain ⟨θ₁, h₁, h10, hθ₁⟩ := exists_height_collarTwist S''.surface hσ
  obtain ⟨θ₂, h₂, h21, hθ₂⟩ := exists_height_cylinderToOutCollar S''.surface hρ
  set C := BordismB.cylinder S''.surface
  set k₁ := collarTwist C.outCollar σ with hk₁
  set k₂ := cylinderToOutCollar C C (cylinderDiffeomorph S''.surface) ρ with hk₂
  have hj : BordismB.IsGluing C C C k₁ k₂ :=
    BordismB.isGluing_collarTwist_cylinderToOutCollar _ _ (cylinderDiffeomorph S''.surface) hσ hρ
      (fun _ => rfl) (fun _ => rfl)
  -- the middle end read through `g`
  have hmid : BordismB.IsGluing ((C.relabelIn (f.trans g) hh).relabelOut g.symm hg')
      N.toBordismB X.toBordismB k₁ k₂ := by
    refine (IsGluing.relabelOut_left_iff g hg).1 ?_
    have e : ∀ p : EuclideanHalfSpace 1 × S''.surface.carrier,
        C.outCollar (p.1, g (g.symm p.2)) = C.outCollar p := fun p => by
      rw [g.apply_symm_apply]
    exact (hj.relabelIn (f.trans g) hh).comp_left
      (W' := ((C.relabelIn (f.trans g) hh).relabelOut g.symm hg').relabelOut g hg)
      (Diffeomorph.refl (𝓡∂ (2 + 1)) C.carrier ∞) (Manifold.Orientation.Preserves.id _)
      (fun _ => rfl) e
  -- the first cylinder carried onto the cylinder over `S''`
  let Φ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      ((C.relabelIn (f.trans g) hh).relabelOut g.symm hg').carrier :=
    ((cylinderDiffeomorph S'.surface).trans
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr g)).trans
      (cylinderDiffeomorph S''.surface).symm
  have hΦ : ∀ t x, Φ (cylinderPoint S'.surface t x) = cylinderPoint S''.surface t (g x) := by
    intro t x
    show (cylinderDiffeomorph S''.surface).symm
      (Prod.map id g (cylinderDiffeomorph S'.surface (cylinderPoint S'.surface t x))) = _
    rw [cylinderDiffeomorph_cylinderPoint]
    rfl
  have hΦin : ∀ p, Φ (M.toBordismB.inCollar p) =
      ((C.relabelIn (f.trans g) hh).relabelOut g.symm hg').inCollar p := fun p =>
    (cylinderDiffeomorph S''.surface).injective
      ((cylinderDiffeomorph S''.surface).apply_symm_apply _)
  have hΦout : ∀ p, Φ (M.toBordismB.outCollar p) =
      ((C.relabelIn (f.trans g) hh).relabelOut g.symm hg').outCollar p := fun p =>
    (cylinderDiffeomorph S''.surface).injective
      ((cylinderDiffeomorph S''.surface).apply_symm_apply _)
  have hΦo : M.toBordismB.orientation.Preserves C.orientation Φ :=
    Manifold.Orientation.Preserves.diffeomorph_trans
      (Manifold.Orientation.Preserves.diffeomorph_trans (preserves_cylinderDiffeomorph _)
        (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hg
          mdifferentiable_id (g.mdifferentiable (by simp))))
      (preserves_cylinderDiffeomorph_symm _)
  have hglue : BordismB.IsGluing M.toBordismB N.toBordismB X.toBordismB (k₁ ∘ Φ) k₂ :=
    hmid.comp_left Φ hΦo hΦin hΦout
  -- points and projections
  have hproj₁ : ∀ z, cylinderProj S''.surface (k₁ (Φ z)) = g (cylinderProj S'.surface z) := by
    intro z
    obtain ⟨t, -, hz⟩ := exists_eq_cylinderPoint S'.surface z
    rw [hz, hΦ, h₁, cylinderProj_cylinderPoint, cylinderProj_cylinderPoint]
  have hproj₂ : ∀ z, cylinderProj S''.surface (k₂ z) = cylinderProj S''.surface z := by
    intro z
    obtain ⟨t, -, hz⟩ := exists_eq_cylinderPoint S''.surface z
    rw [hz, h₂, cylinderProj_cylinderPoint, cylinderProj_cylinderPoint]
  have hsuppM := D'.mem_support_cylinderGraph f hf hfmarks
  have hsuppN := D.mem_support_cylinderGraph g hg hgmarks
  have hsuppX := D.mem_support_cylinderGraph (f.trans g) hh hhmarks
  have hpt : ∀ x, g x ∈ MarkedPoint.pt '' S''.marks ↔ x ∈ MarkedPoint.pt '' S'.marks := by
    intro x
    rw [← hgmarks]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hpx⟩
      exact ⟨p, hp, g.injective hpx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨MarkedPoint.map g p, mem_image_of_mem _ hp, rfl⟩
  have houtM : ∀ x, M.toBordismB.outEnd x = cylinderPoint S'.surface 1 x :=
    relabelIn_cylinder_outEnd f hf
  have hinM : ∀ x, M.toBordismB.inEnd x = cylinderPoint S'.surface 0 (f x) :=
    relabelIn_cylinder_inEnd f hf
  have houtN : ∀ x, N.toBordismB.outEnd x = cylinderPoint S''.surface 1 x :=
    relabelIn_cylinder_outEnd g hg
  have hinN : ∀ x, N.toBordismB.inEnd x = cylinderPoint S''.surface 0 (g x) :=
    relabelIn_cylinder_inEnd g hg
  have houtX : ∀ x, X.toBordismB.outEnd x = cylinderPoint S''.surface 1 x :=
    relabelIn_cylinder_outEnd (f.trans g) hh
  have hinX : ∀ x, X.toBordismB.inEnd x = cylinderPoint S''.surface 0 (g (f x)) :=
    relabelIn_cylinder_inEnd (f.trans g) hh
  have hseam : ∀ y, k₁ (cylinderPoint S''.surface 1 y) = k₂ (cylinderPoint S''.surface 0 y) := by
    intro y
    rw [← cylinder_outEnd_eq, ← cylinder_inEnd_eq]
    exact (hj.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hd₁ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ (cylinderPoint S''.surface t x) := by
    intro t ht x
    refine (hj.isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp)
    rintro ⟨p, hp, hpx⟩
    rw [show p = (halfLineMk 0, p.2) from Prod.ext
      ((halfLineMk_coord p.1).symm.trans (congrArg halfLineMk hp)) rfl] at hpx
    have e := (cylinder_outEnd_eq S''.surface p.2).symm.trans hpx
    exact absurd (cylinderPoint_inj S''.surface ⟨zero_le_one, le_rfl⟩ (Ioo_subset_Icc_self ht)
      e).1 ht.2.ne'
  have hd₂ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ (cylinderPoint S''.surface t x) := by
    intro t ht x
    refine (hj.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)
    rintro ⟨p, hp, hpx⟩
    rw [show p = (halfLineMk 0, p.2) from Prod.ext
      ((halfLineMk_coord p.1).symm.trans (congrArg halfLineMk hp)) rfl] at hpx
    have e := (cylinder_inEnd_eq S''.surface p.2).symm.trans hpx
    exact absurd (cylinderPoint_inj S''.surface ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht)
      e).1 ht.1.ne
  -- the figures
  have hfigM : M.graph.figure =
      verticalFigure (X := M.toBordismB.carrier) S' (cylinderPoint S'.surface) :=
    D'.figure_cylinderGraph f hf hfmarks
  have hfigN : N.graph.figure =
      verticalFigure (X := N.toBordismB.carrier) S'' (cylinderPoint S''.surface) :=
    D.figure_cylinderGraph g hg hgmarks
  have hfigX : X.graph.figure =
      verticalFigure (X := X.toBordismB.carrier) S'' (cylinderPoint S''.surface) :=
    D.figure_cylinderGraph (f.trans g) hh hhmarks
  have hmapM : (verticalFigure (X := M.toBordismB.carrier) S'
      (cylinderPoint S'.surface)).map (k₁ ∘ Φ) =
      (verticalFigure S'' (cylinderPoint S''.surface)).map k₁ := by
    have hdΦ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (k₁ ∘ Φ) (cylinderPoint S'.surface t x) :=
      fun t ht x => ((hΦ t x).symm ▸ hd₁ t ht (g x)).comp _ (Φ.mdifferentiable (by simp) _)
    rw [verticalFigure_map S' _ _ (fun p _ t ht => hdΦ t ht p.pt)
        (fun p _ t ht => mdifferentiableAt_cylinderPoint_left S'.surface ht p.pt)
        (fun p _ t ht => (contMDiff_cylinderPoint_right S'.surface ht p.pt).mdifferentiableAt
          (by simp)),
      verticalFigure_map S'' _ _ (fun p _ t ht => hd₁ t ht p.pt)
        (fun p _ t ht => mdifferentiableAt_cylinderPoint_left S''.surface ht p.pt)
        (fun p _ t ht => (contMDiff_cylinderPoint_right S''.surface ht p.pt).mdifferentiableAt
          (by simp))]
    exact (congrArg (verticalFigure S')
      (funext fun t => funext fun x => congrArg k₁ (hΦ t x))).trans
      (verticalFigure_map_image_marks g hgmarks
        (fun t y => k₁ (cylinderPoint S''.surface t y)) fun t ht y => (hd₁ t ht y).comp y
          ((contMDiff_cylinderPoint_right S''.surface ht y).mdifferentiableAt (by simp)))
  refine ⟨k₁ ∘ Φ, k₂, hglue, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      have hz' := (hsuppX z).1 hz
      rcases (hglue.range_union ▸ mem_univ z : z ∈ range (k₁ ∘ Φ) ∪ range k₂) with
        ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, (hsuppM w).2 ((hpt _).1 (hproj₁ w ▸ hz')), rfl⟩
      · exact Or.inr ⟨w, (hsuppN w).2 (hproj₂ w ▸ hz'), rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (hsuppX _).2 ((hproj₁ w).symm ▸ (hpt _).2 ((hsuppM w).1 hw))
      · exact (hsuppX _).2 ((hproj₂ w).symm ▸ (hsuppN w).1 hw)
  · have e1 : (M.graph.figure.map (k₁ ∘ Φ)).1 =
        ((verticalFigure S'' (cylinderPoint S''.surface)).map k₁).1 := by
      rw [hfigM]
      exact congrArg Prod.fst hmapM
    refine Eq.trans ?_ (congrArg (· ∪ _) e1).symm
    rw [hfigN, hfigX]
    have hrange : range ((k₁ ∘ Φ) ∘ M.toBordismB.outEnd) = range (k₁ ∘ C.outEnd) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨g x, ?_⟩
        show k₁ (C.outEnd (g x)) = k₁ (Φ (M.toBordismB.outEnd x))
        rw [houtM, hΦ, cylinder_outEnd_eq]
      · rintro ⟨y, rfl⟩
        refine ⟨g.symm y, ?_⟩
        show k₁ (Φ (M.toBordismB.outEnd (g.symm y))) = k₁ (C.outEnd y)
        rw [houtM, hΦ, g.apply_symm_apply, cylinder_outEnd_eq]
    refine Eq.trans ?_ (verticalFigure_eq_map_union_map S'' hj.range_union hj.injective_left
      hj.injective_right hseam hd₁ hd₂ h₁ h₂ h10 h21 hθ₁ hθ₂)
    ext z
    exact and_congr_right' (not_congr (Set.ext_iff.1 hrange z.1))
  · rw [hfigM, hfigN, hfigX]
    show (∅ : Set _) = _ '' (∅ : Set _) ∪ _ '' (∅ : Set _)
    rw [image_empty, image_empty, union_self]
  · have hT : MapsTo (D.projCompl (f.trans g) hh hhmarks)
        (X.graph.basePoints ∪ Subtype.val ⁻¹'
          (((k₁ ∘ Φ) ∘ M.toBordismB.outEnd) '' range S'.base))
        (Subtype.val ⁻¹' range S''.base) := by
      rintro z (hz | ⟨_, ⟨i, rfl⟩, hbz⟩)
      · exact D.mapsTo_projCompl _ _ _ hhbase hz
      · show cylinderProj S''.surface z.1 ∈ range S''.base
        rw [← hbz]
        show cylinderProj S''.surface (k₁ (Φ (M.toBordismB.outEnd (S'.base i)))) ∈ range S''.base
        rw [hproj₁, houtM, cylinderProj_cylinderPoint]
        exact hgbase i
    refine ⟨relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hT
      S''.cohomologyClass, ?_, ?_, ?_⟩
    · refine D'.isPullbackOn_cylinderClass_of_map D f hf hfmarks _ hh hhmarks hfbase hgmarks
        hgclass hT (hj.continuous_left.comp Φ.continuous) hproj₁ ?_
      rintro z (⟨b, hb, hbz⟩ | ⟨b, hb, hbz⟩) w hw
      · refine Or.inl (Or.inl ⟨b, hb, ?_⟩)
        rw [hw, ← hbz]
        show X.toBordismB.inEnd b = k₁ (Φ (M.toBordismB.inEnd b))
        rw [hinM, hΦ, h₁, h10, hinX]
      · exact Or.inr ⟨b, hb, (congrArg (k₁ ∘ Φ) hbz).trans hw.symm⟩
    · refine D.isPullbackOn_cylinderClass_of_map D g hg hgmarks _ hh hhmarks hgbase
        (MarkDiscs.map_refl_image_marks S'') S''.isPullbackOn_refl hT hj.continuous_right
        hproj₂ ?_
      rintro z (⟨b, hb, hbz⟩ | ⟨b, hb, hbz⟩) w hw
      · refine Or.inr ⟨b, hb, ?_⟩
        rw [hw, ← hbz]
        show k₁ (Φ (M.toBordismB.outEnd b)) = k₂ (N.toBordismB.inEnd b)
        rw [houtM, hΦ, hinN, hseam]
      · refine Or.inl (Or.inr ⟨b, hb, ?_⟩)
        rw [hw, ← hbz]
        show X.toBordismB.outEnd b = k₂ (N.toBordismB.outEnd b)
        rw [houtN, h₂, h21, houtX]
    · refine D.isPullbackOn_cylinderClass_of_map D (f.trans g) hh hhmarks _ hh hhmarks hhbase
        (MarkDiscs.map_refl_image_marks S'') S''.isPullbackOn_refl hT continuous_id
        (fun _ => rfl) fun z hz w hw => Or.inl ((Subtype.ext hw : w = z) ▸ hz)
  · refine ⟨β, hβ, ?_⟩
    have hψM : IsCylinderMap M.toBordismB f (cylinderDiffeomorph S'.surface) :=
      isCylinderMap_relabelIn_cylinder f hf
    have hψN : IsCylinderMap N.toBordismB g (cylinderDiffeomorph S''.surface) :=
      isCylinderMap_relabelIn_cylinder g hg
    rw [hψM.pushLagrangian_eq S.lagrangian, hψN.pullLagrangian_eq S''.lagrangian]
    show -μ = 0 + 0 - μ
    ring

end DecoratedCobordism

end CGP

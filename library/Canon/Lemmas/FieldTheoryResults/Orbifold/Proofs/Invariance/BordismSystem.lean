/-
The coloured system of tetrahedra of a triangulated bordism.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlacementRelation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.TetrahedraSystem

/-!
# The system of tetrahedra of a triangulated bordism

With the colours of a special orbifold datum the free legs of the system of tetrahedra of a
triangulated bordism end at the barycentres of these triangles, with the signs of
the dual marked points and framed by half of their vectors: the vector of a dual marked point
goes from one vertex to another, the framing of a leg is half of such a vector.

## Main definitions

* `FieldTheoryResults.Orbifold.halfDualSurface D S τ`: the dual surface with the vectors halved.

## Main results

* `FieldTheoryResults.Orbifold.hasSmoothEnds_datumData`: the ends are smooth and the marked points match.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory AbstractSimplicialComplex
open scoped Manifold ContDiff
open DGGPR DefectTQFT

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

section Surface

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The marked point dual to a triangle, with half its vector. -/
def halfDualMark {F : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation F)
    (r : τ.toTriangulation.Simplex 2) : MarkedPoint C F where
  pt := (D.dualMark τ r).pt
  positive := (D.dualMark τ r).positive
  vec := (2⁻¹ : ℝ) • (D.dualMark τ r).vec
  vec_ne_zero := smul_ne_zero (by norm_num) (D.dualMark τ r).vec_ne_zero
  colour := (D.dualMark τ r).colour

/-- The surface dual to a triangulation, with the vectors of the marked points halved. -/
def halfDualSurface (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    DecoratedSurface C where
  toExtendedSurface := S
  marks := Set.range (halfDualMark D τ)
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    rw [triangleLine_zero_injective h]

end Surface

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

section End

variable {Z : BordismB.ClosedOrientedManifold 2} {σ : OrderedTriangulation Z}
  {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (hι : StrictMono ι)

include hι in
/-- Around its barycentre a free face is a once differentiable parametrisation of its triangle,
which runs along the line of the dual marked point with half its speed. -/
theorem exists_endGerm {incl : Z.carrier → W.carrier}
    (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = incl (σ.toTriangulation.toHomeomorph y))
    {a : Fin (orbifoldSystem t).card × Fin 4} {r : σ.toTriangulation.Simplex 2}
    (h : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image ι) :
    ∃ g : ℝ × ℝ → Z.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 0,
        (orbifoldSystem t).chart a.1 (TetraSystem.inward a.2 z.1 z.2 0) = incl (g z)) ∧
      (fun u : ℝ => g (u, 0)) =ᶠ[𝓝 0] triangleLine r := by
  classical
  obtain ⟨g, hg, hgc, hinj⟩ := σ.isOfClass.2 r.1 r.2.1
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin σ.toTriangulation.numVertices → ℝ) :=
    LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ (r.vertex ∘ Fin.rev))
  let G : ℝ × ℝ → Z.carrier := fun z => g (A (TetraSystem.faceWeights z.1 z.2))
  have hU : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1| < 1 / 6 ∧ |z.2| < 1 / 6 :=
    eventually_abs_lt (by norm_num)
  have hvr : ∀ i, (r.vertex ∘ Fin.rev) i ∈ r.1 := fun i => Finset.orderEmbOfFin_mem _ _ _
  have hmem : ∀ z : ℝ × ℝ, |z.1| < 1 / 6 → |z.2| < 1 / 6 →
      A (TetraSystem.faceWeights z.1 z.2) ∈ closedFace r.1 := fun z h₁ h₂ =>
    map_mem_closedFace (r.vertex ∘ Fin.rev) hvr ⟨_, TetraSystem.faceWeights_mem h₁ h₂⟩
  set U : Set (ℝ × ℝ) := {z | |z.1| < 1 / 6 ∧ |z.2| < 1 / 6}
  let D₀ : ℝ × ℝ →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,
    ContinuousLinearMap.snd ℝ ℝ ℝ,
    -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)]
  have hw : (fun z : ℝ × ℝ => TetraSystem.faceWeights z.1 z.2) =
      fun z => (fun _ => (1 / 3 : ℝ)) + D₀ z := by
    funext z i
    fin_cases i <;> simp [TetraSystem.faceWeights, D₀]
    ring
  have haff : HasFDerivAt (fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2)) (A.comp D₀) 0 := by
    rw [show (fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2)) =
      fun z => A (fun _ => 1 / 3) + A.comp D₀ z from funext fun z => by
        rw [congrFun hw z, map_add]; rfl]
    exact ((A.comp D₀).hasFDerivAt (x := (0 : ℝ × ℝ))).const_add _
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin σ.toTriangulation.numVertices → ℝ) 1
      fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2) := by
    refine ContDiff.contMDiff (A.contDiff.comp ?_)
    rw [hw]
    exact contDiff_const.add D₀.contDiff
  refine ⟨G, (hgc.comp hsm.contMDiffOn fun z hz => hmem z hz.1 hz.2).contMDiffAt
    (s := U) hU, ?_, ?_, ?_⟩
  · have h0 := hU.self_of_nhds
    have hy := hmem 0 h0.1 h0.2
    have hL := ((hgc _ hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    have hG := hL.comp (0 : ℝ × ℝ) (f := fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2))
      (haff.hasMFDerivAt.hasMFDerivWithinAt (s := U)) fun z hz => hmem z hz.1 hz.2
    have hG' := hG.hasMFDerivAt hU
    rw [show G = g ∘ fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2) from rfl, hG'.mfderiv]
    set L := mfderivWithin 𝓘(ℝ, Fin σ.toTriangulation.numVertices → ℝ) (𝓡 2) g (closedFace r.1)
      (A (TetraSystem.faceWeights (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2))
    let Φ : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((show (Fin σ.toTriangulation.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) from L).comp
        (A.comp D₀)).toLinearMap
    have key : Function.Injective Φ := by
      refine (injective_iff_map_eq_zero Φ).2 fun v hv0 => ?_
      have hAv : A (D₀ v) = 0 := by
        refine hinj _ hy L hL _ (fun i hi => ?_) ?_ hv0
        · show FunOnFinite.linearMap ℝ ℝ (r.vertex ∘ Fin.rev) (D₀ v) i = 0
          rw [FunOnFinite.linearMap_apply_apply]
          refine Finset.sum_eq_zero fun b hb => absurd ?_ hi
          rw [← (Finset.mem_filter.1 hb).2]
          exact hvr b
        · show ∑ i, FunOnFinite.linearMap ℝ ℝ (r.vertex ∘ Fin.rev) (D₀ v) i = 0
          simp only [FunOnFinite.linearMap_apply_apply]
          rw [Finset.sum_fiberwise]
          simp [D₀, Fin.sum_univ_three]
      have hi : ∀ i, D₀ v i = 0 := fun i => by
        have e := congrFun hAv ((r.vertex ∘ Fin.rev) i)
        change FunOnFinite.linearMap ℝ ℝ (r.vertex ∘ Fin.rev) (D₀ v) ((r.vertex ∘ Fin.rev) i) = 0
          at e
        rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single_of_mem i (by simp)
          (fun b hb hne => absurd ((r.vertex.injective.comp Fin.rev_injective)
            (Finset.mem_filter.1 hb).2) hne)] at e
        exact e
      exact Prod.ext (hi 0) (hi 1)
    exact ⟨key, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
      (by simp)).1 key :)⟩
  · filter_upwards [hU] with z hz
    rw [TetraSystem.chart_inward_face _ a hz.1 hz.2, orbifoldSystem_cell]
    set q : stdSimplex ℝ (Fin 3) := ⟨_, TetraSystem.faceWeights_mem hz.1 hz.2⟩
    have hpt : g (A (TetraSystem.faceWeights z.1 z.2)) = σ.toTriangulation.toHomeomorph
        ⟨stdSimplex.map (r.vertex ∘ Fin.rev) q,
          σ.toTriangulation.complex.map_mem_realization _ r.2.1 hvr q⟩ :=
      hg ⟨_, σ.toTriangulation.complex.map_mem_realization _ r.2.1 hvr q⟩
        (map_mem_closedFace (r.vertex ∘ Fin.rev) hvr q)
    show _ = incl (g (A (TetraSystem.faceWeights z.1 z.2)))
    rw [hpt]
    refine happly _ _ fun v => ?_
    show (stdSimplex.map (orbifoldTet t a.1).vertex _ :
      Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (stdSimplex.map (r.vertex ∘ Fin.rev) q : Fin σ.toTriangulation.numVertices → ℝ) v
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, stdSimplex.map_coe,
      stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_congr (Finset.filter_congr fun i _ => by
      simp only [Function.comp_apply, Fin.rev_succAbove, vertex_of_face_eq t hι h,
        hι.injective.eq_iff]) fun _ _ => rfl
  · filter_upwards [Ioo_mem_nhds (show (-(1 / 6) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 6 by norm_num)] with u hu
    have hc : max (-1 / 3 : ℝ) (min (1 / 3) u) = u := by
      rw [min_eq_right (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
    obtain ⟨x, hx, hpt⟩ : ∃ x : stdSimplex ℝ (Fin 3),
        x.1 = ![1 / 3 - max (-1 / 3) (min (1 / 3) u), 1 / 3,
          1 / 3 + max (-1 / 3) (min (1 / 3) u)] ∧ triangleLine r u = r.toSingular x :=
      ⟨⟨_, _⟩, rfl, rfl⟩
    have e : A (TetraSystem.faceWeights u 0) =
        (stdSimplex.map r.vertex x : Fin σ.toTriangulation.numVertices → ℝ) := by
      show FunOnFinite.linearMap ℝ ℝ (r.vertex ∘ Fin.rev) (TetraSystem.faceWeights u 0) = _
      funext v
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply,
        Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [show ∀ i, x i = ![1 / 3 - u, 1 / 3, 1 / 3 + u] i from fun i => by
        have := congrFun hx i; rw [hc] at this; exact this]
      simp [TetraSystem.faceWeights, Fin.rev]
      ring
    show g (A (TetraSystem.faceWeights u 0)) = triangleLine r u
    rw [e, hpt]
    exact hg ⟨_, _⟩ (map_mem_closedFace r.vertex (Finset.orderEmbOfFin_mem _ _) x)

include hι in
/-- The framing of a free leg at an end is half the vector of the dual marked point. -/
theorem legFrame_eq_collarFlow {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
    {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        c (Manifold.halfLineMk 0, σ.toTriangulation.toHomeomorph y))
    {a : Fin (orbifoldSystem t).card × Fin 4} {r : σ.toTriangulation.Simplex 2}
    (h : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image ι) :
    TetraSystem.legFrame (V := W) (orbifoldSystem t) a 1 =
      CGP.collarFlow c (halfDualMark D σ r).pt (halfDualMark D σ r).vec 0 := by
  obtain ⟨g, hgc, -, hface, hline⟩ := exists_endGerm t hι
    (incl := fun y => c (Manifold.halfLineMk 0, y)) happly h
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 := hgc.mdifferentiableAt one_ne_zero
  have hp : triangleLine r 0 = g 0 := hline.self_of_nhds.symm
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 ((1 : ℝ), (0 : ℝ)) := by
    have hκ : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h1 := HasMFDerivAt.comp (f := fun u : ℝ => (u, (0 : ℝ))) (0 : ℝ)
      (hg.hasMFDerivAt : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g ((0 : ℝ), (0 : ℝ)) _)
      hκ.hasFDerivAt.hasMFDerivAt
    rw [← hline.mfderiv_eq]
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (g ∘ fun u : ℝ => (u, (0 : ℝ))) 0 (1 : ℝ) = _
    rw [h1.mfderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (0, 0)
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℝ)) (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  refine (TetraSystem.legFrame_one hface).trans ((tangentMap_collar hc hg 0 _).trans
    (congrArg (fun p : TangentBundle (𝓡 2) Z.carrier => CGP.collarFlow c p.1 p.2 0)
      (Manifold.tangentBundle_ext (v := ⟨g 0, _⟩)
        (w := ⟨(halfDualMark D σ r).pt, (halfDualMark D σ r).vec⟩) hp.symm ?_)))
  refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (2⁻¹ : ℝ) • v) hd.symm)
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) ?_).trans
    ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0).map_smul (2⁻¹ : ℝ) ((1 : ℝ), (0 : ℝ)))
  show _ = ((2⁻¹ : ℝ) * 1, (2⁻¹ : ℝ) * 0)
  norm_num

end End

section Datum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  (t : BordismTriangulation W τ τ')
  (w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ)

/-- **The coloured system of a triangulated bordism has smooth ends, and its free legs end at
the marked points dual to the triangles of the ends, framed by half their vectors.** -/
theorem hasSmoothEnds_datumData :
    HasSmoothEnds (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') (V := W)
      (datumData D (orbifoldSystem t) w) := by
  have hin : ∀ (y : τ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.inVertex v) =
        (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        W.inCollar (Manifold.halfLineMk 0, τ.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  have hout : ∀ (y : τ'.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.outVertex v) =
        (y : Fin τ'.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        W.outCollar (Manifold.halfLineMk 0, τ'.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.outVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, ?_⟩
  · rcases exists_end_triangle t ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨g, h1, h2, h3, -⟩ := exists_endGerm t t.strictMono_inVertex
        (incl := W.inEnd) hin hr
      exact Or.inl ⟨g, h1, h2, h3⟩
    · obtain ⟨g, h1, h2, h3, -⟩ := exists_endGerm t t.strictMono_outVertex
        (incl := W.outEnd) hout hr
      exact Or.inr ⟨g, h1, h2, h3⟩
  · rcases exists_end_triangle t ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨halfDualMark D τ r, ⟨r, rfl⟩, rfl, outgoing_inVertex t hr,
        legFrame_eq_collarFlow t t.strictMono_inVertex D W.isLocalDiffeomorph_inCollar hin hr⟩
    · exact Or.inr ⟨halfDualMark D τ' r, ⟨r, rfl⟩, rfl, outgoing_outVertex t hr,
        legFrame_eq_collarFlow t t.strictMono_outVertex D W.isLocalDiffeomorph_outCollar hout hr⟩
  · rintro p ⟨r, rfl⟩
    obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.inVertex)
      (Or.inl ⟨r.1, r.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans r.2.2)
    exact ⟨a, ha, congrArg Bundle.TotalSpace.proj (legFrame_eq_collarFlow t t.strictMono_inVertex
      D W.isLocalDiffeomorph_inCollar hin hr)⟩
  · rintro p ⟨r, rfl⟩
    obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.outVertex)
      (Or.inr ⟨r.1, r.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans r.2.2)
    exact ⟨a, ha, congrArg Bundle.TotalSpace.proj (legFrame_eq_collarFlow t t.strictMono_outVertex
      D W.isLocalDiffeomorph_outCollar hout hr)⟩

end Datum

end FieldTheoryResults.Orbifold

end

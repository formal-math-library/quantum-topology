/-
Two arc balls over the double of the round two-point sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBallPair
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Rays
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.FlatFilling
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets

/-!
# Two arc balls over the double of the round sphere

The sphere of a ball with an arc, given a quarter turn, has its two points at the poles with
framings in the directions of those of the polar sphere.  Fillings see directions of framings only,
so the two balls with one arc each fill the double of the round two-point sphere, in the
coordinates of space, and their vector stays not zero.

## Main results

* `DefectTQFT.ArcBall.isArcBalls_reframeOut`: arc balls see directions of framings only.
* `DefectTQFT.MappingCylinder.fillingVector_readRays_ne_zero`: reading through rays keeps a vector
  that is not zero.
* `DefectTQFT.ArcBall.exists_isArcBalls_doubleSurface`: the two balls over the double.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set Function RibbonGraphB DGGPR
open DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets DefectTQFT.MappingCylinder

noncomputable section

universe v u

namespace DefectTQFT.MappingCylinder

variable {C : Type u} {F F' : ClosedOrientedManifold 2}

/-- A diffeomorphism carries the same rays to the same rays. -/
theorem SameRays.map {s t : Set (MarkedPoint C F)} (h : SameRays s t)
    (f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F'.carrier) :
    SameRays (MarkedPoint.map f '' s) (MarkedPoint.map f '' t) := by
  have key : ∀ {s t : Set (MarkedPoint C F)}, RaysInto s t →
      RaysInto (MarkedPoint.map f '' s) (MarkedPoint.map f '' t) := by
    rintro s t hst _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpt, hpos, hcol, c, hc, hv⟩ := hst p hp
    refine ⟨_, mem_image_of_mem _ hq, congrArg f hpt, hpos, hcol, c, hc, ?_⟩
    obtain ⟨qpt, qpos, qvec, qne, qcol⟩ := q
    dsimp only at hpt hv
    subst hpt
    obtain rfl : qvec = c • p.vec := hv
    exact map_smul (mfderiv (𝓡 2) (𝓡 2) f p.pt) c p.vec
  exact ⟨key h.1, key h.2⟩

/-- Rays in disjoint unions. -/
theorem SameRays.union {s t : Set (MarkedPoint C F)} {s' t' : Set (MarkedPoint C F')}
    (h : SameRays s t) (h' : SameRays s' t') :
    SameRays (F := F.sum F') (MarkedPoint.inl '' s ∪ MarkedPoint.inr '' s')
      (MarkedPoint.inl '' t ∪ MarkedPoint.inr '' t') := by
  have key : ∀ {s t : Set (MarkedPoint C F)} {s' t' : Set (MarkedPoint C F')}, RaysInto s t →
      RaysInto s' t' → RaysInto (F := F.sum F') (MarkedPoint.inl '' s ∪ MarkedPoint.inr '' s')
        (MarkedPoint.inl '' t ∪ MarkedPoint.inr '' t') := by
    rintro s t s' t' h h' _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨q, hq, hpt, hpos, hcol, c, hc, hv⟩ := h p hp
      exact ⟨q.inl, Or.inl (mem_image_of_mem _ hq), congrArg Sum.inl hpt, hpos, hcol, c, hc, hv⟩
    · obtain ⟨q, hq, hpt, hpos, hcol, c, hc, hv⟩ := h' p hp
      exact ⟨q.inr, Or.inr (mem_image_of_mem _ hq), congrArg Sum.inr hpt, hpos, hcol, c, hc, hv⟩
  exact ⟨key h.1 h'.1, key h.2 h'.2⟩

variable {k : Type v} [Field k] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  {S T : DecoratedSurface C} {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}

/-- **A vector that is not zero stays so when read through rays.** -/
theorem fillingVector_readRays_ne_zero (hZ : IsGraphFunctor obj map μ ε)
    (hg : S.surface.orientation.Preserves T.surface.orientation g)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = T.lagrangian)
    (hr : SameRays (MarkedPoint.map g '' S.marks) T.marks)
    {M : DecoratedCobordism DecoratedSurface.empty S} (hM : fillingVector map ε M ≠ 0) :
    fillingVector map ε (readRays hr (M.relabelOut (rayIso g hg hL))) ≠ 0 := by
  have hg' : T.surface.orientation.Preserves S.surface.orientation g.symm :=
    (rayIso g hg hL).symm.preserves
  have hL' : T.lagrangian.comap
      (singularCohomologyB.map ℝ ℝ 1 ⟨g.symm, g.symm.continuous⟩) = S.lagrangian :=
    (rayIso g hg hL).symm.comap_lagrangian
  have hr' : SameRays (MarkedPoint.map g.symm '' T.marks) S.marks := by
    have h := (hr.map g.symm).symm
    rwa [show MarkedPoint.map g.symm '' (MarkedPoint.map g '' S.marks) = S.marks from
      (rayIso g hg hL).symm.image_marks] at h
  obtain ⟨A, hA⟩ := exists_cylinder_of_sameRays hg hL hr
  obtain ⟨B, hB⟩ := exists_cylinder_of_sameRays hg' hL' hr'
  obtain ⟨I, hI, he⟩ := comp_of_sameRays hg' hL' hr' hZ (f := g) ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  rw [g.self_trans_symm] at hI
  have he' := (hZ.map_id S I hI).symm.trans he
  intro h0
  refine hM ?_
  have h1 : fillingVector map ε M =
      (map B).hom (fillingVector map ε (readRays hr (M.relabelOut (rayIso g hg hL)))) := by
    have h2 := map_readRays_relabelOut hg hL hr hZ M hA
    simp only [fillingVector, h2]
    exact (congrArg (fun r : obj S ⟶ obj S => r.hom ((ε.hom ≫ map M).hom (1 : k))) he' :)
  rw [h1, h0, map_zero]

end DefectTQFT.MappingCylinder

namespace DefectTQFT.ArcBall

/-- The reflection of space in the plane orthogonal to `v`. -/
def axisRefl (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Submodule.span ℝ {v})ᗮ.reflection

theorem det_axisRefl {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    LinearMap.det ((axisRefl v).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1

/-- The quarter turn as an isometry: two reflections. -/
def turnIsometry : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (axisRefl (toE3 (1, 0, -1))).trans (axisRefl (toE3 (1, 0, 0)))

theorem turnIsometry_toE3 (p : ℝ × ℝ × ℝ) : turnIsometry (toE3 p) = toE3 (rotation p) := by
  simp only [turnIsometry, axisRefl, LinearIsometryEquiv.trans_apply]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [toE3_apply, rotation_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    inner] <;> ring

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The quarter turn of the sphere as a diffeomorphism. -/
def turnSphere : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2 where
  toEquiv := Manifold.sphereEquiv turnIsometry
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) turnIsometry).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) turnIsometry.symm).of_le le_top

theorem coe_turnSphere : ⇑turnSphere = FlatDisc.turn := funext fun s => Subtype.ext <| by
  show turnIsometry s.1 = (ofSpace (rotation (spacePoint s))).1
  rw [val_ofSpace_of_sqLength ((FlatDisc.sqLength_rotation _).trans (sqLength_spacePoint s)),
    ← turnIsometry_toE3, toE3_spacePoint]

theorem preserves_turnSphere : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation turnSphere := by
  refine (Manifold.preserves_sphereEquiv_iff 2 turnIsometry).2 ?_
  rw [turnIsometry, show ((axisRefl (toE3 (1, 0, -1))).trans
      (axisRefl (toE3 (1, 0, 0)))).toLinearEquiv.toLinearMap =
        (axisRefl (toE3 (1, 0, 0))).toLinearEquiv.toLinearMap ∘ₗ
          (axisRefl (toE3 (1, 0, -1))).toLinearEquiv.toLinearMap from rfl, LinearMap.det_comp,
    det_axisRefl, det_axisRefl]
  · norm_num
  all_goals
    intro h
    simpa using congrArg Prod.fst (toE3_injective (h.trans (map_zero toE3).symm))

theorem vec_eq_smul {s t : S2} (h : s = t) (v : TangentSpace (𝓡 2) s) (w : TangentSpace (𝓡 2) t)
    {c : ℝ} (e : FlatDisc.spaceRate s v = c • FlatDisc.spaceRate t w) :
    (v : EuclideanSpace ℝ (Fin 2)) = c • (w : EuclideanSpace ℝ (Fin 2)) := by
  subst h
  refine CGP.spaceVector_injective s ?_
  rw [map_smul, ← FlatDisc.toE3_spaceRate, ← FlatDisc.toE3_spaceRate, e, map_smul]

variable {C : Type u}

/-- An end of the diameter, turned, is a pole, with twice the framing. -/
theorem map_turn_endMark (c : Bool → C) (r : Fin 2) :
    (MarkedPoint.map turnSphere (endMark ![c true, c false] r)).pt =
        (poleMark false c (decide (r = 0))).pt ∧
      (MarkedPoint.map turnSphere (endMark ![c true, c false] r)).colour =
        (poleMark false c (decide (r = 0))).colour ∧
      ((MarkedPoint.map turnSphere (endMark ![c true, c false] r)).vec :
          EuclideanSpace ℝ (Fin 2)) =
        (2 : ℝ) • ((poleMark false c (decide (r = 0))).vec : EuclideanSpace ℝ (Fin 2)) := by
  set b := decide (r = 0) with hb
  have hp : spacePoint (endPoint r) = (ribbonSign r, 0, 0) :=
    toE3_injective ((toE3_spacePoint _).trans ((coe_endPoint r).trans (by
      ext i; fin_cases i <;> simp [toE3_apply])))
  have hq : sqLength ((0, 0, heightSign b) : ℝ × ℝ × ℝ) = 1 := by
    cases b <;> norm_num [sqLength, heightSign]
  have hpt : turnSphere (endPoint r) = polarCap b (0, 0, heightSign b) := by
    rw [show polarCap b (0, 0, heightSign b) = polePt b from rfl, polePt_eq]
    refine (congrFun coe_turnSphere _).trans ?_
    rw [FlatDisc.turn, hp, rotation_apply]
    refine Subtype.ext ((val_ofSpace_of_sqLength ?_).trans ?_)
    · fin_cases r <;> simp [sqLength, ribbonSign]
    · rw [val_ofSpace (by cases b <;> norm_num [sqLength, heightSign])]
      ext i
      fin_cases r <;> fin_cases i <;>
        simp [hb, toE3_apply, sqLength, ribbonSign, heightSign]
  refine ⟨hpt, ?_, vec_eq_smul hpt _ _ ?_⟩
  · fin_cases r <;> rfl
  · have h1 : FlatDisc.spaceRate (endPoint r) (endMark ![c true, c false] r).vec = (0, 1, 0) := by
      refine toE3_injective (((FlatDisc.toE3_spaceRate _ _).trans
        (CGP.spaceVector_sphereTangent (endPoint r) (EuclideanSpace.single 1 1)
          (CGP.inner_single_one (endPoint_one r)))).trans ?_)
      ext i
      fin_cases i <;> simp [toE3_apply]
    have h2 : FlatDisc.spaceRate (polarCap b (0, 0, heightSign b)) (poleMark false c b).vec =
        (0, 1 / 2, 0) := by
      refine toE3_injective ((FlatDisc.toE3_spaceRate _ _).trans ?_)
      refine (congrArg (CGP.spaceVector _) (mfderiv_polarCap b
        (sqLength_shifted_pos b (inHemisphere_pole b)) (0, 1, 0))).trans ?_
      refine (spaceVector_mfderiv_ofSpace (sqLength_shifted_pos b (inHemisphere_pole b))).trans ?_
      have hs : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      congr 1
      cases b <;> norm_num [shifted, sqLength, heightSign, hs]
    show FlatDisc.spaceRate (turnSphere (endPoint r))
      (mfderiv (𝓡 2) (𝓡 2) turnSphere (endPoint r) (endMark ![c true, c false] r).vec) = _
    rw [h2]
    refine Eq.trans (b := rotation (0, 1, 0)) ?_ (by simp [rotation_apply])
    rw [coe_turnSphere]
    exact (FlatDisc.spaceRate_turn _ _).trans (congrArg rotation h1)

/-- The turned points are the poles, up to the lengths of the framings. -/
theorem sameRays_turn (c : Bool → C) :
    SameRays (MarkedPoint.map turnSphere '' (arcSphere ![c true, c false]).marks)
      (polarSphere false c).marks := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := map_turn_endMark c r
    exact ⟨_, mem_range_self _, h1.symm, rfl, h2.symm, 2⁻¹, by norm_num,
      (inv_smul_smul₀ two_ne_zero _).symm.trans (congrArg ((2 : ℝ)⁻¹ • ·) h3.symm)⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r : Fin 2, decide (r = 0) = b := by cases b <;> decide
    obtain ⟨h1, h2, h3⟩ := map_turn_endMark c r
    exact ⟨_, mem_image_of_mem _ (mem_range_self r), h1, rfl, h2, 2, two_pos, h3⟩

/-- The turned sphere, with its two points. -/
def turnIso (c : Bool → C) :
    SurfaceIso (arcSphere ![c true, c false])
      (rayTarget (S := arcSphere ![c true, c false]) (polarSphere false c) turnSphere) :=
  rayIso (S := arcSphere ![c true, c false]) (T := polarSphere false c) turnSphere
    preserves_turnSphere (by
      have h : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
        subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
      exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _)
        ((h.elim a 0) ▸ zero_mem _))

/-- The two turned spheres carry the rays to those of the double. -/
theorem sameRays_turn_sum (l r : Bool → C) :
    SameRays (MarkedPoint.map (ClosedOrientedManifold.sumCongr turnSphere turnSphere) ''
      ((arcSphere ![l true, l false]).sum (arcSphere ![r true, r false])).marks)
        (doubleSurface l r).marks := by
  have e := (SurfaceIso.sumCongr (turnIso l) (turnIso r)).image_marks
  refine Eq.subst (motive := fun s => SameRays s (doubleSurface l r).marks) e.symm ?_
  exact (sameRays_turn l).union (sameRays_turn r)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Arc balls see directions of framings only. -/
theorem isArcBalls_reframeOut {T : DecoratedSurface C} {ι : Type}
    {coord : T.surface.carrier → ι × (ℝ × ℝ × ℝ)} {colour : ι → Bool → C}
    {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
    {B : DecoratedCobordism DecoratedSurface.empty T} (hB : IsArcBalls coord colour coupon B)
    {m : Set (MarkedPoint C T.surface)} (hfin : m.Finite) (hinj : InjOn MarkedPoint.pt m)
    (h : SameRays T.marks m) :
    IsArcBalls (S := withMarks T m hfin hinj) coord colour coupon (reframeOut B hfin hinj h) := by
  obtain ⟨hw, Ψ, h1, h2, h3, h4, h5, h6, h7, δ, hδ, h8⟩ := hB
  refine ⟨hw, Ψ, h1, h2, h3, h4, h5, h6, ?_, δ, hδ, ?_⟩
  · rw [figure_reframeOut]
    exact h7
  · rw [figure_reframeOut]
    exact h8

/-- Arc balls read through rays. -/
theorem isArcBalls_readRays {S T : DecoratedSurface C} {ι : Type}
    {coord : S.surface.carrier → ι × (ℝ × ℝ × ℝ)} {coord' : T.surface.carrier → ι × (ℝ × ℝ × ℝ)}
    {colour : ι → Bool → C} {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
    {B : DecoratedCobordism DecoratedSurface.empty S} (hB : IsArcBalls coord colour coupon B)
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hg : S.surface.orientation.Preserves T.surface.orientation g)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = T.lagrangian)
    (hr : SameRays (MarkedPoint.map g '' S.marks) T.marks)
    (hc : ∀ s, coord (g.symm s) = coord' s) :
    IsArcBalls coord' colour coupon (readRays hr (B.relabelOut (rayIso g hg hL))) := by
  have h := isArcBalls_reframeOut (isArcBalls_relabelOut hB (rayIso g hg hL)) T.finite_marks
    T.injOn_pt hr
  rw [← funext hc]
  exact h

end DefectTQFT.ArcBall

namespace DefectTQFT.ArcBall

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Two arc balls over the double of the round sphere, with a vector that is not zero.** -/
theorem exists_isArcBalls_doubleSurface (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {colour : Fin 2 → Bool → C}
    (coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ) [∀ n, Simple (colour n true)]
    [∀ n, IsIso (coupon n)] :
    ∃ B : DecoratedCobordism DecoratedSurface.empty (doubleSurface (colour 0) (colour 1)),
      IsArcBalls (Sum.elim (fun p => ((0 : Fin 2), spacePoint p)) fun p => (1, spacePoint p))
          colour coupon B ∧
        fillingVector Z.map Z.unit B ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_isArcBalls_pair hθ hD Z
  obtain ⟨hball, hne⟩ := hM coupon
  let g := ClosedOrientedManifold.sumCongr turnSphere turnSphere
  have hg : ((arcSphere ![colour 0 true, colour 0 false]).sum
      (arcSphere ![colour 1 true, colour 1 false])).surface.orientation.Preserves
        (doubleSurface (colour 0) (colour 1)).surface.orientation g :=
    ClosedOrientedManifold.preserves_sumCongr preserves_turnSphere preserves_turnSphere
  have hL : ((arcSphere ![colour 0 true, colour 0 false]).sum
      (arcSphere ![colour 1 true, colour 1 false])).lagrangian.comap
        (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
          (doubleSurface (colour 0) (colour 1)).lagrangian := by
    have h : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  have hr := sameRays_turn_sum (colour 0) (colour 1)
  have hv := fillingVector_readRays_ne_zero
    (S := (arcSphere ![colour 0 true, colour 0 false]).sum
      (arcSphere ![colour 1 true, colour 1 false]))
    (T := doubleSurface (colour 0) (colour 1)) (g := g) Z.isGraphTQFT.1 hg hL hr
    (M := pairFilling M coupon) hne
  refine ⟨_, ?_, hv⟩
  have key : ∀ p : S2, ballPoint M (M.W.outEnd (turnSphere.symm p)) = spacePoint p := fun p => by
    refine (congrArg rotation (M.ι_outEnd (turnSphere.symm p))).trans ?_
    exact (FlatDisc.spacePoint_turn _).symm.trans (congrArg spacePoint
      ((congrFun coe_turnSphere _).symm.trans (turnSphere.apply_symm_apply p)))
  refine isArcBalls_readRays (S := (arcSphere ![colour 0 true, colour 0 false]).sum
      (arcSphere ![colour 1 true, colour 1 false]))
    (T := doubleSurface (colour 0) (colour 1)) (g := g) hball hg hL hr ?_
  rintro (p | p)
  exacts [Prod.ext rfl (key p), Prod.ext rfl (key p)]

end DefectTQFT.ArcBall

end

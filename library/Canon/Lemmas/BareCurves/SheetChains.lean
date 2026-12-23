/-
Lemmas only: four-chains that consist of two sheets over each part of a threefold.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.ChainSystems
import Canon.Lemmas.BareCurves.Linear.FieldMaps
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SmoothField
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists
import Canon.Lemmas.FurtherProofs.SkeinCount.Wall

/-!
# Four-chains of sheets

Each part of a totally real threefold bounds two sheets, which leave it in opposite directions.  A
vector at a point of the threefold is `J v` for one tangent vector `v`, up to a tangent vector.  So
the sheets are a four-chain that leaves the threefold in the directions `J v` and `-J v`, and they
may move with the time.

## Main results

* `BareCurves.exists_direction`: the vector field `v`.
* `BareCurves.exists_chainSystem_of_sheets`: the system of chains.
-/

open Filter Function Manifold Metric Module Set SkeinCount SkeinsOnBranes.Flat Topology
open TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Leaving

variable {U : Opens R3}

/-- The edge of a wall is smooth. -/
theorem contMDiff_wallEdge : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (wallEdge U) :=
  contMDiff_opens_iff.2 (contMDiff_edge.comp contMDiff_subtype_val)

/-- The derivative of the edge. -/
theorem mfderiv_wallEdge (m : U) (w : R3) :
    (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡∂ 4) (wallEdge U) m w) = edgeLinear w := by
  rw [mfderiv_codRestrict_opens (j := edge) (fun _ => rfl) (contMDiff_wallEdge.of_le (by simp))
    (contMDiff_edge.of_le (by simp))]
  exact mfderiv_edge _ _

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vectors in which moving sheets leave their edges depend smoothly on the point and the
time. -/
theorem contMDiff_mfderiv_single {f : ℝ → wall U → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, V) ∞ fun q : ℝ × wall U => f q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun q : ℝ × U => (show V from
      mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (f q.1) (wallEdge U q.2) (EuclideanSpace.single 0 1)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ).tangent ∞
      fun q : ℝ × U => (⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4).tangent ∞ fun q : ℝ × U =>
      (⟨wallEdge U q.2, EuclideanSpace.single 0 1⟩ : TangentBundle (𝓡∂ 4) (wall U)) :=
    (contMDiff_opens_vectorField (S := wall U) (contMDiff_modelSpace_constField (𝓡∂ 4)
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))).comp (contMDiff_wallEdge.comp contMDiff_snd)
  have h3 := (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).comp
    ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)))
  refine h3.congr fun q => ?_
  have h4 := mfderiv_comp (wallEdge U q.2) (g := fun q : ℝ × wall U => f q.1 q.2)
    (f := fun p => (q.1, p)) (hf.mdifferentiableAt (by simp))
    ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp))
  rw [mfderiv_prod_right] at h4
  exact DFunLike.congr_fun h4 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))

end Leaving

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {room : X → Room}

omit [FiniteDimensional ℝ E] in
/-- **Directions along a totally real threefold.**  The vectors `e` are `J v` for a vector field `v`
on the threefold, up to vectors tangent to it. -/
theorem exists_direction {U : Opens R3} {i : U → X} (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t)
    (hL : ∀ t m (x y : R3), (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) =
      (show E from J t (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m y)) → x = 0)
    (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room)
    (hri : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room x)) {e : ℝ × U → Room}
    (he : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Room) ∞ e) :
    ∃ v : ℝ → ∀ m : U, TangentSpace (𝓡 3) m,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
        (fun q : ℝ × U => (⟨q.2, v q.1 q.2⟩ : TangentBundle (𝓡 3) U)) ∧
      ∀ t m, ∃ w : R3, normalMap room (J t) i m (v t m) =
        e (t, m) + (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (room ∘ i) m) w := by
  obtain ⟨j, hj, hj'⟩ := exists_contDiffOn_fderiv_eq (hrs.comp hi)
  have hjd (m : U) (x : R3) : fderiv ℝ j m x =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) := by
    rw [(hj' m).2, mfderiv_comp m (hrs.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))]
    rfl
  -- the vectors `J v - w`
  let A (q : ℝ × U) : R3 × R3 →L[ℝ] Room :=
    (normalMap room (J q.1) i q.2).comp (.fst ℝ R3 R3) - (fderiv ℝ j q.2).comp (.snd ℝ R3 R3)
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3 × R3 →L[ℝ] Room) ∞ A := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3 →L[ℝ] Room) ∞
        fun q : ℝ × U => fderiv ℝ j q.2 := fun q =>
      ((hj.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).contDiffAt
        (U.isOpen.mem_nhds q.2.2)).contMDiffAt.comp q
          (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt
    exact ((contMDiff_normalMap hi hrs hJ).clm_comp contMDiff_const).sub
      (h1.clm_comp contMDiff_const)
  have hAi (q : ℝ × U) : Injective (A q) := by
    refine (injective_iff_map_eq_zero (A q)).2 fun p hp => ?_
    let K : E →L[ℝ] E := J q.1 (i q.2)
    let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i q.2
    have hK (x : E) : K (K x) = -x := congrArg (fun T : E →L[ℝ] E => T x)
      ((hJ q.1).isAlmostComplexStructure.comp_self (i q.2))
    have h1 : K (D p.1) = D p.2 := hri (i q.2) ((sub_eq_zero.1 hp).trans (hjd q.2 p.2))
    have h2 : p.2 = 0 := hL q.1 q.2 p.2 p.1 h1.symm
    have h3 : D p.1 = 0 := by
      have h4 := hK (D p.1)
      rw [h1, h2, map_zero, map_zero] at h4
      exact neg_eq_zero.1 h4.symm
    exact Prod.ext (hL q.1 q.2 p.1 0 (h3.trans (by
      show 0 = K (D 0)
      rw [map_zero, map_zero]))) h2
  have hAs (q : ℝ × U) : Surjective (A q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (A q).toLinearMap) (by
      rw [Module.finrank_prod, Module.finrank_prod]
      simp)).1 (hAi q)
  choose c hc using fun q => hAs q (e q)
  have hcs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3 × R3) ∞ c := fun q =>
    FurtherTheory.Faithful.contMDiffAt_of_clm_apply (hA q) ((funext hc : _ = e) ▸ he q) (hAi q)
  refine ⟨fun t m => (c (t, m)).1, fun q => ?_, fun t m => ⟨(c (t, m)).2, ?_⟩⟩
  · have h1 (x : R3) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m : U =>
        (⟨m, x⟩ : TangentBundle (𝓡 3) U) :=
      contMDiff_opens_vectorField (v := fun _ => x)
        (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
    exact contMDiffAt_clm_apply_field (g := fun q : ℝ × U => q.2) (B := fun _ => .id ℝ R3)
      (fun x => ((h1 x).comp contMDiff_snd).contMDiffAt)
      (contDiff_fst.contMDiff.contMDiffAt.comp q (hcs q))
  · rw [← (hj' m).2, ← hc (t, m)]
    exact (sub_add_cancel _ _).symm

variable {F : Set ℂ} {ι : Type} {part : R3 → ι} {piece : ι → Opens R3}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- The vectors in which the sheets over the parts of a threefold leave it are a smooth field. -/
private theorem exists_leaving (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room)
    (hp' : ∀ m ∈ thickening F, ∀ k, m ∈ piece k ↔ part m = k) {f : ∀ k, ℝ → wall (piece k) → X}
    (hf : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞
      fun q : ℝ × wall (piece k) => f k q.1 q.2) :
    ∃ e : ℝ × thickening F → Room, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Room) ∞ e ∧
      ∀ t k (m : piece k) (hm : m.1 ∈ thickening F), e (t, ⟨m, hm⟩) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (f k t (wallEdge _ m))
          (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) := by
  choose G hG hG' using fun k => exists_contDiffOn_eq (contMDiff_mfderiv_single
    (f := fun t w => room (f k t w)) (hrs.comp (hf k)))
  have h1 (k : ι) (t : ℝ) (m : piece k) : G k (t, m) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (f k t (wallEdge _ m))
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) := by
    refine (hG' k t m).trans ?_
    have h2 := mfderiv_comp (wallEdge _ m) (g := room) (f := f k t)
      (hrs.mdifferentiableAt (by simp))
      (((hf k).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
    exact DFunLike.congr_fun h2 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
  refine ⟨fun q => G (part q.2) (q.1, q.2), fun q => ?_, fun t k m hm => ?_⟩
  · have h2 : q.2.1 ∈ piece (part q.2) := (hp' q.2 q.2.2 _).2 rfl
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Room) ∞
        (fun q' : ℝ × thickening F => G (part q.2) (q'.1, q'.2)) q :=
      ((hG (part q.2)).contDiffAt (x := (q.1, q.2.1)) (prod_mem_nhds univ_mem
        ((piece (part q.2)).isOpen.mem_nhds h2))).contMDiffAt.comp q
          (contMDiffAt_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
      ((piece (part q.2)).isOpen.mem_nhds h2)] with q' hq'
    rw [(hp' q'.2 q'.2.2 (part q.2)).1 hq']
  · exact (congrArg (fun k => G k (t, m.1)) ((hp' m hm k).1 m.2)).trans (h1 k t m)

section Pairs

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] {f : ℝ → W → X} {g : ℝ → W' → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- A pair of moving sheets is smooth. -/
theorem contMDiff_pair
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞ fun q : ℝ × W => f q.1 q.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞ fun q : ℝ × W' => g q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞
      fun q : ℝ × (W ⊕ W') => Sum.elim (f q.1) (g q.1) q.2 := by
  rintro ⟨t, p | p⟩
  · refine ((hf.comp (contMDiff_fst.prodMk ((contMDiff_id.sumElim (contMDiff_const
      (c := p))).comp contMDiff_snd))).contMDiffAt (x := (t, Sum.inl p))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_range_inl.mem_nhds (mem_range_self p))] with ⟨s, q⟩ ⟨p', hp⟩
    obtain rfl : Sum.inl p' = q := hp
    rfl
  · refine ((hg.comp (contMDiff_fst.prodMk (((contMDiff_const (c := p)).sumElim contMDiff_id).comp
      contMDiff_snd))).contMDiffAt (x := (t, Sum.inr p))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_range_inr.mem_nhds (mem_range_self p))] with ⟨s, q⟩ ⟨p', hp⟩
    obtain rfl : Sum.inr p' = q := hp
    rfl

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  [ChartedSpace (EuclideanHalfSpace 4) W] [ChartedSpace (EuclideanHalfSpace 4) W'] in
/-- A pair of moving sheets is proper. -/
theorem isProperMap_pair (hf : IsProperMap fun q : ℝ × W => (q.1, f q.1 q.2))
    (hg : IsProperMap fun q : ℝ × W' => (q.1, g q.1 q.2)) :
    IsProperMap fun q : ℝ × (W ⊕ W') => (q.1, Sum.elim (f q.1) (g q.1) q.2) := by
  have h := (TopologicalFour.HalfSpaceModels.isProperMap_sumElim hf hg).comp
    (Homeomorph.prodSumDistrib (X := ℝ) (Y := W) (Z := W')).isProperMap
  refine (congrArg IsProperMap (funext fun q => ?_)).mp h
  obtain ⟨t, p | p⟩ := q <;> rfl

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- A moving sheet is proper at each time. -/
theorem isProperMap_at (hf : IsProperMap fun q : ℝ × W => (q.1, f q.1 q.2)) (t : ℝ) :
    IsProperMap (f t) := by
  have h1 : IsProperMap (Prod.mk t : W → ℝ × W) := by
    refine IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkRight t, ?_⟩
    convert isClosed_singleton (x := t) |>.preimage (continuous_fst (X := ℝ) (Y := W))
    ext q
    exact ⟨fun ⟨p, hp⟩ => hp ▸ rfl, fun h => ⟨q.2, Prod.ext (Eq.symm h) rfl⟩⟩
  exact isProperMap_of_comp_of_inj (g := Prod.mk t)
    (continuous_snd.comp (hf.continuous.comp h1.continuous)) (by fun_prop) (hf.comp h1)
    (Prod.mk_right_injective t)

end Pairs

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- The derivative of a sheet along its edge. -/
private theorem mfderiv_edgeLinear {U P : Opens R3} {i : U → X} (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {hP : P ≤ U} {f : wall P → X} (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f)
    (hfi : ∀ m, f (wallEdge P m) = i ⟨m, hP m.2⟩) (m : P) (w : R3) :
    (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (wallEdge P m) (edgeLinear w)) =
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hP m.2⟩ w) := by
  have h1 := mfderiv_comp m (g := f) (hf.mdifferentiableAt (by simp))
    (contMDiff_wallEdge.mdifferentiableAt (by simp))
  rw [show f ∘ wallEdge P = fun m : P => i ⟨m, hP m.2⟩ from funext hfi] at h1
  have h2 := (DFunLike.congr_fun h1 w).symm.trans
    (congrArg (fun L : R3 →L[ℝ] E => L w) (mfderiv_on_opens hi hP m))
  exact (congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (wallEdge P m)) (mfderiv_wallEdge m w)).symm.trans h2

/-- Parts of a Lagrangian threefold. -/
theorem isLagrangianEmbedding_part {σ : SymplecticForm 𝓘(ℝ, E) X} {U P : Opens R3} {i : U → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hP : P ≤ U) :
    σ.IsLagrangianEmbedding (𝓡 3) fun m : P => i ⟨m, hP m.2⟩ := by
  have hd (m : P) (v : R3) :
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) (fun m : P => i ⟨m, hP m.2⟩) m v) =
        mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hP m.2⟩ v :=
    congrArg (fun L : R3 →L[ℝ] E => L v) (mfderiv_on_opens hi.1.contMDiff hP m)
  refine ⟨⟨hi.1.isEmbedding.comp (.inclusion hP), hi.1.contMDiff.comp (contMDiff_inclusion hP),
    fun m v w h => hi.1.injective_mfderiv _ ((hd m v).symm.trans (h.trans (hd m w)))⟩, hi.2.1,
    fun m v w => ?_⟩
  exact (congrArg₂ (fun v w => σ.toFun (i ⟨m, hP m.2⟩) ![v, w]) (hd m v) (hd m w)).trans
    (hi.2.2 _ v w)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Restricted vector fields are smooth. -/
theorem contMDiff_restrictField {v : ∀ m : thickening F, TangentSpace (𝓡 3) m}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) (thickening F))) {P : Opens R3}
    (hP : P ≤ thickening F) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun m => (⟨m, restrictField v hP m⟩ : TangentBundle (𝓡 3) P) := fun m => by
  have h1 (x : R3) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun m : P => (⟨m, x⟩ : TangentBundle (𝓡 3) P) :=
    contMDiff_opens_vectorField (v := fun _ => x)
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
  exact contMDiffAt_clm_apply_field (g := id) (B := fun _ => .id ℝ R3)
    (fun x => (h1 x).contMDiffAt) ((contMDiff_field_opens hv).comp (contMDiff_inclusion hP) m)

/-- **Four-chains of sheets.**  Two moving sheets over each part of a Lagrangian threefold that
leave it in opposite directions are a system of chains.  Their direction is the vector field `v` for
which `J v` is tangent to the first sheet. -/
theorem exists_chainSystem_of_sheets {J : ℝ → EndoField E X} {i : thickening F → X}
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hσi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hic : IsClosed (range i)) (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, σ.IsTamed (J t))
    (hr : IsOpenEmbedding room) (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room)
    (hro : ∀ t (h : IsAlmostComplexStructure (J t)),
      (almostComplexOrientation h).Preserves roomOrientation room)
    (hp : ∀ k, piece k ≤ thickening F)
    (hp' : ∀ m ∈ thickening F, ∀ k, m ∈ piece k ↔ part m = k)
    {f g : ∀ k, ℝ → wall (piece k) → X}
    (hf : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞
      fun q : ℝ × wall (piece k) => f k q.1 q.2)
    (hg : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞
      fun q : ℝ × wall (piece k) => g k q.1 q.2)
    (hfp : ∀ k, IsProperMap fun q : ℝ × wall (piece k) => (q.1, f k q.1 q.2))
    (hgp : ∀ k, IsProperMap fun q : ℝ × wall (piece k) => (q.1, g k q.1 q.2))
    (hfi : ∀ k t m, f k t (wallEdge _ m) = i ⟨m, hp k m.2⟩)
    (hgi : ∀ k t m, g k t (wallEdge _ m) = i ⟨m, hp k m.2⟩)
    (hfr : ∀ k t p m, f k t p = i m → part m = k ∧ p.1.1 0 = 0)
    (hgr : ∀ k t p m, g k t p = i m → part m = k ∧ p.1.1 0 = 0)
    (hd : ∀ k t m,
      (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (g k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) =
        -(show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)))
    (hd' : ∀ k t (m : piece k) (w : R3),
      (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) ≠
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩ w)) :
    ∃ S : ChainSystem part J i,
      (∀ t (u : BareMap (range i)) k, S.hits k (t, 0) u univ =
        hitNumber ((halfOrientation.restrictOpens (wall (piece k))).sum
          (halfOrientation.restrictOpens (wall (piece k)))) univ (room ∘ u.toFun)
            (room ∘ Sum.elim (f k t) (g k t))) ∧
      ∀ k t (m : piece k) (v w : R3) (c : ℝ), 0 < c →
        (show E from J t (i ⟨m, hp k m.2⟩) (mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩ v)) =
          c • (show E from
            mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) +
          (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩ w) →
        ∃ c' : ℝ, 0 < c' ∧ S.direction (t, 0) m = c' • v := by
  have hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i :=
    FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hσi.1
  have hL (t : ℝ) (m : thickening F) (x y : R3)
      (h : (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) =
        (show E from J t (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m y))) : x = 0 :=
    eq_zero_of_threefoldDeriv_eq hσi (hσ t) h
  have hri (x : X) : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room x) :=
    (hro 0 (hJ 0).isAlmostComplexStructure x).bijective_mfderiv.1
  obtain ⟨e, he, he'⟩ := exists_leaving hrs hp' hf
  obtain ⟨v, hv, hv'⟩ := exists_direction hi.contMDiff hJ hL hrs hri he
  -- the direction of the first sheet
  have key (k t) (m : piece k) : ∃ w : R3,
      (show E from J t (i ⟨m, hp k m.2⟩) (mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩
        (v t ⟨m, hp k m.2⟩))) =
      (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) +
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩ w) := by
    obtain ⟨w, hw⟩ := hv' t ⟨m, hp k m.2⟩
    refine ⟨w, hri (i ⟨m, hp k m.2⟩) (hw.trans ?_)⟩
    rw [he' t k m (hp k m.2), hfi]
    have h1 := mfderiv_comp (⟨m, hp k m.2⟩ : thickening F) (hrs.mdifferentiableAt (by simp))
      (hi.contMDiff.mdifferentiableAt (by simp))
    refine Eq.trans ?_ (map_add (show E →L[ℝ] Room from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (i ⟨m, hp k m.2⟩)) _ _).symm
    exact congrArg _ (DFunLike.congr_fun h1 w)
  have hv0 (t m) : v t m ≠ 0 := fun h0 => by
    have hm := (hp' m m.2 _).2 rfl
    obtain ⟨w, hw⟩ := key (part m) t ⟨m, hm⟩
    let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
    let K : E →L[ℝ] E := J t (i m)
    have h1 : K (D (v t m)) = 0 := by rw [h0]; exact (congrArg K (map_zero D)).trans (map_zero K)
    refine hd' (part m) t ⟨m, hm⟩ (-w) ?_
    refine (eq_neg_of_add_eq_zero_left (hw.symm.trans h1)).trans (map_neg D w).symm
  have hvt (t) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun m => (⟨m, v t m⟩ : TangentBundle (𝓡 3) (thickening F)) :=
    hv.comp (contMDiff_const.prodMk contMDiff_id)
  have hft (k t) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (f k t) :=
    (hf k).comp (contMDiff_const.prodMk contMDiff_id)
  have hgt (k t) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (g k t) :=
    (hg k).comp (contMDiff_const.prodMk contMDiff_id)
  have hturn (k t) (m : piece k) : turnedField (J t) (fun m : piece k => i ⟨m, hp k m.2⟩)
      (restrictField (v t) (hp k)) m = (show E from J t (i ⟨m, hp k m.2⟩)
        (mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩ (v t ⟨m, hp k m.2⟩))) :=
    congrArg (J t (i ⟨m, hp k m.2⟩)) (congrArg (fun L : R3 →L[ℝ] E => L (v t ⟨m, hp k m.2⟩))
      (mfderiv_on_opens hi.contMDiff (hp k) m))
  have hC (k t) : IsFourChain (J t) (fun m : piece k => i ⟨m, hp k m.2⟩)
      ((Manifold.Orientation.euclidean 3).restrictOpens (piece k)) (restrictField (v t) (hp k))
      _ (Sum.elim (f k t) (g k t)) _ :=
    isFourChain_sumElim (hJ t).isAlmostComplexStructure (hσ t)
      (isLagrangianEmbedding_part hσi (hp k)) (contMDiff_restrictField (hvt t) (hp k))
      (fun m => hv0 t ⟨m, hp k m.2⟩) (hft k t) (hgt k t) (isProperMap_at (hfp k) t)
      (isProperMap_at (hgp k) t) (hfi k t) (hgi k t) (fun p ⟨m, hm⟩ => (hfr k t p _ hm.symm).2)
      (fun p ⟨m, hm⟩ => (hgr k t p _ hm.symm).2) (fun m => by
        obtain ⟨w, hw⟩ := key k t m
        refine ⟨w, (map_add _ _ _).trans ?_⟩
        rw [hturn]
        refine Eq.trans ?_ hw.symm
        exact congrArg _ (mfderiv_edgeLinear hi.contMDiff (hft k t) (hfi k t) m w))
      fun m => by
        obtain ⟨w, hw⟩ := key k t m
        refine ⟨-w, (map_add _ _ _).trans ?_⟩
        rw [hturn]
        refine Eq.trans ?_ (congrArg Neg.neg hw).symm
        refine Eq.trans ?_ (neg_add _ _).symm
        exact congrArg₂ (· + ·) (hd k t m) ((mfderiv_edgeLinear hi.contMDiff (hgt k t) (hgi k t) m
          (-w)).trans (map_neg (show R3 →L[ℝ] E from
            mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩) w))
  let C (k t) : FourChain (J t) (fun m : piece k => i ⟨m, hp k m.2⟩)
      ((Manifold.Orientation.euclidean 3).restrictOpens (piece k)) (restrictField (v t) (hp k)) :=
    { isAlmostComplexStructure := (hC k t).isAlmostComplexStructure
      exists_isLagrangianEmbedding := (hC k t).exists_isLagrangianEmbedding
      contMDiff_field := (hC k t).contMDiff_field
      field_ne_zero := (hC k t).field_ne_zero
      carrier := wall (piece k) ⊕ wall (piece k)
      orientation := _
      toFun := Sum.elim (f k t) (g k t)
      contMDiff := (hC k t).contMDiff
      isProperMap := (hC k t).isProperMap
      edge := _
      isBoundary := (hC k t).isBoundary
      apply_edge := (hC k t).apply_edge
      mem_range := (hC k t).mem_range
      exists_ray := (hC k t).exists_ray }
  obtain ⟨S, -, hS, hS'⟩ := exists_chainSystem hi hic hJ hL hr hrs hro hv hv0 hp hp' C
    (fun k t => Diffeomorph.refl (𝓡∂ 4) (wall (piece k) ⊕ wall (piece k)) ∞)
    (fun k t x => Manifold.Orientation.preservesAt_id _ x) (fun k => contMDiff_pair (hf k) (hg k))
    (fun k => isProperMap_pair (hfp k) (hgp k)) (fun k t p m hm h => hm (by
      rcases p with p | p
      · exact (hfr k t p m h).1
      · exact (hgr k t p m h).1))
  refine ⟨S, fun t u k => hS' t u univ k, fun k t m v' w c hc h => ⟨c⁻¹, inv_pos.2 hc, ?_⟩⟩
  obtain ⟨w₀, hw₀⟩ := key k t m
  let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hp k m.2⟩
  let K : E →L[ℝ] E := J t (i ⟨m, hp k m.2⟩)
  have hK (x : E) : K (K x) = -x := congrArg (fun T : E →L[ℝ] E => T x)
    ((hJ t).isAlmostComplexStructure.comp_self (i ⟨m, hp k m.2⟩))
  let x : R3 := v' - c • (show R3 from v t ⟨m, hp k m.2⟩)
  have h1 : K (D x) = D (w - c • w₀) := by
    have h2 : K (D v') = c • (show E from
        mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) + D w := h
    have h3 : K (D (v t ⟨m, hp k m.2⟩)) = (show E from
        mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (f k t) (wallEdge _ m) (EuclideanSpace.single 0 1)) + D w₀ := hw₀
    rw [map_sub, map_sub, map_smul, map_smul, h2, h3, map_sub, map_smul]
    module
  have h2 : w - c • w₀ = 0 := hL t ⟨m, hp k m.2⟩ _ x h1.symm
  have h3 : D x = 0 := by
    have h4 := hK (D x)
    rw [h1, h2, map_zero, map_zero] at h4
    exact neg_eq_zero.1 h4.symm
  have h4 : x = 0 := hL t ⟨m, hp k m.2⟩ x 0 (h3.trans (by
    show 0 = K (D 0)
    rw [map_zero, map_zero]))
  exact (hS t ⟨m, hp k m.2⟩).trans
    ((eq_inv_smul_iff₀ (β := R3) hc.ne').2 (sub_eq_zero.1 h4).symm)

end BareCurves

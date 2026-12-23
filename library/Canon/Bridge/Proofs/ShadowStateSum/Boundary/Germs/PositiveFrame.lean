/-
Frames that run positively round the singular edges in the charts.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Germs.Signs
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Setting
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Germs
import Canon.Bridge.Proofs.ShadowStateSum.Rows.MirroredFrame

/-!
# Positive frames

In a setting each vertex of the triangulated shadow has a chart, in whose middle the star of the
vertex is one of the models.  So every frame runs round all germs of one vertex in one sense, and
mirrored at the vertices where this is the negative one it runs positively round every germ.

## Main definitions

* `Canon.ShadowRow.middleCoord`: the coordinates in the middle of a chart;
* `Canon.ShadowRow.IsPositiveFrame`: every listing runs positively round its edge.

## Main results

* `Canon.ShadowRow.IsSetting.isStarChart`: the chart at a vertex is affine on the star;
* `Canon.ShadowRow.IsSetting.exists_positiveFrame`: a positive frame exists.
-/

open Set Filter Metric Topology Geometry Geometry.SimplicialComplex Canon.Ends Canon.GluingSpines

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The first three coordinates of a point in the chart at `v`. -/
def middleCoord (g : E → (Fin 4 → ℝ) → E) (v u : E) : Fin 3 → ℝ :=
  Fin.init (Function.invFunOn (g v) (Icc (-1) 1) u)

/-- The frame lists the triangles at each germ positively round its edge, as seen in the middle of
the chart at its vertex. -/
def IsPositiveFrame (g : E → (Fin 4 → ℝ) → E) {A : SimplicialComplex ℝ E} (G : A.GermFrame) :
    Prop :=
  ∀ v x, A.IsSingularEdge v x → ∀ i, 0 < germDet (middleCoord g v) G v x i

/-- Putting a point of the middle into the cube. -/
theorem init_snoc_zero (a : Fin 3 → ℝ) :
    Fin.init (Fin.snoc a 0 : Fin 4 → ℝ) = a ∧ (Fin.snoc a 0 : Fin 4 → ℝ) 3 = 0 :=
  ⟨Fin.init_snoc (α := fun _ : Fin 4 ↦ ℝ) _ _,
    Fin.snoc_last (α := fun _ : Fin 4 ↦ ℝ) _ _⟩

/-- The cube is the closed unit ball. -/
theorem mem_cube_iff_norm (p : Fin 4 → ℝ) : p ∈ Icc (-1 : Fin 4 → ℝ) 1 ↔ ‖p‖ ≤ 1 := by
  simp [pi_norm_le_iff_of_nonneg zero_le_one, abs_le, Pi.le_def, forall_and]

variable {W T K : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {g : E → (Fin 4 → ℝ) → E}

/-- **The chart at a vertex on its star.** -/
theorem IsSetting.isStarChart (h : IsSetting oW X T K g) {v : E} (hv : v ∈ X) :
    ∃ m ∈ ({SpineModel.disc, SpineModel.tripleLine, SpineModel.vertexCone} :
      Set (Set (Fin 3 → ℝ))), ∃ δ : ℝ, 0 < δ ∧
        IsStarChart (restrict K X) m (fun u ↦ δ • middleCoord g v u) v ∧
          δ • middleCoord g v v ∈ m := by
  obtain ⟨m, hm, δ, hδ, hδ1, hX⟩ := h.exists_model v hv
  have hinj := (h.isPositiveCube v hv).1.1
  obtain ⟨pv, hpv, hgv⟩ := h.exists_preimage v hv
  have hpvI : pv ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    (mem_cube_iff_norm pv).2 (mem_ball_zero_iff.1 hpv).le
  have hinv : ∀ {p}, p ∈ Icc (-1 : Fin 4 → ℝ) 1 →
      middleCoord g v (g v p) = Fin.init p := fun hp ↦ by
    rw [middleCoord, hinj.leftInvOn_invFunOn hp]
  have hvec : ∀ p : Fin 4 → ℝ, ![p 0, p 1, p 2] = Fin.init p := fun p ↦ by
    ext i; fin_cases i <;> rfl
  have hstar : ∀ t ∈ (restrict K X).faces, v ∈ t → ∀ x ∈ convexHull ℝ (t : Set E),
      x ∈ X ∧ ∃ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g v p = x ∧ p 3 = 0 ∧
        δ • middleCoord g v x ∈ m := fun t ht hvt x hx ↦ by
    have hxX : x ∈ X := h.fullSet_eq.subset (mem_biUnion (x := t) ht hx)
    obtain ⟨b, hb⟩ := h.exists_half v hv t ht.1 (subset_convexHull ℝ _ hvt)
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hb hx
    obtain ⟨hm', h3⟩ := (hX p hp).1 hxX
    exact ⟨hxX, p, hp, rfl, h3, by rw [hinv hp, ← hvec]; exact hm'⟩
  have hfin : (restrict K X).faces.Finite := h.isManifold.1.subset fun _ ht ↦ ht.1
  have hPv : middleCoord g v v = Fin.init pv := by
    have := hinv hpvI
    rwa [hgv] at this
  refine ⟨m, hm, δ, hδ,
    { card_le := h.card_le
      norm_lt := ?_
      mem := fun t ht hvt x hx ↦ (hstar t ht hvt x hx).2.choose_spec.2.2.2
      affine := fun t ht hvt ↦ ?_
      injective := fun s hs hvs t ht hvt x hx y hy hxy ↦ ?_
      cover := fun z hz x hx ↦ ?_ }, ?_⟩
  · show ‖δ • middleCoord g v v‖ < 1
    rw [hPv, norm_smul, Real.norm_of_nonneg hδ.le]
    have h1 : ‖Fin.init pv‖ ≤ ‖pv‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ norm_le_pi_norm pv i.castSucc
    have := mem_ball_zero_iff.1 hpv
    nlinarith
  · obtain ⟨b, hb⟩ := h.exists_half v hv t ht.1 (subset_convexHull ℝ _ hvt)
    obtain ⟨a, ha⟩ := h.exists_affine v hv t ht.1 (hb.trans (image_mono fun p hp ↦ hp.1))
    refine ⟨((δ • LinearMap.pi fun i : Fin 3 ↦ LinearMap.proj i.castSucc) :
      (Fin 4 → ℝ) →ₗ[ℝ] Fin 3 → ℝ).toAffineMap.comp a, fun x hx ↦ ?_⟩
    ext i
    fin_cases i <;> simp [middleCoord, ha hx]
  · obtain ⟨-, p, hp, rfl, hp3, -⟩ := hstar s hs hvs x hx
    obtain ⟨-, q, hq, rfl, hq3, -⟩ := hstar t ht hvt y hy
    have he := smul_right_injective _ hδ.ne' hxy
    rw [hinv hp, hinv hq] at he
    refine congrArg (g v) (funext fun i ↦ ?_)
    refine Fin.lastCases (hp3.trans hq3.symm) (fun j ↦ congrFun he j) i
  · -- a point inside an edge at the vertex is inside the cube
    have hvz : v ∈ ({v, z} : Finset E) := by simp
    obtain ⟨b, hb⟩ := h.exists_half v hv _ hz.1 (subset_convexHull ℝ _ hvz)
    obtain ⟨a, ha⟩ := h.exists_affine v hv _ hz.1 (hb.trans (image_mono fun p hp ↦ hp.1))
    obtain ⟨-, px, hpx, hgx, hpx3, -⟩ :=
      hstar _ hz hvz x (openFace_subset_convexHull _ hx)
    have hball : ‖px‖ < 1 := by
      obtain ⟨w, hw, hw1, hwx⟩ := id hx
      have hcub : ∀ u ∈ ({v, z} : Finset E), ‖a u‖ ≤ 1 := fun u hu ↦ by
        obtain ⟨-, q, hq, hgq, -⟩ := hstar _ hz hvz u (subset_convexHull ℝ _ hu)
        rw [← ha (subset_convexHull ℝ _ hu), ← hgq, hinj.leftInvOn_invFunOn hq]
        exact (mem_cube_iff_norm q).1 hq
      have hav : a v = pv := by
        have := hinj.leftInvOn_invFunOn hpvI
        rw [hgv] at this
        rw [← ha (subset_convexHull ℝ _ hvz), this]
      have hpxa : px = ∑ u ∈ ({v, z} : Finset E), w u • a u := by
        have h1 : a (∑ u ∈ ({v, z} : Finset E), w u • u) =
            ∑ u ∈ ({v, z} : Finset E), w u • a u := by
          rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw1,
            Finset.map_affineCombination _ _ _ hw1,
            Finset.affineCombination_eq_linear_combination _ _ _ hw1]
          rfl
        rw [← h1, hwx, ← ha (openFace_subset_convexHull _ hx), ← hgx,
          hinj.leftInvOn_invFunOn hpx]
      rw [hpxa]
      refine (norm_sum_le _ _).trans_lt (lt_of_lt_of_eq (Finset.sum_lt_sum
        (g := fun u ↦ w u) (fun u hu ↦ ?_) ⟨v, hvz, ?_⟩) hw1)
      · rw [norm_smul, Real.norm_of_nonneg (hw u hu).le]
        exact mul_le_of_le_one_right (hw u hu).le (hcub u hu)
      · rw [norm_smul, Real.norm_of_nonneg (hw v hvz).le, hav]
        exact mul_lt_of_lt_one_right (hw v hvz) (mem_ball_zero_iff.1 hpv)
    obtain ⟨U, hU, hxU, hUs⟩ := exists_star_nhds hfin hz hx
    set f : (Fin 3 → ℝ) → Fin 4 → ℝ := fun q ↦ Fin.snoc (δ⁻¹ • q) 0
    have hf : Continuous f := by fun_prop
    have hfx : f (δ • middleCoord g v x) = px := by
      rw [← hgx, hinv hpx]
      simp only [f, inv_smul_smul₀ hδ.ne']
      refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact hpx3.symm
      · rw [Fin.snoc_castSucc]; rfl
    have hcont : ContinuousAt (g v) px := by
      refine (h.isPositiveCube v hv).1.continuousOn.continuousAt ?_
      refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hball)) ?_
      exact fun p hp ↦ (mem_cube_iff_norm p).2 (mem_ball_zero_iff.1 hp).le
    have hev : ∀ᶠ q in 𝓝[m] (δ • middleCoord g v x),
        f q ∈ ball (0 : Fin 4 → ℝ) 1 ∧ g v (f q) ∈ U := by
      refine Eventually.filter_mono nhdsWithin_le_nhds (Eventually.and ?_ ?_)
      · exact hf.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hfx]; exact mem_ball_zero_iff.2 hball))
      · exact (hcont.comp_of_eq hf.continuousAt hfx).preimage_mem_nhds
          (hU.mem_nhds (by rw [Function.comp_apply, hfx, hgx]; exact hxU))
    filter_upwards [hev, self_mem_nhdsWithin] with q ⟨hqb, hqU⟩ hqm
    have hqI : f q ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
      (mem_cube_iff_norm _).2 (mem_ball_zero_iff.1 hqb).le
    obtain ⟨hi, h3⟩ := init_snoc_zero (δ⁻¹ • q)
    have hgX : g v (f q) ∈ X := (hX _ hqI).2 ⟨by
      rw [hvec, show Fin.init (f q) = δ⁻¹ • q from hi, smul_inv_smul₀ hδ.ne']; exact hqm, h3⟩
    obtain ⟨u, hu, hzu, hyu⟩ := hUs _ ⟨by rw [space_restrict, h.fullSet_eq]; exact hgX, hqU⟩
    refine ⟨u, hu, hzu, _, hyu, ?_⟩
    show δ • middleCoord g v (g v (f q)) = q
    rw [hinv hqI, show Fin.init (f q) = δ⁻¹ • q from hi, smul_inv_smul₀ hδ.ne']
  · obtain ⟨hm', -⟩ := (hX pv hpvI).1 (hgv.symm ▸ hv)
    rw [hPv, ← hvec]
    exact hm'

/-- **Positive frames exist.**  Mirroring any frame where it runs negatively gives one that runs
positively round all germs, with the same first ends. -/
theorem IsSetting.exists_positiveFrame (h : IsSetting oW X T K g)
    (hK : IsSpineComplex (restrict K X)) (F : (restrict K X).GermFrame) :
    ∃ G : (restrict K X).GermFrame, G.isFirst = F.isFirst ∧ IsPositiveFrame g G := by
  classical
  have hsign : ∀ v x x', (restrict K X).IsSingularEdge v x → (restrict K X).IsSingularEdge v x' →
      ∀ i j, 0 < germDet (middleCoord g v) F v x i * germDet (middleCoord g v) F v x' j := by
    intro v x x' hx hx' i j
    obtain ⟨t, ht, -, hvt, -⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) hx.2)
    obtain ⟨m, hm, δ, hδ, hP, hvm⟩ := h.isStarChart (ht.2 hvt)
    have hsc : ∀ y k, germDet (fun u ↦ δ • middleCoord g v u) F v y k =
        δ * δ * δ * germDet (middleCoord g v) F v y k := fun y k ↦ by
      rw [germDet, germDet, ← smul_sub, ← smul_sub, ← smul_sub, tripleDet_smul]
    have hp := hP.germDet_mul_pos F hm hvm (ncard_branches hK ⟨(v, x), hx⟩) hx hx' i j
    rw [hsc, hsc] at hp
    refine pos_of_mul_pos_left (b := δ * δ * δ * (δ * δ * δ)) ?_ (by positivity)
    linarith
  set S : Set E := {v | ∃ x, (restrict K X).IsSingularEdge v x ∧
    germDet (middleCoord g v) F v x 0 < 0}
  refine ⟨F.mirror S, rfl, fun v x hx i ↦ ?_⟩
  by_cases hv : v ∈ S
  · obtain ⟨y, hy, hneg⟩ := hv
    have hneg' := neg_of_mul_pos_left (hsign v x y hx hy ((i + 1).rev) 0) hneg.le
    have hr : ∀ i : Fin 3, i.rev = (i + 1).rev + 1 := by decide
    rw [germDet, GermFrame.mirror_side, if_pos ⟨y, hy, hneg⟩]
    rw [germDet, ← hr i] at hneg'
    simp only [Function.comp_apply, tripleDet_apply] at hneg' ⊢
    linarith
  · rw [germDet, GermFrame.mirror_side, if_neg hv, ← germDet]
    have h0 : 0 ≤ germDet (middleCoord g v) F v x 0 := not_lt.1 fun h0 ↦ hv ⟨x, hx, h0⟩
    exact pos_of_mul_pos_right (hsign v x x hx hx 0 i) h0

end Canon.ShadowRow

end

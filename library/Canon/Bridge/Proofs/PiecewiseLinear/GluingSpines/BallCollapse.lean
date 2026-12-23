/-
Closed three-manifolds without balls about which spines collar.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineFrame
import Canon.Other.Proofs.Lemmas.Topology.CollapsedBall
import Canon.Other.Proofs.Lemmas.Topology.MovePoint

/-!
# Any two balls may be taken out of a closed manifold

When a spine collars the sphere of a ball in a closed manifold, the ball with its collar is a
chart, so taking the ball out leaves what taking a point out leaves.  In a connected manifold a
point moves to any other, so the complements of two such balls are homeomorphic.

## Main results

* `Canon.GluingSpines.exists_chart_ball`: a chart whose unit ball is the ball.
* `Canon.GluingSpines.nonempty_homeomorph_offBall`: the complements of two balls.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex Metric

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {M B B₂ : SimplicialComplex ℝ E} {Q Q₂ : Set E}

/-- A ball whose sphere is collared by a spine is the unit ball of a chart. -/
theorem exists_chart_ball (hM : M.IsCombinatorialManifoldWithBoundary 3)
    (he : (M.boundary 3).space = ∅) (hB : B.IsCombinatorialBall 3) (hBM : B.space ⊆ M.space)
    (hQ : IsSpineRelBoundary (M.space \ (B.space \ (B.boundary 3).space))
      (B.boundary 3).space Q) :
    ∃ f : (EuclideanSpace ℝ (Fin 3)) → M.space, IsOpenEmbedding f ∧
      f '' closedBall 0 1 = Subtype.val ⁻¹' B.space := by
  have hF := isSpineFrame_ball hM he hB hBM
  set D := (B.boundary 3).space
  set T := M.space \ (B.space \ D)
  obtain ⟨⟨K, hK, hKQ⟩, hQT, ⟨e⟩⟩ := hQ
  have hlevel := hF.mem_boundary_iff_level_eq_zero (hKQ ▸
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed) e
  obtain ⟨hBT, φ, hφ⟩ := exists_homeomorph_ball hB
  -- the point of the sphere in a direction
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {v | 1 ≤ ‖v‖}
  have hunit : ∀ v : S, ‖(‖v.1‖⁻¹ • v.1 : (EuclideanSpace ℝ (Fin 3)))‖ = 1 :=
      fun v => norm_smul_inv_norm
    (show v.1 ≠ 0 from norm_pos_iff.1 (zero_lt_one.trans_le v.2))
  let p : S → B.space := fun v => φ.symm ⟨‖v.1‖⁻¹ • v.1,
    mem_closedBall_zero_iff.2 (hunit v).le⟩
  have hpD : ∀ v, (p v : E) ∈ D := fun v => (hφ _).1 (by simp [p, hunit])
  let x : S → ↥(T \ Q) := fun v =>
    ⟨p v, ⟨hBM (p v).2, fun h => h.2 (hpD v)⟩, fun h => (hQT h).2 (hpD v)⟩
  let s : S → Ico (0 : ℝ) 1 := fun v => ⟨1 - ‖v.1‖⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ v.2),
    sub_lt_self _ (inv_pos.2 (zero_lt_one.trans_le v.2))⟩
  let out : S → ↥(T \ Q) := fun v => e.symm ((e (x v)).1, s v)
  have hout : ∀ v : S, (out v : E) ∈ B.space → ‖v.1‖ = 1 := fun v hv => by
    have h0 : (out v : E) ∈ D := by_contra fun h => (out v).2.1.2 ⟨hv, h⟩
    have := (hlevel (out v)).1 h0
    simp only [out, e.apply_symm_apply, s, sub_eq_zero] at this
    exact inv_eq_one.1 this.symm
  have hout₁ : ∀ v : S, ‖v.1‖ = 1 → (out v : E) = p v := fun v hv => by
    have : e.symm ((e (x v)).1, s v) = x v := by
      rw [e.symm_apply_eq]
      exact Prod.ext rfl (Subtype.ext (by simp [s, hv, (hlevel (x v)).1 (hpD v)]))
    exact congrArg (fun y : ↥(T \ Q) => (y : E)) this
  -- the map on the ball and outside
  let g : (EuclideanSpace ℝ (Fin 3)) → E :=
      fun v => if hv : ‖v‖ ≤ 1 then φ.symm ⟨v, mem_closedBall_zero_iff.2 hv⟩
    else out ⟨v, (not_le.1 hv).le⟩
  have hgin : ∀ v (hv : ‖v‖ ≤ 1), g v = φ.symm ⟨v, mem_closedBall_zero_iff.2 hv⟩ :=
    fun v hv => dif_pos hv
  have hgout : ∀ v : S, g v = out v := fun v => by
    simp only [g]
    split_ifs with hv
    · rw [hout₁ v (le_antisymm hv v.2)]
      refine congrArg (fun y => (φ.symm y : E)) (Subtype.ext ?_)
      simp [le_antisymm hv v.2]
    · rfl
  have hpc : Continuous p := φ.symm.continuous.comp
    (((continuous_subtype_val.norm.inv₀ fun v : S => (zero_lt_one.trans_le v.2).ne').smul
      continuous_subtype_val).subtype_mk _)
  have hxc : Continuous x := (continuous_subtype_val.comp hpc).subtype_mk _
  have hsc : Continuous s := (continuous_const.sub
    (continuous_subtype_val.norm.inv₀ fun v : S => (zero_lt_one.trans_le v.2).ne')).subtype_mk _
  have houtc : Continuous out :=
    e.symm.continuous.comp (((e.continuous.comp hxc).fst).prodMk hsc)
  have hgc : Continuous g := by
    rw [← continuousOn_univ, show univ = closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∪ S from
      (eq_univ_of_forall fun v => (le_total ‖v‖ 1).imp mem_closedBall_zero_iff.2 id).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    · refine continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp φ.symm.continuous).congr fun v => ?_)
      exact (hgin v.1 (mem_closedBall_zero_iff.1 v.2)).symm
    · refine continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp houtc).congr fun v => (hgout v).symm)
  have hgM : ∀ v, g v ∈ M.space := fun v => by
    by_cases hv : ‖v‖ ≤ 1
    · exact hgin v hv ▸ hBM (φ.symm _).2
    · exact hgout ⟨v, (not_le.1 hv).le⟩ ▸ (out _).2.1.1
  have hgB : ∀ v, g v ∈ B.space ↔ ‖v‖ ≤ 1 := fun v => by
    refine ⟨fun h => le_of_not_gt fun hv => hv.ne' ?_, fun hv => hgin v hv ▸ (φ.symm _).2⟩
    exact hout ⟨v, hv.le⟩ (hgout ⟨v, hv.le⟩ ▸ h)
  have hinj : Injective g := fun u v huv => by
    by_cases hu : ‖u‖ ≤ 1
    · have hv := (hgB v).1 (huv ▸ (hgB u).2 hu)
      rw [hgin u hu, hgin v hv] at huv
      exact congrArg Subtype.val (φ.symm.injective (Subtype.ext huv))
    · have hv : ¬‖v‖ ≤ 1 := fun h => hu ((hgB u).1 (huv ▸ (hgB v).2 h))
      set u' : S := ⟨u, (not_le.1 hu).le⟩
      set v' : S := ⟨v, (not_le.1 hv).le⟩
      rw [show g u = out u' from hgout u', show g v = out v' from hgout v'] at huv
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (e.symm.injective (Subtype.ext huv))
      have hn : ‖u‖ = ‖v‖ := by
        simpa [s, u', v'] using congrArg (fun t : Ico (0 : ℝ) 1 => (t : ℝ)) h2
      have hx : x u' = x v' := e.injective (Prod.ext h1 (Subtype.ext
        ((((hlevel (x u')).1 (hpD u'))).trans ((hlevel (x v')).1 (hpD v')).symm)))
      have hdir : (‖u‖⁻¹ • u : (EuclideanSpace ℝ (Fin 3))) = ‖v‖⁻¹ • v := congrArg Subtype.val
        (φ.symm.injective (Subtype.ext (congrArg (fun y : ↥(T \ Q) => (y : E)) hx)))
      rw [hn] at hdir
      exact smul_right_injective (EuclideanSpace ℝ (Fin 3))
        (inv_ne_zero (zero_lt_one.trans_le v'.2).ne') hdir
  have hint : ∀ y : M.space, y ∈ manifoldInterior 3 M.space := fun y =>
    not_not.1 fun hy => he.subset ((mem_manifoldBoundary_iff_mem_space_boundary hM.1
      (isTopologicalManifoldWithBoundary_of_links hM) y).1 hy)
  refine ⟨fun v => ⟨g v, hgM v⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hgc.subtype_mk _) (fun u v h => hinj (congrArg Subtype.val h))
    (isOpenMap_of_injective_interior (n := 3)
      (fun v => ⟨OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3)),
          mem_univ v⟩) hint (hgc.subtype_mk _)
      fun u v h => hinj (congrArg Subtype.val h)), ?_⟩
  ext y
  refine ⟨fun ⟨v, hv, hvy⟩ => hvy ▸ (hgB v).2 (mem_closedBall_zero_iff.1 hv), fun hy => ?_⟩
  refine ⟨φ ⟨y, hy⟩, (φ ⟨y, hy⟩).2, Subtype.ext ?_⟩
  exact (hgin _ (mem_closedBall_zero_iff.1 (φ ⟨y, hy⟩).2)).trans
    (congrArg Subtype.val (φ.symm_apply_apply ⟨y, hy⟩))

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A set in the complex, left out, is the same seen in the space and in the subtype. -/
theorem nonempty_homeomorph_compl (A : Set E) :
    Nonempty (↥(univ \ (Subtype.val ⁻¹' A : Set M.space)) ≃ₜ ↥(M.space \ A)) :=
  ⟨{ toFun := fun y => ⟨y.1.1, y.1.2, y.2.2⟩
     invFun := fun y => ⟨⟨y.1, y.2.1⟩, mem_univ _, y.2.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The complements of two balls collared by spines in a connected closed manifold are
homeomorphic. -/
theorem nonempty_homeomorph_offBall (hM : M.IsCombinatorialManifoldWithBoundary 3)
    (hc : IsConnected M.space) (he : (M.boundary 3).space = ∅)
    (hB : B.IsCombinatorialBall 3) (hBM : B.space ⊆ M.space)
    (hQ : IsSpineRelBoundary (M.space \ (B.space \ (B.boundary 3).space))
      (B.boundary 3).space Q)
    (hB₂ : B₂.IsCombinatorialBall 3) (hB₂M : B₂.space ⊆ M.space)
    (hQ₂ : IsSpineRelBoundary (M.space \ (B₂.space \ (B₂.boundary 3).space))
      (B₂.boundary 3).space Q₂) :
    Nonempty (↥(M.space \ B.space) ≃ₜ ↥(M.space \ B₂.space)) := by
  obtain ⟨f, hf, hfB⟩ := exists_chart_ball hM he hB hBM hQ
  obtain ⟨f₂, hf₂, hfB₂⟩ := exists_chart_ball hM he hB₂ hB₂M hQ₂
  obtain ⟨inst⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) M.space) :=
    nonempty_chartedSpace_of_subset subset_rfl (by simp) fun y _ =>
      not_not.1 fun hy => he.subset ((mem_manifoldBoundary_iff_mem_space_boundary hM.1
        (isTopologicalManifoldWithBoundary_of_links hM) y).1 hy)
  have : PreconnectedSpace M.space := isPreconnected_iff_preconnectedSpace.1 hc.isPreconnected
  obtain ⟨m, hm, -⟩ := exists_homeomorph_move (EuclideanSpace ℝ (Fin 3)) isOpen_univ
      isPreconnected_univ
    (mem_univ (f 0)) (mem_univ (f₂ 0))
  obtain ⟨a⟩ := exists_homeomorph_sdiff_image_closedBall hf (subset_univ _)
  obtain ⟨b⟩ := exists_homeomorph_sdiff_image_closedBall hf₂ (subset_univ _)
  have hpt : ∀ y, y ∈ univ \ {f 0} ↔ m y ∈ univ \ ({f₂ 0} : Set M.space) := fun y => by
    simp [← hm]
  obtain ⟨i⟩ := nonempty_homeomorph_compl (M := M) B.space
  obtain ⟨j⟩ := nonempty_homeomorph_compl (M := M) B₂.space
  exact ⟨((((Homeomorph.setCongr (by rw [hfB])).trans i).symm.trans a).trans
    (m.subtype hpt)).trans ((((Homeomorph.setCongr (by rw [hfB₂])).trans j).symm.trans b).symm)⟩

end Canon.GluingSpines

/-
Pushing a punctured surface along a turned collar of the puncture.
-/
import Canon.Lemmas.FactorizationHomology.PunctureLift

/-!
# Pushing along a turned collar

* `Surface.comp_extend_comp`: extensions along a composite, restricted to the middle surface.
* `Surface.continuous_push_turned`: pushing along the planes beside a puncture in turned charts
  depends continuously on the angle.
-/

universe u

open CategoryTheory

noncomputable section

namespace FactorizationHomology

namespace Surface

open IncreasingMap

/-- An extension along a composite restricts to the extension along its first factor. -/
theorem comp_extend_comp {D E S : Surface.{u} false} (c : E ⟶ D) (g : D ⟶ S) (σ : E ⟶ E)
    (Z : Set E) (hZ hZ' hσ) :
    g ≫ extend (c ≫ g) σ Z hZ' hσ = extend c σ Z hZ hσ ≫ g := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  change extendFun (c ≫ g) σ (g.1 p) = g.1 (extendFun c σ p)
  by_cases hp : p ∈ Set.range c.1
  · obtain ⟨q, rfl⟩ := hp
    rw [extendFun_apply]
    exact extendFun_apply (c ≫ g) σ q
  · rw [extendFun_of_notMem_range c σ hp]
    exact extendFun_of_notMem_range (c ≫ g) σ fun ⟨q, hq⟩ => hp ⟨q, g.2.1.1 hq⟩

/-- A rotation fixes the origin. -/
theorem forget_map_planeRot_zero (θ : ℝ) :
    (Surface.forget false).map (planeRot.{u} θ) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 := by
  change ModelDisk.ofPlane (PlaneMap.rot θ (ModelDisk.toPlane (ModelDisk.ofPlane 0))) = _
  rw [ModelDisk.toPlane_ofPlane]
  refine congrArg _ (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [PlaneMap.rot]

/-- A rotation and then another is the rotation by the sum of the angles. -/
theorem planeRot_comp (θ φ : ℝ) : planeRot.{u} θ ≫ planeRot φ = planeRot (θ + φ) := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  change ModelDisk.ofPlane (PlaneMap.rot φ (ModelDisk.toPlane (ModelDisk.ofPlane
    (PlaneMap.rot θ (ModelDisk.toPlane p))))) = ModelDisk.ofPlane _
  rw [ModelDisk.toPlane_ofPlane]
  refine congrArg _ (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [PlaneMap.rot, Real.cos_add, Real.sin_add] <;> ring

/-- The squared distance from the origin is zero only at the origin. -/
theorem sqDist_ofPlane_zero : sqDist.{u} (ModelDisk.ofPlane 0) = 0 := by
  simp [sqDist]

/-- The turned collar of the puncture misses the origin. -/
theorem punctureMap_planeRot_ne_zero (θ : ℝ) (q : Surface.plane.{u} false) :
    (Surface.forget false).map (punctureMap.{u} ≫ planeRot θ) q ≠ ModelDisk.ofPlane 0 := by
  intro h
  rw [forget_map_comp_apply, ← forget_map_planeRot_zero θ] at h
  exact punctureMap_ne_zero q (injective_forget_false_map _ h)

/-- A half-plane of nonnegative first coordinate lies within the radius `3` in the collar. -/
theorem sqDist_punctureMap_le {q : Surface.plane.{u} false} (h : 0 ≤ ModelDisk.toPlane q 0) :
    sqDist ((Surface.forget false).map punctureMap q) ≤ 9 := by
  rw [sqDist_punctureMap]
  have h1 : Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (ModelDisk.toPlane q 1)]))
  have h2 : Real.arctan (ModelDisk.toPlane q 1) ^ 2 ≤ 4 := by
    have := Real.arctan_lt_pi_div_two (ModelDisk.toPlane q 1)
    have := Real.neg_pi_div_two_lt_arctan (ModelDisk.toPlane q 1)
    nlinarith [Real.pi_le_four]
  nlinarith [sq_nonneg (Real.arctan (ModelDisk.toPlane q 1))]

/-- The points within the radius `3` form a compact set. -/
theorem isCompact_sqDist_le :
    IsCompact {p : Surface.plane.{u} false | sqDist p ≤ 9} := by
  have h : {p : Surface.plane.{u} false | sqDist p ≤ 9} =
      ModelDisk.ofPlane '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    ext p
    have hp : sqDist p ≤ 9 ↔ ‖ModelDisk.toPlane p‖ ≤ 3 := by
      have h₀ : ‖ModelDisk.toPlane p‖ ^ 2 = sqDist p := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        rfl
      constructor <;> intro h <;> nlinarith [norm_nonneg (ModelDisk.toPlane p)]
    exact ⟨fun h => ⟨_, mem_closedBall_zero_iff.2 (hp.1 h), ModelDisk.ofPlane_toPlane p⟩,
      fun ⟨v, hv, hpv⟩ => hp.2 (by
        rw [← hpv, ModelDisk.toPlane_ofPlane]
        exact mem_closedBall_zero_iff.1 hv)⟩
  rw [h]
  exact (isCompact_closedBall _ _).image ModelDisk.continuous_ofPlane

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}

/-- Pushing the punctured surface along the plane beside the puncture in a turned chart depends
continuously on the angle and on the map of the first coordinate. -/
theorem continuous_push_turned {T : Type*} [TopologicalSpace T]
    (hr : Set.range ((Surface.forget false).map j) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
    (θ : T → ℝ) (hθ : Continuous θ) (C : T → (Surface.plane.{u} false ⟶ S'))
    (hC : ∀ t, C t ≫ j = punctureMap ≫ planeRot (θ t) ≫ e) (hp : ∀ t, IsProperAtEnd (C t))
    (β : T → IncreasingMap) (hβ : ∀ t, (β t).FixesNonpos)
    (hb : Continuous fun q : T × ℝ => β q.1 q.2) :
    Continuous fun t => push (C t) (hp t) (β t) (hβ t) := by
  let U : TopologicalSpace.Opens (Surface.plane.{u} false) :=
    ⟨{ModelDisk.ofPlane 0}ᶜ, isClosed_singleton.isOpen_compl⟩
  let P := (Surface.plane.{u} false).restrict U
  let i : P ⟶ Surface.plane.{u} false := (Surface.plane.{u} false).ofRestrict U
  have hi : Set.range ((Surface.forget false).map i) = {ModelDisk.ofPlane 0}ᶜ :=
    Subtype.range_coe
  have hne : ∀ x : P, (Surface.forget false).map i x ≠ ModelDisk.ofPlane 0 := fun x =>
    hi.subset ⟨x, rfl⟩
  obtain ⟨c₀, hc₀⟩ := exists_comp_eq_of_range_subset i punctureMap fun _ ⟨q, hq⟩ =>
    hi.symm.subset (hq ▸ punctureMap_ne_zero q)
  have hp₀ : IsProperAtEnd c₀ := isProperAtEnd_of_comp_eq
    (e := 𝟙 (Surface.plane.{u} false)) hi (hc₀.trans (Category.comp_id _).symm)
  obtain ⟨R, hR, hRi⟩ := exists_continuous_lift i (fun φ : ℝ => i ≫ planeRot φ)
    ((Surface.continuous_comp false _ _ _).comp (continuous_const.prodMk continuous_planeRot))
    fun φ => by
      rintro _ ⟨x, rfl⟩
      refine hi.symm.subset fun h => hne x (injective_forget_false_map (planeRot φ) ?_)
      exact ((forget_map_comp_apply i (planeRot φ) x).symm.trans h).trans
        (forget_map_planeRot_zero φ).symm
  have hRR : ∀ φ ψ, φ + ψ = 0 → R φ ≫ R ψ = 𝟙 P := fun φ ψ hφ => hom_eq_of_comp_eq i (by
    rw [Category.assoc, hRi, ← Category.assoc, hRi, Category.assoc, planeRot_comp, hφ,
      planeRot_zero, Category.comp_id, Category.id_comp])
  obtain ⟨ι, hι⟩ := exists_comp_eq_of_range_subset j (i ≫ e) (range_comp_subset hr i hne)
  have hιv : ∀ p, (Surface.forget false).map j ((Surface.forget false).map ι p) =
      (Surface.forget false).map e ((Surface.forget false).map i p) := fun p =>
    (forget_map_comp_apply ι j p).symm.trans
      ((congrArg (fun k : P ⟶ S => (Surface.forget false).map k p) hι).trans
        (forget_map_comp_apply i e p))
  let Z : Set P := {p | sqDist ((Surface.forget false).map i p) ≤ 9}
  have hZ : IsClosed (Hom.toContinuousMap ι '' Z) := by
    have hS : Hom.toContinuousMap ι '' Z = Hom.toContinuousMap j ⁻¹'
        (Hom.toContinuousMap e '' {p | sqDist p ≤ 9}) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp', rfl⟩
        exact ⟨_, hp', (hιv p).symm⟩
      · rintro y ⟨q, hq, hy⟩
        obtain ⟨p, rfl⟩ : q ∈ Set.range ((Surface.forget false).map i) :=
          hi.symm.subset fun h0 => hr.subset ⟨y, rfl⟩ (hy.symm.trans (congrArg _ h0))
        exact ⟨p, hq, injective_forget_false_map j ((hιv p).trans hy)⟩
    rw [hS]
    exact (isCompact_sqDist_le.image (Hom.toContinuousMap e).continuous).isClosed.preimage
      (Hom.toContinuousMap j).continuous
  let σ : T → (P ⟶ P) := fun t => R (-θ t) ≫ push c₀ hp₀ (β t) (hβ t) ≫ R (θ t)
  have hRs : ∀ φ p, sqDist ((Surface.forget false).map i ((Surface.forget false).map (R φ) p)) =
      sqDist ((Surface.forget false).map i p) := fun φ p =>
    (congrArg sqDist (DFunLike.congr_fun (congrArg Subtype.val (hRi φ)) p)).trans
      (sqDist_planeRot φ _)
  have hσ : ∀ t p, p ∉ Z → Hom.toContinuousMap (σ t) p = p := by
    intro t p hpZ
    set x := (Surface.forget false).map (R (-θ t)) p with hx
    have hfix : (Surface.forget false).map (push c₀ hp₀ (β t) (hβ t)) x = x := by
      refine extendFun_of_notMem_image (Z := {q | 0 ≤ ModelDisk.toPlane q 0})
        (planeProd_apply_of_fixesNonpos (hβ t)) ?_
      rintro ⟨q, hq, hqx⟩
      refine hpZ ((hRs (-θ t) p).symm.trans_le ?_)
      refine (congrArg (fun y => sqDist ((Surface.forget false).map i y)) hqx.symm).trans_le ?_
      exact (congrArg sqDist (DFunLike.congr_fun (congrArg Subtype.val hc₀) q)).trans_le
        (sqDist_punctureMap_le hq)
    refine (congrArg ((Surface.forget false).map (R (θ t))) hfix).trans ?_
    exact DFunLike.congr_fun (congrArg Subtype.val (hRR _ _ (neg_add_cancel (θ t)))) p
  have hσc : Continuous σ :=
    (Surface.continuous_comp false _ _ _).comp ((hR.comp hθ.neg).prodMk
      ((Surface.continuous_comp false _ _ _).comp
        ((continuous_push c₀ hp₀ β hβ hb).prodMk (hR.comp hθ))))
  refine (continuous_extend ι σ Z hZ hσ hσc).congr fun t => ?_
  set g := R (θ t) ≫ ι with hg
  have hCg : C t = c₀ ≫ g := hom_eq_of_comp_eq j (by
    rw [hC, hg, Category.assoc, Category.assoc, hι, ← Category.assoc (R _) i, hRi, Category.assoc,
      ← Category.assoc c₀ i, hc₀])
  have hpg : IsProperAtEnd (c₀ ≫ g) := hCg ▸ hp t
  have hgi : ι = R (-θ t) ≫ g := by
    rw [hg, ← Category.assoc, hRR _ _ (neg_add_cancel _), Category.id_comp]
  have key : ι ≫ push (C t) (hp t) (β t) (hβ t) = σ t ≫ ι := by
    have h₁ : ∀ (d : Surface.plane.{u} false ⟶ S') (hd : IsProperAtEnd d), d = c₀ ≫ g →
        push d hd (β t) (hβ t) = push (c₀ ≫ g) hpg (β t) (hβ t) := by
      rintro _ _ rfl
      rfl
    have h₂ : g ≫ push (c₀ ≫ g) hpg (β t) (hβ t) = push c₀ hp₀ (β t) (hβ t) ≫ g :=
      comp_extend_comp c₀ g _ _ (hp₀ 0) (hpg 0) _
    calc ι ≫ push (C t) (hp t) (β t) (hβ t)
        = R (-θ t) ≫ g ≫ push (c₀ ≫ g) hpg (β t) (hβ t) := by
          rw [h₁ _ _ hCg]
          exact (congrArg (· ≫ _) hgi).trans (Category.assoc _ _ _)
      _ = σ t ≫ ι := by rw [h₂, hg]; simp only [σ, Category.assoc]
  refine Subtype.ext (ContinuousMap.ext fun q => ?_)
  by_cases hq : q ∈ Set.range ι.1
  · obtain ⟨p, rfl⟩ := hq
    exact (extendFun_apply ι (σ t) p).trans
      (DFunLike.congr_fun (congrArg Subtype.val key) p).symm
  · refine (extendFun_of_notMem_range ι (σ t) hq).trans
      (extendFun_of_notMem_range (C t) _ fun ⟨z, hz⟩ => hq ⟨(R (θ t)).1 (c₀.1 z), ?_⟩).symm
    rw [hCg] at hz
    exact hz

end Surface

end FactorizationHomology

end

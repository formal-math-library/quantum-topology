import Canon.Models.SimplexDisk

/-!
# Lifting against discs and against boundaries of simplices

The closed unit ball of `Fin k → ℝ` with its sphere is the realisation of the simplex with its
boundary.  By the adjunction between realisation and singular complexes, a continuous map has
the lifting property for discs exactly when its map of singular complexes lifts against the
boundaries of simplices.

## Main results

* `CobordismLurie.TopEq.exists_disc_lift`
* `CobordismLurie.TopEq.hasLiftingProperty_boundary_of_disc_lift`
-/

open CategoryTheory Simplicial Metric Set CategoryTheory.CellSanity

noncomputable section

namespace CobordismLurie.TopEq

/-- The closed unit balls of the sup norm and of the euclidean norm are homeomorphic, compatibly
with their spheres. -/
theorem exists_cubeToDisk (k : ℕ) : ∃ e : closedBall (0 : Fin k → ℝ) 1 ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
    ∀ x, (e x : EuclideanSpace ℝ (Fin k)) ∈ sphere 0 1 ↔ (x : Fin k → ℝ) ∈ sphere 0 1 := by
  let L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ
  let s : Set (Fin k → ℝ) := L.toHomeomorph '' closedBall 0 1
  have hs : Convex ℝ s := (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).linear_image
    (L.toLinearEquiv.toLinearMap)
  have hne : (interior s).Nonempty := by
    show (interior (L.toHomeomorph '' _)).Nonempty
    rw [← L.toHomeomorph.image_interior]
    exact ⟨_, mem_image_of_mem _ (ball_subset_interior_closedBall (mem_ball_self one_pos))⟩
  have hb : IsCompact s := (isCompact_closedBall _ _).image L.continuous
  obtain ⟨h, -, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hne hb.isBounded
  rw [hb.isClosed.closure_eq] at hcl
  refine ⟨(((L.toHomeomorph.image _).trans ((h.image _).trans (Homeomorph.setCongr hcl)))).symm,
    fun x => ?_⟩
  obtain ⟨y, rfl⟩ := ((L.toHomeomorph.image _).trans
    ((h.image _).trans (Homeomorph.setCongr hcl))).surjective x
  rw [Homeomorph.symm_apply_apply, ← frontier_closedBall (0 : EuclideanSpace ℝ (Fin k)) one_ne_zero,
    ← hfr]
  refine ((h.injective.comp L.injective).mem_set_image (a := y.1)).symm.trans ?_
  rw [image_comp]
  exact iff_of_eq (congrArg (fun t => h (L y.1) ∈ h '' t) (L.toHomeomorph.image_frontier _))

/-- The realisations of a simplex and of its boundary are a ball and its sphere. -/
theorem exists_realisation_disc (k : ℕ) : ∃ (ed : closedBall (0 : Fin k → ℝ) 1 ≃ₜ
      SSet.toTop.obj (Δ[k] : SSet.{0}))
    (es : sphere (0 : Fin k → ℝ) 1 ≃ₜ SSet.toTop.obj (∂Δ[k] : SSet.{0})),
    ∀ s, SSet.toTop.map (SSet.boundary k).ι (es s) = ed ⟨s.1, sphere_subset_closedBall s.2⟩ := by
  obtain ⟨e, he⟩ := exists_cubeToDisk k
  let eS : sphere (0 : Fin k → ℝ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    { toFun := fun s => ⟨e ⟨s.1, sphere_subset_closedBall s.2⟩, (he _).2 s.2⟩
      invFun := fun z => ⟨e.symm ⟨z.1, sphere_subset_closedBall z.2⟩,
        (he _).1 (by rw [Homeomorph.apply_symm_apply]; exact z.2)⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e.trans ((simplexDisk k).symm.trans (⦋k⦌.toTopHomeo).symm),
    eS.trans (bdHomeo k).symm, fun s => ?_⟩
  have h1 : bdSphere k ((bdHomeo k).symm (eS s)) = eS s := (bdHomeo k).apply_symm_apply (eS s)
  apply (⦋k⦌.toTopHomeo).injective
  refine Eq.trans ?_ ((⦋k⦌.toTopHomeo).apply_symm_apply _).symm
  apply (simplexDisk k).injective
  refine Eq.trans ?_ ((simplexDisk k).apply_symm_apply _).symm
  exact Subtype.ext (congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 => z.1) h1)

variable {R B : Type} [TopologicalSpace R] [TopologicalSpace B] (g : C(R, B))

/-- **Lifting against boundaries of simplices gives lifting against discs.** -/
theorem exists_disc_lift
    (hg : ∀ k, HasLiftingProperty (SSet.boundary k).ι (TopCat.toSSet.map (TopCat.ofHom g)))
    {k : ℕ} (f : C(closedBall (0 : Fin k → ℝ) 1, B)) (r : C(sphere (0 : Fin k → ℝ) 1, R))
    (hr : ∀ s, g (r s) = f ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ r' : C(closedBall (0 : Fin k → ℝ) 1, R), (∀ x, g (r' x) = f x) ∧
      ∀ s : sphere (0 : Fin k → ℝ) 1, r' ⟨s.1, sphere_subset_closedBall s.2⟩ = r s := by
  obtain ⟨ed, es, he⟩ := exists_realisation_disc k
  have := (sSetTopAdj.hasLiftingProperty_iff (SSet.boundary k).ι (TopCat.ofHom g)).2 (hg k)
  let top : SSet.toTop.obj (∂Δ[k] : SSet.{0}) ⟶ TopCat.of R :=
    TopCat.ofHom (r.comp (es.symm : C(_, _)))
  let bot : SSet.toTop.obj (Δ[k] : SSet.{0}) ⟶ TopCat.of B :=
    TopCat.ofHom (f.comp (ed.symm : C(_, _)))
  have sq : CommSq top (SSet.toTop.map (SSet.boundary k).ι) (TopCat.ofHom g) bot := ⟨by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨s, rfl⟩ := es.surjective x
    show g (r (es.symm (es s))) = f (ed.symm (SSet.toTop.map (SSet.boundary k).ι (es s)))
    rw [es.symm_apply_apply, he, ed.symm_apply_apply, hr]⟩
  refine ⟨sq.lift.hom.comp (ed : C(_, _)), fun x => ?_, fun s => ?_⟩
  · refine (ConcreteCategory.congr_hom sq.fac_right (ed x)).trans ?_
    show f (ed.symm (ed x)) = f x
    rw [ed.symm_apply_apply]
  · show sq.lift (ed ⟨s.1, sphere_subset_closedBall s.2⟩) = r s
    rw [← he]
    refine (ConcreteCategory.congr_hom sq.fac_left (es s)).trans ?_
    show r (es.symm (es s)) = r s
    rw [es.symm_apply_apply]

/-- **Lifting against discs gives lifting against boundaries of simplices.** -/
theorem hasLiftingProperty_boundary_of_disc_lift
    (hg : ∀ (k : ℕ) (f : C(closedBall (0 : Fin k → ℝ) 1, B)) (r : C(sphere (0 : Fin k → ℝ) 1, R)),
      (∀ s, g (r s) = f ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ r' : C(closedBall (0 : Fin k → ℝ) 1, R), (∀ x, g (r' x) = f x) ∧
        ∀ s : sphere (0 : Fin k → ℝ) 1, r' ⟨s.1, sphere_subset_closedBall s.2⟩ = r s) (k : ℕ) :
    HasLiftingProperty (SSet.boundary k).ι (TopCat.toSSet.map (TopCat.ofHom g)) := by
  obtain ⟨ed, es, he⟩ := exists_realisation_disc k
  refine (sSetTopAdj.hasLiftingProperty_iff (SSet.boundary k).ι (TopCat.ofHom g)).1
    ⟨fun {top bot} sq => ?_⟩
  obtain ⟨r', h1, h2⟩ := hg k (bot.hom.comp (ed : C(_, _))) (top.hom.comp (es : C(_, _)))
    fun s => by
    show g (top (es s)) = bot (ed ⟨s.1, sphere_subset_closedBall s.2⟩)
    rw [← he]
    exact ConcreteCategory.congr_hom sq.w (es s)
  refine CommSq.HasLift.mk'
    { l := TopCat.ofHom (r'.comp (ed.symm : C(_, _)))
      fac_left := ?_
      fac_right := ?_ }
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨s, rfl⟩ := es.surjective x
    show r' (ed.symm (SSet.toTop.map (SSet.boundary k).ι (es s))) = top (es s)
    rw [he, ed.symm_apply_apply, h2]
    rfl
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    show g (r' (ed.symm x)) = bot x
    rw [h1]
    show bot (ed (ed.symm x)) = bot x
    rw [ed.apply_symm_apply]

end CobordismLurie.TopEq

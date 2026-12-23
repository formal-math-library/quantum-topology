/-
Irrational classes of decorated surfaces are those without integral values.
-/
import Canon.CGP.IrrationalClass
import Canon.Lemmas.Checks.FiniteTypeSurfaces
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology
import Canon.Lemmas.Surface.PlanarHomotopy

/-!
# Irrational classes have no integral values

The first homology group of a surface of finite type has no torsion.  So a class with coefficients
in `ℂ / 2ℤ` that takes no integral value on the non-zero homology classes takes no rational value
on them either.

## Main results

* `Surface.IsFiniteType.isAddTorsionFree_homologyGroup`: the homology of surfaces of finite type.
* `CGP.DecoratedSurface.isIrrational_iff_forall_ne_intCast`: irrational classes by their values.
-/

open AlgebraicTopology FurtherTheory.OddTheory Set

noncomputable section

/-- The first homology group of a closed surface without finitely many points has no torsion. -/
theorem Surface.IsFiniteType.isAddTorsionFree_homologyGroup {X : Type} [TopologicalSpace X]
    [LocallyConnectedSpace X] (h : IsFiniteType X) : IsAddTorsionFree (HomologyGroup 1 X) := by
  refine isAddTorsionFree_of_connectedComponent 1 fun x => ?_
  obtain ⟨g, p, hx⟩ := h.2 x
  have := hx.pathConnectedSpace
  let y : connectedComponent x := ⟨x, mem_connectedComponent⟩
  -- a compact surface with a boundary circle in the place of each puncture
  obtain ⟨z, hz⟩ := StandardModel.isPathConnected_carrier g
  obtain ⟨D, P, hD, hDd, hDP, hP⟩ :=
    exists_discs_points (X := standard g) (StandardModel.exists_chart g ⟨z, hz.1⟩) p 0
  have hT : IsOfType ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ g p 0 :=
    ⟨D, P, hD, hDd, hDP, hP, ⟨Homeomorph.refl _⟩⟩
  obtain ⟨f⟩ := hx.nonempty_homotopyEquiv hT (Nat.add_comm 0 p)
  obtain ⟨r, ⟨e⟩, -⟩ := hT.exists_addEquiv_abelianization (f y)
  let e' : HomologyGroup 1 (connectedComponent x) ≃+ (Fin r → ℤ) :=
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y).symm.trans
      ((FundamentalGroup.mulEquivOfHomotopyEquiv f y).abelianizationCongr.toAdditive.trans e)
  exact Function.Injective.isAddTorsionFree e'.toAddMonoidHom e'.injective

/-- **Irrational classes by their values.**  The class of a decorated surface is irrational exactly
when its value on every non-zero homology class of the complement of the marked points lies outside
`ℤ / 2ℤ`. -/
theorem CGP.DecoratedSurface.isIrrational_iff_forall_ne_intCast {r : ℕ} (S : DecoratedSurface r) :
    S.IsIrrational ↔ ∀ x, x ≠ 0 → ∀ k : ℤ,
      S.periodHom x ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  refine ⟨fun h x hx k hk => h x hx k (by rwa [Rat.cast_intCast]), fun h x hx q hq => ?_⟩
  obtain ⟨V, hV⟩ := (S.finite_marks.image MarkedPoint.pt).exists_finset_coe
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyConnectedSpace ↥(V : Set S.surface.carrier)ᶜ :=
    V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hfree : IsAddTorsionFree (HomologyGroup 1 ↥(V : Set S.surface.carrier)ᶜ) :=
    Surface.IsFiniteType.isAddTorsionFree_homologyGroup
      (Checks.FiniteTypeSurface.isFiniteType_compl_finset S.surface V)
  rw [hV] at hfree
  have hne : q.den • x ≠ 0 := fun h0 =>
    hx (hfree.nsmul_right_injective q.den_nz (h0.trans (nsmul_zero _).symm))
  refine h (q.den • x) hne q.num ?_
  rw [map_nsmul, hq, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  exact congrArg _ (mod_cast Rat.den_mul_eq_num q)

end

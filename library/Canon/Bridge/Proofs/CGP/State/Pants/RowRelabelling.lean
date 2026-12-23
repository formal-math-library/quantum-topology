/-
The marked sphere relabelled to the reflection of a row of three points.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.RowTurn
import Canon.Bridge.Proofs.CGP.State.Recolour.Cobordism
import Canon.Bridge.Proofs.CGP.State.Reflect.Surface
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor.Colours
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.CGP.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MeridianGeneration
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurfaceTransport
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# The relabelling of the marked sphere to a reflected grading sphere

The map of the spheres of the moves of the pants relabels the image of the sphere of degree `k` to
the reflection of the grading sphere of degree `k`, recoloured by any recolouring that fixes `V₀`
and takes the periodicity module of index `k` to the image of `σ^k`.

## Main definitions

* `CGP.PantsMoves.rowRelabelling`: the relabelling.
-/

noncomputable section

open CategoryTheory Set Function Module
open scoped Manifold ContDiff
open Canon.DecoratedSurface (gradingSphere gradingSlots gradingPoint coe_gradingPoint)
open Canon (UnrolledWeightModule)
open QuantumGroup.UnrolledSl2

namespace CGP.PantsMoves


variable (r : ℕ) [r.AtLeastTwo] (k : ℤ)

/-- The colour at a place. -/
private def imageColour : Fin 3 → UnrolledWeightModule r :=
  ![UnrolledWeightModule.highestWeightModule r 0, Bridge.toOtherObj (sigmaModule r k),
    UnrolledWeightModule.highestWeightModule r 0]

private theorem recoloured_eq (θ : UnrolledWeightModule.Recolouring r)
    (hV : θ.colour (UnrolledWeightModule.highestWeightModule r 0) =
      UnrolledWeightModule.highestWeightModule r 0)
    (hσ : k ≠ 0 → θ.colour ((UnrolledWeightModule.periodicity r).obj ⟨k⟩) =
      Bridge.toOtherObj (sigmaModule r k))
    {j : Fin 3} (hj : j ∈ gradingSlots k) :
    θ.colour (Canon.DecoratedSurface.gradingColour r k j) = imageColour r k j := by
  unfold gradingSlots at hj
  by_cases hk : k = 0
  · simp [hk] at hj
    rcases hj with rfl | rfl <;> exact hV
  · fin_cases j
    exacts [hV, hσ hk, hV]

/-- The marked point of a place. -/
def placeMark : Fin 3 → MarkedPoint r (BordismB.ClosedOrientedManifold.sphere 2) :=
  ![sphereLeftMark r, sphereTopMark r k, sphereRightMark r]

private theorem placeMark_mem {j : Fin 3} (hj : j ∈ gradingSlots k) :
    placeMark r k j ∈ (sphere r k).marks := by
  show placeMark r k j ∈ ({sphereLeftMark r, sphereRightMark r} ∪
    {p | k ≠ 0 ∧ p = sphereTopMark r k} : Set _)
  unfold gradingSlots at hj
  by_cases hk : k = 0
  · simp [hk] at hj
    rcases hj with rfl | rfl <;> simp [placeMark]
  · fin_cases j <;> simp [placeMark, hk]

private theorem placeMark_pt_injective : Injective fun j => (placeMark r k j).pt := fun i j h => by
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h rightPole_ne_leftPole
    | exact absurd h.symm rightPole_ne_leftPole
    | exact absurd h topPole_ne_leftPole
    | exact absurd h.symm topPole_ne_leftPole
    | exact absurd h topPole_ne_rightPole
    | exact absurd h.symm topPole_ne_rightPole

/-- The places and the marked points. -/
def placeEquiv : Fin (gradingSlots k).length ≃ (sphere r k).marks :=
  Equiv.ofBijective (fun i => ⟨_, placeMark_mem r k (List.get_mem (gradingSlots k) i)⟩)
    ⟨fun i j h => (Canon.DecoratedSurface.nodup_gradingSlots k).injective_get
        (placeMark_pt_injective r k (congrArg MarkedPoint.pt (congrArg Subtype.val h))),
      fun ⟨p, hp⟩ => by
        obtain ⟨j, hj, rfl⟩ : ∃ j ∈ gradingSlots k, placeMark r k j = p := by
          rcases hp with (rfl | rfl) | ⟨hk, rfl⟩
          · exact ⟨0, (Canon.DecoratedSurface.zero_two_mem_gradingSlots k).1, rfl⟩
          · exact ⟨2, (Canon.DecoratedSurface.zero_two_mem_gradingSlots k).2, rfl⟩
          · exact ⟨1, by simp [gradingSlots, hk], rfl⟩
        obtain ⟨i, rfl⟩ := List.get_of_mem hj
        exact ⟨i, rfl⟩⟩

/-- The correspondence of the points of the two spheres. -/
def rowPointEquiv : Fin (sphere r k).toOther.numPoints ≃ Fin (gradingSlots k).length :=
  (sphere r k).markEquiv.trans (placeEquiv r k).symm

private theorem mark_eq_placeMark (p : Fin (sphere r k).toOther.numPoints) :
    (sphere r k).mark p = placeMark r k ((gradingSlots k).get (rowPointEquiv r k p)) :=
  (congrArg Subtype.val ((placeEquiv r k).apply_symm_apply ((sphere r k).markEquiv p))).symm

private theorem tangentBundle_ext {a b : TangentBundle (𝓡 2) (Canon.UnitSphere 2)}
    (h : (a.proj : EuclideanSpace ℝ (Fin 3)) = b.proj)
    (h' : Canon.sphereIncl a.proj a.2 = Canon.sphereIncl b.proj b.2) : a = b := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨x, v⟩ := a
  obtain ⟨y, w⟩ := b
  obtain rfl : x = y := Subtype.ext h
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (injective_mvfderiv_subtypeVal_sphere x h'))

/-- The framed point that the map makes of a marked point. -/
private theorem gradingPoint_eq_rowTurn (j : Fin 3) :
    gradingPoint j = ⟨rowTurn (placeMark r k j).pt,
      Canon.differential (𝓡 2) (𝓡 2) rowTurn (placeMark r k j).pt
        (if (placeMark r k j).positive then (placeMark r k j).vec
          else -(placeMark r k j).vec)⟩ := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 with he
  have hline : ∀ (x : Canon.UnitSphere 2) (s : ℝ),
      HasDerivAt (fun ε : ℝ => x.1 + (s * ε) • e) (s • e) 0 := fun x s => by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const e).const_add x.1
  have key : ∀ (x : Canon.UnitSphere 2) (hx : x.1 1 = 0) (s : ℝ)
      (w : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun ε : ℝ => secondMirror (turnFamily 1 (x.1 + ε • e))) w 0 →
      Canon.sphereIncl (rowTurn x) (Canon.differential (𝓡 2) (𝓡 2) rowTurn x
        (s • (show EuclideanSpace ℝ (Fin 2) from sphereTangent x e (inner_single_one hx)))) =
          s • w := fun x hx s w hw => by
    refine sphereIncl_differential_rowTurn (c := fun ε : ℝ => x.1 + (s * ε) • e) ?_ (by simp) ?_
    · rw [map_smul]
      refine (hline x s).congr_deriv (congrArg (s • ·) ?_)
      exact (spaceVector_sphereTangent x e (inner_single_one hx)).symm
    · have := hw.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s) (by simp)
      rw [mul_one] at this
      exact this
  have hl : leftPole.1 = (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;> simp [leftPole]
  have hr : rightPole.1 = (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;> simp [rightPole]
  have ht : topPole.1 = (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;> simp [topPole]
  obtain ⟨hL, hL'⟩ := rowTurn_side (x := leftPole) (a := -1) (by norm_num) hl
  obtain ⟨hR, hR'⟩ := rowTurn_side (x := rightPole) (a := 1) (by norm_num) hr
  obtain ⟨hT, hT'⟩ := rowTurn_top (x := topPole) ht
  have kL := key leftPole leftPole_one 1 _ hL'
  have kR := key rightPole rightPole_one (-1) _ hR'
  have kT := key topPole topPole_one 1 _ hT'
  rw [one_smul, one_smul] at kL kT
  rw [neg_one_smul, neg_one_smul] at kR
  refine tangentBundle_ext ?_ ?_
  · rw [coe_gradingPoint]
    fin_cases j
    · exact (by ext i; fin_cases i <;> simp; norm_num :
        (!₂[-4 / 5, 0, 3 / 5] : EuclideanSpace ℝ (Fin 3)) = _).trans hL.symm
    · exact hT.symm
    · exact (by ext i; fin_cases i <;> simp :
        (!₂[4 / 5, 0, 3 / 5] : EuclideanSpace ℝ (Fin 3)) = _).trans hR.symm
  · rw [Canon.BallArc.sphereIncl_gradingPoint]
    fin_cases j
    · refine Eq.trans ?_ kL.symm
      ext i; fin_cases i <;> simp
    · exact kT.symm
    · refine Eq.trans ?_ kR.symm
      ext i; fin_cases i <;> simp
      norm_num

private theorem degree_unique {j : Fin 3} (hj : j ∈ gradingSlots k)
    {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : UnrolledWeightModule.weightDegree g (imageColour r k j))
    (h' : UnrolledWeightModule.weightDegree g' (imageColour r k j)) : g = g' := by
  refine SphereAdaptor.weightDegree_imageEnds_unique (k := k)
    (a := (imageColour r k j, ![false, true, true] j)) ?_ h h'
  unfold SphereAdaptor.imageEnds
  unfold gradingSlots at hj
  by_cases hk : k = 0
  · simp [hk] at hj
    rcases hj with rfl | rfl <;> simp [imageColour, hk]
  · fin_cases j <;> simp [imageColour, hk]

/-- The relabelling of the image of the sphere of degree `k` to the recoloured reflection of the
grading sphere, by the map of the spheres of the moves. -/
def rowRelabelling (θ : UnrolledWeightModule.Recolouring r)
    (hV : θ.colour (UnrolledWeightModule.highestWeightModule r 0) =
      UnrolledWeightModule.highestWeightModule r 0)
    (hσ : k ≠ 0 → θ.colour ((UnrolledWeightModule.periodicity r).obj ⟨k⟩) =
      Bridge.toOtherObj (sigmaModule r k)) :
    Canon.DecoratedSurface.Relabelling (sphere r k).toOther
      ((gradingSphere r k).reflect.recolour θ) where
  toDiffeomorph := rowTurn
  preserves := by
    show Canon.IsOrientationPreserving (Manifold.sphereOrientation 2).toOther
      (-Canon.ManifoldOrientation.sphere 2) rowTurn
    rw [Manifold.toOther_sphereOrientation]
    exact isOrientationReversing_rowTurn
  pointEquiv := rowPointEquiv r k
  range_basePoint := by
    rw [← range_comp]
    refine congrArg range (funext fun _ : Fin 1 => ?_)
    show rowTurn bottomPole = Canon.SphereCurves.southPole
    refine (rowTurn_bottom (by ext i; fin_cases i <;> simp [bottomPole])).trans ?_
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [bottomPole, Canon.SphereCurves.southPole]
  point_eq p := by
    show gradingPoint _ = _
    have aux : ∀ M M' : MarkedPoint r (BordismB.ClosedOrientedManifold.sphere 2), M = M' →
        (⟨rowTurn M.pt, Canon.differential (𝓡 2) (𝓡 2) rowTurn M.pt
          (if M.positive then M.vec else -M.vec)⟩ : TangentBundle (𝓡 2) (Canon.UnitSphere 2)) =
          ⟨rowTurn M'.pt, Canon.differential (𝓡 2) (𝓡 2) rowTurn M'.pt
            (if M'.positive then M'.vec else -M'.vec)⟩ := by
      rintro M _ rfl
      rfl
    exact (gradingPoint_eq_rowTurn r k _).trans (aux _ _ (mark_eq_placeMark r k p).symm)
  sign_eq p := by
    show (!(![true, true, false] ((gradingSlots k).get (rowPointEquiv r k p)))) =
      !((sphere r k).mark p).positive
    rw [mark_eq_placeMark]
    generalize (gradingSlots k).get (rowPointEquiv r k p) = j
    fin_cases j <;> rfl
  colour_eq p := by
    show θ.colour (Canon.DecoratedSurface.gradingColour r k
      ((gradingSlots k).get (rowPointEquiv r k p))) = Bridge.toOtherObj ((sphere r k).mark p).colour
    rw [recoloured_eq r k θ hV hσ (List.get_mem _ _), mark_eq_placeMark]
    generalize (gradingSlots k).get (rowPointEquiv r k p) = j
    fin_cases j
    exacts [(Bridge.toOtherObj_typicalModule 0).symm, rfl, (Bridge.toOtherObj_typicalModule 0).symm]
  omega_eq g hg hgD := by
    have : Subsingleton (Canon.singularHomology 1 ((gradingSphere r k).reflect.recolour θ).surface.carrier) :=
      Canon.subsingleton_singularHomology_sphere₂
    refine Canon.RelativeCohomologyOne.ext_pointMeridians
      (S := ((gradingSphere r k).reflect.recolour θ).surface) (finite_range _)
      (Canon.DecoratedSurface.subsingleton_southPole k) ?_
    rintro _ ⟨q, rfl⟩ γ hγ
    obtain ⟨p, rfl⟩ := (rowPointEquiv r k).surjective q
    have hq : (((gradingSphere r k).reflect.recolour θ).point (rowPointEquiv r k p)).proj =
        rowTurn ((sphere r k).mark p).pt := by
      show (gradingPoint _).proj = _
      rw [gradingPoint_eq_rowTurn r k, mark_eq_placeMark]
    have hpre : Canon.IsOrientationPreserving (Manifold.sphereOrientation 2).toOther
        (-Canon.ManifoldOrientation.sphere 2) rowTurn := by
      rw [Manifold.toOther_sphereOrientation]
      exact isOrientationReversing_rowTurn
    have hmer : Canon.IsPointMeridian (sphere r k).toOther.surface (sphere r k).toOther.points
        ((sphere r k).toOther.point p).proj (g.comp γ) := by
      have := hγ.map_diffeomorph (X := ((gradingSphere r k).reflect.recolour θ).surface)
        (Y := (sphere r k).toOther.surface) rowTurn.symm hpre.symm_diffeomorph
        (Q := (sphere r k).toOther.points) (fun y => ?_) g hgD
      · have e : rowTurn.symm (((gradingSphere r k).reflect.recolour θ).point (rowPointEquiv r k p)).proj =
            ((sphere r k).toOther.point p).proj :=
          (congrArg rowTurn.symm hq).trans
            (rowTurn.symm_apply_apply ((sphere r k).mark p).pt)
        exact e ▸ (this : Canon.IsPointMeridian (sphere r k).toOther.surface
          (sphere r k).toOther.points
          (rowTurn.symm (((gradingSphere r k).reflect.recolour θ).point (rowPointEquiv r k p)).proj) (g.comp γ))
      · constructor
        · rintro ⟨i, hi⟩
          refine ⟨rowPointEquiv r k i, ?_⟩
          show (gradingPoint _).proj = _
          rw [gradingPoint_eq_rowTurn r k, ← mark_eq_placeMark]
          exact (congrArg rowTurn hi).trans (rowTurn.apply_symm_apply y)
        · rintro ⟨i, hi⟩
          obtain ⟨i', rfl⟩ := (rowPointEquiv r k).surjective i
          refine ⟨i', ?_⟩
          have h2 : (gradingPoint ((gradingSlots k).get (rowPointEquiv r k i'))).proj = y := hi
          rw [gradingPoint_eq_rowTurn r k, ← mark_eq_placeMark] at h2
          exact (rowTurn.symm_apply_apply _).symm.trans (congrArg rowTurn.symm h2)
    have hS := (sphere r k).toOther.omega_meridian p _ hmer
    have hT := ((gradingSphere r k).reflect.recolour θ).omega_meridian (rowPointEquiv r k p) γ hγ
    refine (Canon.RelativeCohomologyOne.toHomologyHom_map g hg _ _).trans ?_
    refine (congrArg (Canon.RelativeCohomologyOne.toHomologyHom (sphere r k).toOther.omega)
      (Canon.singularHomologyMap_loopHomologyClass g γ)).trans ?_
    have hsign : ((gradingSphere r k).reflect.recolour θ).sign (rowPointEquiv r k p) =
        (sphere r k).toOther.sign p := by
      show (!(![true, true, false] ((gradingSlots k).get (rowPointEquiv r k p)))) =
        !((sphere r k).mark p).positive
      rw [mark_eq_placeMark]
      generalize (gradingSlots k).get (rowPointEquiv r k p) = j
      fin_cases j <;> rfl
    have hcol : (sphere r k).toOther.colour p =
        imageColour r k ((gradingSlots k).get (rowPointEquiv r k p)) := by
      show Bridge.toOtherObj ((sphere r k).mark p).colour = _
      rw [mark_eq_placeMark]
      generalize (gradingSlots k).get (rowPointEquiv r k p) = j
      fin_cases j
      exacts [Bridge.toOtherObj_typicalModule 0, rfl, Bridge.toOtherObj_typicalModule 0]
    rw [hcol] at hS
    change UnrolledWeightModule.weightDegree _ (θ.colour (Canon.DecoratedSurface.gradingColour r k
      ((gradingSlots k).get (rowPointEquiv r k p)))) at hT
    rw [recoloured_eq r k θ hV hσ (List.get_mem _ _)] at hT
    rw [hsign] at hT
    have := degree_unique r k (List.get_mem (gradingSlots k) _) hS hT
    split_ifs at this <;> simp only [neg_smul, one_smul, neg_inj] at this <;> exact this
  lagrangian_eq := by
    have : Subsingleton (Canon.singularHomology 1 ((gradingSphere r k).reflect.recolour θ).surface.carrier) :=
      Canon.subsingleton_singularHomology_sphere₂
    have : Subsingleton (Canon.RealFirstCohomology ((gradingSphere r k).reflect.recolour θ).surface.carrier) :=
      ⟨fun a b => AddMonoidHom.ext fun z => by
        rw [Subsingleton.elim (α := Canon.singularHomology 1
          ((gradingSphere r k).reflect.recolour θ).surface.carrier) z 0, map_zero, map_zero]⟩
    exact Submodule.ext fun a => by simp [Subsingleton.elim a 0]

end CGP.PantsMoves

end

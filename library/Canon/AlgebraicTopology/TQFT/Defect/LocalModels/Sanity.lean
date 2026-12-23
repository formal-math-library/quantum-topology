/-
Tests for local neighbourhoods, defect spheres and defect bordisms.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels
import Canon.Geometry.Manifold.Stratified.Oriented.Cylinder
import Canon.Geometry.Manifold.Stratified.Oriented.Collared.Sanity
import Canon.Geometry.Manifold.Stratified.Oriented.Sanity
import Canon.Lemmas.OrientedStratified.Circle
import Canon.Lemmas.OrientedStratified.DefectBordisms
import Canon.Lemmas.OrientedStratified.GluingLaws
import Canon.Lemmas.OrientedStratified.ModelsTopOriented
import Canon.Lemmas.OrientedStratified.Sphere
import Canon.Lemmas.OrientedStratified.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Examples of local neighbourhoods and defect bordisms

There are three local neighbourhoods of dimension one; the product of the negative point with the
line is oriented backwards; cones have either sign at the origin; the circle, plain or with a
signed point, is a defect sphere and the oppositely oriented one is none. The circle is an object
and its cylinder a morphism; a circle whose stratum is oriented against it, like a point whose
sign differs from the orientation, is no object. A circle with two points and arcs of opposite
orientations is a bordism from nothing to nothing that is no morphism of defect bordisms. The
sphere with a signed point is a defect sphere of dimension two.
-/

noncomputable section

namespace OrientedStratified.Sanity

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff

/-- The marked point of a pointed line has the given sign. -/
theorem sign_pointedLine (ε : ℤˣ) :
    ∀ e ∈ ((pointedLine {0} Subset.rfl ε).strataAtlas 0).charts, ∀ x ∈ e.source, (e x).1 = ε := by
  intro e he x hx
  have : Subsingleton (stratumOf (lineSkeleton ({0} : Set (Euc 1))) 0) :=
    ⟨fun x y => Subtype.ext ((mem_singleton_iff.1 x.2.1).trans (mem_singleton_iff.1 y.2.1).symm)⟩
  exact @sign_of_mem_signAtlas ε (stratumOf (lineSkeleton ({0} : Set (Euc 1))) 0) _ this e he x hx

/-- The three local neighbourhoods of dimension one: the plain line and the two marked ones,
which differ. -/
theorem ncard_localNeighbourhoods_zero : (localNeighbourhoods 0).ncard = 3 := by
  have h0 : ∀ ε, pointedLine ∅ (empty_subset _) (1 : ℤˣ) ≠ pointedLine {0} Subset.rfl ε :=
    fun ε h => by
      have := congrFun (congrArg Stratification.skeleton h) 0
      exact (Set.ext_iff.1 this (0 : Euc 1)).2 (mem_singleton 0)
  have h1 : pointedLine {0} Subset.rfl (1 : ℤˣ) ≠ pointedLine {0} Subset.rfl (-1) := fun h => by
    have hneg : ∀ e ∈ ((pointedLine {0} Subset.rfl (1 : ℤˣ)).strataAtlas 0).charts,
        ∀ x ∈ e.source, (e x).1 = -1 := by
      rw [h]
      exact sign_pointedLine (-1)
    obtain ⟨e, he, hx⟩ := ((pointedLine {0} Subset.rfl (1 : ℤˣ)).strataAtlas 0).exists_mem_source
      ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    exact absurd ((sign_pointedLine 1 e he _ hx).symm.trans (hneg e he _ hx)) (by decide)
  show ({pointedLine ∅ _ 1, pointedLine {0} _ 1, pointedLine {0} _ (-1)} : Set _).ncard = 3
  rw [ncard_eq_three]
  exact ⟨_, _, _, h0 1, h0 (-1), h1, rfl⟩

/-- A stratum of the product with the line is a stratum times the line, one dimension up. -/
theorem mem_stratum_lineCylinder {n : ℕ} (S : Stratification fullSpace n (Euc n)) (j : ℕ)
    (y : Euc (n + 1)) :
    y ∈ S.lineCylinder.stratum (j + 1) ↔ (eucProdHomeomorph n y).1 ∈ S.stratum j :=
  (Stratification.mem_stratum_iff (S := S.prodLine.comap _ (eucProdHomeomorph n).isOpenEmbedding)
    (S' := S.prodLine) (f := eucProdHomeomorph n) (fun _ => Iff.rfl) (j + 1)).symm.trans
    Stratification.mem_stratumOf_prodSkeleton

/-- Products with the line of local neighbourhoods are local neighbourhoods. -/
theorem lineCylinder_mem {n : ℕ} {T : Stratification fullSpace (n + 1) (Euc (n + 1))}
    (h : T ∈ localNeighbourhoods n) : T.lineCylinder ∈ localNeighbourhoods (n + 1) :=
  Or.inl (mem_image_of_mem _ h)

/-- A cone over a defect sphere is a local neighbourhood, with either sign. -/
theorem cone_mem {n : ℕ} {S : Stratification fullSpace (n + 1) (UnitSphere (n + 1))}
    (h : S ∈ defectSphereSet n) (ε : ℤˣ) : S.cone ε ∈ localNeighbourhoods (n + 1) :=
  Or.inr ⟨S, h, ε, rfl⟩

/-- The origin is the only stratum of dimension zero of a cone, with the chosen sign. -/
theorem cone_stratum_zero {n : ℕ} (S : Stratification fullSpace n (UnitSphere n)) (ε : ℤˣ) :
    (S.cone ε).stratum 0 = {0} ∧
      ∀ e ∈ ((S.cone ε).strataAtlas 0).charts, ∀ x ∈ e.source, (e x).1 = ε := by
  refine ⟨Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩,
    fun e he x hx => ?_⟩
  have : Subsingleton (stratumOf (coneSkeleton S.skeleton) 0) :=
    ⟨fun x y => Subtype.ext ((mem_singleton_iff.1 x.2.1).trans (mem_singleton_iff.1 y.2.1).symm)⟩
  exact @sign_of_mem_signAtlas ε (stratumOf (coneSkeleton S.skeleton) 0) _ this e he x hx

/-- The rays over a stratum of the sphere form the stratum of one dimension more. -/
theorem mem_stratum_cone {n : ℕ} (S : Stratification fullSpace n (UnitSphere n)) (ε : ℤˣ) (j : ℕ)
    (y : Euc (n + 1)) :
    y ∈ (S.cone ε).stratum (j + 1) ↔ ∃ h : y ≠ 0, direction y h ∈ S.stratum j :=
  mem_stratumOf_coneSkeleton

/-- The top stratum of the circle carries the orientation of the circle. -/
theorem circle_isTopOriented : Circle.strat.IsTopOriented :=
  Stratification.isTopOriented_of_forall fun _ => Stratification.topOrientedAt_of_restrict
    Circle.atlas circle_atlas_subset fun _ => MaximalAtlas.isIsoAt_comap Circle.atlas Subtype.val
      isOpen_circle_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph _

/-- The circle is a defect sphere, so cones over it are local neighbourhoods of dimension two. -/
theorem circle_mem_defectSphereSet : Circle.strat ∈ defectSphereSet 0 :=
  ⟨circle_isFrontierFinite, Circle.isIsoAt_radial, circle_isTopOriented⟩

/-- The two positive points are an object of defect bordisms. -/
theorem twoPoints_isDefectObject : IsDefectObject twoPoints := by
  intro e he x hx
  refine ⟨@discreteChart Bool _ _ (show Bool from x.1),
    @mem_discreteAtlas (degreeGroupoid _) _ Bool _ _ (show Bool from x.1), rfl, ?_⟩
  have hev : ∀ᶠ y : twoPoints.strat.stratum 0 in 𝓝 x, y = x :=
    (@isOpen_discrete (stratumOf (fun _ => (univ : Set Bool)) 0) _ _ {x}).mem_nhds rfl
  filter_upwards [hev] with y hy
  subst hy
  refine Prod.ext ?_ (Subtype.ext (funext fun i => i.elim0))
  exact (sign_eq_of_mem _ he (@mem_discreteAtlas (smoothGroupoid _) _
    (stratumOf (fun _ => (univ : Set Bool)) 0) _ _ y) hx rfl).symm

/-- The positive point whose stratum is negative. -/
def wronglySigned : Closed.{0} 0 where
  carrier := Unit
  strat :=
    { skeleton := fun _ => univ
      monotone := fun _ _ _ => le_rfl
      skeleton_top := rfl
      isModel := Or.inl rfl
      orientation := discreteAtlas _ Unit
      strataAtlas := fun
        | 0 => signAtlas (-1) _
        | j + 1 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 0 j.succ_pos))
            fun _ h => absurd h id }
  isFrontierFinite := ⟨fun A hA B hB ⟨x, hxA, hxB⟩ => by
    rw [closure_discrete] at hxB ⊢
    rw [Stratification.strataIn_eq_of_mem hA hB hxA hxB], Set.toFinite _⟩

/-- A point whose sign is opposite to the orientation is no object of defect bordisms. -/
theorem not_isDefectObject_wronglySigned : ¬ IsDefectObject wronglySigned := by
  intro h
  let x : wronglySigned.strat.stratum 0 := ⟨(), trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨e, he, hx⟩ := (wronglySigned.strat.strataAtlas 0).exists_mem_source x
  obtain ⟨d, hd, hdx, hde⟩ := h e he x hx
  have hs : Subsingleton (stratumOf (fun _ => (univ : Set Unit)) 0) := inferInstance
  have h1 : (e x).1 = -1 :=
    @sign_of_mem_signAtlas (-1) (stratumOf (fun _ => (univ : Set Unit)) 0) _ hs e he x hx
  have hc : @discreteChart Unit _ _ () ∈ wronglySigned.strat.orientation.charts :=
    @mem_discreteAtlas (degreeGroupoid _) _ Unit _ _ ()
  have hmem : d () ∈ (d.symm.trans (@discreteChart Unit _ _ ())).source := ⟨d.map_source hdx, rfl⟩
  obtain ⟨g, -, A, hA, -⟩ :=
    ((wronglySigned.strat.orientation.compatible d hd _ hc).1 _ hmem).2 (by
      show _ ∈ interior (univ : Set (Fin 0 → ℝ))
      simp)
  have h2 : ((d.symm.trans (@discreteChart Unit _ _ ())) (d ())).1 = 1 := rfl
  have h3 : (d ()).1 = -1 := (congrArg Prod.fst hde.self_of_nhds).trans h1
  rw [h2, h3, ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton] at hA
  simp [sign] at hA
  linarith

/-- In dimension zero the sign of a point matters: not every closed manifold is an object. -/
theorem exists_point_not_object : ∃ M : Closed.{0} 0, ¬ IsDefectObject M :=
  ⟨wronglySigned, not_isDefectObject_wronglySigned⟩

/-- The cylinder of an object is a morphism of defect bordisms. -/
theorem cylinder_isDefectMorphism {n : ℕ} (M : Closed.{0} n) (hM : IsDefectObject M) :
    IsDefectMorphism (Quot.mk _ (Bord.cylinder M) : Bord.Class M M) :=
  ⟨hM, hM, Bord.cylinder M, rfl, Bord.isDefect_cylinder M hM⟩

/-- The cylinder of two points and its twisted form are different morphisms. -/
theorem class_cylinder_ne_twisted :
    (Quot.mk _ (Bord.cylinder twoPoints) : Bord.Class twoPoints twoPoints) ≠ Quot.mk _ twistedCylinder :=
  fun h => not_equiv_twisted ((Bord.equiv_equivalence).eqvGen_iff.1 (Quot.eqvGen_exact h))

/-- A class of bordisms out of an object with a wrong sign is no defect morphism. -/
theorem not_isDefectMorphism_wronglySigned (f : Bord.Class wronglySigned wronglySigned) :
    ¬ IsDefectMorphism f := fun h => not_isDefectObject_wronglySigned h.1

/-- The change `z ↦ a + k · arctan z` of coordinates of the line, for `k` one or two. -/
def arcChange (a : ℝ) (k : Fin 2) :
    OpenPartialHomeomorph (SignedModel (fullSpace 1)) (SignedModel (fullSpace 1)) where
  toFun q := (q.1, ⟨fun _ => a + ((k : ℕ) + 1) * Real.arctan (q.2.1 0), trivial⟩)
  invFun q := (q.1, ⟨fun _ => Real.tan ((q.2.1 0 - a) / ((k : ℕ) + 1)), trivial⟩)
  source := univ
  target := {q | |(q.2.1 0 - a) / ((k : ℕ) + 1)| < Real.pi / 2}
  map_source' q _ := by
    show |(a + _ * Real.arctan (q.2.1 0) - a) / _| < Real.pi / 2
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity)]
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  map_target' _ _ := trivial
  left_inv' q _ := Prod.ext rfl (Subtype.ext (funext fun i => by
    show Real.tan ((a + _ * Real.arctan (q.2.1 0) - a) / _) = q.2.1 i
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity), Real.tan_arctan,
      Subsingleton.elim i 0]))
  right_inv' q hq := Prod.ext rfl (Subtype.ext (funext fun i => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |(q.2.1 0 - a) / ((k : ℕ) + 1)| < Real.pi / 2 from hq)
    show a + _ * Real.arctan (Real.tan ((q.2.1 0 - a) / _)) = q.2.1 i
    rw [Real.arctan_tan h1 h2, mul_div_cancel₀ _ (by positivity), add_sub_cancel,
      Subsingleton.elim i 0]))
  open_source := isOpen_univ
  open_target := isOpen_lt ((((continuous_apply 0).comp
    (continuous_subtype_val.comp continuous_snd)).sub continuous_const).div_const _).abs
      continuous_const
  continuousOn_toFun := (continuous_fst.prodMk ((continuous_pi fun _ =>
    continuous_const.add (continuous_const.mul (Real.continuous_arctan.comp ((continuous_apply 0).comp
      (continuous_subtype_val.comp continuous_snd))))).subtype_mk _)).continuousOn
  continuousOn_invFun := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |(q.2.1 0 - a) / ((k : ℕ) + 1)| < Real.pi / 2 from hq)
    refine (continuousAt_fst.prodMk (IsInducing.subtypeVal.continuousAt_iff.2 ?_)).continuousWithinAt
    refine continuousAt_pi.2 fun _ => ?_
    exact ContinuousAt.comp (x := q) (g := Real.tan)
      (f := fun r : SignedModel (fullSpace 1) => (r.2.1 0 - a) / ((k : ℕ) + 1))
      (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne')
      ((((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const).div_const _).continuousAt

theorem mapLast_zero (φ : ℝ → ℝ) (z : Fin 1 → ℝ) : mapLast 0 φ z = fun _ => φ (z 0) := by
  funext i
  rw [Fin.eq_zero i]
  exact mapLast_last 0 φ z

theorem arcChange_mem (a : ℝ) (k : Fin 2) : arcChange a k ∈ smoothGroupoid (fullSpace 1) := by
  refine ⟨fun q _ => ?_, fun q hq => ?_⟩
  · refine isSmoothChangeAt_of_mapLast (j := 0) (K := univ) (K' := univ)
      (φ := fun t => a + ((k : ℕ) + 1) * Real.arctan t)
      (Eventually.of_forall fun r => ⟨rfl,
        (mapLast_zero (fun t => a + ((k : ℕ) + 1) * Real.arctan t) r.2.1).symm⟩)
      (contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)).contDiffAt ?_ (by simp)
    have h : HasDerivAt (fun t => a + ((k : ℕ) + 1) * Real.arctan t)
        (((k : ℕ) + 1) * (1 / (1 + q.2.1 (Fin.last 0) ^ 2))) (q.2.1 (Fin.last 0)) :=
      ((Real.hasDerivAt_arctan _).const_mul _).const_add a
    rw [h.deriv, SignedModel.sign_one, one_mul]
    positivity
  · obtain ⟨h1, h2⟩ := abs_lt.1
      (show |(q.2.1 0 - a) / ((k : ℕ) + 1)| < Real.pi / 2 from hq)
    have hc : Real.cos ((q.2.1 (Fin.last 0) - a) / ((k : ℕ) + 1)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
    refine isSmoothChangeAt_of_mapLast (j := 0) (K := univ) (K' := univ)
      (φ := fun t => Real.tan ((t - a) / ((k : ℕ) + 1)))
      (Eventually.of_forall fun r => ⟨rfl,
        (mapLast_zero (fun t => Real.tan ((t - a) / ((k : ℕ) + 1))) r.2.1).symm⟩)
      (ContDiffAt.comp (g := Real.tan) (f := fun t => (t - a) / ((k : ℕ) + 1)) _
        (Real.contDiffAt_tan.2 hc) ((contDiffAt_id.sub contDiffAt_const).div_const _)) ?_ (by simp)
    have h : HasDerivAt (fun t => Real.tan ((t - a) / ((k : ℕ) + 1)))
        (1 / Real.cos ((q.2.1 (Fin.last 0) - a) / ((k : ℕ) + 1)) ^ 2 * (1 / ((k : ℕ) + 1)))
        (q.2.1 (Fin.last 0)) :=
      HasDerivAt.comp (h₂ := Real.tan) (h := fun t => (t - a) / ((k : ℕ) + 1)) _
        (Real.hasDerivAt_tan hc) (((hasDerivAt_id _).sub_const a).div_const _)
    rw [h.deriv, SignedModel.sign_one, one_mul]
    exact mul_pos (one_div_pos.2 (pow_two_pos_of_ne_zero hc)) (by positivity)

/-- The arc around the angle `a` of half width `π / 2` or `π`. -/
def arc (a : ℝ) (k : Fin 2) (y : Euc 1) : UnitSphere 1 :=
  Circle.point (a + ((k : ℕ) + 1) * Real.arctan (y 0))

theorem arc_mem_target (a : ℝ) (k : Fin 2) (w : Euc 1) :
    arcChange a k (eucChart 1 w) ∈ (Circle.chart a).target :=
  ⟨rfl, by
    show |a - (a + ((k : ℕ) + 1) * Real.arctan (w 0))| < Real.pi
    rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℕ) + 1)]
    have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan (w 0), Real.arctan_lt_pi_div_two (w 0)⟩
    have hk : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ k.2
    nlinarith [abs_nonneg (Real.arctan (w 0)), Real.pi_pos]⟩

theorem arc_injective (a : ℝ) (k : Fin 2) : Function.Injective (arc a k) := fun y z h => by
  have h' := congrArg (Circle.chart a) h
  have hy := (Circle.chart a).right_inv (arc_mem_target a k y)
  have hz := (Circle.chart a).right_inv (arc_mem_target a k z)
  have e : a + ((k : ℕ) + 1) * Real.arctan (y 0) = a + ((k : ℕ) + 1) * Real.arctan (z 0) :=
    congrArg (fun q : SignedModel (fullSpace 1) => q.2.1 0) (hy.symm.trans (h'.trans hz))
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact Real.arctan_injective (mul_left_cancel₀ (by positivity) (add_left_cancel e))

/-- An arc is an oriented isomorphism of manifolds. -/
theorem isIsoAt_arc (a : ℝ) (k : Fin 2) {G : StructureGroupoid (SignedModel (fullSpace 1))}
    [ClosedUnderRestriction G] (b : MaximalAtlas G (UnitSphere 1))
    (hG : smoothGroupoid (fullSpace 1) ≤ G) (hb : Circle.chart a ∈ b.charts) (z : Euc 1) :
    (eucAtlas 1 G).IsIsoAt b (arc a k) z := by
  have he : eucChart 1 ∈ (eucAtlas 1 G).charts := by
    unfold eucAtlas singleChartAtlas
    exact MaximalAtlas.subset_generate _ _ rfl
  have hsym : ∀ w : Euc 1, (Circle.chart a).symm (arcChange a k (eucChart 1 w)) = arc a k w :=
    fun w => rfl
  refine ⟨(eucChart 1).trans (arcChange a k), MaximalAtlas.trans_mem _ he (hG (arcChange_mem a k)),
    Circle.chart a, hb, ⟨trivial, trivial⟩, fun w _ => ?_, fun w _ => ?_⟩
  · rw [← hsym w]
    exact (Circle.chart a).map_target (arc_mem_target a k w)
  · show Circle.chart a (arc a k w) = arcChange a k (eucChart 1 w)
    rw [← hsym w]
    exact (Circle.chart a).right_inv (arc_mem_target a k w)

theorem chart_mem_orientation (a : ℝ) : Circle.chart a ∈ Circle.orientation.charts := by
  unfold Circle.orientation
  exact MaximalAtlas.subset_generate _ _ (mem_range_self a)

theorem chart_mem_atlas (a : ℝ) : Circle.chart a ∈ Circle.atlas.charts := by
  unfold Circle.atlas
  exact MaximalAtlas.subset_generate _ _ (mem_range_self a)

/-- An arc is an isomorphism of stratified manifolds onto a piece of a circle whose arcs are
oriented by it, when it respects the points. -/
theorem isOrientedIsoAt_arc (a : ℝ) (k : Fin 2) (D : Set (Euc 1)) (hD : D ⊆ {0}) (ε : ℤˣ)
    (S : Stratification fullSpace 1 (UnitSphere 1)) (ho : S.orientation = Circle.orientation)
    (hop : IsOpen (S.stratum 1))
    (hs : S.strataAtlas 1 = Circle.atlas.comap Subtype.val
      hop.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    (hmem : ∀ w j, arc a k w ∈ S.skeleton j ↔ w ∈ lineSkeleton D j)
    (h0 : ∀ x (hx : x ∈ (pointedLine D hD ε).stratum 0),
      ∃ φ : (pointedLine D hD ε).stratum 0 → S.stratum 0,
        (∀ y, (φ y : UnitSphere 1) = arc a k y) ∧
          ((pointedLine D hD ε).strataAtlas 0).IsIsoAt (S.strataAtlas 0) φ ⟨x, hx⟩)
    (y : Euc 1) : (pointedLine D hD ε).IsOrientedIsoAt S (arc a k) y := by
  refine ⟨ho ▸ isIsoAt_arc a k _ smoothGroupoid_le_degreeGroupoid (chart_mem_orientation a) y,
    Eventually.of_forall hmem, fun j hy => ?_⟩
  match j, hy with
  | 0, hy =>
    obtain ⟨φ, hφ, hφi⟩ := h0 y hy
    exact ⟨φ, Eventually.of_forall hφ, hφi⟩
  | j + 2, hy => exact absurd trivial (hy.2 1 (by omega))
  | 1, hy =>
    let φ : stratumOf (lineSkeleton D) 1 → S.stratum 1 := fun w =>
      ⟨arc a k w, (hmem w 1).2 w.2.1, fun i hi h => w.2.2 i hi ((hmem w i).1 h)⟩
    refine ⟨φ, Eventually.of_forall fun _ => rfl, ?_⟩
    have hA : ((pointedLine D hD ε).strataAtlas 1).IsIsoAt (eucAtlas 1 _) Subtype.val ⟨y, hy⟩ :=
      MaximalAtlas.isIsoAt_comap _ Subtype.val
        (((stratumOf_lineSkeleton_one D).symm ▸ ((finite_singleton (0 : Euc 1)).subset
          hD).isClosed.isOpen_compl :
            IsOpen (stratumOf (lineSkeleton D) 1)).isOpenEmbedding_subtypeVal.isLocalHomeomorph) _
    have hB : (S.strataAtlas 1).IsIsoAt Circle.atlas Subtype.val (φ ⟨y, hy⟩) := by
      rw [hs]
      exact MaximalAtlas.isIsoAt_comap _ _ _ _
    exact hB.of_comp_left (f := φ) (hA.comp (isIsoAt_arc a k _ le_rfl (chart_mem_atlas a) y))
      (IsInducing.subtypeVal.continuousAt_iff.2
        (hA.comp (isIsoAt_arc a k _ le_rfl (chart_mem_atlas a) y)).continuousAt)

/-- The circle is an object of defect bordisms of dimension two. -/
theorem circle_isDefectObject : IsDefectObject circle := fun (x : UnitSphere 1) => by
  let a : ℝ := 0 - (Circle.rot 0 (x : Euc 2).ofLp).arg
  have hiso := isOrientedIsoAt_arc a 0 ∅ (empty_subset _) 1 Circle.strat rfl isOpen_circle_stratum
    rfl (fun w j => by cases j <;> exact Iff.rfl) (fun _ hx => absurd hx.1 id)
  refine ⟨pointedLine ∅ (empty_subset _) 1, Or.inl rfl, arc a 0,
    Stratification.isOpenEmbedding_of_isOrientedIsoAt (arc_injective a 0) hiso, ⟨0, ?_⟩, hiso⟩
  show Circle.point (a + _ * Real.arctan ((0 : Euc 1) 0)) = x
  rw [show ((0 : Euc 1) 0) = 0 from rfl, Real.arctan_zero, mul_zero, add_zero]
  exact Circle.eq_point 0 x

section Examples

open Stratification

/-- The negative point times the line is a local neighbourhood of dimension two, and its line is
oriented by the negative direction. -/
theorem exists_model_negative_line :
    ∃ T ∈ localNeighbourhoods 1, (∀ y, y ∈ T.stratum 1 ↔ y 0 = 0) ∧
      ∀ x : T.stratum 1, ∃ e ∈ (T.strataAtlas 1).charts, x ∈ e.source ∧ (e x).1 = -1 ∧
        ∀ᶠ y in 𝓝 x, ((e y).2 : Fin 1 → ℝ) 0 = (y : Euc 2) 1 := by
  let T₀ := pointedLine {0} Subset.rfl (-1)
  have hT₀ : T₀ ∈ localNeighbourhoods 0 := Or.inr (Or.inr rfl)
  refine ⟨T₀.lineCylinder, lineCylinder_mem hT₀, fun y => ?_, fun x => ?_⟩
  · rw [mem_stratum_lineCylinder T₀ 0 y]
    show _ ∈ stratumOf (lineSkeleton _) 0 ↔ _
    rw [stratumOf_lineSkeleton_zero]
    show (eucProdHomeomorph 1 y).1 = 0 ↔ _
    constructor
    · exact fun h => congrFun (congrArg WithLp.ofLp h) 0
    · exact fun h => PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h
  · obtain ⟨φ, hφ, hφi⟩ := (isOrientedIsoAt_comap T₀.prodLine _
      (eucProdHomeomorph 1).isOpenEmbedding x.1).2.2 1 x.2
    let ψ := prodStratumHomeomorph T₀.skeleton univ 0
    let A := (T₀.strataAtlas 0).prod univ (G' := smoothGroupoid (lastIn 0 (univ : Set ℝ)))
      fun _ => liftPartial_mem_smoothGroupoid univ
    obtain ⟨e₀, he₀, hx₀⟩ := (T₀.strataAtlas 0).exists_mem_source (ψ (φ x)).1
    have hc : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ e₀) ∈
        (T₀.prodLine.strataAtlas 1).charts := by
      show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
      unfold MaximalAtlas.comap
      exact MaximalAtlas.subset_generate _ _ ⟨_,
        MaximalAtlas.prodChart_mem_prod (T₀.strataAtlas 0) _ he₀, fun q hq => hq.2, fun q _ => rfl⟩
    obtain ⟨e, he, hxe, hev⟩ := exists_chart_of_isIsoAt hφi hc ⟨trivial, ⟨hx₀, trivial⟩, trivial⟩
    refine ⟨e, he, hxe, ?_, ?_⟩
    · exact (congrArg Prod.fst hev.self_of_nhds).trans (sign_pointedLine (-1) e₀ he₀ _ hx₀)
    · filter_upwards [hev, hφ] with y hy hy'
      refine (congrArg (fun q : SignedModel (fullSpace 1) => (q.2 : Fin 1 → ℝ) 0) hy).trans ?_
      show (Fin.snoc ((e₀ (ψ (φ y)).1).2 : Fin 0 → ℝ) ((φ y : Euc 1 × (univ : Set ℝ)).2 : ℝ) :
        Fin 1 → ℝ) (Fin.last 0) = _
      rw [Fin.snoc_last, hy']
      rfl

/-- Over the circle the cone with either sign is a local neighbourhood of dimension two. -/
theorem exists_model_cone (ε : ℤˣ) :
    ∃ T ∈ localNeighbourhoods 1, T.stratum 0 = {0} ∧ T.stratum 1 = ∅ ∧
      ∀ e ∈ (T.strataAtlas 0).charts, ∀ x ∈ e.source, (e x).1 = ε :=
  ⟨_, cone_mem circle_mem_defectSphereSet ε, (cone_stratum_zero _ ε).1,
    eq_empty_of_forall_notMem fun y hy =>
      let ⟨_, h⟩ := (mem_stratum_cone _ ε 0 y).1 hy
      h.1,
    (cone_stratum_zero _ ε).2⟩

/-- The marked point of a local neighbourhood can only be the origin. -/
theorem stratum_zero_subset {n : ℕ} {T : Stratification fullSpace (n + 1) (Euc (n + 1))}
    (h : T ∈ localNeighbourhoods n) : T.stratum 0 ⊆ {0} := by
  intro y hy
  cases n with
  | zero =>
    rcases h with rfl | rfl | rfl
    exacts [absurd hy.1 (notMem_empty _), hy.1, hy.1]
  | succ n =>
    rcases h with ⟨T', -, rfl⟩ | ⟨S, -, ε, rfl⟩
    exacts [absurd hy.1 id, hy.1]

/-- A cone with all orientations reversed, of the space and of the strata, is no local
neighbourhood. -/
theorem rev_cone_not_mem : (Circle.strat.cone 1).rev ∉ localNeighbourhoods 1 := by
  rintro (⟨T, -, hT⟩ | ⟨S, -, ε, hS⟩)
  · have := congrFun (congrArg Stratification.skeleton hT) 0
    exact (Set.ext_iff.1 this (0 : Euc 2)).2 (mem_singleton 0)
  · have h0 : eucChart 2 ∈ (S.cone ε).orientation.charts := Circle.eucChart_mem
    have h1 : _ ∈ (Circle.strat.cone 1).rev.orientation.charts :=
      MaximalAtlas.trans_mem_push _ _ rfl rev_mem_degreeGroupoid Circle.eucChart_mem
    rw [hS] at h1
    exact MaximalAtlas.not_opposite _ h0 h1 (x := (0 : Euc 2)) trivial ⟨trivial, trivial⟩
      (mem_interior_fullSpace _) (Eventually.of_forall fun y => rfl)

/-- The circle with the orientation of its stratum reversed and that of the circle kept. -/
def flippedStrat : Stratification fullSpace 1 (UnitSphere 1) :=
  { Circle.strat with strataAtlas := Circle.strat.rev.strataAtlas }

theorem flippedStrat_not_topOriented : ¬ flippedStrat.IsTopOriented := by
  intro h
  let x : Circle.strat.stratum 1 := ⟨Circle.point 0, Circle.stratumOf_plainSkeleton_one.ge trivial⟩
  obtain ⟨e, he, hx⟩ := (Circle.strat.strataAtlas 1).exists_mem_source x
  obtain ⟨d, hd, hdx, hde⟩ := circle_isTopOriented e he x hx
  have he' : _ ∈ (flippedStrat.strataAtlas 1).charts :=
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid he
  obtain ⟨d', hd', hdx', hde'⟩ := h _ he' x ⟨hx, trivial⟩
  refine MaximalAtlas.not_opposite _ hd hd' hdx hdx' (mem_interior_fullSpace _) ?_
  have hmap := isOpen_circle_stratum.isOpenEmbedding_subtypeVal.map_nhds_eq x
  rw [← hmap, eventually_map]
  filter_upwards [hde, hde'] with y hy hy'
  rw [hy', hy]
  rfl

/-- Some stratified circle with the orientation of the boundary of the disc is no defect sphere:
its stratum is oriented against it. -/
theorem exists_not_topOriented_not_mem :
    ∃ S : Stratification fullSpace 1 (UnitSphere 1),
      S.IsFrontierFinite univ ∧ S.IsSphereOriented ∧ S ∉ defectSphereSet 0 :=
  ⟨flippedStrat, circle_isFrontierFinite, Circle.isIsoAt_radial,
    fun h => flippedStrat_not_topOriented h.2.2⟩

/-- The circle with all orientations reversed is not oriented as the boundary of the disc. -/
theorem circle_rev_not_sphereOriented : ¬ Circle.strat.rev.IsSphereOriented := by
  intro h
  let p : UnitSphere 1 × (univ : Set ℝ) := (Circle.point 0, ⟨0, trivial⟩)
  have hid : Circle.strat.prodLine.orientation.IsIsoAt Circle.strat.rev.prodLine.orientation id p :=
    (h p).of_comp_left (f := id) (Circle.isIsoAt_radial p) continuousAt_id
  obtain ⟨c, hc, hxc⟩ := Circle.strat.orientation.exists_mem_source p.1
  have hc' : _ ∈ Circle.strat.rev.orientation.charts :=
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_degreeGroupoid hc
  have hP : MaximalAtlas.prodChart univ c ∈ Circle.strat.prodLine.orientation.charts :=
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 1 univ)) _
      (fun _ => liftPartial_mem_degreeGroupoid univ) hc
  have hP' : _ ∈ Circle.strat.rev.prodLine.orientation.charts :=
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 1 univ)) _
      (fun _ => liftPartial_mem_degreeGroupoid univ) hc'
  obtain ⟨e, he, hxe, hev⟩ := exists_chart_of_isIsoAt hid hP' ⟨⟨⟨hxc, trivial⟩, trivial⟩, trivial⟩
  refine MaximalAtlas.not_opposite _ hP he ⟨⟨hxc, trivial⟩, trivial⟩ hxe
    (mem_interior_fullSpace _) ?_
  filter_upwards [hev] with q hq
  rw [hq]
  rfl

/-- Some stratified circle with oriented arcs is no defect sphere: it is oriented against the
boundary of the disc. -/
theorem exists_reversed_not_mem :
    ∃ S : Stratification fullSpace 1 (UnitSphere 1),
      S.IsFrontierFinite univ ∧ S.IsTopOriented ∧ S ∉ defectSphereSet 0 :=
  ⟨Circle.strat.rev, circle_isFrontierFinite,
    Stratification.isTopOriented_of_forall fun x => (circle_isTopOriented.topOrientedAt x).rev,
    fun h => circle_rev_not_sphereOriented h.2.1⟩

/-- A cone over an oriented sphere whose strata are all oriented against it is no model: its top
stratum disagrees with Euclidean space. -/
theorem rev_cone_not_topOriented {m : ℕ} {S : Stratification fullSpace (m + 1) (UnitSphere (m + 1))}
    (hS : S.IsSphereOriented) (h : S.IsTopOriented) {p : UnitSphere (m + 1)}
    (hp : p ∈ S.stratum (m + 1)) (hopen : IsOpen (S.stratum (m + 1))) (ε : ℤˣ) :
    ¬ (S.rev.cone ε).IsTopOriented := by
  intro hr
  have hc := IsTopOriented.cone hS h ε
  let ψ := coneStratumHomeomorph S.skeleton (m + 1)
  let y : (S.cone ε).stratum (m + 2) := ψ.symm (⟨p, hp⟩, ⟨0, trivial⟩)
  have hy : ψ y = (⟨p, hp⟩, ⟨0, trivial⟩) := ψ.apply_symm_apply _
  obtain ⟨c, hc₀, hxc⟩ := (S.strataAtlas (m + 1)).exists_mem_source ⟨p, hp⟩
  have hc₁ : _ ∈ (S.rev.strataAtlas (m + 1)).charts :=
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid hc₀
  have hE : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ c) ∈
      ((S.cone ε).strataAtlas (m + 2)).charts := by
    show _ ∈ (((S.strataAtlas (m + 1)).prod univ (G' := smoothGroupoid (lastIn (m + 1) (univ : Set ℝ)))
      fun _ => liftPartial_mem_smoothGroupoid univ).comap ψ ψ.isLocalHomeomorph).charts
    unfold MaximalAtlas.comap
    exact MaximalAtlas.subset_generate _ _ ⟨_,
      MaximalAtlas.prodChart_mem_prod (S.strataAtlas (m + 1)) _ hc₀, fun q hq => hq.2, fun q _ => rfl⟩
  have hE' : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ
      (c.trans (mulSign (-1)).toOpenPartialHomeomorph)) ∈
      ((S.rev.cone ε).strataAtlas (m + 2)).charts := by
    show _ ∈ (((S.rev.strataAtlas (m + 1)).prod univ (G' := smoothGroupoid (lastIn (m + 1) (univ : Set ℝ)))
      fun _ => liftPartial_mem_smoothGroupoid univ).comap ψ ψ.isLocalHomeomorph).charts
    unfold MaximalAtlas.comap
    exact MaximalAtlas.subset_generate _ _ ⟨_,
      MaximalAtlas.prodChart_mem_prod (S.rev.strataAtlas (m + 1)) _ hc₁, fun q hq => hq.2, fun q _ => rfl⟩
  have hy1 : (ψ y).1 ∈ c.source := by rw [hy]; exact hxc
  obtain ⟨d, hd, hdx, hde⟩ := hc _ hE y
    ⟨trivial, ⟨hy1, trivial⟩, trivial⟩
  obtain ⟨d', hd', hdx', hde'⟩ := hr _ hE' y
    ⟨trivial, ⟨⟨hy1, trivial⟩, trivial⟩, trivial⟩
  refine MaximalAtlas.not_opposite _ hd hd' hdx hdx' (mem_interior_fullSpace _) ?_
  have hy_open : IsOpen ((S.cone ε).stratum (m + 2)) := by
    obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.1 hopen
    have he : (S.cone ε).stratum (m + 2) =
        {y : Euc (m + 2) | y ≠ 0} ∩ (fun y => ‖y‖⁻¹ • y) ⁻¹' V := by
      ext y
      refine mem_stratumOf_coneSkeleton.trans
        ⟨fun ⟨hy, h⟩ => ⟨hy, (Set.ext_iff.1 hVS (direction y hy)).2 h⟩,
          fun ⟨hy, h⟩ => ⟨hy, (Set.ext_iff.1 hVS (direction y hy)).1 h⟩⟩
    rw [he]
    exact ((continuousOn_id.norm.inv₀ fun y hy => norm_ne_zero_iff.2 hy).smul
      continuousOn_id).isOpen_inter_preimage isOpen_compl_singleton hV
  rw [← hy_open.isOpenEmbedding_subtypeVal.map_nhds_eq y, eventually_map]
  filter_upwards [hde, hde'] with q hq hq'
  rw [hq', hq]
  rfl

/-- The cone over the circle oriented against the boundary of the disc is no local neighbourhood,
though its arc carries the orientation of that circle. -/
theorem exists_reversed_cone_not_mem :
    ∃ S : Stratification fullSpace 1 (UnitSphere 1),
      S.IsFrontierFinite univ ∧ S.IsTopOriented ∧ ∀ ε, S.cone ε ∉ localNeighbourhoods 1 :=
  ⟨Circle.strat.rev, circle_isFrontierFinite,
    Stratification.isTopOriented_of_forall fun x => (circle_isTopOriented.topOrientedAt x).rev,
    fun ε h => rev_cone_not_topOriented Circle.isIsoAt_radial circle_isTopOriented
      (Circle.stratumOf_plainSkeleton_one.ge trivial : Circle.point 0 ∈ Circle.strat.stratum 1)
      isOpen_circle_stratum ε (isTopOriented_of_mem_localNeighbourhoods h)⟩

/-- The cone over the boundary of the disc with its arc oriented against it is no local
neighbourhood. -/
theorem exists_flipped_cone_not_mem :
    ∃ S : Stratification fullSpace 1 (UnitSphere 1),
      S.IsFrontierFinite univ ∧ S.IsSphereOriented ∧ ∀ ε, S.cone ε ∉ localNeighbourhoods 1 :=
  ⟨flippedStrat, circle_isFrontierFinite, Circle.isIsoAt_radial,
    fun ε h => rev_cone_not_topOriented Circle.isIsoAt_radial circle_isTopOriented
      (Circle.stratumOf_plainSkeleton_one.ge trivial : Circle.point 0 ∈ Circle.strat.stratum 1)
      isOpen_circle_stratum ε (isTopOriented_of_mem_localNeighbourhoods h)⟩

/-- The circle with its stratum flipped, as a closed stratified manifold. -/
def flippedCircle : Closed.{0} 1 where
  carrier := UnitSphere 1
  strat := flippedStrat
  isFrontierFinite := circle_isFrontierFinite

/-- A stratified circle whose arc is oriented against it is no object. -/
theorem exists_circle_not_object :
    ∃ M : Closed.{0} 1, Nonempty (M.carrier ≃ₜ UnitSphere 1) ∧ ¬ IsDefectObject M :=
  ⟨flippedCircle, ⟨Homeomorph.refl _⟩, fun h => flippedStrat_not_topOriented h.isTopOriented⟩

/-- Charts are asked at the points of the top stratum too: a closed manifold consisting of top
strata alone need not be an object, since such a stratum may be oriented against the manifold. -/
theorem exists_smooth_not_object :
    ∃ M : Closed.{0} 1, M.strat.stratum 1 = univ ∧ ¬ IsDefectObject M :=
  ⟨flippedCircle, Circle.stratumOf_plainSkeleton_one,
    fun h => flippedStrat_not_topOriented h.isTopOriented⟩

/-- The cylinder of the circle is a morphism of defect bordisms of dimension two. -/
theorem exists_circle_morphism :
    ∃ (M : Closed.{0} 1) (f : Bord.Class M M), Nonempty M.carrier ∧ IsDefectMorphism f :=
  ⟨circle, _, ⟨Circle.point 0⟩, cylinder_isDefectMorphism circle circle_isDefectObject⟩

/-- At a point with oriented top stratum every chart of it extends to an oriented chart. -/
theorem exists_extension {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Stratification C n X} {x : X} (h : TopOrientedAt S x) (hx : x ∈ S.stratum n)
    {e : OpenPartialHomeomorph (S.stratum n) (SignedModel (C n))}
    (he : e ∈ (S.strataAtlas n).charts) (hxe : (⟨x, hx⟩ : S.stratum n) ∈ e.source) :
    ∃ d ∈ S.orientation.charts, x ∈ d.source ∧
      ∀ᶠ y : S.stratum n in 𝓝 ⟨x, hx⟩, d y = e y := by
  obtain ⟨c, hc, hxc, d, hd, hdx, hde⟩ := h hx
  refine ⟨d.trans (c.symm.trans e), MaximalAtlas.trans_mem S.orientation hd
    (smoothGroupoid_le_degreeGroupoid ((S.strataAtlas n).compatible c hc e he)), ⟨hdx, ?_, ?_⟩, ?_⟩
  · show d x ∈ c.target
    exact (show d x = c ⟨x, hx⟩ from hde.self_of_nhds) ▸ c.map_source hxc
  · show c.symm (d x) ∈ e.source
    rw [show d x = c ⟨x, hx⟩ from hde.self_of_nhds, c.left_inv hxc]
    exact hxe
  · filter_upwards [hde, c.open_source.mem_nhds hxc] with y hy hy'
    show e (c.symm (d y)) = e y
    rw [hy, c.left_inv hy']

/-- The cylinder of the flipped circle is no defect bordism: at an interior point the bulk is
oriented against the bordism. -/
theorem cylinder_flipped_not_isDefect : ¬ (Bord.cylinder flippedCircle).IsDefect := by
  intro h
  let t : (Ici 0 : Set ℝ) := ⟨1, (zero_le_one : (0 : ℝ) ≤ 1)⟩
  let S := flippedStrat.prodHalf
  let q : UnitSphere 1 × (Ici 0 : Set ℝ) := (Circle.point 0, t)
  have hiso := Cylinder.isOrientedIsoAt_incl flippedCircle.toMfd false q
  have htop : TopOrientedAt S q := TopOrientedAt.of_map hiso (h.topOrientedAt _
    ((mem_interior_iff_of_isOrientedIsoAt hiso).2
      ((mem_interior_prodHalf_iff _ q).2 one_pos)))
  let x : Circle.strat.stratum 1 := ⟨Circle.point 0, Circle.stratumOf_plainSkeleton_one.ge trivial⟩
  obtain ⟨e, he, hx⟩ := (Circle.strat.strataAtlas 1).exists_mem_source x
  obtain ⟨d, hd, hdx, hde⟩ := circle_isTopOriented e he x hx
  have he' : _ ∈ (flippedStrat.strataAtlas 1).charts :=
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid he
  let ψ := prodStratumHomeomorph flippedStrat.skeleton (Ici 0) 1
  let A := (flippedStrat.strataAtlas 1).prod (Ici 0) (G' := smoothGroupoid (lastIn 1 (Ici (0 : ℝ))))
    fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
  have hc : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart (Ici 0)
      (e.trans (mulSign (-1)).toOpenPartialHomeomorph)) ∈ (S.strataAtlas 2).charts := by
    show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
    unfold MaximalAtlas.comap
    exact MaximalAtlas.subset_generate _ _ ⟨_,
      MaximalAtlas.prodChart_mem_prod (flippedStrat.strataAtlas 1) _ he', fun r hr => hr.2,
      fun r _ => rfl⟩
  have hq : q ∈ S.stratum 2 := mem_stratumOf_prodSkeleton.2 x.2
  obtain ⟨d', hd', hdx', hde'⟩ := exists_extension htop hq hc
    ⟨trivial, ⟨⟨hx, trivial⟩, trivial⟩, trivial⟩
  have hP : MaximalAtlas.prodChart (Ici 0) d ∈ S.orientation.charts :=
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 1 (Ici (0 : ℝ))))
      flippedStrat.orientation (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) hd
  have hopen : IsOpen (S.stratum 2) := by
    convert isOpen_univ
    exact eq_univ_of_forall fun r => mem_stratumOf_prodSkeleton.2
      (Circle.stratumOf_plainSkeleton_one.ge trivial)
  refine MaximalAtlas.not_opposite _ hP hd' ⟨⟨hdx, trivial⟩, trivial⟩ hdx' ?_ ?_
  · show _ ∈ _root_.interior (lastIn 1 (Ici (0 : ℝ)))
    rw [interior_lastIn, interior_Ici]
    show (0 : ℝ) < (Fin.snoc ((d (Circle.point 0)).2 : Fin 1 → ℝ) (1 : ℝ) : Fin 2 → ℝ) (Fin.last 1)
    rw [Fin.snoc_last]
    exact one_pos
  · rw [← hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨q, hq⟩, eventually_map]
    filter_upwards [hde', (continuous_fst.comp ψ.continuous).continuousAt.eventually hde]
      with r hr hr'
    rw [hr]
    show (prodModel 1 (Ici 0)) (mulSign (-1) (e (ψ r).1), (ψ r).2) =
      mulSign (-1) ((prodModel 1 (Ici 0)) (d r.1.1, r.1.2))
    rw [show d r.1.1 = e (ψ r).1 from hr']
    rfl

/-- Some cylinder of dimension two is no defect bordism. -/
theorem exists_cylinder_not_isDefect :
    ∃ M : Closed.{0} 1, ¬ (Bord.cylinder M).IsDefect :=
  ⟨flippedCircle, cylinder_flipped_not_isDefect⟩

/-- Interior points are asked to look like local neighbourhoods: some cylinder of dimension two
is neither a bordism of defects nor a morphism of defect bordisms. -/
theorem exists_cylinder_not_morphism :
    ∃ M : Closed.{0} 1, ¬ (Bord.cylinder M).IsDefect ∧
      ¬ IsDefectMorphism (Quot.mk _ (Bord.cylinder M) : Bord.Class M M) :=
  ⟨flippedCircle, cylinder_flipped_not_isDefect,
    fun h => flippedStrat_not_topOriented h.1.isTopOriented⟩

/-- The circle with one point of either sign is a defect sphere, so cones over it are local
neighbourhoods of a ray ending at a point. -/
theorem exists_marked_circle_mem (ε : ℤˣ) :
    ∃ S ∈ defectSphereSet 0, S.stratum 0 = {Circle.point 0} ∧
      ∀ e ∈ (S.strataAtlas 0).charts, ∀ x ∈ e.source, (e x).1 = ε := by
  refine ⟨markedCircle ε, ⟨markedCircle_isFrontierFinite ε, Circle.isIsoAt_radial,
    Stratification.isTopOriented_of_forall fun _ => Stratification.topOrientedAt_of_restrict
      Circle.atlas circle_atlas_subset fun _ => MaximalAtlas.isIsoAt_comap Circle.atlas Subtype.val
        isOpen_markedCircle_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph _⟩,
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩,
    fun e he x hx => ?_⟩
  have : Subsingleton (stratumOf markedCircleSkeleton 0) :=
    ⟨fun x y => Subtype.ext ((mem_singleton_iff.1 x.2.1).trans (mem_singleton_iff.1 y.2.1).symm)⟩
  exact @sign_of_mem_signAtlas ε (stratumOf markedCircleSkeleton 0) _ this e he x hx

/-- Gluing a cylinder does not change the morphism. -/
theorem class_comp_cylinder {n : ℕ} {M N : Closed.{0} n} (W : Bord M N) :
    ∃ f : Bord.Class M N, Quot.mk _ (W.comp (Bord.cylinder N)) = f ∧ Quot.mk _ W = f :=
  ⟨_, Quot.sound (Bord.comp_cylinder W), rfl⟩

theorem arc_ne_point_zero (w : Euc 1) : arc Real.pi 1 w ≠ Circle.point 0 := by
  intro h
  have h1 := Real.neg_pi_div_two_lt_arctan (w 0)
  have h2 := Real.arctan_lt_pi_div_two (w 0)
  have := congrArg (fun u : UnitSphere 1 => (u : Euc 2).ofLp 0) h
  simp [arc, Circle.point] at this
  have h3 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 this
  linarith

theorem arc_eq_point_zero_iff (w : Euc 1) : arc 0 0 w = Circle.point 0 ↔ w = 0 := by
  constructor
  · intro h
    refine arc_injective 0 0 (h.trans ?_)
    show Circle.point 0 = Circle.point (0 + _ * Real.arctan ((0 : Euc 1) 0))
    simp
  · rintro rfl
    simp [arc]

/-- The circle with a signed point is an object: near the point it is a line with that point. -/
theorem markedClosed_isDefectObject (ε : ℤˣ) : IsDefectObject (markedClosed ε) :=
  fun (x : UnitSphere 1) => by
  by_cases hx : x = Circle.point 0
  · have hiso := isOrientedIsoAt_arc 0 0 {0} Subset.rfl ε (markedCircle ε) rfl
      isOpen_markedCircle_stratum rfl
      (fun w j => by
        cases j
        · exact arc_eq_point_zero_iff w
        · exact Iff.rfl)
      (fun z hz => by
        let φ : (pointedLine {0} Subset.rfl ε).stratum 0 → (markedCircle ε).stratum 0 := fun w =>
          ⟨arc 0 0 w, (arc_eq_point_zero_iff w).2 w.2.1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        refine ⟨φ, fun _ => rfl, ?_⟩
        have hT : Subsingleton ((pointedLine {0} Subset.rfl ε).stratum 0) :=
          ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans
            (mem_singleton_iff.1 v.2.1).symm)⟩
        have hS : Subsingleton ((markedCircle ε).stratum 0) :=
          ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans
            (mem_singleton_iff.1 v.2.1).symm)⟩
        obtain ⟨e, he, hze⟩ := ((pointedLine {0} Subset.rfl ε).strataAtlas 0).exists_mem_source
          ⟨z, hz⟩
        obtain ⟨e', he', hze'⟩ := ((markedCircle ε).strataAtlas 0).exists_mem_source (φ ⟨z, hz⟩)
        refine ⟨e, he, e', he', hze, fun w _ => Subsingleton.elim (φ ⟨z, hz⟩) (φ w) ▸ hze',
          fun w hw => Prod.ext ?_ (Subtype.ext (funext fun i => i.elim0))⟩
        rw [Subsingleton.elim w ⟨z, hz⟩] at hw ⊢
        exact (@sign_of_mem_signAtlas ε (stratumOf markedCircleSkeleton 0) _ hS e' he' _ hze').trans
          (sign_pointedLine ε e he _ hw).symm)
    subst hx
    exact ⟨_, (Int.units_eq_one_or ε).elim (fun h => Or.inr (Or.inl (h ▸ rfl)))
        (fun h => Or.inr (Or.inr (h ▸ rfl))), arc 0 0,
      Stratification.isOpenEmbedding_of_isOrientedIsoAt (arc_injective 0 0) hiso,
      ⟨0, (arc_eq_point_zero_iff 0).2 rfl⟩, hiso⟩
  · have hiso := isOrientedIsoAt_arc Real.pi 1 ∅ (empty_subset _) 1 (markedCircle ε) rfl
      isOpen_markedCircle_stratum rfl
      (fun w j => by
        cases j
        · exact iff_of_false (arc_ne_point_zero w) id
        · exact Iff.rfl)
      (fun _ h => absurd h.1 id)
    obtain ⟨θ, ⟨h1, h2⟩, rfl⟩ := image_point_Ioo.ge hx
    refine ⟨_, Or.inl rfl, arc Real.pi 1,
      Stratification.isOpenEmbedding_of_isOrientedIsoAt (arc_injective Real.pi 1) hiso,
      ⟨WithLp.toLp 2 fun _ => Real.tan ((θ - Real.pi) / 2), ?_⟩, hiso⟩
    show Circle.point (Real.pi + _ * Real.arctan (Real.tan ((θ - Real.pi) / 2))) = _
    rw [Real.arctan_tan (by linarith) (by linarith)]
    norm_num
    congr 1
    ring

/-- The circle with a signed point is a morphism of defect bordisms from nothing to nothing. -/
theorem exists_marked_circle_morphism (ε : ℤˣ) :
    ∃ W : Bord (Closed.empty.{0} 0) (Closed.empty.{0} 0), (W.strat.stratum 0).Nonempty ∧
      (∀ e ∈ (W.strat.strataAtlas 0).charts, ∀ x ∈ e.source, (e x).1 = ε) ∧
        IsDefectMorphism (Quot.mk _ W : Bord.Class (Closed.empty.{0} 0) (Closed.empty.{0} 0)) := by
  refine ⟨closedBord (markedClosed ε),
    ⟨Circle.point 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun e he x hx => ?_,
    isDefectObject_empty 0, isDefectObject_empty 0, _, rfl,
    Stratification.isTopOriented_of_forall fun x =>
      ((markedClosed_isDefectObject ε).isTopOriented.topOrientedAt x).toHalf⟩
  obtain ⟨c, hc, hxc⟩ := ((markedCircle ε).strataAtlas 0).exists_mem_source x
  have hc' : _ ∈ ((markedCircle ε).toHalf.strataAtlas 0).charts :=
    MaximalAtlas.trans_mem_push _ _ (interiorChange_source 0) (toHalf_mem_smoothGroupoid 0) hc
  have hS : Subsingleton (stratumOf markedCircleSkeleton 0) :=
    ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans (mem_singleton_iff.1 v.2.1).symm)⟩
  exact (sign_eq_of_mem _ he hc' hx ⟨hxc, trivial⟩).trans
    (@sign_of_mem_signAtlas ε (stratumOf markedCircleSkeleton 0) _ hS c hc x hxc)

/-- The cone over a marked circle has one ray, whose orientation is the sign of the point followed
by the outward direction, and its top stratum is oriented by the plane. -/
theorem exists_model_ray (ε : ℤˣ) :
    ∃ T ∈ localNeighbourhoods 1,
      (∀ y, y ∈ T.stratum 1 ↔ ∃ h : y ≠ 0, direction y h = Circle.point 0) ∧
      T.IsTopOriented ∧ ∀ x : T.stratum 1, ∃ e ∈ (T.strataAtlas 1).charts,
        x ∈ e.source ∧ (e x).1 = ε ∧
          ∀ᶠ y in 𝓝 x, ((e y).2 : Fin 1 → ℝ) 0 = Real.log ‖(y : Euc 2)‖ := by
  have hS : markedCircle ε ∈ defectSphereSet 0 :=
    ⟨markedCircle_isFrontierFinite ε, Circle.isIsoAt_radial,
      (markedClosed_isDefectObject ε).isTopOriented⟩
  refine ⟨(markedCircle ε).cone 1, cone_mem hS 1, fun y => ?_,
    isTopOriented_of_mem_localNeighbourhoods (cone_mem hS 1), fun x => ?_⟩
  · rw [mem_stratum_cone _ 1 0 y]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.1⟩, fun ⟨h, h'⟩ => ⟨h, h', fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  · let ψ := coneStratumHomeomorph (markedCircle ε).skeleton 0
    let A := ((markedCircle ε).strataAtlas 0).prod univ
      (G' := smoothGroupoid (lastIn 0 (univ : Set ℝ)))
      fun _ => liftPartial_mem_smoothGroupoid univ
    obtain ⟨c, hc, hxc⟩ := ((markedCircle ε).strataAtlas 0).exists_mem_source (ψ x).1
    refine ⟨ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ c), ?_,
      ⟨trivial, ⟨hxc, trivial⟩, trivial⟩, ?_, Eventually.of_forall fun y => ?_⟩
    · show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
      unfold MaximalAtlas.comap
      exact MaximalAtlas.subset_generate _ _ ⟨_,
        MaximalAtlas.prodChart_mem_prod ((markedCircle ε).strataAtlas 0) _ hc,
          fun q hq => hq.2, fun q _ => rfl⟩
    · have hsub : Subsingleton (stratumOf markedCircleSkeleton 0) :=
        ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans (mem_singleton_iff.1 v.2.1).symm)⟩
      exact @sign_of_mem_signAtlas ε (stratumOf markedCircleSkeleton 0) _ hsub c hc _ hxc
    · show (Fin.snoc ((c (ψ y).1).2 : Fin 0 → ℝ) (Real.log ‖(y : Euc 2)‖) : Fin 1 → ℝ)
        (Fin.last 0) = _
      rw [Fin.snoc_last]

/-- Classes remember both collars: bordisms isomorphic by a map that fixes the incoming collar
may give different morphisms. -/
theorem exists_same_inCollar_ne_class :
    ∃ (M N : Closed.{0} 0) (W W' : Bord M N) (h : W.carrier ≃ₜ W'.carrier),
      (∀ x, W.strat.IsIsoAt W'.strat h x) ∧ (∀ p, h (W.inCollar.toFun p) = W'.inCollar.toFun p) ∧
        (Quot.mk _ W : Bord.Class M N) ≠ Quot.mk _ W' :=
  ⟨twoPoints, twoPoints, Bord.cylinder twoPoints, twistedCylinder, Homeomorph.refl _,
    fun x => Stratification.isIsoAt_id _ x, fun _ => rfl, class_cylinder_ne_twisted⟩

/-- Bordisms give one morphism exactly when an isomorphism fixes both collar germs. -/
theorem class_mk_eq_iff {n : ℕ} {M N : Closed.{0} n} (W W' : Bord M N) :
    (Quot.mk _ W : Bord.Class M N) = Quot.mk _ W' ↔
      ∃ h : W.carrier ≃ₜ W'.carrier, (∀ x, W.strat.IsIsoAt W'.strat h x) ∧ ∃ δ : ℝ, 0 < δ ∧
        (∀ p : M.carrier × (Ici 0 : Set ℝ),
          (p.2 : ℝ) < δ → h (W.inCollar.toFun p) = W'.inCollar.toFun p) ∧
        ∀ p : N.carrier × (Ici 0 : Set ℝ),
          (p.2 : ℝ) < δ → h (W.outCollar.toFun p) = W'.outCollar.toFun p :=
  ⟨fun h => (Bord.equiv_equivalence).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- Gluing does not depend on the representatives: it is an operation on morphisms. -/
theorem class_comp_congr {n : ℕ} {M N P : Closed.{0} n} {W W' : Bord M N} {V V' : Bord N P}
    (hW : (Quot.mk _ W : Bord.Class M N) = Quot.mk _ W')
    (hV : (Quot.mk _ V : Bord.Class N P) = Quot.mk _ V') :
    (Quot.mk _ (W.comp V) : Bord.Class M P) = Quot.mk _ (W'.comp V') :=
  Quot.sound (Bord.comp_congr ((class_mk_eq_iff W W').1 hW) ((class_mk_eq_iff V V').1 hV))

/-- The class of the cylinder is a unit on either side for gluing of morphisms. -/
theorem class_cylinder_units {n : ℕ} {M N : Closed.{0} n} (W : Bord M N) :
    (Quot.mk _ ((Bord.cylinder M).comp W) : Bord.Class M N) = Quot.mk _ W ∧
      (Quot.mk _ (W.comp (Bord.cylinder N)) : Bord.Class M N) = Quot.mk _ W :=
  ⟨Quot.sound (Bord.cylinder_comp W), Quot.sound (Bord.comp_cylinder W)⟩

/-- Gluing of morphisms is associative. -/
theorem class_comp_assoc {n : ℕ} {M N P Q : Closed.{0} n} (U : Bord M N) (V : Bord N P)
    (W : Bord P Q) :
    (Quot.mk _ ((U.comp V).comp W) : Bord.Class M Q) = Quot.mk _ (U.comp (V.comp W)) :=
  Quot.sound (Bord.comp_assoc U V W)

/-- There are different morphisms with the same ends. -/
theorem exists_ne_class : ∃ (M : Closed.{0} 0) (f g : Bord.Class M M), f ≠ g :=
  ⟨twoPoints, _, _, class_cylinder_ne_twisted⟩

end Examples

open Stratification

section TwoArcs

/-- The filtration of the circle by its two points on the first axis. -/
def twoArcSkeleton : ℕ → Set (UnitSphere 1)
  | 0 => {p | (p : Euc 2) 1 = 0}
  | _ + 1 => univ

theorem stratumOf_twoArc_zero : stratumOf twoArcSkeleton 0 = {p : UnitSphere 1 | (p : Euc 2) 1 = 0} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩

theorem mem_twoArc_one {p : UnitSphere 1} :
    p ∈ stratumOf twoArcSkeleton 1 ↔ (p : Euc 2) 1 ≠ 0 :=
  ⟨fun h h0 => h.2 0 one_pos h0,
    fun h => ⟨trivial, fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact h⟩⟩

theorem sq_add_sq_sphere (p : UnitSphere 1) : (p : Euc 2) 0 ^ 2 + (p : Euc 2) 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (p : Euc 2)
  rw [norm_eq_of_mem_sphere p] at h
  simp [Fin.sum_univ_two] at h
  linarith

theorem finite_twoArc_zero : ({p : UnitSphere 1 | (p : Euc 2) 1 = 0}).Finite := by
  refine ((finite_singleton (Circle.point Real.pi)).insert (Circle.point 0)).subset fun p hp => ?_
  have h := sq_add_sq_sphere p
  have hp1 : (p : Euc 2) 1 = 0 := hp
  rw [hp1] at h
  have h1 : ((p : Euc 2) 0 - 1) * ((p : Euc 2) 0 + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h0 | h0
  · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i <;> simp [Circle.point, hp1, sub_eq_zero.1 h0]
  · refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i <;> simp [Circle.point, hp1, eq_neg_of_add_eq_zero_left h0]

/-- The first coordinate, moved up on the upper arc and down on the lower one. -/
def arcsCoord (p : stratumOf twoArcSkeleton 1) : fullSpace 1 :=
  ⟨fun _ => (p.1 : Euc 2) 0 + 2 * ((p.1 : Euc 2) 1 / |(p.1 : Euc 2) 1|), trivial⟩

theorem isOpenEmbedding_arcsCoord : IsOpenEmbedding arcsCoord := by
  let U : Set (fullSpace 1) := {t | 1 < |t.1 0| ∧ |t.1 0| < 3}
  have hc : Continuous fun t : fullSpace 1 => t.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hc.abs).inter (isOpen_lt hc.abs continuous_const)
  have hmem : ∀ p, arcsCoord p ∈ U := fun p => by
    have h := sq_add_sq_sphere p.1
    have h1 := mem_twoArc_one.1 p.2
    have hlt : |(p.1 : Euc 2) 0| < 1 := by
      have : 0 < (p.1 : Euc 2) 1 ^ 2 := by positivity
      exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
    obtain ⟨ha, hb⟩ := abs_lt.1 hlt
    rcases lt_or_gt_of_ne h1 with hn | hn
    · show 1 < |_ + _| ∧ |_ + _| < 3
      rw [abs_of_neg hn, div_neg, div_self h1]
      constructor <;> rw [abs_of_neg (by linarith)] <;> linarith
    · show 1 < |_ + _| ∧ |_ + _| < 3
      rw [abs_of_pos hn, div_self h1]
      constructor <;> rw [abs_of_pos (by linarith)] <;> linarith
  let a : U → ℝ := fun t => t.1.1 0 / |t.1.1 0|
  let u : U → ℝ := fun t => t.1.1 0 - 2 * a t
  have ha : ∀ t : U, (a t = 1 ∨ a t = -1) ∧ |u t| < 1 := fun t => by
    obtain ⟨h1, h2⟩ := t.2
    rcases lt_trichotomy (t.1.1 0) 0 with hn | hn | hn
    · rw [abs_of_neg hn] at h1 h2
      have : a t = -1 := by simp only [a]; rw [abs_of_neg hn, div_neg, div_self hn.ne]
      refine ⟨Or.inr this, abs_lt.2 ?_⟩
      simp only [u, this]
      constructor <;> linarith
    · rw [hn, abs_zero] at h1
      linarith
    · rw [abs_of_pos hn] at h1 h2
      have : a t = 1 := by simp only [a]; rw [abs_of_pos hn, div_self hn.ne']
      refine ⟨Or.inl this, abs_lt.2 ?_⟩
      simp only [u, this]
      constructor <;> linarith
  have hs : ∀ t : U, 0 < 1 - u t ^ 2 := fun t => by
    have := (sq_lt_one_iff_abs_lt_one _).2 (ha t).2
    linarith
  let v : U → ℝ := fun t => a t * Real.sqrt (1 - u t ^ 2)
  have hv : ∀ t : U, v t ≠ 0 ∧ u t ^ 2 + v t ^ 2 = 1 ∧ v t / |v t| = a t := fun t => by
    have hr := Real.sqrt_pos.2 (hs t)
    rcases (ha t).1 with h | h <;> simp only [v, h] <;>
      refine ⟨by simpa using hr.ne', ?_, ?_⟩
    · rw [one_mul, Real.sq_sqrt (hs t).le]; ring
    · rw [one_mul, abs_of_pos hr, div_self hr.ne']
    · rw [neg_one_mul, neg_sq, Real.sq_sqrt (hs t).le]; ring
    · rw [neg_one_mul, abs_neg, abs_of_pos hr, neg_div, div_self hr.ne']
  let inv : U → UnitSphere 1 := fun t => ⟨WithLp.toLp 2 ![u t, v t], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, (hv t).2.1]⟩
  have hca : Continuous a := (hc.comp continuous_subtype_val).div
    (hc.comp continuous_subtype_val).abs fun t h => by
      have := t.2.1
      rw [show |t.1.1 0| = 0 from h] at this
      linarith
  let H : stratumOf twoArcSkeleton 1 ≃ₜ U :=
    { toFun := fun p => ⟨arcsCoord p, hmem p⟩
      invFun := fun t => ⟨inv t, mem_twoArc_one.2 (hv t).1⟩
      left_inv := fun p => by
        set t : U := ⟨arcsCoord p, hmem p⟩
        have h1 := mem_twoArc_one.1 p.2
        have hat : a t = (p.1 : Euc 2) 1 / |(p.1 : Euc 2) 1| := by
          have hlt : |(p.1 : Euc 2) 0| < 1 := by
            have : 0 < (p.1 : Euc 2) 1 ^ 2 := by positivity
            exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_add_sq_sphere p.1])
          obtain ⟨ha, hb⟩ := abs_lt.1 hlt
          simp only [a, t, arcsCoord]
          rcases lt_or_gt_of_ne h1 with hn | hn
          · rw [abs_of_neg hn, div_neg, div_self h1, abs_of_neg (by linarith), div_neg,
              div_self (by linarith)]
          · rw [abs_of_pos hn, div_self h1, abs_of_pos (by linarith), div_self (by linarith)]
        have hut : u t = (p.1 : Euc 2) 0 := by
          simp only [u, hat]
          simp [t, arcsCoord]
        refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
        fin_cases i
        · exact hut
        · show v t = (p.1 : Euc 2) 1
          simp only [v, hut, hat]
          rw [show 1 - (p.1 : Euc 2) 0 ^ 2 = (p.1 : Euc 2) 1 ^ 2 by
            linarith [sq_add_sq_sphere p.1], Real.sqrt_sq_eq_abs,
            div_mul_cancel₀ _ (abs_ne_zero.2 h1)]
      right_inv := fun t => by
        refine Subtype.ext (Subtype.ext (funext fun i => ?_))
        rw [Subsingleton.elim i 0]
        show u t + 2 * (v t / |v t|) = t.1.1 0
        rw [(hv t).2.2]
        simp [u]
      continuous_toFun := by
        have h0 : ∀ i, Continuous fun p : stratumOf twoArcSkeleton 1 => (p.1 : Euc 2) i := fun i =>
          (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_subtype_val.comp continuous_subtype_val))
        exact ((continuous_pi fun _ => (h0 0).add (continuous_const.mul ((h0 1).div (h0 1).abs
          fun p h => mem_twoArc_one.1 p.2 (abs_eq_zero.1 h)))).subtype_mk _).subtype_mk _
      continuous_invFun := by
        have hcu : Continuous u :=
          (hc.comp continuous_subtype_val).sub (continuous_const.mul hca)
        exact (((PiLp.continuous_toLp 2 _).comp (continuous_vec2 hcu
          (hca.mul (continuous_const.sub (hcu.pow 2)).sqrt))).subtype_mk _).subtype_mk _ }
  exact hU.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

/-- The atlases of the two points and the two arcs, both arcs directed along the first axis. -/
def twoArcAtlas : ∀ j, MaximalAtlas (smoothGroupoid (fullSpace j)) (stratumOf twoArcSkeleton j)
  | 0 =>
    haveI : Finite (stratumOf twoArcSkeleton 0) :=
      (stratumOf_twoArc_zero.symm ▸ finite_twoArc_zero).to_subtype
    discreteAtlas _ _
  | 1 => coordAtlas _ arcsCoord isOpenEmbedding_arcsCoord 1
  | _ + 2 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 1 (by omega)))
      fun _ h => absurd h id

/-- The circle with two points and two arcs of opposite orientations. -/
def twoArcs : Stratification fullSpace 1 (UnitSphere 1) where
  skeleton := twoArcSkeleton
  monotone := monotone_nat_of_le_succ fun _ => subset_univ _
  skeleton_top := rfl
  orientation := Circle.orientation
  strataAtlas := twoArcAtlas
  isModel := Or.inl rfl

theorem isPreconnected_arcsUpper : IsPreconnected {p : UnitSphere 1 | 0 < (p : Euc 2) 1} := by
  have h : {p : UnitSphere 1 | 0 < (p : Euc 2) 1} = Circle.point '' Ioo (-Real.pi) 0 := by
    ext p
    refine ⟨fun (hp : 0 < (p : Euc 2) 1) => ?_, ?_⟩
    · set w := (Circle.rot 0 (p : Euc 2).ofLp).arg
      have hw : Circle.point (0 - w) = p := Circle.eq_point 0 p
      have hs : 0 < -Real.sin (0 - w) := by
        have := congrArg (fun u : UnitSphere 1 => (u : Euc 2).ofLp 1) hw
        simp [Circle.point] at this ⊢
        linarith
      refine ⟨0 - w, ⟨?_, ?_⟩, hw⟩
      · rcases (Complex.arg_le_pi (Circle.rot 0 (p : Euc 2).ofLp)).lt_or_eq with h | h
        · linarith
        · simp [w, h] at hs
      · by_contra hle
        have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hle)
          (by linarith [Complex.neg_pi_lt_arg (Circle.rot 0 (p : Euc 2).ofLp)])
        linarith
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      simpa [Circle.point] using Real.sin_neg_of_neg_of_neg_pi_lt h2 h1
  rw [h]
  exact isPreconnected_Ioo.image _ Circle.continuous_point.continuousOn

theorem isPreconnected_arcsLower : IsPreconnected {p : UnitSphere 1 | (p : Euc 2) 1 < 0} := by
  let σ : UnitSphere 1 → UnitSphere 1 := fun p => ⟨-(p : Euc 2), by simp⟩
  have hσ : Continuous σ := continuous_subtype_val.neg.subtype_mk _
  have h : {p : UnitSphere 1 | (p : Euc 2) 1 < 0} = σ '' {p | 0 < (p : Euc 2) 1} := by
    ext p
    refine ⟨fun (hp : (p : Euc 2) 1 < 0) => ⟨σ p, by simpa [σ] using hp,
      Subtype.ext (neg_neg _)⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    simpa [σ] using hq
  rw [h]
  exact isPreconnected_arcsUpper.image _ hσ.continuousOn

theorem twoArcs_isFrontierFinite : twoArcs.IsFrontierFinite univ := by
  let P := {p : UnitSphere 1 | (p : Euc 2) 1 = 0}
  let A₁ := {p : UnitSphere 1 | 0 < (p : Euc 2) 1}
  let A₂ := {p : UnitSphere 1 | (p : Euc 2) 1 < 0}
  have hc : Continuous fun p : UnitSphere 1 => (p : Euc 2) 1 :=
    (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have hcases : ∀ T ∈ twoArcs.strataIn univ, (∃ p ∈ P, T = {p}) ∨ T = A₁ ∨ T = A₂ := by
    rintro T ⟨j, x, ⟨hx, -⟩, rfl⟩
    match j, hx with
    | 0, hx =>
      refine Or.inl ⟨x, stratumOf_twoArc_zero.le hx, Subset.antisymm (fun y hy => ?_)
        (singleton_subset_iff.2 (mem_connectedComponentIn
          (F := twoArcs.stratum 0 ∩ univ) ⟨hx, trivial⟩))⟩
      refine mem_singleton_iff.2 (by_contra fun hne => ?_)
      exact (isPreconnected_connectedComponentIn.infinite_of_nontrivial
        ⟨y, hy, x, mem_connectedComponentIn (F := twoArcs.stratum 0 ∩ univ) ⟨hx, trivial⟩, hne⟩)
        (finite_twoArc_zero.subset fun z hz =>
          stratumOf_twoArc_zero.le (connectedComponentIn_subset _ _ hz).1)
    | 1, hx =>
      have hsub : connectedComponentIn (twoArcs.stratum 1 ∩ univ) x ⊆ A₁ ∪ A₂ := fun y hy =>
        (lt_or_gt_of_ne (mem_twoArc_one.1 (connectedComponentIn_subset _ _ hy).1)).symm
      have hd : Disjoint A₁ A₂ :=
        disjoint_left.2 fun z (hz : 0 < (z : Euc 2) 1) (hz' : (z : Euc 2) 1 < 0) => lt_asymm hz hz'
      have hxA := mem_connectedComponentIn (F := twoArcs.stratum 1 ∩ univ) ⟨hx, trivial⟩
      rcases hsub hxA with h | h
      · refine Or.inr (Or.inl (Subset.antisymm (isPreconnected_connectedComponentIn
          |>.subset_left_of_subset_union (isOpen_lt continuous_const hc)
            (isOpen_lt hc continuous_const) hd hsub ⟨x, hxA, h⟩) ?_))
        exact isPreconnected_arcsUpper.subset_connectedComponentIn h
          fun y hy => ⟨mem_twoArc_one.2 (ne_of_gt hy), trivial⟩
      · refine Or.inr (Or.inr (Subset.antisymm (isPreconnected_connectedComponentIn
          |>.subset_right_of_subset_union (isOpen_lt continuous_const hc)
            (isOpen_lt hc continuous_const) hd hsub ⟨x, hxA, h⟩) ?_))
        exact isPreconnected_arcsLower.subset_connectedComponentIn h
          fun y hy => ⟨mem_twoArc_one.2 (ne_of_lt hy), trivial⟩
    | j + 2, hx => exact absurd trivial (hx.2 1 (by omega))
  refine ⟨fun A hA B hB ⟨z, hz, hz'⟩ => ?_, ?_⟩
  · have hA1 : closure A₁ ⊆ {p | 0 ≤ (p : Euc 2) 1} :=
      closure_minimal (fun p (hp : 0 < (p : Euc 2) 1) => hp.le) (isClosed_le continuous_const hc)
    have hA2 : closure A₂ ⊆ {p | (p : Euc 2) 1 ≤ 0} :=
      closure_minimal (fun p (hp : (p : Euc 2) 1 < 0) => hp.le) (isClosed_le hc continuous_const)
    rcases hcases A hA with ⟨p, hp, rfl⟩ | rfl | rfl
    · exact singleton_subset_iff.2 (mem_singleton_iff.1 hz ▸ hz')
    · rcases hcases B hB with ⟨q, hq, rfl⟩ | rfl | rfl
      · rw [closure_singleton] at hz'
        exact absurd (mem_singleton_iff.1 hz' ▸ hq : (z : Euc 2) 1 = 0) (ne_of_gt hz)
      · exact subset_closure
      · exact absurd (show (z : Euc 2) 1 ≤ 0 from hA2 hz') (not_le.2 hz)
    · rcases hcases B hB with ⟨q, hq, rfl⟩ | rfl | rfl
      · rw [closure_singleton] at hz'
        exact absurd (mem_singleton_iff.1 hz' ▸ hq : (z : Euc 2) 1 = 0) (ne_of_lt hz)
      · exact absurd (show 0 ≤ (z : Euc 2) 1 from hA1 hz') (not_le.2 hz)
      · exact subset_closure
  · refine (((finite_twoArc_zero.image fun p => ({p} : Set (UnitSphere 1))).union
      ((finite_singleton A₂).insert A₁))).subset fun T hT => ?_
    rcases hcases T hT with ⟨p, hp, rfl⟩ | rfl | rfl
    exacts [Or.inl ⟨p, hp, rfl⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- The two arcs as a bordism from nothing to nothing. -/
def twoArcsBord : Bord (Closed.empty.{0} 0) (Closed.empty.{0} 0) :=
  closedBord { carrier := UnitSphere 1, strat := twoArcs, isFrontierFinite := twoArcs_isFrontierFinite }

theorem det_mul_symm (A : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ)) :
    (A : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ).det * (A.symm fun _ => (1 : ℝ)) 0 = 1 := by
  have hdet : ∀ L : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ, L.det = L (fun _ => 1) 0 := fun L => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_one,
      LinearMap.toMatrix'_apply]
    exact congrArg (fun v => L v 0)
      (funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same])
  rw [show (A.symm fun _ => (1 : ℝ)) 0 = (A.symm : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ).det from
    (hdet (A.symm : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ)).symm, ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
  convert LinearMap.det_id (A := ℝ) (M := Fin 1 → ℝ) using 2
  exact LinearMap.ext fun v => A.apply_symm_apply v

/-- In dimension one a map of local degree `σ` changes in the direction `σ`. -/
theorem eventually_sign_mul {σ : ℤˣ} {g : (Fin 1 → ℝ) → Fin 1 → ℝ} {z : Fin 1 → ℝ}
    (h : HasLocalDegree σ g z) :
    ∀ᶠ y in 𝓝 (z 0), y ≠ z 0 → 0 < sign σ * ((g fun _ => y) 0 - g z 0) * (y - z 0) := by
  obtain ⟨A, hA, hop⟩ := h
  set k := (A.symm fun _ => (1 : ℝ)) 0
  have hlin : ∀ v : Fin 1 → ℝ, A.symm v 0 = k * v 0 := fun v => by
    have hv : v = v 0 • fun _ => (1 : ℝ) := funext fun i => by simp [Subsingleton.elim i 0]
    conv_lhs => rw [hv, map_smul]
    simp [k, mul_comm]
  let L := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  obtain ⟨ε, hε, -, hmono⟩ := isOrientationPreservingAt_real_iff.1 (hop.conj L)
  have hz : (fun _ => z 0) = z := funext fun i => by rw [Subsingleton.elim i 0]
  filter_upwards [Metric.ball_mem_nhds (z 0) hε] with y hy hne
  have h1 := hmono y ⟨hy, hne⟩
  have h2 : ∀ w : ℝ, (L ∘ (A.symm ∘ g) ∘ L.symm) w = k * (g fun _ => w) 0 := fun w => hlin _
  change 0 < ((L ∘ (A.symm ∘ g) ∘ L.symm) y - (L ∘ (A.symm ∘ g) ∘ L.symm) (z 0)) * (y - z 0) at h1
  rw [h2, h2, hz] at h1
  have hdet := det_mul_symm A
  change _ * k = 1 at hdet
  nlinarith [mul_pos hA h1]

/-- The coordinate of the two arcs in the half space, as a function of the angle. -/
def arcsHeight (θ : ℝ) : ℝ := Real.exp (Real.cos θ + 2 * (-Real.sin θ / |Real.sin θ|))

/-- A class of bordisms between two objects need not be a morphism: the circle with two points
and two arcs of opposite orientations is none, with either orientation of the circle. -/
theorem exists_class_not_morphism :
    ∃ (M N : Closed.{0} 0) (f : Bord.Class M N),
      IsDefectObject M ∧ IsDefectObject N ∧ ¬ IsDefectMorphism f := by
  refine ⟨_, _, Quot.mk _ twoArcsBord, isDefectObject_empty 0, isDefectObject_empty 0, ?_⟩
  rintro ⟨-, -, W, hW, htop⟩
  change W.strat.IsTopOriented at htop
  obtain ⟨h, hiso, -⟩ := Bord.equiv_equivalence.symm
    ((Bord.equiv_equivalence).eqvGen_iff.1 (Quot.eqvGen_exact hW))
  let γ : ℝ → W.carrier := fun θ => h (Circle.point θ)
  have hint : ∀ x, x ∈ W.strat.interior := fun x => by
    by_contra hx
    rcases W.boundary_eq.le hx with ⟨y, -⟩ | ⟨y, -⟩ <;> exact y.elim
  obtain ⟨d, hd, hd0⟩ := W.strat.orientation.exists_mem_source (γ 0)
  set s := (d (γ 0)).1
  have hγ : Continuous γ := h.continuous.comp Circle.continuous_point
  have hcont : ContinuousAt (fun θ => d (γ θ)) 0 := (d.continuousAt hd0).comp hγ.continuousAt
  have hsrc : ∀ᶠ θ in 𝓝 0, γ θ ∈ d.source :=
    hγ.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd0)
  have hsgn : ∀ᶠ θ in 𝓝 0, (d (γ θ)).1 = s :=
    (continuous_fst.continuousAt.comp hcont).preimage_mem_nhds
      ((isOpen_discrete {s}).mem_nhds rfl)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hsrc.and hsgn)
  let r := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hI : ∀ θ ∈ Ioo (-r) r, γ θ ∈ d.source ∧ (d (γ θ)).1 = s := fun θ hθ =>
    hball (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.2 hθ).trans_le (min_le_left _ _))
  let u : ℝ → ℝ := fun θ => ((d (γ θ)).2 : Fin 1 → ℝ) 0
  have hu : ContinuousOn u (Ioo (-r) r) := fun θ hθ => ContinuousAt.continuousWithinAt
    (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.comp
      ((d.continuousAt (hI θ hθ).1).comp hγ.continuousAt))
  have hinj : InjOn u (Ioo (-r) r) := fun a ha b hb hab => by
    have h1 : d (γ a) = d (γ b) := Prod.ext ((hI a ha).2.trans (hI b hb).2.symm)
      (Subtype.ext (funext fun (i : Fin 1) => by rw [Subsingleton.elim i 0]; exact hab))
    have h2 := h.injective (d.injOn (hI a ha).1 (hI b hb).1 h1)
    have hs := congrArg (fun u : UnitSphere 1 => (u : Euc 2).ofLp 1) h2
    simp [Circle.point] at hs
    refine Real.injOn_sin ?_ ?_ hs <;> constructor <;>
      linarith [ha.1, ha.2, hb.1, hb.2, Real.pi_gt_three]
  -- near a point of an arc the coordinate moves as the height does
  have key : ∀ θ ∈ Ioo (-r) r, θ ≠ 0 → ∀ᶠ θ' in 𝓝 θ,
      arcsHeight θ' ≠ arcsHeight θ →
        0 < sign s * (u θ' - u θ) * (arcsHeight θ' - arcsHeight θ) := by
    intro θ hθ hθ0
    have hsin : ∀ w ∈ Ioo (-r) r, w ≠ 0 → Real.sin w ≠ 0 := fun w hw hw0 hs => hw0 <|
      Real.injOn_sin ⟨by linarith [hw.1, Real.pi_gt_three], by linarith [hw.2, Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hs.trans Real.sin_zero.symm)
    have hmem : ∀ w, Real.sin w ≠ 0 → Circle.point w ∈ stratumOf twoArcSkeleton 1 := fun w hw =>
      mem_twoArc_one.2 (by simpa [Circle.point] using hw)
    let x : stratumOf twoArcSkeleton 1 := ⟨Circle.point θ, hmem θ (hsin θ hθ hθ0)⟩
    obtain ⟨φ, hφ, hφi⟩ := (hiso (Circle.point θ)).2 1 x.2
    obtain ⟨e', he', hxe'⟩ := (W.strat.strataAtlas 1).exists_mem_source (φ x)
    obtain ⟨d', hd', hdx', hde'⟩ := htop e' he' (φ x) hxe'
    obtain ⟨e, he, hxe, hev⟩ := exists_chart_of_isIsoAt hφi he' hxe'
    have : Nonempty (stratumOf twoArcSkeleton 1) := ⟨x⟩
    have hσ : IsOpenEmbedding fun t : fullSpace 1 => (((1 : ℤˣ), t) : SignedModel (fullSpace 1)) :=
      .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => congrArg Prod.snd h)
        fun t ht => by
          rw [← singleton_prod]
          exact (isOpen_discrete _).prod ht
    let c := (hσ.comp isOpenEmbedding_arcsCoord).toOpenPartialHomeomorph _
    have hc : c ∈ (twoArcs.strataAtlas 1).charts := by
      show c ∈ (coordAtlas _ arcsCoord isOpenEmbedding_arcsCoord 1).charts
      unfold coordAtlas
      exact MaximalAtlas.subset_generate _ _ fun y => ⟨trivial, rfl⟩
    let c' := c.trans (interiorChange 1)
    have hc' : c' ∈ (twoArcs.toHalf.strataAtlas 1).charts :=
      MaximalAtlas.trans_mem_push _ _ (interiorChange_source 1) (toHalf_mem_smoothGroupoid 1) hc
    have hxc' : x ∈ c'.source := ⟨trivial, by rw [interiorChange_source]; trivial⟩
    have hhigh : ∀ (w : ℝ) (hw : Circle.point w ∈ stratumOf twoArcSkeleton 1),
        ((c' ⟨Circle.point w, hw⟩).2 : Fin 1 → ℝ) = fun _ => arcsHeight w := fun w hw => by
      funext i
      rw [Subsingleton.elim i 0]
      show mapLast 0 Real.exp (arcsCoord ⟨Circle.point w, hw⟩).1 (Fin.last 0) = _
      rw [mapLast_last]
      simp [arcsCoord, arcsHeight, Circle.point]
    have hφx : (φ x : W.carrier) = γ θ := hφ.self_of_nhds
    have hxd : γ θ ∈ d.source := (hI θ hθ).1
    have hxd' : γ θ ∈ d'.source := hφx ▸ hdx'
    let f₁ := c'.symm.trans e
    let f₂ := d'.symm.trans d
    have hf₁ : f₁ (c' x) = d' (γ θ) :=
      (congrArg e (c'.left_inv hxc')).trans
        (hev.self_of_nhds.trans (hde'.self_of_nhds.symm.trans (congrArg d' hφx)))
    have h1 : IsDegreeChangeAt 1 f₁ (c' x) :=
      (((twoArcs.toHalf.strataAtlas 1).compatible c' hc' e he).1 (c' x)
        ⟨c'.map_source hxc', by
          show c'.symm (c' x) ∈ e.source
          rw [c'.left_inv hxc']
          exact hxe⟩).isDegreeChangeAt
    have h2 : IsDegreeChangeAt 1 f₂ (f₁ (c' x)) := by
      rw [hf₁]
      refine (W.strat.orientation.compatible d' hd' d hd).1 (d' (γ θ)) ⟨d'.map_source hxd', ?_⟩
      show d'.symm (d' (γ θ)) ∈ d.source
      rw [d'.left_inv hxd']
      exact hxd
    obtain ⟨K, hK, hKdeg⟩ := (h1.comp h2).2 (by
      show _ ∈ _root_.interior (lastIn 0 (Ici (0 : ℝ)))
      rw [interior_lastIn, interior_Ici]
      show 0 < ((c' x).2 : Fin 1 → ℝ) (Fin.last 0)
      rw [hhigh θ x.2]
      exact Real.exp_pos _)
    have hval : (f₂ ∘ f₁) (c' x) = d (γ θ) := by
      show d (d'.symm (f₁ (c' x))) = _
      rw [hf₁, d'.left_inv hxd']
    rw [hval, show (c' x).1 = 1 from rfl, (hI θ hθ).2, one_mul, one_mul, one_mul, hhigh θ x.2]
      at hKdeg
    -- the coordinate is the composite of the height with a map of that degree
    have hop : IsOpen (stratumOf twoArcSkeleton 1) := by
      have : stratumOf twoArcSkeleton 1 = {p : UnitSphere 1 | (p : Euc 2) 1 ≠ 0} :=
        Set.ext fun _ => mem_twoArc_one
      rw [this]
      exact isOpen_ne_fun ((continuous_apply 1).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)) continuous_const
    have hK' : ∀ᶠ y in 𝓝 x, ((f₂ (f₁ (c' y))).2 : Fin 1 → ℝ) = K (c' y).2 :=
      ((c'.continuousAt hxc').eventually hK).mono fun y hy => hy.2
    have hy' : ∀ᶠ y in 𝓝 x, e y = d' (h y.1) ∧ h y.1 ∈ d'.source ∧ y ∈ c'.source := by
      have hφc : Tendsto φ (𝓝 x) (𝓝 (φ x)) := hφi.continuousAt
      have hhd : ∀ᶠ y in 𝓝 x, h y.1 ∈ d'.source :=
        (h.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
          (d'.open_source.mem_nhds hxd')
      filter_upwards [hev, hφc.eventually hde', hφ, hhd, c'.open_source.mem_nhds hxc']
        with y h1 h2 h3 h4 h5
      exact ⟨h1.trans (h2.symm.trans (congrArg d' h3)), h4, h5⟩
    have hall : ∀ᶠ p in 𝓝 (Circle.point θ), ∀ hp : p ∈ stratumOf twoArcSkeleton 1,
        ((d (h p)).2 : Fin 1 → ℝ) = K (c' ⟨p, hp⟩).2 := by
      rw [← hop.isOpenEmbedding_subtypeVal.map_nhds_eq x, eventually_map]
      filter_upwards [hK', hy'] with y h1 ⟨h2, h3, h4⟩ hp
      refine (?_ : _ = _).trans h1
      show _ = ((d (d'.symm (e (c'.symm (c' y))))).2 : Fin 1 → ℝ)
      rw [c'.left_inv h4, show e y = d' (h y.1) from h2, d'.left_inv h3]
    have hu' : ∀ᶠ θ' in 𝓝 θ, u θ' = K (fun _ => arcsHeight θ') 0 := by
      have hmem' : ∀ᶠ θ' in 𝓝 θ, Circle.point θ' ∈ stratumOf twoArcSkeleton 1 :=
        Circle.continuous_point.continuousAt.preimage_mem_nhds (hop.mem_nhds x.2)
      filter_upwards [Circle.continuous_point.continuousAt.eventually hall, hmem'] with w h1 h2
      show ((d (γ w)).2 : Fin 1 → ℝ) 0 = _
      rw [show ((d (γ w)).2 : Fin 1 → ℝ) = K (c' ⟨Circle.point w, h2⟩).2 from h1 h2, hhigh w h2]
    have hcH : ContinuousAt arcsHeight θ := by
      unfold arcsHeight
      refine Real.continuous_exp.continuousAt.comp (Real.continuous_cos.continuousAt.add
        (continuousAt_const.mul ((Real.continuous_sin.neg.continuousAt).div
          Real.continuous_sin.abs.continuousAt (abs_ne_zero.2 (hsin θ hθ hθ0)))))
    filter_upwards [hcH.eventually (eventually_sign_mul hKdeg), hu'] with w hw hw' hne
    rw [hw', hu'.self_of_nhds]
    exact hw hne
  -- the height decreases along one arc and increases along the other
  have height_pos : ∀ a b, 0 < a → a < b → b < r → arcsHeight b < arcsHeight a := fun a b ha hab hb => by
    have h1 := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_gt_three])
    have h2 := Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) (by linarith [Real.pi_gt_three])
    simp only [arcsHeight, abs_of_pos h1, abs_of_pos h2, neg_div, div_self h1.ne', div_self h2.ne']
    gcongr
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.le (by linarith [Real.pi_gt_three]) hab
  have height_neg : ∀ a b, -r < a → a < b → b < 0 → arcsHeight a < arcsHeight b := fun a b ha hab hb => by
    have h1 := Real.sin_neg_of_neg_of_neg_pi_lt (hab.trans hb) (by linarith [Real.pi_gt_three])
    have h2 := Real.sin_neg_of_neg_of_neg_pi_lt hb (by linarith [Real.pi_gt_three])
    simp only [arcsHeight, abs_of_neg h1, abs_of_neg h2, div_self (neg_ne_zero.2 h1.ne),
      div_self (neg_ne_zero.2 h2.ne)]
    gcongr
    rw [← Real.cos_neg a, ← Real.cos_neg b]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
      (by linarith)
  have htest : ∀ θ ∈ Ioo (-r) r, θ ≠ 0 → ∃ θ', θ < θ' ∧ θ' ∈ Ioo (-r) r ∧ (θ < 0 → θ' < 0) ∧
      (arcsHeight θ' ≠ arcsHeight θ →
        0 < sign s * (u θ' - u θ) * (arcsHeight θ' - arcsHeight θ)) := fun θ hθ hθ0 => by
    have h1 : ∀ᶠ w in 𝓝[>] θ, w < r ∧ (θ < 0 → w < 0) := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      rcases hθ0.lt_or_gt with hn | hp
      · filter_upwards [Iio_mem_nhds hθ.2, Iio_mem_nhds hn] with w hw hw'
        exact ⟨hw, fun _ => hw'⟩
      · filter_upwards [Iio_mem_nhds hθ.2] with w hw
        exact ⟨hw, fun h => absurd h hp.not_gt⟩
    obtain ⟨w, hw, ⟨hwr, hwn⟩, hk⟩ := ((eventually_mem_nhdsWithin (s := Ioi θ)).and
      (h1.and ((key θ hθ hθ0).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨w, hw, ⟨hθ.1.trans hw, hwr⟩, hwn, hk⟩
  obtain ⟨a, ha, haI, -, hka⟩ := htest (r / 2) ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨b, hb, hbI, hbn, hkb⟩ := htest (-(r / 2)) ⟨by linarith, by linarith⟩ (by linarith)
  have ha' := height_pos _ _ (by linarith) ha haI.2
  have hb' := height_neg _ _ (by linarith) hb (hbn (by linarith))
  have h1 := hka ha'.ne
  have h2 := hkb hb'.ne'
  rcases hu.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hm | hm
  · have hma := hm ⟨by linarith, by linarith⟩ haI ha
    have hmb := hm ⟨by linarith, by linarith⟩ hbI hb
    rcases Int.units_eq_one_or s with hs | hs <;> rw [hs] at h1 h2 <;> simp [sign] at h1 h2 <;>
      nlinarith [mul_pos (sub_pos.2 hma) (sub_pos.2 ha'), mul_pos (sub_pos.2 hmb) (sub_pos.2 hb')]
  · have hma := hm ⟨by linarith, by linarith⟩ haI ha
    have hmb := hm ⟨by linarith, by linarith⟩ hbI hb
    rcases Int.units_eq_one_or s with hs | hs <;> rw [hs] at h1 h2 <;> simp [sign] at h1 h2 <;>
      nlinarith [mul_pos (sub_pos.2 hma) (sub_pos.2 ha'), mul_pos (sub_pos.2 hmb) (sub_pos.2 hb')]

end TwoArcs

section MarkedSphere

open Stratification

/-- The pole of the sphere. -/
def northPole : UnitSphere 2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The filtration of the sphere by its pole. -/
def markedSphereSkeleton : ℕ → Set (UnitSphere 2)
  | 0 => {northPole}
  | 1 => {northPole}
  | _ + 2 => univ

theorem stratumOf_markedSphere_one : stratumOf markedSphereSkeleton 1 = ∅ :=
  eq_empty_of_forall_notMem fun _ h => h.2 0 one_pos h.1

theorem stratumOf_markedSphere_two : stratumOf markedSphereSkeleton 2 = {northPole}ᶜ :=
  Set.ext fun _ => ⟨fun h h0 => h.2 0 two_pos h0, fun h => ⟨trivial, fun i hi => by
    interval_cases i <;> exact h⟩⟩

theorem isOpen_markedSphere_stratum : IsOpen (stratumOf markedSphereSkeleton 2) := by
  rw [stratumOf_markedSphere_two]
  exact isOpen_compl_singleton

/-- The sphere with a point of sign `ε`, its surface oriented by the sphere. -/
def markedSphere (ε : ℤˣ) : Stratification fullSpace 2 (UnitSphere 2) where
  skeleton := markedSphereSkeleton
  monotone := monotone_nat_of_le_succ fun j => by
    cases j
    · exact Subset.rfl
    · exact subset_univ _
  skeleton_top := rfl
  orientation := Sphere.orientation
  strataAtlas
    | 0 =>
      have : Subsingleton (stratumOf markedSphereSkeleton 0) :=
        ⟨fun x y => Subtype.ext ((mem_singleton_iff.1 x.2.1).trans
          (mem_singleton_iff.1 y.2.1).symm)⟩
      signAtlas ε _
    | 1 => MaximalAtlas.generate ∅ (fun x => (stratumOf_markedSphere_one.le x.2).elim)
        fun _ h => absurd h id
    | 2 => Sphere.atlas.comap Subtype.val
        isOpen_markedSphere_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    | j + 3 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 2 (by omega)))
        fun _ h => absurd h id
  isModel := Or.inl rfl

/-- Stereographic projection from the pole, inverted. -/
def fromPlane (z : Fin 2 → ℝ) : UnitSphere 2 :=
  ⟨WithLp.toLp 2 ![2 * z 0 / (1 + z 0 ^ 2 + z 1 ^ 2), 2 * z 1 / (1 + z 0 ^ 2 + z 1 ^ 2),
    (z 0 ^ 2 + z 1 ^ 2 - 1) / (1 + z 0 ^ 2 + z 1 ^ 2)], by
    have h : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    field_simp
    ring⟩

theorem continuous_fromPlane : Continuous fromPlane := by
  have h : ∀ z : Fin 2 → ℝ, 1 + z 0 ^ 2 + z 1 ^ 2 ≠ 0 := fun z => by positivity
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _
  fin_cases i
  all_goals exact Continuous.div (by fun_prop) (by fun_prop) h

theorem range_fromPlane : range fromPlane = {northPole}ᶜ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩ (h : fromPlane z = northPole)
    have := congrArg (fun u : UnitSphere 2 => (u : Euc 3).ofLp 2) h
    have h' : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
    simp [fromPlane, northPole] at this
    field_simp at this
    linarith
  · intro (hp : p ≠ northPole)
    have hs : (p : Euc 3) 0 ^ 2 + (p : Euc 3) 1 ^ 2 + (p : Euc 3) 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (p : Euc 3)
      rw [norm_eq_of_mem_sphere p] at h
      simp [Fin.sum_univ_three] at h
      linarith
    have h2 : (p : Euc 3) 2 ≠ 1 := fun h => hp (Subtype.ext (PiLp.ext fun i => by
      have h0 : (p : Euc 3) 0 = 0 := by nlinarith [sq_nonneg ((p : Euc 3) 1)]
      have h1 : (p : Euc 3) 1 = 0 := by nlinarith [sq_nonneg ((p : Euc 3) 0)]
      fin_cases i <;> simp [northPole, h0, h1, h]))
    have h3 : 1 - (p : Euc 3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
    refine ⟨![(p : Euc 3) 0 / (1 - (p : Euc 3) 2), (p : Euc 3) 1 / (1 - (p : Euc 3) 2)],
      Subtype.ext (PiLp.ext fun i => ?_)⟩
    set a := (p : Euc 3) 0
    set b := (p : Euc 3) 1
    set c := (p : Euc 3) 2
    have hd : 1 + (a / (1 - c)) ^ 2 + (b / (1 - c)) ^ 2 = 2 / (1 - c) := by
      field_simp
      linarith
    fin_cases i <;> simp only [fromPlane, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · show 2 * (a / (1 - c)) / _ = a
      rw [hd]; field_simp
    · show 2 * (b / (1 - c)) / _ = b
      rw [hd]; field_simp
    · show ((a / (1 - c)) ^ 2 + (b / (1 - c)) ^ 2 - 1) / _ = c
      rw [hd, show (a / (1 - c)) ^ 2 + (b / (1 - c)) ^ 2 = 2 / (1 - c) - 1 by linarith]
      field_simp
      ring

theorem markedSphere_isFrontierFinite (ε : ℤˣ) : (markedSphere ε).IsFrontierFinite univ := by
  have hpre : IsPreconnected ({northPole}ᶜ : Set (UnitSphere 2)) :=
    range_fromPlane ▸ isPreconnected_range continuous_fromPlane
  have hcases : ∀ A ∈ (markedSphere ε).strataIn univ, A = {northPole} ∨ A = {northPole}ᶜ := by
    rintro A ⟨j, x, ⟨hx, -⟩, rfl⟩
    match j, hx with
    | 0, hx =>
      exact Or.inl (Subset.antisymm (fun y hy => (connectedComponentIn_subset _ _ hy).1.1)
        (singleton_subset_iff.2 ((mem_singleton_iff.1 hx.1) ▸
          mem_connectedComponentIn (F := (markedSphere ε).stratum 0 ∩ univ) ⟨hx, trivial⟩)))
    | 1, hx => exact (stratumOf_markedSphere_one.le hx).elim
    | 2, hx =>
      exact Or.inr (Subset.antisymm
        (fun y hy => stratumOf_markedSphere_two.le (connectedComponentIn_subset _ _ hy).1)
        (hpre.subset_connectedComponentIn (stratumOf_markedSphere_two.le hx)
          fun y hy => ⟨stratumOf_markedSphere_two.ge hy, trivial⟩))
    | j + 3, hx => exact absurd trivial (hx.2 2 (by omega))
  have hclosure : northPole ∈ closure ({northPole}ᶜ : Set (UnitSphere 2)) := by
    rw [← range_fromPlane]
    have ht : Tendsto (fun t : ℝ => ((fromPlane ![t⁻¹, 0] : UnitSphere 2) : Euc 3)) (𝓝[>] 0)
        (𝓝 (northPole : Euc 3)) := by
      have hc : Continuous fun t : ℝ =>
          WithLp.toLp 2 ![2 * t / (t ^ 2 + 1), 0, (1 - t ^ 2) / (t ^ 2 + 1)] :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i
          · exact Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
          · exact continuous_const
          · exact Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity)
      refine ((hc.tendsto' 0 _ (by simp [northPole])).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [fromPlane] <;> field_simp
    exact mem_closure_of_tendsto (tendsto_subtype_rng.2 ht)
      (Eventually.of_forall fun t => mem_range_self ![t⁻¹, 0])
  refine ⟨fun A hA B hB hAB => ?_,
    ((finite_singleton ({northPole}ᶜ : Set (UnitSphere 2))).insert {northPole}).subset
      fun A hA => hcases A hA⟩
  rcases hcases A hA with rfl | rfl <;> rcases hcases B hB with rfl | rfl
  · exact subset_closure
  · exact singleton_subset_iff.2 hclosure
  · obtain ⟨z, hz, hz'⟩ := hAB
    rw [closure_singleton] at hz'
    exact absurd hz' hz
  · exact subset_closure

theorem isIsoAt_of_eventually {H X Y : Type} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] {G : StructureGroupoid H} [ClosedUnderRestriction G]
    {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {x : X}
    {e : OpenPartialHomeomorph X H} (he : e ∈ a.charts) (hx : x ∈ e.source)
    {e' : OpenPartialHomeomorph Y H} (he' : e' ∈ b.charts)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ e'.source ∧ e' (f y) = e y) : a.IsIsoAt b f x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  refine ⟨e.restr U, a.restr_mem he hUo, e', he', ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [e.restr_source' U hUo]; exact ⟨hx, hxU⟩
  all_goals rw [e.restr_source' U hUo] at hy
  exacts [(hU y hy.2).1, (hU y hy.2).2]

/-- At a point of an open stratum with the structure of the sphere its charts restrict. -/
theorem exists_sphere_chart (ε : ℤˣ) (A : Sphere.Frame) (q : (markedSphere ε).stratum 2)
    (hq : (q : UnitSphere 2) ∈ (Sphere.chart A).source) :
    ∃ e ∈ ((markedSphere ε).strataAtlas 2).charts, q ∈ e.source ∧
      ∀ᶠ y in 𝓝 q, e y = Sphere.chart A y :=
  exists_chart_of_isIsoAt (f := Subtype.val) (MaximalAtlas.isIsoAt_comap Sphere.atlas Subtype.val
    isOpen_markedSphere_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph q)
    (Sphere.chart_mem_atlas A) hq

/-- The hemisphere of a frame as an image of the product of two lines. -/
def hemisphere (A : Sphere.Frame) (q : Euc 1 × (univ : Set ℝ)) : UnitSphere 2 :=
  Sphere.point A (Fin.snoc (fun _ => q.1 0) q.2.1)

theorem chart_hemisphere (A : Sphere.Frame) (q : Euc 1 × (univ : Set ℝ)) :
    hemisphere A q ∈ (Sphere.chart A).source ∧
      Sphere.chart A (hemisphere A q) = MaximalAtlas.prodChart univ (eucChart 1) q := by
  refine ⟨Sphere.point_mem_source A _, (Sphere.chart_point A _).trans ?_⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  show (Fin.snoc (fun _ => q.1 0) q.2.1 : Fin 2 → ℝ) = Fin.snoc (q.1.ofLp) q.2.1
  rw [show (fun _ : Fin 1 => q.1 0) = q.1.ofLp from funext fun i => by rw [Subsingleton.elim i 0]]

/-- The product of the line with itself reads as a hemisphere missing the pole. -/
theorem isOrientedIsoAt_hemisphere (ε : ℤˣ) (A : Sphere.Frame)
    (hN : northPole ∉ (Sphere.chart A).source) (q : Euc 1 × (univ : Set ℝ)) :
    (pointedLine ∅ (empty_subset _) 1).prodLine.IsOrientedIsoAt (markedSphere ε) (hemisphere A)
      q := by
  have hne : ∀ q, hemisphere A q ≠ northPole := fun q h => hN (h ▸ (chart_hemisphere A q).1)
  have hE : eucChart 1 ∈ (eucAtlas 1 (degreeGroupoid (fullSpace 1))).charts := by
    unfold eucAtlas singleChartAtlas
    exact MaximalAtlas.subset_generate _ _ rfl
  let T₀ := pointedLine ∅ (empty_subset _) 1
  refine ⟨isIsoAt_of_eventually
      (MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 1 univ)) T₀.orientation
        (fun _ => liftPartial_mem_degreeGroupoid univ) hE) ⟨⟨trivial, trivial⟩, trivial⟩
      (Sphere.atlas_subset (Sphere.chart_mem_atlas A))
      (Eventually.of_forall fun w => chart_hemisphere A w), Eventually.of_forall fun w j => ?_,
    fun j hj => ?_⟩
  · match j with
    | 0 => exact iff_of_false (hne w) id
    | 1 => exact iff_of_false (hne w) id
    | j + 2 => exact Iff.rfl
  · match j, hj with
    | 0, hj => exact absurd hj.1 id
    | 1, hj => exact absurd (mem_stratumOf_prodSkeleton.1 hj).1 id
    | j + 3, hj => exact absurd trivial ((mem_stratumOf_prodSkeleton.1 hj).2 1 (by omega))
    | 2, hj =>
      let φ : T₀.prodLine.stratum 2 → (markedSphere ε).stratum 2 := fun w =>
        ⟨hemisphere A w, stratumOf_markedSphere_two.ge (hne w)⟩
      refine ⟨φ, Eventually.of_forall fun _ => rfl, ?_⟩
      let ψ := prodStratumHomeomorph T₀.skeleton univ 1
      have hop : IsOpen (stratumOf (lineSkeleton (∅ : Set (Euc 1))) 1) := by
        rw [stratumOf_lineSkeleton_one, compl_empty]; exact isOpen_univ
      have hE' : eucChart 1 ∈ (eucAtlas 1 (smoothGroupoid (fullSpace 1))).charts := by
        unfold eucAtlas singleChartAtlas
        exact MaximalAtlas.subset_generate _ _ rfl
      obtain ⟨c, hc, hxc, hce⟩ := exists_chart_of_isIsoAt (a := T₀.strataAtlas 1) (f := Subtype.val)
        (MaximalAtlas.isIsoAt_comap (eucAtlas 1 _) Subtype.val
          hop.isOpenEmbedding_subtypeVal.isLocalHomeomorph (ψ ⟨q, hj⟩).1) hE' trivial
      let P := (T₀.strataAtlas 1).prod univ (G' := smoothGroupoid (lastIn 1 (univ : Set ℝ)))
        fun _ => liftPartial_mem_smoothGroupoid univ
      have hc' : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ c) ∈
          (T₀.prodLine.strataAtlas 2).charts := by
        show _ ∈ (P.comap ψ ψ.isLocalHomeomorph).charts
        unfold MaximalAtlas.comap
        exact MaximalAtlas.subset_generate _ _ ⟨_,
          MaximalAtlas.prodChart_mem_prod (T₀.strataAtlas 1) _ hc, fun r hr => hr.2,
            fun r _ => rfl⟩
      obtain ⟨e, he, hxe, hee⟩ := exists_sphere_chart ε A (φ ⟨q, hj⟩) (chart_hemisphere A q).1
      refine isIsoAt_of_eventually hc' ⟨trivial, ⟨hxc, trivial⟩, trivial⟩ he ?_
      have hφc : ContinuousAt φ ⟨q, hj⟩ := (((Sphere.continuous_point A).comp
        (continuous_pi fun i => by
          refine Fin.lastCases ?_ (fun k => ?_) i
          · simp only [Fin.snoc_last]; fun_prop
          · simp only [Fin.snoc_castSucc]; fun_prop)).subtype_mk _).continuousAt
      filter_upwards [hφc.eventually hee, hφc.preimage_mem_nhds (e.open_source.mem_nhds hxe),
        (continuous_fst.comp ψ.continuous).continuousAt.eventually hce] with w h1 h2 h3
      refine ⟨h2, h1.trans ((chart_hemisphere A w.1).2.trans ?_)⟩
      show (prodModel 1 univ) (eucChart 1 (ψ w).1, (ψ w).2) = (prodModel 1 univ) (c (ψ w).1, (ψ w).2)
      rw [show c (ψ w).1 = eucChart 1 (ψ w).1 from h3]

/-- The frame that projects from the pole. -/
def poleFrame : Sphere.Frame :=
  ⟨ContinuousLinearEquiv.refl ℝ _, by simp [ContinuousLinearMap.det]⟩

/-- The plane as the hemisphere around the pole. -/
def cap (y : Euc 2) : UnitSphere 2 := Sphere.point poleFrame y.ofLp

theorem chart_cap (y : Euc 2) :
    cap y ∈ (Sphere.chart poleFrame).source ∧ Sphere.chart poleFrame (cap y) = eucChart 2 y :=
  ⟨Sphere.point_mem_source poleFrame _, Sphere.chart_point poleFrame _⟩

theorem cap_eq_pole_iff (y : Euc 2) : cap y = northPole ↔ y = 0 := by
  constructor
  · intro h
    have h' := Sphere.project_point poleFrame y.ofLp
    rw [show Sphere.point poleFrame y.ofLp = northPole from h] at h'
    refine PiLp.ext fun i => ?_
    rw [← h']
    fin_cases i <;> simp [Sphere.project, poleFrame, northPole]
  · rintro rfl
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;>
      simp [cap, Sphere.point, Sphere.lift, Sphere.len, poleFrame, northPole]

/-- A chart of the cone over the circle off its point is the plane's. -/
theorem exists_cone_chart (ε : ℤˣ) (x : (Circle.strat.cone ε).stratum 2) :
    ∃ e ∈ ((Circle.strat.cone ε).strataAtlas 2).charts, x ∈ e.source ∧
      ∀ᶠ y in 𝓝 x, e y = eucChart 2 y := by
  let ψ := coneStratumHomeomorph Circle.strat.skeleton 1
  let P := (Circle.strat.strataAtlas 1).prod univ (G' := smoothGroupoid (lastIn 1 (univ : Set ℝ)))
    fun _ => liftPartial_mem_smoothGroupoid univ
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Circle.exists_mem_chart ((ψ x).1 : UnitSphere 1)
  obtain ⟨c, hc, hxc, hce⟩ := exists_chart_of_isIsoAt (a := Circle.strat.strataAtlas 1)
    (f := Subtype.val) (MaximalAtlas.isIsoAt_comap Circle.atlas Subtype.val
      isOpen_circle_stratum.isOpenEmbedding_subtypeVal.isLocalHomeomorph (ψ x).1)
    (chart_mem_atlas a) ha
  have hc' : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ c) ∈
      ((Circle.strat.cone ε).strataAtlas 2).charts := by
    show _ ∈ (P.comap ψ ψ.isLocalHomeomorph).charts
    unfold MaximalAtlas.comap
    exact MaximalAtlas.subset_generate _ _ ⟨_,
      MaximalAtlas.prodChart_mem_prod (Circle.strat.strataAtlas 1) _ hc, fun r hr => hr.2,
        fun r _ => rfl⟩
  have hevc := (continuous_fst.comp ψ.continuous).continuousAt.eventually hce
  refine ⟨_, MaximalAtlas.trans_mem _ hc' (Circle.polarChange_mem a),
    ⟨⟨trivial, ⟨hxc, trivial⟩, trivial⟩, ?_⟩, ?_⟩
  · show |a - (Fin.snoc ((c (ψ x).1).2 : Fin 1 → ℝ) ((ψ x).2 : ℝ) : Fin 2 → ℝ) 0| < Real.pi
    rw [show c (ψ x).1 = Circle.chart a (ψ x).1 from hevc.self_of_nhds]
    show |a - (a - _)| < Real.pi
    rw [sub_sub_cancel]
    exact Circle.arg_mem ha
  · filter_upwards [hevc] with y hy
    show Circle.polarChange a
      ((prodModel 1 univ) (c (ψ y).1, (ψ y).2)) = eucChart 2 y
    rw [show c (ψ y).1 = Circle.chart a (ψ y).1 from hy]
    refine Prod.ext rfl (Subtype.ext ?_)
    have hy0 : (y : Euc 2) ≠ 0 := (mem_stratumOf_coneSkeleton.1 y.2).1
    have hp := Circle.eq_point a ((ψ y).1 : UnitSphere 1)
    set θ := a - (Circle.rot a (((ψ y).1 : UnitSphere 1) : Euc 2).ofLp).arg
    show Circle.polar (Fin.snoc (fun _ => θ) (Real.log ‖(y : Euc 2)‖)) = (y : Euc 2).ofLp
    have hval : ∀ i, (direction (y : Euc 2) hy0 : Euc 2).ofLp i =
        (Circle.point θ : Euc 2).ofLp i := fun i =>
      congrArg (fun u : UnitSphere 1 => (u : Euc 2).ofLp i) hp.symm
    funext i
    have hl : Real.exp (Real.log ‖(y : Euc 2)‖) = ‖(y : Euc 2)‖ :=
      Real.exp_log (norm_pos_iff.2 hy0)
    fin_cases i
    · show Real.exp (Real.log ‖(y : Euc 2)‖) * Real.cos θ = _
      rw [hl, ← show (Circle.point θ : Euc 2).ofLp 0 = Real.cos θ by simp [Circle.point], ← hval 0]
      simp [direction, hy0]
    · show Real.exp (Real.log ‖(y : Euc 2)‖) * -Real.sin θ = _
      rw [hl, ← show (Circle.point θ : Euc 2).ofLp 1 = -Real.sin θ by simp [Circle.point], ← hval 1]
      simp [direction, hy0]

/-- The cone over the circle reads as the hemisphere around the pole. -/
theorem isOrientedIsoAt_cap (ε : ℤˣ) (y : Euc 2) :
    (Circle.strat.cone ε).IsOrientedIsoAt (markedSphere ε) cap y := by
  refine ⟨isIsoAt_of_eventually Circle.eucChart_mem (mem_univ _)
      (Sphere.atlas_subset (Sphere.chart_mem_atlas poleFrame))
      (Eventually.of_forall fun w => chart_cap w), Eventually.of_forall fun w j => ?_,
    fun j hj => ?_⟩
  · match j with
    | 0 => exact cap_eq_pole_iff w
    | 1 => exact (cap_eq_pole_iff w).trans ⟨fun h h' => absurd h h', fun h => by
        by_contra h'
        exact h h'⟩
    | j + 2 => exact iff_of_true trivial fun _ => trivial
  · match j, hj with
    | 1, hj =>
      obtain ⟨_, h⟩ := (mem_stratum_cone _ ε 0 y).1 hj
      exact absurd h.1 id
    | j + 3, hj =>
      obtain ⟨_, h⟩ := (mem_stratum_cone _ ε (j + 2) y).1 hj
      exact absurd trivial (h.2 1 (by omega))
    | 0, hj =>
      let φ : (Circle.strat.cone ε).stratum 0 → (markedSphere ε).stratum 0 := fun w =>
        ⟨cap w, (cap_eq_pole_iff w).2 w.2.1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      refine ⟨φ, Eventually.of_forall fun _ => rfl, ?_⟩
      have hT : Subsingleton ((Circle.strat.cone ε).stratum 0) :=
        ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans
          (mem_singleton_iff.1 v.2.1).symm)⟩
      have hS : Subsingleton ((markedSphere ε).stratum 0) :=
        ⟨fun u v => Subtype.ext ((mem_singleton_iff.1 u.2.1).trans
          (mem_singleton_iff.1 v.2.1).symm)⟩
      obtain ⟨e, he, hye⟩ :=
        ((Circle.strat.cone ε).strataAtlas 0).exists_mem_source ⟨y, hj⟩
      obtain ⟨e', he', hye'⟩ := ((markedSphere ε).strataAtlas 0).exists_mem_source (φ ⟨y, hj⟩)
      refine ⟨e, he, e', he', hye, fun w _ => Subsingleton.elim (φ ⟨y, hj⟩) (φ w) ▸ hye',
        fun w hw => Prod.ext ?_ (Subtype.ext (funext fun i => i.elim0))⟩
      rw [Subsingleton.elim w ⟨y, hj⟩] at hw ⊢
      exact (@sign_of_mem_signAtlas ε (stratumOf markedSphereSkeleton 0) _ hS e' he' _ hye').trans
        ((cone_stratum_zero Circle.strat ε).2 e he _ hw).symm
    | 2, hj =>
      have hne : ∀ w : (Circle.strat.cone ε).stratum 2, cap w ∈ (markedSphere ε).stratum 2 :=
        fun w => stratumOf_markedSphere_two.ge fun h =>
          (mem_stratumOf_coneSkeleton.1 w.2).1 ((cap_eq_pole_iff _).1 h)
      let φ : (Circle.strat.cone ε).stratum 2 → (markedSphere ε).stratum 2 := fun w => ⟨cap w, hne w⟩
      refine ⟨φ, Eventually.of_forall fun _ => rfl, ?_⟩
      obtain ⟨c, hc, hxc, hce⟩ := exists_cone_chart ε ⟨y, hj⟩
      obtain ⟨e, he, hxe, hee⟩ := exists_sphere_chart ε poleFrame (φ ⟨y, hj⟩) (chart_cap y).1
      refine isIsoAt_of_eventually hc hxc he ?_
      have hφc : ContinuousAt φ ⟨y, hj⟩ := (((Sphere.continuous_point poleFrame).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).subtype_mk _).continuousAt
      filter_upwards [hφc.eventually hee, hφc.preimage_mem_nhds (e.open_source.mem_nhds hxe), hce]
        with w h1 h2 h3
      exact ⟨h2, h1.trans ((chart_cap w).2.trans h3.symm)⟩

theorem markedSphere_isModelledAt (ε : ℤˣ) (p : UnitSphere 2) :
    (markedSphere ε).IsModelledAt (localNeighbourhoods 1) p := by
  by_cases hp : p = northPole
  · subst hp
    exact ⟨_, cone_mem circle_mem_defectSphereSet ε, cap,
      Stratification.isOpenEmbedding_of_isOrientedIsoAt (fun u v h => by
        have hu := Sphere.project_point poleFrame u.ofLp
        rw [show Sphere.point poleFrame u.ofLp = Sphere.point poleFrame v.ofLp from h,
          Sphere.project_point] at hu
        exact WithLp.ofLp_injective 2 hu.symm) (isOrientedIsoAt_cap ε),
      ⟨0, (cap_eq_pole_iff 0).2 rfl⟩, isOrientedIsoAt_cap ε⟩
  · -- a hemisphere around the point that misses the pole
    obtain ⟨A, hA, hN⟩ : ∃ A : Sphere.Frame,
        p ∈ (Sphere.chart A).source ∧ northPole ∉ (Sphere.chart A).source := by
      set a := (p : Euc 3) 0
      set b := (p : Euc 3) 1
      set c := (p : Euc 3) 2
      by_cases ha : a ≠ 0
      · refine ⟨Sphere.frameOfMatrix !![0, a, 0; 0, 0, 1; a, 0, 0]
          (by simp [Matrix.det_fin_three]; positivity), ?_, fun h => ?_⟩
        · show 0 < (Matrix.toLin' _ (p : Euc 3).ofLp) 2
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          exact mul_self_pos.2 ha
        · have h' : 0 < (Matrix.toLin' (!![0, a, 0; 0, 0, 1; a, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
            (northPole : Euc 3).ofLp) 2 := h
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, northPole] at h'
      by_cases hb : b ≠ 0
      · refine ⟨Sphere.frameOfMatrix !![0, 0, b; 1, 0, 0; 0, b, 0]
          (by simp [Matrix.det_fin_three]; positivity), ?_, fun h => ?_⟩
        · show 0 < (Matrix.toLin' _ (p : Euc 3).ofLp) 2
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          exact mul_self_pos.2 hb
        · have h' : 0 < (Matrix.toLin' (!![0, 0, b; 1, 0, 0; 0, b, 0] : Matrix (Fin 3) (Fin 3) ℝ)
            (northPole : Euc 3).ofLp) 2 := h
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, northPole] at h'
      push Not at ha hb
      have hc : c = -1 := by
        have hs := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (p : Euc 3)
        rw [norm_eq_of_mem_sphere p] at hs
        simp [Fin.sum_univ_three] at hs
        have h1 : (c - 1) * (c + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 h1 with h1 | h1
        · refine absurd (Subtype.ext (PiLp.ext fun i => ?_)) hp
          fin_cases i <;> simp [northPole] <;> first | exact ha | exact hb | exact sub_eq_zero.1 h1
        · linarith
      refine ⟨Sphere.frameOfMatrix !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
        (by simp [Matrix.det_fin_three]), ?_, fun h => ?_⟩
      · show 0 < (Matrix.toLin' _ (p : Euc 3).ofLp) 2
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        linarith
      · have h' : 0 < (Matrix.toLin' (!![-1, 0, 0; 0, 1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ)
          (northPole : Euc 3).ofLp) 2 := h
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, northPole] at h'
        linarith
    let E := eucProdHomeomorph 1
    let T₀ := pointedLine ∅ (empty_subset _) 1
    have hiso : ∀ w, T₀.lineCylinder.IsOrientedIsoAt (markedSphere ε) (hemisphere A ∘ E) w :=
      fun w => (isOrientedIsoAt_comap T₀.prodLine E E.isOpenEmbedding w).comp
        (isOrientedIsoAt_hemisphere ε A hN (E w))
    have hinj : Function.Injective (hemisphere A) := fun u v h => by
      have h' := (chart_hemisphere A u).2.symm.trans
        ((congrArg (Sphere.chart A) h).trans (chart_hemisphere A v).2)
      exact (MaximalAtlas.prodChart univ (eucChart 1)).injOn ⟨⟨trivial, trivial⟩, trivial⟩
        ⟨⟨trivial, trivial⟩, trivial⟩ h'
    let z := Sphere.project (A.1 (p : Euc 3).ofLp)
    refine ⟨_, lineCylinder_mem (Or.inl rfl), hemisphere A ∘ E,
      Stratification.isOpenEmbedding_of_isOrientedIsoAt (hinj.comp E.injective) hiso,
      ⟨E.symm (WithLp.toLp 2 fun _ => z 0, ⟨z 1, trivial⟩), ?_⟩, hiso⟩
    show hemisphere A (E (E.symm _)) = p
    rw [E.apply_symm_apply]
    refine (congrArg (Sphere.point A) ?_).trans (Sphere.point_project A hA)
    funext i
    fin_cases i <;> rfl

/-- The sphere with a signed point is a defect sphere of dimension two. -/
theorem markedSphere_mem (ε : ℤˣ) : markedSphere ε ∈ defectSphereSet 1 :=
  ⟨markedSphere_isFrontierFinite ε, Sphere.isIsoAt_radial _ rfl, markedSphere_isModelledAt ε⟩

/-- A sphere with a signed point is a defect sphere, and cones over it are local neighbourhoods
of dimension three with a line ending at the origin. -/
theorem exists_marked_sphere_mem (ε : ℤˣ) :
    ∃ S ∈ defectSphereSet 1, S.stratum 0 = {northPole} ∧
      ∀ σ, S.cone σ ∈ localNeighbourhoods 2 :=
  ⟨markedSphere ε, markedSphere_mem ε,
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩,
    cone_mem (markedSphere_mem ε)⟩

/-- The sphere with a signed point is an object of dimension two. -/
theorem exists_sphere_object (ε : ℤˣ) :
    ∃ M : Closed.{0} 2, (M.strat.stratum 0).Nonempty ∧ IsDefectObject M :=
  ⟨{ carrier := UnitSphere 2, strat := markedSphere ε,
     isFrontierFinite := markedSphere_isFrontierFinite ε },
    ⟨northPole, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, markedSphere_isModelledAt ε⟩

/-- The marked sphere with the surface oriented against it. -/
def flippedSphere : Stratification fullSpace 2 (UnitSphere 2) :=
  { markedSphere 1 with strataAtlas := (markedSphere 1).rev.strataAtlas }

/-- Some stratified sphere oriented as the boundary of the ball is not modelled on local
neighbourhoods, so is no defect sphere. -/
theorem exists_sphere_not_mem :
    ∃ S : Stratification fullSpace 2 (UnitSphere 2),
      S.IsFrontierFinite univ ∧ S.IsSphereOriented ∧ S ∉ defectSphereSet 1 := by
  refine ⟨flippedSphere, markedSphere_isFrontierFinite 1, Sphere.isIsoAt_radial _ rfl, fun h => ?_⟩
  have htop := isTopOriented_of_mem_defectSphereSet h
  have htop' := isTopOriented_of_mem_defectSphereSet (markedSphere_mem 1)
  let p : UnitSphere 2 := fromPlane 0
  have hp : p ∈ (markedSphere 1).stratum 2 :=
    stratumOf_markedSphere_two.ge (range_fromPlane.le (mem_range_self _))
  obtain ⟨e, he, hx⟩ := ((markedSphere 1).strataAtlas 2).exists_mem_source ⟨p, hp⟩
  obtain ⟨d, hd, hdx, hde⟩ := htop' e he _ hx
  have he' : _ ∈ (flippedSphere.strataAtlas 2).charts :=
    MaximalAtlas.trans_mem_push _ _ rfl rev_mem_smoothGroupoid he
  obtain ⟨d', hd', hdx', hde'⟩ := htop _ he' ⟨p, hp⟩ ⟨hx, trivial⟩
  refine MaximalAtlas.not_opposite _ hd hd' hdx hdx' (mem_interior_fullSpace _) ?_
  rw [← isOpen_markedSphere_stratum.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p, hp⟩, eventually_map]
  filter_upwards [hde, hde'] with y hy hy'
  rw [hy', hy]
  rfl

/-- Spheres of dimension two and more must themselves be modelled on local neighbourhoods before
their cones are: with the surface of the marked sphere oriented against it the cone is no local
neighbourhood. -/
theorem exists_sphere_cone_not_mem :
    ∃ S : Stratification fullSpace 2 (UnitSphere 2),
      S.IsFrontierFinite univ ∧ S.IsSphereOriented ∧ ∀ ε, S.cone ε ∉ localNeighbourhoods 2 :=
  ⟨flippedSphere, markedSphere_isFrontierFinite 1, Sphere.isIsoAt_radial _ rfl,
    fun ε h => rev_cone_not_topOriented (Sphere.isIsoAt_radial _ rfl)
      (isTopOriented_of_mem_defectSphereSet (markedSphere_mem 1))
      (stratumOf_markedSphere_two.ge (range_fromPlane.le
        (mem_range_self (f := fromPlane) 0)) : fromPlane 0 ∈ (markedSphere 1).stratum 2)
      isOpen_markedSphere_stratum ε (isTopOriented_of_mem_localNeighbourhoods h)⟩

end MarkedSphere

end OrientedStratified.Sanity

end

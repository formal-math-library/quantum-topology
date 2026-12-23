/-
Tests for the skein of the crossing and curl relations.
-/
import Canon.Homfly.AnnulusSkein
import Canon.Homfly.CrossingCurlSkein
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.CrossingCurlForms
import Canon.Lemmas.Homfly.CrossingCurlPush
import Canon.Lemmas.Homfly.CrossingCurlSpan
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.Homfly.SplitCircleSkein
import Canon.Lemmas.Homfly.WritheForm
import Canon.Lemmas.FurtherTheory.CrossingCurl.AnnulusCore
import Canon.Lemmas.FurtherTheory.CrossingCurl.PlaneBasis
import Canon.Lemmas.FurtherTheory.CrossingCurl.StrandLoop
import Canon.Lemmas.RefinedNotions.CrossingCurl.Comparison
import Canon.Homfly.SurfaceSkein.Sanity
import Canon.Lemmas.Homfly.SmallCircle.Value

/-!
# Tests for the skein of the crossing and curl relations

The two relations hold on closed braids. In the plane they give a circle the value
`(v⁻¹ - v) / z` beside every closed braid, and every non-empty link is such a braid up to a power
of `x v⁻¹`; for invertible `z` they make every non-empty link the value `X` of the link times one
circle. They leave the empty link free: only the value of the circle alone separates the skein of
the plane from `Homfly.ClosedSkein`. With distinguished points both relations hold on the
standard tangles of a disc, whose classes are not zero, there is nothing unless the inputs and
the outputs are as many and disjoint, and the relations of the circles lead to
`Homfly.SurfaceSkein`. Over every connected surface and every ring a small circle beside a diagram
with a point counts `(v⁻¹ - v) / z`, so with distinguished points the skein is
`Homfly.SurfaceSkein`, and without them one relation is missing, that of a small circle alone. For
invertible `z` the skein of the plane is free on the empty diagram and one circle. The surface
matters: over the empty surface there is the empty diagram alone, a larger surface receives the
skein of a smaller one, and in the annulus the core is no combination of the empty diagram and a
small circle. The algebra of the annulus maps onto the one of `Homfly.ClosedSkein`, where a circle
alone has its value as well.
-/

namespace Homfly.CrossingCurlSkeinSanity

noncomputable section

open Set AxisStrands PlaneCircle Knot.BallCurve

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The closures in the annulus of a crossing, of its opposite and of two straight strands satisfy
the crossing relation. -/
theorem crossing_relation :
    ∃ Tp Tm Tz : ClosedLink Annulus.region,
      Quot.mk _ Tp = AnnulusLoop.braidClass (n := 2) (F := Annulus.region)
        (fun _ h h' => Annulus.mem_interior_region.2 ⟨h, h'⟩)
        (Braid.BraidGroup.σ (0 : Fin 1)) ∧
      Quot.mk _ Tm = AnnulusLoop.braidClass (n := 2) (F := Annulus.region)
        (fun _ h h' => Annulus.mem_interior_region.2 ⟨h, h'⟩)
        (Braid.BraidGroup.σ (0 : Fin 1))⁻¹ ∧
      Quot.mk _ Tz = AnnulusLoop.braidClass (n := 2) (F := Annulus.region)
        (fun _ h h' => Annulus.mem_interior_region.2 ⟨h, h'⟩) 1 ∧
      (↑x⁻¹ : R) • CrossingCurlSkein.mk x v z Tp - (x : R) • CrossingCurlSkein.mk x v z Tm =
        z • CrossingCurlSkein.mk x v z Tz := by
  obtain ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ep, em, ez⟩ :=
    AnnulusLoop.exists_crossing_triple (n := 2) (F := Annulus.region)
      (hF := fun _ h h' => Annulus.mem_interior_region.2 ⟨h, h'⟩) (0 : Fin 1) 1
  rw [mul_one] at ep em
  refine ⟨Tp, Tm, Tz, ep, em, ez, sub_eq_zero.1 ?_⟩
  rw [← CrossingCurlSkein.proj_single, ← CrossingCurlSkein.proj_single,
    ← CrossingCurlSkein.proj_single, ← map_sub, ← map_sub]
  exact CrossingCurlSkein.proj_eq_zero_iff.2 (Submodule.subset_span
    (Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, rfl⟩))

/-- A circle whose field makes one positive turn is `x v⁻¹` times the circle with the vertical
field. -/
theorem curl_relation :
    ∃ T T' : ClosedLink univ, T.1.2.1 = 1 ∧ T'.1.2.1 = 1 ∧
      (∀ j j' t, (T.1.2.2.2 j).1 t = (T'.1.2.2.2 j').1 t ∧ (T'.1.2.2.2 j').2 t = vertical) ∧
      CrossingCurlSkein.mk x v z T = ((x : R) * ↑v⁻¹) • CrossingCurlSkein.mk x v z T' := by
  have h : Braid.IsConfLoop (1 : Equiv.Perm (Fin 1)) (fun _ _ => 1) (fun _ _ => 0) :=
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ _ => one_pos,
      fun _ a b _ _ => Subsingleton.elim a b, fun _ _ => rfl, fun _ _ => rfl⟩
  have hα := AnnulusLoop.isTurning_stdTurning (1 : Equiv.Perm (Fin 1)) fun _ => 1
  have hf : ∀ k : Fin 1, ∃! c : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle (id c) k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves mem_interior_univ h hα hf⟩,
    ⟨_, AnnulusLoop.isSurfaceTangle_curves mem_interior_univ h hf⟩, rfl, rfl, fun j j' t => ?_, ?_⟩
  · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨rfl, rfl⟩
  · have hm := AnnulusLoop.single_turnedClass_add_single_mem (F := univ) (hF := mem_interior_univ)
      x v z h 0 0
    rw [← AnnulusLoop.turnedClass_eq_of_confHomotopic (Braid.ConfHomotopic.refl h) h h
        (AnnulusLoop.isTurning_stdTurning _ ((0 : Fin 1 → ℤ) + Pi.single 0 1))
        ((AnnulusLoop.isTurning_stdTurning _ 0).add (AnnulusLoop.isTurning_bumpTurning _ 0)),
      AnnulusLoop.turnedClass_eq_loopClass h _] at hm
    rw [← AnnulusLoop.mk_eq_loopClass h
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_curves mem_interior_univ h hf⟩)
        (AnnulusLoop.points_curves h hf)] at hm
    have e : ((0 : Fin 1 → ℤ) + Pi.single 0 1) = fun _ => 1 :=
      funext fun i => by simp [Subsingleton.elim i 0]
    simp only [e] at hm
    rw [← AnnulusLoop.mk_eq_turnedClass h hα
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves mem_interior_univ h hα hf⟩)
        (AnnulusLoop.points_turnedCurves h hα hf)] at hm
    rw [← sub_eq_zero, ← CrossingCurlSkein.proj_single, ← one_smul R (CrossingCurlSkein.mk x v z
        (⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves mem_interior_univ h hα hf⟩ :
          ClosedLink univ)), ← CrossingCurlSkein.proj_single, ← map_sub]
    exact CrossingCurlSkein.proj_eq_zero_iff.2 (Submodule.subset_span hm)

/-- A circle whose field makes one negative turn is `x⁻¹ v` times the circle with the vertical
field. -/
theorem curl_relation_negative :
    ∃ T T' : ClosedLink univ, T.1.2.1 = 1 ∧ T'.1.2.1 = 1 ∧
      (∀ j j' t, (T.1.2.2.2 j).1 t = (T'.1.2.2.2 j').1 t) ∧
      CrossingCurlSkein.mk x v z T = ((↑x⁻¹ : R) * v) • CrossingCurlSkein.mk x v z T' := by
  have h : Braid.IsConfLoop (1 : Equiv.Perm (Fin 1)) (fun _ _ => 1) (fun _ _ => 0) :=
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ _ => one_pos,
      fun _ a b _ _ => Subsingleton.elim a b, fun _ _ => rfl, fun _ _ => rfl⟩
  have hα := AnnulusLoop.isTurning_stdTurning (1 : Equiv.Perm (Fin 1)) fun _ => -1
  have hf : ∀ k : Fin 1, ∃! c : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle (id c) k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves mem_interior_univ h hα hf⟩,
    ⟨_, AnnulusLoop.isSurfaceTangle_curves mem_interior_univ h hf⟩, rfl, rfl, fun j j' t => ?_, ?_⟩
  · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · have e := CrossingCurlSkein.proj_turnedClass x v z (hF := mem_interior_univ) h hα
    rw [← AnnulusLoop.mk_eq_turnedClass h hα
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves mem_interior_univ h hα hf⟩)
        (AnnulusLoop.points_turnedCurves h hα hf),
      ← AnnulusLoop.mk_eq_loopClass h
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_curves mem_interior_univ h hf⟩)
        (AnnulusLoop.points_curves h hf),
      CrossingCurlSkein.proj_single, CrossingCurlSkein.proj_single, one_smul, one_smul] at e
    rw [e]
    simp [mul_comm]

/-- Isotopic tangles have one class. -/
theorem mk_eq_of_isotopic {F Qin Qout : Set ℂ} (L L' : {L // IsSurfaceTangle F Qin Qout L})
    (h : FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout) L L') :
    CrossingCurlSkein.mk x v z L = CrossingCurlSkein.mk x v z L' :=
  congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R))) (Quot.sound h)

/-- The classes of tangles span the skein. -/
theorem mk_spans (F Qin Qout : Set ℂ) :
    Submodule.span R (range (CrossingCurlSkein.mk (F := F) (Qin := Qin) (Qout := Qout) x v z)) =
      ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ a
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ (hf trivial) (hg trivial)
  | single q c =>
    obtain ⟨L, rfl⟩ := Quot.exists_rep q
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span (mem_range_self L))

/-- Beside a circle the two relations alone give a circle the value `(v⁻¹ - v) / z`. -/
theorem circle_beside_circle :
    ∃ T T' : ClosedLink univ,
      Quot.mk _ T = AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1) ∧
      Quot.mk _ T' = AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 2) ∧
      z • CrossingCurlSkein.mk x v z T' =
        ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z T := by
  obtain ⟨T, hT⟩ := Quot.exists_rep
    (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1))
  obtain ⟨T', hT'⟩ := Quot.exists_rep
    (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 2))
  have h := single_two_sub_single_one_mem x v z
  rw [← hT, ← hT'] at h
  refine ⟨T, T', hT, hT', sub_eq_zero.1 ?_⟩
  rw [← CrossingCurlSkein.proj_single, ← CrossingCurlSkein.proj_single, ← map_sub]
  exact CrossingCurlSkein.proj_eq_zero_iff.2 h

/-- Beside every closed braid with a strand a further straight strand, which is a circle without
crossings, is worth `(v⁻¹ - v) / z`. -/
theorem circle_beside_closed_braid {n : ℕ} (hn : 0 < n) (β : Braid.BraidGroup n) :
    ∃ T T' : ClosedLink univ,
      Quot.mk _ T = AnnulusLoop.braidClass mem_interior_univ β ∧
      Quot.mk _ T' = AnnulusLoop.braidClass mem_interior_univ (Braid.BraidGroup.inclSucc n β) ∧
      z • CrossingCurlSkein.mk x v z T' =
        ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z T := by
  obtain ⟨T, hT⟩ := Quot.exists_rep (AnnulusLoop.braidClass mem_interior_univ β)
  obtain ⟨T', hT'⟩ := Quot.exists_rep
    (AnnulusLoop.braidClass mem_interior_univ (Braid.BraidGroup.inclSucc n β))
  have h := CrossingCurlSkein.smul_proj_inclSucc x v z hn β
  rw [← hT, ← hT', CrossingCurlSkein.proj_single, CrossingCurlSkein.proj_single, one_smul,
    one_smul] at h
  exact ⟨T, T', hT, hT', h⟩

/-- A non-empty link of the plane is a power of `x v⁻¹` times a closed braid with a strand, so the
value of a circle reaches every non-empty link. -/
theorem nonempty_link_eq_closed_braid (L : ClosedLink univ) (hL : L.1.points ≠ ∅) :
    ∃ (n : ℕ) (β : Braid.BraidGroup n) (T : ClosedLink univ) (e : ℤ), 0 < n ∧
      Quot.mk _ T = AnnulusLoop.braidClass mem_interior_univ β ∧
      CrossingCurlSkein.mk x v z L =
        (((x * v⁻¹) ^ e : Rˣ) : R) • CrossingCurlSkein.mk x v z T := by
  obtain ⟨n, β, e, hn, h⟩ := CrossingCurlSkein.exists_closedBraid x v z L hL
  obtain ⟨T, hT⟩ := Quot.exists_rep (AnnulusLoop.braidClass mem_interior_univ β)
  rw [← hT, CrossingCurlSkein.proj_single, one_smul] at h
  exact ⟨n, β, T, e, hn, hT, h⟩

/-- For invertible `z` the framed Homfly polynomial `X` of the source is a linear form: it is `1`
on the empty link, `(v⁻¹ - v) / z` on the flat circle, and it gives every non-empty link as a
multiple of that circle. -/
theorem plane_value (hz : IsUnit z) :
    ∃ X : CrossingCurlSkein (univ : Set ℂ) x v z →ₗ[R] R,
      X (CrossingCurlSkein.mk x v z (ClosedLink.empty univ)) = 1 ∧
      z * X (CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩) = (↑v⁻¹ : R) - v ∧
      ∀ L : ClosedLink univ, L.1.points ≠ ∅ →
        ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z L =
          (z * X (CrossingCurlSkein.mk x v z L)) •
            CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩ := by
  let X := (planeValue (F := univ) x v hz).comp (CrossingCurlSkein.toClosedSkein univ x v z)
  let O : ClosedLink (univ : Set ℂ) := ⟨circle, isSurfaceTangle_circle⟩
  have hO : z * X (CrossingCurlSkein.mk x v z O) = (↑v⁻¹ : R) - v := by
    have h : z • ClosedSkein.mk x v z O =
        ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty univ) :=
      CrossingCurlSkein.smul_closedSkein_circle x v z
    simpa [X, CrossingCurlSkein.toClosedSkein_mk, planeValue_empty] using
      congrArg (planeValue x v hz) h
  refine ⟨X, planeValue_empty x v hz, hO, fun L hL => ?_⟩
  -- both links are multiples of the closed straight strand
  obtain ⟨a, ha⟩ := CrossingCurlSkein.exists_mk_eq_smul_strand x v z hz L hL
  obtain ⟨c, hc⟩ := CrossingCurlSkein.exists_mk_eq_smul_strand x v z hz O
    fun h => one_ne_zero ((points_eq_empty_iff _).1 h).2
  have hU : z * X (CrossingCurlSkein.proj univ x v z (Finsupp.single
      (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1)) 1)) =
      (↑v⁻¹ : R) - v := by
    simpa [X, planeValue_empty] using
      congrArg (planeValue x v hz) (CrossingCurlSkein.smul_toClosedSkein_strand x v z)
  rw [hc, map_smul, smul_eq_mul, mul_left_comm, hU] at hO
  rw [ha, map_smul, smul_eq_mul, mul_left_comm, hU, hc, smul_smul, smul_smul, mul_assoc,
    mul_comm _ c, hO, mul_comm]

/-- For invertible `z` exactly one relation separates the skein of the plane from
`Homfly.ClosedSkein`: the value of one circle alone. -/
theorem plane_closedSkein (hz : IsUnit z) :
    ∃ U : ClosedLink univ,
      Quot.mk _ U = AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1) ∧
      LinearMap.ker (CrossingCurlSkein.toClosedSkein (univ : Set ℂ) x v z) = Submodule.span R
        {((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z (ClosedLink.empty univ) -
          z • CrossingCurlSkein.mk x v z U} := by
  obtain ⟨U, hU⟩ := Quot.exists_rep
    (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1))
  have h := CrossingCurlSkein.ker_toClosedSkein_univ x v z hz
  rw [← hU, CrossingCurlSkein.proj_single, one_smul] at h
  exact ⟨U, hU, h⟩

/-- The empty link spans a free summand: one linear form is `1` on it and `0` on the other
links. -/
theorem empty_free (F : Set ℂ) :
    ∃ f : CrossingCurlSkein F x v z →ₗ[R] R,
      f (CrossingCurlSkein.mk x v z (ClosedLink.empty F)) = 1 ∧
        ∀ L : ClosedLink F, L.1.points ≠ ∅ → f (CrossingCurlSkein.mk x v z L) = 0 :=
  ⟨CrossingCurlSkein.emptyCoefficient F x v z,
    (CrossingCurlSkein.emptyCoefficient_mk F x v z _).trans
      (if_pos ((points_eq_empty_iff _).2 ⟨rfl, rfl⟩)),
    fun L h => (CrossingCurlSkein.emptyCoefficient_mk F x v z L).trans (if_neg h)⟩

/-- A circle alone does not have the value `(v⁻¹ - v) / z`, unless `v⁻¹ = v`. -/
theorem circle_alone (hv : (↑v⁻¹ : R) ≠ v) :
    z • CrossingCurlSkein.mk x v z (F := univ) ⟨circle, isSurfaceTangle_circle⟩ ≠
      ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z (ClosedLink.empty univ) := fun h => by
  obtain ⟨f, h1, h0⟩ := empty_free x v z (univ : Set ℂ)
  have hne : circle.points ≠ ∅ := fun hc => one_ne_zero ((points_eq_empty_iff _).1 hc).2
  have e := congrArg f h
  rw [map_smul, map_smul, h1, h0 _ hne, smul_zero, smul_eq_mul, mul_one] at e
  exact hv (sub_eq_zero.1 e.symm)

/-- Imposing the relations of the circles gives `Homfly.ClosedSkein`, class to class. -/
theorem exists_surjection_closedSkein (F : Set ℂ) :
    ∃ f : CrossingCurlSkein F x v z →ₗ[R] ClosedSkein F x v z, Function.Surjective f ∧
      (∀ L, f (CrossingCurlSkein.mk x v z L) = ClosedSkein.mk x v z L) ∧
      LinearMap.ker f = Submodule.span R
        {a | ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (T T' : ClosedLink F),
          IsChartIn (thickening F) φ ∧ ShowsPicture φ ∅ T ∧ ShowsPicture φ trivialCircle T' ∧
          AgreeOff φ T T' ∧ a = ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z T -
            z • CrossingCurlSkein.mk x v z T'} :=
  ⟨CrossingCurlSkein.toClosedSkein F x v z, CrossingCurlSkein.toClosedSkein_surjective F x v z,
    CrossingCurlSkein.toClosedSkein_mk F x v z, CrossingCurlSkein.ker_toClosedSkein F x v z⟩

/-- In the annulus the product of stacked diagrams passes to the quotient by the relations of the
circles, where it is `Homfly.Annulus.mul`: the algebra of the two relations maps onto the one in
which a circle alone is `(v⁻¹ - v) / z` times the empty diagram. -/
theorem exists_surjection_algebra :
    ∃ (μ : CrossingCurlSkein Annulus.region x v z →ₗ[R]
        CrossingCurlSkein Annulus.region x v z →ₗ[R] CrossingCurlSkein Annulus.region x v z)
      (f : CrossingCurlSkein Annulus.region x v z →ₗ[R] ClosedSkein Annulus.region x v z),
      (∀ D₁ D₂, μ (CrossingCurlSkein.mk x v z D₁) (CrossingCurlSkein.mk x v z D₂) =
        CrossingCurlSkein.mk x v z (Annulus.stack D₁ D₂)) ∧
      Function.Surjective f ∧
      (∀ D, f (CrossingCurlSkein.mk x v z D) = ClosedSkein.mk x v z D) ∧
      ∀ a b, f (μ a b) = Annulus.mul x v z (f a) (f b) := by
  refine ⟨CrossingCurlSkein.stackMap x v z, CrossingCurlSkein.toClosedSkein _ x v z,
    CrossingCurlSkein.stackMap_mk x v z, CrossingCurlSkein.toClosedSkein_surjective _ x v z,
    CrossingCurlSkein.toClosedSkein_mk _ x v z, fun a b => ?_⟩
  refine LinearMap.congr_fun₂ (f := (CrossingCurlSkein.stackMap x v z).compr₂
    (CrossingCurlSkein.toClosedSkein _ x v z)) (g := (Annulus.mul x v z).compl₁₂
    (CrossingCurlSkein.toClosedSkein _ x v z) (CrossingCurlSkein.toClosedSkein _ x v z)) ?_ a b
  refine LinearMap.ext_on (mk_spans x v z _ _ _) ?_
  rintro _ ⟨D₁, rfl⟩
  refine LinearMap.ext_on (mk_spans x v z _ _ _) ?_
  rintro _ ⟨D₂, rfl⟩
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, CrossingCurlSkein.stackMap_mk,
    CrossingCurlSkein.toClosedSkein_mk, Annulus.mul_mk]

/-- For `v = x` and `z = x⁻¹ - x` one linear form is `1` on every link. -/
theorem exists_augmentation (F : Set ℂ) (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) :
    ∃ f : CrossingCurlSkein F x v z →ₗ[R] R, ∀ L, f (CrossingCurlSkein.mk x v z L) = 1 :=
  let ⟨φ, hφ⟩ := exists_augmentationForm x v z F hv hz
  ⟨φ.comp (CrossingCurlSkein.toClosedSkein F x v z), hφ⟩

/-- For `z = v⁻¹ - v` one linear form takes every link to `(x v⁻¹)` to the power of its writhe, so
the handedness of the crossings and the direction of the curl fit together. -/
theorem exists_writhe_form (F : Set ℂ) (hz : z = (↑v⁻¹ : R) - v) :
    ∃ f : CrossingCurlSkein F x v z →ₗ[R] R,
      ∀ L, f (CrossingCurlSkein.mk x v z L) = (((x * v⁻¹) ^ L.1.writhe : Rˣ) : R) :=
  let ⟨φ, hφ⟩ := exists_writheForm x v hz
  ⟨φ.comp (CrossingCurlSkein.toClosedSkein F x v z), hφ⟩

/-- For `v = x` and `z = x⁻¹ - x` one linear form is `1` on every tangle, whatever the
distinguished points. -/
theorem exists_augmentation_tangles (F Qin Qout : Set ℂ) (hv : v = x)
    (hz : z = (↑x⁻¹ : R) - x) :
    ∃ f : CrossingCurlSkein F x v z Qin Qout →ₗ[R] R,
      ∀ L : {L // IsSurfaceTangle F Qin Qout L}, f (CrossingCurlSkein.mk x v z L) = 1 := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R fun _ => (1 : R))
    (Submodule.span_le.2 ?_), fun L =>
      (Finsupp.linearCombination_single R 1 _).trans (mul_one 1)⟩
  rintro w (⟨φ, Tp, Tm, Tz, -, -, -, -, -, -, rfl⟩ | ⟨φ, T, T', -, -, -, -, rfl⟩) <;>
    simp [hz, hv]

/-- The arcs run from all inputs to all outputs: where a tangle exists, both sets are finite,
equally large and disjoint. -/
theorem ends_of_tangle {F Qin Qout : Set ℂ} (L : {L // IsSurfaceTangle F Qin Qout L}) :
    Qin.Finite ∧ Qout.Finite ∧ Qin.ncard = L.1.1 ∧ Qout.ncard = L.1.1 ∧
      Disjoint Qin Qout := by
  obtain ⟨L, -, -, hinj, -, -, -, -, hi, ho, -⟩ := L
  have hon : Function.Injective onPlane := fun a b h =>
    Complex.ext (by simpa [onPlane] using congrArg (fun q => q 0) h)
      (by simpa [onPlane] using congrArg (fun q => q 1) h)
  have key : ∀ (Q : Set ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      range (fun i => (L.2.2.1 i).1 t) = onPlane '' Q → Q.Finite ∧ Q.ncard = L.1 := by
    intro Q t ht h
    refine ⟨Finite.of_finite_image (h ▸ finite_range _) hon.injOn, ?_⟩
    rw [← ncard_image_of_injective Q hon, ← h, ncard_range_of_injective fun i i' e =>
      (hinj i i' t ht t ht e).1, Nat.card_fin]
  obtain ⟨h₁, h₂⟩ := key Qin 0 (left_mem_Icc.2 zero_le_one) hi
  obtain ⟨h₃, h₄⟩ := key Qout 1 (right_mem_Icc.2 zero_le_one) ho
  refine ⟨h₁, h₃, h₂, h₄, disjoint_left.2 fun w hw hw' => ?_⟩
  obtain ⟨i, hi'⟩ := hi.symm.subset (mem_image_of_mem _ hw)
  obtain ⟨i', hi''⟩ := ho.symm.subset (mem_image_of_mem _ hw')
  exact zero_ne_one (hinj i i' 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    (hi'.trans hi''.symm)).2

/-- Unless the inputs and the outputs are as many and disjoint there are no tangles, so the skein
is zero: one output without an input spans nothing. -/
theorem subsingleton_of_unmatched (F Qin Qout : Set ℂ)
    (h : Qin.ncard ≠ Qout.ncard ∨ ¬ Disjoint Qin Qout) :
    Subsingleton (CrossingCurlSkein F x v z Qin Qout) := by
  have hE : range (CrossingCurlSkein.mk (F := F) (Qin := Qin) (Qout := Qout) x v z) = ∅ := by
    refine range_eq_empty_iff.2 ⟨fun L => ?_⟩
    obtain ⟨-, -, h₁, h₂, h₃⟩ := ends_of_tangle L
    exact h.elim (fun e => e (h₁.trans h₂.symm)) (fun e => e h₃)
  have h0 := mk_spans x v z F Qin Qout
  rw [hE, Submodule.span_empty] at h0
  exact ⟨fun a b => by
    have ha : a ∈ (⊥ : Submodule R _) := h0 ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule R _) := h0 ▸ Submodule.mem_top
    rw [(Submodule.mem_bot R).1 ha, (Submodule.mem_bot R).1 hb]⟩

open SurfaceSkeinSanity in
/-- In the disc with two inputs and two outputs on its boundary a positive crossing, the negative
one and the oriented smoothing satisfy the crossing relation. -/
theorem crossing_relation_tangles :
    (↑x⁻¹ : R) • CrossingCurlSkein.mk x v z posTangle -
        (x : R) • CrossingCurlSkein.mk x v z negTangle =
      z • CrossingCurlSkein.mk x v z smoothTangle := by
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine Or.inl ⟨id, posTangle, negTangle, smoothTangle, isChartIn_id, ?_, ?_, ?_,
    Strands.agreeOff _ _ rfl rfl, Strands.agreeOff _ _ rfl ?_, rfl⟩
  · refine Strands.showsPicture _ ?_
    ext q
    simp [crossStrands, positiveCrossing, overCurve_one, underCurve_one, Fin.exists_fin_two]
  · refine Strands.showsPicture _ ?_
    ext q
    simp [crossStrands, negativeCrossing, overCurve_neg_one, underCurve_neg_one,
      Fin.exists_fin_two]
  · refine Strands.showsPicture _ ?_
    ext q
    simp [smoothStrands, orientedSmoothing, Fin.exists_fin_two]
  · ext p
    simp only [crossStrands, smoothStrands, mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact or_comm

open SurfaceSkeinSanity in
/-- A strand across the disc with one positive curl is `x v⁻¹` times the straight strand. -/
theorem curl_relation_strand :
    CrossingCurlSkein.mk x v z (twistTangle 1) =
      ((x : R) * ↑v⁻¹) • CrossingCurlSkein.mk x v z (twistTangle 0) := by
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inr ⟨id, twistTangle 1, twistTangle 0, isChartIn_id,
    Strands.showsPicture _ (iUnion_const (twistedStrand 1)),
    Strands.showsPicture _ (iUnion_const (twistedStrand 0)), Strands.agreeOff _ _ rfl rfl, rfl⟩

open SurfaceSkeinSanity in
/-- A straight strand between two boundary points of the disc is not zero, nor is the smoothing of
a crossing. -/
theorem tangles_ne_zero [Nontrivial R] (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) :
    CrossingCurlSkein.mk x v z (twistTangle 0) ≠ 0 ∧
      CrossingCurlSkein.mk x v z smoothTangle ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_augmentation_tangles x v z disc oneIn oneOut hv hz
  obtain ⟨g, hg⟩ := exists_augmentation_tangles x v z disc ins outs hv hz
  exact ⟨fun h => one_ne_zero ((hf _).symm.trans ((congrArg f h).trans (map_zero f))),
    fun h => one_ne_zero ((hg _).symm.trans ((congrArg g h).trans (map_zero g)))⟩

open SurfaceSkeinSanity in
/-- The diameter pushed upwards has the class of the diameter. -/
theorem isotopic_bent_strand :
    CrossingCurlSkein.mk x v z (bentTangle 0 (by simp)) =
      CrossingCurlSkein.mk x v z (bentTangle 1 (by simp)) := by
  refine mk_eq_of_isotopic x v z _ _ ⟨1, 0, fun u _ t => overCurve u (12 * t - 6),
    fun _ _ _ => vertical, fun _ j => j.elim0, fun _ j => j.elim0,
    fun _ => ⟨?_, contDiff_const⟩, fun j => j.elim0, fun u hu => (bentTangle u hu).2, rfl, rfl⟩
  exact contDiff_vec (by fun_prop) contDiff_const
    (contDiff_fst.mul (Skein.contDiff_hill.comp (by fun_prop)))

/-- The framing is kept: for `x = 2`, `v = 1` and `z = 0` a circle with one turn of its parallel
differs from the flat circle. -/
theorem exists_framings_ne :
    ∃ T T' : ClosedLink univ, T.1.2.1 = 1 ∧ T'.1.2.1 = 1 ∧
      (∀ j j' t, (T.1.2.2.2 j).1 t = (T'.1.2.2.2 j').1 t) ∧
      CrossingCurlSkein.mk (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 T ≠
        CrossingCurlSkein.mk (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 T' := by
  obtain ⟨T, T', h₁, h₂, h₃, h⟩ := curl_relation (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
  obtain ⟨g, hg⟩ := exists_writheForm (F := (univ : Set ℂ)) (Units.mk0 (2 : ℚ) two_ne_zero) 1
    (z := (0 : ℚ)) (by simp)
  refine ⟨T, T', h₁, h₂, fun j j' t => (h₃ j j' t).1, fun e => ?_⟩
  have e' := congrArg (g.comp (CrossingCurlSkein.toClosedSkein _ _ _ _)) (e.symm.trans h)
  simp only [map_smul, LinearMap.comp_apply, CrossingCurlSkein.toClosedSkein_mk, hg] at e'
  simp at e'
  linarith [zpow_pos (two_pos (α := ℚ)) T'.1.writhe]

/-- With distinguished points on the boundary of a planar surface, imposing the relations of the
trivial loops gives `Homfly.SurfaceSkein`, class to class. -/
theorem exists_surjection_surfaceSkein (F Qin Qout : Set ℂ)
    (hF : Knot.IsPlanarSurface F ∨ F = univ) (hQ : Qin ∪ Qout ⊆ frontier F)
    (hd : Disjoint Qin Qout) :
    ∃ f : CrossingCurlSkein F x v z Qin Qout →ₗ[R] SurfaceSkein F Qin Qout hF hQ hd x v z,
      Function.Surjective f ∧
      (∀ L : {L // IsSurfaceTangle F Qin Qout L},
        f (CrossingCurlSkein.mk x v z L) = SurfaceSkein.mk hF hQ hd x v z L) ∧
      LinearMap.ker f = Submodule.span R
        {a | ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
            (T T' : {L // IsSurfaceTangle F Qin Qout L}),
          IsChartIn (thickening F) φ ∧ ShowsPicture φ ∅ T ∧ ShowsPicture φ trivialCircle T' ∧
          AgreeOff φ T T' ∧ a = ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z T -
            z • CrossingCurlSkein.mk x v z T'} := by
  let p : (Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) →₀ R) →ₗ[R]
      CrossingCurlSkein F x v z Qin Qout := Submodule.mkQ _
  let q : CrossingCurlSkein F x v z Qin Qout →ₗ[R] SurfaceSkein F Qin Qout hF hQ hd x v z :=
    Submodule.mapQ _ _ LinearMap.id (Submodule.span_mono subset_union_left)
  have hp : ∀ (L : {L // IsSurfaceTangle F Qin Qout L}) (c : R),
      p (Finsupp.single (Quot.mk _ L) c) = c • CrossingCurlSkein.mk x v z L := fun L c => by
    rw [← Finsupp.smul_single_one, map_smul]
    rfl
  refine ⟨q, fun a => ?_, fun L => rfl, le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)⟩
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ a
    exact ⟨p u, rfl⟩
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ a
    have hu : u ∈ Submodule.span R
        (skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z ∪
          loopRelators (thickening F) (IsSurfaceTangle F Qin Qout) v z) :=
      (Submodule.Quotient.mk_eq_zero _).1 ha
    refine Submodule.mem_comap.1
      ((Submodule.span_le (p := Submodule.comap p (Submodule.span R _))).2 ?_ hu)
    rintro w (hw | ⟨φ, T, T', h₁, h₂, h₃, h₄, rfl⟩)
    · rw [SetLike.mem_coe, Submodule.mem_comap]
      rw [show p w = 0 from (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hw)]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨φ, T, T', h₁, h₂, h₃, h₄, by rw [map_sub, hp, hp]⟩
  · rintro _ ⟨φ, T, T', h₁, h₂, h₃, h₄, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hp, ← hp, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span (Or.inr ⟨φ, T, T', h₁, h₂, h₃, h₄, rfl⟩))

/-- The relation of a null-homotopic loop, Fig. 3 of the source: over a connected surface whose
distinguished points lie on its boundary, a small circle `O` beside any diagram `D` with a point
satisfies `z (D ⊔ O) = (v⁻¹ - v) D` by the two relations alone. -/
theorem circle_beside_nonempty {F Qin Qout : Set ℂ} (hF : IsPreconnected (interior F))
    (hQ : Disjoint (Qin ∪ Qout) (interior F))
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D D' : {L // IsSurfaceTangle F Qin Qout L}) (hφ : IsChartIn (thickening F) φ)
    (h₀ : ShowsPicture φ ∅ D) (h₁ : ShowsPicture φ trivialCircle D') (hag : AgreeOff φ D D')
    (hD : D.1.points ≠ ∅) :
    z • CrossingCurlSkein.mk x v z D' = ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z D :=
  RefinedNotions.CrossingCurl.smul_mk_circle x v z hF hQ hφ h₀ h₁ hag hD

/-- With distinguished points on the boundary of a connected surface the relations of the circles
follow: the skein is `Homfly.SurfaceSkein`, class to class. -/
theorem equiv_surfaceSkein {F Qin Qout : Set ℂ} (hF : Knot.IsPlanarSurface F ∨ F = univ)
    (hQ : Qin ∪ Qout ⊆ frontier F) (hd : Disjoint Qin Qout) (hi : IsPreconnected (interior F))
    (hne : (Qin ∪ Qout).Nonempty) :
    ∃ e : CrossingCurlSkein F x v z Qin Qout ≃ₗ[R] SurfaceSkein F Qin Qout hF hQ hd x v z,
      ∀ L, e (CrossingCurlSkein.mk x v z L) = SurfaceSkein.mk hF hQ hd x v z L :=
  RefinedNotions.CrossingCurl.exists_equiv_surfaceSkein x v z hF hQ hd hi hne

/-- Without distinguished points one relation is missing, that of one small circle `O` alone: over a
connected surface it leads to `Homfly.ClosedSkein`. -/
theorem ker_toClosedSkein {F : Set ℂ} (hF : IsPreconnected (interior F))
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {O : ClosedLink F}
    (hφ : IsChartIn (thickening F) φ) (hO : ShowsPicture φ trivialCircle O)
    (ha : AgreeOff φ (ClosedLink.empty F) O) :
    LinearMap.ker (CrossingCurlSkein.toClosedSkein F x v z) = Submodule.span R
      {((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z (ClosedLink.empty F) -
        z • CrossingCurlSkein.mk x v z O} :=
  RefinedNotions.CrossingCurl.ker_toClosedSkein x v z hF hφ hO ha

/-- The skein of the plane: for invertible `z` it is free on the empty diagram and the flat
circle, so the two relations fix every diagram up to the value of the circle alone. -/
theorem plane_basis (hz : IsUnit z) :
    ∃ e : CrossingCurlSkein (univ : Set ℂ) x v z ≃ₗ[R] R × R,
      e (CrossingCurlSkein.mk x v z (ClosedLink.empty univ)) = (1, 0) ∧
      e (CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩) = (0, 1) :=
  FurtherTheory.CrossingCurl.exists_planeBasis x v hz

/-- The source's normalisation of `X` fixes it: for invertible `z` one linear form alone is `1` on
the empty diagram and `(v⁻¹ - v) / z` on the flat circle, and dividing by that one value leaves
the scalars, each diagram `D` being `X(D)` times the empty one. -/
theorem plane_normalised (hz : IsUnit z) :
    ∃ X : CrossingCurlSkein (univ : Set ℂ) x v z →ₗ[R] R,
      X (CrossingCurlSkein.mk x v z (ClosedLink.empty univ)) = 1 ∧
      z * X (CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩) = (↑v⁻¹ : R) - v ∧
      (∀ Y : CrossingCurlSkein (univ : Set ℂ) x v z →ₗ[R] R,
        Y (CrossingCurlSkein.mk x v z (ClosedLink.empty univ)) = 1 →
        z * Y (CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩) = (↑v⁻¹ : R) - v →
        Y = X) ∧
      ∀ L : ClosedLink univ, CrossingCurlSkein.mk x v z L -
          X (CrossingCurlSkein.mk x v z L) • CrossingCurlSkein.mk x v z (ClosedLink.empty univ) ∈
        Submodule.span R {((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z (ClosedLink.empty univ) -
          z • CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩} := by
  obtain ⟨e, hE, hC⟩ := plane_basis x v z hz
  let w : R := ↑hz.unit⁻¹ * ((↑v⁻¹ : R) - v)
  have hw : z * w = (↑v⁻¹ : R) - v := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  let X : CrossingCurlSkein (univ : Set ℂ) x v z →ₗ[R] R :=
    ((LinearMap.fst R R R) + w • LinearMap.snd R R R).comp e.toLinearMap
  refine ⟨X, by simp [X, hE], by simp [X, hC, hw], fun Y h₁ h₂ => ?_, fun L => ?_⟩
  · refine LinearMap.ext fun a => ?_
    have ha : a = (e a).1 • CrossingCurlSkein.mk x v z (ClosedLink.empty univ) +
        (e a).2 • CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩ :=
      e.injective (by simp [hE, hC])
    have h3 : Y (CrossingCurlSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩) = w :=
      hz.mul_left_cancel (h₂.trans hw.symm)
    rw [ha]
    simp [X, hE, hC, h₁, h3, mul_comm]
  · refine Submodule.mem_span_singleton.2
      ⟨-(↑hz.unit⁻¹ * (e (CrossingCurlSkein.mk x v z L)).2), e.injective (Prod.ext ?_ ?_)⟩
    · simp [X, hE, hC, w]
      ring
    · simp [X, hE, hC]
      rw [mul_comm, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- The flat circle alone, for `v = 2` and `z = 1` over `ℚ`, where `(v⁻¹ - v) / z` is `-3 / 2`: the
two relations make it no multiple of the empty diagram, and the relations of the circles, which
`Homfly.ClosedSkein` has as well, make it `-3 / 2` times the empty diagram. -/
theorem flat_circle_alone :
    (∀ c : ℚ, CrossingCurlSkein.mk (F := univ) 1 (Units.mk0 2 two_ne_zero) (1 : ℚ)
        ⟨circle, isSurfaceTangle_circle⟩ ≠
      c • CrossingCurlSkein.mk 1 (Units.mk0 2 two_ne_zero) 1 (ClosedLink.empty univ)) ∧
      ClosedSkein.mk (F := univ) 1 (Units.mk0 2 two_ne_zero) (1 : ℚ)
          ⟨circle, isSurfaceTangle_circle⟩ =
        (-3 / 2 : ℚ) • ClosedSkein.mk 1 (Units.mk0 2 two_ne_zero) 1 (ClosedLink.empty univ) := by
  refine ⟨fun c h => ?_, ?_⟩
  · obtain ⟨e, hE, hC⟩ := plane_basis (1 : ℚˣ) (Units.mk0 2 two_ne_zero) 1 isUnit_one
    simpa [hE, hC] using congrArg e h
  · have h := CrossingCurlSkein.smul_closedSkein_circle (1 : ℚˣ) (Units.mk0 2 two_ne_zero) 1
    rw [one_smul] at h
    rw [h]
    congr 1
    norm_num

open SurfaceSkeinSanity in
/-- The null-homotopic loop as Morton–Manchón draw it, beside a strand with its ends on the
boundary: beside the diameter of the disc there is room for a trivial circle, and the two relations
alone give it the value `(v⁻¹ - v) / z`, over every ring. -/
theorem circle_beside_strand :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T : {L // IsSurfaceTangle disc oneIn oneOut L}), IsChartIn (thickening disc) φ ∧
        ShowsPicture φ ∅ (twistTangle 0).1 ∧ ShowsPicture φ trivialCircle T.1 ∧
        AgreeOff φ (twistTangle 0).1 T.1 ∧
        z • CrossingCurlSkein.mk x v z T =
          ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z (twistTangle 0) := by
  have hd : Disjoint (twistTangle 0).1.ends (id '' Skein.standardBall) := by
    rw [FramedCurves.ends, (twistTangle 0).2.2.2.2.2.2.2.2.1, (twistTangle 0).2.2.2.2.2.2.2.2.2.1,
      oneIn_eq, oneOut_eq, image_id, disjoint_left]
    rintro _ (⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩) h <;> have := h 0 <;> norm_num [onPlane] at this
  obtain ⟨φ, T, hφ, h⟩ := SmallCircle.exists_circle_beside x v z (twistTangle 0) isChartIn_id
    (Strands.showsPicture _ (iUnion_const (twistedStrand 0))) hd
  exact ⟨φ, T, ⟨hφ.1, hφ.2.trans ((image_mono interior_subset).trans isChartIn_id.2)⟩, h⟩

/-- Over a surface without interior points there is only the empty diagram, so the skein is the
ring. -/
theorem skein_empty_surface :
    ∃ e : CrossingCurlSkein (∅ : Set ℂ) x v z ≃ₗ[R] R,
      e (CrossingCurlSkein.mk x v z (ClosedLink.empty ∅)) = 1 := by
  have only : ∀ L : ClosedLink (∅ : Set ℂ), L = ClosedLink.empty ∅ := by
    rintro ⟨⟨m, n, A, C⟩, hL⟩
    obtain rfl : m = 0 := IsEmbeddingFamily.arcs_eq_zero hL
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => by
      simpa [thickening] using hL.2.2.2.2.2.2.1 ⟨0, hn⟩ 0
    exact Subtype.ext (by simp [ClosedLink.empty, Subsingleton.elim A Fin.elim0,
      Subsingleton.elim C Fin.elim0])
  obtain ⟨f, hf, -⟩ := empty_free x v z (∅ : Set ℂ)
  refine ⟨LinearEquiv.ofLinearMap f
    (LinearMap.toSpanSingleton R _ (CrossingCurlSkein.mk x v z (ClosedLink.empty ∅)))
    (LinearMap.ext_ring (by simp [hf])) (LinearMap.ext fun a => ?_), hf⟩
  induction a using CrossingCurlSkein.induction_mk with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r D => simp [only D, hf]

/-- The wiring of a surface into a larger one without a further diagram is linear: every diagram
goes to the same diagram. -/
theorem exists_inclusion_map {F F' : Set ℂ} (h : F ⊆ F') (Qin Qout : Set ℂ) :
    ∃ f : CrossingCurlSkein F x v z Qin Qout →ₗ[R] CrossingCurlSkein F' x v z Qin Qout,
      ∀ (L : {L // IsSurfaceTangle F Qin Qout L}) (L' : {L // IsSurfaceTangle F' Qin Qout L}),
        L'.1 = L.1 → f (CrossingCurlSkein.mk x v z L) = CrossingCurlSkein.mk x v z L' := by
  have hU : thickening F ⊆ thickening F' := preimage_mono (interior_mono h)
  have hA : ∀ {L : FramedCurves}, IsSurfaceTangle F Qin Qout L → IsSurfaceTangle F' Qin Qout L :=
    fun ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ =>
      ⟨a₁, a₂, a₃, a₄, a₅, fun i t ht => hU (a₆ i t ht), fun j t => hU (a₇ j t), a₈, a₉, a₁₀⟩
  let ι : Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) →
      Quot (FramedCurves.Isotopic (IsSurfaceTangle F' Qin Qout)) :=
    Quot.map (fun L => ⟨L.1, hA L.2⟩) fun L L' ⟨m, n, a, af, c, cf, h₁, h₂, h₃, h₄, h₅⟩ =>
      ⟨m, n, a, af, c, cf, h₁, h₂, fun u hu => hA (h₃ u hu), h₄, h₅⟩
  refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain R R ι) (Submodule.span_le.2 fun w hw => ?_),
    fun L L' he => ?_⟩
  · refine Submodule.subset_span ?_
    rcases hw with ⟨φ, Tp, Tm, Tz, hφ, h₁, h₂, h₃, h₄, h₅, rfl⟩ | ⟨φ, T, T', hφ, h₁, h₂, h₃, rfl⟩
    · exact Or.inl ⟨φ, ⟨Tp.1, hA Tp.2⟩, ⟨Tm.1, hA Tm.2⟩, ⟨Tz.1, hA Tz.2⟩, ⟨hφ.1, hφ.2.trans hU⟩,
        h₁, h₂, h₃, h₄, h₅, by simp only [map_sub, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single]; rfl⟩
    · exact Or.inr ⟨φ, ⟨T.1, hA T.2⟩, ⟨T'.1, hA T'.2⟩, ⟨hφ.1, hφ.2.trans hU⟩,
        h₁, h₂, h₃, by simp only [map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl⟩
  · obtain rfl : L' = ⟨L.1, hA L.2⟩ := Subtype.ext he
    show Submodule.Quotient.mk (Finsupp.mapDomain ι _) = _
    rw [Finsupp.mapDomain_single]
    rfl

/-- The hole of the annulus is seen: at `x = 1`, `v = 2` and `z = 3 / 2` over `ℚ` the core is no
combination of the empty diagram and a small circle that bounds a disc in the annulus. -/
theorem core_not_contractible :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (O : ClosedLink Annulus.region),
      IsChartIn (thickening Annulus.region) φ ∧ ShowsPicture φ trivialCircle O ∧
      AgreeOff φ (ClosedLink.empty Annulus.region) O ∧
      ∀ a b : ℚ,
        CrossingCurlSkein.mk (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2 : ℚ) Annulus.coreCircle ≠
          a • CrossingCurlSkein.mk 1 (Units.mk0 2 two_ne_zero) (3 / 2)
              (ClosedLink.empty Annulus.region) +
            b • CrossingCurlSkein.mk 1 (Units.mk0 2 two_ne_zero) (3 / 2) O :=
  FurtherTheory.CrossingCurl.exists_smallCircle

end

end Homfly.CrossingCurlSkeinSanity

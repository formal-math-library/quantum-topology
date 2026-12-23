import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.Models.Disc.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.CylinderCohomology
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Opposite
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.KernelBases
import Canon.Lemmas.FurtherNotions.BVBFV.MixedSurface

/-!
# Tests for residual bases and Feynman rules

* On the interval whose two ends carry the `B`-representation the classes of the constant one and
  of the length form are dual bases. Its Feynman rules have one pair of residual coordinates, the
  forms `χ = 1` and `χ* = dt`, and the propagator `η (x, y) = y - [x ≤ y]`.
* The number of coordinates in each degree: the cylinder over a point with its ends in either
  representation; the cylinder over any closed manifold with one end in each, where there is none;
  the disc with its circle in either representation, where the degrees are two and zero.
* Every polarised manifold has dual bases, and the second is determined by the first. The
  coordinates of a class are its integrals against the dual representatives.
* On a surface with two circles in the `A`-representation there is a coordinate of form degree one,
  for which the order of the two representatives matters.
* The derivative of the propagator is the sum of the products of the representatives.
-/

noncomputable section

namespace BVBFV.FeynmanDataSanity

open scoped Manifold ContDiff
open Module Manifold IntervalModel

set_option maxSynthPendingDepth 3

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}

/-- The residual coordinates of the interval. -/
def intervalBases : ResidualBases gauge where
  rank := rankA
  basisA := basisA
  basisB := basisB
  duality := duality_basis

/-- There is one coordinate, of form degree zero. -/
theorem interval_coordinates :
    Fintype.card intervalBases.gaugeData.Res = 1 ∧ ∀ r, intervalBases.gaugeData.deg r = 0 := by
  refine ⟨(Fintype.card_sigma).trans ?_, fun ⟨p, i⟩ => ?_⟩
  · show ∑ p : Fin (0 + 2), Fintype.card (Fin (rankA p)) = 1
    simp only [Fintype.card_fin]
    rfl
  · fin_cases p
    · rfl
    · exact (show Fin 0 from i).elim0

/-- The two representatives of the interval are the constant one and the length form. -/
theorem interval_chi (i : Fin 1) :
    intervalBases.gaugeData.chi ⟨(0 : Fin 2), i⟩ = constantOne.1.1 ∧
      intervalBases.gaugeData.chiDual ⟨(0 : Fin 2), i⟩ = lengthForm.1.1 :=
  ⟨congrArg (fun α : free.closedA 0 => α.1.1) (repA_basisA_zero i),
    congrArg (fun β : free.closedB 1 => β.1.1) (repB_basisB_zero i)⟩

/-- The propagator is `y` below the diagonal and `y - 1` above it. -/
theorem interval_eta (x y : free.M) :
    intervalBases.gaugeData.eta (x, y) ![] = pos y - if pos y < pos x then 0 else 1 := rfl

/-- The boundary is the two ends and none of it is in the `A`-representation. -/
theorem interval_boundary :
    intervalBases.gaugeData.incl = free.incl ∧ intervalBases.gaugeData.aPart = ∅ := ⟨rfl, rfl⟩

/-- Dual bases pair to one. -/
theorem interval_pairing (c : ResidualBases gauge) (i : Fin (c.rank 0)) :
    free.wedgeIntegral (gauge.repB _ (c.basisB 0 i)).1.1 (gauge.repA _ (c.basisA 0 i)).1.1 = 1 :=
  (c.duality 0 i i).trans (if_pos rfl)

/-- The bases are not independent of each other: doubling both is not dual. -/
theorem not_dual_doubled (c : ResidualBases gauge) (i : Fin (c.rank 0)) :
    ¬ ∃ c' : ResidualBases gauge, ∃ j : Fin (c'.rank 0),
      c'.basisA 0 j = (2 : ℝ) • c.basisA 0 i ∧ c'.basisB 0 j = (2 : ℝ) • c.basisB 0 i := by
  rintro ⟨c', j, hA, hB⟩
  have h := c'.duality 0 j j
  rw [hA, hB, if_pos rfl] at h
  have hone := interval_pairing c i
  obtain ⟨Φ, hΦ⟩ := free.exists_cohomologyPairing 0 1
  have e : ∀ (x : free.cohomologyA 0) (y : free.cohomologyB 1),
      free.wedgeIntegral (gauge.repB 1 y).1.1 (gauge.repA 0 x).1.1 = Φ y x := fun x y => by
    rw [← hΦ, gauge.classA_repA, gauge.classB_repB]
  have h' : Φ ((2 : ℝ) • c.basisB 0 i) ((2 : ℝ) • c.basisA 0 i) = 1 := (e _ _).symm.trans h
  have hone' : Φ (c.basisB 0 i) (c.basisA 0 i) = 1 := (e _ _).symm.trans hone
  have h2 : Φ ((2 : ℝ) • c.basisB 0 i) ((2 : ℝ) • c.basisA 0 i) = 2 * (2 * 1) :=
    ((Φ _).map_smul _ _).trans (congrArg ((2 : ℝ) • ·)
      ((LinearMap.congr_fun (Φ.map_smul _ _) _).trans (congrArg ((2 : ℝ) • ·) hone')))
  rw [h'] at h2
  norm_num at h2

/-- The coordinates are as many as the classes relative to either part. -/
theorem rank_eq (c : ResidualBases gf) (p : Fin (n + 2)) :
    c.rank p = finrank ℝ (P.cohomologyA p) ∧ c.rank p = finrank ℝ (P.cohomologyB (n + 1 - p)) :=
  ⟨((finrank_eq_card_basis (c.basisA p)).trans (Fintype.card_fin _)).symm,
    ((finrank_eq_card_basis (c.basisB p)).trans (Fintype.card_fin _)).symm⟩

/-- The integrals of products of representatives are a bilinear form on classes. -/
theorem exists_pairing (gf : GaugeFixing P) (p : ℕ) :
    ∃ Φ : P.cohomologyB (n + 1 - p) →ₗ[ℝ] P.cohomologyA p →ₗ[ℝ] ℝ,
      ∀ y x, P.wedgeIntegral (gf.repB _ y).1.1 (gf.repA _ x).1.1 = Φ y x := by
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing p (n + 1 - p)
  exact ⟨Φ, fun y x => by rw [← hΦ, gf.classA_repA, gf.classB_repB]⟩

/-- **The representatives do not matter**: bases that are dual for one gauge fixing are dual for
every other one of the same manifold. -/
theorem duality_of_gaugeFixing (c : ResidualBases gf) (gf' : GaugeFixing P) (p : Fin (n + 2))
    (i j : Fin (c.rank p)) :
    P.wedgeIntegral (gf'.repB _ (c.basisB p i)).1.1 (gf'.repA _ (c.basisA p j)).1.1 =
      if i = j then 1 else 0 := by
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing p (n + 1 - p)
  rw [← c.duality p i j, ← hΦ, ← hΦ, gf.classA_repA, gf.classB_repB, gf'.classA_repA,
    gf'.classB_repB]

/-- **Every polarised manifold has dual bases of residual fields.** -/
theorem exists_residualBases (P : PolarisedManifold n) :
    ∃ gf : GaugeFixing P, Nonempty (ResidualBases gf) := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨r, eA, eB, h⟩ := P.exists_dualBases gf.classA_repA gf.classB_repB
  exact ⟨gf, ⟨⟨r, eA, eB, h⟩⟩⟩

/-- **The coordinates `zⁱ` of a class are its integrals against the `χⁱ`**, and the coordinates
`z⁺ᵢ` are the integrals against the `χᵢ`. -/
theorem repr_eq (c : ResidualBases gf) (p : Fin (n + 2)) (i : Fin (c.rank p)) :
    (∀ x, (c.basisA p).repr x i =
      P.wedgeIntegral (c.gaugeData.chiDual ⟨p, i⟩) (gf.repA _ x).1.1) ∧
    ∀ y, (c.basisB p).repr y i =
      P.wedgeIntegral (gf.repB _ y).1.1 (c.gaugeData.chi ⟨p, i⟩) := by
  obtain ⟨Φ, hΦ⟩ := exists_pairing gf p
  have hd : ∀ i j, Φ (c.basisB p i) (c.basisA p j) = if i = j then 1 else 0 := fun i j =>
    (hΦ _ _).symm.trans (c.duality p i j)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine (LinearMap.congr_fun ((c.basisA p).ext (f₁ := (c.basisA p).coord i)
      (f₂ := Φ (c.basisB p i)) fun j => ?_) x).trans (hΦ _ _).symm
    rw [hd, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  · refine (LinearMap.congr_fun ((c.basisB p).ext (f₁ := (c.basisB p).coord i)
      (f₂ := Φ.flip (c.basisA p i)) fun j => ?_) y).trans (hΦ _ _).symm
    rw [LinearMap.flip_apply, hd, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

/-- **The dual basis is determined by the first one.** -/
theorem basisB_eq (c c' : ResidualBases gf) (p : Fin (n + 2)) (σ : Fin (c.rank p) ≃ Fin (c'.rank p))
    (h : ∀ i, c'.basisA p (σ i) = c.basisA p i) (i : Fin (c.rank p)) :
    c'.basisB p (σ i) = c.basisB p i := by
  refine (c'.basisB p).ext_elem fun j => ?_
  obtain ⟨j, rfl⟩ := σ.surjective j
  rw [(repr_eq c' p _).2, (repr_eq c' p _).2]
  show P.wedgeIntegral (gf.repB _ (c'.basisB p (σ i))).1.1 (gf.repA _ (c'.basisA p (σ j))).1.1 =
    P.wedgeIntegral (gf.repB _ (c.basisB p i)).1.1 (gf.repA _ (c'.basisA p (σ j))).1.1
  rw [c'.duality, h, c.duality]
  exact if_congr σ.injective.eq_iff rfl rfl

/-- **With the two parts of the boundary exchanged, degree `p` becomes degree `d - p`.** -/
theorem rank_opposite (c : ResidualBases gf) {gf' : GaugeFixing P.opposite}
    (c' : ResidualBases gf') (p : Fin (n + 2)) : c'.rank p = c.rank p.rev := by
  refine (rank_eq c' p).1.trans (Eq.trans ?_ (rank_eq c p.rev).2.symm)
  show finrank ℝ (P.cohomologyB p) = finrank ℝ (P.cohomologyB (n + 1 - p.rev))
  rw [show n + 1 - (p.rev : ℕ) = p by rw [Fin.val_rev]; omega]

/-- The coordinates of one degree are as many as the elements of any basis of classes. -/
theorem rank_eq_of_basis (c : ResidualBases gf) (p : Fin (n + 2)) {k : ℕ}
    (e : Basis (Fin k) ℝ (P.cohomologyA p)) : c.rank p = k :=
  (rank_eq c p).1.trans ((finrank_eq_card_basis e).trans (Fintype.card_fin k))

/-- **The cylinder over a point**: with both ends in the `A`-representation there is one residual
coordinate, of form degree one, with both ends in the `B`-representation one of form degree zero. -/
theorem rank_interval :
    (∀ (gf : GaugeFixing IntervalEdge.both) (c : ResidualBases gf), c.rank = ![0, 1]) ∧
      ∀ (gf : GaugeFixing IntervalEdge.none) (c : ResidualBases gf), c.rank = ![1, 0] := by
  refine ⟨fun gf c => funext fun p => ?_, fun gf c => funext fun p => ?_⟩
  · refine (rank_eq_of_basis c p (IntervalEdge.basesBoth one_ne_zero p)).trans ?_
    fin_cases p <;> rfl
  · refine (rank_eq_of_basis c p (IntervalEdge.basesNone one_ne_zero p)).trans ?_
    fin_cases p <;> rfl

/-- **With one end in either representation there are no residual fields.** -/
theorem isEmpty_res_mixed {gf : GaugeFixing IntervalEdge.mixed} (c : ResidualBases gf) :
    IsEmpty c.gaugeData.Res :=
  ⟨fun r => (Fin.cast (rank_eq_of_basis c r.1 (IntervalEdge.basesOne r.1)) r.2).elim0⟩

/-- **The cylinder over a closed manifold has no residual fields** when its incoming end is in the
`A`-representation and its outgoing end in the `B`-representation. -/
theorem isEmpty_res_cylinder [NeZero n] (X : BordismB.ClosedOrientedManifold n)
    {gf : GaugeFixing (ofBordism (BordismB.cylinder X))} (c : ResidualBases gf) :
    IsEmpty c.gaugeData.Res :=
  ⟨fun r => (c.basisA r.1).ne_zero r.2
    (@Subsingleton.elim _ (subsingleton_cohomology_cylinder X r.1).1 _ _)⟩

/-- **The two choices for a connected boundary differ**: the disc with its circle in the
`A`-representation has one residual coordinate, of form degree two, and in the `B`-representation
one of form degree zero. -/
theorem rank_disc {gf : GaugeFixing ClosedDisc.disc} (c : ResidualBases gf)
    {gf' : GaugeFixing ClosedDisc.disc.opposite} (c' : ResidualBases gf') :
    c.rank = ![0, 0, 1] ∧ c'.rank = ![1, 0, 0] := by
  have h : c.rank = ![0, 0, 1] := funext fun p => by
    exact (rank_eq_of_basis c p (ClosedDisc.basisA p)).trans rfl
  refine ⟨h, funext fun p => ?_⟩
  rw [rank_opposite c c', h]
  fin_cases p <;> rfl

/-- **In the other order the integral is `(-1)^(p(d-p))`.** -/
theorem integral_chi_chiDual (c : ResidualBases gf) (r : c.gaugeData.Res) :
    P.wedgeIntegral (c.gaugeData.chi r) (c.gaugeData.chiDual r) =
      (-1) ^ ((r.1 : ℕ) * (n + 1 - r.1)) := by
  have h : (r.1 : ℕ) + (n + 1 - r.1) = n + 1 := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 r.1.2)
  rw [PolarisedManifold.wedgeIntegral, LocalCohomology.wedgeForms_comm]
  refine (LocalCohomology.integral_smul_form _ _ _
    (h.trans finrank_euclideanSpace_fin.symm)).trans ((congrArg (_ * ·) ?_).trans (mul_one _))
  exact (LocalCohomology.integral_castForm _ _ _).trans
    ((c.duality r.1 r.2 r.2).trans (if_pos rfl))

/-- **On a surface with two circles in the `A`-representation the order matters**: there is a
coordinate of form degree one, and `∫ χ ∧ χ* = -1`. -/
theorem exists_integral_chi_chiDual_neg : ∃ (gf : GaugeFixing FurtherNotions.BVBFV.MixedSurface.surface)
    (c : ResidualBases gf) (r : c.gaugeData.Res), c.gaugeData.deg r = 1 ∧
      PolarisedManifold.wedgeIntegral _ (c.gaugeData.chi r) (c.gaugeData.chiDual r) = -1 := by
  obtain ⟨gf, ⟨c⟩⟩ := exists_residualBases FurtherNotions.BVBFV.MixedSurface.surface
  have h : 0 < c.rank 1 := by
    have := FurtherNotions.BVBFV.MixedSurface.surface.finiteDimensional_cohomologyA 1
    rw [(rank_eq c 1).1]
    exact finrank_pos (M := FurtherNotions.BVBFV.MixedSurface.surface.cohomologyA 1)
  refine ⟨gf, c, ⟨1, ⟨0, h⟩⟩, rfl, (integral_chi_chiDual c _).trans ?_⟩
  norm_num

/-- **On the interval the coordinate dual to the constant one is the length form.** -/
theorem interval_chiDual (c : ResidualBases gauge) (i : Fin (c.rank 0))
    (h : c.basisA 0 i = free.classA 0 constantOne) :
    c.gaugeData.chiDual ⟨(0 : Fin 2), i⟩ = lengthForm.1.1 := by
  have hr : c.rank 0 = 1 := rank_eq_of_basis c 0 (basisA 0)
  let σ : Fin (c.rank 0) ≃ Fin (intervalBases.rank 0) := finCongr hr
  have : Subsingleton (Fin (intervalBases.rank 0)) := inferInstanceAs (Subsingleton (Fin 1))
  have h' : ∀ j, intervalBases.basisA 0 (σ j) = c.basisA 0 j := fun j => by
    rw [σ.injective (Subsingleton.elim (σ j) (σ i)), h, ← repA_basisA_zero (σ i)]
    exact (classA_repA 0 _).symm
  show (gauge.repB _ (c.basisB 0 i)).1.1 = _
  rw [← basisB_eq c intervalBases 0 σ h' i]
  exact (interval_chi (σ i)).2

/-- The forms of the Feynman rules are orthonormal: `∫ χ* ∧ χ = 1` in every degree. -/
theorem integral_chiDual_chi (c : ResidualBases gf) (r : c.gaugeData.Res) :
    P.wedgeIntegral (c.gaugeData.chiDual r) (c.gaugeData.chi r) = 1 :=
  (c.duality r.1 r.2 r.2).trans (if_pos rfl)

/-- Two coordinates of one degree are orthogonal. -/
theorem integral_chiDual_chi_of_ne (c : ResidualBases gf) (p : Fin (n + 2))
    {i j : Fin (c.rank p)} (h : i ≠ j) :
    P.wedgeIntegral (c.gaugeData.chiDual ⟨p, i⟩) (c.gaugeData.chi ⟨p, j⟩) = 0 :=
  (c.duality p i j).trans (if_neg h)

/-- The representatives are closed and vanish on the parts where the fields are prescribed. -/
theorem chi_closed (c : ResidualBases gf) (r : c.gaugeData.Res) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (c.gaugeData.chi r) = 0 ∧
      (∀ z ∈ c.gaugeData.aPart,
        Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) c.gaugeData.incl (c.gaugeData.chi r) z = 0) ∧
      ∀ z, z ∉ c.gaugeData.aPart →
        Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) c.gaugeData.incl (c.gaugeData.chiDual r) z = 0 :=
  ⟨LinearMap.mem_ker.1 (gf.repA _ (c.basisA r.1 r.2)).2,
    (gf.repA _ (c.basisA r.1 r.2)).1.2.2, fun z hz => (gf.repB _ (c.basisB r.1 r.2)).1.2.2 z hz⟩

/-- The forms enter with the propagator of the gauge fixing. -/
theorem isPropagator_eta (c : ResidualBases gf) :
    IsPropagator P gf.repA gf.repB c.gaugeData.eta :=
  gf.isPropagator

/-- A form degree is at most the dimension. -/
theorem deg_le (c : ResidualBases gf) (r : c.gaugeData.Res) : c.gaugeData.deg r ≤ n + 1 :=
  Nat.lt_succ_iff.1 r.1.2

/-- **The derivative of the propagator** is the sum over the coordinates of the products of the two
representatives, with signs. -/
theorem extDeriv_eta (c : ResidualBases gf) (x : P.M × P.M) (hx : x.1 ≠ x.2)
    (w : Fin (n + 1) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) c.gaugeData.eta x w =
      ∑ r : c.gaugeData.Res, (-1) ^ (n + (n + 1) * c.gaugeData.deg r) *
        crossValue (c.gaugeData.chi r x.1) (c.gaugeData.chiDual r x.2) w :=
  c.extDeriv_propagator x hx w

end BVBFV.FeynmanDataSanity

end

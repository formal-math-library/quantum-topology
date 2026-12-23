/-
The surface of a pointed matched circle as a closed orientable surface.
-/
import Canon.Bridge.Proofs.Export.Manifold.SurfaceOrientable
import Canon.Bridge.Proofs.Export.Skein.ClosedSurfaceType
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonCharts
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceQuotient
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.NormalSurfaces.Surface.Orientation
import Canon.Lemmas.NormalSurfaces.Surface.PlaneChart
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Topology.ClosedMapHausdorff

/-!
# The type of the surface of a pointed matched circle

The surface is one polygon with `4k` sides glued in pairs, each with its direction reversed, and
one vertex, so it is orientable of Euler characteristic `2 - 2k`; without sides it is the sphere.
Less the open marked disc it has one boundary circle.  Radii from the centre to the middles of
the sides cut the disc into sectors which all contain the vertex, so what they leave is connected.

## Main results

* `BorderedFloer.PointedMatchedCircle.isOfType_surface`.
* `BorderedFloer.PointedMatchedCircle.isOfType_markedComplement`.
* `BorderedFloer.PointedMatchedCircle.isPreconnected_compl_radii_union`.
-/

noncomputable section

open scoped Real Manifold ContDiff
open Set Metric Complex Function Topology AlgebraicTopology
open NormalSurfaces

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

theorem rim_eq_sidePoint {n : ℕ} (p : Fin n) (t : ℝ) :
    _root_.Surface.rim n ((p : ℕ) + t) = sidePoint p t := by
  rw [_root_.Surface.rim, sidePoint, Circle.coe_exp]

/-- The polygon of a pointed matched circle of positive genus. -/
def presentation (hk : 0 < k) : _root_.Surface.PolygonPresentation Z.Surface Unit where
  sides _ := 4 * k
  two_le _ := by omega
  map _ := Z.planePoint
  continuousOn _ := Z.continuousOn_planePoint
  partner s := ⟨(), Z.partner s.2⟩
  partner_partner s := by simp [Z.partner_partner]
  partner_ne s h := Z.partner_ne s.2 (eq_of_heq (Sigma.mk.inj h).2)
  flipped _ := true
  glue s t ht := by
    simp only [rim_eq_sidePoint, _root_.Surface.turnParam, if_true]
    rw [Z.planePoint_of_le (norm_sidePoint_eq _ _).le, Z.planePoint_of_le (norm_sidePoint_eq _ _).le]
    exact Quot.sound (Or.inl ⟨_, t, ht, rfl, rfl⟩)
  cover x := by
    induction x using Quot.ind with
    | mk u => exact ⟨(), u, u.2, Z.planePoint_of_le (mem_closedBall_zero_iff.1 u.2)⟩
  interior_inj _ z hz _ w hw h := ⟨rfl,
    (Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 hz) (mem_closedBall_zero_iff.1 hw) h.symm).symm⟩
  side_inj s t ht _ w hw h := by
    simp only [rim_eq_sidePoint, _root_.Surface.turnParam, if_true] at h ⊢
    exact (Z.eq_or_eq_of_planePoint_eq s.2 ht (mem_closedBall_zero_iff.1 hw) h).imp
      (fun h => ⟨trivial, h⟩) fun h => ⟨trivial, h⟩

theorem presentation_point {hk : 0 < k} (p : Fin (4 * k)) (t : ℝ) :
    (Z.presentation hk).point ⟨(), p⟩ t = Z.planePoint (sidePoint p t) := by
  show Z.planePoint _ = _
  rw [rim_eq_sidePoint]
  rfl

theorem planePoint_sidePoint_zero (p q : Fin (4 * k)) :
    Z.planePoint (sidePoint p 0) = Z.planePoint (sidePoint q 0) := by
  rw [Z.planePoint_of_le (norm_sidePoint_eq _ _).le, Z.planePoint_of_le (norm_sidePoint_eq _ _).le]
  exact Quot.sound (Or.inr ⟨norm_sidePoint_eq p 0, (sidePoint_pow_eq_one_iff p 0).2 ⟨0, by simp⟩,
    norm_sidePoint_eq q 0, (sidePoint_pow_eq_one_iff q 0).2 ⟨0, by simp⟩⟩)

theorem exists_iterate_cornerNext (p q : Fin (4 * k)) :
    ∃ j, (fun a => finRotate _ (Z.partner a))^[j] p = q := by
  have hsemi : Semiconj (finRotate (4 * k)) (surgeryNext Z.matching)
      fun a => finRotate _ (Z.partner a) := fun a => rfl
  obtain ⟨j, hj⟩ := Z.connected ((finRotate _).symm p) ((finRotate _).symm q)
  refine ⟨j, ?_⟩
  have h := (hsemi.iterate_right j).eq ((finRotate _).symm p)
  rwa [Equiv.apply_symm_apply, hj, Equiv.apply_symm_apply, eq_comm] at h

theorem presentation_next {hk : 0 < k} (p : Fin (4 * k)) :
    (Z.presentation hk).next ⟨(), p⟩ = ⟨(), (finRotate (4 * k) p : Fin (4 * k))⟩ := by
  refine congrArg (Sigma.mk ()) (Fin.ext ?_)
  have hval : ∀ (n : ℕ) (i : Fin n), ((finRotate n i : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
    intro n i
    cases n with
    | zero => exact i.elim0
    | succ m =>
      rw [coe_finRotate]
      split_ifs with h
      · simp [h]
      · have hi : (i : ℕ) < m := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) fun e => h (Fin.ext e)
        rw [Nat.mod_eq_of_lt (by omega)]
  exact (hval (4 * k) p).symm

/-- The ends at the one vertex are joined. -/
theorem joinedCorners_presentation (hk : 0 < k) : JoinedCorners (Z.presentation hk) univ := by
  set P := Z.presentation hk
  let R := fun c d : P.Side × Bool => d = cornerSwap P c ∨ d = glueEnd P univ c
  have hstep : ∀ p : Fin (4 * k), Relation.ReflTransGen R (⟨(), p⟩, false)
      (⟨(), (finRotate (4 * k) (Z.partner p) : Fin (4 * k))⟩, false) := fun p => by
    refine Relation.ReflTransGen.tail (b := glueEnd P univ (⟨(), p⟩, false))
      (.single (Or.inr rfl)) (Or.inl ?_)
    rw [glueEnd, if_pos (mem_univ _)]
    show _ = cornerSwap P (⟨(), Z.partner p⟩, true)
    rw [cornerSwap, if_pos rfl]
    exact congrArg (·, false) (Z.presentation_next _).symm
  have hall : ∀ p q : Fin (4 * k), Relation.ReflTransGen R (⟨(), p⟩, false) (⟨(), q⟩, false) := by
    intro p q
    obtain ⟨j, rfl⟩ := Z.exists_iterate_cornerNext p q
    induction j with
    | zero => exact .refl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hstep _)
  have hprev : ∀ s, prevSide P (P.next s) = s := fun s => Equiv.symm_apply_apply _ s
  have hto : ∀ e : P.Side × Bool, ∃ p, Relation.ReflTransGen R e (⟨(), p⟩, false) ∧
      Relation.ReflTransGen R (⟨(), p⟩, false) e := by
    rintro ⟨⟨⟨⟩, p⟩, _ | _⟩
    · exact ⟨p, .refl, .refl⟩
    · refine ⟨finRotate (4 * k) p, .single (Or.inl ?_), .single (Or.inl ?_)⟩
      · rw [cornerSwap, if_pos rfl]
        exact congrArg (·, false) (Z.presentation_next p).symm
      · rw [cornerSwap, if_neg (by simp)]
        exact congrArg (·, true) ((hprev _).symm.trans
          (congrArg (prevSide P) (Z.presentation_next p)))
  intro e e' _ _ _
  obtain ⟨p, hp, -⟩ := hto e
  obtain ⟨q, -, hq⟩ := hto e'
  exact (hp.trans (hall p q)).trans hq

instance : CompactSpace Z.Surface := Quot.compactSpace

instance : T2Space Z.Surface := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine Topology.t2Space_of_isClosedMap Surface.isClosedMap_mk Quot.mk_surjective fun y => ?_
  induction y using Quot.ind with
  | mk u =>
    have h : IsClosed ({Surface.mk u} : Set Z.Surface) := by
      rw [← image_singleton]
      exact Surface.isClosedMap_mk _ isClosed_singleton
    exact h.preimage Surface.continuous_mk

instance : ConnectedSpace Z.Surface := by
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 (Metric.isConnected_closedBall zero_le_one)
  exact Quot.mk_surjective.connectedSpace Surface.continuous_mk

theorem carrier_presentation (hk : 0 < k) : carrier (Z.presentation hk) univ = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨i, z, hz, h⟩ := (Z.presentation hk).cover x
    exact ⟨i, trivial, z, hz, h⟩

/-- Without sides the surface is the sphere. -/
theorem nonempty_homeomorph_sphere (Z : PointedMatchedCircle 0) :
    Nonempty (Z.Surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let g : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => WithLp.toLp 2
    ![2 * Real.sqrt (1 - ‖z‖ ^ 2) * z.re, 2 * Real.sqrt (1 - ‖z‖ ^ 2) * z.im, 1 - 2 * ‖z‖ ^ 2]
  have hn : ∀ z : closedBall (0 : ℂ) 1, g z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    have hq : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    have hzz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp [g, mul_pow, Real.sq_sqrt hq]
    linear_combination 4 * (1 - ‖(z : ℂ)‖ ^ 2) * hzz
  have hrim : ∀ {z : ℂ}, ‖z‖ = 1 → g z = WithLp.toLp 2 ![0, 0, -1] := fun {z} hz => by
    simp [g, hz]
    norm_num
  let f : Z.Surface → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Quot.lift (fun z => ⟨g z, hn z⟩) fun x y h => by
      obtain ⟨hx, hy⟩ : ‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1 := by
        rcases h with ⟨p, -⟩ | ⟨hx, -, hy, -⟩
        · exact p.elim0
        · exact ⟨hx, hy⟩
      exact Subtype.ext ((hrim hx).trans (hrim hy).symm)
  have hc : Continuous f :=
    continuous_quot_lift _ (((by fun_prop : Continuous g).comp continuous_subtype_val).subtype_mk _)
  have hinj : Injective f := fun a b => by
    induction a using Quot.ind with | mk x => ?_
    induction b using Quot.ind with | mk y => ?_
    intro h
    have h' : g x = g y := congrArg Subtype.val h
    have hx := mem_closedBall_zero_iff.1 x.2
    have hy := mem_closedBall_zero_iff.1 y.2
    have h2 : ‖(x : ℂ)‖ ^ 2 = ‖(y : ℂ)‖ ^ 2 := by
      simpa [g] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
    rcases hx.eq_or_lt with hx1 | hx1
    · refine Quot.sound (Or.inr ⟨hx1, ?_, ?_, ?_⟩)
      · simp
      · rw [hx1] at h2
        nlinarith [norm_nonneg (y : ℂ)]
      · simp
    · have hq : Real.sqrt (1 - ‖(x : ℂ)‖ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (x : ℂ)])).ne'
      refine congrArg _ (Subtype.ext (Complex.ext ?_ ?_))
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
        simpa [g, ← h2, hq] using h0
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
        simpa [g, ← h2, hq] using h1
  have hsurj : Surjective f := fun ⟨v, hv⟩ => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_three] at hv
    simp only [Real.norm_eq_abs, sq_abs] at hv
    by_cases h2 : v 2 = -1
    · have h01 : v 0 = 0 ∧ v 1 = 0 := by
        constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      refine ⟨Quot.mk _ ⟨1, by simp⟩, Subtype.ext ((hrim norm_one).trans ?_)⟩
      ext i
      fin_cases i <;> simp [h01, h2]
    · have hlow : -1 ≤ v 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 + 1)]
      have hlow' : -1 < v 2 := lt_of_le_of_ne hlow (Ne.symm h2)
      set s := Real.sqrt ((1 + v 2) / 2)
      have hs : s ^ 2 = (1 + v 2) / 2 := Real.sq_sqrt (by linarith)
      have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
      let z : ℂ := ⟨v 0 / (2 * s), v 1 / (2 * s)⟩
      have hz : ‖z‖ ^ 2 = (1 - v 2) / 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [z]
        field_simp
        nlinarith
      refine ⟨Quot.mk _ ⟨z, mem_closedBall_zero_iff.2
        (by nlinarith [norm_nonneg z])⟩, Subtype.ext ?_⟩
      have hq : Real.sqrt (1 - ‖z‖ ^ 2) = s := by
        simp only [s]; congr 1; rw [hz]; ring
      show g z = v
      ext i
      have hre : z.re = v 0 / (2 * s) := rfl
      have him : z.im = v 1 / (2 * s) := rfl
      fin_cases i <;> simp [g, hq, hre, him] <;> first | (field_simp; done) | linarith [hz]
  have : CompactSpace Z.Surface := Quot.compactSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hc⟩

/-- The surface has charts from the plane. -/
theorem exists_chart (x : Z.Surface) :
    ∃ e : OpenPartialHomeomorph Z.Surface (EuclideanSpace ℝ (Fin 2)), x ∈ e.source := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨e⟩ := nonempty_homeomorph_sphere Z
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ⟨e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 2)) (e x)),
      ⟨mem_univ _, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (e x)⟩⟩
  · let f : carrier (Z.presentation hk) univ ≃ₜ Z.Surface :=
      (Homeomorph.setCongr (Z.carrier_presentation hk)).trans (Homeomorph.Set.univ _)
    obtain ⟨e, he⟩ := exists_planeChart_univ (P := Z.presentation hk)
      (Z.joinedCorners_presentation hk) (f.symm x)
    exact ⟨f.symm.toOpenPartialHomeomorph.trans
      (e.symm.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph),
      ⟨mem_univ _, he⟩⟩

theorem isPlanarAt_surface (x : Z.Surface) : _root_.Surface.IsPlanarAt x :=
  Z.exists_chart x

/-- **The surface of a pointed matched circle of genus `k` has genus `k`.** -/
theorem isOfType_surface : _root_.Surface.IsOfType Z.Surface k 0 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨e⟩ := nonempty_homeomorph_sphere Z
    exact _root_.Surface.isOfType_of_homeomorph_standard
      (e.trans (Homeomorph.setCongr _root_.Surface.standard_zero_eq_sphere.symm))
  let f : carrier (Z.presentation hk) univ ≃ₜ Z.Surface :=
    (Homeomorph.setCongr (Z.carrier_presentation hk)).trans (Homeomorph.Set.univ _)
  obtain ⟨o⟩ := (nonempty_orientation_carrier_iff (Z.joinedCorners_presentation hk)).2
    ⟨fun _ => true, fun s _ _ => by simp [presentation]⟩
  have hX : CompactSpace (carrier (Z.presentation hk) univ) := f.symm.compactSpace
  have : ConnectedSpace (carrier (Z.presentation hk) univ) :=
    f.symm.surjective.connectedSpace f.symm.continuous
  have hcl : TopManifold.IsClosedManifold 2 (carrier (Z.presentation hk) univ) :=
    TopManifold.isClosedManifold_of_compactSpace fun x => by
      obtain ⟨e, he⟩ := Z.exists_chart (f x)
      exact ⟨f.toOpenPartialHomeomorph.trans e, ⟨mem_univ _, he⟩⟩
  obtain ⟨_, _, _, ⟨o'⟩⟩ := Export.exists_smooth_isOrientableB_of_surface hcl ⟨o⟩
  obtain ⟨g, hg⟩ := Export.exists_isOfType_of_compactSpace o'
  have hχ := two_mul_eulerCharacteristic_carrier (P := Z.presentation hk) univ
  rw [hg.eulerCharacteristic_eq_of_punctured] at hχ
  have h0 : {s : (Z.presentation hk).Side | s.1 ∈ (univ : Set Unit) ∧
      ((Z.presentation hk).partner s).1 ∉ (univ : Set Unit)} = ∅ := by simp
  have h1 : cornerSet (Z.presentation hk) univ =
      {Z.planePoint (sidePoint (⟨0, by omega⟩ : Fin (4 * k)) 0)} := by
    ext x
    constructor
    · rintro ⟨⟨⟨⟩, p⟩, -, rfl⟩
      exact (Z.presentation_point p 0).trans (Z.planePoint_sidePoint_zero _ _)
    · rintro rfl
      exact ⟨⟨(), (⟨0, by omega⟩ : Fin (4 * k))⟩, trivial, Z.presentation_point _ _⟩
  have h2 : {s : (Z.presentation hk).Side | s.1 ∈ (univ : Set Unit)}.ncard = 4 * k := by
    simp only [mem_univ, ofPred_true, ncard_univ, Nat.card_eq_fintype_card]
    exact Fintype.card_sigma.trans ((Fintype.sum_unique _).trans (Fintype.card_fin _))
  have h3 : (univ : Set Unit).ncard = 1 := by simp
  rw [h0, h1, h2, h3, ncard_empty, ncard_singleton] at hχ
  push_cast at hχ
  obtain rfl : g = k := by omega
  exact hg.of_homeomorph f

/-! ### The marked disc -/

theorem markedComplement_eq : Surface.markedComplement Z =
    (Z.planePoint '' ball 0 (1 / 2))ᶜ := by
  ext x
  constructor
  · rintro ⟨r, t, hr, rfl⟩ ⟨z, hz, h⟩
    rw [mem_ball_zero_iff] at hz
    rw [Z.polar_eq_planePoint ⟨by linarith [hr.1], hr.2⟩] at h
    have h0 := congrArg norm (Z.eq_of_planePoint_eq (by linarith)
      (by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by linarith [hr.1])]
          exact hr.2) h)
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by linarith [hr.1])] at h0
    linarith [hr.1]
  · intro hx
    induction x using Quot.ind with
    | mk u =>
      have hu : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
      have hu' : 1 / 2 ≤ ‖(u : ℂ)‖ := not_lt.1 fun h =>
        hx ⟨u, mem_ball_zero_iff.2 h, Z.planePoint_of_le hu⟩
      refine ⟨‖(u : ℂ)‖, arg u / (2 * π), ⟨hu', hu⟩, ?_⟩
      rw [Z.polar_eq_planePoint ⟨norm_nonneg _, hu⟩,
        show 2 * π * (arg u / (2 * π)) = arg u by field_simp, norm_mul_exp_arg_mul_I]
      exact (Z.planePoint_of_le hu).symm

/-- A parametrisation of a disc about the centre, the unit disc going onto the marked one. -/
theorem exists_markedDisc_chart : ∃ d : EuclideanSpace ℝ (Fin 2) → Z.Surface,
    IsOpenEmbedding d ∧ d '' ball 0 1 = Z.planePoint '' ball 0 (1 / 2) ∧
      d '' sphere 0 1 = Z.planePoint '' sphere 0 (1 / 2) := by
  let L := Complex.orthonormalBasisOneI.repr
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ ball (0 : ℂ) 1 :=
    (L.symm.toHomeomorph.trans (Homeomorph.smulOfNeZero (Real.sqrt 3)⁻¹ (inv_ne_zero h3.ne'))).trans
      Homeomorph.unitBall
  have hn : ∀ v, ‖(ψ v : ℂ)‖ = ‖v‖ / Real.sqrt (3 + ‖v‖ ^ 2) := fun v => by
    show ‖((Homeomorph.unitBall ((Real.sqrt 3)⁻¹ • L.symm v) : ball (0 : ℂ) 1) : ℂ)‖ = _
    rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
      norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 h3), LinearIsometryEquiv.norm_map,
      abs_of_pos (by positivity)]
    rw [show 3 + ‖v‖ ^ 2 = 3 * (1 + ((Real.sqrt 3)⁻¹ * ‖v‖) ^ 2) by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring,
      Real.sqrt_mul (by norm_num)]
    field_simp
  have hS : ∀ v : EuclideanSpace ℝ (Fin 2), (‖(ψ v : ℂ)‖ < 1 / 2 ↔ ‖v‖ < 1) ∧
      (‖(ψ v : ℂ)‖ = 1 / 2 ↔ ‖v‖ = 1) := fun v => by
    have hs : 0 < Real.sqrt (3 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsq := Real.sq_sqrt (show 0 ≤ 3 + ‖v‖ ^ 2 by positivity)
    rw [hn, div_lt_iff₀ hs, div_eq_iff hs.ne']
    have := norm_nonneg v
    constructor <;> constructor <;> intro h <;> nlinarith
  refine ⟨Z.discEmb ∘ ψ, Z.isOpenEmbedding_discEmb.comp ψ.isOpenEmbedding, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨ψ v, mem_ball_zero_iff.2 ((hS v).1.2 (mem_ball_zero_iff.1 hv)), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
      refine ⟨ψ.symm ⟨z, hz1⟩, mem_ball_zero_iff.2 ((hS _).1.1 ?_), ?_⟩
      · simpa using mem_ball_zero_iff.1 hz
      · simp [discEmb]
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨ψ v, mem_sphere_zero_iff_norm.2 ((hS v).2.2 (mem_sphere_zero_iff_norm.1 hv)), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz1 : z ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hz]; norm_num)
      refine ⟨ψ.symm ⟨z, hz1⟩, mem_sphere_zero_iff_norm.2 ((hS _).2.1 ?_), ?_⟩
      · simpa using mem_sphere_zero_iff_norm.1 hz
      · simp [discEmb]

/-- **The surface less the open marked disc** has genus `k` and one boundary circle. -/
theorem isOfType_markedComplement :
    _root_.Surface.IsOfType (Surface.markedComplement Z) k 1 0 := by
  obtain ⟨d, hd, hball, -⟩ := Z.exists_markedDisc_chart
  rw [markedComplement_eq, ← hball]
  exact Z.isOfType_surface.compl_image_ball hd fun v => Z.isPlanarAt_surface _

/-- The marked circle is its boundary. -/
theorem not_isPlanarAt_markedComplement_iff (x : Surface.markedComplement Z) :
    ¬_root_.Surface.IsPlanarAt x ↔ (x : Z.Surface) ∈ Z.planePoint '' sphere 0 (1 / 2) := by
  obtain ⟨d, hd, hball, hsph⟩ := Z.exists_markedDisc_chart
  have he : Surface.markedComplement Z = (⋃ _j : Fin 1, d '' ball 0 1)ᶜ := by
    rw [markedComplement_eq, ← hball, iUnion_const]
  rw [← _root_.Surface.isPlanarAt_homeomorph_iff (Homeomorph.setCongr he),
    _root_.Surface.not_isPlanarAt_compl_iUnion_iff Z.isPlanarAt_surface fun _ => hd.continuous,
    iUnion_const, hsph]
  rfl

/-! ### Complements of radii -/

/-- The radii to the middles of the sides, together with the closed disc of radius `a`. -/
def radii (a : ℝ) : Set Z.Surface :=
  Z.planePoint '' closedBall 0 a ∪
    {x | ∃ (q : Fin (4 * k)) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧
      x = Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k))}

theorem polar_eq_mul_sidePoint {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (p : Fin (4 * k)) (u : ℝ) :
    Surface.polar Z r (((p : ℝ) + u) / (4 * k)) = Z.planePoint ((r : ℂ) * sidePoint p u) := by
  rw [Z.polar_eq_planePoint hr, sidePoint]
  push_cast
  ring_nf

theorem mul_sidePoint_notMem_radii {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) {p : Fin (4 * k)} {r u : ℝ}
    (hr : r ∈ Ioc a 1) (hu : |u| < 1 / 2) : Z.planePoint ((r : ℂ) * sidePoint p u) ∉ Z.radii a := by
  have hnorm : ∀ {q : Fin (4 * k)} {s v : ℝ}, 0 ≤ s → ‖(s : ℂ) * sidePoint q v‖ = s := by
    intro q s v hs
    rw [norm_mul, norm_sidePoint_eq, mul_one, Complex.norm_of_nonneg hs]
  have hr0 : 0 < r := ha.1.trans_lt hr.1
  rintro (⟨z, hz, h⟩ | ⟨q, s, hs, h⟩)
  · rw [mem_closedBall_zero_iff] at hz
    have h0 := congrArg norm (Z.eq_of_planePoint_eq (hz.trans_lt ha.2)
      ((hnorm hr0.le).trans_le hr.2) h)
    rw [hnorm hr0.le] at h0
    linarith [hr.1]
  rw [Z.polar_eq_mul_sidePoint hs] at h
  rcases hs.2.lt_or_eq with hs1 | rfl
  · have he := Z.eq_of_planePoint_eq ((hnorm hs.1).trans_lt hs1)
      ((hnorm hr0.le).trans_le hr.2) h.symm
    have h0 := congrArg norm he
    rw [hnorm hs.1, hnorm hr0.le] at h0
    subst h0
    obtain ⟨-, hv⟩ := (sidePoint_eq_iff (p := q) (q := p) (u := 1 / 2) (v := u)
      (abs_lt.2 (by constructor <;> linarith [abs_lt.1 hu]))).1
      (mul_left_cancel₀ (ofReal_ne_zero.2 hr0.ne') he)
    linarith [(abs_lt.1 hu).2]
  rw [ofReal_one, one_mul] at h
  rcases Z.eq_or_eq_of_planePoint_eq q (by norm_num) ((hnorm hr0.le).trans_le hr.2) h with
    he | he
  all_goals
    have h0 := congrArg norm he
    rw [hnorm hr0.le, norm_sidePoint_eq] at h0
    subst h0
    rw [ofReal_one, one_mul] at he
    obtain ⟨-, hv⟩ := (sidePoint_eq_iff (by
      rw [abs_lt] at hu ⊢; constructor <;> linarith)).1 he
    linarith [(abs_lt.1 hu).2]

/-- **What the radii and a disc leave is connected.** -/
theorem isPreconnected_compl_radii {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    IsPreconnected (Z.radii a)ᶜ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no radii: an annulus closed at the vertex
    have h : (Z.radii a)ᶜ = Z.planePoint '' ((fun w : ℝ × ℝ => (w.1 : ℂ) * exp (w.2 * I)) ''
        (Ioc a 1 ×ˢ univ)) := by
      ext x
      induction x using Quot.ind with
      | mk u =>
        have hu : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
        constructor
        · intro hx
          have hau : a < ‖(u : ℂ)‖ := not_le.1 fun h =>
            hx (Or.inl ⟨u, mem_closedBall_zero_iff.2 h, Z.planePoint_of_le hu⟩)
          exact ⟨u, ⟨(_, arg u), ⟨⟨hau, hu⟩, trivial⟩, norm_mul_exp_arg_mul_I _⟩,
            Z.planePoint_of_le hu⟩
        · rintro ⟨_, ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩, hx⟩ (⟨z, hz, h⟩ | ⟨q, -⟩)
          · rw [mem_closedBall_zero_iff] at hz
            have hn : ‖(r : ℂ) * exp (t * I)‖ = r := by
              rw [norm_mul, norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_of_nonneg (ha.1.trans hr.1.le)]
            have h0 := congrArg norm (Z.eq_of_planePoint_eq (hz.trans_lt ha.2)
              (hn.trans_le hr.2) (h.trans hx.symm))
            rw [hn] at h0
            linarith [hr.1]
          · exact q.elim0
    rw [h]
    refine (((convex_Ioc a 1).isPreconnected.prod isPreconnected_univ).image _
      (by fun_prop)).image _ (Z.continuousOn_planePoint.mono ?_)
    rintro _ ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (ha.1.trans hr.1.le)]
    exact hr.2
  -- the sectors about the vertices
  let σ : Fin (4 * k) → Set Z.Surface := fun p =>
    (fun w : ℝ × ℝ => Z.planePoint ((w.1 : ℂ) * sidePoint p w.2)) ''
      (Ioc a 1 ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))
  set v := Z.planePoint (sidePoint (⟨0, by omega⟩ : Fin (4 * k)) 0)
  have h : (Z.radii a)ᶜ = ⋃ p, σ p := by
    ext x
    constructor
    · intro hx
      induction x using Quot.ind with
      | mk u =>
        have hu : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
        have hau : a < ‖(u : ℂ)‖ := not_le.1 fun h =>
          hx (Or.inl ⟨u, mem_closedBall_zero_iff.2 h, Z.planePoint_of_le hu⟩)
        set N : ℕ := 4 * k
        have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
        set t := arg (u : ℂ) / (2 * π) * N with ht
        obtain ⟨s, hs, hst⟩ : ∃ s ∈ Ico (0 : ℝ) N, ∃ m : ℤ, t + 1 / 2 = s + m * N := by
          refine ⟨toIcoMod hN 0 (t + 1 / 2), toIcoMod_mem_Ico' hN _, toIcoDiv hN 0 (t + 1 / 2), ?_⟩
          rw [toIcoMod, zsmul_eq_mul]
          ring
        obtain ⟨m, hm⟩ := hst
        let p : Fin N := ⟨⌊s⌋₊, (Nat.floor_lt hs.1).2 hs.2⟩
        have hside : ∀ w, s = p + w → (u : ℂ) = (‖(u : ℂ)‖ : ℂ) * sidePoint p (w - 1 / 2) :=
          fun w hw => by
          conv_lhs => rw [← norm_mul_exp_arg_mul_I (u : ℂ)]
          congr 1
          rw [sidePoint, exp_eq_exp_iff_exists_int]
          refine ⟨m, ?_⟩
          have : arg (u : ℂ) = 2 * π * ((p : ℝ) + (w - 1 / 2)) / N + m * (2 * π) := by
            rw [show (p : ℝ) + (w - 1 / 2) = t - m * N by linarith, ht]
            field_simp
            ring
          rw [this]
          push_cast
          ring
        have hp0 : (p : ℝ) ≤ s := Nat.floor_le hs.1
        have hp1 : s < (p : ℝ) + 1 := Nat.lt_floor_add_one s
        rcases hp0.lt_or_eq with hlt | heq
        · refine mem_iUnion.2 ⟨p, (‖(u : ℂ)‖, s - p - 1 / 2),
            ⟨⟨hau, hu⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          show Z.planePoint ((‖(u : ℂ)‖ : ℂ) * sidePoint p (s - p - 1 / 2)) = _
          rw [← hside (s - p) (by ring)]
          exact Z.planePoint_of_le hu
        · refine absurd (Or.inr ⟨(finRotate N).symm p, ‖(u : ℂ)‖, ⟨norm_nonneg _, hu⟩, ?_⟩) hx
          rw [Z.polar_eq_mul_sidePoint ⟨norm_nonneg _, hu⟩,
            show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num, ← sidePoint_finRotate,
            Equiv.apply_symm_apply, show -(1 / 2) = (0 : ℝ) - 1 / 2 by norm_num,
            ← hside 0 (by linarith)]
          exact (Z.planePoint_of_le hu).symm
    · rintro hx
      obtain ⟨p, ⟨r, w⟩, ⟨hr, hw⟩, rfl⟩ := mem_iUnion.1 hx
      exact Z.mul_sidePoint_notMem_radii ha hr (abs_lt.2 hw)
  rw [h]
  refine isPreconnected_iUnion ⟨v, mem_iInter.2 fun p => ?_⟩ fun p => ?_
  · exact ⟨(1, 0), ⟨⟨ha.2, le_rfl⟩, by norm_num⟩, by
      simpa using Z.planePoint_sidePoint_zero p _⟩
  · refine ((convex_Ioc a 1).isPreconnected.prod (convex_Ioo _ _).isPreconnected).image _ ?_
    refine Z.continuousOn_planePoint.comp (Continuous.continuousOn ?_) fun w hw => ?_
    · exact (continuous_ofReal.comp continuous_fst).mul
        ((Surface.continuous_sidePoint p).comp continuous_snd)
    · rw [mem_closedBall_zero_iff, norm_mul, norm_sidePoint_eq, mul_one,
        Complex.norm_of_nonneg (ha.1.trans hw.1.1.le)]
      exact hw.1.2

theorem isClosed_radii {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) : IsClosed (Z.radii a) := by
  refine ((isCompact_closedBall 0 a).image_of_continuousOn
    (Z.continuousOn_planePoint.mono (closedBall_subset_closedBall ha.2.le))).isClosed.union ?_
  have h : {x | ∃ (q : Fin (4 * k)) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧
      x = Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k))} =
      ⋃ q : Fin (4 * k), (fun r : ℝ => Z.planePoint ((r : ℂ) * sidePoint q (1 / 2))) ''
        Icc 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    exact exists_congr fun q => exists_congr fun r =>
      and_congr_right fun hr => by rw [Z.polar_eq_mul_sidePoint hr, eq_comm]
  rw [h]
  refine isClosed_iUnion_of_finite fun q => (isCompact_Icc.image_of_continuousOn
    (Z.continuousOn_planePoint.comp (by fun_prop) fun r hr => ?_)).isClosed
  rw [mem_closedBall_zero_iff, norm_mul, norm_sidePoint_eq, mul_one, Complex.norm_of_nonneg hr.1]
  exact hr.2

/-- The same with finitely many further points. -/
theorem isPreconnected_compl_radii_union {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) {F : Set Z.Surface}
    (hF : F.Finite) : IsPreconnected (Z.radii a ∪ F)ᶜ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z.Surface :=
    { atlas := range fun x => (Z.exists_chart x).choose
      chartAt := fun x => (Z.exists_chart x).choose
      mem_chart_source := fun x => (Z.exists_chart x).choose_spec
      chart_mem_atlas := fun x => mem_range_self x }
  rw [compl_union, ← Set.sdiff_eq]
  refine Manifold.isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2)) (I := 𝓡 2) ?_
    (Z.isClosed_radii ha).isOpen_compl (Z.isPreconnected_compl_radii ha)
    (fun x _ => BoundarylessManifold.isInteriorPoint) hF
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast one_lt_two

end BorderedFloer.PointedMatchedCircle

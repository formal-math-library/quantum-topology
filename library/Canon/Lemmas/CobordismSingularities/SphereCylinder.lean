import Canon.Bordism.Higher.Framed
import Canon.CobordismSingularities.Datum
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# A framed sphere times a box of directions

For `i < n` the unit sphere of `ℝ^(i+1)`, placed at the time `1/2` of the first `i` directions,
times the open intervals of the other directions, is a bordism of dimension `n`.  Adding the time
of the direction `i` times the outward unit normal identifies its tangent spaces with `ℝ^n`, so a
linear isomorphism of `ℝ^n` frames it: the sphere bounds the ball, and the direction `i` points
away from the centre.  These are the links of smooth points among the strata, in every
codimension.

## Main definitions

* `CobordismSingularities.sphereCylinderSet i I`: the manifold.
* `CobordismSingularities.sphereCylinder i I h g`: it with the framing `g`.
* `CobordismSingularities.sphereTuple i g`: it as a framed bordism over the intervals of links.

## Main results

* `CobordismSingularities.mem_sphereCylinder_iff`: its triples of point, vector and value.
* `CobordismSingularities.sphereTuple_closed`, `CobordismSingularities.sphereTuple_cylinder`: it
  is closed in the first `i` directions and a cylinder in the others.
* `CobordismSingularities.sphereTuple_points`: its points fill the unit sphere.
-/

open scoped ContDiff
open CategoryTheory Simplicial Opposite Bundle Module

namespace CobordismSingularities

open HigherBord HigherCat

variable {n : ℕ} (i : Fin n) {k : Fin n → ℕ}

/-- The unit sphere of `ℝ^(i+1)` at the times `1/2` of the directions before `i`, times the box
of the intervals `I`. -/
def sphereCylinderSet (I : ∀ d, IntSimplex (k d) 0) : Set (Total (i.val + 1) n 0) :=
  {x | x.2 ∈ boxFamily I ∧ ∑ q, x.1 q ^ 2 = 1 ∧ ∀ d : Fin n, d.val < i.val → x.2.1 d = 1 / 2}

/-- The equations of the sphere cylinder in the ambient vector space: the sphere, the extended
`0`-simplex and the times of the directions before `i`. -/
noncomputable def sphereCylinderEquation (e : Ambient (i.val + 1) n 0) : Fin (i.val + 1 + 1) → ℝ :=
  Fin.cons (∑ q, e.1 q ^ 2 - 1)
    (Fin.cons (e.2.2 0 - 1) fun d : Fin i.val => e.2.1 (d.castLE i.isLt.le) - 1 / 2)

/-- The sphere cylinder is bounded in `ℝ^(i+1)`. -/
theorem isBounded_fst_sphereCylinderSet (I : ∀ d, IntSimplex (k d) 0) :
    Bornology.IsBounded (Prod.fst '' sphereCylinderSet i I) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin (i.val + 1) → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, ⟨-, h, -⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro q
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact h ▸ Finset.single_le_sum (f := fun q => x.1 q ^ 2) (fun q _ => sq_nonneg _)
    (Finset.mem_univ q)

/-- The sphere cylinder is closed over the box. -/
theorem mem_sphereCylinderSet_of_mem_closure (I : ∀ d, IntSimplex (k d) 0)
    {x : Total (i.val + 1) n 0} (hx : x ∈ closure (sphereCylinderSet i I))
    (hbox : x.2 ∈ boxFamily I) : x ∈ sphereCylinderSet i I := by
  have hc : IsClosed {y : Total (i.val + 1) n 0 |
      ∑ q, y.1 q ^ 2 = 1 ∧ ∀ d : Fin n, d.val < i.val → y.2.1 d = 1 / 2} := by
    refine (isClosed_eq (by unfold HigherBord.Total; fun_prop) continuous_const).inter ?_
    show IsClosed {y : Total (i.val + 1) n 0 | ∀ d : Fin n, d.val < i.val → y.2.1 d = 1 / 2}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_eq (by unfold HigherBord.Total; fun_prop) continuous_const
  exact ⟨hbox, closure_minimal (fun y hy => hy.2) hc hx⟩

/-- The equations of the sphere cylinder are smooth. -/
theorem contDiff_sphereCylinderEquation : ContDiff ℝ ∞ (sphereCylinderEquation i) := by
  rw [contDiff_pi]
  intro p
  refine Fin.cases ?_ (fun p => ?_) p
  · simp only [sphereCylinderEquation, Fin.cons_zero]
    fun_prop
  · refine Fin.cases ?_ (fun d => ?_) p
    · simp only [sphereCylinderEquation, Fin.cons_succ, Fin.cons_zero]
      fun_prop
    · simp only [sphereCylinderEquation, Fin.cons_succ]
      fun_prop

/-- The derivative of the equations of the sphere cylinder. -/
theorem fderiv_sphereCylinderEquation (x e : Ambient (i.val + 1) n 0) :
    fderiv ℝ (sphereCylinderEquation i) x e =
      Fin.cons (∑ q, 2 * x.1 q * e.1 q)
        (Fin.cons (e.2.2 0) fun d : Fin i.val => e.2.1 (d.castLE i.isLt.le)) := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_sphereCylinderEquation i).differentiable (by simp) x) fun p => ?_
  refine Fin.cases ?_ (fun p => ?_) p
  · have h : HasDerivAt (fun s : ℝ => ∑ q, (x.1 q + s * e.1 q) ^ 2 - 1)
        (∑ q, 2 * x.1 q * e.1 q) 0 := by
      refine (HasDerivAt.fun_sum fun q _ => ?_).sub_const 1
      have hq : HasDerivAt (fun s : ℝ => x.1 q + s * e.1 q) (e.1 q) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 q)).const_add (x.1 q)
      exact (hq.pow 2).congr_deriv (by norm_num)
    simpa [sphereCylinderEquation] using h
  · refine Fin.cases ?_ (fun d => ?_) p
    · have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0) (e.2.2 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
      simpa [sphereCylinderEquation] using hs.sub_const 1
    · have ht : HasDerivAt (fun s : ℝ => x.2.1 (d.castLE i.isLt.le) +
          s * e.2.1 (d.castLE i.isLt.le)) (e.2.1 (d.castLE i.isLt.le)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (e.2.1 (d.castLE i.isLt.le))).const_add (x.2.1 (d.castLE i.isLt.le))
      simpa [sphereCylinderEquation] using ht.sub_const (1 / 2)

/-- The equations are a local equation of the sphere cylinder at each of its points. -/
theorem isLocalEquation_sphereCylinder (I : ∀ d, IntSimplex (k d) 0)
    {x : Total (i.val + 1) n 0} (hx : x ∈ sphereCylinderSet i I) :
    IsLocalEquation (Total.toAmbient '' sphereCylinderSet i I) x.toAmbient
      (sphereCylinderEquation i) := by
  refine ⟨contDiff_sphereCylinderEquation i, fun y => ?_,
    {e | ∀ d, (I d).a 0 (ExtSimplex.vertex 0) < e.2.1 d ∧
      e.2.1 d < (I d).b (Fin.last (k d)) (ExtSimplex.vertex 0)}, ?_, ?_, ?_⟩
  · refine ⟨(fun q => y 0 / 2 * x.1 q,
      fun d => if h : d.val < i.val then y (Fin.succ (Fin.succ ⟨d.val, h⟩)) else 0,
      fun _ => y (Fin.succ 0)), ?_⟩
    rw [fderiv_sphereCylinderEquation]
    funext p
    refine Fin.cases ?_ (fun p => ?_) p
    · simp only [Fin.cons_zero]
      have h : ∀ q, 2 * x.toAmbient.1 q * (y 0 / 2 * x.1 q) = y 0 * x.1 q ^ 2 := fun q => by
        simp only [Total.toAmbient]; ring
      rw [Finset.sum_congr rfl fun q _ => h q, ← Finset.mul_sum, hx.2.1, mul_one]
    · refine Fin.cases ?_ (fun d => ?_) p
      · simp
      · simp only [Fin.cons_succ, Fin.val_castLE, d.isLt, dif_pos]
  · rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun d => ?_
    rw [Set.ofPred_and]
    exact (isOpen_lt continuous_const (by unfold HigherBord.Ambient; fun_prop)).inter
      (isOpen_lt (by unfold HigherBord.Ambient; fun_prop) continuous_const)
  · intro d
    have h := hx.1 d
    rwa [Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)] at h
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, ⟨-, h1, h2⟩, rfl⟩, hU⟩
      refine ⟨funext fun p => ?_, hU⟩
      refine Fin.cases ?_ (fun p => ?_) p
      · simp only [sphereCylinderEquation, Fin.cons_zero, Total.toAmbient, h1]
        simp
      · refine Fin.cases ?_ (fun d => ?_) p
        · have h3 := z.2.2.2
          rw [Fin.sum_univ_one] at h3
          simp [sphereCylinderEquation, Total.toAmbient, h3]
        · simp only [sphereCylinderEquation, Fin.cons_succ, Total.toAmbient]
          rw [h2 (d.castLE i.isLt.le) d.isLt, sub_self]
          rfl
    · rintro ⟨h, hU⟩
      have h0 : ∑ q, e.1 q ^ 2 - 1 = 0 := congrFun h 0
      have h1 : e.2.2 0 - 1 = 0 := congrFun h (Fin.succ 0)
      have h2 : ∀ d : Fin i.val, e.2.1 (d.castLE i.isLt.le) - 1 / 2 = 0 := fun d =>
        congrFun h d.succ.succ
      refine ⟨⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩),
        ⟨fun d => ?_, sub_eq_zero.1 h0, fun d hd => sub_eq_zero.1 (h2 ⟨d.val, hd⟩)⟩, rfl⟩, hU⟩
      rw [Subsingleton.elim (⟨e.2.2, _⟩ : ExtSimplex 0) (ExtSimplex.vertex 0)]
      exact hU d

/-- The intervals `I` leave the time `1/2` of the directions before `i` free. -/
def HalfFreeBelow (I : ∀ d, IntSimplex (k d) 0) : Prop :=
  ∀ d : Fin n, d.val < i.val → ∀ (j : Fin (k d + 1)) (s : ExtSimplex 0),
    1 / 2 < (I d).a j s ∨ (I d).b j s < 1 / 2

/-- The sphere cylinder as a bordism with the intervals `I`. -/
noncomputable def sphereCylinderBordism (I : ∀ d, IntSimplex (k d) 0) (h : HalfFreeBelow i I) :
    PBordSimplex (i.val + 1) n n k 0 where
  I := I
  M := sphereCylinderSet i I
  subset_box _ hx := hx.1
  isBounded := isBounded_fst_sphereCylinderSet i I
  isClosed _ hx hbox := mem_sphereCylinderSet_of_mem_closure i I hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_sphereCylinderSet i I)
      (fun _ hx hbox => mem_sphereCylinderSet_of_mem_closure i I hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, i.val + 1 + 1, sphereCylinderEquation i, ?_,
      isLocalEquation_sphereCylinder i I hx,
      fun e he => (isLocalEquation_sphereCylinder i I hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
      omega
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive d j x hx h1 h2 := by
    have hd : ¬ d.val < i.val := by
      intro hd
      rcases h d hd j x.2.2 with hh | hh <;> linarith [hx.2.2 d hd]
    refine ⟨⟨x, hx, rfl⟩, i.val + 1 + 1, sphereCylinderEquation i, ?_,
      isLocalEquation_sphereCylinder i I hx,
      fun e he => ⟨trivial, (isLocalEquation_sphereCylinder i I hx).simplexProj_mem hx he⟩,
      fun w hw => ?_⟩
    · rw [finrank_ambient]
      omega
    · have h0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
      refine ⟨(0, fun d' => if hd' : d ≤ d' then w.1 ⟨d', hd'⟩ else 0, 0), ?_, ?_⟩
      · rw [fderiv_sphereCylinderEquation]
        funext p
        refine Fin.cases ?_ (fun p => ?_) p
        · simp
        · refine Fin.cases ?_ (fun d' => ?_) p
          · simp
          · simp only [Fin.cons_succ, Pi.zero_apply]
            refine dif_neg fun hle => hd ?_
            have : d.val ≤ d'.val := hle
            omega
      · refine Prod.ext (funext fun d' => ?_) h0.symm
        exact dif_pos d'.2

/-- A vector is vertical at a point of the sphere cylinder exactly when it is orthogonal to the
position in `ℝ^(i+1)` and has no component in the directions before `i`. -/
theorem mem_verticalSpace_sphereCylinder (I : ∀ d, IntSimplex (k d) 0)
    {x : Total (i.val + 1) n 0} (hx : x ∈ sphereCylinderSet i I)
    (u : (Fin (i.val + 1) → ℝ) × (Fin n → ℝ)) :
    u ∈ verticalSpace (sphereCylinderSet i I) x ↔
      ∑ q, x.1 q * u.1 q = 0 ∧ ∀ d : Fin n, d.val < i.val → u.2 d = 0 := by
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' sphereCylinderSet i I) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_sphereCylinder i I hx) ⟨x, hx, rfl⟩,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_sphereCylinderEquation]
  constructor
  · intro h
    refine ⟨?_, fun d hd => congrFun h (Fin.succ (Fin.succ ⟨d.val, hd⟩))⟩
    have h0 : ∑ q, 2 * x.1 q * u.1 q = 0 := congrFun h 0
    simp only [mul_assoc, ← Finset.mul_sum] at h0
    linarith
  · intro h
    funext p
    refine Fin.cases ?_ (fun p => ?_) p
    · show ∑ q, 2 * x.1 q * u.1 q = 0
      simp only [mul_assoc, ← Finset.mul_sum, h.1, mul_zero]
    · refine Fin.cases ?_ (fun d => ?_) p
      · rfl
      · exact h.2 _ d.isLt

/-- The coordinates in `ℝ^n` of a vertical vector `u` at the point `v` of the sphere: up to the
place `i` its component in `ℝ^(i+1)` plus the time of the direction `i` times `v`, the outward
normal, and afterwards its times. -/
def sphereCoords (v : Fin (i.val + 1) → ℝ) (u : (Fin (i.val + 1) → ℝ) × (Fin n → ℝ)) :
    Fin n → ℝ :=
  fun d => if h : d.val ≤ i.val then
    u.1 ⟨d.val, Nat.lt_succ_of_le h⟩ + u.2 i * v ⟨d.val, Nat.lt_succ_of_le h⟩ else u.2 d

/-- The component of `w` along the outward normal at `v`. -/
def normalPart (v : Fin (i.val + 1) → ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ q, v q * w (q.castLE i.isLt)

/-- The normal part of the coordinates of a vertical vector is its time in the direction `i`. -/
theorem normalPart_sphereCoords {v : Fin (i.val + 1) → ℝ} (hv : ∑ q, v q ^ 2 = 1)
    {u : (Fin (i.val + 1) → ℝ) × (Fin n → ℝ)} (hu : ∑ q, v q * u.1 q = 0) :
    normalPart i v (sphereCoords i v u) = u.2 i := by
  have h : ∀ q : Fin (i.val + 1), v q * sphereCoords i v u (q.castLE i.isLt) =
      v q * u.1 q + u.2 i * v q ^ 2 := fun q => by
    simp only [sphereCoords, Fin.val_castLE, dif_pos (Nat.le_of_lt_succ q.isLt)]
    ring
  rw [normalPart, Finset.sum_congr rfl fun q _ => h q, Finset.sum_add_distrib, hu,
    ← Finset.mul_sum, hv, zero_add, mul_one]

/-- The vertical spaces of the sphere cylinder are `ℝ^n` by the coordinates. -/
noncomputable def sphereCylinderCoordsEquiv (I : ∀ d, IntSimplex (k d) 0)
    (x : sphereCylinderSet i I) :
    verticalSpace (sphereCylinderSet i I) (x : Total (i.val + 1) n 0) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun u := sphereCoords i x.1.1 u.1
  map_add' u w := by
    funext d
    simp only [sphereCoords, Pi.add_apply, Submodule.coe_add, Prod.fst_add, Prod.snd_add]
    split_ifs <;> ring
  map_smul' c u := by
    funext d
    simp only [sphereCoords, Pi.smul_apply, SetLike.val_smul, Prod.smul_fst, Prod.smul_snd,
      RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  invFun w := ⟨(fun q => w (q.castLE i.isLt) - normalPart i x.1.1 w * x.1.1 q,
      fun d => if d.val < i.val then 0 else if d.val = i.val then normalPart i x.1.1 w else w d),
    (mem_verticalSpace_sphereCylinder i I x.2 _).2 ⟨by
      have h : ∀ q, x.1.1 q * (w (q.castLE i.isLt) - normalPart i x.1.1 w * x.1.1 q) =
          x.1.1 q * w (q.castLE i.isLt) - normalPart i x.1.1 w * x.1.1 q ^ 2 := fun q => by ring
      rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_sub_distrib, ← Finset.mul_sum,
        x.2.2.1, mul_one]
      exact sub_self _, fun d hd => if_pos hd⟩⟩
  left_inv u := by
    obtain ⟨hu, hu0⟩ := (mem_verticalSpace_sphereCylinder i I x.2 u.1).1 u.2
    have hn := normalPart_sphereCoords i x.2.2.1 hu
    refine Subtype.ext (Prod.ext (funext fun q => ?_) (funext fun d => ?_))
    · simp only [hn]
      simp only [sphereCoords, Fin.val_castLE, dif_pos (Nat.le_of_lt_succ q.isLt)]
      ring
    · simp only [hn]
      rcases lt_trichotomy d.val i.val with h | h | h
      · rw [if_pos h, hu0 d h]
      · rw [if_neg h.not_lt, if_pos h, Fin.ext h]
      · simp only [if_neg (Nat.lt_asymm h), if_neg h.ne', sphereCoords, dif_neg (Nat.not_le.2 h)]
  right_inv w := by
    funext d
    simp only [sphereCoords, lt_irrefl, if_false, if_true]
    split_ifs with h h1 h2
    · have e : Fin.castLE i.isLt ⟨d.val, Nat.lt_succ_of_le h⟩ = d := Fin.ext rfl
      rw [e]
      ring
    all_goals first | omega | rfl

/-- The sphere cylinder framed by a linear isomorphism `g` applied to the coordinates. -/
noncomputable def sphereCylinder (I : ∀ d, IntSimplex (k d) 0) (h : HalfFreeBelow i I)
    (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    StrSimplex (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (i.val + 1) n n k 0 :=
  StrSimplex.ofContinuous (sphereCylinderBordism i I h) (fun _ => PUnit.unit) continuous_const
    (fun x => (sphereCylinderCoordsEquiv i I x).trans g) (by
      have h1 : Continuous fun p : verticalBundle (sphereCylinderSet i I) =>
          sphereCoords i p.1.1.1 p.1.2 := by
        refine continuous_pi fun d => ?_
        by_cases hd : d.val ≤ i.val
        · simp only [sphereCoords, dif_pos hd]
          unfold HigherBord.Total
          fun_prop
        · simp only [sphereCoords, dif_neg hd]
          unfold HigherBord.Total
          fun_prop
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin n))).continuous_iff.2
          (continuous_const.prodMk (g.toLinearMap.continuous_of_finiteDimensional.comp h1)))

/-- The triples of the framed sphere cylinder: a point `(v, t)` with `v` on the sphere, the times
before `i` equal to `1/2` and `t` in the box, a vector tangent to it there, and the image under
`g` of the coordinates of the vector. -/
theorem mem_sphereCylinder_iff (I : ∀ d, IntSimplex (k d) 0) (h : HalfFreeBelow i I)
    (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) :
    z ∈ (sphereCylinder i I h g).graphInf ↔
      ∃ (y : Total (i.val + 1) n 0) (u : (Fin (i.val + 1) → ℝ) × (Fin n → ℝ)),
        y ∈ sphereCylinderSet i I ∧ ∑ q, y.1 q * u.1 q = 0 ∧
        (∀ d : Fin n, d.val < i.val → u.2 d = 0) ∧
        z = ((y.toInf, (extendZero (i.val + 1) u.1, u.2)),
          ⟨PUnit.unit, g (sphereCoords i y.1 u)⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_verticalSpace_sphereCylinder i I q.2.1 q.1.2).1 q.2.2
    exact ⟨q.1.1, q.1.2, q.2.1, h1, h2, rfl⟩
  · rintro ⟨y, u, hy, h1, h2, rfl⟩
    exact ⟨⟨(y, u), hy, (mem_verticalSpace_sphereCylinder i I hy u).2 ⟨h1, h2⟩⟩, rfl⟩

/-- The intervals of the links of codimension `i + 1` leave the times `1/2` of the directions
before `i` free. -/
theorem halfFreeBelow_linkIntervals : HalfFreeBelow i (linkIntervals n i.val) := by
  intro d hd j s
  rw [show linkIntervals n i.val d = endIntervals _ from if_pos hd]
  show 1 / 2 < (if (j : ℕ) = 0 then (0 : ℝ) else 3 / 4) ∨
    (if (j : ℕ) = 0 then (1 / 4 : ℝ) else 1) < 1 / 2
  split_ifs
  · right; norm_num
  · left; norm_num

/-- The framed sphere as a framed bordism over the intervals of the links of codimension
`i + 1`. -/
noncomputable def sphereTuple (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌ :=
  ⟨(linkIntervals n i.val, fun _ =>
    (sphereCylinder i (linkIntervals n i.val) (halfFreeBelow_linkIntervals i) g).graphInf),
    ⟨i.val + 1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The framed sphere stays at the height `1/2` of the directions before `i`. -/
theorem sphereTuple_closed (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ z ∈ (sphereTuple i g).1.2 (0 : Fin 1), ∀ d : Fin n, d.val < i.val →
      z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0 := by
  intro z hz d hd
  obtain ⟨y, u, hy, -, h2, rfl⟩ := (mem_sphereCylinder_iff i _ _ g z).1 hz
  exact ⟨hy.2.2 d hd, h2 d hd⟩

/-- The framed sphere is a cylinder in the directions from `i` on. -/
theorem sphereTuple_cylinder (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ z ∈ (sphereTuple i g).1.2 (0 : Fin 1), ∀ t : Fin n → ℝ,
      (∀ d : Fin n, d.val < i.val → t d = z.1.1.2.1 d) →
      ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n i.val) →
      ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) :
        GraphInf (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) ∈
            (sphereTuple i g).1.2 (0 : Fin 1) := by
  intro z hz t ht hbox
  obtain ⟨y, u, hy, h1, h2, rfl⟩ := (mem_sphereCylinder_iff i _ _ g z).1 hz
  exact (mem_sphereCylinder_iff i _ _ g _).2
    ⟨(y.1, t, y.2.2), u, ⟨hbox, hy.2.1, fun d hd => (ht d hd).trans (hy.2.2 d hd)⟩, h1, h2, rfl⟩

/-- The points of the framed sphere fill the unit sphere of the first `i + 1` coordinates and have
no others. -/
theorem sphereTuple_points (g : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (fun z => z.1.1.1) '' (sphereTuple i g).1.2 (0 : Fin 1) =
      {v : ℕ → ℝ | ∑ q : Fin (i.val + 1), v q ^ 2 = 1 ∧ ∀ p, i.val < p → v p = 0} := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, u, hy, -, -, rfl⟩ := (mem_sphereCylinder_iff i _ _ g z).1 hz
    refine ⟨Eq.trans (Finset.sum_congr rfl fun q _ => ?_) hy.2.1, fun p hp => dif_neg (by omega)⟩
    exact congrArg (· ^ 2) (dif_pos q.isLt)
  · rintro ⟨hv, hv0⟩
    let t : Fin n → ℝ := fun d => if d.val = i.val then 7 / 8 else 1 / 2
    have ht : ((t, ExtSimplex.vertex 0) : (Fin n → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals n i.val) := by
      intro d
      simp only [t, linkIntervals]
      rcases lt_trichotomy (d : ℕ) i.val with h | h | h
      · simp only [h.ne, h, if_true, if_false]
        refine ⟨show (0 : ℝ) < 1 / 2 by norm_num, ?_⟩
        show (1 / 2 : ℝ) < if ((Fin.last _ : Fin ((morphismIndex n i.val d).len + 1)) : ℕ) = 0
          then 1 / 4 else 1
        rw [if_neg (by simp [morphismIndex_of_lt h])]
        norm_num
      · simp only [h, lt_irrefl, if_true, if_false]
        exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
      · simp only [h.not_gt, h.ne', if_false]
        exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    let y : Total (i.val + 1) n 0 := (fun q => v q, t, ExtSimplex.vertex 0)
    refine ⟨_, (mem_sphereCylinder_iff i _ _ g _).2
      ⟨y, 0, ⟨ht, hv, fun d hd => if_neg hd.ne⟩, by simp, fun _ _ => rfl, rfl⟩, ?_⟩
    funext p
    show extendZero (i.val + 1) (fun q : Fin (i.val + 1) => v q) p = v p
    by_cases hp : p < i.val + 1
    · exact dif_pos hp
    · exact (dif_neg hp).trans (hv0 p (by omega)).symm

end CobordismSingularities

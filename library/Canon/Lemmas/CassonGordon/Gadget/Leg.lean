/-
The legs of a three-legged gadget.
-/
import Canon.Lemmas.CassonGordon.Model.InducedQuotient
import Canon.Lemmas.CassonGordon.Model.SquareCorners
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Topology.PathAvoidBall
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Legs

A leg is a weight `b` prime to an order `N` with a character of `ℤ/N`.  Its space is induced from
`ℂ²`, without the origin when `N ≠ 1`, on which `ℤ/N` acts with the weights `1` and `b`.  Its
region is `1 < |z₁|`; there, with `u = z₁ / |z₁|`, the invariant coordinates are
`τ = u ^ N / (|z₁| - 1)` and `w = z₂ u ^ (-b)`, which identify the quotient of the region with
`(ℂ ∖ 0) × ℂ`.  The length of `τ` decreases in `|z₁|`, so the orientations are reversed.

## Main definitions and results

* `CassonGordon.Leg`, `CassonGordon.Leg.Plane`, `CassonGordon.Leg.Space`.
* `CassonGordon.Leg.region`, `CassonGordon.Leg.coord`: the region and its coordinates.
* `CassonGordon.Leg.coord_eq_iff`, `exists_coord_eq`, `isLocalDiffeomorphAt_coord`.
-/

open Set Function Filter Topology Metric Manifold
open Knot.CassonGordon.SquareSurface
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- An integer power of a smooth complex function is smooth where the function does not vanish. -/
private theorem contDiffAt_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    {x : E} (hf : ContDiffAt ℝ ∞ f x) (h : f x ≠ 0) (m : ℤ) :
    ContDiffAt ℝ ∞ (fun y => f y ^ m) x := by
  cases m with
  | ofNat n => simpa using hf.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hf.pow (n + 1)).inv (pow_ne_zero _ h)

/-- A weight prime to an order, with a character of the cyclic group of this order. -/
structure Leg (G : Type) [CommGroup G] where
  /-- The order. -/
  order : ℕ
  /-- The order is positive. -/
  [neZero : NeZero order]
  /-- The weight on the second coordinate. -/
  weight : ℤ
  /-- It is prime to the order. -/
  isUnit_weight : IsUnit (weight : ZMod order)
  /-- The character along which the leg is induced. -/
  char : Multiplicative (ZMod order) →* G

instance {G : Type} [CommGroup G] (L : Leg G) : NeZero L.order := L.neZero

namespace Leg

variable {G : Type} [CommGroup G] (L : Leg G)

/-- The rotations of `ℝ⁴`. -/
def rot : Multiplicative (ZMod L.order) →*
    (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
  cornerRot L.order (L.weight : ZMod L.order)

/-- The first complex coordinate. -/
def fst (v : EuclideanSpace ℝ (Fin 4)) : ℂ := (pairEquiv.symm v).1

/-- The second complex coordinate. -/
def snd (v : EuclideanSpace ℝ (Fin 4)) : ℂ := (pairEquiv.symm v).2

/-- The coordinates of a pair. -/
@[simp]
theorem fst_pairEquiv (z : ℂ × ℂ) : fst (pairEquiv z) = z.1 := by simp [fst]

/-- The coordinates of a pair. -/
@[simp]
theorem snd_pairEquiv (z : ℂ × ℂ) : snd (pairEquiv z) = z.2 := by simp [snd]

/-- A vector is the pair of its coordinates. -/
theorem pairEquiv_fst_snd (v : EuclideanSpace ℝ (Fin 4)) : pairEquiv (fst v, snd v) = v :=
  pairEquiv.apply_symm_apply v

/-- The first coordinate is smooth. -/
theorem contDiff_fst : ContDiff ℝ ∞ fst :=
  _root_.contDiff_fst.comp pairEquiv.symm.contDiff

/-- The second coordinate is smooth. -/
theorem contDiff_snd : ContDiff ℝ ∞ snd :=
  _root_.contDiff_snd.comp pairEquiv.symm.contDiff

/-- A rotation of a pair. -/
theorem rot_pairEquiv (h : Multiplicative (ZMod L.order)) (z : ℂ × ℂ) :
    L.rot h (pairEquiv z) = pairEquiv ((ZMod.toCircle h.toAdd : ℂ) * z.1,
      ((ZMod.toCircle h.toAdd : ℂ) ^ L.weight) * z.2) := by
  rw [rot, cornerRot, MonoidHom.mk'_apply, realRot_pairEquiv, ← zsmul_eq_mul,
    AddChar.map_zsmul_eq_zpow, Circle.coe_zpow]

/-- The first coordinate of a rotated vector. -/
theorem fst_rot (h : Multiplicative (ZMod L.order)) (v : EuclideanSpace ℝ (Fin 4)) :
    fst (L.rot h v) = (ZMod.toCircle h.toAdd : ℂ) * fst v := by
  conv_lhs => rw [← pairEquiv_fst_snd v, rot_pairEquiv, fst_pairEquiv]

/-- The second coordinate of a rotated vector. -/
theorem snd_rot (h : Multiplicative (ZMod L.order)) (v : EuclideanSpace ℝ (Fin 4)) :
    snd (L.rot h v) = (ZMod.toCircle h.toAdd : ℂ) ^ L.weight * snd v := by
  conv_lhs => rw [← pairEquiv_fst_snd v, rot_pairEquiv, snd_pairEquiv]

/-- A nontrivial rotation fixes only the origin. -/
theorem eq_one_of_rot_eq {h : Multiplicative (ZMod L.order)} {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ≠ 0) (e : L.rot h v = v) : h = 1 := by
  have key : ∀ {c z : ℂ}, z ≠ 0 → c * z = z → c = 1 := fun hz e => (mul_eq_right₀ hz).1 e
  have hone : ∀ j : ZMod L.order, (ZMod.toCircle j : ℂ) = 1 → j = 0 := fun j hj =>
    ZMod.injective_toCircle (by rw [AddChar.map_zero_eq_one]; exact Subtype.ext hj)
  rcases eq_or_ne (fst v) 0 with h1 | h1
  · have h2 : snd v ≠ 0 := fun h2 => hv (by
      rw [← pairEquiv_fst_snd v, h1, h2]
      exact map_zero pairEquiv)
    have h3 := key h2 ((L.snd_rot h v).symm.trans (congrArg snd e))
    rw [← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul] at h3
    exact toAdd_eq_zero.1 ((L.isUnit_weight.mul_right_eq_zero).1 (hone _ h3))
  · exact toAdd_eq_zero.1 (hone _ (key h1 ((L.fst_rot h v).symm.trans (congrArg fst e))))

/-- The points of the leg: all of `ℂ²` if the order is one, all but the origin otherwise. -/
def points : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{v | v ≠ 0 ∨ L.order = 1}, by
    by_cases hN : L.order = 1
    · simp [hN]
    · simp only [hN, or_false]
      exact isOpen_ne⟩

/-- The points of the leg as a space. -/
abbrev Plane : Type := ↥L.points

/-- The rotations keep the points. -/
theorem rot_mem (h : Multiplicative (ZMod L.order)) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ L.points) : L.rot h v ∈ L.points :=
  hv.imp_left fun hv e => hv ((L.rot h).map_eq_zero_iff.1 e)

instance : MulAction (Multiplicative (ZMod L.order)) L.Plane where
  smul h x := ⟨L.rot h x, L.rot_mem h x.2⟩
  one_smul x := Subtype.ext (by
    show L.rot 1 (x : EuclideanSpace ℝ (Fin 4)) = x
    rw [map_one]
    rfl)
  mul_smul h h' x := Subtype.ext (by
    show L.rot (h * h') (x : EuclideanSpace ℝ (Fin 4)) = L.rot h (L.rot h' x)
    rw [map_mul]
    rfl)

/-- The action on the points. -/
theorem coe_smul (h : Multiplicative (ZMod L.order)) (x : L.Plane) :
    ((h • x : L.Plane) : EuclideanSpace ℝ (Fin 4)) = L.rot h x := rfl

instance : ContinuousConstSMul (Multiplicative (ZMod L.order)) L.Plane :=
  ⟨fun h => ((L.rot h).continuous.comp continuous_subtype_val).subtype_mk _⟩

instance : IsCancelSMul (Multiplicative (ZMod L.order)) L.Plane where
  right_cancel' h h' x e := by
    have e' : (h'⁻¹ * h) • x = x := by rw [mul_smul, e, inv_smul_smul]
    rcases x.2 with hx | hN
    · exact (inv_mul_eq_one.1 (L.eq_one_of_rot_eq hx (congrArg Subtype.val e'))).symm
    · have : Subsingleton (ZMod L.order) := by rw [hN]; infer_instance
      exact Multiplicative.toAdd.injective (Subsingleton.elim _ _)

instance : LocallyCompactSpace L.Plane :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) L.Plane

/-- The action on the points is smooth. -/
theorem contMDiff_smul (h : Multiplicative (ZMod L.order)) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : L.Plane → L.Plane) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1
    ((L.rot h).toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val)

/-- The space of the leg, induced along the character. -/
abbrev Space : Type := InducedQuotient L.char L.Plane

/-- The space of the leg is a manifold. -/
theorem isManifold_space : IsManifold (𝓡 4) ∞ L.Space := isManifold_inducedQuotient L.contMDiff_smul

/-! ### The region -/

/-- The region along which a leg is glued. -/
def region : Set (EuclideanSpace ℝ (Fin 4)) := {v | 1 < ‖fst v‖}

/-- The points of the region. -/
theorem mem_region {v : EuclideanSpace ℝ (Fin 4)} : v ∈ region ↔ 1 < ‖fst v‖ := Iff.rfl

/-- The region is open. -/
theorem isOpen_region : IsOpen region := isOpen_lt continuous_const contDiff_fst.continuous.norm

/-- The region lies in the points of the leg. -/
theorem mem_points_of_mem_region {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) :
    v ∈ L.points :=
  Or.inl fun e => by
    rw [mem_region, e] at hv
    simp [fst] at hv
    linarith

/-- The rotations keep the region. -/
theorem rot_mem_region_iff (h : Multiplicative (ZMod L.order)) {v : EuclideanSpace ℝ (Fin 4)} :
    L.rot h v ∈ region ↔ v ∈ region := by
  rw [mem_region, mem_region, fst_rot, norm_mul, Circle.norm_coe, one_mul]

/-- The region is connected. -/
theorem isPreconnected_region : IsPreconnected region := by
  have h : region = pairEquiv '' ({z : ℂ | 1 < ‖z‖} ×ˢ univ) := by
    ext v
    refine ⟨fun hv => ⟨(fst v, snd v), ⟨hv, trivial⟩, pairEquiv_fst_snd v⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rw [mem_region, fst_pairEquiv]
    exact hz.1
  have h1 : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
    have := (_root_.isPathConnected_compl_closedBall (F := ℂ)
      (by simp [Complex.rank_real_complex]) zero_le_one).isConnected.isPreconnected
    convert this using 1
    ext z
    simp
  rw [h]
  exact (h1.prod isPreconnected_univ).image _ pairEquiv.continuous.continuousOn

/-- The unit vector of the first coordinate. -/
def unit (v : EuclideanSpace ℝ (Fin 4)) : ℂ := fst v / ‖fst v‖

/-- **The coordinates on the region**, `u ^ N / (|z₁| - 1)` and `z₂ u ^ (-b)`. -/
def coord (v : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (unit v ^ L.order / ((‖fst v‖ - 1 : ℝ) : ℂ), snd v * unit v ^ (-L.weight))

/-- The first coordinate does not vanish on the region. -/
theorem fst_ne_zero {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) : fst v ≠ 0 := fun e => by
  rw [mem_region, e, norm_zero] at hv
  linarith

/-- The unit vector has norm one. -/
theorem norm_unit {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) : ‖unit v‖ = 1 := by
  rw [unit, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.2 (fst_ne_zero hv))]

/-- The unit vector does not vanish on the region. -/
theorem unit_ne_zero {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) : unit v ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_unit hv).trans_ne one_ne_zero)

/-- The first coordinate is its length times its unit vector. -/
theorem norm_mul_unit {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) :
    (‖fst v‖ : ℂ) * unit v = fst v :=
  mul_div_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.2 (fst_ne_zero hv)))

/-- The length of the first coordinate of the coordinates. -/
theorem norm_coord_fst {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) :
    ‖(L.coord v).1‖ = (‖fst v‖ - 1)⁻¹ := by
  rw [coord, norm_div, norm_pow, norm_unit hv, one_pow, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 (mem_region.1 hv).le), one_div]

/-- The length of the second coordinate. -/
theorem norm_coord_snd {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) :
    ‖(L.coord v).2‖ = ‖snd v‖ := by
  rw [coord, norm_mul, norm_zpow, norm_unit hv, one_zpow, mul_one]

/-- The first coordinate of the coordinates does not vanish. -/
theorem coord_fst_ne_zero {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) :
    (L.coord v).1 ≠ 0 :=
  norm_ne_zero_iff.1 (by
    rw [L.norm_coord_fst hv]
    exact inv_ne_zero (sub_ne_zero.2 (mem_region.1 hv).ne'))

/-- The coordinates are invariant. -/
theorem coord_rot (h : Multiplicative (ZMod L.order)) (v : EuclideanSpace ℝ (Fin 4)) :
    L.coord (L.rot h v) = L.coord v := by
  have hu : unit (L.rot h v) = (ZMod.toCircle h.toAdd : ℂ) * unit v := by
    rw [unit, unit, fst_rot, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  have hN : (ZMod.toCircle h.toAdd : ℂ) ^ L.order = 1 := by
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, Circle.coe_one]
  refine Prod.ext ?_ ?_
  · show unit (L.rot h v) ^ L.order / _ = _
    rw [hu, mul_pow, hN, one_mul, fst_rot, norm_mul, Circle.norm_coe, one_mul]
    rfl
  · show snd (L.rot h v) * unit (L.rot h v) ^ (-L.weight) = _
    rw [hu, snd_rot, mul_zpow, zpow_neg, coord]
    field_simp [Circle.coe_ne_zero]

/-- The coordinates determine the orbit. -/
theorem coord_eq_iff {v v' : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) (hv' : v' ∈ region) :
    L.coord v = L.coord v' ↔ ∃ h : Multiplicative (ZMod L.order), L.rot h v = v' := by
  refine ⟨fun e => ?_, fun ⟨h, e⟩ => e ▸ (L.coord_rot h v).symm⟩
  have hr : ‖fst v‖ = ‖fst v'‖ := by
    have h1 := congrArg (fun p => ‖p.1‖) e
    simp only [L.norm_coord_fst hv, L.norm_coord_fst hv', inv_inj] at h1
    linarith
  have hu := unit_ne_zero hv
  have hroot : (unit v' / unit v) ^ L.order = 1 := by
    have h1 : unit v ^ L.order / _ = unit v' ^ L.order / _ := congrArg Prod.fst e
    rw [hr, div_left_inj' (by exact_mod_cast sub_ne_zero.2 (mem_region.1 hv').ne')] at h1
    rw [div_pow, h1, div_self (pow_ne_zero _ (unit_ne_zero hv'))]
  obtain ⟨j, -, hj⟩ := (Complex.isPrimitiveRoot_exp L.order (NeZero.ne _)).eq_pow_of_pow_eq_one
    hroot
  refine ⟨Multiplicative.ofAdd (j : ZMod L.order), ?_⟩
  have hζ : (ZMod.toCircle ((j : ZMod L.order)) : ℂ) = unit v' / unit v := by
    rw [← hj, ← Complex.exp_nat_mul, ZMod.toCircle_natCast]
    congr 1
    ring
  rw [← pairEquiv_fst_snd (L.rot _ v), ← pairEquiv_fst_snd v']
  congr 1
  refine Prod.ext ?_ ?_
  · show fst (L.rot _ v) = fst v'
    rw [fst_rot]
    show (ZMod.toCircle (j : ZMod L.order) : ℂ) * fst v = fst v'
    rw [hζ, ← norm_mul_unit hv, ← norm_mul_unit hv', hr]
    field_simp
  · have h2 : snd v * unit v ^ (-L.weight) = snd v' * unit v' ^ (-L.weight) :=
      congrArg Prod.snd e
    show snd (L.rot _ v) = snd v'
    rw [snd_rot]
    show (ZMod.toCircle (j : ZMod L.order) : ℂ) ^ L.weight * snd v = snd v'
    rw [hζ, div_zpow]
    have hu' := zpow_ne_zero L.weight (unit_ne_zero hv')
    have hu₂ := zpow_ne_zero L.weight hu
    rw [zpow_neg, zpow_neg] at h2
    field_simp at h2 ⊢
    linear_combination h2

/-- The coordinates take every value with nonzero first entry. -/
theorem exists_coord_eq {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    ∃ v ∈ region, L.coord v = p := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (p.1 / (‖p.1‖ : ℂ)) (NeZero.pos L.order)
  have hn : (0 : ℝ) < ‖p.1‖ := norm_pos_iff.2 hp
  have hu1 : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne'] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (NeZero.ne _)).1 h
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero)
  set r : ℝ := 1 + ‖p.1‖⁻¹ with hr
  have hr1 : 1 < r := by rw [hr]; linarith [inv_pos.2 hn]
  set v := pairEquiv ((r : ℂ) * u, p.2 * u ^ L.weight) with hv
  have hf : ‖fst v‖ = r := by
    rw [hv, fst_pairEquiv, norm_mul, Complex.norm_real, hu1, mul_one,
      Real.norm_of_nonneg (zero_le_one.trans hr1.le)]
  have hmem : v ∈ region := by rw [mem_region, hf]; exact hr1
  have hunit : unit v = u := by
    rw [unit, hf, hv, fst_pairEquiv, mul_comm, mul_div_assoc, div_self (by
      exact_mod_cast (zero_lt_one.trans hr1).ne'), mul_one]
  refine ⟨v, hmem, Prod.ext ?_ ?_⟩
  · show unit v ^ L.order / _ = p.1
    rw [hunit, hu, hf, hr, add_sub_cancel_left, Complex.ofReal_inv, div_inv_eq_mul,
      div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  · show snd v * unit v ^ (-L.weight) = p.2
    rw [hunit, hv, snd_pairEquiv, mul_assoc, ← zpow_add₀ hu0, add_neg_cancel, zpow_zero, mul_one]

/-- The unit vector is smooth on the region. -/
theorem contDiffAt_unit {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) :
    ContDiffAt ℝ ∞ unit v := by
  have h : ContDiffAt ℝ ∞ (fun y => (‖fst y‖ : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (contDiff_fst.contDiffAt.norm ℝ (fst_ne_zero hv))
  exact contDiff_fst.contDiffAt.mul
    (h.inv (by exact_mod_cast norm_ne_zero_iff.2 (fst_ne_zero hv)))

/-- The coordinates are smooth on the region. -/
theorem contDiffAt_coord {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ region) :
    ContDiffAt ℝ ∞ L.coord v := by
  have hu := contDiffAt_unit hv
  have h : ContDiffAt ℝ ∞ (fun y => ((‖fst y‖ - 1 : ℝ) : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v
      ((contDiff_fst.contDiffAt.norm ℝ (fst_ne_zero hv)).sub contDiffAt_const)
  have h0 : ((‖fst v‖ - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.2 (mem_region.1 hv).ne'
  refine ContDiffAt.prodMk (((hu.pow _).mul (h.inv h0)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => div_eq_mul_inv _ _)) (contDiff_snd.contDiffAt.mul
    (contDiffAt_zpow hu (unit_ne_zero hv) _))

/-- **The coordinates are a local diffeomorphism** on the region. -/
theorem isLocalDiffeomorphAt_coord {v₀ : EuclideanSpace ℝ (Fin 4)} (hv₀ : v₀ ∈ region) :
    IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ L.coord v₀ := by
  set u₀ := unit v₀
  have hu₀ := unit_ne_zero hv₀
  -- a left inverse near the point
  let root : ℂ → ℂ := fun τ =>
    u₀ * Complex.exp (Complex.log (τ / (‖τ‖ : ℂ) / u₀ ^ L.order) / L.order)
  let back : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p =>
    pairEquiv (((1 + ‖p.1‖⁻¹ : ℝ) : ℂ) * root p.1, p.2 * root p.1 ^ L.weight)
  have hq : ContinuousAt (fun v => unit v / u₀) v₀ :=
    (contDiffAt_unit hv₀).continuousAt.div_const _
  have hq1 : unit v₀ / u₀ = 1 := div_self hu₀
  have hlog : ContinuousAt (fun v => Complex.log (unit v / u₀)) v₀ :=
    ContinuousAt.comp' (by rw [hq1]; exact continuousAt_clog Complex.one_mem_slitPlane) hq
  have hN : (0 : ℝ) < L.order := by exact_mod_cast NeZero.pos L.order
  have hnear : ∀ᶠ v in 𝓝 v₀, v ∈ region ∧ unit v / u₀ ∈ Complex.slitPlane ∧
      |(Complex.log (unit v / u₀)).im| * L.order < Real.pi := by
    refine (isOpen_region.eventually_mem hv₀).and (((hq.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by rw [hq1]; exact Complex.one_mem_slitPlane))).and
      ((((Complex.continuous_im.continuousAt.comp hlog).abs.mul continuousAt_const).eventually_lt
        continuousAt_const ?_))))
    simp [hq1, Real.pi_pos]
  have hleft : back ∘ L.coord =ᶠ[𝓝 v₀] id := by
    filter_upwards [hnear] with v hv
    obtain ⟨hv, hslit, him⟩ := hv
    have hθ : (L.coord v).1 / (‖(L.coord v).1‖ : ℂ) = unit v ^ L.order := by
      have h0 : ((‖fst v‖ - 1 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.2 (mem_region.1 hv).ne'
      rw [L.norm_coord_fst hv, Complex.ofReal_inv, div_inv_eq_mul, coord, div_mul_cancel₀ _ h0]
    have hne : unit v / u₀ ≠ 0 := div_ne_zero (unit_ne_zero hv) hu₀
    have hroot : root (L.coord v).1 = unit v := by
      simp only [root]
      have hb : |((L.order : ℂ) * Complex.log (unit v / u₀)).im| < Real.pi := by
        rwa [← Complex.ofReal_natCast, Complex.im_ofReal_mul, abs_mul, abs_of_pos hN, mul_comm]
      rw [hθ, ← div_pow]
      nth_rw 1 [← Complex.exp_log hne]
      rw [← Complex.exp_nat_mul, Complex.log_exp (abs_lt.1 hb).1 (abs_lt.1 hb).2.le,
        mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne'), Complex.exp_log hne,
        mul_div_cancel₀ _ hu₀]
    show back (L.coord v) = v
    simp only [back, hroot, L.norm_coord_fst hv, inv_inv, add_sub_cancel, norm_mul_unit hv]
    rw [coord, mul_assoc, ← zpow_add₀ (unit_ne_zero hv), neg_add_cancel, zpow_zero, mul_one,
      pairEquiv_fst_snd]
  have hτ := L.coord_fst_ne_zero hv₀
  have hθ0 : (L.coord v₀).1 / (‖(L.coord v₀).1‖ : ℂ) / u₀ ^ L.order = 1 := by
    have h0 : ((‖fst v₀‖ - 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.2 (mem_region.1 hv₀).ne'
    rw [L.norm_coord_fst hv₀, Complex.ofReal_inv, div_inv_eq_mul, coord, div_mul_cancel₀ _ h0,
      div_self (pow_ne_zero _ hu₀)]
  have hnorm : ContDiffAt ℝ ∞ (fun τ : ℂ => (‖τ‖ : ℂ)) (L.coord v₀).1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ hτ)
  have hrootd : ContDiffAt ℝ ∞ root (L.coord v₀).1 :=
    contDiffAt_const.mul ((((((analyticAt_clog (by
      rw [hθ0]; exact Complex.one_mem_slitPlane :
        (L.coord v₀).1 / (‖(L.coord v₀).1‖ : ℂ) / u₀ ^ L.order ∈ Complex.slitPlane)).contDiffAt
      (n := ∞)).restrict_scalars ℝ).comp (L.coord v₀).1 ((contDiffAt_id.mul (hnorm.inv
        (by exact_mod_cast norm_ne_zero_iff.2 hτ))).div_const _)).div_const _).cexp)
  have hbackd : DifferentiableAt ℝ back (L.coord v₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => root p.1) (L.coord v₀) :=
      hrootd.comp _ _root_.contDiffAt_fst
    have h2 : DifferentiableAt ℝ (fun p : ℂ × ℂ => root p.1 ^ L.weight) (L.coord v₀) :=
      (contDiffAt_zpow h1 (mul_ne_zero hu₀ (Complex.exp_ne_zero _)) _).differentiableAt (by simp)
    exact pairEquiv.differentiableAt.comp _ ((((Complex.ofRealCLM.differentiableAt.comp _
      ((differentiableAt_const _).add ((((contDiffAt_norm ℝ (n := ∞) hτ).differentiableAt (by simp)).comp _
        differentiableAt_fst).inv (norm_ne_zero_iff.2 hτ)))).mul
      (h1.differentiableAt (by simp)))).prodMk (differentiableAt_snd.mul h2))
  have hd := ((L.contDiffAt_coord hv₀).differentiableAt (by simp)).hasFDerivAt
  have hcomp : (fderiv ℝ back (L.coord v₀)).comp (fderiv ℝ L.coord v₀) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (hbackd.hasFDerivAt.comp v₀ hd).unique
      ((hasFDerivAt_id v₀).congr_of_eventuallyEq hleft)
  have hinj : Injective (fderiv ℝ L.coord v₀) :=
    Function.LeftInverse.injective (g := fderiv ℝ back (L.coord v₀))
      fun x => congrArg (fun f : EuclideanSpace ℝ (Fin 4) →L[ℝ] _ => f x) hcomp
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    ((isOpen_region.eventually_mem hv₀).mono fun y hy => L.contDiffAt_coord hy) hd ⟨hinj, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ L.coord v₀).toLinearMap) ?_).1 hinj
  rw [finrank_euclideanSpace_fin, Module.finrank_prod, Complex.finrank_real_complex]

end Leg

end CassonGordon

end

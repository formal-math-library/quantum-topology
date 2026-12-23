/-
Two circles of the 3-sphere in standard form.
-/
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Knot.SolidTorusSpread
import Canon.Lemmas.TopManifold.FiniteHomogeneity
import Canon.FurtherTheorems.GraphKnot.Proofs.SeifertModel

/-!
# Two circles of the 3-sphere in standard form

Let two circles of the 3-sphere be orbits of a linear circle action, or the ring and a key of a key
chain, and let the complement of the first be an open solid torus.  Then a homeomorphism of the
sphere makes the first an axis, and the second a curve on a torus about the complementary axis.
Indeed an orbit off the axes is a torus knot, and the group of a torus knot is commutative only if
the knot winds once about one of the axes.

## Main results

* `FurtherTheorems.GraphKnot.exists_image_linearOrbit_eq_torusKnot`: an orbit off the axes is a torus
  knot up to a homeomorphism of the sphere.
* `FurtherTheorems.GraphKnot.exists_standard_pair`
-/

noncomputable section

open Set Topology Metric
open Canon Canon.SphereThree
open Knot (joinPoint orbitCoord fibreUnion)

namespace FurtherTheorems.GraphKnot

/-! ### Orbits off the axes -/

/-- The group `⟨x, y | x ^ p = y ^ q⟩` is not commutative if neither `p` nor `q` is `0`, `1` or
`-1`. -/
theorem exists_mul_ne_mul_zpowRelator {p q : ℤ} (hp : p.natAbs ≠ 1) (hp0 : p ≠ 0)
    (hq : q.natAbs ≠ 1) (hq0 : q ≠ 0) :
    ∃ g h : PresentedGroup {FreeGroup.zpowRelator p q}, g * h ≠ h * g := by
  have hroot : ∀ n : ℤ, n.natAbs ≠ 1 → n ≠ 0 → ∃ ζ : ℂˣ, (ζ : ℂ) ≠ 1 ∧ ζ ^ n = 1 :=
    fun n h1 h0 => by
      have h := Complex.isPrimitiveRoot_exp n.natAbs (Int.natAbs_ne_zero.2 h0)
      refine ⟨(h.isUnit (Int.natAbs_ne_zero.2 h0)).unit, h.ne_one (by omega), ?_⟩
      exact pow_natAbs_eq_one.1 (Units.ext (by simpa using h.pow_eq_one))
  obtain ⟨ζ, hζ, hζp⟩ := hroot p hp hp0
  obtain ⟨ξ, hξ, hξq⟩ := hroot q hq hq0
  -- two rotations of the plane about different points
  let x : Equiv.Perm ℂ := MulAction.toPermHom ℂˣ ℂ ζ
  let y : Equiv.Perm ℂ := Equiv.addRight 1 * MulAction.toPermHom ℂˣ ℂ ξ * (Equiv.addRight 1)⁻¹
  obtain ⟨φ, hφ⟩ := (PresentedGroup.zpowRelatorHomEquiv p q (Equiv.Perm ℂ)).surjective
    ⟨(x, y), by
      show x ^ p = y ^ q
      rw [conj_zpow, ← map_zpow, ← map_zpow, hζp, hξq, map_one, mul_one, mul_inv_cancel]⟩
  have hx : φ (PresentedGroup.of 0) = x := congrArg (fun c => c.1.1) hφ
  have hy : φ (PresentedGroup.of 1) = y := congrArg (fun c => c.1.2) hφ
  refine ⟨PresentedGroup.of 0, PresentedGroup.of 1, fun h => ?_⟩
  have h1 := congrArg (fun g => φ g (1 : ℂ)) h
  simp only [map_mul, hx, hy] at h1
  have h2 : (ζ : ℂ) * (ξ * (1 + -1) + 1) = ξ * (ζ * 1 + -1) + 1 := h1
  have h3 : ((ζ : ℂ) - 1) * (1 - ξ) = 0 := by linear_combination h2
  exact (mul_eq_zero.1 h3).elim (fun h => hζ (sub_eq_zero.1 h)) fun h => hξ (sub_eq_zero.1 h).symm

/-- An orbit off the axes is carried to a torus knot by a homeomorphism of the 3-sphere. -/
theorem exists_image_linearOrbit_eq_torusKnot {a b : ℤ} (hab : Int.gcd b a = 1) (ha : a ≠ 0)
    (hb : b ≠ 0) {p : SphereThree} (h1 : firstCoord p ≠ 0) (h2 : secondCoord p ≠ 0) :
    ∃ h : SphereThree ≃ₜ SphereThree,
      h '' linearOrbit a b p = (Knot.torusKnot b a hab).carrier := by
  have hco : IsCoprime a b := (Int.isCoprime_iff_gcd_eq_one.2 hab).symm
  obtain ⟨x, rfl⟩ := Knot.surjective_joinPoint p
  have hx0 : x.1 ≠ 0 := fun h => h1 ((Knot.coord_one_joinPoint x).trans (by simp [h]))
  have hx1 : x.1 ≠ 1 := fun h => h2 ((Knot.coord_two_joinPoint x).trans (by simp [h]))
  obtain ⟨r, hr⟩ : ∃ r : unitInterval, (r : ℝ) ^ 2 = 1 / 2 :=
    ⟨⟨√(1 / 2), Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by norm_num)⟩, Real.sq_sqrt (by norm_num)⟩
  have hr0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have hr1 : r ≠ 1 := fun h => by norm_num [h] at hr
  obtain ⟨h, -, -, hh⟩ := Knot.ambientIsotopic_fibreUnion_of_injective hco
    (c := fun _ : Fin 1 => orbitCoord a b x) (Function.injective_of_subsingleton _)
    (fun _ => ⟨hx0, hx1⟩) ⟨hr0, hr1⟩ (fun _ => 1) (Function.injective_of_subsingleton _) ∅
  have e1 : linearOrbit a b (joinPoint x) =
      fibreUnion a b (range fun _ : Fin 1 => orbitCoord a b x) ∅ := by
    ext y
    obtain ⟨y, rfl⟩ := Knot.surjective_joinPoint y
    rw [Knot.joinPoint_mem_fibreUnion_iff (by rintro _ ⟨_, rfl⟩; exact ⟨hx0, hx1⟩)]
    refine (Knot.exists_zpow_joinPoint_iff hco ha hb x y).trans ?_
    simp only [hx0, hx1, false_or, range_const, mem_singleton_iff, mem_empty_iff_false, false_and,
      or_false]
    exact and_iff_right_of_imp fun h : orbitCoord a b y = orbitCoord a b x => (Prod.ext_iff.1 h).1
  have e2 : fibreUnion a b (range fun _ : Fin 1 => (r, (1 : Circle))) ∅ =
      (Knot.torusKnot b a hab).carrier := by
    ext y
    obtain ⟨y, rfl⟩ := Knot.surjective_joinPoint y
    rw [Knot.joinPoint_mem_fibreUnion_iff (by rintro _ ⟨_, rfl⟩; exact ⟨hr0, hr1⟩),
      Knot.mem_carrier_torusKnot_iff_dir]
    have h3 : (Knot.complexCoordinates (joinPoint y).1).1 = (y.1 : ℝ) • (y.2.1 : ℂ) :=
      Knot.coord_one_joinPoint y
    have h4 : (Knot.complexCoordinates (joinPoint y).1).2 = √(1 - (y.1 : ℝ) ^ 2) • (y.2.2 : ℂ) :=
      Knot.coord_two_joinPoint y
    have h5 : (y.1 : ℝ) ^ 2 = 1 / 2 ↔ y.1 = r := by
      rw [← hr, sq_eq_sq₀ y.1.2.1 r.2.1, Subtype.ext_iff]
    simp only [range_const, mem_singleton_iff, mem_empty_iff_false, false_and, or_false]
    rw [h3, h4, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs, h5]
    refine Prod.ext_iff.trans (and_congr_right fun h6 : y.1 = r => ?_)
    have h7 : 0 < 1 - (y.1 : ℝ) ^ 2 := by rw [h6, hr]; norm_num
    have h8 : 0 < (y.1 : ℝ) := h6 ▸ unitInterval.pos_iff_ne_zero.2 hr0
    rw [Knot.TorusComplement.dir_smul h8, Knot.TorusComplement.dir_smul (Real.sqrt_pos.2 h7),
      Knot.TorusComplement.dir_coe, Knot.TorusComplement.dir_coe, ← Circle.coe_zpow,
      ← Circle.coe_zpow, Circle.coe_inj]
    exact div_eq_one
  exact ⟨h 1, by rw [e1, hh, e2]⟩

/-- An orbit off the axes whose complement is an open solid torus winds once about one of the
axes. -/
theorem natAbs_eq_one_of_homeomorph_compl {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    {p : SphereThree} (h1 : firstCoord p ≠ 0) (h2 : secondCoord p ≠ 0)
    (hC : Nonempty (↥(linearOrbit a b p)ᶜ ≃ₜ Circle × ℂ)) : a.natAbs = 1 ∨ b.natAbs = 1 := by
  by_contra! h
  have hg : Int.gcd b a = 1 := Int.isCoprime_iff_gcd_eq_one.1 hab.symm
  obtain ⟨g, hg'⟩ := exists_image_linearOrbit_eq_torusKnot hg ha hb h1 h2
  obtain ⟨e⟩ := hC
  let F : ↥(Knot.torusKnot b a hg).complement ≃ₜ Circle × ℂ :=
    (g.subtype fun x => by
      change x ∈ (linearOrbit a b p)ᶜ ↔ g x ∈ (Knot.torusKnot b a hg).carrierᶜ
      rw [← hg', mem_compl_iff, mem_compl_iff, g.injective.mem_set_image]).symm.trans e
  let E := (F.toHomotopyEquiv.trans ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
    (ContractibleSpace.hequiv ℂ Unit).some)).trans (Homeomorph.prodPUnit Circle).toHomotopyEquiv
  let x := F.symm (1, 0)
  obtain ⟨G⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_torusKnot b a hg x
  obtain ⟨u, v, huv⟩ := exists_mul_ne_mul_zpowRelator h.2 hb h.1 ha
  let H := (G.symm.trans (FundamentalGroup.mulEquivOfHomotopyEquiv E x)).trans
    (Circle.fundamentalGroupEquiv _)
  exact huv (H.injective (by rw [map_mul, map_mul, mul_comm]))

/-! ### Orbits in coordinates -/

/-- A point lies on its orbit. -/
theorem mem_linearOrbit_self (a b : ℤ) (p : SphereThree) : p ∈ linearOrbit a b p :=
  ⟨1, by simp, by simp⟩

/-- The orbits do not change with the sign of the weights. -/
theorem linearOrbit_neg_neg (a b : ℤ) (p : SphereThree) :
    linearOrbit (-a) (-b) p = linearOrbit a b p := by
  ext y
  refine (Equiv.inv Circle).exists_congr fun θ => ?_
  rw [zpow_neg, zpow_neg, Equiv.inv_apply, inv_zpow, inv_zpow]

/-- The exchange of the coordinates exchanges the weights. -/
theorem sphereSwap_image_linearOrbit (a b : ℤ) (p : SphereThree) :
    sphereSwap '' linearOrbit a b p = linearOrbit b a (sphereSwap p) := by
  ext y
  obtain ⟨x, rfl⟩ := sphereSwap.surjective y
  rw [sphereSwap.injective.mem_set_image]
  exact exists_congr fun θ => and_comm

/-- An orbit on the circle `z₁ = 0` is the circle. -/
theorem linearOrbit_eq_of_firstCoord (a : ℤ) {b : ℤ} (hb : b ≠ 0) {p : SphereThree}
    (hp : firstCoord p = 0) : linearOrbit a b p = {y | firstCoord y = 0} := by
  have h : ∀ y : SphereThree, firstCoord y = 0 → ∃ u : Circle, secondCoord y = u := fun y hy => by
    have h1 := norm_sq_firstCoord_add y
    rw [hy, norm_zero, zero_pow two_ne_zero, zero_add,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h1
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
  obtain ⟨u, hu⟩ := h p hp
  refine Subset.antisymm (fun y ⟨θ, hy, _⟩ => by rw [hp, mul_zero] at hy; exact hy) fun y hy => ?_
  obtain ⟨v, hv⟩ := h y hy
  obtain ⟨θ, hθ⟩ := Knot.exists_zpow_eq_circle hb (v * u⁻¹)
  exact ⟨θ, by rw [hp, mul_zero]; exact hy,
    by rw [hθ, hu, hv, ← Circle.coe_mul, inv_mul_cancel_right]⟩

/-- A key is an orbit of the rotation about the ring. -/
theorem exists_key_eq_linearOrbit {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ q, firstCoord q ≠ 0 ∧ {y | secondCoord y = c} = linearOrbit 1 0 q := by
  have h : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hr : √(1 - ‖c‖ ^ 2) ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt h.le
  refine ⟨spherePoint √(1 - ‖c‖ ^ 2) c ?_, Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 h), ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hr, sub_add_cancel]
  · ext y
    simp only [linearOrbit, zpow_one, zpow_zero, Circle.coe_one, one_mul, firstCoord_spherePoint,
      secondCoord_spherePoint, mem_ofPred_eq, exists_and_right]
    refine (and_iff_right_of_imp fun hy => ⟨Circle.exp (Complex.arg (firstCoord y)), ?_⟩).symm
    have h1 := norm_sq_firstCoord_add y
    rw [hy] at h1
    rw [← eq_sub_of_add_eq h1, Real.sqrt_sq (norm_nonneg _), mul_comm, Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]

/-- An orbit in the coordinates of the standard solid torus. -/
theorem linearOrbit_sphereTube (a b : ℤ) (u : Circle) (v : ℂ) :
    linearOrbit a b (sphereTube (u, v)) =
      range fun θ : Circle => sphereTube (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v) := by
  have h (θ : Circle) : √(1 + ‖((θ ^ b : Circle) : ℂ) * v‖ ^ 2) = √(1 + ‖v‖ ^ 2) := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  have h1 (θ : Circle) : firstCoord (sphereTube (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v)) =
      ((θ ^ a : Circle) : ℂ) * firstCoord (sphereTube (u, v)) := by
    rw [firstCoord_sphereTube, firstCoord_sphereTube, h, Circle.coe_mul, mul_smul_comm]
  have h2 (θ : Circle) : secondCoord (sphereTube (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v)) =
      ((θ ^ b : Circle) : ℂ) * secondCoord (sphereTube (u, v)) := by
    rw [secondCoord_sphereTube, secondCoord_sphereTube, h, mul_smul_comm]
  ext y
  refine exists_congr fun θ => ⟨fun hy => ?_, ?_⟩
  · exact eq_of_coord_eq ((h1 θ).trans hy.1.symm) ((h2 θ).trans hy.2.symm)
  · rintro rfl
    exact ⟨h1 θ, h2 θ⟩

/-! ### Moving an orbit to the axis -/

/-- A homeomorphism of the 3-sphere that keeps the circle `z₁ = 0` moves an orbit of weights `1`
and `b` onto the circle `z₂ = 0`, and carries orbits to orbits. -/
theorem exists_homeomorph_linearOrbit_one (b : ℤ) {p : SphereThree} (hp : firstCoord p ≠ 0) :
    ∃ g : SphereThree ≃ₜ SphereThree, g '' {y | firstCoord y = 0} = {y | firstCoord y = 0} ∧
      (∃ p', secondCoord p' = 0 ∧ g '' linearOrbit 1 b p = linearOrbit 1 b p') ∧
      ∀ q, firstCoord q ≠ 0 → ∃ q', g '' linearOrbit 1 b q = linearOrbit 1 b q' := by
  obtain ⟨u, v, rfl⟩ := exists_sphereTube_eq hp
  -- the orbits are the fibres over the points of a disc, and a point of it moves to the centre
  let c : Circle → ℂ → ℂ := fun x w => ((x ^ b : Circle) : ℂ) * w
  have hmul : ∀ x y w, c x (c y w) = c (x * y) w := fun x y w => by
    simp only [c]
    rw [← mul_assoc, ← Circle.coe_mul, ← mul_zpow]
  have hone : ∀ w, c 1 w = w := fun w => by simp [c]
  have hnorm : ∀ x w, ‖c x w‖ = ‖w‖ := fun x w => by
    simp only [c]
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hpow : Continuous fun x : Circle × ℂ => x.1 ^ b := continuous_fst.zpow b
  have hcont : Continuous fun x : Circle × ℂ => c x.1 x.2 :=
    (continuous_subtype_val.comp hpow).mul continuous_snd
  obtain ⟨φ, hφ, hφ'⟩ := TopManifold.exists_homeomorph_push_of_norm_lt (c u⁻¹ v)
    (v := -c u⁻¹ v) (r := ‖v‖ + 1) (by simp [hnorm])
  let F : (ℂ ≃ₜ ℂ) → Circle × ℂ → Circle × ℂ := fun ψ x => (x.1, c x.1 (ψ (c x.1⁻¹ x.2)))
  have hF : ∀ ψ, Continuous (F ψ) := fun ψ => continuous_fst.prodMk (hcont.comp
    (continuous_fst.prodMk (ψ.continuous.comp
      (hcont.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)))))
  have hFF : ∀ ψ x, F ψ.symm (F ψ x) = x := fun ψ x => by simp [F, hmul, hone]
  obtain ⟨g, hg, hg'⟩ := Knot.exists_homeomorph_of_isOpenEmbedding isOpenEmbedding_sphereTube
    ⟨⟨F φ, F φ.symm, hFF φ, hFF φ.symm⟩, hF _, hF _⟩ (C := univ ×ˢ closedBall 0 (‖v‖ + (‖v‖ + 1)))
    (isCompact_univ.prod (isCompact_closedBall _ _)) fun x hx => by
      have h : φ (c x.1⁻¹ x.2) = c x.1⁻¹ x.2 := hφ' _ fun h => hx ⟨mem_univ _, by
        rw [mem_closedBall, dist_eq_norm] at h
        rw [mem_closedBall_zero_iff, ← hnorm x.1⁻¹]
        linarith [norm_le_norm_add_norm_sub' (c x.1⁻¹ x.2) (c u⁻¹ v), hnorm u⁻¹ v]⟩
      show F φ x = x
      simp [F, h, hmul, hone]
  have key : ∀ (u : Circle) (w : ℂ), g '' linearOrbit 1 b (sphereTube (u, w)) =
      linearOrbit 1 b (sphereTube (u, c u (φ (c u⁻¹ w)))) := fun u w => by
    rw [linearOrbit_sphereTube, linearOrbit_sphereTube, ← range_comp]
    refine congrArg range (funext fun θ => (hg _).trans ?_)
    show sphereTube (F φ (θ ^ (1 : ℤ) * u, c θ w)) =
      sphereTube (θ ^ (1 : ℤ) * u, c θ (c u (φ (c u⁻¹ w))))
    simp [F, hmul]
  refine ⟨g, (image_congr (g := id) fun y hy => hg' y ?_).trans (image_id _), ⟨_, ?_, key u v⟩,
    fun q hq => ?_⟩
  · rintro ⟨x, rfl⟩
    exact firstCoord_sphereTube_ne_zero x hy
  · rw [hφ, add_neg_cancel, secondCoord_sphereTube]
    simp [c]
  · obtain ⟨x, w, rfl⟩ := exists_sphereTube_eq hq
    exact ⟨_, key x w⟩

/-- **Pairs of circles in standard form.**  Let the disjoint circles `C` and `D` of the 3-sphere be
orbits of a linear circle action, or the ring and a key of a key chain in either order, and let the
complement of `C` be an open solid torus.  A homeomorphism of the sphere carries `C` to the circle
`z₁ = 0` and `D` to a curve on a torus about the circle `z₂ = 0`. -/
theorem exists_standard_pair {C D : Set SphereThree} (hC : Nonempty (↥Cᶜ ≃ₜ Circle × ℂ))
    (hd : Disjoint C D)
    (h : (∃ a b : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ∃ p q, C = linearOrbit a b p ∧ D = linearOrbit a b q) ∨
        ∃ c : ℂ, ‖c‖ < 1 ∧ ((C = {y | firstCoord y = 0} ∧ D = {y | secondCoord y = c}) ∨
          (D = {y | firstCoord y = 0} ∧ C = {y | secondCoord y = c}))) :
    ∃ (g : SphereThree ≃ₜ SphereThree) (a b : ℤ) (u : Circle) (v : ℂ), IsCoprime a b ∧ a ≠ 0 ∧
      g '' C = {y | firstCoord y = 0} ∧
      g '' D = range fun θ : Circle => sphereTube (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v) := by
  let P : Set SphereThree → Set SphereThree → Prop := fun C D =>
    ∃ (g : SphereThree ≃ₜ SphereThree) (a b : ℤ) (u : Circle) (v : ℂ), IsCoprime a b ∧ a ≠ 0 ∧
      g '' C = {y | firstCoord y = 0} ∧
      g '' D = range fun θ : Circle => sphereTube (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v)
  have hP : ∀ (f : SphereThree ≃ₜ SphereThree) (C D), P (f '' C) (f '' D) → P C D :=
    fun f C D ⟨g, a, b, u, v, hab, ha, h1, h2⟩ =>
      ⟨f.trans g, a, b, u, v, hab, ha, (image_comp g f C).trans h1, (image_comp g f D).trans h2⟩
  -- the first circle is `z₁ = 0`
  have first : ∀ {a b : ℤ}, IsCoprime a b → a ≠ 0 → ∀ {q}, firstCoord q ≠ 0 →
      P {y | firstCoord y = 0} (linearOrbit a b q) := fun {a b} hab ha q hq => by
    obtain ⟨u, v, rfl⟩ := exists_sphereTube_eq hq
    exact ⟨Homeomorph.refl _, a, b, u, v, hab, ha, image_id _,
      (image_id _).trans (linearOrbit_sphereTube a b u v)⟩
  have first' : ∀ {a b : ℤ}, IsCoprime a b → a ≠ 0 → b ≠ 0 → ∀ {p q}, firstCoord p = 0 →
      Disjoint (linearOrbit a b p) (linearOrbit a b q) →
        P (linearOrbit a b p) (linearOrbit a b q) := fun {a b} hab ha hb p q hp hd => by
    rw [linearOrbit_eq_of_firstCoord a hb hp] at hd ⊢
    exact first hab ha fun hq => disjoint_left.1 hd hq (mem_linearOrbit_self a b q)
  -- the first circle is `z₂ = 0`
  have second : ∀ {a b : ℤ}, IsCoprime a b → a ≠ 0 → b ≠ 0 → ∀ {p q}, secondCoord p = 0 →
      Disjoint (linearOrbit a b p) (linearOrbit a b q) →
        P (linearOrbit a b p) (linearOrbit a b q) := fun {a b} hab ha hb p q hp hd => by
    refine hP sphereSwap _ _ ?_
    rw [← disjoint_image_iff sphereSwap.injective] at hd
    rw [sphereSwap_image_linearOrbit, sphereSwap_image_linearOrbit] at hd ⊢
    exact first' hab.symm hb ha hp hd
  -- the first circle winds once about an axis
  have one : ∀ {b : ℤ}, b ≠ 0 → ∀ {p q}, firstCoord p ≠ 0 →
      Disjoint (linearOrbit 1 b p) (linearOrbit 1 b q) →
        P (linearOrbit 1 b p) (linearOrbit 1 b q) := fun {b} hb p q hp hd => by
    obtain ⟨g, hg, ⟨p', hp', hgp⟩, hgq⟩ := exists_homeomorph_linearOrbit_one b hp
    obtain ⟨q', hq'⟩ : ∃ q', g '' linearOrbit 1 b q = linearOrbit 1 b q' := by
      by_cases hq : firstCoord q = 0
      · exact ⟨q, by rw [linearOrbit_eq_of_firstCoord 1 hb hq, hg]⟩
      · exact hgq q hq
    refine hP g _ _ ?_
    rw [← disjoint_image_iff g.injective] at hd
    rw [hgp, hq'] at hd ⊢
    exact second isCoprime_one_left one_ne_zero hb hp' hd
  have one' : ∀ {a b : ℤ}, a.natAbs = 1 → b ≠ 0 → ∀ {p q}, firstCoord p ≠ 0 →
      Disjoint (linearOrbit a b p) (linearOrbit a b q) →
        P (linearOrbit a b p) (linearOrbit a b q) := fun {a b} ha hb p q hp hd => by
    rcases Int.natAbs_eq_iff.1 ha with rfl | rfl
    · exact one hb hp hd
    · rw [← linearOrbit_neg_neg, ← linearOrbit_neg_neg _ _ q] at hd ⊢
      exact one (neg_ne_zero.2 hb) hp hd
  rcases h with ⟨a, b, hab, ha, hb, p, q, rfl, rfl⟩ | ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · by_cases h1 : firstCoord p = 0
    · exact first' hab ha hb h1 hd
    by_cases h2 : secondCoord p = 0
    · exact second hab ha hb h2 hd
    rcases natAbs_eq_one_of_homeomorph_compl hab ha hb h1 h2 hC with h | h
    · exact one' h hb h1 hd
    · refine hP sphereSwap _ _ ?_
      rw [← disjoint_image_iff sphereSwap.injective] at hd
      rw [sphereSwap_image_linearOrbit, sphereSwap_image_linearOrbit] at hd ⊢
      exact one' h ha h2 hd
  · obtain ⟨q, hq, hcq⟩ := exists_key_eq_linearOrbit hc
    exact hcq ▸ first isCoprime_one_left one_ne_zero hq
  · obtain ⟨q, hq, hcq⟩ := exists_key_eq_linearOrbit hc
    obtain ⟨g, hg, ⟨p', hp', hgp⟩, -⟩ := exists_homeomorph_linearOrbit_one 0 hq
    obtain ⟨q₀, hq₀, h0⟩ := exists_key_eq_linearOrbit (c := 0) (by simp)
    refine hP g _ _ (hP sphereSwap _ _ ?_)
    have h1 : sphereSwap '' (g '' {y | firstCoord y = 0}) = linearOrbit 1 0 q₀ := by
      rw [hg, ← h0]
      ext y
      obtain ⟨x, rfl⟩ := sphereSwap.surjective y
      exact sphereSwap.injective.mem_set_image
    rw [h1, hcq, hgp, sphereSwap_image_linearOrbit,
      linearOrbit_eq_of_firstCoord 0 one_ne_zero (p := sphereSwap p') hp']
    exact first isCoprime_one_left one_ne_zero hq₀

end FurtherTheorems.GraphKnot

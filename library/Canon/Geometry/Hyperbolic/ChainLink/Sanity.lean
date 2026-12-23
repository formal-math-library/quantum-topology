import Canon.Geometry.Hyperbolic.ChainLink
import Canon.Knot.Complement
import Canon.Lemmas.Knot.ChainTwo
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Metric Set unitInterval Real

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "𝕍" => (Metric.closedBall (0 : ℂ) 1 × Circle)

namespace EllipticOrbifold

/-- `-1 ∈ O(n + 1)` has finite order. -/
theorem neg_isOfFinOrder (n : ℕ) :
    IsOfFinOrder (LinearIsometryEquiv.neg ℝ : 𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1]) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, LinearIsometryEquiv.ext fun x => by
    simp [pow_two, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_one]⟩

/-- The antipodal group `{±1} ⊂ O(n + 1)`. -/
noncomputable abbrev antipodal (n : ℕ) : Subgroup (𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1]) :=
  Subgroup.zpowers (LinearIsometryEquiv.neg ℝ)

instance antipodal.finite (n : ℕ) : Finite (antipodal n) :=
  (neg_isOfFinOrder n).finite_zpowers.to_subtype

/-- The orbit relation of a group of isometries is an equivalence relation. -/
theorem orbitRel_equivalence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) (S : Set E) :
    Equivalence fun x y : S => ∃ g ∈ (Γ : Set (E ≃ₗᵢ[ℝ] E)), g x = y :=
  ⟨fun _ => ⟨1, Γ.one_mem, congrFun LinearIsometryEquiv.coe_one _⟩,
    fun ⟨g, hg, h⟩ => ⟨g⁻¹, Γ.inv_mem hg, by
      rw [← h, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]⟩,
    fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨g' * g, Γ.mul_mem hg' hg, by
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, h, h']⟩⟩

/-- The isometric splitting `ℝⁿ⁺² ≃ ℝⁿ⁺¹ ⊕ ℝ¹` underlying `EuclideanSpace.finAddEquivProd`. -/
noncomputable abbrev sumIso (n : ℕ) : 𝔼[n + 1 + 1] ≃ₗᵢ[ℝ] WithLp 2 (𝔼[n + 1] × 𝔼[1]) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ)

/-- `sumIso` is `EuclideanSpace.finAddEquivProd` with the `L²` norm on the product. -/
theorem sumIso_finAddEquivProd_symm (n : ℕ) (x : 𝔼[n + 1]) (t : 𝔼[1]) :
    sumIso n ((EuclideanSpace.finAddEquivProd (n := n + 1) (m := 1)).symm (x, t)) =
      WithLp.toLp 2 (x, t) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> ext i <;>
    simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- The `ℝ¹` part of `sumIso y` is the last coordinate of `y`. -/
theorem sumIso_snd (n : ℕ) (y : 𝔼[n + 1 + 1]) : (sumIso n y).snd 0 = y (Fin.last _) :=
  rfl

/-- In `ℝ/{±1}` the points `1` and `-1` are identified. -/
theorem orbitSpace_neg_mk_eq :
    (Quot.mk _ ⟨1, trivial⟩ : orbitSpace {LinearIsometryEquiv.neg ℝ} (univ : Set ℝ)) =
      Quot.mk _ ⟨-1, trivial⟩ :=
  Quot.sound ⟨_, Set.mem_singleton _, rfl⟩

/-- In `ℝP² = S²/{±1}` the points `x` and `-x` are identified. -/
theorem sphereQuotient_antipodal_mk_neg (x : sphere (0 : 𝔼[2 + 1]) 1) :
    (Quot.mk _ x : sphereQuotient (antipodal 2)) = Quot.mk _ ⟨-(x : 𝔼[2 + 1]), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.1 x.2⟩ :=
  Quot.sound ⟨LinearIsometryEquiv.neg ℝ, Subgroup.mem_zpowers _, rfl⟩

/-- In the cone `D³/{±1}` on `ℝP²` the points `x` and `-x` are identified. -/
theorem cone_antipodal_mk_neg (x : closedBall (0 : 𝔼[2 + 1]) 1) :
    (Quot.mk _ x : cone (antipodal 2)) = Quot.mk _ ⟨-(x : 𝔼[2 + 1]), by
      rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.1 x.2⟩ :=
  Quot.sound ⟨LinearIsometryEquiv.neg ℝ, Subgroup.mem_zpowers _, rfl⟩

/-- The boundary point `[x]` of the cone on `ℝP²` is the class of `-x` in `D³/{±1}`. -/
theorem coneBoundary_antipodal (x : sphere (0 : 𝔼[2 + 1]) 1) :
    coneBoundary (antipodal 2) (Quot.mk _ x) = Quot.mk _ ⟨-(x : 𝔼[2 + 1]), by
      rw [mem_closedBall_zero_iff, norm_neg, norm_eq_of_mem_sphere x]⟩ :=
  Quot.sound ⟨LinearIsometryEquiv.neg ℝ, Subgroup.mem_zpowers _, rfl⟩

/-- Degenerate case `n = 0`: `S⁰/{±1}` is a point (the two points `±1` of `S⁰` are identified),
so the cone on it is `D¹/{±1} = [0, 1]`. -/
theorem sphereQuotient_antipodal_zero_subsingleton :
    Subsingleton (sphereQuotient (antipodal 0)) := by
  constructor
  rintro ⟨x⟩ ⟨y⟩
  have hx : ‖(x : 𝔼[0 + 1])‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖(y : 𝔼[0 + 1])‖ = 1 := norm_eq_of_mem_sphere y
  rcases eq_or_ne (y : 𝔼[0 + 1]) x with h | h
  · exact congrArg _ (Subtype.ext h).symm
  · refine Quot.sound ⟨LinearIsometryEquiv.neg ℝ, Subgroup.mem_zpowers _, ?_⟩
    ext i
    fin_cases i
    have hx' : |(x : 𝔼[0 + 1]) 0| = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] at hx
      rwa [Real.norm_eq_abs, abs_abs] at hx
    have hy' : |(y : 𝔼[0 + 1]) 0| = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] at hy
      rwa [Real.norm_eq_abs, abs_abs] at hy
    have hne : (y : 𝔼[0 + 1]) 0 ≠ (x : 𝔼[0 + 1]) 0 := fun h0 => h (by ext i; fin_cases i; exact h0)
    simp only [LinearIsometryEquiv.coe_neg, Fin.zero_eta, Fin.isValue, PiLp.neg_apply]
    rcases abs_eq (zero_le_one) |>.1 hx' with h1 | h1 <;>
      rcases abs_eq (zero_le_one) |>.1 hy' with h2 | h2 <;>
      simp_all

variable {n : ℕ} (Γ : Subgroup (𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1])) [Finite Γ]

/-- The boundary map of the cone is the map of quotients induced by `Sⁿ ⊆ Dⁿ⁺¹`. -/
theorem coneBoundary_eq_quotMap :
    coneBoundary Γ =
      (Quot.map (Set.inclusion sphere_subset_closedBall) fun _ _ h => h :
        sphereQuotient Γ → cone Γ) :=
  rfl

/-- The cone point `[0]` does not lie on the boundary `Sⁿ/Γ` of the cone. -/
theorem cone_zero_notMem_range_coneBoundary :
    (Quot.mk _ ⟨0, by simp⟩ : cone Γ) ∉ range (coneBoundary Γ) := by
  rintro ⟨⟨x⟩, hx⟩
  have h := congrArg (Quot.lift (fun y : closedBall (0 : 𝔼[n + 1]) 1 => ‖(y : 𝔼[n + 1])‖)
    fun y z ⟨g, _, hg⟩ => by rw [← hg, LinearIsometryEquiv.norm_map]) hx
  change ‖(x : 𝔼[n + 1])‖ = ‖(0 : 𝔼[n + 1])‖ at h
  rw [norm_zero, norm_eq_of_mem_sphere x] at h
  exact one_ne_zero h

/-- The cone point of `D³/{±1}` is the class of the centre `0`. -/
theorem conePoint_eq_mk : conePoint (antipodal 2) = Quot.mk _ ⟨0, by simp⟩ :=
  rfl

/-- The named cone point does not lie on the boundary `Sⁿ/Γ` of the cone. -/
theorem conePoint_notMem_range_coneBoundary : conePoint Γ ∉ range (coneBoundary Γ) :=
  cone_zero_notMem_range_coneBoundary Γ

/-- `Sⁿ/Γ` embeds as the boundary of its cone: `coneBoundary` is injective. -/
theorem coneBoundary_injective : Function.Injective (coneBoundary Γ) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have h' : (Quot.mk _ (Set.inclusion sphere_subset_closedBall x) : cone Γ) =
      Quot.mk _ (Set.inclusion sphere_subset_closedBall y) := h
  obtain ⟨g, hg, hgxy⟩ := (orbitRel_equivalence Γ _).eqvGen_iff.1 (Quot.eqvGen_exact h')
  exact Quot.sound ⟨g, hg, hgxy⟩

/-- `suspensionHom g` acts on the splitting `sumIso` as `g ⊕ id`. -/
theorem suspensionHom_sumIso_symm (g : 𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1]) (z : WithLp 2 (𝔼[n + 1] × 𝔼[1])) :
    suspensionHom g ((sumIso n).symm z) =
      (sumIso n).symm (g.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ 𝔼[1]) z) := by
  change (sumIso n).symm ((g.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ 𝔼[1]))
    (sumIso n ((sumIso n).symm z))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- `suspensionHom g` is `g ⊕ id` through `EuclideanSpace.finAddEquivProd`. -/
theorem suspensionHom_finAddEquivProd_symm (g : 𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1]) (x : 𝔼[n + 1])
    (t : 𝔼[1]) :
    suspensionHom g ((EuclideanSpace.finAddEquivProd (n := n + 1) (m := 1)).symm (x, t)) =
      (EuclideanSpace.finAddEquivProd (n := n + 1) (m := 1)).symm (g x, t) := by
  rw [← (sumIso n).symm_apply_apply
      ((EuclideanSpace.finAddEquivProd (n := n + 1) (m := 1)).symm (x, t)),
    suspensionHom_sumIso_symm, sumIso_finAddEquivProd_symm, LinearIsometryEquiv.symm_apply_eq,
    sumIso_finAddEquivProd_symm]
  rfl

/-- `-1 ∈ O(n + 1)` acts on `ℝⁿ⁺¹ ⊕ ℝ` as `(x, t) ↦ (-x, t)`, fixing the suspension axis. -/
theorem suspensionHom_neg_apply (x : 𝔼[n + 1]) (t : 𝔼[1]) :
    suspensionHom (LinearIsometryEquiv.neg ℝ)
        ((EuclideanSpace.finAddEquivProd (n := n + 1) (m := 1)).symm (x, t)) =
      (EuclideanSpace.finAddEquivProd (n := n + 1) (m := 1)).symm (-x, t) :=
  suspensionHom_finAddEquivProd_symm _ x t

/-- Every `suspensionHom g` fixes the last coordinate, the suspension axis. -/
theorem suspensionHom_apply_last (g : 𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1]) (y : 𝔼[n + 2]) :
    suspensionHom g y (Fin.last _) = y (Fin.last _) := by
  rw [← sumIso_snd, ← sumIso_snd, ← (sumIso n).symm_apply_apply y, suspensionHom_sumIso_symm,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- `-1 ∈ O(n + 2)` (reversing the suspension axis) is not in the suspension of any `Γ`. -/
theorem neg_notMem_suspension : LinearIsometryEquiv.neg ℝ ∉ suspension Γ := by
  rintro ⟨g, -, hg⟩
  have h := suspensionHom_apply_last g (EuclideanSpace.single (Fin.last _) 1)
  rw [hg] at h
  norm_num at h

/-- Degenerate case: the suspension of the trivial orbifold `Sⁿ = Sⁿ/1` is `S^{n+1}/1`. -/
theorem suspension_bot : suspension (⊥ : Subgroup (𝔼[n + 1] ≃ₗᵢ[ℝ] 𝔼[n + 1])) = ⊥ :=
  Subgroup.map_bot _

/-- The two suspension points `±e_{n+1}` stay distinct in the suspension, for every `Γ`. -/
theorem suspension_north_ne_south :
    @Ne (sphereQuotient (suspension Γ))
      (Quot.mk _ ⟨EuclideanSpace.single (Fin.last _) 1, by simp⟩)
      (Quot.mk _ ⟨EuclideanSpace.single (Fin.last _) (-1), by simp⟩) := by
  intro h
  have h' := congrArg (Quot.lift
    (fun y : sphere (0 : 𝔼[n + 2]) 1 => (y : 𝔼[n + 2]) (Fin.last _))
    fun y z ⟨_, ⟨g, _, hg⟩, hyz⟩ => by rw [← hyz, ← hg, suspensionHom_apply_last]) h
  norm_num at h'

/-- In the suspension of `ℝP²` the equator points `(x, 0)` and `(-x, 0)` are identified. -/
theorem suspension_antipodal_equator (x : sphere (0 : 𝔼[2 + 1]) 1) :
    (Quot.mk _ ⟨(EuclideanSpace.finAddEquivProd (n := 2 + 1) (m := 1)).symm ((x : 𝔼[2 + 1]), 0),
        by simp⟩ : sphereQuotient (suspension (antipodal 2))) =
      Quot.mk _ ⟨(EuclideanSpace.finAddEquivProd (n := 2 + 1) (m := 1)).symm
        (-(x : 𝔼[2 + 1]), 0), by simp⟩ :=
  Quot.sound ⟨_, ⟨LinearIsometryEquiv.neg ℝ, Subgroup.mem_zpowers _, rfl⟩,
    suspensionHom_neg_apply (x : 𝔼[2 + 1]) 0⟩

end EllipticOrbifold

namespace RectangleGluing

/-- The point of the boundary torus at grid coordinates `(x, y)`. -/
noncomputable def torusPt (k : ℕ) (x y : ℝ) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨Circle.exp (2 * π * (x + y) / k), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
    Circle.exp (π * y))

theorem continuous_torusPt (k : ℕ) : Continuous fun p : ℝ × ℝ => torusPt k p.1 p.2 :=
  (Continuous.subtype_mk (continuous_subtype_val.comp (Circle.exp.continuous.comp
    (by fun_prop))) _).prodMk (Circle.exp.continuous.comp (by fun_prop))

/-- Face `(a, b)` is the grid square `[a, a + 1] × [b, b + 1]`. -/
noncomputable def chainFace (k : ℕ) (i : Fin k × Fin 2) (p : I × I) :
    closedBall (0 : ℂ) 1 × Circle :=
  torusPt k ((i.1 : ℕ) + (p.1 : ℝ)) ((i.2 : ℕ) + (p.2 : ℝ))

/-- The reflection `(u, t) ↦ (1 - t, 1 - u)` of the square in its anti-diagonal. -/
def diagReflect : (I × I) ≃ₜ (I × I) :=
  (Homeomorph.prodComm I I).trans (symmHomeomorph.prodCongr symmHomeomorph)

theorem diagReflect_apply (p : I × I) : diagReflect p = (σ p.2, σ p.1) := rfl

theorem symm_eq_zero_iff' (x : I) : σ x = 0 ↔ x = 1 :=
  ⟨fun h => by simpa using congrArg σ h, fun h => by simp [h]⟩

theorem symm_eq_one_iff' (x : I) : σ x = 1 ↔ x = 0 :=
  ⟨fun h => by simpa using congrArg σ h, fun h => by simp [h]⟩

/-- The centre `(1/2, 1/2)` of the square. -/
noncomputable def centre : I × I :=
  (⟨2⁻¹, by norm_num, by norm_num⟩, ⟨2⁻¹, by norm_num, by norm_num⟩)

theorem centre_interior :
    0 < (centre.1 : ℝ) ∧ (centre.1 : ℝ) < 1 ∧ 0 < (centre.2 : ℝ) ∧ (centre.2 : ℝ) < 1 := by
  norm_num [centre]

/-- The anti-diagonal reflection fixes the centre. -/
theorem diagReflect_centre : diagReflect centre = centre :=
  Prod.ext (Subtype.ext (by norm_num [diagReflect_apply, centre]))
    (Subtype.ext (by norm_num [diagReflect_apply, centre]))

theorem nat_add_eq {c c' : ℕ} {u u' : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hu0' : 0 ≤ u')
    (hu1' : u' ≤ 1) (h : (c : ℝ) + u = c' + u') : c = c' ∧ u = u' := by
  have h1 : ((c' : ℕ) : ℝ) < (c + 1 : ℕ) := by push_cast; linarith
  have h2 : ((c : ℕ) : ℝ) < (c' + 1 : ℕ) := by push_cast; linarith
  have e : c = c' := by
    have := Nat.cast_lt.1 h1
    have := Nat.cast_lt.1 h2
    omega
  subst e
  exact ⟨rfl, by linarith⟩

theorem int_eq_zero {m : ℤ} (h1 : -1 < (m : ℝ)) (h2 : (m : ℝ) < 1) : m = 0 := by
  have : (-1 : ℤ) < m := by exact_mod_cast h1
  have : m < 1 := by exact_mod_cast h2
  omega

/-- A point of `[0, 1]` at an integer is an endpoint. -/
theorem eq_zero_or_eq_one_of_eq_intCast (x : I) (z : ℤ) (h : (x : ℝ) = z) : x = 0 ∨ x = 1 := by
  have h0 : (0 : ℝ) ≤ z := h ▸ x.2.1
  have h1 : (z : ℝ) ≤ 1 := h ▸ x.2.2
  have : (0 : ℤ) ≤ z := by exact_mod_cast h0
  have : z ≤ 1 := by exact_mod_cast h1
  interval_cases z
  · exact Or.inl (Subtype.ext (by simpa using h))
  · exact Or.inr (Subtype.ext (by simpa using h))

theorem chainFace_inj (k : ℕ) (i j : Fin k × Fin 2) (p q : I × I)
    (hp : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1)
    (h : chainFace k i p = chainFace k j q) : i = j ∧ p = q := by
  obtain ⟨hp1, hp1', hp2, hp2'⟩ := hp
  obtain ⟨hz, hθ⟩ := Prod.ext_iff.1 h
  have hk : (0 : ℝ) < k := by exact_mod_cast Fin.pos i.1
  have hi1 : ((i.1 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.1.isLt
  have hj1 : ((j.1 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.1.isLt
  have hi2 : ((i.2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2.isLt
  have hj2 : ((j.2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.2.isLt
  have hq1 := q.1.2.1
  have hq1' := q.1.2.2
  have hq2 := q.2.2.1
  have hq2' := q.2.2.2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθ
  have hy : ((i.2 : ℕ) : ℝ) + p.2 - ((j.2 : ℕ) + q.2) = 2 * m := by
    have h0 : π * (((i.2 : ℕ) : ℝ) + p.2 - ((j.2 : ℕ) + q.2) - 2 * m) = 0 := by
      linear_combination hm
    linarith [(mul_eq_zero.1 h0).resolve_left pi_ne_zero]
  have hm0 : m = 0 := int_eq_zero (by linarith) (by linarith)
  rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hy
  obtain ⟨hb, ht⟩ := nat_add_eq hp2 hp2' hq2 hq2' hy
  have hz' : ((Circle.exp (2 * π * (((i.1 : ℕ) : ℝ) + p.1 + ((i.2 : ℕ) + p.2)) / k) : Circle) : ℂ) =
      Circle.exp (2 * π * (((j.1 : ℕ) : ℝ) + q.1 + ((j.2 : ℕ) + q.2)) / k) :=
    by have h' := congrArg Subtype.val hz; exact h'
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext hz')
  have hx : ((i.1 : ℕ) : ℝ) + p.1 - ((j.1 : ℕ) + q.1) = n * k := by
    have h0 : 2 * π * ((((i.1 : ℕ) : ℝ) + p.1 - ((j.1 : ℕ) + q.1)) / k - n) = 0 := by
      linear_combination hn - 2 * π / k * hy
    have h1 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by positivity))
    rw [div_eq_iff hk.ne'] at h1
    exact h1
  have hn0 : n = 0 := by
    refine int_eq_zero ?_ ?_
    · by_contra hc
      have := not_lt.1 hc
      nlinarith
    · by_contra hc
      have := not_lt.1 hc
      nlinarith
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hx
  obtain ⟨ha, hu⟩ := nat_add_eq hp1 hp1' hq1 hq1' hx
  exact ⟨Prod.ext (Fin.ext ha) (Fin.ext hb), Prod.ext (Subtype.ext hu) (Subtype.ext ht)⟩

/-- The grid is a cell division: a face point at a grid corner is a corner of that face. -/
theorem chainFace_corner (k : ℕ) [NeZero k] (i j : Fin k × Fin 2) (p q : I × I)
    (hq : (q.1 = 0 ∨ q.1 = 1) ∧ (q.2 = 0 ∨ q.2 = 1)) (h : chainFace k i p = chainFace k j q) :
    (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hint : ∀ x : I, x = 0 ∨ x = 1 → ∃ z : ℤ, (x : ℝ) = z := by
    rintro x (rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  obtain ⟨u', hu'⟩ := hint q.1 hq.1
  obtain ⟨t', ht'⟩ := hint q.2 hq.2
  obtain ⟨hz, hθ⟩ := Prod.ext_iff.1 h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθ
  have hy : ((i.2 : ℕ) : ℝ) + p.2 - ((j.2 : ℕ) + q.2) = 2 * m := by
    have h0 : π * (((i.2 : ℕ) : ℝ) + p.2 - ((j.2 : ℕ) + q.2) - 2 * m) = 0 := by
      linear_combination hm
    linarith [(mul_eq_zero.1 h0).resolve_left pi_ne_zero]
  have ht : (p.2 : ℝ) = (((j.2 : ℕ) : ℤ) + t' - ((i.2 : ℕ) : ℤ) + 2 * m : ℤ) := by
    push_cast
    linarith
  have hz' : ((Circle.exp (2 * π * (((i.1 : ℕ) : ℝ) + p.1 + ((i.2 : ℕ) + p.2)) / k) : Circle) : ℂ) =
      Circle.exp (2 * π * (((j.1 : ℕ) : ℝ) + q.1 + ((j.2 : ℕ) + q.2)) / k) :=
    by have h' := congrArg Subtype.val hz; exact h'
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext hz')
  have hx : ((i.1 : ℕ) : ℝ) + p.1 + ((i.2 : ℕ) + p.2) - ((j.1 : ℕ) + q.1 + ((j.2 : ℕ) + q.2)) =
      n * k := by
    have h0 : 2 * π * ((((i.1 : ℕ) : ℝ) + p.1 + ((i.2 : ℕ) + p.2) -
        ((j.1 : ℕ) + q.1 + ((j.2 : ℕ) + q.2))) / k - n) = 0 := by
      linear_combination hn
    have h1 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by positivity))
    rw [div_eq_iff hk.ne'] at h1
    exact h1
  have hu : (p.1 : ℝ) = (n * (k : ℤ) - ((i.1 : ℕ) : ℤ) - ((i.2 : ℕ) : ℤ) -
      (((j.2 : ℕ) : ℤ) + t' - ((i.2 : ℕ) : ℤ) + 2 * m) + ((j.1 : ℕ) : ℤ) + u' +
      ((j.2 : ℕ) : ℤ) + t' : ℤ) := by
    push_cast
    linarith
  exact ⟨eq_zero_or_eq_one_of_eq_intCast _ _ hu, eq_zero_or_eq_one_of_eq_intCast _ _ ht⟩

theorem exists_chainFace (k : ℕ) {x y : ℝ} (hx0 : 0 ≤ x) (hxk : x < k) (hy0 : 0 ≤ y)
    (hy2 : y < 2) : ∃ i p, chainFace k i p = torusPt k x y := by
  refine ⟨(⟨⌊x⌋₊, (Nat.floor_lt hx0).2 hxk⟩, ⟨⌊y⌋₊, (Nat.floor_lt hy0).2 (by exact_mod_cast hy2)⟩),
    (⟨x - ⌊x⌋₊, sub_nonneg.2 (Nat.floor_le hx0), by linarith [Nat.lt_floor_add_one x]⟩,
      ⟨y - ⌊y⌋₊, sub_nonneg.2 (Nat.floor_le hy0), by linarith [Nat.lt_floor_add_one y]⟩), ?_⟩
  simp only [chainFace, add_sub_cancel]

theorem exists_chainFace_of_norm (k : ℕ) [NeZero k] (v : closedBall (0 : ℂ) 1 × Circle)
    (hv : ‖(v.1 : ℂ)‖ = 1) : ∃ i p, chainFace k i p = v := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  set φ := Complex.arg (v.2 : ℂ)
  set ψ := Complex.arg (v.1 : ℂ)
  set y := φ / π - 2 * ⌊φ / π / 2⌋
  set w := k * ψ / (2 * π) - y
  set x := w - k * ⌊w / k⌋
  have hy0 : 0 ≤ y := by linarith [Int.floor_le (φ / π / 2)]
  have hy2 : y < 2 := by linarith [Int.lt_floor_add_one (φ / π / 2)]
  have hx0 : 0 ≤ x := by
    have := Int.floor_le (w / k)
    have : (k : ℝ) * ⌊w / k⌋ ≤ w := by rwa [le_div_iff₀ hk, mul_comm] at this
    linarith
  have hxk : x < k := by
    have := Int.lt_floor_add_one (w / k)
    have : w < (k : ℝ) * (⌊w / k⌋ + 1) := by rwa [div_lt_iff₀ hk, mul_comm] at this
    linarith
  obtain ⟨i, p, hip⟩ := exists_chainFace k hx0 hxk hy0 hy2
  refine ⟨i, p, hip.trans (Prod.ext (Subtype.ext ?_) ?_)⟩
  · change ((Circle.exp (2 * π * (x + y) / k) : Circle) : ℂ) = v.1
    rw [show 2 * π * (x + y) / k = ψ + (-⌊w / k⌋ : ℤ) * (2 * π) by
      simp only [x, w]; push_cast; field_simp; ring]
    rw [Circle.periodic_exp.int_mul, Circle.coe_exp]
    simpa [hv] using Complex.norm_mul_exp_arg_mul_I (v.1 : ℂ)
  · change Circle.exp (π * y) = v.2
    rw [show π * y = φ + (-⌊φ / π / 2⌋ : ℤ) * (2 * π) by
      simp only [y]; push_cast; field_simp; ring]
    rw [Circle.periodic_exp.int_mul]
    exact Circle.leftInverse_exp_arg v.2

/-- Two grid points are one point of the torus iff they differ by a point of the lattice
`ℤ (k, 0) + ℤ (-2, 2)`. -/
theorem torusPt_eq_torusPt_iff (k : ℕ) [NeZero k] (x y x' y' : ℝ) :
    torusPt k x y = torusPt k x' y' ↔ ∃ m n : ℤ, y' - y = 2 * m ∧ x' - x = n * k - 2 * m := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  constructor
  · intro h
    obtain ⟨hz, hθ⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθ
    have hz' : Circle.exp (2 * π * (x + y) / k) = Circle.exp (2 * π * (x' + y') / k) := by
      have h' := congrArg Subtype.val hz
      exact Circle.ext h'
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hz'
    have hy : y' - y = 2 * ((-m : ℤ) : ℝ) := by
      have h0 : π * (y' - y + 2 * m) = 0 := by linear_combination -hm
      push_cast
      linarith [(mul_eq_zero.1 h0).resolve_left pi_ne_zero]
    have hx : x + y - (x' + y') = n * k := by
      have h0 : 2 * π * ((x + y - (x' + y')) / k - n) = 0 := by linear_combination hn
      have h1 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by positivity))
      rwa [div_eq_iff hk] at h1
    refine ⟨-m, -n, hy, ?_⟩
    push_cast at hy ⊢
    linarith
  · rintro ⟨m, n, hm, hn⟩
    have e : x' + y' = x + y + n * k := by linarith
    refine Prod.ext (Subtype.ext ?_) (Circle.exp_eq_exp.2 ⟨-m, ?_⟩)
    · change ((Circle.exp (2 * π * (x + y) / k) : Circle) : ℂ) = Circle.exp (2 * π * (x' + y') / k)
      rw [e]
      congr 1
      refine Circle.exp_eq_exp.2 ⟨-n, ?_⟩
      push_cast
      field_simp
      ring
    · push_cast
      linear_combination (-π) * hm

/-- A point of `(0, 1)` is its own fractional part. -/
theorem fract_coe_of_mem_Ioo {s : I} (hs : s ∈ Ioo 0 1) : Int.fract (s : ℝ) = s :=
  Int.fract_eq_self.2 ⟨s.2.1, hs.2⟩

/-- Side points of the grid that meet have equal fractional coordinates. -/
theorem fract_eq_of_chainFace_sidePt_eq (k : ℕ) [NeZero k] (i j : Fin k × Fin 2) (e e' : Fin 4)
    (s s' : I) (h : chainFace k i (sidePt e s) = chainFace k j (sidePt e' s')) :
    Int.fract ((sidePt e s).1 : ℝ) = Int.fract ((sidePt e' s').1 : ℝ) ∧
      Int.fract ((sidePt e s).2 : ℝ) = Int.fract ((sidePt e' s').2 : ℝ) := by
  obtain ⟨m, n, hm, hn⟩ := (torusPt_eq_torusPt_iff k _ _ _ _).1 h
  have key : ∀ (a b : ℕ) (u v : ℝ) (z : ℤ), (a + u) - (b + v) = z → Int.fract u = Int.fract v := by
    intro a b u v z h
    rw [← Int.fract_natCast_add a u, ← Int.fract_natCast_add b v]
    exact Int.fract_eq_fract.2 ⟨z, h⟩
  exact ⟨key i.1 j.1 _ _ (-(n * k) + 2 * m) (by push_cast; linarith),
    key i.2 j.2 _ _ (-(2 * m)) (by push_cast; linarith)⟩

/-- Each grid face is injective on each open side. -/
theorem chainFace_injOn_side (k : ℕ) [NeZero k] (i : Fin k × Fin 2) (e : Fin 4) :
    InjOn (fun s => chainFace k i (sidePt e s)) (Ioo 0 1) := by
  intro s hs s' hs' h
  obtain ⟨hX, hY⟩ := fract_eq_of_chainFace_sidePt_eq k i i e e s s' h
  have h1 := fract_coe_of_mem_Ioo hs
  have h2 := fract_coe_of_mem_Ioo hs'
  apply Subtype.ext
  fin_cases e <;> simp only [sidePt, Fin.reduceFinMk, Matrix.cons_val] at hX hY <;>
    simp only [h1, h2] at hX hY <;> assumption

/-- Two open sides of the grid have equal images, side point by side point, or disjoint ones. -/
theorem chainFace_side_eq_or_disjoint (k : ℕ) [NeZero k] (i : Fin k × Fin 2) (e : Fin 4)
    (j : Fin k × Fin 2) (e' : Fin 4) :
    (∃ h : Ioo (0 : I) 1 ≃ₜ Ioo (0 : I) 1, ∀ s : Ioo (0 : I) 1,
      chainFace k j (sidePt e' (h s)) = chainFace k i (sidePt e s)) ∨
    Disjoint ((fun s => chainFace k i (sidePt e s)) '' Ioo 0 1)
      ((fun s => chainFace k j (sidePt e' s)) '' Ioo 0 1) := by
  by_cases H : ∃ s ∈ Ioo (0 : I) 1, ∃ s' ∈ Ioo (0 : I) 1,
      chainFace k i (sidePt e s) = chainFace k j (sidePt e' s')
  · obtain ⟨s, hs, s', hs', h⟩ := H
    obtain ⟨hX, hY⟩ := fract_eq_of_chainFace_sidePt_eq k i j e e' s s' h
    obtain ⟨m, n, hm, hn⟩ := (torusPt_eq_torusPt_iff k _ _ _ _).1 h
    have h1 := fract_coe_of_mem_Ioo hs
    have h2 := fract_coe_of_mem_Ioo hs'
    have h0 : (0 : ℝ) < s := hs.1
    have h0' : (0 : ℝ) < s' := hs'.1
    refine Or.inl ⟨Homeomorph.refl _, fun t => (torusPt_eq_torusPt_iff k _ _ _ _).2
      ⟨-m, -n, ?_, ?_⟩⟩ <;>
    fin_cases e <;> fin_cases e' <;>
      simp only [sidePt, Fin.reduceFinMk, Matrix.cons_val, Homeomorph.refl_apply, id_eq,
        Set.Icc.coe_zero, Set.Icc.coe_one, Int.fract_zero, Int.fract_one, h1, h2]
          at hX hY hm hn ⊢ <;>
      push_cast <;> linarith
  · refine Or.inr (Set.disjoint_left.2 ?_)
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    exact H ⟨s, hs, s', hs', h.symm⟩

/-- The point of the grid lies on an edge at the parameter `s`, measured from the left end on the
horizontal edges and from the upper end on the vertical ones. -/
def HasParameter (s x y : ℝ) : Prop :=
  (Int.fract y = 0 ∧ Int.fract x = s) ∨ (Int.fract x = 0 ∧ Int.fract (-y) = s)

/-- Grid points that are one point of the torus have the same parameters. -/
theorem hasParameter_iff_of_torusPt_eq (k : ℕ) [NeZero k] {s x y x' y' : ℝ}
    (h : torusPt k x y = torusPt k x' y') : HasParameter s x y ↔ HasParameter s x' y' := by
  obtain ⟨m, n, hm, hn⟩ := (torusPt_eq_torusPt_iff k _ _ _ _).1 h
  have hx : Int.fract x = Int.fract x' :=
    Int.fract_eq_fract.2 ⟨2 * m - n * k, by push_cast; linarith⟩
  have hy : Int.fract y = Int.fract y' := Int.fract_eq_fract.2 ⟨-(2 * m), by push_cast; linarith⟩
  have hy' : Int.fract (-y) = Int.fract (-y') :=
    Int.fract_eq_fract.2 ⟨2 * m, by push_cast; linarith⟩
  rw [HasParameter, HasParameter, hx, hy, hy']

/-- The identifications of the grid keep the parameters of the edges. -/
theorem hasParameter_chainFace_iff {k : ℕ} (s : ℝ) (i j : Fin k × Fin 2) (p : I × I) :
    HasParameter s ((i.1 : ℕ) + (p.1 : ℝ)) ((i.2 : ℕ) + (p.2 : ℝ)) ↔
      HasParameter s ((j.1 : ℕ) + ((diagReflect p).1 : ℝ))
        ((j.2 : ℕ) + ((diagReflect p).2 : ℝ)) := by
  have e (a b : ℕ) (t : I) : Int.fract ((a : ℝ) + (σ t : I)) = Int.fract (-((b : ℝ) + t)) :=
    Int.fract_eq_fract.2 ⟨a + b + 1, by rw [coe_symm_eq]; push_cast; ring⟩
  have e' (a b : ℕ) (t : I) : Int.fract (-((a : ℝ) + (σ t : I))) = Int.fract ((b : ℝ) + t) :=
    Int.fract_eq_fract.2 ⟨-(a + b + 1), by rw [coe_symm_eq]; push_cast; ring⟩
  rw [HasParameter, HasParameter, diagReflect_apply, e j.1 i.2, e j.2 i.1, e' j.2 i.1,
    Int.fract_neg_eq_zero, Int.fract_neg_eq_zero]
  exact or_comm

variable {ι : Type*} [Finite ι] (T : RectangleGluing ι)

/-- Each face map is injective on each open side of the square. -/
theorem injOn_side (i : ι) (e : Fin 4) : InjOn (fun s => T.face i (sidePt e s)) (Ioo 0 1) :=
  fun s hs t ht h => T.eq_of_eqvGen i e s hs t ht ((show T.face i (sidePt e s) = _ from h) ▸ .refl _)

/-- Face `i` at `p` is glued to face `σ i` at `φᵢ p`. -/
theorem mk_face_eq_mk_face_glue (i : ι) (p : I × I) (hx : T.face i p ∉ T.vertices)
    (hy : T.face (T.pair i) (T.glue i p) ∉ T.vertices) :
    (Quot.mk _ ⟨T.face i p, hx⟩ : T.Space) = Quot.mk _ ⟨T.face (T.pair i) (T.glue i p), hy⟩ :=
  Quot.sound ⟨i, p, rfl, rfl⟩

/-- The corners of the faces are vertices, so they are removed from the glued space. -/
theorem face_corner_mem_vertices (i : ι) (p : I × I)
    (hp : (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)) : T.face i p ∈ T.vertices :=
  ⟨i, p, hp, rfl⟩

/-- A point of an open face is not a vertex: only the corners are removed. -/
theorem face_notMem_vertices (i : ι) (p : I × I)
    (hp : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) :
    T.face i p ∉ T.vertices := by
  rintro ⟨j, q, hq, hqp⟩
  obtain ⟨-, rfl⟩ := T.face_inj i j p q hp hqp.symm
  rcases hq.1 with h | h <;> simp [h] at hp

/-- A point of the open solid torus is identified with no other point. -/
theorem eq_of_mk_eq_mk_of_norm_lt_one (x y : ↥T.verticesᶜ) (hx : ‖((x : 𝕍).1 : ℂ)‖ < 1)
    (h : (Quot.mk _ x : T.Space) = Quot.mk _ y) : x = y := by
  classical
  let f : ↥T.verticesᶜ → Option ↥T.verticesᶜ := fun z =>
    if ‖((z : 𝕍).1 : ℂ)‖ < 1 then some z else none
  have hf : ∀ a b : ↥T.verticesᶜ,
      (∃ i p, T.face i p = a ∧ T.face (T.pair i) (T.glue i p) = b) → f a = f b := by
    rintro a b ⟨i, p, ha, hb⟩
    have h1 : ¬ ‖((a : 𝕍).1 : ℂ)‖ < 1 := by rw [← ha, T.norm_face]; exact lt_irrefl 1
    have h2 : ¬ ‖((b : 𝕍).1 : ℂ)‖ < 1 := by rw [← hb, T.norm_face]; exact lt_irrefl 1
    simp only [f, if_neg h1, if_neg h2]
  have h' := congrArg (Quot.lift f hf) h
  change f x = f y at h'
  simp only [f, if_pos hx] at h'
  split_ifs at h' with hy
  exact Option.some_injective _ h'

/-- The degenerate pairing is excluded: no face is paired with itself, so the identity pairing
`σ = id` (which would glue nothing) is not a rectangle gluing. -/
theorem pair_ne_id [Nonempty ι] : T.pair ≠ id := fun h =>
  T.pair_ne (Classical.arbitrary ι) (congrFun h _)

/-- The class of an interior point `face i p` whose partner `φᵢ p` is interior is exactly the
pair `{face i p, face (σ i) (φᵢ p)}`. -/
theorem eq_or_eq_of_mk_face_eq_mk (i : ι) (p : I × I)
    (hp : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1)
    (hq : 0 < ((T.glue i p).1 : ℝ) ∧ ((T.glue i p).1 : ℝ) < 1 ∧ 0 < ((T.glue i p).2 : ℝ) ∧
      ((T.glue i p).2 : ℝ) < 1)
    (hx : T.face i p ∉ T.vertices) (y : ↥T.verticesᶜ)
    (h : (Quot.mk _ ⟨T.face i p, hx⟩ : T.Space) = Quot.mk _ y) :
    (y : 𝕍) = T.face i p ∨ (y : 𝕍) = T.face (T.pair i) (T.glue i p) := by
  let f : ↥T.verticesᶜ → Prop := fun z =>
    (z : 𝕍) = T.face i p ∨ (z : 𝕍) = T.face (T.pair i) (T.glue i p)
  have hf : ∀ a b : ↥T.verticesᶜ,
      (∃ j q, T.face j q = a ∧ T.face (T.pair j) (T.glue j q) = b) → f a = f b := by
    rintro a b ⟨j, q, ha, hb⟩
    refine propext ⟨?_, ?_⟩
    · rintro (h1 | h1)
      · obtain ⟨rfl, rfl⟩ := T.face_inj i j p q hp (h1.symm.trans ha.symm)
        exact Or.inr hb.symm
      · obtain ⟨rfl, rfl⟩ := T.face_inj _ j _ q hq (h1.symm.trans ha.symm)
        left
        rw [← hb, T.pair_pair, T.glue_pair]
    · rintro (h1 | h1)
      · obtain ⟨hi, hp'⟩ := T.face_inj i _ p _ hp (h1.symm.trans hb.symm)
        right
        rw [← ha, hi, T.pair_pair, hp', ← hi, hi, T.glue_pair]
      · obtain ⟨hi, hp'⟩ := T.face_inj _ _ _ _ hq (h1.symm.trans hb.symm)
        have hij : i = j := by rw [← T.pair_pair i, hi, T.pair_pair]
        subst hij
        have hpq : p = q := by rw [← T.glue_pair i p, hp', T.glue_pair]
        subst hpq
        exact Or.inl ha.symm
  have h' := congrArg (Quot.lift f hf) h
  change f ⟨T.face i p, hx⟩ = f y at h'
  have h0 : f ⟨T.face i p, hx⟩ := Or.inl rfl
  rwa [h'] at h0

/-- The two points are identified by one of the maps `φᵢ`. -/
def IsGlued (x y : 𝕍) : Prop :=
  ∃ i p, T.face i p = x ∧ T.face (T.pair i) (T.glue i p) = y

/-- The identifications go both ways. -/
theorem IsGlued.symm {T : RectangleGluing ι} {x y : 𝕍} : T.IsGlued x y → T.IsGlued y x := by
  rintro ⟨i, p, rfl, rfl⟩
  exact ⟨T.pair i, T.glue i p, rfl, by rw [T.pair_pair, T.glue_pair]⟩

/-- The point lies on an open side of a face. -/
def IsSidePoint (x : 𝕍) : Prop :=
  ∃ i e, ∃ s ∈ Ioo (0 : I) 1, T.face i (sidePt e s) = x

/-- A point of the square is in the open square, on an open side or a corner. -/
theorem mem_square (p : I × I) :
    (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) ∨
      (∃ e, ∃ s ∈ Ioo (0 : I) 1, p = sidePt e s) ∨ (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1) := by
  obtain ⟨a, b⟩ := p
  have h (x : I) : x ∈ Ioo (0 : I) 1 ∨ x = 0 ∨ x = 1 := by
    rcases eq_or_ne x 0 with hx | hx
    · exact Or.inr (Or.inl hx)
    rcases eq_or_ne x 1 with hx' | hx'
    · exact Or.inr (Or.inr hx')
    exact Or.inl ⟨unitInterval.pos_iff_ne_zero.2 hx, unitInterval.lt_one_iff_ne_one.2 hx'⟩
  rcases h a with ha | ha <;> rcases h b with hb | hb
  · exact Or.inl ⟨ha.1, ha.2, hb.1, hb.2⟩
  · rcases hb with rfl | rfl
    exacts [Or.inr (Or.inl ⟨0, a, ha, rfl⟩), Or.inr (Or.inl ⟨2, a, ha, rfl⟩)]
  · rcases ha with rfl | rfl
    exacts [Or.inr (Or.inl ⟨3, b, hb, rfl⟩), Or.inr (Or.inl ⟨1, b, hb, rfl⟩)]
  · exact Or.inr (Or.inr ⟨ha, hb⟩)

/-- A point that is neither a vertex nor on an open side is identified with one point at most. -/
theorem IsGlued.eq {T : RectangleGluing ι} {x y z : 𝕍} (hx : x ∉ T.vertices)
    (hx' : ¬ T.IsSidePoint x) (hy : T.IsGlued x y) (hz : T.IsGlued x z) : y = z := by
  obtain ⟨i, p, rfl, rfl⟩ := hy
  obtain ⟨j, q, hq, rfl⟩ := hz
  rcases mem_square p with hp | ⟨e, s, hs, rfl⟩ | hp
  · obtain ⟨rfl, rfl⟩ := T.face_inj i j p q hp hq.symm
    rfl
  · exact (hx' ⟨i, e, s, hs, rfl⟩).elim
  · exact (hx ⟨i, p, hp, rfl⟩).elim

/-- A point that is no vertex is identified with finitely many points. -/
theorem finite_setOf_isGlued {x : 𝕍} (hx : x ∉ T.vertices) : {y | T.IsGlued x y}.Finite := by
  have h (i : ι) : {p | T.face i p = x}.Finite := by
    refine (Set.Finite.subset (Set.Finite.union (Set.Subsingleton.finite
      (s := {p | T.face i p = x ∧ 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})
      fun p hp q hq => (T.face_inj i i p q hp.2 (hp.1.trans hq.1.symm)).2)
      (Set.finite_iUnion fun e => Set.Subsingleton.finite
        (s := {p | ∃ s ∈ Ioo (0 : I) 1, T.face i (sidePt e s) = x ∧ sidePt e s = p}) ?_)) ?_)
    · rintro _ ⟨s, hs, h, rfl⟩ _ ⟨t, ht, h', rfl⟩
      rw [T.injOn_side i e hs ht (h.trans h'.symm)]
    · intro p hp
      rcases mem_square p with h | ⟨e, s, hs, rfl⟩ | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨e, s, hs, hp, rfl⟩)
      · exact (hx ⟨i, p, h, hp⟩).elim
  refine (Set.finite_iUnion fun i => (h i).image fun p => T.face (T.pair i) (T.glue i p)).subset ?_
  rintro _ ⟨i, p, hp, rfl⟩
  exact Set.mem_iUnion.2 ⟨i, p, hp, rfl⟩

/-- The identifications of the glued space are those of the torus. -/
theorem eqvGen_of_mk_eq_mk {x y : ↥T.verticesᶜ} (h : (Quot.mk _ x : T.Space) = Quot.mk _ y) :
    Relation.EqvGen T.IsGlued (x : 𝕍) y := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel x y h => exact .rel _ _ h
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A point is identified with finitely many points: at most one on each open side, and the partners
of these and of the point itself. -/
theorem finite_setOf_mk_eq_mk (x : ↥T.verticesᶜ) :
    {y : ↥T.verticesᶜ | (Quot.mk _ y : T.Space) = Quot.mk _ x}.Finite := by
  let S : Set ↥T.verticesᶜ := {y | (Quot.mk _ y : T.Space) = Quot.mk _ x ∧ T.IsSidePoint y}
  have hS : S.Finite := by
    refine (Set.finite_iUnion fun i => Set.finite_iUnion fun e => Set.Subsingleton.finite
      (s := {y : ↥T.verticesᶜ | (Quot.mk _ y : T.Space) = Quot.mk _ x ∧
        ∃ s ∈ Ioo (0 : I) 1, T.face i (sidePt e s) = y}) ?_).subset ?_
    · rintro y ⟨hy, s, hs, h⟩ z ⟨hz, t, ht, h'⟩
      have := T.eqvGen_of_mk_eq_mk (hy.trans hz.symm)
      rw [← h, ← h'] at this
      exact Subtype.ext (h.symm.trans ((congrArg (fun s => T.face i (sidePt e s))
        (T.eq_of_eqvGen i e s hs t ht this)).trans h'))
    · rintro y ⟨hy, i, e, h⟩
      exact Set.mem_iUnion₂.2 ⟨i, e, hy, h⟩
  have hN (y : ↥T.verticesᶜ) : {z : ↥T.verticesᶜ | T.IsGlued y z}.Finite :=
    Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn (T.finite_setOf_isGlued y.2)
  refine ((hS.insert x).union ((hS.insert x).biUnion fun y _ => hN y)).subset fun y hy => ?_
  have hm {y z : ↥T.verticesᶜ} (h : T.IsGlued y z) : (Quot.mk _ y : T.Space) = Quot.mk _ z :=
    Quot.sound h
  let P (y : ↥T.verticesᶜ) : Prop := y ∈ insert x S ∨ ∃ z ∈ insert x S, T.IsGlued z y
  have hP {y z : ↥T.verticesᶜ} (h : T.IsGlued y z) (hy : (Quot.mk _ y : T.Space) = Quot.mk _ x)
      (hy' : P y) : P z := by
    by_cases hz : T.IsSidePoint z
    · exact Or.inl (Or.inr ⟨(hm h.symm).trans hy, hz⟩)
    by_cases hyS : T.IsSidePoint y
    · exact Or.inr ⟨y, Or.inr ⟨hy, hyS⟩, h⟩
    rcases hy' with hy' | ⟨w, hw, hwy⟩
    · exact Or.inr ⟨y, hy', h⟩
    · obtain rfl : w = z := Subtype.ext (IsGlued.eq y.2 hyS hwy.symm h)
      exact Or.inl hw
  have key {y z : ↥T.verticesᶜ} (h : Relation.EqvGen (fun y z : ↥T.verticesᶜ => T.IsGlued y z) y z)
      (hy : (Quot.mk _ y : T.Space) = Quot.mk _ x) : P y ↔ P z := by
    induction h with
    | rel y z h => exact ⟨hP h hy, hP h.symm ((hm h.symm).trans hy)⟩
    | refl y => exact Iff.rfl
    | symm y z h ih => exact (ih ((Quot.eqvGen_sound h).trans hy)).symm
    | trans y z w h _ ih ih' => exact (ih hy).trans (ih' ((Quot.eqvGen_sound h).symm.trans hy))
  refine ((key (Quot.eqvGen_exact hy) hy).2 (Or.inl (Or.inl rfl))).imp id fun ⟨z, hz, h⟩ => ?_
  exact Set.mem_biUnion hz h

/-- **The points of the glued space are closed.** -/
theorem t1Space : T1Space T.Space := by
  refine ⟨fun z => ?_⟩
  induction z using Quot.ind with
  | mk x => exact isQuotientMap_quot_mk.isClosed_preimage.1 (T.finite_setOf_mk_eq_mk x).isClosed

/-- The right side of the square is `u = 1`: `sidePt 1 s = (1, s)`. -/
theorem sidePt_one (s : I) : sidePt 1 s = (1, s) := rfl

/-- `sidePt` reads its side off the vector `![(s, 0), (1, s), (s, 1), (0, s)]`. -/
theorem sidePt_eq_vecCons (e : Fin 4) (s : I) :
    sidePt e s = Matrix.vecCons (s, 0) ![(1, s), (s, 1), (0, s)] e := rfl

/-- A face map whose open bottom side stalls, sending `2/5` and `3/5` to one point, is no face of
a rectangle gluing: the torus cut into two half-annuli `[aπ, (a + 1)π] × S¹`, reparametrised by
`(u, t) ↦ (t u + (1 - t) h u, t)`, where `h` is constant `1/2` on `[1/3, 2/3]`. -/
theorem not_exists_face_stalled_side :
    ¬ ∃ T : RectangleGluing (Fin 2), ∀ a p,
      ((T.face a p).1 : ℂ) = Circle.exp (π * ((a : ℕ) + ((p.2 : ℝ) * p.1 +
        (1 - p.2) * max (3 * (p.1 : ℝ) / 2 - 1 / 2) (min (3 * (p.1 : ℝ) / 2) (1 / 2))))) ∧
      (T.face a p).2 = Circle.exp (2 * π * p.2) := by
  rintro ⟨T, hT⟩
  have hs : (⟨2 / 5, by norm_num, by norm_num⟩ : I) ∈ Ioo 0 1 :=
    ⟨show (0 : ℝ) < 2 / 5 by norm_num, show (2 / 5 : ℝ) < 1 by norm_num⟩
  have hs' : (⟨3 / 5, by norm_num, by norm_num⟩ : I) ∈ Ioo 0 1 :=
    ⟨show (0 : ℝ) < 3 / 5 by norm_num, show (3 / 5 : ℝ) < 1 by norm_num⟩
  have h := T.injOn_side 0 0 hs hs' (Prod.ext (Subtype.ext ?_) ?_)
  · have h' := congrArg Subtype.val h
    norm_num at h'
  · simp only [sidePt, Matrix.cons_val_zero]
    rw [(hT _ _).1, (hT _ _).1]
    norm_num
  · simp only [sidePt, Matrix.cons_val_zero]
    rw [(hT _ _).2, (hT _ _).2]

/-- Near miss for `injOn_side`: the same two half-annuli with bottom and top sides stalling alike,
by `(u, t) ↦ (w u + (1 - w) h u, t)`, `w = 4 t (1 - t)`. Paired sides then share one
parametrisation, so only the injectivity on an open side rejects it: `2/5` and `3/5` go to one
point of the bottom side. -/
theorem not_exists_face_stalled_top_bottom :
    ¬ ∃ T : RectangleGluing (Fin 2), ∀ a p,
      ((T.face a p).1 : ℂ) = Circle.exp (π * ((a : ℕ) + (4 * p.2 * (1 - p.2) * p.1 +
        (1 - 4 * p.2 * (1 - p.2)) *
          max (3 * (p.1 : ℝ) / 2 - 1 / 2) (min (3 * (p.1 : ℝ) / 2) (1 / 2))))) ∧
      (T.face a p).2 = Circle.exp (2 * π * p.2) := by
  rintro ⟨T, hT⟩
  have hs : (⟨2 / 5, by norm_num, by norm_num⟩ : I) ∈ Ioo 0 1 :=
    ⟨show (0 : ℝ) < 2 / 5 by norm_num, show (2 / 5 : ℝ) < 1 by norm_num⟩
  have hs' : (⟨3 / 5, by norm_num, by norm_num⟩ : I) ∈ Ioo 0 1 :=
    ⟨show (0 : ℝ) < 3 / 5 by norm_num, show (3 / 5 : ℝ) < 1 by norm_num⟩
  have h := T.injOn_side 0 0 hs hs' (Prod.ext (Subtype.ext ?_) ?_)
  · have h' := congrArg Subtype.val h
    norm_num at h'
  · simp only [sidePt, Matrix.cons_val_zero]
    rw [(hT _ _).1, (hT _ _).1]
    norm_num
  · simp only [sidePt, Matrix.cons_val_zero]
    rw [(hT _ _).2, (hT _ _).2]

end RectangleGluing

namespace SpanningDisk

open scoped Manifold ContDiff Topology

open Knot.ChainTwo (chainTwo wedgeS step)

/-- A twist profile vanishes at `0`. -/
theorem IsProfile.apply_zero {φ : ℝ → ℝ} (hφ : IsProfile φ) : φ 0 = 0 := by
  obtain ⟨ε, hε, h⟩ := hφ.2.2.1
  exact h 0 ⟨le_rfl, hε.le⟩

/-- A twist profile is `1` at `1`. -/
theorem IsProfile.apply_one {φ : ℝ → ℝ} (hφ : IsProfile φ) : φ 1 = 1 := by
  obtain ⟨ε, hε, h⟩ := hφ.2.2.2
  exact h 1 ⟨by linarith, le_rfl⟩

/-- A twist profile maps `[0, 1]` into `[0, 1]`. -/
theorem IsProfile.mem_Icc {φ : ℝ → ℝ} (hφ : IsProfile φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ t ∈ Icc (0 : ℝ) 1 :=
  ⟨hφ.apply_zero ▸ hφ.2.1 ⟨le_rfl, zero_le_one⟩ ht ht.1,
    hφ.apply_one ▸ hφ.2.1 ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

/-- A twist profile takes every value between `0` and `1`. -/
theorem IsProfile.exists_eq {φ : ℝ → ℝ} (hφ : IsProfile φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, φ t = a := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) hφ.1.continuousOn
  rw [hφ.apply_zero, hφ.apply_one] at h
  exact h ha

/-- The identity is not a twist profile: it does not vanish near `0`. -/
theorem not_isProfile_id : ¬ IsProfile fun t => t := by
  intro h
  obtain ⟨ε, hε, h0⟩ := h.2.2.1
  exact hε.ne' (h0 ε ⟨hε.le, le_rfl⟩)

/-- A constant is not a twist profile: a profile rises from `0` to `1`. -/
theorem not_isProfile_const (a : ℝ) : ¬ IsProfile fun _ => a := by
  intro h
  have h0 : a = 0 := h.apply_zero
  have h1 : a = 1 := h.apply_one
  linarith

/-- A twist profile: `0` on `[0, 1/3]`, `1` on `[2/3, 1]`, a smooth step in between. -/
theorem isProfile_step : IsProfile step :=
  ⟨Knot.ChainTwo.contDiff_step.contDiffOn, Knot.ChainTwo.monotone_step.monotoneOn _,
    ⟨1 / 3, by norm_num, fun _ ht => Knot.ChainTwo.step_eq_zero ht.2⟩,
    ⟨1 / 3, by norm_num, fun _ ht => Knot.ChainTwo.step_eq_one (by linarith [ht.1])⟩⟩

/-- Half-way the step profile has the value `1/2`. -/
theorem step_half : step (1 / 2) = 1 / 2 := Knot.ChainTwo.step_half

section General

variable {k : ℕ} {C : Knot.Link (𝓡 3) 𝕊³ k} {i : Fin k} {c : ℂ × ℝ → 𝕊³} {φ : ℝ → ℝ}

/-- A wedge is injective on `(int D) × [0, 1]`. -/
theorem IsWedge.injOn (hc : IsWedge C i c) : InjOn c (ball 0 1 ×ˢ Icc 0 1) := fun p hp q hq h =>
  congrArg Subtype.val (hc.2.1.2.2.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)

/-- On the boundary circle a wedge takes its values on the component `K`. -/
theorem IsWedge.apply_mem_range_of_mem_sphere (hc : IsWedge C i c) {x : ℂ}
    (hx : x ∈ sphere (0 : ℂ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c (x, t) ∈ range (C i) := by
  rw [hc.2.2.2.2.1 x hx t ht, ← hc.2.2.2.1]
  exact ⟨x, hx, rfl⟩

/-- A rotation about the origin keeps the open unit disk. -/
theorem exp_mul_mem_ball (φ : ℝ → ℝ) (n : ℤ) {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (t : ℝ) :
    Complex.exp (2 * π * n * φ t * Complex.I) * x ∈ ball (0 : ℂ) 1 := by
  have h : Complex.exp (2 * π * n * φ t * Complex.I) =
      Complex.exp (((2 * π * n * φ t : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [mem_ball_zero_iff] at hx ⊢
  rwa [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The law of the twisting operation: `τ (c (x, t)) = c (e^{2πinφ(t)} x, t)` for `x` in the open
disk and `t ∈ [0, 1]`.  The preimage chosen in the definition is the only one. -/
theorem twistMap_apply (hc : IsWedge C i c) (φ : ℝ → ℝ) (n : ℤ) {x : ℂ} {t : ℝ}
    (hx : x ∈ ball (0 : ℂ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    twistMap c φ n (c (x, t)) = c (Complex.exp (2 * π * n * φ t * Complex.I) * x, t) := by
  have hp : (x, t) ∈ ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hx, ht⟩
  have hmem : c (x, t) ∈ c '' (ball 0 1 ×ˢ Icc 0 1) := mem_image_of_mem _ hp
  have hinv : Function.invFunOn c (ball 0 1 ×ˢ Icc 0 1) (c (x, t)) = (x, t) :=
    hc.injOn.leftInvOn_invFunOn hp
  unfold twistMap
  rw [if_pos hmem, hinv]

/-- Off the image of `(int D) × [0, 1]` the twisting operation is the identity. -/
theorem twistMap_of_notMem (φ : ℝ → ℝ) (n : ℤ) {y : 𝕊³} (hy : y ∉ c '' (ball 0 1 ×ˢ Icc 0 1)) :
    twistMap c φ n y = y := by
  unfold twistMap
  rw [if_neg hy]

/-- Twisting `n` times and then `m` times is twisting `m + n` times. -/
theorem twistMap_twistMap (hc : IsWedge C i c) (φ : ℝ → ℝ) (m n : ℤ) (y : 𝕊³) :
    twistMap c φ m (twistMap c φ n y) = twistMap c φ (m + n) y := by
  by_cases hy : y ∈ c '' (ball 0 1 ×ˢ Icc 0 1)
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
    rw [twistMap_apply hc φ n hx ht, twistMap_apply hc φ m (exp_mul_mem_ball φ n hx t) ht,
      twistMap_apply hc φ (m + n) hx ht, ← mul_assoc, ← Complex.exp_add]
    congr 4
    push_cast
    ring
  · rw [twistMap_of_notMem φ n hy, twistMap_of_notMem φ m hy, twistMap_of_notMem φ (m + n) hy]

/-- Twisting zero times is the identity. -/
theorem twistMap_zero (hc : IsWedge C i c) (φ : ℝ → ℝ) (y : 𝕊³) : twistMap c φ 0 y = y := by
  by_cases hy : y ∈ c '' (ball 0 1 ×ˢ Icc 0 1)
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
    rw [twistMap_apply hc φ 0 hx ht]
    simp
  · exact twistMap_of_notMem φ 0 hy

/-- The inverse of the twisting operation is the same construction for `-n`. -/
theorem twistMap_neg_twistMap (hc : IsWedge C i c) (φ : ℝ → ℝ) (n : ℤ) (y : 𝕊³) :
    twistMap c φ (-n) (twistMap c φ n y) = y := by
  rw [twistMap_twistMap hc, neg_add_cancel, twistMap_zero hc]

/-- The twisting operation for `-n` is inverted by the one for `n`. -/
theorem twistMap_twistMap_neg (hc : IsWedge C i c) (φ : ℝ → ℝ) (n : ℤ) (y : 𝕊³) :
    twistMap c φ n (twistMap c φ (-n) y) = y := by
  rw [twistMap_twistMap hc, add_neg_cancel, twistMap_zero hc]

/-- The twisting operation is injective. -/
theorem twistMap_injective (hc : IsWedge C i c) (φ : ℝ → ℝ) (n : ℤ) :
    Function.Injective (twistMap c φ n) :=
  Function.LeftInverse.injective (twistMap_neg_twistMap hc φ n)

/-- The image of `(int D) × [0, 1]` under a wedge misses the component `K`. -/
theorem IsWedge.apply_notMem_range (hc : IsWedge C i c) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) : c p ∉ range (C i) := by
  obtain ⟨x, t⟩ := p
  obtain ⟨hx, ht⟩ := hp
  intro hK
  rw [← hc.2.2.2.1] at hK
  obtain ⟨y, hy, hyx⟩ := hK
  have hyt : c (y, t) = c (x, t) := by
    rw [hc.2.2.2.2.1 y hy t ht]; exact hyx
  have hynorm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  -- approach `y` radially from inside the disk
  let u : ℕ → ℂ := fun m => ((1 - 1 / ((m : ℝ) + 2) : ℝ) : ℂ) * y
  have hu_mem : ∀ m, u m ∈ ball (0 : ℂ) 1 := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have h2 : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one hm]; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [mem_ball_zero_iff, norm_mul, hynorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 y) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2) : ℝ)) Filter.atTop (𝓝 1) := by
      have h1 : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        refine h2.congr fun m => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring_nf
      simpa using h1.const_sub 1
    have h3 : Filter.Tendsto (fun m : ℕ => ((1 - 1 / ((m : ℝ) + 2) : ℝ) : ℂ)) Filter.atTop
        (𝓝 ((1 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp h0
    have h4 := h3.mul_const y
    rwa [Complex.ofReal_one, one_mul] at h4
  -- the images converge to `c (x, t)`
  have hcont : Filter.Tendsto (fun m => c (u m, t)) Filter.atTop (𝓝 (c (x, t))) := by
    rw [← hyt]
    have hyD : (y, t) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨mem_closedBall_zero_iff.2 hynorm.le, ht⟩
    refine (hc.1 (y, t) hyD).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hu_tend.prodMk_nhds tendsto_const_nhds, Filter.Eventually.of_forall fun m =>
      ⟨ball_subset_closedBall (hu_mem m), ht⟩⟩
  -- the embedding pulls this back to convergence of the parameters
  let q : ℕ → ↥(ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := fun m => ⟨(u m, t), hu_mem m, ht⟩
  have hq : Filter.Tendsto q Filter.atTop (𝓝 ⟨(x, t), hx, ht⟩) := by
    rw [hc.2.1.2.2.isInducing.tendsto_nhds_iff]
    exact hcont
  have hq' : Filter.Tendsto (fun m => u m) Filter.atTop (𝓝 x) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hq
  have hxy : x = y := tendsto_nhds_unique hq' hu_tend
  rw [hxy, mem_ball_zero_iff, hynorm] at hx
  exact lt_irrefl _ hx

/-- The points where the other components cross the disk lie in its interior. -/
theorem IsWedge.punctures_subset_ball (hc : IsWedge C i c) :
    {x ∈ closedBall (0 : ℂ) 1 | c (x, 0) ∈ C.carrier \ range (C i)} ⊆ ball (0 : ℂ) 1 := by
  rintro x ⟨hx, hxC⟩
  by_contra hxb
  have hxs : x ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (mem_closedBall_zero_iff.1 hx) (not_lt.1 fun h => hxb (mem_ball_zero_iff.2 h))
  exact hxC.2 (hc.apply_mem_range_of_mem_sphere hxs ⟨le_rfl, zero_le_one⟩)

/-- On the component `K` the twisting operation is the identity. -/
theorem twistMap_of_mem_range (hc : IsWedge C i c) (φ : ℝ → ℝ) (n : ℤ) {y : 𝕊³}
    (hy : y ∈ range (C i)) : twistMap c φ n y = y :=
  twistMap_of_notMem φ n fun ⟨_, hp, hpy⟩ => hc.apply_notMem_range hp (hpy ▸ hy)

/-- The twisting operation carries the complement of `K` into itself. -/
theorem twistMap_mem_compl (hc : IsWedge C i c) (φ : ℝ → ℝ) (n : ℤ) {y : 𝕊³}
    (hy : y ∈ (range (C i))ᶜ) : twistMap c φ n y ∈ (range (C i))ᶜ := by
  by_cases hyS : y ∈ c '' (ball 0 1 ×ˢ Icc 0 1)
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hyS
    rw [twistMap_apply hc φ n hx ht]
    exact hc.apply_notMem_range ⟨exp_mul_mem_ball φ n hx t, ht⟩
  · rwa [twistMap_of_notMem φ n hyS]

/-- The twisting operation is continuous on the complement of the component `K`. -/
theorem continuousOn_twistMap (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) :
    ContinuousOn (twistMap c φ n) (range (C i))ᶜ := by
  obtain ⟨ε₀, hε₀, h0⟩ := hφ.2.2.1
  obtain ⟨ε₁, hε₁, h1⟩ := hφ.2.2.2
  set ε := min ε₀ ε₁ with hε
  have hεpos : 0 < ε := lt_min hε₀ hε₁
  -- the compact core of the wedge, off which the twist is the identity
  set F : Set 𝕊³ := c '' (closedBall 0 1 ×ˢ Icc ε (1 - ε)) with hF
  have hFclosed : IsClosed F := by
    refine (IsCompact.image_of_continuousOn ?_ (hc.1.mono ?_)).isClosed
    · exact (isCompact_closedBall 0 1).prod isCompact_Icc
    · exact prod_mono subset_rfl (Icc_subset_Icc hεpos.le (by linarith))
  set V : Set 𝕊³ := c '' (ball 0 1 ×ˢ Ioo 0 1) with hV
  have hVopen : IsOpen V := hc.2.2.2.2.2.1
  have hU : ∀ y ∈ Fᶜ, ContinuousAt (twistMap c φ n) y := by
    intro y hy
    have hev : ∀ᶠ z in 𝓝 y, twistMap c φ n z = z := by
      filter_upwards [hFclosed.isOpen_compl.mem_nhds hy] with z hz
      by_cases hzS : z ∈ c '' (ball 0 1 ×ˢ Icc 0 1)
      · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hzS
        rw [twistMap_apply hc φ n hx ht]
        have htF : t ∉ Icc ε (1 - ε) := fun htF =>
          hz ⟨(x, t), ⟨ball_subset_closedBall hx, htF⟩, rfl⟩
        have hφt : φ t = 0 ∨ φ t = 1 := by
          rw [mem_Icc, not_and_or, not_le, not_le] at htF
          rcases htF with h | h
          · exact Or.inl (h0 t ⟨ht.1, h.le.trans (min_le_left _ _)⟩)
          · exact Or.inr (h1 t ⟨by linarith [min_le_right ε₀ ε₁], ht.2⟩)
        have hexp : Complex.exp (2 * π * n * φ t * Complex.I) = 1 := by
          rcases hφt with h | h
          · rw [h]; simp
          · rw [h, ← Complex.exp_int_mul_two_pi_mul_I n]
            congr 1
            push_cast
            ring
        rw [hexp, one_mul]
      · exact twistMap_of_notMem φ n hzS
    exact continuousAt_id.congr (hev.mono fun z hz => hz.symm)
  have hVc : ∀ y ∈ V, ContinuousAt (twistMap c φ n) y := by
    intro y hy
    have hVS : V ⊆ c '' (ball 0 1 ×ˢ Icc 0 1) :=
      image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
    -- the inverse of `c` on the open part of the wedge
    let g : V → ↥(ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := fun z =>
      ⟨Function.invFunOn c (ball 0 1 ×ˢ Icc 0 1) z, Function.invFunOn_mem (hVS z.2)⟩
    have hg : ∀ z : V, c (g z) = z := fun z => Function.invFunOn_eq (hVS z.2)
    have hgc : Continuous g := by
      rw [hc.2.1.2.2.isInducing.continuous_iff]
      exact continuous_subtype_val.congr fun z => (hg z).symm
    have h2 : Continuous fun z : V => (g z).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp hgc)
    have h1 : Continuous fun z : V => (g z).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp hgc)
    have hφc : Continuous fun z : V => φ (g z).1.2 :=
      hφ.1.continuousOn.comp_continuous h2 fun z => (g z).2.2
    have hturn : Continuous fun z : V =>
        ((Complex.exp (2 * π * n * φ (g z).1.2 * Complex.I) * (g z).1.1, (g z).1.2) : ℂ × ℝ) := by
      refine Continuous.prodMk ?_ h2
      refine (Complex.continuous_exp.comp ?_).mul h1
      exact (continuous_const.mul (Complex.continuous_ofReal.comp hφc)).mul continuous_const
    have hmemD : ∀ z : V,
        ((Complex.exp (2 * π * n * φ (g z).1.2 * Complex.I) * (g z).1.1, (g z).1.2) : ℂ × ℝ) ∈
          closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := fun z =>
      ⟨ball_subset_closedBall (exp_mul_mem_ball φ n (g z).2.1 _), (g z).2.2⟩
    have hcomp := hc.1.comp_continuous hturn hmemD
    have heq : ∀ z : V, twistMap c φ n z =
        c (Complex.exp (2 * π * n * φ (g z).1.2 * Complex.I) * (g z).1.1, (g z).1.2) := by
      intro z
      conv_lhs => rw [← hg z]
      exact twistMap_apply hc φ n (g z).2.1 (g z).2.2
    have hon : ContinuousOn (twistMap c φ n) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hcomp.congr fun z => (heq z).symm
    exact hon.continuousAt (hVopen.mem_nhds hy)
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hyF : y ∈ F
  · refine hVc y ?_
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hyF
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hεpos.le.trans ht.1, ht.2.trans (by linarith)⟩
    have hxb : x ∈ ball (0 : ℂ) 1 := by
      by_contra hxb
      have hxs : x ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.1 hx)
          (not_lt.1 fun h => hxb (mem_ball_zero_iff.2 h))
      exact hy (hc.apply_mem_range_of_mem_sphere hxs ht01)
    exact ⟨(x, t), ⟨hxb, lt_of_lt_of_le hεpos ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩, rfl⟩
  · exact hU y hyF

/-- The twisting operation `τ` on its own domain: a homeomorphism of `S³ ∖ K` onto itself, whose
inverse is the same construction for `-n`. -/
noncomputable def twistHomeomorph (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) :
    ↥(range (C i))ᶜ ≃ₜ ↥(range (C i))ᶜ where
  toFun y := ⟨twistMap c φ n y, twistMap_mem_compl hc φ n y.2⟩
  invFun y := ⟨twistMap c φ (-n) y, twistMap_mem_compl hc φ (-n) y.2⟩
  left_inv y := Subtype.ext (twistMap_neg_twistMap hc φ n y)
  right_inv y := Subtype.ext (twistMap_twistMap_neg hc φ n y)
  continuous_toFun := (continuousOn_twistMap hc hφ n).domRestrict.subtype_mk _
  continuous_invFun := (continuousOn_twistMap hc hφ (-n)).domRestrict.subtype_mk _

/-- The homeomorphism of `S³ ∖ K` is the twisting operation. -/
theorem twistHomeomorph_apply (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ)
    (y : ↥(range (C i))ᶜ) : (twistHomeomorph hc hφ n y : 𝕊³) = twistMap c φ n y := rfl

/-- The inverse of the homeomorphism of `S³ ∖ K` is the twisting operation for `-n`. -/
theorem twistHomeomorph_symm (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) :
    (twistHomeomorph hc hφ n).symm = twistHomeomorph hc hφ (-n) :=
  Homeomorph.ext fun _ => rfl

/-- A point lies on the twisted link exactly when it is the image under `τ` of a point of `C`. -/
theorem twistMap_mem_twistLink_iff (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) (y : 𝕊³) :
    twistMap c φ n y ∈ twistLink C i c hc φ hφ n ↔ y ∈ C.carrier := by
  have hK : range (C i) ⊆ C.carrier := subset_iUnion (fun j => range (C j)) i
  constructor
  · rintro (h | ⟨y', hy', h⟩)
    · by_contra hy
      exact twistMap_mem_compl hc φ n (fun hyK => hy (hK hyK)) h
    · exact twistMap_injective hc φ n h ▸ hy'.1
  · intro hy
    by_cases hyK : y ∈ range (C i)
    · exact Or.inl (by rwa [twistMap_of_mem_range hc φ n hyK])
    · exact Or.inr ⟨y, ⟨hy, hyK⟩, rfl⟩

/-- Twisting zero times gives the link `C` back. -/
theorem twistLink_zero (hc : IsWedge C i c) (hφ : IsProfile φ) :
    twistLink C i c hc φ hφ 0 = C.carrier := by
  have hK : range (C i) ⊆ C.carrier := subset_iUnion (fun j => range (C j)) i
  unfold twistLink
  rw [show twistMap c φ 0 = id from funext (twistMap_zero hc φ), image_id, union_sdiff_cancel hK]

/-- The component `K` stays in the twisted link. -/
theorem range_subset_twistLink (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) :
    range (C i) ⊆ twistLink C i c hc φ hφ n := subset_union_left

/-- The twisted link is the union of the `k` closed curves `τ ∘ C j`. -/
theorem twistLink_eq_iUnion (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) :
    twistLink C i c hc φ hφ n = ⋃ j, range fun s => twistMap c φ n (C j s) := by
  ext y
  obtain ⟨z, rfl⟩ : ∃ z, twistMap c φ n z = y :=
    ⟨twistMap c φ (-n) y, twistMap_twistMap_neg hc φ n y⟩
  rw [twistMap_mem_twistLink_iff, Knot.Link.carrier]
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨j, s, rfl⟩
    exact ⟨j, s, rfl⟩
  · rintro ⟨j, s, h⟩
    exact ⟨j, s, twistMap_injective hc φ n h⟩

/-- Each curve `τ ∘ C j` of the twisted link is continuous. -/
theorem continuous_twistMap_comp (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) (j : Fin k) :
    Continuous fun s => twistMap c φ n (C j s) := by
  have hCj : Continuous (C j) := (C.contMDiff j).continuous
  by_cases hj : j = i
  · subst hj
    exact hCj.congr fun s => (twistMap_of_mem_range hc φ n ⟨s, rfl⟩).symm
  · refine (continuousOn_twistMap hc hφ n).comp_continuous hCj fun s => ?_
    rintro ⟨s', hs'⟩
    exact hj (C.injective hs').1.symm

/-- The restriction of the twisting operation is a homeomorphism of the complement of the link
`C` onto the complement of the twisted link. -/
noncomputable def complHomeomorph (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ) :
    ↥C.complement ≃ₜ ↥(twistLink C i c hc φ hφ n)ᶜ where
  toFun y := ⟨twistMap c φ n y, fun h => y.2 ((twistMap_mem_twistLink_iff hc hφ n y).1 h)⟩
  invFun z := ⟨twistMap c φ (-n) z, fun h => z.2 (by
    rw [← twistMap_twistMap_neg hc φ n z]
    exact (twistMap_mem_twistLink_iff hc hφ n _).2 h)⟩
  left_inv y := Subtype.ext (twistMap_neg_twistMap hc φ n y)
  right_inv z := Subtype.ext (twistMap_twistMap_neg hc φ n z)
  continuous_toFun := by
    have hK : range (C i) ⊆ C.carrier := subset_iUnion (fun j => range (C j)) i
    exact ((continuousOn_twistMap hc hφ n).mono
      (compl_subset_compl.2 hK)).domRestrict.subtype_mk _
  continuous_invFun :=
    ((continuousOn_twistMap hc hφ (-n)).mono
      (compl_subset_compl.2 (range_subset_twistLink hc hφ n))).domRestrict.subtype_mk _

/-- The homeomorphism of the complements is the twisting operation. -/
theorem complHomeomorph_apply (hc : IsWedge C i c) (hφ : IsProfile φ) (n : ℤ)
    (y : ↥C.complement) : (complHomeomorph hc hφ n y : 𝕊³) = twistMap c φ n y := rfl

/-- The twisting operation depends only on the values of `c` on `D × [0, 1]` and of `φ` on
`[0, 1]`. -/
theorem twistMap_congr {c' : ℂ × ℝ → 𝕊³} {φ' : ℝ → ℝ} (hc : IsWedge C i c)
    (hc' : IsWedge C i c') (hcc : EqOn c c' (closedBall 0 1 ×ˢ Icc 0 1))
    (hφφ : EqOn φ φ' (Icc 0 1)) (n : ℤ) : twistMap c φ n = twistMap c' φ' n := by
  have hS : ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono ball_subset_closedBall subset_rfl
  have himg : c '' (ball 0 1 ×ˢ Icc 0 1) = c' '' (ball 0 1 ×ˢ Icc 0 1) :=
    image_congr fun p hp => hcc (hS hp)
  funext y
  by_cases hy : y ∈ c '' (ball 0 1 ×ˢ Icc 0 1)
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
    rw [twistMap_apply hc φ n hx ht, hcc (hS ⟨hx, ht⟩), twistMap_apply hc' φ' n hx ht, ← hφφ ht]
    exact hcc ⟨ball_subset_closedBall (exp_mul_mem_ball φ n hx t), ht⟩
  · rw [twistMap_of_notMem φ n hy, twistMap_of_notMem φ' n (himg ▸ hy)]

/-- The twisted link depends only on the values of `c` on `D × [0, 1]` and of `φ` on `[0, 1]`. -/
theorem twistLink_congr {c' : ℂ × ℝ → 𝕊³} {φ' : ℝ → ℝ} (hc : IsWedge C i c)
    (hc' : IsWedge C i c') (hφ : IsProfile φ) (hφ' : IsProfile φ')
    (hcc : EqOn c c' (closedBall 0 1 ×ˢ Icc 0 1)) (hφφ : EqOn φ φ' (Icc 0 1)) (n : ℤ) :
    twistLink C i c hc φ hφ n = twistLink C i c' hc' φ' hφ' n := by
  unfold twistLink
  rw [twistMap_congr hc hc' hcc hφφ n]

end General

section ChainTwo

/-- The first ring of the chain `C₂` of two rings is the great circle `s ↦ (e^{is}, 0)`. -/
theorem chainTwo_apply_zero (s : ℝ) : (chainTwo 0 s : 𝔼[4]) = !₂[cos s, sin s, 0, 0] := by
  rw [Knot.ChainTwo.coe_chainTwo, Knot.ChainTwo.curve_zero, Knot.euclidean_four_ext_iff]
  simp

/-- The second ring of the chain `C₂` is the curve `s ↦ (4/5 e^{is}, 3/5 e^{2is})`, which goes
twice around the first ring. -/
theorem chainTwo_apply_one (s : ℝ) :
    (chainTwo 1 s : 𝔼[4]) =
      !₂[4 / 5 * cos s, 4 / 5 * sin s, 3 / 5 * cos (2 * s), 3 / 5 * sin (2 * s)] := rfl

/-- The wedge of the chain `C₂` in coordinates:
`c (x, t) = (e^{iπt(1 - |x|²)/3} · 2x, e^{iπt/2} · (1 - |x|²)) / (1 + |x|²)`. -/
theorem wedgeS_apply (x : ℂ) (t : ℝ) :
    (wedgeS (x, t) : 𝔼[4]) =
      !₂[2 / (1 + ‖x‖ ^ 2) *
          (cos (π * t * (1 - ‖x‖ ^ 2) / 3) * x.re - sin (π * t * (1 - ‖x‖ ^ 2) / 3) * x.im),
        2 / (1 + ‖x‖ ^ 2) *
          (sin (π * t * (1 - ‖x‖ ^ 2) / 3) * x.re + cos (π * t * (1 - ‖x‖ ^ 2) / 3) * x.im),
        (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) * cos (π * t / 2),
        (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) * sin (π * t / 2)] :=
  Knot.ChainTwo.wedge_eq x t

/-- A wedge along the disk `x ↦ (2x, 1 - |x|²) / (1 + |x|²)` spanning the first ring of the chain
`C₂` of two rings: the disk is swept through the quarter turn `0 ≤ arg w ≤ π/2` about the ring,
along the second ring. -/
theorem isWedge_chainTwo : IsWedge chainTwo 0 wedgeS :=
  ⟨Knot.ChainTwo.continuous_wedgeS.continuousOn,
    ⟨Knot.ChainTwo.contDiff_wedge.contDiffOn,
      fun _ hp => Knot.ChainTwo.injective_fderivWithin_wedge hp, Knot.ChainTwo.isEmbedding_wedgeS⟩,
    ⟨Knot.ChainTwo.contDiff_disk.contDiffOn,
      fun _ hx => Knot.ChainTwo.injective_fderivWithin_disk hx, Knot.ChainTwo.isEmbedding_diskS⟩,
    Knot.ChainTwo.image_diskS_sphere,
    fun _ hx t _ => Knot.ChainTwo.wedgeS_of_mem_sphere hx t,
    Knot.ChainTwo.isOpen_image_wedgeS,
    fun j hj s _ hx h => Knot.ChainTwo.transversal_wedgeS j hj s hx h,
    Knot.ChainTwo.finite_punctures_wedgeS,
    fun _ hx t _ => Knot.ChainTwo.wedgeS_mem_carrier_diff_iff hx t⟩

/-- The second ring of the chain `C₂` crosses the disk spanning the first ring twice, at
`x = 1/2` and at `x = -1/2`. -/
theorem punctures_chainTwo :
    {x ∈ closedBall (0 : ℂ) 1 | wedgeS (x, 0) ∈ chainTwo.carrier \ range (chainTwo 0)} =
      {1 / 2, -1 / 2} :=
  Knot.ChainTwo.punctures_wedgeS

/-- The twisting operation of the chain `C₂` in coordinates: on the quarter `0 ≤ arg w ≤ π/2` of
the sphere, off the first ring, it turns the plane of `z` by the angle `2πnφ(2 arg w / π)`. -/
theorem chainTwo_twistMap_apply (φ : ℝ → ℝ) (n : ℤ) (y : 𝕊³) (h2 : 0 ≤ (y : 𝔼[4]) 2)
    (h3 : 0 ≤ (y : 𝔼[4]) 3) (h0 : ¬((y : 𝔼[4]) 2 = 0 ∧ (y : 𝔼[4]) 3 = 0)) :
    (twistMap wedgeS φ n y : 𝔼[4]) =
      !₂[cos (2 * π * n * φ (2 / π * Complex.arg ⟨(y : 𝔼[4]) 2, (y : 𝔼[4]) 3⟩)) * (y : 𝔼[4]) 0 -
          sin (2 * π * n * φ (2 / π * Complex.arg ⟨(y : 𝔼[4]) 2, (y : 𝔼[4]) 3⟩)) * (y : 𝔼[4]) 1,
        sin (2 * π * n * φ (2 / π * Complex.arg ⟨(y : 𝔼[4]) 2, (y : 𝔼[4]) 3⟩)) * (y : 𝔼[4]) 0 +
          cos (2 * π * n * φ (2 / π * Complex.arg ⟨(y : 𝔼[4]) 2, (y : 𝔼[4]) 3⟩)) * (y : 𝔼[4]) 1,
        (y : 𝔼[4]) 2, (y : 𝔼[4]) 3] := by
  have hy := mem_sphere_zero_iff_norm.1 y.2
  have hz : Knot.OpenBook.z₂ (y : 𝔼[4]) = ⟨(y : 𝔼[4]) 2, (y : 𝔼[4]) 3⟩ :=
    Complex.ext (Knot.OpenBook.z₂_re _) (Knot.OpenBook.z₂_im _)
  have h0' : Knot.OpenBook.z₂ (y : 𝔼[4]) ≠ 0 := fun h => h0
    ⟨by rw [← Knot.OpenBook.z₂_re, h, Complex.zero_re],
      by rw [← Knot.OpenBook.z₂_im, h, Complex.zero_im]⟩
  have hx := Knot.ChainTwo.unwedge_fst_mem_ball hy h0'
  have ht := Knot.ChainTwo.unwedge_snd_mem_Icc h2 h3
  have hyw : wedgeS
      ((Knot.ChainTwo.unwedge (y : 𝔼[4])).1, (Knot.ChainTwo.unwedge (y : 𝔼[4])).2) = y :=
    Subtype.ext (by
      show Knot.ChainTwo.wedge _ = _
      rw [Prod.mk.eta, Knot.ChainTwo.wedge_unwedge hy h0'])
  rw [← hz, ← Knot.ChainTwo.unwedge_snd, ← Knot.ChainTwo.wedge_rotate_unwedge hy h0']
  conv_lhs => rw [← hyw]
  rw [twistMap_apply isWedge_chainTwo φ n hx ht]
  show Knot.ChainTwo.wedge _ = _
  congr 3
  push_cast
  rfl

/-- Off the quarter `0 ≤ arg w ≤ π/2` the twisting operation of the chain `C₂` is the identity. -/
theorem chainTwo_twistMap_of_neg (φ : ℝ → ℝ) (n : ℤ) (y : 𝕊³)
    (h : (y : 𝔼[4]) 2 < 0 ∨ (y : 𝔼[4]) 3 < 0) : twistMap wedgeS φ n y = y := by
  refine twistMap_of_notMem φ n fun hy => ?_
  rw [Knot.ChainTwo.image_wedgeS_Icc] at hy
  rcases h with h | h
  · exact absurd hy.1 (not_le.2 h)
  · exact absurd hy.2.1 (not_le.2 h)

/-- The first strand of the second ring through the wedge, after twisting: the point with
parameter `s = πt/4`, `0 ≤ t ≤ 1`, is turned about the first ring by the angle `2πnφ(t)`. -/
theorem chainTwo_twistMap_ring (φ : ℝ → ℝ) (n : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (twistMap wedgeS φ n (chainTwo 1 (π * t / 4)) : 𝔼[4]) =
      !₂[4 / 5 * cos (π * t / 4 + 2 * π * n * φ t), 4 / 5 * sin (π * t / 4 + 2 * π * n * φ t),
        3 / 5 * cos (2 * (π * t / 4)), 3 / 5 * sin (2 * (π * t / 4))] := by
  have hpt : chainTwo 1 (π * t / 4) = wedgeS (1 / 2, t) :=
    Subtype.ext (Knot.ChainTwo.wedge_half t).symm
  have hx : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  rw [hpt, twistMap_apply isWedge_chainTwo φ n hx ht]
  have h := Knot.ChainTwo.wedge_rotate_half (2 * π * n * φ t) t
  push_cast at h
  exact h

/-- The second strand of the second ring through the wedge, after twisting: the point with
parameter `s = πt/4 + π`, `0 ≤ t ≤ 1`, is turned about the first ring by the angle `2πnφ(t)`. -/
theorem chainTwo_twistMap_ring_add_pi (φ : ℝ → ℝ) (n : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (twistMap wedgeS φ n (chainTwo 1 (π * t / 4 + π)) : 𝔼[4]) =
      !₂[4 / 5 * cos (π * t / 4 + π + 2 * π * n * φ t),
        4 / 5 * sin (π * t / 4 + π + 2 * π * n * φ t),
        3 / 5 * cos (2 * (π * t / 4 + π)), 3 / 5 * sin (2 * (π * t / 4 + π))] := by
  have hpt : chainTwo 1 (π * t / 4 + π) = wedgeS (-1 / 2, t) :=
    Subtype.ext (Knot.ChainTwo.wedge_neg_half t).symm
  have hx : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  rw [hpt, twistMap_apply isWedge_chainTwo φ n hx ht]
  have h := Knot.ChainTwo.wedge_rotate_neg_half (2 * π * n * φ t) t
  push_cast at h
  exact h

/-- Outside the wedge the second ring is not moved by the twisting operation. -/
theorem chainTwo_twistMap_ring_of_neg (φ : ℝ → ℝ) (n : ℤ) {s : ℝ}
    (h : cos (2 * s) < 0 ∨ sin (2 * s) < 0) :
    twistMap wedgeS φ n (chainTwo 1 s) = chainTwo 1 s := by
  refine chainTwo_twistMap_of_neg φ n _ ?_
  rcases h with h | h
  · left
    show 3 / 5 * cos (2 * s) < 0
    linarith
  · right
    show 3 / 5 * sin (2 * s) < 0
    linarith

/-- Half-way through the wedge one full twist, with the step profile, has exchanged the two
strands of the second ring: the point with parameter `π/8` goes to the point with parameter
`π/8 + π`. -/
theorem chainTwo_twistMap_step_half :
    twistMap wedgeS step 1 (chainTwo 1 (π / 8)) = chainTwo 1 (π / 8 + π) := by
  have h1 : π / 8 = π * (1 / 2) / 4 := by ring
  have hpt : chainTwo 1 (π * (1 / 2) / 4) = wedgeS (1 / 2, 1 / 2) :=
    Subtype.ext (Knot.ChainTwo.wedge_half _).symm
  have hpt' : chainTwo 1 (π * (1 / 2) / 4 + π) = wedgeS (-1 / 2, 1 / 2) :=
    Subtype.ext (Knot.ChainTwo.wedge_neg_half _).symm
  have hx : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  rw [h1, hpt, hpt', twistMap_apply isWedge_chainTwo step 1 hx ⟨by norm_num, by norm_num⟩,
    step_half]
  have he : Complex.exp (2 * π * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [he]
  congr 2
  norm_num

/-- One twist changes the chain `C₂`, whatever the profile: the twisted link is another subset of
the sphere. -/
theorem chainTwo_twistLink_ne {φ : ℝ → ℝ} (hφ : IsProfile φ) :
    twistLink chainTwo 0 wedgeS isWedge_chainTwo φ hφ 1 ≠ chainTwo.carrier := by
  intro hL
  obtain ⟨t, ht, hφt⟩ := hφ.exists_eq (a := 1 / 4) ⟨by norm_num, by norm_num⟩
  have hmem : twistMap wedgeS φ 1 (chainTwo 1 (π * t / 4)) ∈ chainTwo.carrier := by
    rw [← hL, twistMap_mem_twistLink_iff]
    exact mem_iUnion.2 ⟨1, mem_range_self _⟩
  have hP := chainTwo_twistMap_ring φ 1 ht
  rw [hφt] at hP
  simp only [Knot.Link.carrier, mem_iUnion] at hmem
  obtain ⟨j, s, hs⟩ := hmem
  have hs' : (chainTwo j s : 𝔼[4]) = Knot.torusPoint (4 / 5) (3 / 5)
      (π * t / 4 + 2 * π * ((1 : ℤ) : ℝ) * (1 / 4)) (2 * (π * t / 4)) :=
    (congrArg Subtype.val hs).trans hP
  fin_cases j
  · -- the point is not on the first ring
    have h2 := congrFun (congrArg (fun y : 𝔼[4] => (y : Fin 4 → ℝ)) hs') 2
    have h3 := congrFun (congrArg (fun y : 𝔼[4] => (y : Fin 4 → ℝ)) hs') 3
    simp only [Knot.ChainTwo.coe_chainTwo, Knot.ChainTwo.curve, Fin.zero_eta, if_true,
      Knot.torusPoint.apply_two, Knot.torusPoint.apply_three] at h2 h3
    nlinarith [sin_sq_add_cos_sq (2 * (π * t / 4))]
  · -- nor on the second one: its two angles do not fit
    have h' := (Knot.torusPoint.eq_iff (r₁ := 4 / 5) (r₂ := 3 / 5)).1 hs'
    obtain ⟨a, ha⟩ := h'.1.resolve_left (by norm_num)
    obtain ⟨b, hb⟩ := h'.2.resolve_left (by norm_num)
    have hpar : (2 * a - b : ℝ) * (2 * π) = -π := by
      push_cast at ha
      linarith
    have hint : (2 * (2 * a - b) : ℝ) = -1 := by
      have hπ := pi_pos
      nlinarith
    have hint' : 2 * (2 * a - b) = (-1 : ℤ) := by exact_mod_cast hint
    omega

/-- The straight quarter-turn sweep `(x, t) ↦ (z, e^{iπt/2} w)` of the same disk is not a wedge
for the chain `C₂`: it would carry the crossing point `(4/5, 3/5)` of the second ring to the
point `(4/5, 3i/5)`, which is off the chain. -/
theorem not_isWedge_straight (c : ℂ × ℝ → 𝕊³) (h0 : (c (1 / 2, 0) : 𝔼[4]) = !₂[4 / 5, 0, 3 / 5, 0])
    (h1 : (c (1 / 2, 1) : 𝔼[4]) = !₂[4 / 5, 0, 0, 3 / 5]) : ¬ IsWedge chainTwo 0 c := by
  intro hc
  have hx : (1 / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; norm_num
  have hiff := hc.2.2.2.2.2.2.2.2 (1 / 2) hx 1 ⟨zero_le_one, le_rfl⟩
  rw [Knot.ChainTwo.mem_carrier_diff_iff, Knot.ChainTwo.mem_carrier_diff_iff, h0, h1] at hiff
  have hmem : (!₂[4 / 5, 0, 3 / 5, 0] : 𝔼[4]) ∈ range (Knot.ChainTwo.curve 1) := by
    refine ⟨0, ?_⟩
    rw [Knot.ChainTwo.curve_one, Knot.euclidean_four_ext_iff]
    simp
  obtain ⟨s, hs⟩ := hiff.2 hmem
  rw [Knot.ChainTwo.curve_one, Knot.euclidean_four_ext_iff] at hs
  simp only [Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one, Knot.torusPoint.apply_two,
    Knot.torusPoint.apply_three] at hs
  obtain ⟨hcs, -, hc2, -⟩ := hs
  have hc' : cos s = 1 := by
    have : (4 / 5 : ℝ) * cos s = 4 / 5 := hcs
    linarith
  have hc2' : cos (2 * s) = 0 := by
    have : (3 / 5 : ℝ) * cos (2 * s) = 0 := hc2
    linarith
  rw [cos_two_mul, hc'] at hc2'
  norm_num at hc2'

end ChainTwo

end SpanningDisk

open Metric Real

namespace HyperbolicChainLinkFallback

/-- The fallback row of `RectangleGluing.torusPt`: the value Lean gives at `k = 0`. -/
noncomputable def torusPtFallback (_k : ℕ) (_x y : ℝ) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨1, by simp⟩, Circle.exp (Real.pi * y))

/-- Off the guard (`k = 0`) `torusPt` is the fallback value. -/
theorem torusPt_zero_eq_fallback (x y : ℝ) :
    RectangleGluing.torusPt 0 x y = torusPtFallback 0 x y := by
  simp [RectangleGluing.torusPt, torusPtFallback]

/-- On the guard (`k = 3`) the grid point `(3/2, 0)` is `(-1, 1)`, not the fallback `(1, 1)`. -/
theorem torusPt_three_ne_fallback :
    RectangleGluing.torusPt 3 (3 / 2) 0 ≠ torusPtFallback 3 (3 / 2) 0 := by
  intro h
  have h1 := congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ)) h
  simp only [RectangleGluing.torusPt, torusPtFallback, Circle.coe_exp] at h1
  have : (2 * π * (3 / 2 + 0) / (3 : ℕ) : ℝ) = π := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I] at h1
  norm_num at h1

end HyperbolicChainLinkFallback

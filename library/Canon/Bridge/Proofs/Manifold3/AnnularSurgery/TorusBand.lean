/-
Bands in a boundary torus along the powers of a loop and off an essential circle.
-/
import Canon.Bridge.Proofs.AnnulusLemma.DualSurface
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.TorusGenerators
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve

/-!
# Bands in a torus of the boundary

In a torus that is open in the boundary, a loop of infinite order in the space is a power of the
core of a band through its base point, with a side path round the torus; the core and the class of
the side path generate the image of the group of the torus. The complement of an essential circle
of the torus is the range of one band.

Route: a monomial automorphism of the torus carries a coordinate circle to the slope of the loop;
an essential circle is ambient isotopic to such a circle.

## Main results

* `Canon.exists_torusBand_of_loop`
* `Canon.exists_torusBand_compl_curve`
-/

noncomputable section

open Set Function Topology unitInterval
open scoped Real
open AnnulusLemma (bandArc coreClass)
open Path.Homotopic.Quotient (mk)

namespace Canon

private abbrev Torus₂ := Circle × Circle

/-- The monomial automorphism of the torus of determinant one. -/
private def slopeAut (p q r s : ℤ) (h : p * s - q * r = 1) : Torus₂ ≃ₜ Torus₂ where
  toFun x := (x.1 ^ p * x.2 ^ r, x.1 ^ q * x.2 ^ s)
  invFun x := (x.1 ^ s * x.2 ^ (-r), x.1 ^ (-q) * x.2 ^ p)
  left_inv x := by
    have e1 : p * s + q * -r = 1 := by linarith
    have e2 : r * s + s * -r = 0 := by ring
    have e3 : p * -q + q * p = 0 := by ring
    have e4 : r * -q + s * p = 1 := by linarith
    refine Prod.ext ?_ ?_
    · simp only [mul_zpow, ← zpow_mul]
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, e1, e2, zpow_one, zpow_zero, mul_one]
    · simp only [mul_zpow, ← zpow_mul]
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, e3, e4, zpow_one, zpow_zero, one_mul]
  right_inv x := by
    have e1 : s * p + -q * r = 1 := by linarith
    have e2 : -r * p + p * r = 0 := by ring
    have e3 : s * q + -q * s = 0 := by ring
    have e4 : -r * q + p * s = 1 := by linarith
    refine Prod.ext ?_ ?_
    · simp only [mul_zpow, ← zpow_mul]
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, e1, e2, zpow_one, zpow_zero, mul_one]
    · simp only [mul_zpow, ← zpow_mul]
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, e3, e4, zpow_one, zpow_zero, one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The line as the circle less `-1`. -/
private def lineAngle : ℝ ≃ₜ {z : Circle // z ≠ -1} where
  toFun h := ⟨Circle.exp (2 * Real.arctan h), fun he => by
    have h1 := Real.neg_pi_div_two_lt_arctan h
    have h2 := Real.arctan_lt_pi_div_two h
    have : Complex.arg (Circle.exp (2 * Real.arctan h) : ℂ) =
        Complex.arg ((-1 : Circle) : ℂ) := by rw [he]
    rw [Circle.arg_exp (by linarith) (by linarith)] at this
    rw [show ((-1 : Circle) : ℂ) = -1 from rfl, Complex.arg_neg_one] at this
    linarith⟩
  invFun z := Real.tan (Complex.arg (z.1 : ℂ) / 2)
  left_inv h := by
    simp only
    rw [Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan h])
      (by linarith [Real.arctan_lt_pi_div_two h]),
      show 2 * Real.arctan h / 2 = Real.arctan h by ring,
      Real.tan_arctan]
  right_inv z := by
    have hne : Complex.arg (z.1 : ℂ) ≠ π := fun he => z.2 (by
      rw [← Circle.exp_arg z.1, he]
      exact Subtype.ext (by simp [Complex.exp_pi_mul_I]))
    refine Subtype.ext ?_
    simp only
    rw [Real.arctan_tan (by linarith [Complex.neg_pi_lt_arg (z.1 : ℂ), Real.pi_pos])
      (by linarith [lt_of_le_of_ne (Complex.arg_le_pi (z.1 : ℂ)) hne]),
      show 2 * (Complex.arg (z.1 : ℂ) / 2) = Complex.arg (z.1 : ℂ) by ring, Circle.exp_arg]
  continuous_toFun := (Circle.exp.continuous.comp (by fun_prop)).subtype_mk _
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hne : Complex.arg (z.1 : ℂ) ≠ π := fun he => z.2 (by
      rw [← Circle.exp_arg z.1, he]
      exact Subtype.ext (by simp [Complex.exp_pi_mul_I]))
    have hs : (z.1 : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff_arg.2 ⟨hne, Circle.coe_ne_zero z.1⟩
    refine ContinuousAt.comp (g := Real.tan) ?_ (ContinuousAt.div_const ?_ 2)
    · refine Real.continuousOn_tan_Ioo.continuousAt (Ioo_mem_nhds ?_ ?_)
      · linarith [Complex.neg_pi_lt_arg (z.1 : ℂ), Real.pi_pos]
      · linarith [lt_of_le_of_ne (Complex.arg_le_pi (z.1 : ℂ)) hne]
    · exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hs)
        (by fun_prop : ContinuousAt (fun w : {w : Circle // w ≠ -1} => (w.1 : ℂ)) z)

/-- The band of a homeomorphism of the torus: it misses the image of one coordinate circle. -/
private def torusBand (Φ : Torus₂ ≃ₜ Torus₂) : C(Circle × ℝ, Torus₂) :=
  ⟨fun x => Φ (x.1, (lineAngle x.2).1), by fun_prop⟩

private theorem isEmbedding_torusBand (Φ : Torus₂ ≃ₜ Torus₂) : IsEmbedding (torusBand Φ) :=
  Φ.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp lineAngle.isEmbedding))

private theorem range_torusBand (Φ : Torus₂ ≃ₜ Torus₂) :
    range (torusBand Φ) = Φ '' {x | x.2 ≠ -1} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (lineAngle x.2).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, lineAngle.symm ⟨x.2, hx⟩), by simp [torusBand]⟩

private theorem isOpen_range_torusBand (Φ : Torus₂ ≃ₜ Torus₂) : IsOpen (range (torusBand Φ)) := by
  rw [range_torusBand]
  exact Φ.isOpenMap _ (isOpen_ne.preimage continuous_snd)

private theorem exp_int_mul (n : ℤ) (x : ℝ) : Circle.exp (n * x) = Circle.exp x ^ n :=
  Subtype.ext (by simp [← Complex.exp_int_mul, mul_assoc, mul_comm])

/-- A loop of the torus whose lift moves along a line of rational slope. -/
private theorem torusEquiv_of_lift {w : Torus₂} (γ : Path w w) (z₀ : Torus₂) (Γ : C(I, ℝ))
    (a c : ℤ) (k : ℤ) (hΓ : ∀ t, γ t = z₀ * (Circle.exp (Γ t) ^ a, Circle.exp (Γ t) ^ c))
    (hk : Γ 1 = Γ 0 + k * (2 * π)) :
    FundamentalGroup.torusEquiv w.1 w.2 (FundamentalGroup.fromPath (mk γ)) =
      (Multiplicative.ofAdd (a * k), Multiplicative.ofAdd (c * k)) := by
  refine (FundamentalGroup.torusEquiv_apply_eq_iff γ
    ⟨fun t => Complex.arg (z₀.1 : ℂ) + a * Γ t, by fun_prop⟩
    ⟨fun t => Complex.arg (z₀.2 : ℂ) + c * Γ t, by fun_prop⟩ (fun t => ?_) (fun t => ?_) _ _).2 ?_
  · show Circle.exp (Complex.arg (z₀.1 : ℂ) + a * Γ t) = _
    rw [Circle.exp_add, Circle.exp_arg, exp_int_mul, hΓ t]
    rfl
  · show Circle.exp (Complex.arg (z₀.2 : ℂ) + c * Γ t) = _
    rw [Circle.exp_add, Circle.exp_arg, exp_int_mul, hΓ t]
    rfl
  · simp only [ContinuousMap.coe_mk, hk, Int.cast_mul]
    exact ⟨by ring, by ring⟩

/-- The class of the core of the band of a translated monomial automorphism. -/
private theorem torusEquiv_core (z₀ : Torus₂) {p q r s : ℤ} (h : p * s - q * r = 1) :
    let η := torusBand ((slopeAut p q r s h).trans (Homeomorph.mulLeft z₀))
    FundamentalGroup.torusEquiv (η (1, 0)).1 (η (1, 0)).2 (coreClass η) =
      (Multiplicative.ofAdd p, Multiplicative.ofAdd q) := by
  intro η
  have := torusEquiv_of_lift (circlePath.map (η.comp
    ((ContinuousMap.id Circle).prodMk (.const Circle 0))).continuous) z₀
    ⟨fun t => 2 * π * (t : ℝ), by fun_prop⟩ p q 1
    (fun t => by
      show z₀ * (Circle.exp (2 * π * t) ^ p * (lineAngle 0).1 ^ r,
        Circle.exp (2 * π * t) ^ q * (lineAngle 0).1 ^ s) = _
      simp [lineAngle]) (by simp)
  rw [mul_one, mul_one] at this
  exact this

/-- The torus has no element of finite order. -/
private theorem eq_one_of_isOfFinOrder {z w : Circle} {g : FundamentalGroup Torus₂ (z, w)}
    (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  refine (FundamentalGroup.torusEquiv z w).injective ?_
  have h := congrArg (FundamentalGroup.torusEquiv z w) hgn
  rw [map_pow, map_one] at h
  have h1 := congrArg (fun v => Multiplicative.toAdd v.1) h
  have h2 := congrArg (fun v => Multiplicative.toAdd v.2) h
  simp only [Prod.pow_fst, Prod.pow_snd, toAdd_pow, Prod.fst_one, Prod.snd_one, toAdd_one,
    smul_eq_zero] at h1 h2
  rw [map_one]
  refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
  · exact h1.resolve_left hn.ne'
  · exact h2.resolve_left hn.ne'

/-- The arc round the torus between the two sides of the band, and the class of the loop that it
closes up with the arcs of the band. -/
private theorem exists_sidePath (z₀ : Torus₂) {p q r s : ℤ} (h : p * s - q * r = 1) :
    let η := torusBand ((slopeAut p q r s h).trans (Homeomorph.mulLeft z₀))
    ∃ π' : Path (η (1, -1)) (η (1, 1)), (∀ u, π' u ∉ η '' {z | |z.2| < 1}) ∧
      FundamentalGroup.torusEquiv (η (1, 0)).1 (η (1, 0)).2 (FundamentalGroup.fromPath
        (mk (((bandArc η (-1)).trans π').trans (bandArc η 1).symm))) =
        (Multiplicative.ofAdd (r * -1), Multiplicative.ofAdd (s * -1)) := by
  intro η
  set Φ := (slopeAut p q r s h).trans (Homeomorph.mulLeft z₀)
  let πT : Path (η (1, -1)) (η (1, 1)) :=
    { toFun := fun u => Φ (1, Circle.exp (-(π / 2) - π * u))
      source' := by
        show Φ (1, _) = Φ (1, (lineAngle (-1)).1)
        congr 2
        simp [lineAngle, Real.arctan_neg, Real.arctan_one]
        ring_nf
      target' := by
        show Φ (1, _) = Φ (1, (lineAngle 1).1)
        congr 2
        simp only [lineAngle, Real.arctan_one, Icc.coe_one, Homeomorph.homeomorph_mk_coe,
          Equiv.coe_fn_mk]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩ }
  let γb : Path (η (1, 0)) (η (1, 0)) :=
    ((bandArc η (-1)).trans πT).trans (bandArc η 1).symm
  let l₁ : Path (0 : ℝ) (-(π / 2)) :=
    { toFun := fun u => 2 * Real.arctan ((u : ℝ) * -1)
      source' := by simp
      target' := by simp [Real.arctan_neg, Real.arctan_one]; ring }
  let l₂ : Path (-(π / 2)) (-(3 * π / 2)) :=
    { toFun := fun u => -(π / 2) - π * u
      source' := by simp
      target' := by simp; ring }
  let l₃ : Path (-(2 * π)) (-(3 * π / 2)) :=
    { toFun := fun u => -(2 * π) + 2 * Real.arctan ((u : ℝ) * 1)
      source' := by simp
      target' := by simp [Real.arctan_one]; ring }
  let Γ := (l₁.trans l₂).trans l₃.symm
  have hlift : ∀ t, γb t = z₀ * (Circle.exp (Γ t) ^ r, Circle.exp (Γ t) ^ s) := by
    have hΦ : ∀ w : Circle, Φ (1, w) = z₀ * (w ^ r, w ^ s) := fun w => by
      simp [Φ, slopeAut]
    intro t
    have h1 : ∀ u, bandArc η (-1) u = Φ (1, Circle.exp (l₁ u)) := fun u => rfl
    have h2 : ∀ u, πT u = Φ (1, Circle.exp (l₂ u)) := fun u => rfl
    have h3 : ∀ u, bandArc η 1 u = Φ (1, Circle.exp (l₃ u)) := fun u => by
      show Φ (1, Circle.exp (2 * Real.arctan ((u : ℝ) * 1))) = _
      congr 2
      exact Circle.exp_eq_exp.2 ⟨1, by
        show 2 * Real.arctan ((u : ℝ) * 1) =
          -(2 * π) + 2 * Real.arctan ((u : ℝ) * 1) + ((1 : ℤ) : ℝ) * (2 * π)
        push_cast; ring⟩
    rw [← hΦ]
    simp only [γb, Γ, Path.trans_apply, Path.symm_apply, comp_apply]
    split_ifs
    · exact h1 _
    · exact h2 _
    · exact h3 _
  refine ⟨πT, ?_, torusEquiv_of_lift γb z₀ Γ.toContinuousMap r s (-1) hlift (by simp)⟩
  rintro u ⟨⟨z, h⟩, hh, hz⟩
  have hh' : |h| < 1 := hh
  have h1 := congrArg Prod.snd (Φ.injective hz)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * Real.arctan h) =
    Circle.exp (-(π / 2) - π * u) from h1)
  have hlo : -(π / 4) < Real.arctan h := by
    have := Real.arctan_strictMono (neg_lt_of_abs_lt hh')
    rwa [Real.arctan_neg, Real.arctan_one] at this
  have hhi : Real.arctan h < π / 4 := by
    have := Real.arctan_strictMono (lt_of_abs_lt hh')
    rwa [Real.arctan_one] at this
  have hu0 := mul_nonneg Real.pi_pos.le u.2.1
  have hu1 := mul_le_mul_of_nonneg_left u.2.2 Real.pi_pos.le
  have hm0 : (0 : ℝ) < m := by
    by_contra hc
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (neg_nonneg.2 (not_lt.1 hc))]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m from by exact_mod_cast hm0)
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.2 hm1)]

variable {X : Type} [TopologicalSpace X] {T : Set X}

/-- The torus as a map to the space. -/
private def torusMap (e : Torus₂ ≃ₜ T) : C(Torus₂, X) := ⟨fun x => (e x : X), by fun_prop⟩

private theorem isEmbedding_torusMap (e : Torus₂ ≃ₜ T) : IsEmbedding (torusMap e) :=
  IsEmbedding.subtypeVal.comp e.isEmbedding

private theorem isOpen_preimage_image (e : Torus₂ ≃ₜ T) {B : Set X}
    (hT : IsOpen (Subtype.val ⁻¹' T : Set B)) {V : Set Torus₂} (hV : IsOpen V) :
    IsOpen (Subtype.val ⁻¹' (torusMap e '' V) : Set B) := by
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (e.isOpenMap V hV)
  have : (torusMap e '' V) = O ∩ T := by
    rw [show torusMap e '' V = Subtype.val '' (e '' V) from image_comp Subtype.val e V, ← hOV,
      Subtype.image_preimage_coe, inter_comm]
  rw [this, preimage_inter]
  exact (hO.preimage continuous_subtype_val).inter hT

/-- **A loop in a boundary torus is a power of the core of a band**, with a side path off the
band; the core and the class of the side path generate the image of the torus. -/
theorem exists_torusBand_of_loop (e : Circle × Circle ≃ₜ T) (hTB : T ⊆ manifoldBoundary 3 X)
    (hTo : IsOpen (Subtype.val ⁻¹' T : Set (manifoldBoundary 3 X))) {x : X} (α : Path x x)
    (hα : ∀ u, α u ∈ T) (hord : ¬ IsOfFinOrder (FundamentalGroup.fromPath (mk α))) :
    ∃ (η₀ : C(Circle × ℝ, X)) (h₀ : η₀ (1, 0) = x) (hmem : η₀ (1, 0) ∈ T)
      (π' : Path (η₀ (1, -1)) (η₀ (1, 1))) (b : FundamentalGroup X (η₀ (1, 0))) (n : ℤ),
      IsEmbedding η₀ ∧ range η₀ ⊆ T ∧
      IsOpen (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 X)) ∧
      range η₀ ⊆ manifoldBoundary 3 X ∧
      (∀ u, π' u ∈ T \ η₀ '' {z | |z.2| < 1}) ∧ n ≠ 0 ∧
      FundamentalGroup.fromPath (mk (α.cast h₀ h₀)) = coreClass η₀ ^ n ∧
      ¬ IsOfFinOrder (coreClass η₀) ∧
      b = FundamentalGroup.fromPath (((mk (bandArc η₀ (-1))).trans (mk π')).trans
        (mk (bandArc η₀ 1)).symm) ∧
      (let A := (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X))
          ⟨η₀ (1, 0), hmem⟩).range
      coreClass η₀ ∈ A ∧ b ∈ A ∧ (∀ g ∈ A, ∀ g' ∈ A, g * g' = g' * g) ∧
        ∀ g ∈ A, ∃ i j : ℤ, g = coreClass η₀ ^ i * b ^ j) := by
  have hxT : x ∈ T := α.source ▸ hα 0
  set z₀ : Torus₂ := e.symm ⟨x, hxT⟩
  set J := torusMap e
  have hJz : J z₀ = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxT⟩)
  -- the loop in the torus and its slope
  let αz : Path z₀ z₀ :=
    { toFun := fun t => e.symm ⟨α t, hα t⟩
      source' := congrArg e.symm (Subtype.ext α.source)
      target' := congrArg e.symm (Subtype.ext α.target) }
  set P := Multiplicative.toAdd
    (FundamentalGroup.torusEquiv z₀.1 z₀.2 (FundamentalGroup.fromPath (mk αz))).1
  set Q := Multiplicative.toAdd
    (FundamentalGroup.torusEquiv z₀.1 z₀.2 (FundamentalGroup.fromPath (mk αz))).2
  set d : ℤ := (Int.gcd P Q : ℤ)
  have hd : d ≠ 0 := by
    intro h0
    obtain ⟨hP, hQ⟩ := Int.gcd_eq_zero_iff.1 (Int.natCast_eq_zero.1 h0)
    have h1 : FundamentalGroup.fromPath (mk αz) = 1 :=
      (FundamentalGroup.torusEquiv z₀.1 z₀.2).injective (by
        rw [map_one]
        exact Prod.ext (Multiplicative.toAdd.injective hP) (Multiplicative.toAdd.injective hQ))
    refine hord ?_
    have h2 := Quotient.exact h1
    have h3 : (α : Path x x).Homotopic (Path.refl x) := by
      have h4 := (h2.map J).pathCast hJz.symm hJz.symm
      convert h4 using 1
      · exact Path.ext (funext fun t =>
          (congrArg Subtype.val (e.apply_symm_apply ⟨α t, hα t⟩)).symm)
      · exact Path.ext (funext fun t => hJz.symm)
    rw [show FundamentalGroup.fromPath (mk α) = 1 from Quotient.sound h3]
    exact IsOfFinOrder.one
  obtain ⟨p, hp⟩ : d ∣ P := Int.gcd_dvd_left P Q
  obtain ⟨q, hq⟩ : d ∣ Q := Int.gcd_dvd_right P Q
  obtain ⟨s, r, hpq⟩ : ∃ s r, p * s - q * r = 1 := by
    refine ⟨Int.gcdA P Q, -Int.gcdB P Q, mul_left_cancel₀ hd ?_⟩
    have := Int.gcd_eq_gcd_ab P Q
    linear_combination -this - Int.gcdA P Q * hp - Int.gcdB P Q * hq
  set Φ := (slopeAut p q r s hpq).trans (Homeomorph.mulLeft z₀)
  set η := torusBand Φ
  have hw : η (1, 0) = z₀ := by
    simp [η, Φ, torusBand, slopeAut, lineAngle]
  obtain ⟨πT, hπT, hb⟩ := exists_sidePath z₀ hpq
  set γb := ((bandArc η (-1)).trans πT).trans (bandArc η 1).symm
  have hc := torusEquiv_core z₀ hpq
  -- the loop read at the base point of the band
  set E := FundamentalGroup.torusEquiv (η (1, 0)).1 (η (1, 0)).2
  have hαc : FundamentalGroup.fromPath (mk (αz.cast hw hw)) = coreClass η ^ d := by
    have key : ∀ (v : Torus₂) (hv : v = z₀),
        FundamentalGroup.torusEquiv v.1 v.2 (FundamentalGroup.fromPath (mk (αz.cast hv hv))) =
          FundamentalGroup.torusEquiv z₀.1 z₀.2 (FundamentalGroup.fromPath (mk αz)) := by
      rintro v rfl
      rfl
    refine E.injective ?_
    rw [key _ hw, map_zpow, hc]
    refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
    · simpa using hp
    · simpa using hq
  -- to the space
  let η₀ : C(Circle × ℝ, X) := J.comp η
  let M := FundamentalGroup.map J (η (1, 0))
  have hcore : coreClass η₀ = M (coreClass η) := rfl
  have h₀ : η₀ (1, 0) = x := (congrArg J hw).trans hJz
  have hmem : η₀ (1, 0) ∈ T := (e _).2
  have hrange : range η₀ = J '' range η := range_comp J η
  have hn : FundamentalGroup.fromPath (mk (α.cast h₀ h₀)) = coreClass η₀ ^ d := by
    rw [hcore, ← map_zpow, ← hαc]
    show _ = FundamentalGroup.fromPath (mk ((αz.cast hw hw).map J.continuous))
    congr 2
    exact Path.ext (funext fun t => (congrArg Subtype.val (e.apply_symm_apply ⟨α t, hα t⟩)).symm)
  have hbmem : FundamentalGroup.fromPath (((mk (bandArc η₀ (-1))).trans
      (mk (πT.map J.continuous))).trans (mk (bandArc η₀ 1)).symm) =
      M (FundamentalGroup.fromPath (mk γb)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    show _ = FundamentalGroup.fromPath (mk (γb.map J.continuous))
    simp only [γb, Path.map_trans]
    rfl
  -- every class of the torus
  have hgenT : ∀ g : FundamentalGroup Torus₂ (η (1, 0)), ∃ i j : ℤ,
      g = coreClass η ^ i * FundamentalGroup.fromPath (mk γb) ^ j := fun g => by
    obtain ⟨A, B, hAB⟩ : ∃ A B : ℤ, E g = (Multiplicative.ofAdd A, Multiplicative.ofAdd B) :=
      ⟨_, _, rfl⟩
    refine ⟨A * s - B * r, A * q - B * p, E.injective ?_⟩
    rw [map_mul, map_zpow, map_zpow, hc, hb, hAB]
    refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
    · simp
      linear_combination -A * hpq
    · simp
      linear_combination -B * hpq
  have hA : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X))
      ⟨η₀ (1, 0), hmem⟩).range = M.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨g, rfl⟩
      induction g using Quotient.inductionOn with
      | _ γ =>
        refine ⟨FundamentalGroup.fromPath (mk
          { toFun := fun t => e.symm (γ t)
            source' := by rw [γ.source]; exact e.symm_apply_apply (η (1, 0))
            target' := by rw [γ.target]; exact e.symm_apply_apply (η (1, 0)) }), ?_⟩
        exact congrArg (fun δ => FundamentalGroup.fromPath (mk δ))
          (Path.ext (funext fun t => congrArg Subtype.val (e.apply_symm_apply (γ t))))
    · rintro _ ⟨g, rfl⟩
      induction g using Quotient.inductionOn with
      | _ γ => exact ⟨FundamentalGroup.fromPath (mk (γ.map e.continuous)), rfl⟩
  refine ⟨η₀, h₀, hmem, πT.map J.continuous, _, d, (isEmbedding_torusMap e).comp
    (isEmbedding_torusBand Φ), range_subset_iff.2 fun z => (e _).2, ?_,
    range_subset_iff.2 fun z => hTB (e _).2, fun u => ⟨(e _).2, ?_⟩, hd, hn, ?_, rfl, ?_⟩
  · rw [hrange]
    exact isOpen_preimage_image e hTo (isOpen_range_torusBand Φ)
  · rintro ⟨v, hv, hz⟩
    exact hπT u ⟨v, hv, (isEmbedding_torusMap e).injective hz⟩
  · refine fun hfin => hord ?_
    obtain ⟨m, hm, hmc⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have h4 : FundamentalGroup.fromPath (mk (α.cast h₀ h₀)) ^ m = 1 := by
      rw [hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast (coreClass η₀), hmc,
        one_zpow]
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩
    have hcast : ∀ (y : X) (h : y = x), FundamentalGroup.fromPath (mk (α.cast h h)) ^ m = 1 →
        FundamentalGroup.fromPath (mk α) ^ m = 1 := by
      rintro y rfl h5
      exact h5
    exact hcast _ h₀ h4
  · rw [hA, hbmem, hcore]
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
      rw [← map_mul, ← map_mul]
      exact congrArg M (E.injective (by rw [map_mul, map_mul, mul_comm]))
    · rintro _ ⟨g, rfl⟩
      obtain ⟨i, j, rfl⟩ := hgenT g
      exact ⟨i, j, by rw [map_mul, map_zpow, map_zpow]⟩

private theorem curveClass_eq_one_iff {Y : Type} [TopologicalSpace Y] (γ : C(Circle, Y)) :
    curveClass γ = 1 ↔ γ.Nullhomotopic :=
  (show curveClass γ = 1 ↔ (FundamentalGroup.circleLoop γ).Homotopic (Path.refl (γ 1)) from
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩).trans
    (FundamentalGroup.circleLoop_homotopic_refl_iff γ)

/-- **Off an essential circle a boundary torus is one band**, with core of infinite order when
the torus is π₁-injective. -/
theorem exists_torusBand_compl_curve (e : Circle × Circle ≃ₜ T) (hTB : T ⊆ manifoldBoundary 3 X)
    (hTo : IsOpen (Subtype.val ⁻¹' T : Set (manifoldBoundary 3 X)))
    (hinj : ∀ z : T, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)) z))
    (γ : C(Circle, X)) (hγ : IsEmbedding γ) (hγT : range γ ⊆ T) (hess : curveClass γ ≠ 1) :
    ∃ η₀ : C(Circle × ℝ, X), IsEmbedding η₀ ∧ range η₀ ⊆ manifoldBoundary 3 X ∧
      IsOpen (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 X)) ∧
      range η₀ = T \ range γ ∧ ¬ IsOfFinOrder (coreClass η₀) := by
  set J := torusMap e
  let γT : C(Circle, Torus₂) :=
    ⟨fun u => e.symm ⟨γ u, hγT (mem_range_self u)⟩, by fun_prop⟩
  have hJγ : J.comp γT = γ := ContinuousMap.ext fun u =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hγTe : IsEmbedding γT := IsEmbedding.of_comp γT.continuous J.continuous
    (show IsEmbedding (J ∘ γT) by rw [← ContinuousMap.coe_comp, hJγ]; exact hγ)
  have hnull : ¬ γT.Nullhomotopic := fun hn => hess ((curveClass_eq_one_iff γ).2 (by
    rw [← hJγ]
    exact hn.comp_right J))
  obtain ⟨q, p, hpq', H, -, himg⟩ :=
    exists_areAmbientIsotopic_torusCurve ⟨γT, hγTe, rfl, hnull⟩
  have hpq := hpq'.symm
  obtain ⟨a, c, hac⟩ := hpq
  have hdet : p * a - q * (-c) = 1 := by linarith
  set S := slopeAut p q (-c) a hdet
  set z₁ := S (1, -1)
  set Φ' := S.trans (Homeomorph.mulLeft z₁)
  set Φ := Φ'.trans H.symm
  have hflip : ∀ z, Φ' (z, -1) = (z ^ p, z ^ q) := fun z => by
    show S (1, -1) * S (z, -1) = _
    have h1 : ((-1 : Circle) * -1) = 1 := Subtype.ext (by simp)
    simp only [S, slopeAut, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, one_zpow, one_mul,
      Prod.mk_mul_mk]
    refine Prod.ext ?_ ?_ <;>
    · dsimp only
      rw [mul_left_comm, ← mul_zpow, h1, one_zpow, mul_one]
  have hmiss : Φ '' {x | x.2 = -1} = range γT := by
    have h1 : Φ' '' {x | x.2 = -1} = H '' range γT := by
      rw [himg]
      ext y
      constructor
      · rintro ⟨⟨z, w⟩, rfl : w = -1, rfl⟩
        exact ⟨z, (hflip z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, -1), rfl, hflip z⟩
    rw [show (Φ : Torus₂ → Torus₂) = H.symm ∘ Φ' from rfl, image_comp, h1, ← image_comp,
      H.symm_comp_self, image_id]
  have hrange : range (torusBand Φ) = (range γT)ᶜ := by
    rw [range_torusBand, ← hmiss, ← Φ.image_compl]
    rfl
  refine ⟨J.comp (torusBand Φ), (isEmbedding_torusMap e).comp (isEmbedding_torusBand Φ),
    range_subset_iff.2 fun z => hTB (e _).2, ?_, ?_, fun hfin => ?_⟩
  · rw [show range (J.comp (torusBand Φ)) = J '' range (torusBand Φ) from
      range_comp J (torusBand Φ)]
    exact isOpen_preimage_image e hTo (isOpen_range_torusBand Φ)
  · rw [show range (J.comp (torusBand Φ)) = J '' range (torusBand Φ) from
      range_comp J (torusBand Φ), hrange,
      image_compl_eq_range_sdiff_image (isEmbedding_torusMap e).injective, ← range_comp,
      ← ContinuousMap.coe_comp, hJγ]
    congr 1
    exact (range_comp Subtype.val e).trans (by rw [e.surjective.range_eq, image_univ,
      Subtype.range_coe])
  · -- the core is essential
    set c₀ : C(Circle, Circle × ℝ) := (ContinuousMap.id Circle).prodMk (.const Circle 0)
    set w := torusBand Φ (1, 0)
    have hinjJ : Injective (FundamentalGroup.map J w) := by
      refine (injective_iff_map_eq_one _).2 fun g hg => ?_
      induction g using Quotient.inductionOn with
      | _ δ =>
        have h1 : FundamentalGroup.fromPath (mk (δ.map e.continuous)) = 1 :=
          hinj (e w) (hg.trans (map_one _).symm)
        refine Quotient.sound ?_
        have h2 := ((Quotient.exact h1).map (e.symm : C(T, Torus₂))).pathCast
          (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm
        have e1 : ((δ.map e.continuous).map e.symm.continuous).cast
            (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm = δ :=
          Path.ext (funext fun t => e.symm_apply_apply (δ t))
        have e2 : ((Path.refl (e w)).map e.symm.continuous).cast
            (e.symm_apply_apply w).symm (e.symm_apply_apply w).symm = Path.refl w :=
          Path.ext (funext fun t => e.symm_apply_apply w)
        rw [← e1, ← e2]
        exact h2
    have hfinT : IsOfFinOrder (coreClass (torusBand Φ)) := by
      refine (isOfFinOrder_iff_pow_eq_one.2 ?_)
      obtain ⟨m, hm, hmc⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      refine ⟨m, hm, hinjJ ?_⟩
      rw [map_pow, map_one]
      exact hmc
    have hnull : ((torusBand Φ).comp c₀).Nullhomotopic :=
      (curveClass_eq_one_iff _).1 (eq_one_of_isOfFinOrder hfinT)
    have hnull' : ((torusBand Φ').comp c₀).Nullhomotopic := by
      have h1 := hnull.comp_right (H : C(Torus₂, Torus₂))
      convert h1 using 1
      exact ContinuousMap.ext fun u => (H.apply_symm_apply _).symm
    have h2 := torusEquiv_core z₁ hdet
    simp only at h2
    rw [show coreClass (torusBand Φ') = 1 from (curveClass_eq_one_iff _).2 hnull', map_one] at h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    have hp : p = 0 := (congrArg Multiplicative.toAdd h3).symm
    have hq : q = 0 := (congrArg Multiplicative.toAdd h4).symm
    subst hp hq
    simp at hac

end Canon

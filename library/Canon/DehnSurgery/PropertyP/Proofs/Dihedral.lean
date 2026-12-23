/-
Representations in SU(2) of surgeries on a knot whose group maps to a dihedral group.
-/
import Canon.DehnSurgery.PropertyP.Proofs.LinkingHom
import Canon.DehnSurgery.PropertyP.Proofs.Pillowcase
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Binary dihedral representations of small surgeries

A homomorphism with non-commutative image from the group of a knot to the dihedral group of order
`2 m`, `m` odd, lifts to `SU(2)`: rotations go to the diagonal torus and the meridian to an
element of order four that inverts the torus.  The lift kills the preferred longitude, so it
descends to every surgery of slope `p / q` with `p` a multiple of `4`, the slope `0` among them.
This is the part of the theorem of Kronheimer and Mrowka on slopes of absolute value at most `2`
that the pillowcase criterion does not reach, for the knots that have such a homomorphism.

## Main results

* `GaugeAnalysis.exists_su2_noncommutative_of_dihedral`: the lift, for an abstract group.
* `GaugeAnalysis.exists_su2_nonabelian_of_dihedral`: the surgeries of slope `p / q` with `4 ∣ p`.
-/

open scoped Manifold ContDiff
open Metric Gauge
open Matrix (specialUnitaryGroup)

noncomputable section

namespace GaugeAnalysis

/-- Conjugation by a power of an element that inverts the image of `ZMod m` multiplies the
argument by the sign of that power. -/
theorem zpow_mul_map_mul_zpow_inv {D : Type*} [Group D] {m : ℕ} (s : D) (R : ZMod m → D)
    (hs : ∀ x, s * R x * s⁻¹ = R (-x)) (n : ℤ) (x : ZMod m) :
    s ^ n * R x * (s ^ n)⁻¹ = R (((Int.negOnePow n : ℤˣ) : ℤ) * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, mul_inv_rev, show s ^ (n : ℤ) * s * R x * (s⁻¹ * (s ^ (n : ℤ))⁻¹) =
      s ^ (n : ℤ) * (s * R x * s⁻¹) * (s ^ (n : ℤ))⁻¹ by group, hs, ih, Int.negOnePow_succ]
    push_cast
    ring_nf
  | pred n ih =>
    have hs' : s⁻¹ * R x * s = R (-x) := by
      have h := hs (-x)
      rw [neg_neg] at h
      rw [← h]
      group
    rw [zpow_sub_one, mul_inv_rev, inv_inv,
      show s ^ (-(n : ℤ)) * s⁻¹ * R x * (s * (s ^ (-(n : ℤ)))⁻¹) =
        s ^ (-(n : ℤ)) * (s⁻¹ * R x * s) * (s ^ (-(n : ℤ)))⁻¹ by group, hs', ih,
      Int.negOnePow_sub, Int.negOnePow_one]
    push_cast
    ring_nf

/-- The element `!![0, -1; 1, 0]` of `SU(2)` inverts the diagonal torus and has order four. -/
theorem exists_inverts_torusSU2 :
    ∃ j : specialUnitaryGroup (Fin 2) ℂ,
      (∀ z : Circle, j * torusSU2 z * j⁻¹ = torusSU2 z⁻¹) ∧ j ^ 4 = 1 := by
  have hj : !![(0 : ℂ), -1; 1, 0] ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
      Matrix.star_eq_conjTranspose]
    refine ⟨?_, by simp [Matrix.det_fin_two]⟩
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨_, hj⟩, fun z => ?_, ?_⟩
  · rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_torusSU2, coe_torusSU2]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The binary dihedral lift.**  Let `μ` normally generate a group, let `n` send it to `1` in
`ℤ` and let `lam` commute with `μ` and lie in the kernel of `n`.  A homomorphism with
non-commutative image to a dihedral group of order `2 m`, `m` odd, gives a representation in
`SU(2)` with non-commutative image that sends `μ` to an element of order dividing four and `lam`
to `1`. -/
theorem exists_su2_noncommutative_of_dihedral {G : Type*} [Group G] {μ lam : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) (hcomm : Commute μ lam)
    (n : G →* Multiplicative ℤ) (hnμ : n μ = Multiplicative.ofAdd 1) (hnlam : n lam = 1)
    {m : ℕ} (hm : Odd m) (f : G →* DihedralGroup m) (hf : ∃ a b, f a * f b ≠ f b * f a) :
    ∃ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
      σ μ ^ 4 = 1 ∧ σ lam = 1 ∧ ∃ a b, σ a * σ b ≠ σ b * σ a := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  obtain ⟨j, hj, hj4⟩ := exists_inverts_torusSU2
  -- the rotation index and the sign of an element of the dihedral group
  let rot : DihedralGroup m → ZMod m := fun d => match d with
    | .r i => i
    | .sr i => -i
  let par : DihedralGroup m →* Multiplicative (ZMod 2) :=
    { toFun := fun d => match d with
        | .r _ => 1
        | .sr _ => Multiplicative.ofAdd 1
      map_one' := rfl
      map_mul' := by
        rintro (i | i) (k | k) <;> first
          | rfl
          | exact (show (1 : Multiplicative (ZMod 2)) = .ofAdd 1 * .ofAdd 1 by decide) }
  have hsr : ∀ i, par (DihedralGroup.sr i) ≠ 1 := fun i =>
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide
  let red : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
    (Int.castAddHom (ZMod 2)).toMultiplicative
  let s : DihedralGroup m := .sr 0
  have hsinv : ∀ x, s * DihedralGroup.r x * s⁻¹ = DihedralGroup.r (-x) := fun x => by
    simp [s]
  have hparμ : par (f μ) = Multiplicative.ofAdd 1 := by
    cases hd : f μ with
    | sr i => rfl
    | r i =>
      exfalso
      obtain ⟨a, b, hab⟩ := hf
      refine hab ?_
      have hle : Subgroup.normalClosure {μ} ≤ (par.comp f).ker := by
        refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
        rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, hd]
        rfl
      rw [hμ] at hle
      have ha := MonoidHom.mem_ker.1 (hle (Subgroup.mem_top a))
      have hb := MonoidHom.mem_ker.1 (hle (Subgroup.mem_top b))
      rw [MonoidHom.comp_apply] at ha hb
      cases hfa : f a with
      | sr i => rw [hfa] at ha; exact absurd ha (hsr i)
      | r i =>
        cases hfb : f b with
        | sr k => rw [hfb] at hb; exact absurd hb (hsr k)
        | r k => rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  have hpar : ∀ g, par (f g) = red (n g) := fun g => by
    have hle : Subgroup.normalClosure {μ} ≤ (par.comp f / red.comp n).ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (by
        show par (f μ) / red (n μ) = 1
        rw [hparμ, hnμ, div_eq_one]
        simp [red]))
    rw [hμ] at hle
    exact div_eq_one.1 (hle (Subgroup.mem_top g))
  let e : G → ℤ := fun g => Multiplicative.toAdd (n g)
  -- every value of `f` is a rotation times a power of `s`
  let c : G → ZMod m := fun g => rot (f g * (s ^ e g)⁻¹)
  have hc : ∀ g, f g = DihedralGroup.r (c g) * s ^ e g := fun g => by
    rw [← mul_inv_eq_iff_eq_mul]
    have h1 : par (f g * (s ^ e g)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_zpow, hpar, mul_inv_eq_one,
        show par s = Multiplicative.ofAdd 1 from rfl]
      refine Multiplicative.toAdd.injective ?_
      simp [red, e]
    cases hd : f g * (s ^ e g)⁻¹ with
    | r i => simp only [c, hd, rot]
    | sr i => rw [hd] at h1; exact absurd h1 (hsr i)
  let τ : ZMod m → specialUnitaryGroup (Fin 2) ℂ := fun x => torusSU2 (ZMod.toCircle x)
  have hτadd : ∀ x y, τ (x + y) = τ x * τ y := fun x y => by
    simp only [τ]
    rw [AddChar.map_add_eq_mul, map_mul]
  have hτinv : ∀ x, j * τ x * j⁻¹ = τ (-x) := fun x => by
    simp only [τ]
    rw [hj, AddChar.map_neg_eq_inv]
  have hτinj : Function.Injective τ := fun x y h => ZMod.injective_toCircle <| Subtype.ext <| by
    simpa [τ, coe_torusSU2] using congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have hcmul : ∀ g h, c (g * h) = c g + ((Int.negOnePow (e g) : ℤˣ) : ℤ) * c h := fun g h => by
    have := hc (g * h)
    rw [map_mul, hc g, hc h,
      show e (g * h) = e g + e h by simp [e], zpow_add,
      show DihedralGroup.r (c g) * s ^ e g * (DihedralGroup.r (c h) * s ^ e h) =
        DihedralGroup.r (c g) * (s ^ e g * DihedralGroup.r (c h) * (s ^ e g)⁻¹) *
          (s ^ e g * s ^ e h) by group,
      zpow_mul_map_mul_zpow_inv s DihedralGroup.r hsinv, DihedralGroup.r_mul_r,
      mul_right_cancel_iff] at this
    exact (DihedralGroup.r.inj this).symm
  let σ : G →* specialUnitaryGroup (Fin 2) ℂ := MonoidHom.mk' (fun g => τ (c g) * j ^ e g)
    fun g h => by
      show τ (c (g * h)) * j ^ e (g * h) = τ (c g) * j ^ e g * (τ (c h) * j ^ e h)
      rw [hcmul, hτadd, ← zpow_mul_map_mul_zpow_inv j τ hτinv,
        show e (g * h) = e g + e h by simp [e]]
      group
  refine ⟨σ, ?_, ?_, ?_⟩
  · have hτj : τ (c μ) * j * (τ (c μ) * j) = j * j := by
      rw [show τ (c μ) * j * (τ (c μ) * j) = τ (c μ) * (j * τ (c μ) * j⁻¹) * (j * j) by group,
        hτinv, ← hτadd, add_neg_cancel]
      simp [τ]
    show (τ (c μ) * j ^ e μ) ^ 4 = 1
    rw [show e μ = 1 by simp [e, hnμ], zpow_one,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_two (τ (c μ) * j), hτj, ← pow_two j,
      ← pow_mul]
    exact hj4
  · have heμ : e μ = 1 := by simp [e, hnμ]
    have helam : e lam = 0 := by simp [e, hnlam]
    have h := congrArg c hcomm.eq
    rw [hcmul, hcmul, heμ, helam, Int.negOnePow_one, Int.negOnePow_zero] at h
    push_cast at h
    have h2 : (2 : ZMod m) * c lam = 0 := by linear_combination -h
    have hu : IsUnit ((2 : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.2 hm)
    have h0 : c lam = 0 := (hu.mul_right_eq_zero).1 (by exact_mod_cast h2)
    show τ (c lam) * j ^ e lam = 1
    simp [τ, h0, helam]
  · obtain ⟨a, b, hab⟩ := hf
    refine ⟨a, b, fun h => hab ?_⟩
    have heab : e (a * b) = e (b * a) := by simp [e, add_comm]
    rw [← map_mul, ← map_mul] at h ⊢
    change τ (c (a * b)) * j ^ e (a * b) = τ (c (b * a)) * j ^ e (b * a) at h
    rw [heab, mul_right_cancel_iff] at h
    rw [hc (a * b), hc (b * a), hτinj h, heab]

/-- **Surgeries of slope `p / q` with `4 ∣ p`.**  If the group of a knot has a homomorphism with
non-commutative image to a dihedral group of order `2 m`, `m` odd, then every such surgery has
a representation in `SU(2)` with non-commutative image.  Neither the bound on the slope nor the
non-triviality of the knot is needed. -/
theorem exists_su2_nonabelian_of_dihedral
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {p q : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : DehnSurgery.IsKnotFilling T p q M) (hp : 4 ∣ p)
    {m : ℕ} (hm : Odd m) (f : FundamentalGroup K.complement (T.basePoint 0) →* DihedralGroup m)
    (hf : ∃ a b, f a * f b ≠ f b * f a) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  have := K.pathConnectedSpace_complement_knot
  obtain ⟨n, -, hker, hnμ⟩ := exists_linkingHom T
  have hnlam : n (T.parallelClass 0) = 1 := by
    rw [← MonoidHom.mem_ker, hker, ← Abelianization.ker_of, MonoidHom.mem_ker]
    exact (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
      (T.coe_torusLoop_zero_one 0)).1 hM.1
  have hcomm : Commute (T.meridianClass 0) (T.parallelClass 0) :=
    (LowDimensionalTopology.exists_map_eq_normalClosure hM (T.torusLoop 0 1 0) (T.torusLoop 0 0 1)
      (T.coe_torusLoop_one_zero 0) (T.coe_torusLoop_zero_one 0)).1
  obtain ⟨σ, h4, hlam, hnc⟩ := exists_su2_noncommutative_of_dihedral
    (LowDimensionalTopology.normalClosure_meridianClass T) hcomm n hnμ hnlam hm f hf
  refine (LowDimensionalTopology.exists_nonabelian_hom_filling_iff hM (T.torusLoop 0 1 0)
    (T.torusLoop 0 0 1) (T.coe_torusLoop_one_zero 0) (T.coe_torusLoop_zero_one 0) _ x).2
    ⟨σ, ?_, hnc⟩
  obtain ⟨k, rfl⟩ := hp
  show σ (T.meridianClass 0) ^ (4 * k) * σ (T.parallelClass 0) ^ q = 1
  rw [zpow_mul, show σ (T.meridianClass 0) ^ (4 : ℤ) = 1 from h4, hlam, one_zpow, one_zpow,
    one_mul]

end GaugeAnalysis

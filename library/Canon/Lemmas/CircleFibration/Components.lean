/-
The components of the fibre of a fibration over the circle.
-/
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.TwistedAlexander.IntegerHom
import Canon.TwistedAlexander.Divisibility

/-!
# The components of the fibre of a fibration over the circle

Let `f : N → S¹` be a map whose fibre product with the line is `ℝ × F` over the line, `F` the
fibre of the base point `x₀`, the up shift being `(r, y) ↦ (r + 2π, h y)`
(`Topology.CircleBundle.IsUnwrapping`).  The fibre product is a covering of `N`
(`Topology.CircleBundle.isCoveringMap_unwrappedProj`); a path of `N` together with a lift of its
image through `Circle.exp` is a path of the fibre product, and for a loop the displacement of the
lift is the winding number of its image.  So `h ^ m` carries the component of the base point in
`F` to itself exactly for the values `m` of the class induced by `f`, and the components of `F`
correspond to the cosets of the group of these values.

## Main results

* `Topology.CircleBundle.joined_unwrapped_iff`: the points of the fibre product over the base
  point that a path joins to a given one, in terms of winding numbers.
* `Topology.CircleBundle.IsUnwrapping.apply_of_eq_add_int_mul`: the powers of the up shift in the
  coordinates `ℝ × F`.
* `Topology.CircleBundle.IsUnwrapping.zpow_apply_mem_connectedComponent_iff`: `h ^ m` carries the
  base point into its component exactly when `m` is a value of the induced class.
* `Topology.CircleBundle.card_connectedComponents_fibre`: for a connected, locally path connected
  `N` and a nontrivial induced class `φ` the fibre has `φ.divisibility` components, they are open,
  and the powers of `h` permute them transitively.
-/

open Real unitInterval TwistedAlexanderB

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N] {x₀ : N} (f : C(N, Circle))

/-- The fibre product of a map from a locally path connected space to the circle with
`Circle.exp` is locally path connected. -/
theorem locallyPathConnectedSpace_unwrapped [LocallyPathConnectedSpace N] :
    LocallyPathConnectedSpace (Unwrapped f) :=
  (isCoveringMap_unwrappedProj f).locallyPathConnectedSpace

/-- If the fibre product of a map from a locally path connected space to the circle with
`Circle.exp` is the product of the line and a space `F`, then `F` is locally path connected. -/
theorem locallyPathConnectedSpace_of_homeomorph [LocallyPathConnectedSpace N] {F : Type*}
    [TopologicalSpace F] (Φ : Unwrapped f ≃ₜ ℝ × F) : LocallyPathConnectedSpace F := by
  have := locallyPathConnectedSpace_unwrapped f
  have : LocallyPathConnectedSpace (ℝ × F) := Φ.symm.isOpenEmbedding.locallyPathConnectedSpace
  exact (isOpenMap_snd.isQuotientMap continuous_snd
    (Prod.snd_surjective : Function.Surjective (Prod.snd : ℝ × F → F))).locallyPathConnectedSpace

/-- A path of `N` and a lift through `Circle.exp` of its image under `f` join two points of the
fibre product. -/
theorem joined_unwrapped {x y : N} (γ : Path x y) (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = f (γ t)) {p q : Unwrapped f} (hp : p.1 = (x, Γ 0))
    (hq : q.1 = (y, Γ 1)) : Joined p q :=
  ⟨{  toFun := fun t => ⟨(γ t, Γ t), (hΓ t).symm⟩
      continuous_toFun := (γ.continuous.prodMk Γ.continuous).subtype_mk _
      source' := Subtype.ext (show ((γ 0, Γ 0) : N × ℝ) = p.1 by rw [hp, γ.source])
      target' := Subtype.ext (show ((γ 1, Γ 1) : N × ℝ) = q.1 by rw [hq, γ.target]) }⟩

/-- The image under `f` of a path of `N` lifts through `Circle.exp`, from any point of the line
over the image of its source. -/
theorem exists_lift_comp {x y : N} (γ : Path x y) {r : ℝ} (hr : f x = Circle.exp r) :
    ∃ Γ : C(I, ℝ), (∀ t, Circle.exp (Γ t) = f (γ t)) ∧ Γ 0 = r := by
  obtain ⟨Γ, hΓ, h0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (f.comp (γ : C(I, N))) r (by simpa using hr)
  exact ⟨Γ, fun t => congrFun hΓ t, h0⟩

/-- The winding number of the image under `f` of a loop of `N` at `x₀` is the displacement, in
units of `2π`, of a lift of the image through `Circle.exp` that starts at `arg (f x₀)`. -/
theorem exists_windingNumber_eq (α : Path x₀ x₀) (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = f (α t)) (h0 : Γ 0 = Complex.arg (f x₀ : ℂ)) :
    ∃ k : ℤ, Γ 1 = Complex.arg (f x₀ : ℂ) + k * (2 * π) ∧
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))) = Multiplicative.ofAdd k := by
  have h1 : Circle.exp (Γ 1) = Circle.exp (Complex.arg (f x₀ : ℂ)) := by
    rw [hΓ 1, α.target, Circle.exp_arg]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h1
  refine ⟨k, hk, ?_⟩
  have hmon : (Circle.isCoveringMap_exp.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.map f.continuous)))
      (Circle.argLift (f x₀)) : ℝ) = Complex.arg (f x₀ : ℂ) + k * (2 * π) := by
    have h2 := Circle.monodromy_exp_mk_eq (α.map f.continuous) Γ hΓ
    rwa [h0, sub_self, add_zero, hk] at h2
  show Multiplicative.ofAdd (round (((Circle.isCoveringMap_exp.monodromy
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.map f.continuous)))
    (Circle.argLift (f x₀)) : ℝ) - Complex.arg (f x₀ : ℂ)) / (2 * π))) = _
  rw [hmon, add_sub_cancel_left, Circle.round_int_mul_two_pi_div]

/-- Two points of the fibre product over the base point, at the heights `arg (f x₀)` and
`arg (f x₀) + 2πm`, are joined by a path exactly when `m` is the winding number of the image of a
loop of `N`. -/
theorem joined_unwrapped_iff (m : ℤ) {p q : Unwrapped f}
    (hp : p.1 = (x₀, Complex.arg (f x₀ : ℂ)))
    (hq : q.1 = (x₀, Complex.arg (f x₀ : ℂ) + m * (2 * π))) :
    Joined p q ↔ ∃ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = Multiplicative.ofAdd m := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨δ⟩
    have hc1 : Continuous fun e : Unwrapped f => e.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hc2 : Continuous fun e : Unwrapped f => e.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hp1 : p.1.1 = x₀ := by rw [hp]
    have hq1 : q.1.1 = x₀ := by rw [hq]
    let α : Path x₀ x₀ := (δ.map hc1).cast hp1.symm hq1.symm
    let Γ : C(I, ℝ) := ⟨fun t => (δ t).1.2, hc2.comp δ.continuous⟩
    have hΓ : ∀ t, Circle.exp (Γ t) = f (α t) := fun t => (δ t).2.symm
    have h0 : Γ 0 = Complex.arg (f x₀ : ℂ) := by
      show (δ 0).1.2 = _
      rw [δ.source, hp]
    have h1 : Γ 1 = Complex.arg (f x₀ : ℂ) + m * (2 * π) := by
      show (δ 1).1.2 = _
      rw [δ.target, hq]
    obtain ⟨k, hk, hw⟩ := exists_windingNumber_eq f α Γ hΓ h0
    have hkm : k = m := by
      have h2 : (k : ℝ) * (2 * π) = m * (2 * π) := by linarith
      exact_mod_cast mul_right_cancel₀ hpi h2
    exact ⟨_, hkm ▸ hw⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
    obtain ⟨Γ, hΓ, h0⟩ := exists_lift_comp f α (r := Complex.arg (f x₀ : ℂ))
      (Circle.exp_arg _).symm
    obtain ⟨k, hk, hw⟩ := exists_windingNumber_eq f α Γ hΓ h0
    have hkm : k = m := Multiplicative.ofAdd.injective (hw.symm.trans hγ)
    exact joined_unwrapped f α Γ hΓ (by rw [hp, h0]) (by rw [hq, hk, hkm])

namespace IsUnwrapping

variable {f} {Φ : Unwrapped f ≃ₜ ℝ × ↥(f ⁻¹' {f x₀})}
  {h : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀})}

/-- In the coordinates `ℝ × F` the point of the fibre product over a point `y` of the fibre `F`,
at the height `arg (f x₀)`, is `(arg (f x₀), y)`. -/
theorem apply_arg (hΦ : IsUnwrapping f x₀ Φ h) (y : ↥(f ⁻¹' {f x₀})) {p : Unwrapped f}
    (hp : p.1 = ((y : N), Complex.arg (f x₀ : ℂ))) : Φ p = (Complex.arg (f x₀ : ℂ), y) := by
  have h1 : p = Φ.symm (Complex.arg (f x₀ : ℂ), y) :=
    Subtype.ext (hp.trans (Prod.ext (hΦ.symm_arg y).symm (hΦ.snd_symm_arg y).symm))
  rw [h1, Homeomorph.apply_symm_apply]

/-- The powers of the up shift in the coordinates `ℝ × F`: the point `2πn` above a point with the
coordinates `(r, y)` has the coordinates `(r + 2πn, h ^ n y)`. -/
theorem apply_of_eq_add_int_mul (hΦ : IsUnwrapping f x₀ Φ h) (n : ℤ) {p q : Unwrapped f}
    (h1 : q.1.1 = p.1.1) (h2 : q.1.2 = p.1.2 + n * (2 * π)) :
    Φ q = ((Φ p).1 + n * (2 * π), (h ^ n) (Φ p).2) := by
  have hmem : ∀ k : ℤ, f p.1.1 = Circle.exp (p.1.2 + k * (2 * π)) := fun k => by
    rw [p.2, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  induction n using Int.induction_on generalizing q with
  | zero =>
    have hqp : q = p := Subtype.ext (Prod.ext h1 (by simpa using h2))
    simp [hqp]
  | succ k ih =>
    have e1 := ih (q := ⟨(p.1.1, p.1.2 + (k : ℤ) * (2 * π)), hmem k⟩) rfl rfl
    have e2 := hΦ.shift ⟨(p.1.1, p.1.2 + (k : ℤ) * (2 * π)), hmem k⟩ q h1
      (by rw [h2]; push_cast; ring)
    rw [e2, e1, add_comm (k : ℤ) 1, zpow_one_add, Homeomorph.mul_apply]
    exact Prod.ext (by push_cast; ring) rfl
  | pred k ih =>
    have e1 := ih (q := ⟨(p.1.1, p.1.2 + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π)), hmem _⟩) rfl rfl
    have e2 := hΦ.shift q ⟨(p.1.1, p.1.2 + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π)), hmem _⟩ h1.symm
      (by rw [h2]; push_cast; ring)
    rw [e1] at e2
    have e3 : (Φ q).1 = (Φ p).1 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by
      have := congrArg Prod.fst e2
      simp only at this
      push_cast
      push_cast at this
      linarith
    have e4 : (Φ q).2 = (h ^ (-(k : ℤ) - 1)) (Φ p).2 := by
      have := congrArg Prod.snd e2
      simp only at this
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply, this, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
    exact Prod.ext e3 e4

/-- The power `h ^ m` of the monodromy carries the base point of the fibre into its own component
exactly when `m` is the winding number of the image of a loop of `N`. -/
theorem zpow_apply_mem_connectedComponent_iff [LocallyPathConnectedSpace N]
    (hΦ : IsUnwrapping f x₀ Φ h) (m : ℤ) :
    (h ^ m) ⟨x₀, rfl⟩ ∈ connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀})) ↔
      ∃ γ : FundamentalGroup N x₀,
        Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = Multiplicative.ofAdd m := by
  have hloc : LocallyPathConnectedSpace ↥(f ⁻¹' {f x₀}) :=
    locallyPathConnectedSpace_of_homeomorph f Φ
  have hq : f x₀ = Circle.exp (Complex.arg (f x₀ : ℂ) + m * (2 * π)) := by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_arg]
  let p : Unwrapped f := ⟨(x₀, Complex.arg (f x₀ : ℂ)), (Circle.exp_arg _).symm⟩
  let q : Unwrapped f := ⟨(x₀, Complex.arg (f x₀ : ℂ) + m * (2 * π)), hq⟩
  have hΦp : Φ p = (Complex.arg (f x₀ : ℂ), ⟨x₀, rfl⟩) := hΦ.apply_arg ⟨x₀, rfl⟩ rfl
  have hΦq : Φ q = (Complex.arg (f x₀ : ℂ) + m * (2 * π), (h ^ m) ⟨x₀, rfl⟩) := by
    rw [hΦ.apply_of_eq_add_int_mul m (p := p) (q := q) rfl rfl, hΦp]
  rw [← joined_unwrapped_iff f m (p := p) (q := q) rfl rfl,
    ← pathComponent_eq_connectedComponent, mem_pathComponent_iff]
  constructor
  · intro hj
    have hj2 : Joined (Φ p) (Φ q) := by
      rw [hΦp, hΦq]
      exact (PathConnectedSpace.joined _ _).prod hj
    simpa using hj2.map Φ.symm.continuous
  · intro hj
    have hj2 := (hj.map Φ.continuous).map continuous_snd
    rwa [hΦp, hΦq] at hj2

/-- The powers of the monodromy permute the components of the fibre transitively, when `N` is
path connected. -/
theorem exists_zpow_apply_mem_connectedComponent [PathConnectedSpace N]
    (hΦ : IsUnwrapping f x₀ Φ h) (y z : ↥(f ⁻¹' {f x₀})) :
    ∃ j : ℤ, (h ^ j) y ∈ connectedComponent z := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (z : N) (y : N)
  have hz : f (z : N) = Circle.exp (Complex.arg (f x₀ : ℂ)) := by
    rw [Circle.exp_arg]
    exact z.2
  have hy : f (y : N) = Circle.exp (Complex.arg (f x₀ : ℂ)) := by
    rw [Circle.exp_arg]
    exact y.2
  obtain ⟨Γ, hΓ, h0⟩ := exists_lift_comp f γ hz
  have h1 : Circle.exp (Γ 1) = Circle.exp (Complex.arg (f x₀ : ℂ)) := by
    rw [hΓ 1, γ.target, hy]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h1
  let p : Unwrapped f := ⟨((z : N), Complex.arg (f x₀ : ℂ)), hz⟩
  let q₀ : Unwrapped f := ⟨((y : N), Complex.arg (f x₀ : ℂ)), hy⟩
  let q : Unwrapped f := ⟨((y : N), Γ 1), by rw [hΓ 1, γ.target]⟩
  have hj : Joined p q := joined_unwrapped f γ Γ hΓ (by rw [h0]) rfl
  have hΦp : Φ p = (Complex.arg (f x₀ : ℂ), z) := hΦ.apply_arg z rfl
  have hΦq : Φ q = (Complex.arg (f x₀ : ℂ) + n * (2 * π), (h ^ n) y) := by
    rw [hΦ.apply_of_eq_add_int_mul n (p := q₀) (q := q) rfl hn, hΦ.apply_arg y rfl]
  have hj2 := (hj.map Φ.continuous).map continuous_snd
  rw [hΦp, hΦq] at hj2
  exact ⟨n, pathComponent_subset_component _ hj2⟩

end IsUnwrapping

/-- The fibre of a mapping torus over the circle, with connected locally path connected total
space, that induces `φ ≠ 1` has exactly `φ.divisibility` connected components, they are open, and
the powers of the monodromy permute them transitively. -/
theorem card_connectedComponents_fibre [ConnectedSpace N] [LocallyPathConnectedSpace N]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {Φ : Unwrapped f ≃ₜ ℝ × ↥(f ⁻¹' {f x₀})}
    {h : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀})} (hΦ : IsUnwrapping f x₀ Φ h)
    (hfφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) (hφ : φ ≠ 1) :
    Nat.card (ConnectedComponents ↥(f ⁻¹' {f x₀})) = φ.divisibility ∧
      (∀ y : ↥(f ⁻¹' {f x₀}), IsOpen (connectedComponent y)) ∧
      ∀ y z : ↥(f ⁻¹' {f x₀}), ∃ j : ℤ, (h ^ j) y ∈ connectedComponent z := by
  have hpc : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hloc : LocallyPathConnectedSpace ↥(f ⁻¹' {f x₀}) :=
    locallyPathConnectedSpace_of_homeomorph f Φ
  refine ⟨?_, fun y => isOpen_connectedComponent, hΦ.exists_zpow_apply_mem_connectedComponent⟩
  have hdS : φ.divisibility = sSup (rootSet φ) := by
    simp [MonoidHom.divisibility, hφ, rootSet]
  have hdpos : 0 < φ.divisibility := hdS ▸ sSup_rootSet_pos hφ
  let y₀ : ↥(f ⁻¹' {f x₀}) := ⟨x₀, rfl⟩
  have key : ∀ m : ℤ, (h ^ m) y₀ ∈ connectedComponent y₀ ↔ (φ.divisibility : ℤ) ∣ m := by
    intro m
    rw [hΦ.zpow_apply_mem_connectedComponent_iff m]
    constructor
    · rintro ⟨γ, hγ⟩
      have h1 : intVal φ γ = m := by
        rw [intVal, ← hfφ γ, hγ]
        rfl
      rw [← h1, hdS]
      exact (forall_dvd_intVal_iff hφ _).mpr dvd_rfl γ
    · rintro ⟨c, rfl⟩
      obtain ⟨x, hx⟩ := exists_intVal_eq_sSup_rootSet hφ
      refine ⟨x ^ c, ?_⟩
      have h1 : intVal φ (x ^ c) = (φ.divisibility : ℤ) * c := by
        rw [intVal_zpow, hx, ← hdS, mul_comm]
      rw [hfφ, ← h1]
      rfl
  have hcc : ∀ (e : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀})) (a b : ↥(f ⁻¹' {f x₀})),
      a ∈ connectedComponent b → e a ∈ connectedComponent (e b) := fun e a b hab =>
    e.continuous.image_connectedComponent_subset b ⟨a, hab, rfl⟩
  have key2 : ∀ a b : ℤ, (h ^ a) y₀ ∈ connectedComponent ((h ^ b) y₀) ↔
      (φ.divisibility : ℤ) ∣ a - b := by
    intro a b
    rw [← key]
    constructor
    · intro hab
      have := hcc (h ^ (-b)) _ _ hab
      rwa [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
        neg_add_cancel, zpow_zero, Homeomorph.one_apply, neg_add_eq_sub] at this
    · intro hab
      have := hcc (h ^ b) _ _ hab
      rwa [← Homeomorph.mul_apply, ← zpow_add, add_sub_cancel] at this
  have hbij : Function.Bijective fun i : Fin φ.divisibility =>
      (((h ^ (i : ℤ)) y₀ : ↥(f ⁻¹' {f x₀})) : ConnectedComponents ↥(f ⁻¹' {f x₀})) := by
    constructor
    · intro i i' hii
      have h1 := (key2 i i').mp (ConnectedComponents.coe_eq_coe'.mp hii)
      have h2 : ((i : ℕ) : ℤ) = (i' : ℕ) := by
        obtain ⟨c, hc⟩ := h1
        have hi := i.2
        have hi' := i'.2
        have hc0 : c = 0 := by
          by_contra hne
          have : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
          have h3 : |((i : ℕ) : ℤ) - (i' : ℕ)| = (φ.divisibility : ℤ) * |c| := by
            rw [hc, abs_mul, Nat.abs_cast]
          have h4 : |((i : ℕ) : ℤ) - (i' : ℕ)| < φ.divisibility := by
            rw [abs_lt]
            constructor <;> omega
          nlinarith
        rw [hc0, mul_zero] at hc
        omega
      exact Fin.ext (by exact_mod_cast h2)
    · intro C
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨j, hj⟩ := hΦ.exists_zpow_apply_mem_connectedComponent y₀ z
      have hd0 : (φ.divisibility : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hlt : (j % (φ.divisibility : ℤ)).toNat < φ.divisibility := by
        have := Int.emod_lt_of_pos j (by exact_mod_cast hdpos : (0 : ℤ) < φ.divisibility)
        have := Int.emod_nonneg j hd0
        omega
      refine ⟨⟨(j % (φ.divisibility : ℤ)).toNat, hlt⟩, ?_⟩
      have hcast : (((j % (φ.divisibility : ℤ)).toNat : ℕ) : ℤ) = j % (φ.divisibility : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg j hd0)
      have h1 : (h ^ (((j % (φ.divisibility : ℤ)).toNat : ℕ) : ℤ)) y₀ ∈
          connectedComponent ((h ^ j) y₀) := by
        rw [key2, hcast]
        have hdiv := Int.emod_add_mul_ediv j φ.divisibility
        exact ⟨-(j / (φ.divisibility : ℤ)), by linarith⟩
      rw [ConnectedComponents.coe_eq_coe']
      exact (connectedComponent_eq hj) ▸ h1
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

end Topology.CircleBundle

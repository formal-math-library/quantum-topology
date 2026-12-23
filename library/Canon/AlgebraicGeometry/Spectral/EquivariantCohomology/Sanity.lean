import Canon.AlgebraicGeometry.Spectral.EquivariantCohomology
import Canon.AlgebraicTopology.Quasicategory.CommMon.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace

universe u

open CategoryTheory Opposite Simplicial SSet Real

noncomputable section

namespace AlgebraicGeometry.Spectral.Sanity.EquivariantCohomology

/-- The character `z ↦ z ^ k` of the circle. -/
def powChar (k : ℤ) : Circle →ₜ* Circle := ⟨zpowGroupHom k, continuous_zpow k⟩

/-- Every continuous endomorphism of the circle is `z ↦ z ^ k` (lifting `t ↦ φ(e^{it})`
through the covering `ℝ → S¹`; the lift is additive and continuous, hence linear). -/
theorem circle_hom_eq_zpow (φ : Circle →ₜ* Circle) : ∃ k : ℤ, ∀ z, φ z = z ^ k := by
  let ψ : C(ℝ, Circle) := ⟨fun t => φ (Circle.exp t), φ.continuous.comp Circle.exp.continuous⟩
  have hψ : ∀ s t, ψ (s + t) = ψ s * ψ t := fun s t => by
    change φ (Circle.exp (s + t)) = φ (Circle.exp s) * φ (Circle.exp t)
    rw [Circle.exp_add, map_mul]
  obtain ⟨F, ⟨hF0, hF⟩, huniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ψ 0 0
    (by change Circle.exp 0 = φ (Circle.exp 0); rw [Circle.exp_zero, map_one])
  have hFe : ∀ t, Circle.exp (F t) = ψ t := fun t => congrFun hF t
  have hadd : ∀ s t, F (s + t) = F s + F t := by
    intro s t
    let H : C(ℝ, ℝ) := ⟨fun t => F (s + t) - F s, by fun_prop⟩
    have hH : H = F := huniq H ⟨by simp [H], funext fun r => by
      change Circle.exp (F (s + r) - F s) = ψ r
      rw [Circle.exp_sub, hFe, hFe, hψ, mul_div_cancel_left]⟩
    have := congrArg (fun K : C(ℝ, ℝ) => K t) hH
    simp only [H, ContinuousMap.coe_mk] at this
    linarith
  let Fa : ℝ →+ ℝ := { toFun := F, map_zero' := hF0, map_add' := hadd }
  have hlin : ∀ t, F t = t * F 1 := fun t => by
    simpa [Fa, smul_eq_mul] using map_real_smul Fa F.continuous t 1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F 1 * (2 * π) = n * (2 * π) := Circle.exp_eq_one.1 (by
    rw [mul_comm, ← hlin, hFe]
    change φ (Circle.exp (2 * π)) = 1
    rw [Circle.exp_two_pi, map_one])
  have hc : F 1 = n := mul_right_cancel₀ (by positivity) hn
  refine ⟨n, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  change ψ t = _
  rw [← hFe, hlin, hc, mul_comm, Circle.exp_intCast_mul]

/-- `k ↦ (z ↦ z ^ k)`, `ℤ → X*(S¹)`. -/
def powHom : ℤ →+ Additive (PontryaginDual Circle) where
  toFun k := Additive.ofMul (powChar k)
  map_zero' := congrArg Additive.ofMul (PontryaginDual.ext fun z => by
    rw [PontryaginDual.one_apply]; exact zpow_zero z)
  map_add' k l := congrArg Additive.ofMul (PontryaginDual.ext fun z => zpow_add z k l)

/-- `powHom` is bijective. -/
theorem powHom_bijective : Function.Bijective powHom := by
  refine ⟨(injective_iff_map_eq_zero powHom).2 fun k hk => ?_, fun χ => ?_⟩
  · by_contra h
    have h1 : Circle.exp (π / k) ^ k = 1 := by
      have := congrArg (fun χ : Additive (PontryaginDual Circle) =>
        (Additive.toMul χ) (Circle.exp (π / k))) hk
      exact this
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 h)] at h1
    exact Circle.exp_pi_ne_one h1
  · obtain ⟨k, hk⟩ := circle_hom_eq_zpow (Additive.toMul χ)
    exact ⟨k, congrArg Additive.ofMul (PontryaginDual.ext fun z => (hk z).symm)⟩

/-- The character group of the one-dimensional torus is `ℤ`: `X*(S¹) ≅ ℤ`.
Catalogue: ht-def-character-group. -/
theorem characterGroup_circle : Nonempty (Additive (PontryaginDual Circle) ≃+ ℤ) :=
  ⟨(AddEquiv.ofBijective powHom powHom_bijective).symm⟩

/-- The trivial group has a trivial character group. -/
instance subsingleton_punit : Subsingleton (Additive (PontryaginDual PUnit.{u + 1})) :=
  ⟨fun a b => Additive.toMul.injective (PontryaginDual.ext fun x => by
    rw [Subsingleton.elim x 1, map_one, map_one])⟩

/-- The trivial group has a unique character. -/
instance unique_punit : Unique (Additive (PontryaginDual PUnit.{u + 1})) := Unique.mk' _

/-- The character group of the zero-dimensional torus (the trivial group) is `ℤ⁰ = 0`.
Catalogue: ht-def-character-group. -/
theorem characterGroup_punit :
    AddCommGroup.IsLattice (Additive (PontryaginDual PUnit.{u + 1})) :=
  ⟨0, ⟨AddEquiv.ofUnique⟩⟩

/-- The Pontryagin dual of the rank-one lattice `ℤ` is the circle: `Hom(ℤ, S¹) ≅ S¹` as
topological groups (evaluation at `1`).
Catalogue: ht-not-pontryagin-dual-2. -/
theorem dualTorus_int : Nonempty (AddCommGroup.dualTorus ℤ ≃ₜ* Circle) := by
  let ev : AddCommGroup.dualTorus ℤ →* Circle :=
    { toFun := fun χ => χ (Multiplicative.ofAdd 1), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have key : ∀ (χ : AddCommGroup.dualTorus ℤ) (n : ℤ),
      χ (Multiplicative.ofAdd n) = χ (Multiplicative.ofAdd 1) ^ n := fun χ n => by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hbij : Function.Bijective ev := by
    refine ⟨fun χ ψ h => PontryaginDual.ext fun a => ?_, fun z => ?_⟩
    · rw [← ofAdd_toAdd a, key χ, key ψ]; exact congrArg (· ^ Multiplicative.toAdd a) h
    · refine ⟨(⟨zpowersHom Circle z, continuous_of_discreteTopology⟩ :
        Multiplicative ℤ →ₜ* Circle), ?_⟩
      change zpowersHom Circle z (Multiplicative.ofAdd 1) = z
      simp
  have hc : Continuous ev := by
    have : Continuous fun χ : Multiplicative ℤ →ₜ* Circle => χ (Multiplicative.ofAdd 1) :=
      continuous_eval_const _
    exact this
  let e := MulEquiv.ofBijective ev hbij
  let h := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc
  exact ⟨{ e with
    continuous_toFun := h.continuous_toFun
    continuous_invFun := h.continuous_invFun }⟩

/-- The Pontryagin dual of the zero lattice is the trivial group.
Catalogue: ht-not-pontryagin-dual-2. -/
theorem dualTorus_punit : Subsingleton (AddCommGroup.dualTorus PUnit.{u + 1}) :=
  ⟨fun χ ψ => PontryaginDual.ext fun x => by
    rw [Subsingleton.elim x 1, map_one, map_one]⟩

/-- The object of `hX` named by a vertex. -/
abbrev ho {X : SSet.{u}} (x : X _⦋0⦌) : hoFunctor.obj X := (hoFunctor.obj.equiv X).symm x

/-- `hf` sends the object named by `x` to the object named by `f x`. -/
lemma ho_map_obj {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (hoFunctor.map f).toFunctor.obj (ho x) = ho (f.app _ x) := rfl

/-- A map of SSets sends isomorphic objects of `hX` to isomorphic objects. -/
lemma ho_iso_map {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌} (e : ho x ≅ ho y) :
    Nonempty (ho (f.app _ x) ≅ ho (f.app _ y)) :=
  ⟨eqToIso (ho_map_obj f x).symm ≪≫ (hoFunctor.map f).toFunctor.mapIso e ≪≫
    eqToIso (ho_map_obj f y)⟩

/-- The lattice `ℤ`. -/
def intLattice : AbLattice.{0} := ⟨AddCommGrpCat.of ℤ, 1, ⟨(AddEquiv.funUnique (Fin 1) ℤ).symm⟩⟩

/-- The zero lattice. -/
def zeroLattice : AbLattice.{u} :=
  ⟨AddCommGrpCat.of PUnit.{u + 1}, 0, ⟨AddEquiv.ofUnique⟩⟩

/-- Isomorphic lattices give equivalent values of an abelian group object. -/
lemma value_iso {X : SSet.{u + 1}} (G : SSet.AbelianGroupObject X) {L L' : AbLattice.{u}}
    (e : L ≅ L') : Nonempty (ho (G.toMap.app _ (nerveEquiv.symm (op L))) ≅
      ho (G.toMap.app _ (nerveEquiv.symm (op L')))) :=
  ho_iso_map G.toMap ((nerveToHomotopyCategory _).mapIso e.op.symm)

end AlgebraicGeometry.Spectral.Sanity.EquivariantCohomology

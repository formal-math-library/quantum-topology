/-
The universal principal `ℤ`-bundle `ℝ → ℝ / ℤ`, its floor cochain and its winding cocycle.
-/
import Canon.Lemmas.Topology.FiberBundle.UniversalPrincipalBundle
import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The integer line bundle and its floor cochain

The group `ℤ` acts on `ℝ` by translations; the quotient map `ℝ → ℝ / ℤ` is a universal principal
`ℤ`-bundle, since `ℝ` is contractible.  This file builds it as a `UniversalPrincipalBundle` and
computes with singular cochains of low degree on it:

* the floor cochain `β(x) = ⌊x - e₀⌋` on `ℝ`, whose restriction to the orbit of `e₀` is the
  identity function of `ℤ`;
* the winding cocycle `ω` on the circle `ℝ / ℤ`, the `1`-cocycle with `π^* ω = δ β`;
* the description of every `0`-cochain `β'` on `ℝ` whose coboundary is pulled back from the
  circle: along each orbit `β'` is an affine function of the integer, and its slope is `1` when
  the cochain downstairs is cohomologous to `ω`.

It also records that the singular cohomology of a totally disconnected space, such as the group
`ℤ` or a point, vanishes in positive degrees.

## Main definitions

* `IntegerLineBundle.intLineBundle`: the universal principal `ℤ`-bundle `ℝ → ℝ / ℤ`.
* `IntegerLineBundle.beta`, `IntegerLineBundle.omega`: the floor cochain and the winding cocycle.
* `IntegerLineBundle.affineClass c`: the class in `H⁰(ℤ; ℤ)` of the function `n ↦ n + c`.
* `IntegerLineBundle.constClass c`, `IntegerLineBundle.classIndicator`: the classes of the
  constant function `c` and of the indicator function of `0`.

## Main results

* `IntegerLineBundle.pullCochain_omega`: `π^* ω = δ β`.
* `IntegerLineBundle.omega_mem`: `ω` is a cocycle.
* `IntegerLineBundle.exists_orbit_eq_add`: if `δ β' = π^* ω'` with `ω'` cohomologous to `ω`,
  then `β'(n + e₀) = n + c` for a constant `c`.
* `IntegerLineBundle.orbit_add_sub`: if `δ β' = π^* ω'`, then `β'` is affine along every orbit.
* `IntegerLineBundle.exists_orbit_eq_const`: if `δ β' = π^* ω'` with `ω'` cohomologous to `0`,
  then `β'` is constant on the orbit of `e₀`.
* `IntegerLineBundle.mem_coboundaries_of_totallyDisconnected`: on a totally disconnected space
  every cocycle of positive degree is a coboundary.
-/

universe u v

open CategoryTheory Simplicial Opposite

noncomputable section

namespace IntegerLineBundle

section Cochains

variable (F : Type v) [AddCommGroup F]

/-- A constant `0`-cochain has coboundary `0`. -/
theorem coboundary_const (X : TopCat.{u}) (k : F) :
    X.singularCoboundary F 0 (fun _ => k) = 0 := by
  funext τ
  change ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • k = 0
  rw [Fin.sum_univ_two]
  simp only [Int.reduceNeg, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
    one_smul, Nat.mod_succ, pow_one, neg_smul, add_neg_cancel]

/-- The coboundary of a `0`-cochain at a `1`-simplex: the value at the end minus the value at the
start. -/
theorem coboundary_zero_apply (X : TopCat.{u}) (c : X.SimplexCochain F 0)
    (q : (TopCat.toSSet.obj X) _⦋1⦌) :
    X.singularCoboundary F 0 c q =
      c ((TopCat.toSSet.obj X).δ 0 q) - c ((TopCat.toSSet.obj X).δ 1 q) := by
  change ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • c ((TopCat.toSSet.obj X).δ i q) = _
  rw [Fin.sum_univ_two]
  simp only [Int.reduceNeg, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
    one_smul, Nat.mod_succ, pow_one, neg_smul, sub_eq_add_neg]

/-- The coboundary of a coboundary of a `0`-cochain vanishes. -/
theorem coboundary_coboundary_zero (X : TopCat.{u}) (c : X.SimplexCochain F 0)
    (θ : (TopCat.toSSet.obj X) _⦋2⦌) :
    ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
      X.singularCoboundary F 0 c ((TopCat.toSSet.obj X).δ i θ) = 0 := by
  have h1 : (TopCat.toSSet.obj X).δ 0 ((TopCat.toSSet.obj X).δ 1 θ) =
      (TopCat.toSSet.obj X).δ 0 ((TopCat.toSSet.obj X).δ 0 θ) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl θ
  have h2 : (TopCat.toSSet.obj X).δ 0 ((TopCat.toSSet.obj X).δ 2 θ) =
      (TopCat.toSSet.obj X).δ 1 ((TopCat.toSSet.obj X).δ 0 θ) :=
    SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) θ
  have h3 : (TopCat.toSSet.obj X).δ 1 ((TopCat.toSSet.obj X).δ 2 θ) =
      (TopCat.toSSet.obj X).δ 1 ((TopCat.toSSet.obj X).δ 1 θ) :=
    SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl θ
  rw [Fin.sum_univ_three]
  simp only [coboundary_zero_apply, h1, h2, h3]
  simp only [Int.reduceNeg, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul,
    Nat.mod_succ, pow_one, neg_smul, neg_sub, Nat.reduceMod, even_two, Even.neg_pow, one_pow]
  abel

/-- The singular `0`-simplex at `f x` is the image of the one at `x`. -/
theorem map_obj₀ {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    (TopCat.toSSet.map f).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm x) =
      TopCat.toSSetObj₀Equiv.symm (f x) :=
  TopCat.toSSetObj₀Equiv.symm_apply_eq.mpr rfl |>.symm

/-- Pulling back commutes with the coboundary. -/
theorem pullCochain_coboundary {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (c : Y.SimplexCochain F n) :
    TopCat.pullCochain F f (n + 1) (Y.singularCoboundary F n c) =
      X.singularCoboundary F n (TopCat.pullCochain F f n c) := by
  funext σ
  change ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      c ((TopCat.toSSet.obj Y).δ i ((TopCat.toSSet.map f).app _ σ)) =
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      c ((TopCat.toSSet.map f).app _ ((TopCat.toSSet.obj X).δ i σ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SSet.δ_naturality_apply]

/-- In degree `0` a cohomology class has one representing cocycle. -/
theorem eq_of_mk_eq (X : TopCat.{u}) (c c' : X.singularCocycles F 0)
    (h : (QuotientAddGroup.mk c : X.singularCohomology F 0) = QuotientAddGroup.mk c') :
    c = c' := by
  have h' := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp h)
  change _ ∈ (⊥ : AddSubgroup (X.SimplexCochain F 0)) at h'
  rw [AddSubgroup.mem_bot] at h'
  exact Subtype.ext (neg_add_eq_zero.mp h')

/-- Two `1`-cocycles with the same class differ by the coboundary of a `0`-cochain. -/
theorem exists_sub_eq_coboundary (X : TopCat.{u}) (c c' : X.singularCocycles F 1)
    (h : (QuotientAddGroup.mk c : X.singularCohomology F 1) = QuotientAddGroup.mk c') :
    ∃ α : X.SimplexCochain F 0, (c' : X.SimplexCochain F 1) =
      (c : X.SimplexCochain F 1) + X.singularCoboundary F 0 α := by
  obtain ⟨α, hα⟩ : (-c + c' : X.singularCocycles F 1).1 ∈
      (X.singularCoboundary F 0).range :=
    AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp h)
  refine ⟨α, ?_⟩
  rw [hα]
  change (c' : X.SimplexCochain F 1) = c + (-(c : X.SimplexCochain F 1) + c')
  abel

/-- On a path-connected space a `0`-cochain with vanishing coboundary is constant. -/
theorem apply_eq_of_coboundary_eq_zero {E : Type u} [TopologicalSpace E] [PathConnectedSpace E]
    (c : (TopCat.of E).SimplexCochain F 0)
    (hc : (TopCat.of E).singularCoboundary F 0 c = 0) (x y : E) :
    c (TopCat.toSSetObj₀Equiv.symm x) = c (TopCat.toSSetObj₀Equiv.symm y) := by
  let γ : (TopCat.of E).Path x y := TopCat.pathEquiv.symm (PathConnectedSpace.somePath x y)
  let p : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌ := TopCat.toSSetObj₁Equiv.symm γ.hom
  have hp0 : (TopCat.toSSet.obj (TopCat.of E)).δ 0 p = TopCat.toSSetObj₀Equiv.symm y := by
    simp only [p, TopCat.δ_zero_toSSetObj₁Equiv.symm]
    exact congrArg _ γ.hom₁
  have hp1 : (TopCat.toSSet.obj (TopCat.of E)).δ 1 p = TopCat.toSSetObj₀Equiv.symm x := by
    simp only [p, TopCat.δ_one_toSSetObj₁Equiv.symm]
    exact congrArg _ γ.hom₀
  have h := congr_fun hc p
  rw [coboundary_zero_apply, hp0, hp1] at h
  exact (sub_eq_zero.mp h).symm

/-- Every `0`-cochain on a discrete space is a cocycle. -/
theorem mem_cocycles_of_discrete {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    (c : (TopCat.of D).SimplexCochain F 0) : c ∈ (TopCat.of D).singularCocycles F 0 := by
  refine AddMonoidHom.mem_ker.mpr (funext fun τ => ?_)
  have hc : ConnectedSpace (ULift.{u} unitInterval) :=
    (Homeomorph.ulift.{u, 0} (X := unitInterval)).symm.surjective.connectedSpace
      (Homeomorph.ulift.{u, 0} (X := unitInterval)).symm.continuous
  have hI : PreconnectedSpace TopCat.I.{u} := hc.toPreconnectedSpace
  have h := PreconnectedSpace.constant hI (TopCat.toSSetObj₁Equiv τ).hom.continuous
    (x := 1) (y := 0)
  rw [TopCat.toSSetObj₁Equiv_apply_one, TopCat.toSSetObj₁Equiv_apply_zero] at h
  have h' := TopCat.toSSetObj₀Equiv.injective h
  rw [coboundary_zero_apply, h', sub_self]
  rfl

/-! ### Totally disconnected spaces -/

/-- On a totally disconnected space every face of a singular simplex is its `0`-th face. -/
theorem δ_eq_δ_zero (X : TopCat.{u}) [TotallyDisconnectedSpace X] {n : ℕ}
    (i : Fin (n + 2)) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    (TopCat.toSSet.obj X).δ i σ = (TopCat.toSSet.obj X).δ 0 σ := by
  have key (k : Fin (n + 2)) :
      (TopCat.toSSetIsoConst X).hom.app (op ⦋n⦌) ((TopCat.toSSet.obj X).δ k σ) =
        (TopCat.toSSetIsoConst X).hom.app (op ⦋n + 1⦌) σ :=
    SSet.δ_naturality_apply (TopCat.toSSetIsoConst X).hom k σ
  have hinj : Function.Injective ((TopCat.toSSetIsoConst X).hom.app (op ⦋n⦌)) := by
    intro a b hab
    have := congrArg ((TopCat.toSSetIsoConst X).inv.app (op ⦋n⦌)) hab
    simpa using this
  exact hinj ((key i).trans (key 0).symm)

/-- On a totally disconnected space the `0`-th face map is injective. -/
theorem δ_zero_injective (X : TopCat.{u}) [TotallyDisconnectedSpace X] (n : ℕ) :
    Function.Injective ((TopCat.toSSet.obj X).δ (0 : Fin (n + 2))) := by
  intro a b hab
  have key (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
      (TopCat.toSSetIsoConst X).hom.app (op ⦋n⦌) ((TopCat.toSSet.obj X).δ 0 σ) =
        (TopCat.toSSetIsoConst X).hom.app (op ⦋n + 1⦌) σ :=
    SSet.δ_naturality_apply (TopCat.toSSetIsoConst X).hom 0 σ
  have h := ((key a).symm.trans (congrArg _ hab)).trans (key b)
  have := congrArg ((TopCat.toSSetIsoConst X).inv.app (op ⦋n + 1⦌)) h
  simpa using this

/-- The coboundary on a totally disconnected space: the alternating sum of `n + 2` equal terms. -/
theorem coboundary_apply_of_totallyDisconnected (X : TopCat.{u}) [TotallyDisconnectedSpace X]
    (n : ℕ) (c : X.SimplexCochain F n) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    X.singularCoboundary F n c σ =
      if Even n then 0 else c ((TopCat.toSSet.obj X).δ 0 σ) := by
  change ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • c ((TopCat.toSSet.obj X).δ i σ) = _
  simp only [δ_eq_δ_zero X _ σ]
  rw [← Finset.sum_smul, Fin.sum_neg_one_pow ℤ (n + 2)]
  have h2 : Even (n + 2) ↔ Even n := by
    rw [Nat.even_add, iff_true_right even_two]
  simp only [h2]
  split_ifs
  · exact zero_smul _ _
  · exact one_smul _ _

/-- On a totally disconnected space every cocycle of positive degree is a coboundary. -/
theorem mem_coboundaries_of_totallyDisconnected (X : TopCat.{u}) [TotallyDisconnectedSpace X]
    (n : ℕ) (c : X.SimplexCochain F (n + 1)) (hc : c ∈ X.singularCocycles F (n + 1)) :
    c ∈ X.singularCoboundaries F (n + 1) := by
  refine ⟨fun τ => c ((TopCat.toSSet.obj X).σ 0 τ), funext fun τ => ?_⟩
  rw [coboundary_apply_of_totallyDisconnected]
  have hs : (TopCat.toSSet.obj X).σ 0 ((TopCat.toSSet.obj X).δ 0 τ) = τ :=
    δ_zero_injective X n (SSet.δ_comp_σ_self_apply (S := TopCat.toSSet.obj X) 0 _)
  split_ifs with h
  · have h0 := congr_fun (AddMonoidHom.mem_ker.mp hc) ((TopCat.toSSet.obj X).σ 0 τ)
    rw [coboundary_apply_of_totallyDisconnected, if_neg (by simpa [Nat.even_add_one] using h)] at h0
    exact ((congrArg c (SSet.δ_comp_σ_self_apply (S := TopCat.toSSet.obj X) 0 τ)).symm.trans
      h0).symm
  · exact congrArg c hs

/-- The singular cohomology of a totally disconnected space vanishes in positive degrees. -/
theorem subsingleton_cohomology_of_totallyDisconnected (X : TopCat.{u}) [TotallyDisconnectedSpace X]
    (n : ℕ) : Subsingleton (X.singularCohomology F (n + 1)) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with | _ a => ?_
  induction b using QuotientAddGroup.induction_on with | _ b => ?_
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
  exact mem_coboundaries_of_totallyDisconnected F X n _ (-a + b).2

/-- The pullback of a cocycle is a cocycle. -/
theorem pullCochain_mem_cocycles {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (c : Y.SimplexCochain F n) (hc : c ∈ Y.singularCocycles F n) :
    TopCat.pullCochain F f n c ∈ X.singularCocycles F n := by
  rw [AddMonoidHom.mem_ker, ← pullCochain_coboundary, AddMonoidHom.mem_ker.mp hc]
  rfl

/-- In positive degrees every cocycle pulls back to a coboundary on a totally disconnected space,
for instance on a point. -/
theorem pullCochain_mem_coboundaries_of_totallyDisconnected {X Y : TopCat.{u}}
    [TotallyDisconnectedSpace X] (f : X ⟶ Y) (n : ℕ) (c : Y.SimplexCochain F (n + 1))
    (hc : c ∈ Y.singularCocycles F (n + 1)) :
    TopCat.pullCochain F f (n + 1) c ∈ X.singularCoboundaries F (n + 1) :=
  mem_coboundaries_of_totallyDisconnected F X n _ (pullCochain_mem_cocycles F f (n + 1) c hc)

/-- In degree `0` a cochain pulls back to a coboundary on the point exactly when it vanishes at
the image of the point. -/
theorem pullCochain_const_mem_coboundaries_iff {G : Type u} [TopologicalSpace G] (g₀ : G)
    (c : (TopCat.of G).SimplexCochain F 0) :
    TopCat.pullCochain F (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} g₀)) 0 c ∈
        (TopCat.of PUnit.{u + 1}).singularCoboundaries F 0 ↔
      c (TopCat.toSSetObj₀Equiv.symm g₀) = 0 := by
  change TopCat.pullCochain F (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} g₀)) 0 c ∈
    (⊥ : AddSubgroup ((TopCat.of PUnit.{u + 1}).SimplexCochain F 0)) ↔ _
  rw [AddSubgroup.mem_bot]
  have hval (s : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋0⦌) :
      TopCat.pullCochain F (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} g₀)) 0 c s =
        c (TopCat.toSSetObj₀Equiv.symm g₀) := by
    obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
    change c ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} g₀))).app
      (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm x)) = _
    rw [map_obj₀]
    rfl
  constructor
  · intro h
    rw [← hval (TopCat.toSSetObj₀Equiv.symm PUnit.unit), h]
    rfl
  · intro h
    funext s
    rw [hval s, h]
    rfl

end Cochains

/-! ### The bundle -/

/-- The action of `ℤ` on `ℝ` by translations. -/
local instance intAction : MulAction (Multiplicative ℤ) ℝ where
  smul g x := x + ((Multiplicative.toAdd g : ℤ) : ℝ)
  one_smul x := by
    change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x
    simp only [toAdd_one, Int.cast_zero, add_zero]
  mul_smul g h x := by
    change x + ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) =
      x + ((Multiplicative.toAdd h : ℤ) : ℝ) + ((Multiplicative.toAdd g : ℤ) : ℝ)
    simp only [toAdd_mul, Int.cast_add]
    ring

/-- An integer `g` acts on a real number `x` by the translation `x ↦ x + g`. -/
theorem smul_eq (g : Multiplicative ℤ) (x : ℝ) :
    g • x = x + ((Multiplicative.toAdd g : ℤ) : ℝ) :=
  rfl

local instance intContinuousSMul : ContinuousSMul (Multiplicative ℤ) ℝ := by
  refine ⟨?_⟩
  change Continuous fun p : Multiplicative ℤ × ℝ => p.2 + ((Multiplicative.toAdd p.1 : ℤ) : ℝ)
  exact continuous_snd.add
    ((continuous_of_discreteTopology (f := fun g : Multiplicative ℤ =>
      ((Multiplicative.toAdd g : ℤ) : ℝ))).comp continuous_fst)

/-- Two reals with the same image in `ℝ / ℤ` differ by an integer. -/
theorem exists_int_of_mk_eq {x y : ℝ}
    (h : Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) x = Quotient.mk _ y) :
    ∃ n : ℤ, y = x + n := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact ⟨-Multiplicative.toAdd g, by
    change y + ((Multiplicative.toAdd g : ℤ) : ℝ) = x at hg
    push_cast
    linarith⟩

/-- The orbit space `ℝ / ℤ` is compact: it is the image of the unit interval. -/
theorem compactSpace_quotient : CompactSpace (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)) := by
  refine ⟨?_⟩
  have hsurj : Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) '' Set.Icc 0 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun b => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep b
    exact ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, Quotient.sound
      ⟨Multiplicative.ofAdd (-⌊x⌋), by simp [smul_eq, Int.fract, sub_eq_add_neg]⟩⟩
  rw [← hsurj]
  exact isCompact_Icc.image continuous_quotient_mk'

/-- The orbit space `ℝ / ℤ` is Hausdorff. -/
theorem t2Space_quotient : T2Space (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)) := by
  rw [t2Space_iff_of_isOpenQuotientMap MulAction.isOpenQuotientMap_quotientMk]
  have : Set.ofPred (fun q : ℝ × ℝ =>
      Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) q.1 = Quotient.mk _ q.2) =
      (fun q : ℝ × ℝ => q.1 - q.2) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range, Quotient.eq,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨Multiplicative.toAdd g, by rw [← hg, smul_eq]; ring⟩
    · rintro ⟨n, hn⟩
      exact ⟨Multiplicative.ofAdd n, by rw [smul_eq, toAdd_ofAdd, hn]; ring⟩
  rw [this]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_fst.sub continuous_snd)

/-- Integer translation of `ℝ` is free. -/
theorem free_translation (g : Multiplicative ℤ) (x : ℝ) (h : g • x = x) : g = 1 := by
  rw [smul_eq] at h
  have h0 : ((Multiplicative.toAdd g : ℤ) : ℝ) = 0 := by linarith
  apply Multiplicative.toAdd.injective
  exact_mod_cast h0

/-- The orbit map of integer translation has local sections. -/
theorem exists_localSection_translation (b : Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)) :
    ∃ U : Set (Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ)), IsOpen U ∧ b ∈ U ∧
      ∃ s : U → ℝ, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep b
  let V : Set ℝ := Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)
  let mk : ℝ → Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ) := Quotient.mk _
  have hcont : Continuous (V.domRestrict mk) :=
    continuous_quotient_mk'.comp continuous_subtype_val
  have hopen : IsOpenMap (V.domRestrict mk) :=
    (isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := ℝ)).domRestrict isOpen_Ioo
  have hinj : Function.Injective (V.domRestrict mk) := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    obtain ⟨n, hn⟩ := exists_int_of_mk_eq h
    have h1 : (n : ℝ) < 1 := by
      have := hv.1; have := hw.2; linarith
    have h2 : (-1 : ℝ) < n := by
      have := hv.2; have := hw.1; linarith
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    have hn0 : n = 0 := by omega
    subst hn0
    exact Subtype.ext (by simpa using hn.symm)
  have he : Topology.IsOpenEmbedding (V.domRestrict mk) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  let φ := he.isEmbedding.toHomeomorph
  refine ⟨Set.range (V.domRestrict mk), he.isOpen_range,
    ⟨⟨x₀, by constructor <;> linarith⟩, rfl⟩, fun y => (φ.symm y).1,
    continuous_subtype_val.comp φ.symm.continuous, fun y => ?_⟩
  have := congrArg Subtype.val (φ.apply_symm_apply y)
  rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at this
  exact this

/-- Integer translation has a continuous translation function. -/
theorem exists_translation_translation : ∃ τ : {p : ℝ × ℝ //
    Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) p.1 = Quotient.mk _ p.2} → Multiplicative ℤ,
      Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  refine ⟨fun p => Multiplicative.ofAdd (round (p.1.2 - p.1.1)), ?_, fun p => ?_⟩
  · refine continuous_discrete_rng.mpr fun g => ?_
    have hW : IsOpen ((fun q : ℝ × ℝ => q.2 - q.1) ⁻¹'
        Set.Ioo (((Multiplicative.toAdd g : ℤ) : ℝ) - 1 / 2)
          (((Multiplicative.toAdd g : ℤ) : ℝ) + 1 / 2)) :=
      isOpen_Ioo.preimage (continuous_snd.sub continuous_fst)
    suffices hs : (fun p : {p : ℝ × ℝ // Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ)
        p.1 = Quotient.mk _ p.2} => Multiplicative.ofAdd (round (p.1.2 - p.1.1))) ⁻¹' {g} =
        (fun p : {p : ℝ × ℝ // Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ)
          p.1 = Quotient.mk _ p.2} => p.1) ⁻¹' ((fun q : ℝ × ℝ => q.2 - q.1) ⁻¹'
        Set.Ioo (((Multiplicative.toAdd g : ℤ) : ℝ) - 1 / 2)
          (((Multiplicative.toAdd g : ℤ) : ℝ) + 1 / 2)) by
      rw [hs]
      exact hW.preimage continuous_subtype_val
    ext ⟨⟨x, y⟩, hxy⟩
    obtain ⟨n, hn⟩ := exists_int_of_mk_eq hxy
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo]
    change y = x + n at hn
    rw [hn, add_sub_cancel_left, round_intCast]
    constructor
    · rintro rfl
      simp only [toAdd_ofAdd]
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h1' : (n : ℝ) - (Multiplicative.toAdd g : ℤ) < 1 := by linarith
      have h2' : (-1 : ℝ) < (n : ℝ) - (Multiplicative.toAdd g : ℤ) := by linarith
      have h1'' : n - Multiplicative.toAdd g < 1 := by exact_mod_cast h1'
      have h2'' : -1 < n - Multiplicative.toAdd g := by exact_mod_cast h2'
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd]
      omega
  · obtain ⟨n, hn⟩ := exists_int_of_mk_eq p.2
    change p.1.1 + ((Multiplicative.toAdd (Multiplicative.ofAdd (round (p.1.2 - p.1.1))) : ℤ) :
      ℝ) = p.1.2
    rw [toAdd_ofAdd, hn, add_sub_cancel_left, round_intCast]

/-- The universal principal `ℤ`-bundle `ℝ → ℝ / ℤ`. -/
abbrev intLineBundle : UniversalPrincipalBundle (Multiplicative ℤ) where
  E := ℝ
  free := free_translation
  isNumerable :=
    haveI := t2Space_quotient
    haveI := compactSpace_quotient
    .of_paracompactSpace free_translation exists_localSection_translation
      exists_translation_translation

/-- A point of the orbit of `e₀` has the same image in the base as `e₀`. -/
theorem proj_smul (g : Multiplicative ℤ) (e₀ : intLineBundle.E) :
    intLineBundle.proj (g • e₀ : intLineBundle.E) = intLineBundle.proj e₀ :=
  Quotient.sound (MulAction.mem_orbit e₀ g)

/-- The quotient map `ℝ → ℝ / ℤ` is a covering map. -/
theorem isCoveringMap_mk :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ)) := by
  have h : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ))
      (Multiplicative ℤ) :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun e => by
        refine ⟨Set.Ioo (e - 1 / 2) (e + 1 / 2), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
        rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
        change y + ((Multiplicative.toAdd g : ℤ) : ℝ) ∈ Set.Ioo (e - 1 / 2) (e + 1 / 2) at hy'
        obtain ⟨hy1, hy2⟩ := hy
        obtain ⟨hy1', hy2'⟩ := hy'
        have h1 : ((Multiplicative.toAdd g : ℤ) : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ) := by linarith
        have h1' : Multiplicative.toAdd g < 1 := by exact_mod_cast h1
        have h2' : -1 < Multiplicative.toAdd g := by exact_mod_cast h2
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd g = 0
        omega }
  exact h.isCoveringMap

/-- A singular `2`-simplex of the circle `ℝ / ℤ` lifts to the line. -/
theorem exists_lift_two
    (x : C(stdSimplex ℝ (Fin 3), Quotient (MulAction.orbitRel (Multiplicative ℤ) ℝ))) :
    ∃ F : C(stdSimplex ℝ (Fin 3), ℝ), ∀ z, Quotient.mk _ (F z) = x z := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, (stdSimplex.vertex (0 : Fin 3)).2⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
  obtain ⟨e, he⟩ := Quotient.exists_rep (x (stdSimplex.vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    isCoveringMap_mk.existsUnique_continuousMap_lifts x (stdSimplex.vertex 0) e he
  exact ⟨F, fun z => congr_fun hF z⟩

/-- The translation of the line by the integer `m`. -/
def shift (m : ℤ) : TopCat.of intLineBundle.E ⟶ TopCat.of intLineBundle.E :=
  TopCat.ofHom ⟨fun x : ℝ => x + m, continuous_id.add continuous_const⟩

/-- Two singular simplices of the line with the same image in the circle differ by an integer
translation. -/
theorem exists_shift {n : ℕ} (σ σ' : (TopCat.toSSet.obj (TopCat.of intLineBundle.E)) _⦋n⦌)
    (h : (TopCat.toSSet.map intLineBundle.proj).app _ σ =
      (TopCat.toSSet.map intLineBundle.proj).app _ σ') :
    ∃ m : ℤ, σ' = (TopCat.toSSet.map (shift m)).app _ σ := by
  let F := (TopCat.of intLineBundle.E).toSSetObjEquiv _ σ
  let F' := (TopCat.of intLineBundle.E).toSSetObjEquiv _ σ'
  have hp (z) : Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℝ) (F z) =
      Quotient.mk _ (F' z) :=
    DFunLike.congr_fun (congrArg (intLineBundle.base.toSSetObjEquiv _) h) z
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  obtain ⟨m, hm⟩ := exists_int_of_mk_eq (hp (stdSimplex.vertex 0))
  refine ⟨m, (TopCat.toSSetObjEquiv _ _).injective ?_⟩
  have hc : Continuous fun z => F z + (m : ℝ) := F.continuous.add continuous_const
  have heq := isCoveringMap_mk.eq_of_comp_eq F'.continuous hc
    (funext fun z => by
      change Quotient.mk _ (F' z) = Quotient.mk _ (F z + (m : ℝ))
      rw [← hp z]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr
        ⟨Multiplicative.ofAdd (-m), by
          change F z + (m : ℝ) + ((Multiplicative.toAdd (Multiplicative.ofAdd (-m)) : ℤ) : ℝ) =
            F z
          simp only [toAdd_ofAdd, Int.cast_neg, add_neg_cancel_right]⟩))
    (stdSimplex.vertex 0) hm
  ext z
  exact congr_fun heq z

/-! ### The floor cochain and the winding cocycle -/

/-- The floor cochain `β(x) = ⌊x - e₀⌋` on the line. -/
def beta (e₀ : intLineBundle.E) : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0 :=
  fun s => ⌊(TopCat.toSSetObj₀Equiv s : ℝ) - e₀⌋

/-- The floor cochain at the translate by the integer `m` of a singular `0`-simplex of the line is
its value at the simplex plus `m`. -/
theorem beta_shift (e₀ : intLineBundle.E) (m : ℤ)
    (s : (TopCat.toSSet.obj (TopCat.of intLineBundle.E)) _⦋0⦌) :
    beta e₀ ((TopCat.toSSet.map (shift m)).app _ s) = beta e₀ s + m := by
  change ⌊(TopCat.toSSetObj₀Equiv s : ℝ) + m - e₀⌋ = _
  rw [add_sub_right_comm, Int.floor_add_intCast]
  rfl

/-- On the orbit of `e₀` the floor cochain is the identity function of `ℤ`. -/
theorem beta_smul (e₀ : intLineBundle.E) (g : Multiplicative ℤ) :
    beta e₀ (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) = Multiplicative.toAdd g := by
  change ⌊(e₀ : ℝ) + ((Multiplicative.toAdd g : ℤ) : ℝ) - e₀⌋ = _
  rw [add_sub_cancel_left, Int.floor_intCast]

/-- The coboundary of the floor cochain takes the same value at a singular `1`-simplex of the line
and at its translate by an integer. -/
theorem coboundary_beta_shift (e₀ : intLineBundle.E) (m : ℤ)
    (σ : (TopCat.toSSet.obj (TopCat.of intLineBundle.E)) _⦋1⦌) :
    (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 (beta e₀)
        ((TopCat.toSSet.map (shift m)).app _ σ) =
      (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 (beta e₀) σ := by
  rw [coboundary_zero_apply, coboundary_zero_apply,
    ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, beta_shift, beta_shift]
  ring

open Classical in
/-- The winding cochain `ω` on the circle: on a singular `1`-simplex `τ` it is the increase of
`⌊· - e₀⌋` along a lift of `τ` to the line. -/
def omega (e₀ : intLineBundle.E) : intLineBundle.base.SimplexCochain ℤ 1 := fun τ =>
  if h : ∃ σ, (TopCat.toSSet.map intLineBundle.proj).app _ σ = τ then
    (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 (beta e₀) h.choose
  else 0

/-- The winding cochain at the image in the circle of a singular `1`-simplex of the line is the
coboundary of the floor cochain at that simplex. -/
theorem omega_proj (e₀ : intLineBundle.E)
    (σ : (TopCat.toSSet.obj (TopCat.of intLineBundle.E)) _⦋1⦌) :
    omega e₀ ((TopCat.toSSet.map intLineBundle.proj).app _ σ) =
      (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 (beta e₀) σ := by
  have h : ∃ σ', (TopCat.toSSet.map intLineBundle.proj).app _ σ' =
      (TopCat.toSSet.map intLineBundle.proj).app _ σ := ⟨σ, rfl⟩
  rw [omega, dif_pos h]
  obtain ⟨m, hm⟩ := exists_shift _ _ h.choose_spec
  exact (coboundary_beta_shift e₀ m h.choose).symm.trans (congrArg _ hm.symm)

/-- The winding cochain pulls back to the coboundary of the floor cochain: `π^* ω = δ β`. -/
theorem pullCochain_omega (e₀ : intLineBundle.E) :
    TopCat.pullCochain ℤ intLineBundle.proj 1 (omega e₀) =
      (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 (beta e₀) :=
  funext fun σ => omega_proj e₀ σ

/-- The winding cochain is a cocycle. -/
theorem omega_mem (e₀ : intLineBundle.E) : omega e₀ ∈ intLineBundle.base.singularCocycles ℤ 1 := by
  refine AddMonoidHom.mem_ker.mpr (funext fun θ => ?_)
  obtain ⟨F, hF⟩ := exists_lift_two (intLineBundle.base.toSSetObjEquiv _ θ)
  let Θ := ((TopCat.of intLineBundle.E).toSSetObjEquiv (op ⦋2⦌)).symm F
  have hΘ : (TopCat.toSSet.map intLineBundle.proj).app _ Θ = θ := by
    apply (intLineBundle.base.toSSetObjEquiv _).injective
    ext z
    exact hF z
  change ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
    omega e₀ ((TopCat.toSSet.obj intLineBundle.base).δ i θ) = 0
  rw [← hΘ, ← coboundary_coboundary_zero ℤ _ (beta e₀) Θ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← SSet.δ_naturality_apply]
  exact congrArg _ (omega_proj e₀ _)

/-- The winding cocycle. -/
def omegaCocycle (e₀ : intLineBundle.E) : intLineBundle.base.singularCocycles ℤ 1 :=
  ⟨omega e₀, omega_mem e₀⟩

/-- If `δ β' = π^* ω'` for a cochain `ω'` on the circle, then `β'` is affine along the orbit of
`e₀`: its increase from `m + e₀` to `(m + n) + e₀` does not depend on `m`. -/
theorem orbit_add_sub (e₀ : intLineBundle.E) (ω' : intLineBundle.base.SimplexCochain ℤ 1)
    (β' : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0)
    (hδ : (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 β' =
      TopCat.pullCochain ℤ intLineBundle.proj 1 ω') (g h : Multiplicative ℤ) :
    β' (TopCat.toSSetObj₀Equiv.symm ((h * g) • e₀ : intLineBundle.E)) -
        β' (TopCat.toSSetObj₀Equiv.symm (h • e₀ : intLineBundle.E)) =
      β' (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) -
        β' (TopCat.toSSetObj₀Equiv.symm e₀) := by
  let E : TopCat.{0} := TopCat.of intLineBundle.E
  let γ : E.Path e₀ (g • e₀ : intLineBundle.E) :=
    TopCat.pathEquiv.symm (PathConnectedSpace.somePath _ _)
  let p : (TopCat.toSSet.obj E) _⦋1⦌ := TopCat.toSSetObj₁Equiv.symm γ.hom
  have hp0 : (TopCat.toSSet.obj E).δ 0 p =
      TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E) := by
    simp only [p, TopCat.δ_zero_toSSetObj₁Equiv.symm]
    exact congrArg _ γ.hom₁
  have hp1 : (TopCat.toSSet.obj E).δ 1 p = TopCat.toSSetObj₀Equiv.symm e₀ := by
    simp only [p, TopCat.δ_one_toSSetObj₁Equiv.symm]
    exact congrArg _ γ.hom₀
  let t : E ⟶ E := TopCat.ofHom ⟨fun x => h • x, continuous_const_smul h⟩
  have ht : t ≫ intLineBundle.proj = intLineBundle.proj := by
    ext x
    exact Quotient.sound (MulAction.mem_orbit x h)
  let q := (TopCat.toSSet.map t).app (op ⦋1⦌) p
  have hq (i : Fin 2) : (TopCat.toSSet.obj E).δ i q =
      (TopCat.toSSet.map t).app (op ⦋0⦌) ((TopCat.toSSet.obj E).δ i p) :=
    (SSet.δ_naturality_apply (TopCat.toSSet.map t) i p).symm
  have hsame : TopCat.pullCochain ℤ intLineBundle.proj 1 ω' q =
      TopCat.pullCochain ℤ intLineBundle.proj 1 ω' p := by
    change ω' ((TopCat.toSSet.map intLineBundle.proj).app (op ⦋1⦌)
      ((TopCat.toSSet.map t).app (op ⦋1⦌) p)) = _
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ht]
    rfl
  have hδp := congr_fun hδ p
  have hδq := congr_fun hδ q
  rw [coboundary_zero_apply, hp0, hp1] at hδp
  rw [coboundary_zero_apply, hq 0, hq 1, hp0, hp1, map_obj₀, map_obj₀, hsame, ← hδp] at hδq
  have e1 : (t (g • e₀ : intLineBundle.E) : intLineBundle.E) = (h * g) • e₀ :=
    (mul_smul h g e₀).symm
  have e0 : (t e₀ : intLineBundle.E) = h • e₀ := rfl
  rw [e1, e0] at hδq
  exact hδq

/-- If `δ β' = π^* ω'` with `ω'` a cocycle cohomologous to the winding cocycle, then on the orbit
of `e₀` the cochain `β'` is the identity function of `ℤ` plus a constant. -/
theorem exists_orbit_eq_add (e₀ : intLineBundle.E) (ω' : intLineBundle.base.singularCocycles ℤ 1)
    (hω' : (QuotientAddGroup.mk ω' : intLineBundle.base.singularCohomology ℤ 1) =
      QuotientAddGroup.mk (omegaCocycle e₀))
    (β' : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0)
    (hδ : (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 β' =
      TopCat.pullCochain ℤ intLineBundle.proj 1 ω') :
    ∃ c : ℤ, ∀ g : Multiplicative ℤ,
      β' (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) = Multiplicative.toAdd g + c := by
  obtain ⟨α, hα⟩ := exists_sub_eq_coboundary ℤ _ _ _ hω'.symm
  let γ : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0 :=
    β' - beta e₀ - TopCat.pullCochain ℤ intLineBundle.proj 0 α
  have hγ : (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 γ = 0 := by
    change (TopCat.of intLineBundle.E).singularCoboundary ℤ 0
      (β' - beta e₀ - TopCat.pullCochain ℤ intLineBundle.proj 0 α) = 0
    rw [map_sub, map_sub, hδ, ← pullCochain_omega, ← pullCochain_coboundary, hα]
    funext σ
    change (omega e₀ + intLineBundle.base.singularCoboundary ℤ 0 α) _ - omega e₀ _ -
      intLineBundle.base.singularCoboundary ℤ 0 α _ = 0
    rw [Pi.add_apply]
    abel
  refine ⟨γ (TopCat.toSSetObj₀Equiv.symm e₀) +
    α (TopCat.toSSetObj₀Equiv.symm (intLineBundle.proj e₀)), fun g => ?_⟩
  have h1 := apply_eq_of_coboundary_eq_zero ℤ γ hγ (g • e₀ : intLineBundle.E) e₀
  have h2 : γ (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) =
      β' (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) -
        beta e₀ (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) -
        α ((TopCat.toSSet.map intLineBundle.proj).app (op ⦋0⦌)
          (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E))) := rfl
  rw [map_obj₀, proj_smul, beta_smul] at h2
  rw [← h1, h2]
  ring

/-- If `δ β' = π^* ω'` with `ω'` a cocycle cohomologous to `0`, then `β'` is constant on the orbit
of `e₀`. -/
theorem exists_orbit_eq_const (e₀ : intLineBundle.E) (ω' : intLineBundle.base.singularCocycles ℤ 1)
    (hω' : (QuotientAddGroup.mk ω' : intLineBundle.base.singularCohomology ℤ 1) = 0)
    (β' : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0)
    (hδ : (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 β' =
      TopCat.pullCochain ℤ intLineBundle.proj 1 ω') :
    ∃ c : ℤ, ∀ g : Multiplicative ℤ,
      β' (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) = c := by
  obtain ⟨c, hc⟩ := exists_orbit_eq_add e₀ (ω' + omegaCocycle e₀)
    (by rw [QuotientAddGroup.mk_add, hω', zero_add]) (β' + beta e₀)
    (by rw [map_add, hδ, ← pullCochain_omega]; rfl)
  refine ⟨c, fun g => ?_⟩
  have h := hc g
  rw [Pi.add_apply, beta_smul] at h
  omega

/-! ### Classes in `H⁰(ℤ; ℤ)` -/

/-- The `0`-cochain `n ↦ n + c` on the discrete group `ℤ`. -/
def affineCochain (c : ℤ) : (TopCat.of (Multiplicative ℤ)).SimplexCochain ℤ 0 :=
  fun s => (Multiplicative.toAdd (TopCat.toSSetObj₀Equiv s : Multiplicative ℤ) : ℤ) + c

/-- The class in `H⁰(ℤ; ℤ)` of the function `n ↦ n + c`. -/
def affineClass (c : ℤ) : (TopCat.of (Multiplicative ℤ)).singularCohomology ℤ 0 :=
  QuotientAddGroup.mk ⟨affineCochain c, mem_cocycles_of_discrete ℤ _⟩

/-- The class in `H⁰(ℤ; ℤ)` of the constant function `c`. -/
def constClass (c : ℤ) : (TopCat.of (Multiplicative ℤ)).singularCohomology ℤ 0 :=
  QuotientAddGroup.mk ⟨fun _ => c, mem_cocycles_of_discrete ℤ _⟩

/-- The indicator function of the neutral element of `ℤ`, as a `0`-cochain. -/
def indicator : (TopCat.of (Multiplicative ℤ)).SimplexCochain ℤ 0 := fun σ =>
  if TopCat.toSSetObj₀Equiv σ = 1 then 1 else 0

/-- The class in `H⁰(ℤ; ℤ)` of the indicator function of the neutral element. -/
def classIndicator : (TopCat.of (Multiplicative ℤ)).singularCohomology ℤ 0 :=
  QuotientAddGroup.mk ⟨indicator, mem_cocycles_of_discrete ℤ indicator⟩

/-- The classes in `H⁰(ℤ; ℤ)` of the functions `n ↦ n + c` differ for different integers `c`. -/
theorem affineClass_injective : Function.Injective affineClass := fun c c' h => by
  have := congrArg Subtype.val (eq_of_mk_eq ℤ _ _ _ h)
  have h1 := congr_fun this (TopCat.toSSetObj₀Equiv.symm (1 : Multiplicative ℤ))
  simpa only [affineCochain, Equiv.apply_symm_apply, toAdd_one, zero_add] using h1

/-- The class in `H⁰(ℤ; ℤ)` of the function `n ↦ n + c` is not zero. -/
theorem affineClass_ne_zero (c : ℤ) : affineClass c ≠ 0 := by
  intro h
  have := congrArg Subtype.val
    (eq_of_mk_eq ℤ _ _ 0 (h.trans (QuotientAddGroup.mk_zero _).symm))
  have h0 := congr_fun this (TopCat.toSSetObj₀Equiv.symm (Multiplicative.ofAdd (0 : ℤ)))
  have h1 := congr_fun this (TopCat.toSSetObj₀Equiv.symm (Multiplicative.ofAdd (1 : ℤ)))
  change (0 : ℤ) + c = 0 at h0
  change (1 : ℤ) + c = 0 at h1
  omega

/-- The classes in `H⁰(ℤ; ℤ)` of the constant functions are different for different constants. -/
theorem constClass_injective : Function.Injective constClass := fun c c' h => by
  have := congrArg Subtype.val (eq_of_mk_eq ℤ _ _ _ h)
  exact congr_fun this (TopCat.toSSetObj₀Equiv.symm (1 : Multiplicative ℤ))

/-! ### Restriction to the fibre

The fibre over the image of `e₀` is the orbit of `e₀`; it is parametrised by any map
`f : ℤ → ℝ` with `f g = g⁻¹ • e₀`, the point `e₀ · g` of the right action. -/

section Fibre

variable (e₀ : intLineBundle.E)
  (f : TopCat.of (Multiplicative ℤ) ⟶ TopCat.of intLineBundle.E)
  (hf : ∀ g : Multiplicative ℤ, (f g : intLineBundle.E) = g⁻¹ • e₀)

include hf

/-- The restriction of a `0`-cochain to the orbit of `e₀`. -/
theorem pullCochain_orbit (β' : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0)
    (g : Multiplicative ℤ) :
    TopCat.pullCochain ℤ f 0 β' (TopCat.toSSetObj₀Equiv.symm g) =
      β' (TopCat.toSSetObj₀Equiv.symm (g⁻¹ • e₀ : intLineBundle.E)) := by
  change β' ((TopCat.toSSet.map f).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm g)) = _
  rw [map_obj₀, hf]

/-- The floor cochain plus a constant `-c` restricts to the function `n ↦ -(n + c)` on the
orbit. -/
theorem pullCochain_beta_add (c : ℤ) :
    TopCat.pullCochain ℤ f 0 (beta e₀ + fun _ => -c) = -affineCochain c := by
  funext s
  obtain ⟨g, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  rw [pullCochain_orbit e₀ f hf, Pi.add_apply, beta_smul, Pi.neg_apply, affineCochain,
    Equiv.apply_symm_apply, toAdd_inv, neg_add]

/-- If `δ β' = π^* ω'` with `ω'` cohomologous to the winding cocycle, the restriction of `β'` to
the orbit is the function `n ↦ -(n + c)` for some `c`. -/
theorem exists_pullCochain_eq_affineCochain (ω' : intLineBundle.base.singularCocycles ℤ 1)
    (hω' : (QuotientAddGroup.mk ω' : intLineBundle.base.singularCohomology ℤ 1) =
      QuotientAddGroup.mk (omegaCocycle e₀))
    (β' : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0)
    (hδ : (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 β' =
      TopCat.pullCochain ℤ intLineBundle.proj 1 ω') :
    ∃ c : ℤ, TopCat.pullCochain ℤ f 0 β' = -affineCochain c := by
  obtain ⟨c, hc⟩ := exists_orbit_eq_add e₀ ω' hω' β' hδ
  refine ⟨-c, funext fun s => ?_⟩
  obtain ⟨g, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  rw [pullCochain_orbit e₀ f hf, hc, Pi.neg_apply, affineCochain, Equiv.apply_symm_apply,
    toAdd_inv, neg_add, neg_neg]

/-- If `δ β' = π^* ω'` with `ω'` cohomologous to `0`, the restriction of `β'` to the orbit is
constant. -/
theorem exists_pullCochain_eq_const (ω' : intLineBundle.base.singularCocycles ℤ 1)
    (hω' : (QuotientAddGroup.mk ω' : intLineBundle.base.singularCohomology ℤ 1) = 0)
    (β' : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0)
    (hδ : (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 β' =
      TopCat.pullCochain ℤ intLineBundle.proj 1 ω') :
    ∃ c : ℤ, TopCat.pullCochain ℤ f 0 β' = fun _ => c := by
  obtain ⟨c, hc⟩ := exists_orbit_eq_const e₀ ω' hω' β' hδ
  refine ⟨c, funext fun s => ?_⟩
  obtain ⟨g, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  rw [pullCochain_orbit e₀ f hf, hc]

/-- If `δ β'` is pulled back from the circle, the restriction of `β'` to the orbit is not the
indicator function of the neutral element: it is affine. -/
theorem pullCochain_ne_indicator (ω' : intLineBundle.base.SimplexCochain ℤ 1)
    (β' : (TopCat.of intLineBundle.E).SimplexCochain ℤ 0)
    (hδ : (TopCat.of intLineBundle.E).singularCoboundary ℤ 0 β' =
      TopCat.pullCochain ℤ intLineBundle.proj 1 ω') :
    TopCat.pullCochain ℤ f 0 β' ≠ indicator := by
  intro h
  have key := orbit_add_sub e₀ ω' β' hδ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have hv (g : Multiplicative ℤ) : β' (TopCat.toSSetObj₀Equiv.symm (g • e₀ : intLineBundle.E)) =
      indicator (TopCat.toSSetObj₀Equiv.symm g⁻¹) := by
    rw [← h, pullCochain_orbit e₀ f hf, inv_inv]
  have e0 : β' (TopCat.toSSetObj₀Equiv.symm e₀) =
      indicator (TopCat.toSSetObj₀Equiv.symm (1 : Multiplicative ℤ)⁻¹) := by
    rw [← hv, one_smul]
  rw [e0, hv, hv] at key
  simp only [indicator, Equiv.apply_symm_apply] at key
  revert key
  decide

end Fibre

/-- The function `n ↦ n + c` is not constant. -/
theorem affineCochain_ne_const (c c' : ℤ) : affineCochain c ≠ fun _ => c' := by
  intro h
  have h0 := congr_fun h (TopCat.toSSetObj₀Equiv.symm (Multiplicative.ofAdd (0 : ℤ)))
  have h1 := congr_fun h (TopCat.toSSetObj₀Equiv.symm (Multiplicative.ofAdd (1 : ℤ)))
  change (0 : ℤ) + c = c' at h0
  change (1 : ℤ) + c = c' at h1
  omega

/-- The class in `H⁰(ℤ; ℤ)` of the function `n ↦ n + c` is not the class of a constant function. -/
theorem affineClass_ne_constClass (c c' : ℤ) : affineClass c ≠ constClass c' := fun h =>
  affineCochain_ne_const c c' (congrArg Subtype.val (eq_of_mk_eq ℤ _ _ _ h))

/-- The class in `H⁰(ℤ; ℤ)` of the constant function `0` is zero. -/
theorem constClass_zero : constClass 0 = 0 := rfl

end IntegerLineBundle

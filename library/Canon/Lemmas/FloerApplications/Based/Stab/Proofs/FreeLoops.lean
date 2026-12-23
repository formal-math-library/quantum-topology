/-
Lemmas only: values of paths in the free group of a punctured surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiskFilling
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.FreeInvolutions
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PuncturedSurface

/-!
# Loops of a surface without finitely many points

A closed surface without finitely many points has a free fundamental group.  Every path has a
value there, multiplicative along composition and faithful among the paths with the same ends.
A relation between powers of two loops that a conjugation carries to another one determines the
conjugating element, when a map to the circle turns along the first loop and not along that
element.

## Main results

* `FarFloer.Based.OneCircle.conjugator_eq_one`: the conjugating element.
* `FarFloer.Based.OneCircle.isFreeGroup_compl`: the group is free.
* `FarFloer.Based.OneCircle.pathValue_trans`, `pathValue_injective`: the values.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FloerAnalysis
open scoped Real unitInterval

noncomputable section

namespace FarFloer.Based.OneCircle

section Groups

variable {G H : Type*} [Group G] [IsFreeGroup G] [CommGroup H] [IsMulTorsionFree H]

/-- A free group is torsion free. -/
theorem isMulTorsionFree : IsMulTorsionFree G :=
  (IsFreeGroup.toFreeGroup G).injective.isMulTorsionFree (IsFreeGroup.toFreeGroup G).toMonoidHom

/-- **The conjugating element.**  If `a ^ m = b ^ n` and `c` conjugates a power of `b` into a
power of `a`, and a homomorphism to a torsion free commutative group sees `a` and not `c`, then
`c` is trivial. -/
theorem conjugator_eq_one (h : G →* H) {a b c : G} {m n m' n' : ℤ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    (ha : h a ≠ 1) (hc : h c = 1) (hab : a ^ m = b ^ n)
    (hconj : a ^ m' = c * b ^ n' * c⁻¹) : c = 1 := by
  have ha1 : a ≠ 1 := fun e => ha (by rw [e, map_one])
  obtain ⟨z, ⟨l, hl⟩, hz⟩ := IsFreeGroup.exists_forall_commute_zpow ha1
  obtain ⟨i, hi⟩ := hz b m hm (hab ▸ Commute.self_zpow b n)
  have hzh : h z ≠ 1 := fun e => ha (by rw [← hl, map_zpow, e, one_zpow])
  have e : h z ^ (l * m') = h z ^ (i * n') := by
    have := congrArg h hconj
    rw [map_mul, map_mul, map_inv, hc, one_mul, inv_one, mul_one, ← hl, ← hi, ← zpow_mul,
      ← zpow_mul] at this
    simpa only [map_zpow] using this
  have hlm : l * m' = i * n' := by
    by_contra hne
    exact hzh ((IsMulTorsionFree.zpow_eq_one_iff_left (sub_ne_zero.2 hne)).1
      (by rw [zpow_sub, e, mul_inv_cancel]))
  have hcomm : Commute c (a ^ m') := by
    have hb : b ^ n' = a ^ m' := by rw [← hl, ← hi, ← zpow_mul, ← zpow_mul, hlm]
    rw [hb] at hconj
    exact eq_mul_inv_iff_mul_eq.1 hconj |>.symm
  obtain ⟨k, rfl⟩ := hz c m' hm' hcomm
  rw [map_zpow] at hc
  by_cases hk : k = 0
  · rw [hk, zpow_zero]
  · exact absurd ((IsMulTorsionFree.zpow_eq_one_iff_left hk).1 hc) hzh

end Groups

/-- A connected surface without finitely many points is path connected, if any is left. -/
theorem pathConnectedSpace_compl {S : Type} [TopologicalSpace S] [T1Space S] [ConnectedSpace S]
    [ChartedSpace ℂ S] (P : Finset S) [Nonempty ↥((P : Set S)ᶜ)] :
    PathConnectedSpace ↥((P : Set S)ᶜ) := by
  let U : TopologicalSpace.Opens S := ⟨(P : Set S)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  have hc : IsPreconnected ((P : Set S)ᶜ) := by
    rw [compl_eq_univ_sdiff]
    exact Port.isPreconnected_diff_finite (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
      isOpen_univ isPreconnected_univ P.finite_toSet
  have : ConnectedSpace ↥((P : Set S)ᶜ) := isConnected_iff_connectedSpace.1
    ⟨⟨(Classical.arbitrary ↥((P : Set S)ᶜ) : S), Subtype.coe_prop _⟩, hc⟩
  have : LocallyPathConnectedSpace ↥((P : Set S)ᶜ) :=
    ChartedSpace.locallyPathConnectedSpace ℂ U
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- A closed surface modelled on the plane without finitely many points has a free group. -/
theorem isFreeGroup_compl {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace ℂ S] (P : Finset S) (hP : P.Nonempty)
    (x : ↥((P : Set S)ᶜ)) : IsFreeGroup (FundamentalGroup ↥((P : Set S)ᶜ) x) := by
  let _ : ChartedSpace Manifold3.SeifertIsotopy.Plane ℂ :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
      rfl
  let _ : ChartedSpace Manifold3.SeifertIsotopy.Plane S :=
    ChartedSpace.comp Manifold3.SeifertIsotopy.Plane ℂ S
  exact Manifold3.SeifertIsotopy.isFreeGroup_compl_finset P hP x

section Values

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (p : X)

/-- The value of a path at `p`: the inverse of its class closed up by chosen classes, so that
values multiply in the order of composition. -/
def pathValue {x y : X} (γ : Path x y) : FundamentalGroup X p :=
  (PathHomotopy.closeUp p (.mk γ))⁻¹

/-- The values multiply along composition. -/
theorem pathValue_trans {x y z : X} (γ : Path x y) (δ : Path y z) :
    pathValue p (γ.trans δ) = pathValue p γ * pathValue p δ := by
  rw [pathValue, pathValue, pathValue, ← mul_inv_rev, inv_inj, FundamentalGroup.mul_def]
  change ((PathHomotopy.ray p x).trans (Path.Homotopic.Quotient.mk (γ.trans δ))).trans
      (PathHomotopy.ray p z).symm =
    (((PathHomotopy.ray p x).trans (.mk γ)).trans (PathHomotopy.ray p y).symm).trans
      (((PathHomotopy.ray p y).trans (.mk δ)).trans (PathHomotopy.ray p z).symm)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (PathHomotopy.ray p y).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Homotopic paths have equal values. -/
theorem pathValue_homotopic {x y : X} {γ δ : Path x y} (h : γ.Homotopic δ) :
    pathValue p γ = pathValue p δ := by
  rw [pathValue, pathValue, Path.Homotopic.Quotient.eq.2 h]

/-- Paths with the same points have equal values. -/
theorem pathValue_congr {x y x' y' : X} (γ : Path x y) (δ : Path x' y') (h : ∀ t, γ t = δ t) :
    pathValue p γ = pathValue p δ := by
  obtain rfl : x = x' := by rw [← γ.source, h, δ.source]
  obtain rfl : y = y' := by rw [← γ.target, h, δ.target]
  rw [show γ = δ from Path.ext (funext h)]

/-- **Values tell paths with the same ends apart.** -/
theorem pathValue_injective {x y : X} {γ δ : Path x y} (h : pathValue p γ = pathValue p δ) :
    γ.Homotopic δ := by
  rw [pathValue, pathValue, inv_inj] at h
  replace h : ((PathHomotopy.ray p x).trans (.mk γ)).trans (PathHomotopy.ray p y).symm =
    ((PathHomotopy.ray p x).trans (.mk δ)).trans (PathHomotopy.ray p y).symm := h
  have h2 := congrArg (fun q => ((PathHomotopy.ray p x).symm.trans q).trans
    (PathHomotopy.ray p y)) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h2
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h2
  exact Path.Homotopic.Quotient.exact h2

/-- The reversed path has the inverse value. -/
theorem pathValue_symm {x y : X} (γ : Path x y) :
    pathValue p γ.symm = (pathValue p γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h0 : pathValue p (Path.refl x) = 1 := by
    have h := pathValue_trans p (Path.refl x) (Path.refl x)
    rw [pathValue_homotopic p ⟨Path.Homotopy.reflTrans (Path.refl x)⟩] at h
    exact (mul_eq_left.1 h.symm)
  rw [← pathValue_trans, pathValue_homotopic p ⟨(Path.Homotopy.reflTransSymm γ).symm⟩, h0]

variable (u : C(X, Circle))

/-- The turns of `u` along loops, as a homomorphism. -/
def turnHom : FundamentalGroup X p →* Multiplicative ℝ where
  toFun q := Multiplicative.ofAdd (Quotient.liftOn (q : Path.Homotopic.Quotient p p)
    (Circle.displacement u) fun _ _ h => Circle.displacement_homotopic u h)
  map_one' := by
    show Multiplicative.ofAdd (Circle.displacement u (Path.refl p)) = 1
    rw [Circle.displacement_eq u (Path.refl p) (ContinuousMap.const _ (Complex.arg (u p)))
      fun _ => by simp [Circle.exp_arg]]
    simp
  map_mul' q r := by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
    show Multiplicative.ofAdd (Circle.displacement u (δ.trans γ)) = _
    rw [Circle.displacement_trans, add_comm, ofAdd_add]
    rfl

/-- On two consecutive paths that close up the homomorphism gives minus their turns. -/
theorem turnHom_pathValue_mul {x y : X} (γ : Path x y) (δ : Path y x) :
    turnHom p u (pathValue p γ * pathValue p δ) =
      Multiplicative.ofAdd (-(Circle.displacement u γ + Circle.displacement u δ)) := by
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective (PathHomotopy.ray p x)
  rw [← pathValue_trans, pathValue, map_inv]
  show (turnHom p u (FundamentalGroup.fromPath (((PathHomotopy.ray p x).trans
    (.mk (γ.trans δ))).trans (PathHomotopy.ray p x).symm)))⁻¹ = _
  rw [← hr, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, ← Circle.displacement_trans]
  show (Multiplicative.ofAdd (Circle.displacement u _))⁻¹ = _
  rw [Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm, ofAdd_neg]
  congr 2
  ring

omit [PathConnectedSpace X] in
/-- The turns along a loop are whole. -/
theorem exists_int_turnHom (g : FundamentalGroup X p) :
    ∃ k : ℤ, turnHom p u g = Multiplicative.ofAdd (k : ℝ) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨L, hL⟩ := Circle.exists_angle u γ
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L 1) = Circle.exp (L 0) by
    rw [hL, hL, γ.source, γ.target])
  refine ⟨k, ?_⟩
  show Multiplicative.ofAdd (Circle.displacement u γ) = _
  rw [Circle.displacement_eq u γ L hL, hk, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (by positivity)]

end Values

end FarFloer.Based.OneCircle

end

import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.StableHomotopy.EquivariantSmash
import Canon.AlgebraicTopology.StableHomotopy.SignTwistedMadsenTillmann
import Canon.Geometry.Manifold.Instances.Grassmannian.Stable
import Canon.Topology.FiberBundle.Principal
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Equivariant Thom spectra

A map `W : B → BO` has homotopy pullbacks `B_n` along the maps `BO_n → BO`, with maps
`W_n : B_n → BO_n`, that is, with bundles of rank `n`. A principal `G`-bundle `P` over `B` pulls
back to the `B_n`; on the total spaces `X_n` of these pullbacks the bundles become
`G`-equivariant, so their Thom spaces form a naive `G`-spectrum.

## Main definitions

* `GSpectrum.sphereSmash d X`: the `G`-spectrum `S^d ∧ X` for an integer `d`.
* `VirtualBundleTower.equivariantThomSpectrum W P d`: the equivariant Thom spectrum of the map
  `(d, W) : B → ℤ × BO` and the principal bundle `P`.
-/

universe u

open CategoryTheory Grassmannian MulOpposite
open scoped unitInterval

noncomputable section

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The desuspension `S⁻¹ ∧ X` of a naive `G`-spectrum by a shift of degrees: a point in degree `0`
and the `G`-space `X_n` in degree `n + 1`. -/
def desuspension (X : GSpectrum.{u} G) : GSpectrum.{u} G where
  toSequentialSpectrum := X.toSequentialSpectrum.desuspension
  act := fun
    | 0, _ => id
    | n + 1, g => X.act n g
  act_one := fun
    | 0, _ => rfl
    | n + 1, x => X.act_one n x
  act_mul := fun
    | 0, _, _, _ => rfl
    | n + 1, g, h, x => X.act_mul n g h x
  continuous_act := fun
    | 0 => continuous_snd
    | n + 1 => X.continuous_act n
  act_base := fun
    | 0, _ => rfl
    | n + 1, g => X.act_base n g
  act_structMap := fun
    | 0, g, _, _ => X.act_base 0 g
    | n + 1, g, t, x => X.act_structMap n g t x

/-- The naive `G`-spectrum `S^d ∧ X` for an integer `d`, with the trivial action on the sphere: the
`d`-fold suspension, or desuspension for negative `d`. -/
def sphereSmash [LocallyCompactSpace G] : ℤ → GSpectrum.{u} G → GSpectrum.{u} G
  | .ofNat k => suspension^[k]
  | .negSucc k => desuspension^[k + 1]

end GSpectrum

namespace VirtualBundleTower

/-- The map `BO_n → BO` from the Grassmannian of the `n`-dimensional subspaces of `ℝ^∞`. -/
def ofBO (n : ℕ) : C(BO n, StableGrassmannian) :=
  ⟨fun ℓ => Quot.mk _ ⟨n, ℓ⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

theorem continuous_shiftUp : Continuous RealInfinity.shiftUp :=
  continuous_iSup_dom.2 fun k => continuous_coinduced_dom.2
    (LinearMap.continuous_on_pi (RealInfinity.shiftUp.comp (RealInfty.extendByZero k)))

@[fun_prop]
theorem continuous_stabilize (n : ℕ) : Continuous (stabilize (n := n)) := by
  have h (v : StiefelManifold ℝ RealInfinity n) : Submodule.span ℝ (Set.range
      (Fin.cons (RealInfinity.unitVector 0) (RealInfinity.shiftUp ∘ v.1) : Fin (n + 1) → _)) =
      (stabilize v.span).1 := by
    rw [Fin.range_cons, Submodule.span_insert, Set.range_comp, ← Submodule.map_span]
    rfl
  let f (v : StiefelManifold ℝ RealInfinity n) : StiefelManifold ℝ RealInfinity (n + 1) :=
    ⟨Fin.cons (RealInfinity.unitVector 0) (RealInfinity.shiftUp ∘ v.1), by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h, Fintype.card_fin]
      exact (Module.finrank_eq_of_rank_eq (stabilize v.span).2).symm⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_pi (Fin.cases continuous_const
    fun i => continuous_shiftUp.comp ((continuous_apply i).comp continuous_subtype_val))) _
  exact continuous_coinduced_dom.2 ((continuous_coinduced_rng.comp hf).congr fun v =>
    Subtype.ext (h v))

variable {B : Type u} [TopologicalSpace B] (W : C(B, StableGrassmannian))
  {G : Type u} [Group G] [TopologicalSpace G] (P : PrincipalBundle.{u} G B)

/-- The total space `X_n` of the pullback of the principal bundle `P` to the homotopy pullback
`B_n` of `W : B → BO` along `BO_n → BO`: the pairs of a point of `B_n` and a point of `P` over its
image in `B`. -/
abbrev PrincipalPullback (n : ℕ) : Type u :=
  {x : W.HomotopyPullback (ofBO n) × P.E // x.1.1.2.1 = P.proj x.2}

variable {W P} in
/-- The map `X_n → X_{n+1}` over `BO_n → BO_{n+1}`. -/
def stabilise {n : ℕ} (x : PrincipalPullback W P n) : PrincipalPullback W P (n + 1) :=
  ⟨(⟨(x.1.1.1.1, x.1.1.1.2.1, stabilize x.1.1.1.2.2), x.1.1.2.1,
    x.1.1.2.2.trans (Quot.sound ⟨n, _, rfl, rfl⟩)⟩, x.1.2), x.2⟩

variable {W P} in
/-- The left action `g • (b, p) = (b, p · g⁻¹)` on `X_n`. -/
def translate {n : ℕ} (g : G) (x : PrincipalPullback W P n) : PrincipalPullback W P n :=
  ⟨(x.1.1, op g⁻¹ • x.1.2), x.2.trans (P.proj_smul _ _).symm⟩

/-- The unit disc bundle of `p_n^* W_n`, whose fibre over a point of `X_n` is the plane in `ℝ^∞`
that `W_n` assigns to it, for the supremum norm of `ℝ^∞`. -/
def disc (n : ℕ) : Set (PrincipalPullback W P n × RealInfinity) :=
  {q | q.2 ∈ q.1.1.1.1.2.2.1 ∧ ∀ i, |q.2 i| ≤ 1}

/-- The Thom space `Thom(X_n; p_n^* W_n)`: the unit disc bundle and a point, to which the vectors of
norm one are glued. -/
def ThomSpaceAt (n : ℕ) : Type u :=
  Quot fun a b : disc W P n ⊕ Unit =>
    ∃ q : disc W P n, a = .inl q ∧ b = .inr () ∧ ∃ i, |q.1.2 i| = 1

instance (n : ℕ) : TopologicalSpace (ThomSpaceAt W P n) := instTopologicalSpaceQuot

/-- The vector `(2t - 1, v)` of `ℝ ⊕ ℝ^∞ = ℝ^∞`. -/
def joinVector (t : I) (v : RealInfinity) : RealInfinity :=
  (2 * (t : ℝ) - 1) • RealInfinity.unitVector 0 + RealInfinity.shiftUp v

theorem joinVector_zero (t : I) (v : RealInfinity) : joinVector t v 0 = 2 * (t : ℝ) - 1 := by
  have h : RealInfinity.shiftUp v 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => Nat.succ_ne_zero i hi
  change (2 * (t : ℝ) - 1) * (Finsupp.single 0 1 : ℕ →₀ ℝ) 0 + RealInfinity.shiftUp v 0 = _
  rw [h, Finsupp.single_eq_same, mul_one, add_zero]

theorem joinVector_succ (t : I) (v : RealInfinity) (i : ℕ) : joinVector t v (i + 1) = v i := by
  have h : RealInfinity.shiftUp v (i + 1) = v i :=
    Finsupp.mapDomain_apply Nat.succ_injective (v : ℕ →₀ ℝ) i
  change (2 * (t : ℝ) - 1) * (Finsupp.single 0 1 : ℕ →₀ ℝ) (i + 1) +
    RealInfinity.shiftUp v (i + 1) = _
  rw [h, Finsupp.single_eq_of_ne (Nat.succ_ne_zero i), mul_zero, zero_add]

theorem continuous_joinVector : Continuous fun p : I × RealInfinity => joinVector p.1 p.2 :=
  ((by fun_prop : Continuous fun p : I × RealInfinity => 2 * (p.1 : ℝ) - 1).smul
    continuous_const).add (continuous_shiftUp.comp continuous_snd)

variable {W P} in
theorem joinVector_mem_disc {n : ℕ} (t : I) (q : disc W P n) :
    (stabilise q.1.1, joinVector t q.1.2) ∈ disc W P (n + 1) := by
  refine ⟨Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (Submodule.mem_map_of_mem q.2.1), fun i => ?_⟩
  rcases i with _ | i
  · exact (joinVector_zero t q.1.2).symm ▸ abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  · exact (joinVector_succ t q.1.2 i).symm ▸ q.2.2 i

/-- The structure map `S¹ ∧ Thom(X_n; p_n^* W_n) → Thom(X_{n+1}; p_{n+1}^* W_{n+1})`, given by
`(t, [x, v]) ↦ [x, (2t - 1, v)]`. -/
def thomStructMap (n : ℕ) : C(I × ThomSpaceAt W P n, ThomSpaceAt W P (n + 1)) where
  toFun p := Quot.lift (Sum.elim (fun q => Quot.mk _ (.inl ⟨_, joinVector_mem_disc p.1 q⟩))
    fun _ => Quot.mk _ (.inr ())) (by
      rintro _ _ ⟨q, rfl, rfl, i, hi⟩
      exact Quot.sound ⟨_, rfl, rfl, i + 1, (joinVector_succ p.1 q.1.2 i).symm ▸ hi⟩) p.2
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right <| by
    have hq : Continuous fun p : I × disc W P n => p.2.1 := by fun_prop
    have hs : Continuous fun x : PrincipalPullback W P n => stabilise x := by
      unfold stabilise
      fun_prop
    have hc : Continuous fun x : (I × disc W P n) ⊕ (I × Unit) => Sum.elim
        (fun p => (Quot.mk _ (.inl ⟨_, joinVector_mem_disc p.1 p.2⟩) : ThomSpaceAt W P (n + 1)))
        (fun _ => Quot.mk _ (.inr ())) x :=
      continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
        (((hs.comp hq.fst).prodMk (continuous_joinVector.comp
          (continuous_fst.prodMk hq.snd))).subtype_mk _)), continuous_const⟩
    refine (hc.comp (Homeomorph.prodSumDistrib).continuous).congr ?_
    rintro ⟨t, a | a⟩ <;> rfl

/-- The action of an element of `G` on `Thom(X_n; p_n^* W_n)`: it moves the point of `X_n` and keeps
the vector. -/
def thomTranslate (n : ℕ) (g : G) : ThomSpaceAt W P n → ThomSpaceAt W P n :=
  Quot.map (Sum.map (fun q => ⟨(translate g q.1.1, q.1.2), q.2⟩) id) (by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact ⟨⟨(translate g q.1.1, q.1.2), q.2⟩, rfl, rfl, hq⟩)

theorem continuous_thomTranslate [IsTopologicalGroup G] [LocallyCompactSpace G] (n : ℕ) :
    Continuous fun p : G × ThomSpaceAt W P n => thomTranslate W P n p.1 p.2 :=
  isQuotientMap_quot_mk.continuous_lift_prod_right <| by
    have hy : Continuous fun p : G × disc W P n => translate p.1 p.2.1.1 := by
      have hs : Continuous fun p : G × disc W P n => p.2.1.1.1 := by fun_prop
      exact Continuous.subtype_mk (hs.fst.prodMk
        ((continuous_op.comp continuous_fst.inv).smul hs.snd)) _
    have hc : Continuous fun x : (G × disc W P n) ⊕ (G × Unit) => Sum.elim
        (fun p => (Quot.mk _ (.inl ⟨(translate p.1 p.2.1.1, p.2.1.2), p.2.2⟩) :
          ThomSpaceAt W P n)) (fun _ => Quot.mk _ (.inr ())) x :=
      continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
        ((hy.prodMk (by fun_prop)).subtype_mk _)), continuous_const⟩
    refine (hc.comp (Homeomorph.prodSumDistrib).continuous).congr ?_
    rintro ⟨g, a | a⟩ <;> rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The naive `G`-spectrum `{Thom(X_n; p_n^* W_n)}` of a map `W : B → BO`. -/
def thomGSpectrum : GSpectrum.{u} G where
  space := ThomSpaceAt W P
  base _ := Quot.mk _ (.inr ())
  structMap := thomStructMap W P
  structMap_zero n := Quot.ind (Sum.rec (fun q => Quot.sound ⟨_, rfl, rfl, 0, by
    simp [joinVector_zero]⟩) fun _ => rfl)
  structMap_one n := Quot.ind (Sum.rec (fun q => Quot.sound ⟨_, rfl, rfl, 0, by
    norm_num [joinVector_zero]⟩) fun _ => rfl)
  structMap_base _ _ := rfl
  act := thomTranslate W P
  act_one n := Quot.ind (Sum.rec (fun q => congrArg (Quot.mk _) (congrArg Sum.inl (Subtype.ext
    (Prod.ext (Subtype.ext (Prod.ext rfl (by simp [translate]))) rfl)))) fun _ => rfl)
  act_mul n g h := Quot.ind (Sum.rec (fun q => congrArg (Quot.mk _) (congrArg Sum.inl (Subtype.ext
    (Prod.ext (Subtype.ext (Prod.ext rfl (by simp [translate, mul_smul]))) rfl)))) fun _ => rfl)
  continuous_act := continuous_thomTranslate W P
  act_base _ _ := rfl
  act_structMap _ _ _ := Quot.ind (Sum.rec (fun _ => rfl) fun _ => rfl)

/-- The equivariant Thom spectrum `Thom(X; p^* W)` of a principal `G`-bundle `p : X → B`, given as
`P`, and a map `B → ℤ × BO` with the virtual dimension `d` and the component `W : B → BO`. For
`d = 0` this is a map to `BO`, and the spectrum consists of the Thom spaces of the bundles
`p_n^* W_n` of rank `n` over the pullbacks `X_n` of `X` to the homotopy pullbacks `B_n` of `W` along
`BO_n → BO`, with the action of `G` through the `X_n`. For other `d` it is the smash product of
`S^d` with the spectrum of `W`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.46
See more: freed-hopkins-reflection-positivity-invertible-phases p.42
See more: freed-hopkins-reflection-positivity-invertible-phases p.43
See more: freed-hopkins-reflection-positivity-invertible-phases p.46
Convention: `G` is any locally compact topological group, acting by `g • p = p · g⁻¹`; a Thom space is the unit disc bundle for the supremum norm of `ℝ^∞` with the unit sphere bundle collapsed; for `d < 0` the smash product with `S^d` shifts the degrees by `-d`. -/
def equivariantThomSpectrum (d : ℤ) : GSpectrum.{u} G :=
  (thomGSpectrum W P).sphereSmash d

end VirtualBundleTower

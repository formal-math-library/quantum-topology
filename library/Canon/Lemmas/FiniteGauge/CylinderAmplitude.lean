/-
The path integral over a cylinder gives back the state.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The path integral over a cylinder

A space `X` which retracts by deformation onto the image of a map `i : A → X`, the deformation
fixing the image, has the flat bundles of `A`: every path transport on `X` is the pull-back of
its restriction to `A`, up to one gauge transformation that is `1` on the image of `i`, and no
other gauge transformation that is `1` there leaves it unchanged.  So the integral of a gauge
invariant function over the flat bundles on `X` with a given restriction `τ` to `A`, the gauge
being fixed on `A`, is the value of the function at the pull-back of `τ`.

The cylinder `[0, 1] × S` over a closed manifold of any dimension retracts in this way onto its
outgoing end.  For a state `f` of a surface `S`, the pull-back of `f` to the flat bundles on the
cylinder, multiplied by the action and integrated over the bundles with restriction `τ'` to the
outgoing end, is `f τ'`: the path integral over the cylinder is the identity of the state
space.

## Main results

* `PathTransport.toFun_map_mul_evalAt`: the transports of a path and of its image under a
  homotopic map differ by the transports along the tracks of the two end points.
* `PathTransport.exists_eq_comap_comap_gauge`: every path transport is a gauge transform of the
  pull-back of its restriction, by a gauge transformation that is `1` on the image.
* `FiniteGauge.card_stabilizer_eq_one_of_deformation`: no other gauge transformation that is
  `1` on the image leaves a path transport unchanged.
* `FiniteGauge.bundleIntegral_eq_of_deformation`: the integral over the flat bundles with a
  given restriction.
* `FiniteGauge.bundleIntegral_cylinder`: the path integral over the cylinder gives back the
  state.
-/

open AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

/-- The identity map does not change a singular chain. -/
theorem singularChainPush_id {X : Type} [TopologicalSpace X] (n : ℕ) (c : singularChain X n) :
    singularChainPush n (ContinuousMap.id X) c = c := by
  have h : singularSimplexMap n (ContinuousMap.id X) = id :=
    funext fun s => SingularSimplex.ext_toMap fun _ => rfl
  rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]

end AlgebraicTopology

namespace PathTransport

variable {G : Type*} [Group G] {X A : Type} [TopologicalSpace X] [TopologicalSpace A]

/-- The pull-back of a pull-back of a path transport is the pull-back along the composition. -/
theorem comap_comap {B : Type} [TopologicalSpace B] (τ : PathTransport X G) (f : C(A, X))
    (g : C(B, A)) : (τ.comap f).comap g = τ.comap (f.comp g) :=
  ext' fun _ => rfl

/-- The pull-back of a path transport along the identity is the path transport. -/
theorem comap_id (τ : PathTransport X G) : τ.comap (ContinuousMap.id X) = τ :=
  ext' fun _ => rfl

/-- **Transport and homotopy.**  For a homotopy `F` from `f` to `g` and a path `p` from `a` to
`b`, the transport of `f ∘ p` followed by the track of `b` under the homotopy is the transport
of the track of `a` followed by `g ∘ p`. -/
theorem toFun_map_mul_evalAt (τ : PathTransport X G) {f g : C(A, X)} (F : f.Homotopy g)
    {a b : A} (p : Path a b) :
    τ.toFun (p.map f.continuous) * τ.toFun (F.evalAt b) =
      τ.toFun (F.evalAt a) * τ.toFun (p.map g.continuous) := by
  rw [← τ.map_trans, ← τ.map_trans]
  exact τ.map_homotopic (Path.Homotopic.map_trans_evalAt F p)

/-- The transport along a path which stays at one point is `1`. -/
theorem toFun_eq_one_of_forall_eq (τ : PathTransport X G) {x y : X} (p : Path x y)
    (h : ∀ t, p t = x) : τ.toFun p = 1 := by
  have hy : y = x := by rw [← p.target, h]
  subst hy
  have e : p = Path.refl y := Path.ext (funext h)
  rw [e, τ.map_refl]

variable (i : C(A, X)) (r : C(X, A))

/-- **A deformation retract has the flat bundles of the retract.**  Let `F` be a homotopy from
the identity of `X` to `i ∘ r` which fixes the points of the image of `i`.  Then every path
transport on `X` is the gauge transform of the pull-back along `r` of its restriction along
`i`, by a gauge transformation which is `1` on the image of `i`: the inverse of the transport
along the track of the point. -/
theorem exists_eq_comap_comap_gauge (F : (ContinuousMap.id X).Homotopy (i.comp r))
    (hF : ∀ (s : I) (a : A), F (s, i a) = i a) (ρ : PathTransport X G) :
    ∃ k : X → G, (∀ x ∈ Set.range i, k x = 1) ∧ ρ = ((ρ.comap i).comap r).gauge k := by
  refine ⟨fun x => (ρ.toFun (F.evalAt x))⁻¹, ?_, ext' fun {x y} γ => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [inv_eq_one]
    exact ρ.toFun_eq_one_of_forall_eq _ fun t => hF t a
  · have h := ρ.toFun_map_mul_evalAt F γ
    have e : ((ρ.comap i).comap r).toFun γ = ρ.toFun (γ.map (i.comp r).continuous) := rfl
    have e' : ρ.toFun (γ.map (ContinuousMap.id X).continuous) = ρ.toFun γ := rfl
    rw [gauge_toFun, e, inv_inv, ← h, e', mul_inv_cancel_right]

end PathTransport

namespace FiniteGauge

variable {G : Type*} [Group G]

section Deformation

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] (i : C(A, X)) (r : C(X, A))

/-- In a space which retracts by deformation onto the image of `i`, the deformation fixing the
image, the only gauge transformation which is `1` on the image of `i` and leaves a path
transport unchanged is the trivial one. -/
theorem card_stabilizer_eq_one_of_deformation (F : (ContinuousMap.id X).Homotopy (i.comp r))
    (ρ : PathTransport X G) :
    Nat.card {k : X → G // (∀ x ∈ Set.range i, k x = 1) ∧ ρ.gauge k = ρ} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun k k' => Subtype.ext (funext fun x => ?_)⟩,
    ⟨⟨fun _ => 1, fun _ _ => rfl, ρ.gauge_one⟩⟩⟩
  have key : ∀ k : {k : X → G // (∀ x ∈ Set.range i, k x = 1) ∧ ρ.gauge k = ρ},
      k.1 x = 1 := by
    intro k
    have h := congrArg (fun τ : PathTransport X G => τ.toFun (F.evalAt x)) k.2.2
    have h1 : k.1 ((i.comp r) x) = 1 := k.2.1 _ ⟨r x, rfl⟩
    have h2 : (k.1 ((ContinuousMap.id X) x))⁻¹ * ρ.toFun (F.evalAt x) * k.1 ((i.comp r) x) =
        ρ.toFun (F.evalAt x) := h
    rw [h1, mul_one, mul_eq_right, inv_eq_one] at h2
    exact h2
  rw [key k, key k']

/-- **The integral over the flat bundles with a given restriction to a deformation retract.**
Let `X` retract by deformation onto the image of `i : A → X`, with retraction `r`, the
deformation fixing the image.  The integral of a function `Φ`, invariant under the gauge
transformations that are `1` on the image of `i`, over the flat bundles on `X` whose
restriction along `i` is `τ`, is the value of `Φ` at the pull-back of `τ` along `r`: there is
one class, and it has no automorphism other than the identity. -/
theorem bundleIntegral_eq_of_deformation (hri : r.comp i = ContinuousMap.id A)
    (F : (ContinuousMap.id X).Homotopy (i.comp r)) (hF : ∀ (s : I) (a : A), F (s, i a) = i a)
    (τ : PathTransport A G) (Φ : PathTransport X G → ℂ)
    (hΦ : ∀ (ρ : PathTransport X G) (k : X → G), (∀ x ∈ Set.range i, k x = 1) →
      Φ (ρ.gauge k) = Φ ρ) :
    bundleIntegral (Set.range i) {ρ | ρ.comap i = τ} Φ = Φ (τ.comap r) := by
  have h₀ : τ.comap r ∈ {ρ : PathTransport X G | ρ.comap i = τ} := by
    change (τ.comap r).comap i = τ
    rw [PathTransport.comap_comap, hri, PathTransport.comap_id]
  have hC : ∀ ρ ∈ {ρ : PathTransport X G | ρ.comap i = τ},
      ∃ k : X → G, (∀ x ∈ Set.range i, k x = 1) ∧ ρ = (τ.comap r).gauge k := by
    intro ρ hρ
    obtain ⟨k, hk, e⟩ := ρ.exists_eq_comap_comap_gauge i r F hF
    have hρ' : ρ.comap i = τ := hρ
    rw [hρ'] at e
    exact ⟨k, hk, e⟩
  rw [bundleIntegral_eq_of_forall_gauge (Set.range i) Φ h₀ hC
    (fun ρ hρ => by
      obtain ⟨k, hk, rfl⟩ := hC ρ hρ
      exact hΦ _ k hk),
    card_stabilizer_eq_one_of_deformation i r F, Nat.cast_one, div_one]

end Deformation

section Cylinder

open BordismB

variable {α : G → G → G → Circle}

/-- The deformation of the cylinder `[0, 1] × S` onto its outgoing end `{1} × S`: at the time
`s` the point `(t, x)` is at `(1 - (1 - s) (1 - t), x)`. -/
def cylinderDeformation {d : ℕ} (S : ClosedOrientedManifold d) :
    (ContinuousMap.id (cylinder S).carrier).Homotopy
      ((cylinder S).outEnd.comp (cylinderProj S)) where
  toFun p := ((unitInterval.symm (unitInterval.symm p.1 * unitInterval.symm p.2.1), p.2.2) :
    Set.Icc (0 : ℝ) 1 × S.carrier)
  continuous_toFun :=
    (unitInterval.continuous_symm.comp
      ((unitInterval.continuous_symm.comp continuous_fst).mul
        (unitInterval.continuous_symm.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)
  map_zero_left p := Prod.ext (Subtype.ext (by simp)) rfl
  map_one_left p := by
    have h : ((cylinder S).outEnd.comp (cylinderProj S)) p = (cylinder S).outEnd p.2 := rfl
    rw [h, outEnd_cylinder_apply]
    exact Prod.ext (Subtype.ext (by simp)) rfl

/-- The deformation of the cylinder onto its outgoing end, in coordinates. -/
theorem cylinderDeformation_apply {d : ℕ} (S : ClosedOrientedManifold d) (s : I)
    (p : Set.Icc (0 : ℝ) 1 × S.carrier) :
    cylinderDeformation S (s, p) =
      ((unitInterval.symm (unitInterval.symm s * unitInterval.symm p.1), p.2) :
        Set.Icc (0 : ℝ) 1 × S.carrier) :=
  rfl

/-- The deformation of the cylinder onto its outgoing end fixes the outgoing end. -/
theorem cylinderDeformation_outEnd {d : ℕ} (S : ClosedOrientedManifold d) (s : I)
    (x : S.carrier) :
    cylinderDeformation S (s, (cylinder S).outEnd x) = (cylinder S).outEnd x := by
  rw [outEnd_cylinder_apply, cylinderDeformation_apply]
  exact Prod.ext (Subtype.ext (by simp)) rfl

/-- **The path integral over the cylinder gives back the state.**  Let `f` be a state of the
surface `S`, for a group `3`-cocycle `α`, and `τ'` a path transport on `S`.  For a singular
`3`-chain `w` of the cylinder over `S` and fundamental cycles `y`, `y'` of `S` with
`∂w = y' - y`, the cycle `y'` on the outgoing end and `y` on the incoming end, the integral of
the action times the value of `f` at the restriction to the incoming end, over the flat bundles
on the cylinder with restriction `τ'` to the outgoing end, is the value of `f` at `τ'` and
`y'`. -/
theorem bundleIntegral_cylinder (hα : groupCohomology.IsMulCocycle₃B α)
    (S : ClosedOrientedManifold 2) (f : StateSpace₃ α hα S) (τ' : PathTransport S.carrier G)
    (w : singularChain (cylinder S).carrier 3) (y y' : singularChain S.carrier 2)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y')
    (hw : singularChainBoundary (cylinder S).carrier 3 w =
      singularChainPush 2 (cylinder S).outEnd y' - singularChainPush 2 (cylinder S).inEnd y) :
    bundleIntegral (Set.range (cylinder S).outEnd)
        {ρ | ρ.comap (cylinder S).outEnd = τ'} (fun ρ =>
          (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap (cylinder S).inEnd) y) =
      f τ' y' := by
  rw [bundleIntegral_eq_of_deformation (cylinder S).outEnd (cylinderProj S)
    (cylinderProj_comp_outEnd S) (cylinderDeformation S) (cylinderDeformation_outEnd S) τ' _
    (fun ρ k hk => amplitude_integrand_gauge hα (cylinder S) f w y y' hy hy' hw ρ k hk)]
  have e1 : (τ'.comap (cylinderProj S)).comap (cylinder S).inEnd = τ' := by
    rw [PathTransport.comap_comap, cylinderProj_comp_inEnd, PathTransport.comap_id]
  have e2 : (τ'.comap (cylinderProj S)).cochain₃ α =
      (τ'.cochain₃ α) ∘ singularSimplexMap 3 (cylinderProj S) := rfl
  have e3 : singularChainBoundary S.carrier 3 (singularChainPush 3 (cylinderProj S) w) =
      y' - y := by
    rw [singularChainBoundary_singularChainPush, hw, map_sub, ← singularChainPush_comp,
      ← singularChainPush_comp, cylinderProj_comp_outEnd, cylinderProj_comp_inEnd,
      singularChainPush_id, singularChainPush_id]
  have e4 : y' =
      y + singularChainBoundary S.carrier 3 (singularChainPush 3 (cylinderProj S) w) := by
    rw [e3, add_sub_cancel]
  rw [e1, e2, ← chainPhase_singularChainPush]
  conv_rhs => rw [e4]
  exact (f.2.2.2 τ' y _ hy).symm

end Cylinder

end FiniteGauge

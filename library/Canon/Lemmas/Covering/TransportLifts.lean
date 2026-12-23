/-
Lifts to the covering of a path transport.
-/
import Canon.Lemmas.Covering.PullbackPotential
import Canon.Lemmas.Covering.SimplyConnectedCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Product

/-!
# Lifts to the covering of a path transport

A lift of a map `f : A → X` to the covering of a path transport `τ` is the same as a potential
along `f`: a function `ℓ` on `A` such that the transport of the image of every path from `a` to
`a'` is `(ℓ a)⁻¹ * ℓ a'`.  Potentials are recognised locally and exist on simply connected spaces.

## Main results

* `PathTransport.map_eq_of_local`: a function that is a potential of a map locally is one globally.
* `PathTransport.map_eq_of_tube`: potentials extend to tubes.
* `PathTransport.Cover.continuous_mk_potential`: a potential gives a continuous lift.
* `PathTransport.Cover.exists_lift`: maps of simply connected spaces lift.
* `PathTransport.Cover.simplyConnectedSpace_of_loops`: when the transport is bijective on loops
  the covering is simply connected.
* `PathTransport.bijective_loops_comap`: homotopy equivalences keep that property.
-/

open Set Topology unitInterval
open scoped ContinuousMap

universe u v w

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)
  {A : Type w} [TopologicalSpace A]

/-- **A function that is a potential of a map locally is one globally.** -/
theorem map_eq_of_local {A : Type u} [TopologicalSpace A] {f : A → X} (hf : Continuous f)
    {ℓ : A → G}
    (h : ∀ a, ∃ V ∈ 𝓝 a, ∀ (a₁ a₂ : A) (α : Path a₁ a₂), (∀ t, α t ∈ V) →
      τ.toFun (α.map hf) = (ℓ a₁)⁻¹ * ℓ a₂) {a a' : A} (α : Path a a') :
    τ.toFun (α.map hf) = (ℓ a)⁻¹ * ℓ a' := by
  choose V hV hV' using h
  refine IsPotentialOn.iUnion (τ := τ.comap ⟨f, hf⟩) (u := ℓ) (P := fun a => interior (V a))
    (fun _ => isOpen_interior) (fun b a₁ a₂ β hβ => hV' b a₁ a₂ β fun t => interior_subset (hβ t))
    α fun t => mem_iUnion.2 ⟨α t, mem_interior_iff_mem_nhds.2 (hV _)⟩

/-- **A potential extends to a tube**: along the segment from the core it changes by the
transport. -/
theorem map_eq_of_tube {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (F : C(A × E, X)) {ℓ : A → G}
    (hℓ : ∀ {a a' : A} (α : Path a a'),
      τ.toFun ((α.prod (Path.refl (0 : E))).map F.continuous) = (ℓ a)⁻¹ * ℓ a')
    {q q' : A × E} (β : Path q q') :
    τ.toFun (β.map F.continuous) =
      (ℓ q.1 * τ.toFun (((Path.refl q.1).prod (Path.segment (0 : E) q.2)).map F.continuous))⁻¹ *
        (ℓ q'.1 *
          τ.toFun (((Path.refl q'.1).prod (Path.segment (0 : E) q'.2)).map F.continuous)) := by
  obtain ⟨a, v⟩ := q
  obtain ⟨a', v'⟩ := q'
  let β₁ : Path a a' := β.map continuous_fst
  let β₂ : Path v v' := β.map continuous_snd
  have hβ : β = β₁.prod β₂ := Path.ext (funext fun _ => rfl)
  have hl : ((((Path.refl a).prod (Path.segment (0 : E) v)).trans β)).Homotopic
      ((β₁.prod (Path.refl (0 : E))).trans ((Path.refl a').prod (Path.segment (0 : E) v'))) := by
    rw [hβ, Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
    obtain ⟨h₁⟩ := (Path.Homotopic.refl_trans β₁).trans (Path.Homotopic.trans_refl β₁).symm
    obtain ⟨h₂⟩ := SimplyConnectedSpace.paths_homotopic ((Path.segment (0 : E) v).trans β₂)
      ((Path.refl (0 : E)).trans (Path.segment (0 : E) v'))
    exact ⟨Path.Homotopic.prodHomotopy h₁ h₂⟩
  have h := τ.map_homotopic (hl.map F)
  rw [Path.map_trans, Path.map_trans, τ.map_trans, τ.map_trans] at h
  rw [eq_inv_mul_iff_mul_eq]
  refine (mul_assoc _ _ _).trans ((congrArg (ℓ a * ·) h).trans ?_)
  rw [← mul_assoc]
  exact congrArg (· * _) (by rw [hℓ β₁, mul_inv_cancel_left])

/-- A homotopy equivalence carries bijectivity on loops back. -/
theorem bijective_loops_comap {Y : Type u} [TopologicalSpace Y] (e : Y ≃ₕ X)
    (hinj : ∀ x (l : Path x x), τ.toFun l = 1 → l.Homotopic (Path.refl x))
    (hsurj : ∀ x g, ∃ l : Path x x, τ.toFun l = g) :
    (∀ y (l : Path y y), (τ.comap e.toFun).toFun l = 1 → l.Homotopic (Path.refl y)) ∧
      ∀ y g, ∃ l : Path y y, (τ.comap e.toFun).toFun l = g := by
  let E : FundamentalGroupoid Y ≌ FundamentalGroupoid X :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  refine ⟨fun y l hl => ?_, fun y g => ?_⟩
  · refine Path.Homotopic.Quotient.eq.1 (E.functor.map_injective (X := .mk y) (Y := .mk y) ?_)
    exact Path.Homotopic.Quotient.eq.2 (hinj _ _ hl)
  · obtain ⟨l, hl⟩ := hsurj (e.toFun y) g
    have hfull : Function.Surjective
        (E.functor.map (X := FundamentalGroupoid.mk y) (Y := FundamentalGroupoid.mk y)) :=
      E.functor.map_surjective
    obtain ⟨q, hq⟩ := hfull (Path.Homotopic.Quotient.mk l :)
    obtain ⟨l', rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact ⟨l', (τ.map_homotopic (Path.Homotopic.Quotient.eq.1 hq)).trans hl⟩

namespace Cover

variable {τ}

/-- Two points of the covering differ by an element of the group exactly when they have one base
point and their group elements differ by it. -/
theorem mk_eq_smul_mk_iff {x y : X} {h h' g : G} :
    (⟨x, h⟩ : τ.Cover) = g • ⟨y, h'⟩ ↔ x = y ∧ h = g * h' := by
  simp [Cover.ext_iff]

/-- **A potential gives a continuous lift.** -/
theorem continuous_mk_potential [LocallyPathConnectedSpace A] {f : A → X} (hf : Continuous f)
    {ℓ : A → G} (hℓ : ∀ {a a' : A} (α : Path a a'), τ.toFun (α.map hf) = (ℓ a)⁻¹ * ℓ a') :
    Continuous fun a => (⟨f a, ℓ a⟩ : τ.Cover) := by
  refine continuous_def.2 fun W hW => isOpen_iff_mem_nhds.2 fun a₀ ha₀ => ?_
  obtain ⟨U, hU, hx, hs⟩ := hW _ ha₀
  refine Filter.mem_of_superset
    (pathComponentIn_mem_nhds ((hU.preimage hf).mem_nhds hx)) fun a ha => hs ?_
  obtain ⟨α, hα⟩ := ha
  exact ⟨α.map hf, range_subset_iff.2 hα,
    (by rw [hℓ α, mul_inv_cancel_left] : ℓ a = ℓ a₀ * τ.toFun (α.map hf))⟩

/-- **A map of a simply connected space lifts.** -/
theorem exists_lift [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {f : A → X}
    (hf : Continuous f) : ∃ fl : A → τ.Cover, Continuous fl ∧ ∀ a, (fl a).base = f a := by
  obtain ⟨ℓ, hℓ⟩ := τ.exists_potential_map ⟨f, hf⟩
  exact ⟨_, continuous_mk_potential hf fun α => hℓ α, fun _ => rfl⟩

/-- When the transport is bijective on loops, the covering is simply connected. -/
theorem simplyConnectedSpace_of_loops [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) {x : X}
    (hinj : ∀ l : Path x x, τ.toFun l = 1 → l.Homotopic (Path.refl x))
    (hsurj : ∀ g, ∃ l : Path x x, τ.toFun l = g) : SimplyConnectedSpace τ.Cover := by
  have hp := isQuotientCoveringMap_base (τ := τ) hX
  let e : (base : τ.Cover → X) ⁻¹' {x} := ⟨⟨x, 1⟩, rfl⟩
  have key : ∀ l : Path x x, hp.fundamentalGroupToMulOpposite e
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        MulOpposite.op (τ.toFun l) := fun l => by
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    refine Eq.trans ?_ (monodromy_mk hX l e).symm
    ext
    · rfl
    · simp [e]
  refine hp.simplyConnectedSpace_of_bijective e
    ⟨(injective_iff_map_eq_one _).2 fun c hc => ?_, fun g => ?_⟩
  · obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    exact Path.Homotopic.Quotient.eq.2 (hinj l (MulOpposite.op_injective ((key l).symm.trans hc)))
  · obtain ⟨l, hl⟩ := hsurj g.unop
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l), by rw [key, hl]; rfl⟩

end Cover

end PathTransport

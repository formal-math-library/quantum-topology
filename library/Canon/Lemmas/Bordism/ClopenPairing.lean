/-
The intersection pairing of an open and closed part of a closed oriented surface.
-/
import Canon.Bordism.SurfaceIntersectionPairing
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.SplitLagrangian
import Canon.Lemmas.Bordism.SurfaceHomologyPairing
import Canon.Lemmas.Bordism.GlueingHomology
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.Manifold.FundamentalCycleCover
import Canon.Lemmas.LinearAlgebra.LagrangianTransport
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The intersection pairing of an open and closed part of a surface

An open and closed part of a closed oriented surface, such as a connected component, is a closed
oriented surface.  A class of the first cohomology of the surface which vanishes off the part has
its Poincaré dual in the part.  It follows that the intersection pairing of the part is the
restriction of the intersection pairing of the surface to the first homology of the part.

## Main results

* `BordismB.ClosedOrientedManifold.injective_poincareDualMap`: Poincaré duality is injective.
* `BordismB.ClosedOrientedManifold.bijective_poincareDualMap_one`: Poincaré duality of a surface is
  bijective in degree one.
* `BordismB.ClosedOrientedManifold.existsUnique_isIntersectionPairing`: every closed oriented
  surface has exactly one intersection pairing.
* `BordismB.ClosedOrientedManifold.isPoincareDual_of_restrictOpens`: the Poincaré dual of a class
  which vanishes off an open and closed part.
* `BordismB.ClosedOrientedManifold.IsIntersectionPairing.restrictOpens`: the intersection pairing
  of an open and closed part.
-/

open AlgebraicTopology Set SingularHomology TopologicalSpace

noncomputable section

namespace BordismB.ClosedOrientedManifold

/-- **Poincaré duality is injective** in positive degrees: a cohomology class whose Poincaré dual is
zero is zero. -/
theorem injective_poincareDualMap {q p : ℕ} (M : ClosedOrientedManifold (q + (p + 1))) :
    Function.Injective (M.poincareDualMap (q := q) (p := p + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨μ⟩ := FundamentalCycle.nonempty M
  have h := (isPoincareDual_mk_iff α μ.isFundamentalCycle).1
    (isPoincareDual_iff_poincareDualMap_eq.2 ha)
  have hc := singularChainBoundary_capChain_cocycle α μ.isFundamentalCycle
  obtain ⟨f, hf⟩ := (cycleClass_symm_eq_iff _ 0 hc (map_zero _)).1 (h.symm.trans (by
    rw [map_zero (singularChainLinearEquivFinsupp ℤ M.carrier q).symm]
    exact (cycleClass_zero ℤ q).symm))
  obtain ⟨φ, hφ⟩ := MixedLemmas.Duality.exists_singularCoboundary_eq μ.isFundamentalCycle rfl
    (mem_singularCocycles_iff.1 α.2) (hf.trans (sub_zero _))
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ.2 ⟨φ, hφ⟩)

/-- **Poincaré duality of a closed oriented surface in degree one.** -/
theorem bijective_poincareDualMap_one (S : ClosedOrientedManifold 2) :
    Function.Bijective (@poincareDualMap 1 1 S) :=
  ⟨injective_poincareDualMap (q := 1) (p := 0) S, surjective_poincareDualMap (q := 1) (p := 1) S⟩

variable {S : ClosedOrientedManifold 2} {U : Opens S.carrier}

/-- An open and closed part of a surface with a point is a retract: the rest of the surface is
sent to this point. -/
theorem exists_retraction (hU : IsClosed (U : Set S.carrier)) (u : U) :
    ∃ r : C(S.carrier, U), (∀ x : U, r x = x) ∧ ∀ x ∉ U, r x = u := by
  classical
  have e : (fun x => if x ∈ U then x else (u : S.carrier)) =
      (U : Set S.carrier).piecewise id fun _ => u := by
    funext x
    by_cases h : x ∈ U <;> simp [h]
  have hc : Continuous fun x => if x ∈ U then x else (u : S.carrier) := by
    rw [e]
    exact continuous_id.piecewise (by simp [IsClopen.frontier_eq ⟨hU, U.isOpen⟩]) continuous_const
  have hm : ∀ x, (if x ∈ U then x else (u : S.carrier)) ∈ U := fun x => by
    split_ifs with h
    exacts [h, u.2]
  exact ⟨⟨fun x => ⟨_, hm x⟩, hc.subtype_mk hm⟩, fun x => Subtype.ext (if_pos x.2),
    fun x hx => Subtype.ext (if_neg hx)⟩

/-- A class of the first cohomology of an open and closed part extends by zero. -/
theorem exists_map_eq_and_map_compl_eq_zero (hU : IsClosed (U : Set S.carrier))
    (b : singularCohomologyB ℤ U ℤ 1) :
    ∃ a : singularCohomologyB ℤ S.carrier ℤ 1,
      singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) a =
        b ∧
      singularCohomologyB.map ℤ ℤ 1
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U : Set S.carrier)ᶜ, S.carrier)) a = 0 := by
  rcases isEmpty_or_nonempty U with h | ⟨⟨u⟩⟩
  · have := singularCohomologyB.subsingleton_of_isEmpty (X := U) ℤ ℤ 1
    exact ⟨0, Subsingleton.elim _ _, map_zero _⟩
  · obtain ⟨r, hr, hr'⟩ := exists_retraction hU u
    refine ⟨singularCohomologyB.map ℤ ℤ 1 r b, ?_, ?_⟩
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show r.comp ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id U from
          ContinuousMap.ext hr, singularCohomologyB.map_id, LinearMap.id_apply]
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show r.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U : Set S.carrier)ᶜ, S.carrier)) =
          ContinuousMap.const _ u from ContinuousMap.ext fun x => hr' x x.2,
        singularCohomologyB.map_const ℤ ℤ one_ne_zero, LinearMap.zero_apply]

/-- Let `a` be a class of the first cohomology of a closed oriented surface which vanishes off the
open and closed part `U`.  The Poincaré dual of `a` is the image of the Poincaré dual, in `U`, of
the restriction of `a`. -/
theorem isPoincareDual_of_restrictOpens (hU : IsClosed (U : Set S.carrier))
    {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (ha : singularCohomologyB.map ℤ ℤ 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U : Set S.carrier)ᶜ, S.carrier)) a = 0)
    {x : integralH1 U}
    (hx : (S.restrictOpens U hU).IsPoincareDual (q := 1) (p := 1)
      (singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) a)
      x) :
    S.IsPoincareDual (q := 1) (p := 1) a
      (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) x) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  set V : Opens S.carrier := ⟨(U : Set S.carrier)ᶜ, hU.isOpen_compl⟩ with hV
  have hVc : IsClosed (V : Set S.carrier) := U.isOpen.isClosed_compl
  obtain ⟨μ, hμ⟩ : ∃ μ : singularChain U 2,
      Manifold.IsFundamentalCycle (S.orientation.restrictOpens U) μ :=
    (S.restrictOpens U hU).exists_isFundamentalCycle
  obtain ⟨ν, hν⟩ : ∃ ν : singularChain V 2,
      Manifold.IsFundamentalCycle (S.orientation.restrictOpens V) ν :=
    (S.restrictOpens V hVc).exists_isFundamentalCycle
  have hsum : Manifold.IsFundamentalCycle S.orientation
      (singularChainPush 2 (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) μ +
        singularChainPush 2 (⟨Subtype.val, continuous_subtype_val⟩ : C(V, S.carrier)) ν) := by
    have h := Manifold.IsFundamentalCycle.sum_restrictOpens (o := S.orientation) (n := 2)
      (U := fun b : Bool => cond b U V) (by simp)
      (by
        rintro (_ | _) (_ | _) h
        exacts [(h rfl).elim, disjoint_compl_left, disjoint_compl_right, (h rfl).elim])
      (fun x => by
        by_cases hx : x ∈ U
        exacts [⟨true, hx⟩, ⟨false, hx⟩])
      (z := fun b => match b with
        | true => μ
        | false => ν) (by rintro (_ | _); exacts [hν, hμ])
    rwa [Fintype.sum_bool] at h
  have h0 : (S.restrictOpens V hVc).IsPoincareDual (q := 1) (p := 1) (singularCohomologyB.map ℤ ℤ 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, S.carrier)) (Submodule.Quotient.mk α)) 0 := by
    have e : singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ :
      C(V, S.carrier)) (Submodule.Quotient.mk α) = 0 := ha
    rw [e]
    exact isPoincareDual_zero (q := 1) (p := 1) (S.restrictOpens V hVc)
  rw [singularCohomologyB.map_mk] at hx h0
  have hx' := (isPoincareDual_mk_iff _ hμ).1 hx
  have h0' := (isPoincareDual_mk_iff _ hν).1 h0
  refine (isPoincareDual_mk_iff (q := 1) (p := 1) (M := S) α hsum).2 ?_
  have h₁ := singularChainBoundary_capChain_cocycle (M := S.restrictOpens U hU) (q := 1) (p := 1)
    (singularCocycleMap ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) α) hμ
  have h₂ := singularChainBoundary_capChain_cocycle (M := S.restrictOpens V hVc) (q := 1) (p := 1)
    (singularCocycleMap ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(V, S.carrier)) α) hν
  have h₃ := (map_zero (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ :
    C(V, S.carrier)))).symm.trans ((congrArg _ h0').trans (homologyMap_cycleClass_symm _ _ h₂))
  rw [map_add, map_add]
  refine Eq.trans ?_ (cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ ?_)
    (isCycle_singularChainLinearEquivFinsupp_symm _ ?_)).symm
  · rw [capChain_singularChainPush, capChain_singularChainPush]
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((congrArg (integralH1.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier))) hx').trans
        (homologyMap_cycleClass_symm _ _ h₁)) h₃)
    exact (add_zero _).symm
  · rw [capChain_singularChainPush, singularChainBoundary_singularChainPush]
    exact (congrArg _ h₁).trans (map_zero _)
  · rw [capChain_singularChainPush, singularChainBoundary_singularChainPush]
    exact (congrArg _ h₂).trans (map_zero _)

variable {ω : LinearMap.BilinForm ℤ (integralH1 S.carrier)}

/-- The intersection pairing of Poincaré dual classes is the cup product pairing. -/
theorem IsIntersectionPairing.apply_of_isPoincareDual (hω : S.IsIntersectionPairing ω)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) {a b : singularCohomologyB ℤ S.carrier ℤ 1}
    {c d : integralH1 S.carrier} (ha : S.IsPoincareDual (q := 1) (p := 1) a c)
    (hb : S.IsPoincareDual (q := 1) (p := 1) b d) : ω c d = β a b := by
  obtain ⟨β', hβ', h⟩ := hω
  obtain rfl : β' = β := IsCupPairing.eq (k := 1) hβ' hβ
  obtain ⟨a', b', ha', hb', e⟩ := h c d
  exact e.trans (hβ.apply_eq_of_isPoincareDual ha' ha hb' hb)

variable (S) in
/-- **A closed oriented surface has exactly one intersection pairing.** -/
theorem existsUnique_isIntersectionPairing : ∃! ω, S.IsIntersectionPairing ω := by
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  set e := LinearEquiv.ofBijective _ S.bijective_poincareDualMap_one
  have hd : ∀ c, S.IsPoincareDual (q := 1) (p := 1) (e.symm c) c := fun c =>
    isPoincareDual_iff_poincareDualMap_eq.2 (e.apply_symm_apply c)
  exact ⟨β.comp e.symm e.symm, ⟨β, hβ, fun c d => ⟨e.symm c, e.symm d, hd c, hd d, rfl⟩⟩,
    fun ω hω => LinearMap.ext₂ fun c d => hω.apply_of_isPoincareDual hβ (hd c) (hd d)⟩

/-- **The intersection pairing of an open and closed part** of a closed oriented surface is the
restriction of the intersection pairing of the surface. -/
theorem IsIntersectionPairing.restrictOpens (hω : S.IsIntersectionPairing ω)
    (hU : IsClosed (U : Set S.carrier)) :
    (S.restrictOpens U hU).IsIntersectionPairing
      (ω.comp (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)))
        (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)))) := by
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  obtain ⟨β', hβ'⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ
    (S.restrictOpens U hU)
  have h : ∀ x : integralH1 U, ∃ a : singularCohomologyB ℤ S.carrier ℤ 1,
      (S.restrictOpens U hU).IsPoincareDual (q := 1) (p := 1) (singularCohomologyB.map ℤ ℤ 1
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) a) x ∧
      S.IsPoincareDual (q := 1) (p := 1) a
        (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) x) := fun x => by
    obtain ⟨b, hb⟩ := (S.restrictOpens U hU).bijective_poincareDualMap_one.2 x
    obtain ⟨a, rfl, ha⟩ := exists_map_eq_and_map_compl_eq_zero hU b
    have hx := isPoincareDual_iff_poincareDualMap_eq.2 hb
    exact ⟨a, hx, isPoincareDual_of_restrictOpens hU ha hx⟩
  refine ⟨β', hβ', fun x y => ?_⟩
  obtain ⟨a, hax, ha⟩ := h x
  obtain ⟨b, hby, hb⟩ := h y
  exact ⟨_, _, hax, hby, (hω.apply_of_isPoincareDual hβ ha hb).trans
    ((hβ.apply_eq_kronecker_of_isPoincareDual a hb).trans
      ((singularCohomologyB.kronecker_map _ _ _ _).symm.trans
        (hβ'.apply_eq_kronecker_of_isPoincareDual _ hby).symm))⟩

end BordismB.ClosedOrientedManifold

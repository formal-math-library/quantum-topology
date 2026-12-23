/-
A class of the boundary torus that kills the group of a manifold in space.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.TorusHomPairs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.TorusSeparation
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BallCover
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CircleSplitting
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Topology.CircleClass

/-!
# A killing class on the boundary torus

Let `P` be a compact manifold in space bounded by one torus.  A ball around `P` is covered by the
interior of `P` and the complement of a core of `P`, which meet in an open collar of the torus, so
the group of `P` is killed by the classes of the torus that vanish in the first homology outside.
These form a cyclic group, for some circle map of the outside is not trivial on the torus: the maps
of the torus are quotients of maps of the two sides, and those of the inside are only a line.

No tameness of the torus from outside is used.

## Main results

* `LowDimensionalTopology.Tower.exists_killing_class_of_cover`: the algebra.
* `LowDimensionalTopology.Tower.exists_collar_cover`: the cover.
* `LowDimensionalTopology.Tower.exists_killing_class`: some class of the boundary torus normally generates.

This file contains auxiliary lemmas only.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The open parts of a connected cover with a connected overlap are path connected. -/
theorem isPathConnected_of_cover {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyPathConnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (h : IsConnected (U ∩ V)) : IsPathConnected V := by
  have key : ∀ y ∈ V, U ∩ V ⊆ connectedComponentIn V y := fun y hy => by
    obtain ⟨z, hzW, hzI⟩ : (connectedComponentIn V y ∩ (U ∩ V)).Nonempty := by
      by_contra hne
      have hWU : ∀ z ∈ connectedComponentIn V y, z ∉ U := fun z hz hzU =>
        hne ⟨z, hz, hzU, connectedComponentIn_subset _ _ hz⟩
      have hcl : IsClosed (connectedComponentIn V y) := by
        refine isClosed_of_closure_subset fun z hz => ?_
        rcases (hUV.symm ▸ mem_univ z : z ∈ U ∪ V) with hzU | hzV
        · obtain ⟨w, hwU, hw⟩ := mem_closure_iff.1 hz U hU hzU
          exact absurd hwU (hWU w hw)
        · obtain ⟨w, hwz, hwy⟩ := mem_closure_iff.1 hz _ hV.connectedComponentIn
            (mem_connectedComponentIn hzV)
          rw [connectedComponentIn_eq hwy, ← connectedComponentIn_eq hwz]
          exact mem_connectedComponentIn hzV
      obtain ⟨z, hz⟩ := h.nonempty
      exact hWU z ((IsClopen.eq_univ ⟨hcl, hV.connectedComponentIn⟩
        ⟨y, mem_connectedComponentIn hy⟩).symm ▸ mem_univ z) hz.1
    rw [connectedComponentIn_eq hzW]
    exact h.isPreconnected.subset_connectedComponentIn hzI inter_subset_right
  obtain ⟨z, hz⟩ := h.nonempty
  refine hV.isConnected_iff_isPathConnected.1 ⟨⟨z, hz.2⟩, ?_⟩
  have he : connectedComponentIn V z = V :=
    Subset.antisymm (connectedComponentIn_subset _ _) fun y hy => by
      rw [← connectedComponentIn_eq (key y hy hz)]
      exact mem_connectedComponentIn hy
  exact he ▸ isPreconnected_connectedComponentIn

/-- The winding of a map to the circle, as a homomorphism. -/
abbrev circleHom {N : Type*} [TopologicalSpace N] (f : C(N, Circle)) (x : N) :
    FundamentalGroup N x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (f x)).toMonoidHom.comp (FundamentalGroup.map f x)

/-- The winding of a composite. -/
theorem circleHom_comp {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    (f : C(N', Circle)) (i : C(N, N')) (x : N) (v : FundamentalGroup N x) :
    circleHom (f.comp i) x v = circleHom f (i x) (FundamentalGroup.map i x v) :=
  congrArg (Circle.fundamentalGroupEquiv _) (FundamentalGroup.map_comp_apply f i x v)

/-- The winding does not change when the base point moves. -/
theorem circleHom_mulEquivOfPath {N : Type*} [TopologicalSpace N] (f : C(N, Circle)) {x y : N}
    (p : Path x y) (g : FundamentalGroup N x) :
    circleHom f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = circleHom f x g := by
  show Circle.fundamentalGroupEquiv (f y) (FundamentalGroup.map f y _) = _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    Circle.fundamentalGroupEquiv_mulEquivOfPath]
  rfl

/-- The winding of a monomial on the torus. -/
theorem circleHom_monomial (m n : ℤ) (v : FundamentalGroup (Circle × Circle) (1, 1)) :
    circleHom ((Circle.zpowMap m).comp ContinuousMap.fst *
        (Circle.zpowMap n).comp ContinuousMap.snd) (1, 1) v =
      (FundamentalGroup.torusEquiv 1 1 v).1 ^ m * (FundamentalGroup.torusEquiv 1 1 v).2 ^ n := by
  refine (Circle.fundamentalGroupEquiv_map_mul _ _ _ v).trans ?_
  rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply,
    FundamentalGroup.torusEquiv_fst, FundamentalGroup.torusEquiv_snd]
  exact congrArg₂ (· * ·) (Circle.fundamentalGroupEquiv_map_zpow m _ _)
    (Circle.fundamentalGroupEquiv_map_zpow n _ _)

/-- The kernel of a non-trivial winding on the torus has one generator. -/
theorem isCyclic_ker_of_ne_one {χ : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ}
    (hχ : χ ≠ 1) : IsCyclic χ.ker := by
  set e := FundamentalGroup.torusEquiv (1 : Circle) 1
  set a := χ (e.symm (.ofAdd 1, 1)) with ha
  set b := χ (e.symm (1, .ofAdd 1)) with hb
  have key : ∀ v, χ v = a ^ (e v).1.toAdd * b ^ (e v).2.toAdd := fun v => by
    conv_lhs => rw [← e.symm_apply_apply v,
      show e v = (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ (e v).1.toAdd *
          ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ (e v).2.toAdd from
        Prod.ext (by simp [← ofAdd_zsmul]) (by simp [← ofAdd_zsmul])]
    simp only [map_mul, map_zpow, ha, hb]
  by_cases h : b = 1
  · have ha1 : a ≠ 1 := fun h1 => hχ (MonoidHom.ext fun v => by simp [key v, h1, h])
    refine isCyclic_of_injective (((MonoidHom.snd _ _).comp e.toMonoidHom).comp χ.ker.subtype)
      ((injective_iff_map_eq_one _).2 fun v hv => ?_)
    have h0 := key v.1
    rw [h, one_zpow, mul_one, MonoidHom.mem_ker.1 v.2] at h0
    have h1 := congrArg Multiplicative.toAdd h0.symm
    rw [toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero,
      or_iff_left fun h' : a.toAdd = 0 => ha1 (Multiplicative.toAdd.injective h')] at h1
    exact Subtype.ext (e.injective ((Prod.ext (Multiplicative.toAdd.injective h1) hv :
      e v.1 = 1).trans (map_one e).symm))
  · refine isCyclic_of_injective (((MonoidHom.fst _ _).comp e.toMonoidHom).comp χ.ker.subtype)
      ((injective_iff_map_eq_one _).2 fun v hv => ?_)
    have h0 := key v.1
    rw [show (e v.1).1 = 1 from hv, toAdd_one, zpow_zero, one_mul, MonoidHom.mem_ker.1 v.2] at h0
    have h1 := congrArg Multiplicative.toAdd h0.symm
    rw [toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero,
      or_iff_left fun h' : b.toAdd = 0 => h (Multiplicative.toAdd.injective h')] at h1
    exact Subtype.ext (e.injective ((Prod.ext hv (Multiplicative.toAdd.injective h1) :
      e v.1 = 1).trans (map_one e).symm))

/-- **The killing class.**  A simply connected space is covered by two open sets; the torus
carries the group of their overlap and a winding of the second set is not trivial on it.  Then one
class of the torus normally generates every group onto which that of the first set maps, and no
winding of the second set sees it. -/
theorem exists_killing_class_of_cover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hUc : IsPathConnected U) (hVc : IsPathConnected V) (hIc : IsPathConnected (U ∩ V))
    (σ : C(Circle × Circle, ↥(U ∩ V)))
    (hσ : Function.Surjective (FundamentalGroup.map σ (1, 1))) (i : C(U, Y))
    (hi : Function.Surjective (FundamentalGroup.map i ⟨(σ (1, 1)).1, (σ (1, 1)).2.1⟩))
    {χ : FundamentalGroup V ⟨(σ (1, 1)).1, (σ (1, 1)).2.2⟩ →* Multiplicative ℤ}
    (hχ : χ.comp (FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_right).comp σ)
      (1, 1)) ≠ 1) :
    ∃ δ, Subgroup.normalClosure {FundamentalGroup.map
      (i.comp ((ContinuousMap.inclusion inter_subset_left).comp σ)) (1, 1) δ} = ⊤ ∧
      ∀ χ' : FundamentalGroup V ⟨(σ (1, 1)).1, (σ (1, 1)).2.2⟩ →* Multiplicative ℤ,
        χ' (FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_right).comp σ) (1, 1) δ)
          = 1 := by
  set sU := FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_left :
    C(↥(U ∩ V), U)).comp σ) (1, 1)
  set sV := FundamentalGroup.map ((ContinuousMap.inclusion inter_subset_right :
    C(↥(U ∩ V), V)).comp σ) (1, 1)
  -- homomorphisms that agree on the torus are trivial
  have pushout : ∀ {H : Type} [Group H] (a : FundamentalGroup U _ →* H)
      (b : FundamentalGroup V _ →* H), (∀ u, a (sU u) = b (sV u)) →
      (∀ p, a p = 1) ∧ ∀ q, b q = 1 := fun {H} _ a b hab => by
    obtain ⟨h, ⟨ha, hb⟩, -⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union
      (x₀ := (σ (1, 1)).1) hU hV hUV hUc hVc hIc (σ (1, 1)).2.1 (σ (1, 1)).2.2 a b fun c => by
      obtain ⟨u, rfl⟩ := hσ c
      rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
      exact hab u
    exact ⟨fun p => (DFunLike.congr_fun ha p).symm.trans
        ((congrArg h (Subsingleton.elim _ 1)).trans (map_one h)),
      fun q => (DFunLike.congr_fun hb q).symm.trans
        ((congrArg h (Subsingleton.elim _ 1)).trans (map_one h))⟩
  -- the torus is onto the abelianisation of the outside
  set ab := Abelianization.of.comp sV
  have hab₁ : Function.Surjective ab := by
    have h := (pushout 1 ((QuotientGroup.mk' ab.range).comp Abelianization.of) fun u =>
      ((QuotientGroup.eq_one_iff (ab u)).2 (MonoidHom.mem_range.2 ⟨u, rfl⟩)).symm).2
    intro z
    induction z using QuotientGroup.induction_on with
    | H q => exact (QuotientGroup.eq_one_iff _).1 (h q)
  -- so its kernel is cyclic
  have hker : ab.ker ≤ (χ.comp sV).ker := fun u hu => by
    exact (Abelianization.lift_apply_of χ (sV u)).symm.trans
      ((congrArg (Abelianization.lift χ) hu).trans (map_one _))
  have := isCyclic_ker_of_ne_one hχ
  obtain ⟨δ, hδ⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).1
    (isCyclic_of_injective (Subgroup.inclusion hker) (Subgroup.inclusion_injective hker) :
      IsCyclic ab.ker)
  refine ⟨δ, ?_, fun χ' => ?_⟩
  swap
  · exact (Abelianization.lift_apply_of χ' (sV δ)).symm.trans ((congrArg (Abelianization.lift χ')
      (show ab δ = 1 from MonoidHom.mem_ker.1 (hδ ▸ Subgroup.mem_zpowers δ))).trans (map_one _))
  set iσ := FundamentalGroup.map (i.comp ((ContinuousMap.inclusion inter_subset_left).comp σ))
    (1, 1)
  set N := Subgroup.normalClosure {iσ δ} with hN
  -- the outside follows the torus into the quotient
  have hkill : ab.ker ≤ ((QuotientGroup.mk' N).comp iσ).ker := by
    rw [← hδ, Subgroup.zpowers_le]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have h := (pushout ((QuotientGroup.mk' N).comp (FundamentalGroup.map i _))
    ((QuotientGroup.lift ab.ker _ hkill).comp
      ((QuotientGroup.quotientKerEquivOfSurjective ab hab₁).symm.toMonoidHom.comp
        Abelianization.of))
    fun u => by
      have h' : (QuotientGroup.quotientKerEquivOfSurjective ab hab₁).symm (ab u) =
          QuotientGroup.mk u :=
        (MulEquiv.symm_apply_eq _).2 rfl
      show QuotientGroup.mk' N (FundamentalGroup.map i _ (sU u)) =
        QuotientGroup.lift ab.ker _ hkill ((QuotientGroup.quotientKerEquivOfSurjective ab hab₁).symm
          (ab u))
      rw [h', ← FundamentalGroup.map_comp_apply]
      rfl).1
  refine (Subgroup.eq_top_iff' N).2 fun z => ?_
  obtain ⟨p, rfl⟩ := hi z
  exact (QuotientGroup.eq_one_iff _).1 (h p)

variable {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- A compact manifold in space lies in a closed ball with its boundary collar: the interior and
the complement of a core cover the ball and meet in the open collar. -/
theorem exists_collar_cover (hc : IsCompact P) (hconn : IsConnected P)
    (hman : IsTopologicalManifold 3 P) (τ : C(Circle × Circle, P)) (hτ : IsEmbedding τ)
    (hrange : range τ = boundary 3 P) :
    ∃ (R : ℝ) (_ : 0 ≤ R) (U V : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R))
      (σ : C(Circle × Circle, ↥(U ∩ V))) (q : C(↥(U ∩ V), Circle × Circle))
      (e : ContinuousMap.HomotopyEquiv U P),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ IsPathConnected U ∧ IsPathConnected V ∧
        IsPathConnected (U ∩ V) ∧ Function.Surjective (FundamentalGroup.map σ (1, 1)) ∧
        (∀ z, q (σ z) = z) ∧
        τ.Homotopic (e.toFun.comp ((ContinuousMap.inclusion inter_subset_left).comp σ)) ∧
        ∃ r : C(V, ↥(closure Pᶜ)), ∀ z,
          (r ⟨(σ z).1, (σ z).2.2⟩ : EuclideanSpace ℝ (Fin 3)) = τ z := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨R, hR, U, V, k, Θ, e, hU, hV, hUV, hk0, -, hΘ, r, hr⟩ := exists_ball_cover hc hman
  let S := Ioo (0 : ℝ) (1 / 2)
  let ι : Circle × Circle ≃ₜ boundary 3 P :=
    hτ.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let lam : (Circle × Circle) × S ≃ₜ ↥(U ∩ V) := (ι.prodCongr (Homeomorph.refl S)).trans Θ
  -- the slice
  have hS : Convex ℝ S := convex_Ioo _ _
  let s₀ : S := ⟨1 / 4, by norm_num [S]⟩
  have : ContractibleSpace S := hS.contractibleSpace ⟨1 / 4, s₀.2⟩
  let σ₀ : C(Circle × Circle, (Circle × Circle) × S) :=
    (ContinuousMap.id _).prodMk (ContinuousMap.const _ s₀)
  have hσ₀ : Function.Surjective (FundamentalGroup.map σ₀ (1, 1)) := fun v => by
    refine ⟨FundamentalGroup.map ContinuousMap.fst _ v,
      (FundamentalGroup.prodMulEquiv (X := Circle × Circle) (Y := S) (1, 1) s₀).injective
        (Prod.ext ?_ (Subsingleton.elim _ _))⟩
    refine (FundamentalGroup.prodMulEquiv_fst _ _ _).trans ?_
    refine Eq.trans ?_ (FundamentalGroup.prodMulEquiv_fst _ _ _).symm
    exact (FundamentalGroup.map_comp_apply ContinuousMap.fst σ₀ (1, 1) _).symm.trans
      (FundamentalGroup.map_id_apply _ _)
  let σ : C(Circle × Circle, ↥(U ∩ V)) := (lam : C(_, _)).comp σ₀
  have hpcT : PathConnectedSpace ((Circle × Circle) × S) := by
    have := FundamentalGroup.pathConnectedSpace_torus
    infer_instance
  have hI : IsPathConnected (U ∩ V) :=
    isPathConnected_iff_pathConnectedSpace.2
      (lam.surjective.pathConnectedSpace lam.continuous)
  have : LocallyPathConnectedSpace
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  refine ⟨R, hR, U, V, σ, ContinuousMap.fst.comp ⟨lam.symm, lam.symm.continuous⟩, e, hU, hV, hUV,
    isPathConnected_of_cover hV hU (union_comm U V ▸ hUV) (inter_comm U V ▸ hI.isConnected),
    isPathConnected_of_cover hU hV hUV hI.isConnected, hI, fun v => ?_, fun z => ?_, ?_, r,
    fun z => hr (ι z) s₀⟩
  · obtain ⟨w, hw⟩ := (FundamentalGroup.map_homeomorph_bijective lam (σ₀ (1, 1))).2 v
    obtain ⟨u, rfl⟩ := hσ₀ w
    exact ⟨u, (FundamentalGroup.map_comp_apply _ _ _ _).trans hw⟩
  · show (lam.symm (lam (σ₀ z))).1 = z
    rw [lam.symm_apply_apply]
    rfl
  · refine ⟨⟨⟨fun p => k (ι p.2, ⟨(p.1 : ℝ) / 4, div_nonneg p.1.2.1 (by norm_num),
        by linarith [p.1.2.2]⟩), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
    · refine (congrArg k ?_).trans (hk0 (ι z))
      exact Prod.ext rfl (Subtype.ext (by simp))
    · show _ = e ⟨(Θ (ι z, s₀)).1, (Θ (ι z, s₀)).2.1⟩
      rw [hΘ]
      exact congrArg k (Prod.ext rfl (Subtype.ext (by simp [s₀, collarHeight])))

/-- **A killing class.**  A compact manifold in space bounded by one torus has a class of the
torus that normally generates its group and along which no map of the outside to the circle
winds. -/
theorem exists_killing_class (hc : IsCompact P) (hconn : IsConnected P)
    (hman : IsTopologicalManifold 3 P) (τ : C(Circle × Circle, P)) (hτ : IsEmbedding τ)
    (hrange : range τ = boundary 3 P) :
    ∃ δ, Subgroup.normalClosure {FundamentalGroup.map τ (1, 1) δ} = ⊤ ∧
      ∀ (f : EuclideanSpace ℝ (Fin 3) → Circle) (g : C(Circle × Circle, Circle)),
        ContinuousOn f (closure Pᶜ) → (∀ z, g z = f (τ z)) → circleHom g (1, 1) δ = 1 := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨R, hR, U, V, σ, q, e, hU, hV, hUV, hUc, hVc, hIc, hσ, hqσ, hτσ, r, hr⟩ :=
    exists_collar_cover hc hconn hman τ hτ hrange
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  have : IsManifold (𝓡∂ 3) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have hor : Manifold.IsOrientableB (𝓡∂ 3) P :=
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold
      (isOrientableManifold_of_isClosed hc.isClosed hman)
  obtain ⟨o⟩ := id hor
  let TM : Manifold3.BoundaryTori P 1 :=
    { torus := fun _ => τ
      isEmbedding := fun _ => hτ
      disjoint := Subsingleton.pairwise
      iUnion_range := by rw [iUnion_const, hrange, boundary_eq_modelBoundary] }
  obtain ⟨ψ, δ₀, hψ⟩ := Manifold3.CyclicSurgery.exists_hom_ne_one_on_boundaryTorus o TM
  set v₁ := (FundamentalGroup.torusEquiv (1 : Circle) 1).symm (.ofAdd 1, 1)
  set v₂ := (FundamentalGroup.torusEquiv (1 : Circle) 1).symm (1, .ofAdd 1)
  set a := (ψ (FundamentalGroup.map τ (1, 1) v₁)).toAdd
  set b := (ψ (FundamentalGroup.map τ (1, 1) v₂)).toAdd
  -- a map of the torus outside the line of those from inside
  obtain ⟨g, h, hgh⟩ := exists_circle_splitting hR hU hV hUV
    (((Circle.zpowMap (-b)).comp ContinuousMap.fst *
      (Circle.zpowMap a).comp ContinuousMap.snd).comp q)
  set gσ := g.comp ((ContinuousMap.inclusion inter_subset_left).comp σ)
  set hσV := h.comp ((ContinuousMap.inclusion inter_subset_right).comp σ)
  have hmul : hσV = ((Circle.zpowMap (-b)).comp ContinuousMap.fst *
      (Circle.zpowMap a).comp ContinuousMap.snd) * gσ := ContinuousMap.ext fun z => by
    refine (hgh (σ z)).trans ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.comp_apply, hqσ]
    rfl
  have hne : (circleHom h ⟨(σ (1, 1)).1, (σ (1, 1)).2.2⟩).comp (FundamentalGroup.map
      ((ContinuousMap.inclusion inter_subset_right).comp σ) (1, 1)) ≠ 1 := fun h1 => by
    have hval : ∀ v, (FundamentalGroup.torusEquiv 1 1 v).1 ^ (-b) *
        (FundamentalGroup.torusEquiv 1 1 v).2 ^ a * circleHom gσ (1, 1) v = 1 := fun v => by
      rw [← circleHom_monomial]
      refine (Circle.fundamentalGroupEquiv_map_mul _ gσ (1, 1) v).symm.trans ?_
      show circleHom _ (1, 1) v = 1
      rw [← hmul, circleHom_comp]
      exact DFunLike.congr_fun h1 v
    -- the inside map extends over the manifold
    let gP : C(P, Circle) := g.comp e.invFun
    have hgP : ∀ v, circleHom gP (τ (1, 1)) (FundamentalGroup.map τ (1, 1) v) =
        circleHom gσ (1, 1) v := fun v => by
      rw [← circleHom_comp]
      refine Circle.fundamentalGroupEquiv_map_eq_of_homotopic ?_ (1, 1) v
      refine ((ContinuousMap.Homotopic.refl gP).comp hτσ).trans ?_
      exact ((ContinuousMap.Homotopic.refl g).comp (e.left_inv.comp
        (ContinuousMap.Homotopic.refl ((ContinuousMap.inclusion inter_subset_left).comp σ))))
    have hdet := Manifold3.CyclicSurgery.det_toAdd_torusClassHom_eq_zero hor TM τ (fun _ => rfl) ψ
      (circleHom gP (τ (1, 1)))
    have h₁ := congrArg Multiplicative.toAdd (hval v₁)
    have h₂ := congrArg Multiplicative.toAdd (hval v₂)
    simp only [v₁, v₂, MulEquiv.apply_symm_apply, one_zpow, mul_one, one_mul, toAdd_mul,
      toAdd_zpow, toAdd_ofAdd, smul_eq_mul, toAdd_one] at h₁ h₂
    have hd : a * (circleHom gσ (1, 1) v₂).toAdd - b * (circleHom gσ (1, 1) v₁).toAdd = 0 := by
      rw [← hgP, ← hgP]
      exact hdet
    have hab : a * a + b * b = 0 := by linear_combination -hd + a * h₂ - b * h₁
    have ha0 : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hb0 : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    refine hψ ?_
    have hdec : δ₀ = v₁ ^ (FundamentalGroup.torusEquiv 1 1 δ₀).1.toAdd *
        v₂ ^ (FundamentalGroup.torusEquiv 1 1 δ₀).2.toAdd :=
      (FundamentalGroup.torusEquiv 1 1).injective (by
        simp only [v₁, v₂]
        rw [map_mul, map_zpow, map_zpow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
        exact Prod.ext (by simp [← ofAdd_zsmul]) (by simp [← ofAdd_zsmul]))
    show ψ (FundamentalGroup.map τ (1, 1) δ₀) = 1
    rw [hdec, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow,
      show ψ (FundamentalGroup.map τ (1, 1) v₁) = 1 from Multiplicative.toAdd.injective ha0,
      show ψ (FundamentalGroup.map τ (1, 1) v₂) = 1 from Multiplicative.toAdd.injective hb0,
      one_zpow, one_zpow, one_mul]
  have : SimplyConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).contractibleSpace
      (Metric.nonempty_closedBall.2 hR)
    inferInstance
  obtain ⟨δ, hδ, hout⟩ := exists_killing_class_of_cover hU hV hUV hUc hVc hIc σ hσ e.toFun
    (FundamentalGroup.mulEquivOfHomotopyEquiv e _).surjective hne
  -- back to the boundary
  obtain ⟨F⟩ := hτσ
  refine ⟨δ, ?_, fun f g' hf hg' => ?_⟩
  swap
  · let fV : C(V, Circle) := (⟨(closure Pᶜ).domRestrict f, hf.domRestrict⟩ : C(_, Circle)).comp r
    rw [show g' = fV.comp ((ContinuousMap.inclusion inter_subset_right).comp σ) from
      ContinuousMap.ext fun z => (hg' z).trans (congrArg f (hr z)).symm, circleHom_comp]
    exact hout _
  let m := FundamentalGroup.fundamentalGroupMulEquivOfPath (F.evalAt (1, 1))
  have hm := FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F (1, 1) δ
  refine Subgroup.map_injective (f := m.toMonoidHom) m.injective ?_
  rw [Subgroup.map_normalClosure _ _ m.surjective, image_singleton, Subgroup.map_top_of_surjective _
    m.surjective, ← hδ, hm]
  rfl

end LowDimensionalTopology.Tower

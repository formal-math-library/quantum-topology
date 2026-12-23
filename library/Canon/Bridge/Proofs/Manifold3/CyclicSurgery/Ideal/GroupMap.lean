/-
The fundamental group of a cusped manifold and the group of its structure.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Hyperbolic.CuspBasis
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Hyperbolic.LiftedHolonomy

/-!
# The group of the structure and the loops of the manifold

When the interior of a compact manifold has a complete hyperbolic structure, the group of the
structure is isomorphic to the fundamental group at any point so that the inverse of the element
that a closed curve represents is sent to a representative of the curve.

## Main results

* `Hyperbolic.CompleteStructure.exists_fundamentalGroup_mulEquiv`
* `Hyperbolic.CompleteStructure.exists_surjection_periph`: the preimage in `SL(2, ℂ)` over the
  fundamental group, with the lattice over the torus.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff MatrixGroups
open Path.Homotopic.Quotient renaming mk → qmk

namespace Hyperbolic

/-- In a simply connected covering by a group, the projection of a path to the translate of its
start, seen from the base point along a path to the start, gives the translating element. -/
theorem fundamentalGroupEquiv_conj_loop {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [Group G] [MulAction G E] [SimplyConnectedSpace E] {f : E → X}
    (hq : IsQuotientCoveringMap f G) {p₀ p : E} (β : Path p₀ p) (g : G) (α : Path p (g • p))
    (hg : Continuous fun z : E => g • z) :
    hq.fundamentalGroupEquiv (x := f p₀) ⟨p₀, rfl⟩ (FundamentalGroup.fromPath (qmk
      ((β.map hq.continuous).trans
        (((α.map hq.continuous).cast rfl (hq.map_smul g).symm).trans
          (β.map hq.continuous).symm)))) = MulOpposite.op g := by
  refine (hq.fundamentalGroupToMulOpposite_apply_eq_Iff (e := ⟨p₀, rfl⟩)).2 ?_
  let ey : f ⁻¹' {f p₀} := ⟨g • p₀, hq.map_smul g⟩
  refine (Subtype.ext_iff.1 (hq.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨p₀, rfl⟩) (ey := ey)
    (qmk (β.trans (α.trans (β.map hg).symm))) ?_)).symm
  refine congrArg qmk (Path.ext (funext fun t => ?_))
  change ((β.trans (α.trans (β.map hg).symm)).map hq.continuous) t =
    ((β.map hq.continuous).trans
      (((α.map hq.continuous).cast rfl (hq.map_smul g).symm).trans
        (β.map hq.continuous).symm)) t
  rw [Path.map_trans, Path.map_trans]
  simp only [Path.map_symm, Path.cast_coe, Path.trans_apply]
  split_ifs
  · rfl
  · rfl
  · exact hq.map_smul g

end Hyperbolic

namespace Hyperbolic.CompleteStructure

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The group of the structure is the fundamental group.** An element that a closed curve
represents is sent to the inverse of a representative of the curve. -/
theorem exists_fundamentalGroup_mulEquiv (S : CompleteStructure ((𝓡∂ 3).interior M)) (x : M) :
    ∃ θ : S.Γ ≃* FundamentalGroup M x, ∀ (c : C(Circle, M)) (γ : S.Γ),
      S.Represents Subtype.val c γ → FundamentalGroup.RepresentsLoop (θ γ)⁻¹ c := by
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  let y : (𝓡∂ 3).interior M := S.proj p₀
  have hq := S.proj_isQuotientCoveringMap
  let ex : S.proj ⁻¹' {y} := ⟨p₀, rfl⟩
  let e := hq.fundamentalGroupEquiv (x := y) ex
  obtain ⟨eM, heM, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 3) (F := M)
  have hincl : eM.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext heM
  let incl : C((𝓡∂ 3).interior M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let θ₁ : FundamentalGroup M (y : M) ≃* S.Γ :=
    (MulEquiv.ofBijective (FundamentalGroup.map incl y)
      (show Function.Bijective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ 3).interior M, M)) y) from
        hincl ▸ FundamentalGroup.map_bijective_of_homotopyEquiv eM y)).symm.trans
      (e.trans (MulEquiv.inv' S.Γ).symm)
  let P : Path x (y : M) := PathConnectedSpace.somePath _ _
  refine ⟨θ₁.symm.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath P).symm,
    fun c γ hγ => ?_⟩
  obtain ⟨a, H, ha, hH0, hH1⟩ := hγ
  -- the lift through the base point
  let β : Path p₀ (a 0) := PathConnectedSpace.somePath _ _
  let α : Path (a 0) ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a 0)) := ⟨⟨a, a.continuous⟩, rfl, ha⟩
  let q : Path y (S.proj (a 0)) := β.map hq.continuous
  let L : Path (S.proj (a 0)) (S.proj (a 0)) :=
    (α.map hq.continuous).cast rfl (hq.map_smul γ).symm
  let Q : Path y y := q.trans (L.trans q.symm)
  have hQ : e (FundamentalGroup.fromPath (qmk Q)) = MulOpposite.op γ :=
    fundamentalGroupEquiv_conj_loop hq β γ α (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).continuous
  have hθ : θ₁ (FundamentalGroup.map incl y (FundamentalGroup.fromPath (qmk Q))) = γ⁻¹ := by
    show (MulEquiv.inv' S.Γ).symm (e ((MulEquiv.ofBijective _ _).symm (FundamentalGroup.map incl y
      (FundamentalGroup.fromPath (qmk Q))))) = _
    rw [show (MulEquiv.ofBijective _ _).symm (FundamentalGroup.map incl y
        (FundamentalGroup.fromPath (qmk Q))) = FundamentalGroup.fromPath (qmk Q)
      from (MulEquiv.symm_apply_eq _).2 rfl, hQ]
    rfl
  rw [← map_inv, MulEquiv.trans_apply, ← hθ, MulEquiv.symm_apply_apply,
    ← FundamentalGroup.representsLoop_mulEquivOfPath_iff P, MulEquiv.apply_symm_apply,
    FundamentalGroup.representsLoop_iff_exists_homotopic]
  -- the loop is freely homotopic to the curve
  let Q' : Path (y : M) y := Q.map incl.continuous
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap Q'
  refine ⟨Q', ℓ, rfl, fun t => (hℓ t).symm, ?_⟩
  obtain ⟨ℓL, hℓL⟩ := FundamentalGroup.exists_circleMap (L.map incl.continuous)
  refine (FundamentalGroup.homotopic_of_conj (q.map incl.continuous) (L.map incl.continuous)
    (fun t => ?_) hℓL).trans ?_
  · rw [hℓ]
    simp only [Q', Q, Path.map_trans, Path.map_symm]
  · exact ⟨
      { toFun := fun w => H (w.2, unitInterval.symm w.1)
        continuous_toFun := H.continuous.comp (by fun_prop)
        map_zero_left := fun w => by
          obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
          rw [unitInterval.symm_zero, hℓL]
          exact hH1 s
        map_one_left := fun w => by rw [unitInterval.symm_one]; exact hH0 w }⟩

/-- **The preimage in `SL(2, ℂ)` over the fundamental group.** A lattice over the meridian and the
longitude lies over the loops of the torus, up to inversion and conjugation. -/
theorem exists_surjection_periph (T : Manifold3.BoundaryTori M 1)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (c : S.CuspBasis 1)
    (hslope : ∀ p q, S.HasSlope Subtype.val (T.curve 0 p q) (c.meridian 0) (c.longitude 0) p q)
    (ι : Multiplicative (ℤ × ℤ) →* S.Γ.comap moebius)
    (hι : ∀ v : ℤ × ℤ, moebius.subgroupComap S.Γ (ι (.ofAdd v)) =
      c.meridian 0 ^ v.1 * c.longitude 0 ^ v.2)
    (hπ : Function.Surjective (moebius.subgroupComap S.Γ)) :
    ∃ π : S.Γ.comap moebius →* FundamentalGroup M (T.torus 0 (1, 1)),
      Function.Surjective π ∧ π.ker = (moebius.subgroupComap S.Γ).ker ∧
      ∀ (a : FundamentalGroup (Circle × Circle) (1, 1)) (v : ℤ × ℤ),
        FundamentalGroup.torusEquiv 1 1 a =
          (Multiplicative.ofAdd v.1, Multiplicative.ofAdd v.2) →
        IsConj (π (ι (.ofAdd v)))⁻¹
          (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) a) := by
  obtain ⟨θ, hθ⟩ := S.exists_fundamentalGroup_mulEquiv (T.torus 0 (1, 1))
  refine ⟨θ.toMonoidHom.comp (moebius.subgroupComap S.Γ), θ.surjective.comp hπ,
    Subgroup.ext fun z => ?_, fun a v hv => ?_⟩
  · simp [MonoidHom.mem_ker]
  · have h₁ := hθ ⟨T.curve 0 v.1 v.2, T.continuous_curve 0 v.1 v.2⟩ _
      (hslope v.1 v.2).represents
    rw [MonoidHom.comp_apply, hι]
    refine h₁.isConj ?_
    have ha : FundamentalGroup.RepresentsLoop a
        (⟨fun z : Circle => (z ^ v.1, z ^ v.2), by fun_prop⟩ : C(Circle, Circle × Circle)) := by
      rw [Torus.representsLoop_iff, Torus.loopClass_slopeMap]
      exact ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    exact ha.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩

end Hyperbolic.CompleteStructure

end

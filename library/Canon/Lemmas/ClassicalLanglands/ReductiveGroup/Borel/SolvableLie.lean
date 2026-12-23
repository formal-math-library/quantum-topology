/-
The Lie algebra of a connected subgroup with solvable points.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.LieIdeal
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.TraceForm
import Canon.Lemmas.RepresentationTheory.LieKolchin

/-!
# Solvable subgroups have solvable Lie algebras

The functions on a smooth connected closed subgroup form a domain that embeds into the functions
on its points, so by the theorem of Lie and Kolchin its solvable group of points has, in every
representation, an eigenvector modulo each stable subspace.  A subspace stable under the points is
stable under the Lie algebra, so the Lie algebra is triangular: products with brackets act
nilpotently and have trace zero, and the Lie algebra is solvable by Cartan's criterion.

See more: Szamuely, Lectures on linear algebraic groups, Theorem 8.1, Remark 9.4; Conrad, Reductive
group schemes.

## Main results

* `HopfAlgebra.lieAction_mem_of_forall_point`: stability under points passes to the Lie algebra.
* `HopfAlgebra.traceForm_lie_eq_zero_of_isSolvable_pointsOn`: the trace form kills brackets.
* `LieModule.isSolvable_of_forall_traceForm_lie`: Cartan's criterion for a faithful module.
* `HopfAlgebra.isSolvable_idealLie`: the Lie algebra is solvable.
-/

noncomputable section

open Module WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie algebra with a faithful representation in which the trace form kills the brackets
against everything is solvable. -/
theorem LieModule.isSolvable_of_forall_traceForm_lie {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K L]
    (hM : Function.Injective (toEnd K L M))
    (h : ∀ x y z : L, traceForm K L M x ⁅y, z⁆ = 0) : LieAlgebra.IsSolvable L := by
  let D := LieAlgebra.derivedSeries K L 1
  have hspan : ∀ d ∈ D, ∀ x, traceForm K L M x d = 0 := by
    intro d hd x
    have hd' : d ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L L)⁆ := hd
    clear hd
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hd'
    induction hd' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, -, b, -, rfl⟩ := hy
      exact h x a b
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have hzero : traceForm K D M = 0 :=
    LinearMap.ext fun a => LinearMap.ext fun b => hspan b.1 b.2 a.1
  have hinj : Function.Injective (toEnd K D M) := fun a b hab => Subtype.ext (hM hab)
  obtain ⟨n, hn⟩ :=
    @LieAlgebra.IsSolvable.solvable K D _ _ _ (isSolvable_of_traceForm_eq_zero hinj hzero)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  refine LieAlgebra.IsSolvable.mk (R := K) (k := n + 1) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
  exact hn

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {J : Ideal H}
  (hJ : IsOppositeBorelPair.IsSmoothConnected k J)

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The members of the group of points of a Hopf ideal kill it. -/
theorem apply_eq_zero_of_mem_pointsOn [J.IsHopfIdeal k] {g : (WithConv (H →ₐ[k] k))ˣ}
    (hg : g ∈ pointsOn k J) {a : H} (ha : a ∈ J) : g.val.ofConv a = 0 := by
  induction hg using Subgroup.closure_induction generalizing a with
  | mem x hx => exact hx a ha
  | one =>
    rw [Units.val_one]
    simpa using (inferInstance : J.IsHopfIdeal k).counit_eq_zero ha
  | mul x y _ _ hx hy =>
    exact HopfPoint.mul_apply_eq_zero J (fun b hb => hx hb) (fun b hb => hy hb) ha
  | inv x _ hx => exact HopfPoint.inv_apply_eq_zero J (fun b hb => hx hb) ha

omit [CharZero k] in
include hJ in
/-- A function that vanishes at the points of a smooth connected subgroup vanishes on it. -/
theorem mem_of_forall_pointsOn [IsDomain (H ⧸ J)] {a : H}
    (h : ∀ g ∈ pointsOn k J, g.val.ofConv a = 0) : a ∈ J := by
  have := hJ.1
  have : Algebra.FiniteType k (H ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (IsNilpotent.eq_zero
    (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k fun p => ?_))
  let g : WithConv (H →ₐ[k] k) := toConv (p.comp (Ideal.Quotient.mkₐ k J))
  refine h (Units.mk g g⁻¹ (mul_inv_cancel g) (inv_mul_cancel g))
    (Subgroup.subset_closure fun b hb => ?_)
  simp [g, Ideal.Quotient.eq_zero_iff_mem.2 hb]

include hJ in
/-- A subspace stable under the points of a smooth connected subgroup is stable under its Lie
algebra. -/
theorem lieAction_mem_of_forall_point (M : FDComod k H) {W : Submodule k M}
    (hW : ∀ g ∈ pointsOn k J, ∀ w ∈ W, FDComod.act g.val.ofConv.toLinearMap M w ∈ W)
    {ξ : PointDerivation k H} (hξ : ∀ a ∈ J, PointDerivation.toForm k H ξ a = 0)
    {w : M} (hw : w ∈ W) : FDComod.lieAction M ξ w ∈ W := by
  have := hJ.1
  have := hJ.2.2
  have : Algebra.FiniteType k (H ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  have := isDomain_of_connectedSpace k (H ⧸ J)
  rw [FDComod.lieAction_apply, FDComod.act_mem_iff_forall_apply]
  exact fun η hη => hξ _ (mem_of_forall_pointsOn hJ fun g hg =>
    (FDComod.act_mem_iff_forall_apply _).1 (hW g hg w hw) η hη)

variable (hsolv : Group.IsSolvable (pointsOn k J))

include hJ hsolv in
/-- The points of a connected subgroup with solvable points have an eigenvector modulo every
proper stable subspace. -/
theorem exists_point_eigenvector_mod (M : FDComod k H) {W : Submodule k M} (hW : W ≠ ⊤)
    (hstable : ∀ g ∈ pointsOn k J, ∀ w ∈ W, FDComod.act g.val.ofConv.toLinearMap M w ∈ W) :
    ∃ v ∉ W, ∀ g ∈ pointsOn k J, ∀ w ∈ W ⊔ Submodule.span k {v},
      FDComod.act g.val.ofConv.toLinearMap M w ∈ W ⊔ Submodule.span k {v} := by
  have := hJ.1
  have := hJ.2.2
  have : Algebra.FiniteType k (H ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  have := isDomain_of_connectedSpace k (H ⧸ J)
  have := hsolv
  let ρ : Representation k (pointsOn k J) M :=
    { toFun := fun g => M.toRightComodule.convAction (toConv g.1.val.ofConv.toLinearMap)
      map_one' := by
        rw [OneMemClass.coe_one, Units.val_one, AlgHom.toLinearMap_convOne, map_one]
      map_mul' := fun g g' => by
        rw [Subgroup.coe_mul, Units.val_mul, AlgHom.toLinearMap_convMul, map_mul] }
  let ev : (H ⧸ J) →ₐ[k] (pointsOn k J → k) := AlgHom.pi fun g =>
    Ideal.Quotient.liftₐ J g.1.val.ofConv fun a ha => apply_eq_zero_of_mem_pointsOn g.2 ha
  have hev : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun x hx => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (mem_of_forall_pointsOn hJ fun g hg => congrFun hx ⟨g, hg⟩)
  have : NoZeroDivisors ev.range :=
    ((AlgEquiv.ofInjective ev hev).toMulEquiv.isDomain_iff.1 inferInstance).to_noZeroDivisors
  have hinv : ∀ (g : pointsOn k J) (a : H), (g⁻¹ : pointsOn k J).1.val.ofConv a =
      g.1.val.ofConv (HopfAlgebra.antipode k a) := fun g a => by
    rw [Subgroup.coe_inv, Units.inv_eq_of_mul_eq_one_right (mul_inv_cancel g.1.val)]
    rfl
  obtain ⟨v, hv, hg⟩ := Representation.exists_eigenvector_mod_of_isSolvable ρ ev.range
    (fun φ m =>
      ⟨⟨Ideal.Quotient.mk J (FDComod.coeffMap M φ m), funext fun g =>
          (FDComod.apply_act M φ g.1.val.ofConv.toLinearMap m).symm⟩,
        ⟨Ideal.Quotient.mk J (HopfAlgebra.antipode k (FDComod.coeffMap M φ m)), funext fun g =>
          ((FDComod.apply_act M φ (g⁻¹ : pointsOn k J).1.val.ofConv.toLinearMap m).trans
            (hinv g _)).symm⟩⟩)
    hW fun g w hw => hstable g.1 g.2 w hw
  refine ⟨v, hv, fun g hgJ w hw => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨d, hd⟩ := hg ⟨g, hgJ⟩
  rw [map_add, map_smul]
  refine add_mem (Submodule.mem_sup_left (hstable g hgJ x hx)) (Submodule.smul_mem _ c ?_)
  exact Submodule.mem_sup.2 ⟨_, hd, _, Submodule.mem_span_singleton.2 ⟨d, rfl⟩, sub_add_cancel _ _⟩

include hJ hsolv in
/-- The trace form of a representation kills the brackets of the Lie algebra of a connected
subgroup with solvable points against that Lie algebra. -/
theorem traceForm_lie_eq_zero_of_isSolvable_pointsOn (M : FDComod k H)
    {a c d : PointDerivation k H} (ha : ∀ f ∈ J, PointDerivation.toForm k H a f = 0)
    (hc : ∀ f ∈ J, PointDerivation.toForm k H c f = 0)
    (hd : ∀ f ∈ J, PointDerivation.toForm k H d f = 0) :
    LinearMap.trace k M (FDComod.lieAction M a * FDComod.lieAction M ⁅c, d⁆) = 0 := by
  have := hJ.1
  set T := FDComod.lieAction M a * FDComod.lieAction M ⁅c, d⁆ with hT
  suffices key : ∀ W : Submodule k M,
      (∀ g ∈ pointsOn k J, ∀ w ∈ W, FDComod.act g.val.ofConv.toLinearMap M w ∈ W) →
        ∃ n, ∀ m, (T ^ n) m ∈ W by
    obtain ⟨n, hn⟩ := key ⊥ fun g _ w hw => by
      rw [(Submodule.mem_bot k).1 hw, map_zero]; exact zero_mem _
    exact (LinearMap.isNilpotent_trace_of_isNilpotent
      ⟨n, LinearMap.ext fun m => (Submodule.mem_bot k).1 (hn m)⟩).eq_zero
  intro W
  induction W using (wellFounded_gt (α := Submodule k M)).induction with
  | _ W ih =>
    intro hW
    by_cases htop : W = ⊤
    · exact ⟨0, fun m => htop ▸ Submodule.mem_top⟩
    obtain ⟨v, hv, hW'⟩ := exists_point_eigenvector_mod hJ hsolv M htop hW
    set W' := W ⊔ Submodule.span k {v} with hW'_def
    have hvW' : v ∈ W' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hlt : W < W' := lt_of_le_of_ne le_sup_left fun e => hv (e ▸ hvW')
    obtain ⟨n, hn⟩ := ih W' hlt hW'
    have hL : ∀ ξ : PointDerivation k H, (∀ f ∈ J, PointDerivation.toForm k H ξ f = 0) →
        (∀ w ∈ W, FDComod.lieAction M ξ w ∈ W) ∧
          ∃ r : k, FDComod.lieAction M ξ v - r • v ∈ W := fun ξ hξ => by
      refine ⟨fun w hw => lieAction_mem_of_forall_point hJ M hW hξ hw, ?_⟩
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        Submodule.mem_sup.1 (lieAction_mem_of_forall_point hJ M hW' hξ hvW')
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact ⟨r, by rw [← hxy, add_sub_cancel_right]; exact hx⟩
    obtain ⟨haW, α, hα⟩ := hL a ha
    obtain ⟨hcW, γ, hγ⟩ := hL c hc
    obtain ⟨hdW, δ, hδ⟩ := hL d hd
    have hcd : ∀ w ∈ W', FDComod.lieAction M ⁅c, d⁆ w ∈ W := by
      intro w hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_add, map_smul, LieHom.map_lie, Ring.lie_def]
      simp only [LinearMap.sub_apply, Module.End.mul_apply]
      refine add_mem (sub_mem (hcW _ (hdW _ hx)) (hdW _ (hcW _ hx))) (W.smul_mem r ?_)
      convert add_mem (sub_mem (hcW _ hδ) (hdW _ hγ))
        (sub_mem (W.smul_mem δ hγ) (W.smul_mem γ hδ)) using 1
      simp only [map_sub, map_smul]
      module
    exact ⟨n + 1, fun m => by
      rw [pow_succ', Module.End.mul_apply, hT, Module.End.mul_apply]
      exact haW _ (hcd _ (hn m))⟩

section

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

include hJ hsolv in
/-- **A connected subgroup with solvable points has a solvable Lie algebra.** -/
theorem isSolvable_idealLie [J.IsHopfIdeal k] : LieAlgebra.IsSolvable (idealLie k J) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (fun ξ η h => sub_eq_zero.1
      (eq_zero_of_action_eq_zero hM (by rw [action_eq_lieAction, map_sub]; exact sub_eq_zero.2 h)))
  refine LieModule.isSolvable_of_forall_traceForm_lie (M := M)
    (fun a b h => Subtype.ext (sub_eq_zero.1 (eq_zero_of_action_eq_zero hM
      (by rw [action_eq_lieAction, map_sub]; exact sub_eq_zero.2 h)))) fun x y z => ?_
  exact traceForm_lie_eq_zero_of_isSolvable_pointsOn hJ hsolv M x.2 y.2 z.2

end

end HopfAlgebra

end

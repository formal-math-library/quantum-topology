/-
Lemmas only: the terms of the skein-valued count as a value of curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Deformation
import Canon.Lemmas.Algebra.LaurentSeriesSpecialize
import Canon.Lemmas.BareCurves.ChainSystems
import Canon.Lemmas.BareCurves.ClosedFactor
import Canon.Lemmas.BareCurves.LinkValue
import Canon.Lemmas.BareCurves.OfficialHits
import Canon.Lemmas.BareCurves.Value.Order
import Canon.Lemmas.BareCurves.ValueTop

/-!
# The contributions of curves to the skein-valued count

The count of the curves with boundary on a brane has the terms `z ^ (-χ) a ^ (u · C) ⟨∂u⟩`.  For a
deformation of branes these terms are the values of a function of all curves that satisfies the
relations at the nodes.

## Main result

* `BareCurves.exists_isCurveValue`: the function.
-/

open AlgebraicTopology Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Set ℂ} {J : ℝ → EndoField E X} {i : thickening F → X} [ConnectedSpace (thickening F)]
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}

/-- **The contributions of curves**: for a deformation of branes there is a value of curves which is
the contribution `z ^ (-χ) a ^ (u · C) ⟨∂u⟩` of the transverse curves without closed components, and
zero for curves with a closed component `v` such that `a ^ (v · C) = b v`.  A closed surface off the
four-chain contributes a factor.  The path of structures may be run through at any smooth speed. -/
theorem exists_isCurveValue (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hic : IsClosed (range i)) (hJ : ∀ t, IsSmoothFamily J t)
    (hJ' : ∀ t, IsAlmostComplexStructure (J t)) {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hL : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    {room : X → Room} (hr : IsOpenEmbedding room) (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room)
    (hro : ∀ t, (almostComplexOrientation (hJ' t)).Preserves roomOrientation room)
    (B : ∀ s, Brane (J s) i 𝔰) (hB : IsDeformation B) {b : BareMap (∅ : Set X) → Scalars}
    (hb : IsHomotopyInvariant b) (hb' : ∀ v, ∀ n < 0, (b v).coeff n = 0) :
    ∃ T : ℝ × BareMap (range i) → CountSkein F,
      (∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → IsCurveValue (fun t => J (τ t)) i (thickeningOrientation F)
        fun q => T (τ q.1, q.2)) ∧
      (∀ q : ℝ × BareMap (range i), T q ∈ orderSubgroup F (-eulerCharacteristic q.2.carrier)) ∧
      (∀ t u, IsClean E u → IsEdgeHolomorphic (J t) u.toFun → (B t).chain.IsTransverse u.toFun →
        ((∀ (p : u.carrier) (hp : p ∉ openPart u.carrier), b (closedComponent u p hp) = 0) →
          ∀ D, IsBoundaryLink i (B t).field u.toFun D →
            T (t, u) = (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
              (HahnSeries.single (-eulerCharacteristic u.carrier)
                (LaurentPolynomial.T ((B t).chain.linkingNumber (hJ' t) u.toFun)) : Scalars) •
                  linkClass D) ∧
        ∀ (p : u.carrier) (hp : p ∉ openPart u.carrier),
          ((framingVar ^ hitNumber (B t).chain.orientation (connectedComponent p)
            (room ∘ u.toFun) (room ∘ (B t).chain.toFun) : Scalarsˣ) : Scalars) =
              b (closedComponent u p hp) → T (t, u) = 0) ∧
      ∀ t (u v : BareMap (range i)), IsClean E (u.sum v) →
        IsEdgeHolomorphic (J t) (u.sum v).toFun → (𝓡∂ 2).boundary u.carrier = ∅ →
        (∀ p, u.toFun p ∉ range (B t).chain.toFun) → v ∈ BareMap.reduced (range i) →
        (∀ (p : u.carrier) hp, b (closedComponent (u.sum v) (.inl p) hp) = 0) →
          T (t, u.sum v) = (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
            (HahnSeries.single (-eulerCharacteristic u.carrier) 1 : Scalars) • T (t, v) := by
  obtain ⟨-, hB1, φ, hφ, hB2, hB3⟩ := hB
  obtain ⟨C, hC, hCd, hCh⟩ := exists_chainSystem (part := fun _ => ()) hi hic hJ
    (fun t m x y h => eq_zero_of_threefoldDeriv_eq (hL t) (hσ t) h) hr hrs
    (fun t _ => hro t) hB1 (fun t m => (B t).chain.isFourChain.field_ne_zero m)
    (piece := fun _ => thickening F) (fun _ => le_rfl) (fun m hm k => iff_of_true hm rfl)
    (fun _ t => (B t).chain) (fun _ => φ) (fun _ => hφ) (fun _ => hB2) (fun _ => hB3)
    (fun _ _ _ _ h => absurd rfl h)
  let z : Scalarsˣ := isUnit_rootVar_sub_inv.unit
  have hΦ : IsSkeinValue (fun _ => ()) (fun _ => framingVar) (z : Scalars) (linkClass (F := F)) :=
    isSkeinValue_linkClass F
  refine ⟨C.value (fun _ => framingVar) z b linkClass, fun τ => C.isCurveValue_comp hi (by simp)
    hΦ hb, fun q => ?_, fun t u hu hu' ht => ⟨fun hu0 D hD => ?_, fun p hp h => ?_⟩,
      fun t u v hw hw' hu hu0 hv hb0 => ?_⟩
  · refine C.value_mem_orderSubgroup rfl (fun _ n hn => ⟨HahnSeries.coeff_single_of_ne hn.ne,
      HahnSeries.coeff_single_of_ne hn.ne⟩) hb' (fun D => ?_) q.1 q.2
    exact AddSubgroup.subset_closure ⟨D, 1, fun n hn => by rw [HahnSeries.coeff_one, if_neg hn.ne],
      (one_smul _ _).symm⟩
  · have h1 : hitNumber (B t).chain.orientation univ (room ∘ u.toFun) (room ∘ (B t).chain.toFun) =
        (B t).chain.linkingNumber (hJ' t) u.toFun :=
      (hasHits_linkingNumber (hJ' t) (hσ t) (hL t) (B t).chain hr.injective hrs (hro t) ht
        hu'.2).hitNumber_eq isOpen_univ (hr.continuous.comp u.continuous_toFun).continuousOn
          (hr.continuous.comp (B t).chain.isFourChain.contMDiff.continuous)
    rw [C.value_eq_finprod_smul (by simp) hi hΦ hu hu' hu0
        (fun m _ => ⟨1, one_pos, (hCd t m).trans (one_smul ..).symm⟩) hD, Fintype.prod_unique, hCh,
      h1, Units.val_mul, coe_zpow_eq_single rfl]
    congr 2
    refine (congrArg (_ * ·) (LaurentSeries.val_varUnit_zpow ℚ _)).trans ?_
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
  · have hs : C.IsSkew (t, 0) u := fun p hp => by
      obtain ⟨m, hm, h⟩ := ht.exists_linearIndependent p hp
      exact ⟨m, hm, (hCd t m).symm ▸ h⟩
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
    have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
    have h1 : C.factor (fun _ => framingVar) b (t, 0) u p = 0 := by
      rw [ChainSystem.factor, dif_neg hp, Fintype.prod_unique, hCh, h, sub_self, mul_zero]
    have h2 : Quotient.out (ConnectedComponents.mk p) ∈ connectedComponent p :=
      ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _)
    rw [C.value_eq_valueAt hi (by simp) hΦ hu hu' (by simp) hs, ChainSystem.valueAt,
      finprod_eq_zero _ (ConnectedComponents.mk p) ((C.factor_eq_of_mem h2).trans h1) (toFinite _),
      zero_smul]
  · rw [C.value_sum_of_closed (by simp) hi hΦ hw hw' hu (fun _ => ?_) hv hb0,
      coe_zpow_eq_single rfl]
    have h1 : hitSet univ (room ∘ u.toFun) (room ∘ (B t).chain.toFun) = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hu0 q.1 ⟨q.2, (hr.injective hq.2.2).symm⟩
    rw [hCh]
    exact ((hasHits_empty_iff.2 rfl).mono (empty_subset _) (h1 ▸ empty_subset _)).hitNumber_eq
      isOpen_univ (hr.continuous.comp u.continuous_toFun).continuousOn
        (hr.continuous.comp (B t).chain.isFourChain.contMDiff.continuous)

end BareCurves

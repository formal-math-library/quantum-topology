/-
The value of a curve whose closed components count with their signs and hits.
-/
import Canon.Lemmas.BareCurves.HitParts
import Canon.Lemmas.BareCurves.ValueField

/-!
# The value of a curve whose closed components count with their signs and hits

The boundary of a curve is a framed link.  If the factor of each closed component is its sign times
that of its hits, then the value of the curve is that of this link, up to the signs and the factors
of the Euler characteristic and of the hits.

## Main results

* `BareCurves.ChainSystem.value_eq_finprod_smul`: the value of such a curve.
* `BareCurves.ChainSystem.value_eq`: the value of a curve without closed components.
-/

open AlgebraicTopology Homfly Manifold Metric Set SkeinCount SkeinStructure.BandBridge
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Components with boundary have the sign `1`. -/
private theorem closedSign_eq_one {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {p : S} (hp : p ∈ openPart S) : closedSign p = 1 :=
  if_pos hp

namespace ChainSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : SkeinCount.thickening F → X} {R : Type*} [CommRing R] {a : ι → Rˣ}
  {b : BareMap (∅ : Set X) → R}

section Hits

variable (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i) {t : ℝ}
  {u : BareMap (range i)} (hu : IsClean E u) (hu' : IsEdgeHolomorphic (J t) u.toFun) {η : R3}
  (hη : η ∈ ball 0 1) (h : C.IsSkew (t, η) u)
include hi hu hu' hη h

/-- The hits of disjoint unions of components add up. -/
private theorem hits_union (k : ι) {K K' : Set u.carrier} (hK : IsClopen K) (hK' : IsClopen K')
    (hd : Disjoint K K') :
    C.hits k (t, η) u (K ∪ K') = C.hits k (t, η) u K + C.hits k (t, η) u K' :=
  (C.hasHits hi hu' hu hη h k (hK.union hK')).unique (hK.union hK').isOpen
    (C.isOpenEmbedding_room.continuous.comp u.continuous_toFun).continuousOn
    (C.isWall k t η hη).contMDiff.continuous
    ((C.hasHits hi hu' hu hη h k hK).add hd (C.hasHits hi hu' hu hη h k hK'))

/-- The factors of closed components that count with their signs and hits. -/
theorem finprod_factor_mul [Fintype ι]
    (hb : ∀ (p : u.carrier) (hp : p ∉ openPart u.carrier), b (closedComponent u p hp) = 0) :
    (∏ᶠ K : ConnectedComponents u.carrier, C.factor a b (t, η) u (Quotient.out K)) *
        ((∏ k, a k ^ C.hits k (t, η) u (openPart u.carrier) : Rˣ) : R) =
      (((∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K) : ℤˣ) : ℤ) : R) *
        ((∏ k, a k ^ C.hits k (t, η) u univ : Rˣ) : R) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents u.carrier)
  have hc (p : u.carrier) : IsClopen (connectedComponent p) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have h1 (s : Finset (ConnectedComponents u.carrier)) :
      (∏ K ∈ s, C.factor a b (t, η) u (Quotient.out K)) *
          ((∏ k, a k ^ C.hits k (t, η) u (openPart u.carrier) : Rˣ) : R) =
        (((∏ K ∈ s, closedSign (Quotient.out K) : ℤˣ) : ℤ) : R) *
          ((∏ k, a k ^ C.hits k (t, η) u (openPart u.carrier ∪
            ⋃ K ∈ s, connectedComponent (Quotient.out K)) : Rˣ) : R) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert K s hK ih =>
      rw [Finset.prod_insert hK, mul_assoc, ih, Finset.set_biUnion_insert, union_left_comm,
        Finset.prod_insert hK, factor]
      by_cases hp : Quotient.out K ∈ openPart u.carrier
      · have h2 : connectedComponent (Quotient.out K) ⊆ openPart u.carrier := fun q hq => by
          rw [openPart, mem_ofPred, ← connectedComponent_eq hq]
          exact hp
        rw [dif_pos hp, one_mul, union_eq_self_of_subset_left (h2.trans subset_union_left),
          closedSign_eq_one hp, one_mul]
      · have h2 : Disjoint (connectedComponent (Quotient.out K))
            (openPart u.carrier ∪ ⋃ K' ∈ s, connectedComponent (Quotient.out K')) := by
          refine disjoint_left.2 fun q hq hq' => ?_
          rcases hq' with hq' | hq'
          · rw [openPart, mem_ofPred, ← connectedComponent_eq hq] at hq'
            exact hp hq'
          · obtain ⟨K', hK', hq'⟩ := mem_iUnion₂.1 hq'
            have h3 : K' = K := (Quotient.out_eq K').symm.trans <|
              (ConnectedComponents.coe_eq_coe'.2 hq').symm.trans <|
                (ConnectedComponents.coe_eq_coe'.2 hq).trans (Quotient.out_eq K)
            exact hK (h3 ▸ hK')
        have h3 : IsClopen (openPart u.carrier ∪ ⋃ K' ∈ s, connectedComponent (Quotient.out K')) :=
          isClopen_openPart.union (s.finite_toSet.isClopen_biUnion fun K' _ => hc _)
        simp only [C.hits_union hi hu hu' hη h _ (hc _) h3 h2, zpow_add, Finset.prod_mul_distrib,
          Units.val_mul, Int.cast_mul, dif_neg hp, hb _ hp]
        ring
  have h2 : openPart u.carrier ∪ ⋃ K : ConnectedComponents u.carrier, ⋃ _ : K ∈ Finset.univ,
      connectedComponent (Quotient.out K) = univ := eq_univ_of_forall fun p =>
    Or.inr (mem_iUnion₂.2 ⟨ConnectedComponents.mk p, Finset.mem_univ _,
      ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _).symm⟩)
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, h1, h2]

end Hits

variable [IsManifold 𝓘(ℝ, E) ∞ X] [Fintype ι] {V : Type*} [AddCommGroup V] [Module R V] {z : Rˣ}
  {Φ : ClosedLink F → V}

/-- **The value of a curve whose closed components count with their signs and hits**, when the field
of the chains is a positive multiple of the field that frames its boundary. -/
theorem value_eq_finprod_smul (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i)
    (hΦ : IsSkeinValue part a (z : R) Φ) {t : ℝ} {u : BareMap (range i)} (hu : IsClean E u)
    (hu' : IsEdgeHolomorphic (J t) u.toFun)
    (hb : ∀ (p : u.carrier) (hp : p ∉ openPart u.carrier), b (closedComponent u p hp) = 0)
    {w : ∀ m : SkeinCount.thickening F, TangentSpace (𝓡 3) m}
    (hw : ∀ m : SkeinCount.thickening F, i m ∈ range u.toFun →
      ∃ c : ℝ, 0 < c ∧ C.direction (t, 0) m = c • w m)
    {D : ClosedLink F} (hD : IsBoundaryLink i w u.toFun D) :
    C.value a z b Φ (t, u) =
      (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
        ((z ^ (-eulerCharacteristic u.carrier) * ∏ k, a k ^ C.hits k (t, 0) u univ : Rˣ) : R) •
          Φ D := by
  obtain ⟨γ, hγ1, hγ2, hγ3, h⟩ := hD
  choose c hc hc1 hc2 using h
  have hγ : IsBoundaryLoops γ := ⟨fun j => ⟨(hγ1 j).1, fun s => ⟨(hγ1 j).2 s, hγ2 j s⟩⟩, hγ3⟩
  have hD1 (j) : (fun s => (c j s : R3)) = (D.1.2.2.2 j).1 := funext fun s => (hc1 j s).symm
  have hcs (j) : ContDiff ℝ ∞ fun s => (c j s : R3) := hD1 j ▸ (D.2.2.1 j).1
  have hcd (j s) := mfderiv_of_boundaryLoop (hi.contMDiff.mdifferentiable (by simp))
    (hu.1.mdifferentiable (by simp)) ((hγ1 j).1.mdifferentiable (by simp)) (fun t => (hγ2 j t).1)
    ((hcs j).differentiable (by simp)) (hc j) s
  have hcw (j s) := hw (c j s) ⟨_, (hc j s).symm⟩
  have h1 : C.IsSkew (t, 0) u := fun p hp => by
    obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ3 p hp
    obtain ⟨e, he, h1⟩ := hcw j s
    have h2 := (D.2.2.1 j).2.2.2.2 s
    rw [← hD1 j, hc2 j s] at h2
    let I : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j s)
    have h3 := ((LinearIndependent.pair_iff' h2.1).2 fun x hx => h2.2 x hx.symm).map'
      I.toLinearMap (LinearMap.ker_eq_bot.2 (hi.isImmersion.injective_mfderiv (by simp) _))
    rw [show I.toLinearMap ∘ ![deriv (fun s => (c j s : R3)) s, w (c j s)] =
        ![I (deriv (fun s => (c j s : R3)) s), I (w (c j s))] from
      funext fun l => by fin_cases l <;> rfl,
      show I (deriv (fun s => (c j s : R3)) s) = _ from hcd j s] at h3
    refine ⟨c j s, hc j s, ?_⟩
    have h5 := (LinearIndependent.pair_smul_smul_iff (hγ2 j s).2.ne'.isUnit isUnit_one).1
      ((one_smul ℝ (I (w (c j s)))).symm ▸ h3)
    have h6 := (LinearIndependent.pair_smul_smul_iff isUnit_one he.ne'.isUnit).2 h5
    rw [one_smul, ← (congrArg I h1).trans (I.map_smul e (w (c j s)))] at h6
    exact h6
  have h2 := C.isCurvesIn hi hu h1 hγ hc hcs hcd
  have h3 := C.finprod_factor_mul (a := a) hi hu hu' (mem_ball_self one_pos) h1 hb
  rw [C.value_eq_valueAt hi hpart hΦ hu hu' (mem_ball_self one_pos) h1, valueAt,
    C.boundaryClass_eq hi hΦ hu.1 hγ hc h2]
  have h6 : IsEmpty (Fin D.1.1) :=
    range_eq_empty_iff.1 (D.2.2.2.2.2.2.2.2.1.trans (image_empty _))
  have h7 : D.1.points = ⋃ j, framedPointsOn (D.1.2.2.2 j).1 (D.1.2.2.2 j).2 univ := by
    rw [FramedCurves.points, iUnion_of_empty, empty_union]
  have h8 : (closedCurves (fun j s => (c j s : R3)) fun j s => C.direction (t, 0) (c j s)).points =
      D.1.points := by
    rw [points_closedCurves, h7]
    refine iUnion_congr fun j => ?_
    rw [← hD1 j]
    refine framedPointsOn_eq_of_field _ _ _ fun s => ?_
    obtain ⟨e, he, h9⟩ := hcw j s
    exact ⟨e, 0, he, h9.trans ((congrArg (e • ·) (hc2 j s).symm).trans (by simp))⟩
  rw [hΦ.isotopic _ D (AnnulusLoop.isotopic_of_points_eq _ _ h8), Units.smul_def, smul_smul,
    Units.val_mul, mul_left_comm, h3, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul,
    Units.val_mul, mul_left_comm]

/-- **The value of a curve without closed components**, when the field of the chains is a positive
multiple of the field that frames its boundary. -/
theorem value_eq (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i)
    (hΦ : IsSkeinValue part a (z : R) Φ) {t : ℝ} {u : BareMap (range i)} (hu : IsClean E u)
    (hu' : IsEdgeHolomorphic (J t) u.toFun) (hr : u ∈ BareMap.reduced (range i))
    {w : ∀ m : SkeinCount.thickening F, TangentSpace (𝓡 3) m}
    (hw : ∀ m : SkeinCount.thickening F, i m ∈ range u.toFun →
      ∃ c : ℝ, 0 < c ∧ C.direction (t, 0) m = c • w m)
    {D : ClosedLink F} (hD : IsBoundaryLink i w u.toFun D) :
    C.value a z b Φ (t, u) =
      ((z ^ (-eulerCharacteristic u.carrier) * ∏ k, a k ^ C.hits k (t, 0) u univ : Rˣ) : R) •
        Φ D :=
  have h1 (K : ConnectedComponents u.carrier) := closedSign_eq_one (hr (Quotient.out K))
  (C.value_eq_finprod_smul hpart hi hΦ hu hu' (fun p hp => absurd (hr p) hp) hw hD).trans <| by
    rw [finprod_eq_one_of_forall_eq_one h1, one_smul]

end ChainSystem

end BareCurves

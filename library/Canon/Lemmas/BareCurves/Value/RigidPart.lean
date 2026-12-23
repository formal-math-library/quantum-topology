/-
Lemmas only: the value of a function of curves that are rigid in one part of the manifold.
-/
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.BareCurves.Value.SplitValue

/-!
# Values with rigid curves in one part

If the curves outside an open and closed set are finitely many rigid ones, then the value of a
function of curves is a sum of values for the curves in this set.

## Main result

* `BareCurves.IsValue.eq_sum_of_isClopen`
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The value with rigid curves in one part**: if the curves outside an open and closed set `U`
are rigid, then the value is a sum of values for the curves in `U`. -/
theorem IsValue.eq_sum_of_isClopen (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {U : Set X} (hU : IsClopen U)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {a : ℝ}
    (h𝒜 : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ((∃ A ∈ 𝒜, HasClass (range i) u.toFun A) ↔ area u σ = a)) {n : ℤ} {m : ℕ}
    {v : Fin m → BareMap (range i)} {δ : Fin m → ℤˣ}
    (hv : ∀ q, (v q).IsHolomorphic (fun _ => J) ∧ IsClean E (v q) ∧
      HasSignFor J i closes (v q).toFun (δ q) ∧ ∀ p, (v q).toFun p ∉ U)
    (hne : ∀ q q', (v q).IsIsomorphic (v q') → q = q') {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      n ≤ eulerCharacteristic u.carrier → area u σ = a →
      (partIn u hU.compl).IsHolomorphic (fun _ => J) → ∃ q, (partIn u hU.compl).IsIsomorphic (v q))
    {f : BareMap (range i) → V} {x : V} (hx : IsValue closes 𝒜 n σ J f x) {K : Set X}
    (hK : IsCompact K) {y : Fin m → V}
    (hy : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ q, ∃ (l : ℕ) (u : Fin l → BareMap (range i)) (w : Fin l → ℚ),
        IsListFor {u : BareMap (range i) | (∃ k, u.IsHolomorphic (Λ.branch () u k)) ∧
          n - eulerCharacteristic (v q).carrier ≤ eulerCharacteristic u.carrier ∧
            area u σ = a - area (v q) σ ∧ ∀ p, u.toFun p ∈ U} u ∧
        (∀ k, (∀ p, (u k).toFun p ∈ K) ∧ IsClean E (u k) ∧ HasWeight closes Λ () (u k) (w k)) ∧
          ∑ k, w k • f ((u k).sum (v q)) = y q) :
    x = ∑ q, ((δ q : ℤ) : ℚ) • y q := by
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_forall_isSmall_isNearlyHolomorphic hJ hσ (range i) hK
  obtain ⟨ε', ⟨⟨-, hx⟩, Λ₁, hΛ₁, hy⟩, hε'⟩ :=
    ((hx.and hy).and (Ioo_mem_nhdsGT (lt_min hε hδ₀))).exists
  have hε₀ : ε' ∈ Ioo 0 δ₀ := ⟨hε'.1, hε'.2.trans_le (min_le_right _ _)⟩
  choose l u w hu hw hy using hy
  have hΛ₂ : (constFamily (range i) hJ hσ).IsSmall ε' := fun _ _ _ _ x =>
    isWithin_self hσ ε' x (J x)
  have hΛ := isSmall_splitFamily (hJ := hJ) (hσ := hσ) (hU := hU) hΛ₁ hΛ₂
  set Λ := splitFamily hJ hσ hU Λ₁ (constFamily (range i) hJ hσ)
  have hv' (q) (v' : BareMap (range i)) (h1 : v'.IsIsomorphic (v q)) :
      HasWeight closes (constFamily (range i) hJ hσ) () v' (δ q : ℤ) := by
    refine (hasWeight_constFamily hJ hσ (hv q).1 (hv q).2.2.1).of_isIsomorphic hσ ?_ h1
    obtain ⟨e, he, h3⟩ := h1
    obtain ⟨ε₁, -, h4⟩ := exists_isNearlyHolomorphic_of_isWithin hJ hσ (range i)
      (isCompact_range v'.continuous_toFun)
    have h5 := (hv q).1.comp he h3 fun _ => hJ.comp_self
    exact h4 v' (fun _ => J) (fun p => isWithin_self hσ ε₁ _ _) h5 fun p => mem_range_self p
  have hu' (q k) (v' : BareMap (range i)) (h1 : v'.IsIsomorphic (u q k)) :
      HasWeight closes Λ₁ () v' (w q k) :=
    (hw q k).2.2.of_isIsomorphic hσ (hnear ε' hε₀ Λ₁ hΛ₁ _ _ h1 (hw q k).1 ((hu q).1 k).1) h1
  let s (z : Σ q, Fin (l q)) : BareMap (range i) := (u z.1 z.2).sum (v z.1)
  have hs₁ (z) : (u z.1 z.2).IsIsomorphic (partIn (s z) hU) :=
    isIsomorphic_partIn_sum hU ((hu _).1 _).2.2.2 (hv _).2.2.2
  have hs₂ (z) : (v z.1).IsIsomorphic (partIn (s z) hU.compl) :=
    (isIsomorphic_partIn_sum hU.compl (hv _).2.2.2 fun p hp => hp (((hu _).1 _).2.2.2 p)).trans
      (isIsomorphic_partIn (isIsomorphic_sum_comm _ _) _)
  have hsw (z) : HasWeight closes Λ () (s z) (w z.1 z.2 * (δ z.1 : ℤ)) :=
    hasWeight_splitFamily hJ hσ hU (hu' _ _ _ (hs₁ z).symm) (hv' _ _ (hs₂ z).symm)
  have hpart (u') (h1 : u' ∈ Λ.solutions 𝒜 n ()) : ∃ z : Σ q, Fin (l q),
      (partIn u' hU).IsIsomorphic (u z.1 z.2) ∧ (partIn u' hU.compl).IsIsomorphic (v z.1) ∧
        ∀ k, (partIn u' hU).IsIsomorphic (u z.1 k) → k = z.2 := by
    obtain ⟨⟨k, hk⟩, hn, hA⟩ := h1
    have h3 := (isHolomorphic_splitFamily_iff k).1 hk
    obtain ⟨q, hq⟩ := h u' _ (fun p => isWithin_mono hσ hε'.1.le
      (hε'.2.le.trans (min_le_left _ _)) (hΛ () u' k p _)) hk hn ((h𝒜 u' hk.1).1 hA) h3.2
    have h4 : u'.IsIsomorphic ((partIn u' hU).sum (v q)) := (isIsomorphic_sum_partIn u' hU).trans
      (isIsomorphic_sum
        ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩ hq)
    obtain ⟨h5, h6⟩ := invariants_eq_of_isIsomorphic h4
    obtain ⟨k', hk', hk''⟩ := (hu q).2 (partIn u' hU) ⟨⟨_, h3.1⟩,
      sub_le_iff_le_add.2 ((eulerCharacteristic_sum _ _).symm.trans_ge (h5 ▸ hn)),
      eq_sub_of_add_eq ((area_sum h3.1.1 (hv q).1.1 σ).symm.trans
        ((h𝒜 _ (h3.1.1.sumElim (hv q).1.1)).1 (hA.imp fun A hA => ⟨hA.1, (h6 A).1 hA.2⟩))),
      fun p => p.2⟩
    exact ⟨⟨q, k'⟩, hk', hq, hk''⟩
  have hr : IsRegularFor closes 𝒜 n Λ := fun u' h1 => by
    obtain ⟨⟨q, k⟩, h2, h3, -⟩ := hpart u' h1
    obtain ⟨⟨_, h4⟩, -, -⟩ := h1
    exact ⟨isClean_of_partIn h4.1 ((hw q k).2.1.of_isIsomorphic h2)
      ((hv q).2.1.of_isIsomorphic h3), _, hasWeight_splitFamily hJ hσ hU (hu' _ _ _ h2)
        (hv' _ _ h3)⟩
  let e := Fintype.equivFin (Σ q, Fin (l q))
  have hlist : IsListFor (Λ.solutions 𝒜 n ()) fun j => s (e.symm j) := by
    refine ⟨fun j => ?_, fun u' h1 => ?_⟩
    · obtain ⟨-, -, -, h3, -⟩ := hsw (e.symm j)
      obtain ⟨-, h4, h5, -⟩ := (hu (e.symm j).1).1 (e.symm j).2
      obtain ⟨_, h6⟩ := h3
      exact ⟨⟨_, h6⟩, (eulerCharacteristic_sum _ _).ge.trans' (sub_le_iff_le_add.1 h4),
        (h𝒜 _ h6.1).2 ((area_sum (hw _ _).2.1.1 (hv _).1.1 σ).trans (add_eq_of_eq_sub h5))⟩
    · obtain ⟨⟨q, k⟩, h2, h3, h4⟩ := hpart u' h1
      refine ⟨e ⟨q, k⟩, ?_, fun j hj => e.symm_apply_eq.1 ?_⟩
      · show u'.IsIsomorphic (s (e.symm (e ⟨q, k⟩)))
        rw [e.symm_apply_apply]
        exact (isIsomorphic_sum_partIn u' hU).trans (isIsomorphic_sum h2 h3)
      · have h5 := (isIsomorphic_partIn hj hU).trans (hs₁ _).symm
        have h6 := (isIsomorphic_partIn hj hU.compl).trans (hs₂ _).symm
        generalize e.symm j = z at h5 h6
        obtain ⟨q', k'⟩ := z
        obtain rfl := hne q q' (h3.symm.trans h6)
        exact congrArg (Sigma.mk q) (h4 k' h5)
  rw [← (hx Λ hΛ hr).2 _ _ _ hlist fun j => hsw _, e.symm.sum_comp fun z : Σ q, Fin (l q) =>
    (w z.1 z.2 * (δ z.1 : ℤ)) • f (s z), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hy q, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]

end BareCurves

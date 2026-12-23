/-
Lemmas only: a skein-valued count of curves with a factor in another open set.
-/
import Canon.Lemmas.BareCurves.Value.SkeinQuotient
import Canon.Lemmas.BareCurves.Value.ValueSum
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedSeries

/-!
# Counts with values in the completed skein

The curves in an open subset have a value in the completed skein.  If the curves in another open
subset contribute a factor, then the value for both subsets is a sum of products.

## Main definition

* `BareCurves.IsSkeinValueIn`: the value in the completed skein.

## Main result

* `BareCurves.IsSkeinValueIn.eq_sum`: the value is a sum of products.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {F : Set ℂ}

/-- The element `x` of the completed skein is the value of the function `T` for the curves of area
`a` in the open set `U`. -/
def IsSkeinValueIn (closes : C(Circle, OrientedFrameBundle o) → Prop)
    (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (i : M → X) (U : Set X) (a : ℝ)
    (T : BareMap (range i) → CountSkein F) (x : CompletedSkein F) : Prop :=
  ∀ (n : ℤ) (V : Type) [AddCommGroup V] [Module ℚ V] (π : CountSkein F →+ V),
    (∀ y ∈ orderSubgroup F (1 - n), π y = 0) → ∀ y : CountSkein F, x.1 (1 - n) = y →
      IsValueIn closes σ J i U a n (fun u => π (T u)) (π y)

variable [FiniteDimensional ℝ E] {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X}

/-- **A factor in another open set**: let the curves of area `a` in the union of two disjoint open
sets consist of a curve in the first set, whose area is one of finitely many numbers `b k`, and of
one in the second set.  If the first curve contributes the factor `g` to the function `T`, then the
value of `T` is a sum of products over `k`. -/
theorem IsSkeinValueIn.eq_sum (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M) {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU' : IsCompact (closure (U₁ ∪ U₂)))
    (hU : Disjoint U₁ U₂) {κ : Type*} [Fintype κ] [Nonempty κ] {a : ℝ} {b : κ → ℝ}
    (hb : Injective b) {ι : ℚ⸨X⸩ →+* Scalars}
    (hι : ∀ s m, (∀ n < m, s.coeff n = 0) → ∀ n < m, (ι s).coeff n = 0) {ε : ℝ} (hε : 0 < ε)
    {P : BareMap (range i) → Prop} (hP : ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' → (∀ p, u.toFun p ∈ U₁ ∪ U₂) → P u) {N : ℤ}
    (hN : ∀ u v, P u → P v → (∀ p, u.toFun p ∈ U₁) → (∀ p, v.toFun p ∈ U₂) →
      area u σ + area v σ = a → (∃ k, area u σ = b k) ∧ eulerCharacteristic u.carrier ≤ N ∧
        eulerCharacteristic v.carrier ≤ N) {T : BareMap (range i) → CountSkein F}
    (hT0 : ∀ u, T u ∈ orderSubgroup F (-eulerCharacteristic u.carrier))
    {g : BareMap (range i) → ℚ⸨X⸩} (hg : ∀ u, N < eulerCharacteristic u.carrier → g u = 0)
    (hg0 : ∀ u, ∀ m < -eulerCharacteristic u.carrier, (g u).coeff m = 0)
    (hT : ∀ u v, P (u.sum v) → IsClean E (u.sum v) → IsEdgeHolomorphic J (u.sum v).toFun →
      (∀ p, u.toFun p ∈ U₁) → (∀ p, v.toFun p ∈ U₂) → area u σ + area v σ = a →
        T (u.sum v) = ι (g u) • T v) {x : CompletedSkein F}
    (hx : IsSkeinValueIn closes σ J i (U₁ ∪ U₂) a T x) {z : κ → CompletedSkein F}
    (hz : ∀ k, IsSkeinValueIn closes σ J i U₂ (a - b k) T (z k)) {y : κ → ℚ⸨X⸩}
    (hy : ∀ k, IsSeriesValueIn closes σ J i U₁ (b k) g (y k)) :
    x = ∑ k, ι (y k) • z k := by
  refine Subtype.ext (funext fun m => ?_)
  obtain ⟨n, rfl⟩ : ∃ n, m = 1 - n := ⟨1 - m, (sub_sub_cancel 1 m).symm⟩
  obtain ⟨V, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup F (1 - n)
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (x.1 (1 - n))
  -- representatives of the values in the second set
  let K (k : κ) : ℤ := max (1 - n + N) (1 - n - (ι (y k)).order)
  choose z₀ hz₀ using fun k => QuotientAddGroup.mk_surjective ((z k).1 (K k))
  have h1 : (∑ k, ι (y k) • z k).1 (1 - n) =
      ((∑ k, ι (y k) • z₀ k : CountSkein F) :
        CountSkein F ⧸ orderSubgroup F (1 - n)) := by
    refine (map_sum ((Pi.evalAddMonoidHom _ (1 - n)).comp (orderLimit F).subtype) _ _).trans ?_
    refine (Finset.sum_congr rfl fun k _ => ?_).trans
      (map_sum (QuotientAddGroup.mk' (orderSubgroup F (1 - n))) _ _).symm
    refine smul_apply_eq (coeff_eq_zero_of_lt _) (hz₀ k).symm ?_
    have : 1 - n - (ι (y k)).order ≤ K k := le_max_right _ _
    omega
  rw [h1, ← hx₀, QuotientAddGroup.eq_iff_sub_mem, ← hπ, map_sub, sub_eq_zero, map_sum]
  -- the orders of the representatives
  choose m₀ hm₀ using fun k => exists_mem_orderSubgroup (z₀ k)
  let ℓ (k : κ) : ℚ⸨X⸩ →+ V :=
    (π.comp (LinearMap.toSpanSingleton Scalars _ (z₀ k)).toAddMonoidHom).comp (ι : ℚ⸨X⸩ →+ Scalars)
  have hℓ (k : κ) : seriesTail (1 - n - m₀ k) ≤ LinearMap.ker (ℓ k).toRatLinearMap := fun s hs => by
    refine (hπ _).2 ?_
    have h2 := smul_mem_orderSubgroup (hι s _ hs) (hm₀ k)
    rwa [sub_add_cancel] at h2
  obtain ⟨n', hn', hnn⟩ := ((eventually_all.2 fun k => hy k (1 - n - m₀ k)).and
    (eventually_le_atBot (n - N))).exists
  refine IsValueIn.eq_sum h hX hM hU₁ hU₂ hU' hU hb (n := n) (n' := n') hε hP
    (fun u v hu hv hu' hv' h2 h3 => ?_) (f := fun u => π (T u)) (fun u hu => ?_)
    (f₂ := fun _ u v => π (ι (g u) • T v))
    (f₁ := fun k u => π (ι (g u) • z₀ k)) (fun k u v h2 h3 h4 hu hv hu' hv' => ?_)
    (hx n V π (fun _ => (hπ _).2) x₀ hx₀.symm) (fun k u => ?_) fun k => ?_
  · obtain ⟨⟨k, hk⟩, h4, h5⟩ := hN u v hu hv hu' hv' h2
    exact ⟨k, hk, by omega, by omega⟩
  · exact (hπ _).2 (orderSubgroup_antitone F (by omega) (hT0 u))
  · exact congrArg π (hT u v h2 h3 h4 hu hv (by rw [hu', hv', add_sub_cancel]))
  · filter_upwards [eventually_le_atBot (n - eulerCharacteristic u.carrier),
      eventually_le_atBot (1 - K k)] with m h2 h3
    obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective ((z k).1 (1 - m))
    have h4 : IsValueIn closes σ J i U₂ (a - b k) m (fun v => π (ι (g u) • T v))
        (π (ι (g u) • y')) :=
      hz k m V (π.comp (DistribSMul.toAddMonoidHom _ (ι (g u))))
        (fun x' hx' => (hπ _).2 (orderSubgroup_antitone F (by omega)
          (smul_mem_orderSubgroup (hι _ _ (hg0 u)) hx'))) y' hy'.symm
    have h5 : π (ι (g u) • y') = π (ι (g u) • z₀ k) := by
      rw [← sub_eq_zero, ← map_sub, ← smul_sub, hπ]
      rcases lt_or_ge N (eulerCharacteristic u.carrier) with h6 | h6
      · rw [hg u h6, map_zero, zero_smul]
        exact zero_mem _
      · have h7 := (z k).2 (K k) (1 - m) (by omega) y' hy'.symm
        rw [← hz₀, eq_comm, QuotientAddGroup.eq_iff_sub_mem] at h7
        have : 1 - n + N ≤ K k := le_max_left _ _
        exact orderSubgroup_antitone F (by omega) (smul_mem_orderSubgroup (hι _ _ (hg0 u)) h7)
    exact h5 ▸ @h4
  · intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h' hφ
    exact (hn' k h' hφ).map ((seriesTail (1 - n - m₀ k)).liftQ (ℓ k).toRatLinearMap (hℓ k))

end BareCurves

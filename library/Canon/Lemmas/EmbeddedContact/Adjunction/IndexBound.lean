/-
The index of a holomorphic current bounds the number of its components.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.CylinderNumbers
import Canon.Lemmas.EmbeddedContact.Adjunction.EndBound
import Canon.Lemmas.EmbeddedContact.Adjunction.IndexSum
import Canon.Lemmas.EmbeddedContact.Adjunction.IndexTerms
import Canon.Lemmas.EmbeddedContact.Adjunction.Rotation
import Canon.Lemmas.EmbeddedContact.Adjunction.TangencyCount

/-!
# A bound for the index of a current

The index of a holomorphic current is at least the number of the components that are not cylinders
over closed orbits, if each of these has a positive index.  If the index is one, all estimates on
the way are equalities.

## Main results

* `EmbeddedContact.IndexTerms.card_le_indexValue`
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The ends of a cylinder. -/
theorem sum_punctures {D Ω β : Type*} [DecidableEq Ω] [AddCommMonoid β] {S : Finset D} {x y : D}
    (hxy : x ≠ y) (hS : (S : Set D) = {x, y}) {σ : D → ℤˣ} {C : D → Ω} {Γ : Ω} (hx : σ x = 1)
    (hy : σ y = -1) (hCx : C x = Γ) (hCy : C y = Γ) {f : D → β} {b : β} (hfx : f x = b)
    (hfy : f y = b) (s : ℤˣ) (g : Ω) :
    ∑ z ∈ S with σ z = s ∧ C z = g, f z = if g = Γ then b else 0 := by
  classical
  have h1 : S = {x, y} := by ext z; simpa using Set.ext_iff.1 hS z
  rw [h1, Finset.sum_filter, Finset.sum_pair hxy, hx, hy, hCx, hCy, hfx, hfy]
  obtain rfl | h := eq_or_ne g Γ
  · rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  · simp [h, h.symm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {ι : Type*} {u : ι → Parametrisation M}
  {n : Set M → ℕ → ℤ} {c : ι → ℤ} {d : ι → ℕ} {q : ι → ι → ℤ} {p m : Set M →₀ ℕ}

namespace IndexTerms

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  [Fintype ι] [DecidableEq ι] (T : IndexTerms α J ψ n u c)
include hα hJ

omit [CompactSpace M] in
/-- A sum over the ends by the components that are cylinders over orbits and the other ones. -/
theorem sum_ends_eq (s : ℤˣ) (g : Set M) :
    ∑ i, d i * ∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g, T.a i x =
      ∑ i ∈ T.A, d i * ∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g, T.a i x +
        ∑ i ∈ T.Aᶜ with T.Γ i = g, d i := by
  rw [← Finset.sum_add_sum_compl T.A, Finset.sum_filter (s := T.Aᶜ) (p := fun i => T.Γ i = g)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨x, y, hxy, hS, hx, hy⟩ := T.exists_punctures_eq hα hJ (Finset.mem_compl.1 hi)
  rw [sum_punctures hxy hS hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 hy.2.2, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

omit [CompactSpace M] [Fintype ι] in
/-- The turns of the ends of a component at a cylinder over an orbit. -/
theorem sum_turns_eq {i j : ι} (hi : i ∈ T.A) (hj : j ∉ T.A) :
    ∑ x ∈ (u i).punctures, ∑ y ∈ (u j).punctures with T.σ j y = T.σ i x ∧ T.C j y = T.C i x,
        T.turns i j x y = ∑ x ∈ (u i).punctures with T.C i x = T.Γ j, T.w i x ∧
      ∑ y ∈ (u j).punctures, ∑ x ∈ (u i).punctures with T.σ i x = T.σ j y ∧ T.C i x = T.C j y,
        T.turns j i y x = ∑ x ∈ (u i).punctures with T.C i x = T.Γ j, T.w i x := by
  obtain ⟨y, z, hyz, hS, hy, hz⟩ := T.exists_punctures_eq hα hJ hj
  have h1 : ∑ x ∈ (u i).punctures, ∑ y ∈ (u j).punctures with
      T.σ j y = T.σ i x ∧ T.C j y = T.C i x, T.w i x =
        ∑ x ∈ (u i).punctures with T.C i x = T.Γ j, T.w i x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => sum_punctures hyz hS hy.1 hz.1 hy.2.1 hz.2.1
      (f := fun _ => T.w i x) rfl rfl (T.σ i x) (T.C i x)
  constructor
  · simpa only [turns, if_pos hi, if_neg hj] using h1
  · rw [← h1, Finset.sum_comm' (t' := (u i).punctures) (s' := fun x =>
      {y ∈ (u j).punctures | T.σ j y = T.σ i x ∧ T.C j y = T.C i x}) fun y x => by
        simp only [Finset.mem_filter, eq_comm (a := T.σ i x), eq_comm (a := T.C i x)]; tauto]
    simp only [turns, if_neg hj]

/-- **The index of a current** is at least the number of the components that are not cylinders over
orbits.  If the index is one, such a component is the only one and all estimates are equalities. -/
theorem card_le_indexValue (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hreg : ∀ i ∈ T.A, 1 ≤ T.ind i) (hd : ∀ i, 0 < d i)
    (hc : ∀ i, HasRelativeChernNumber α ψ (u i) (c i))
    (hq : ∀ i j, HasRelativeIntersection α ψ (u i) (u j) (q i j))
    (hp : ∀ g, p g = ∑ i, d i * ∑ x ∈ (u i).punctures with T.σ i x = 1 ∧ T.C i x = g, T.a i x)
    (hm : ∀ g, m g = ∑ i, d i * ∑ x ∈ (u i).punctures with T.σ i x = -1 ∧ T.C i x = g, T.a i x)
    (hpm : ∀ g ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p g) (m g)),
      HasOrbitIndex α J ψ g k (n g k)) :
    (T.A.card : ℤ) ≤ indexValue d c q n p m ∧ (indexValue d c q n p m ≤ 1 → ∀ i ∈ T.A,
      T.A = {i} ∧ d i = 1 ∧ T.ind i = 1 ∧ (∀ j ∉ T.A, Disjoint (u j).image (u i).image) ∧
        (∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ S : Finset ((u i).Domain × (u i).Domain),
          (∀ r ∈ S, r ∈ (u i).interior ×ˢ (u i).interior ∧
            (u i).map r.1 = ((u i).shift c).map r.2) → (S.card : ℤ) ≤ ∑ z ∈ T.Z i, (T.μ i z : ℤ)) ∧
        ∀ g ∈ p.support ∪ m.support, ∀ s : ℤˣ,
          ∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g,
              ∑ y ∈ (u i).punctures with T.σ i y = s ∧ T.C i y = g,
                max (T.a i y * T.w i x) (T.a i x * T.w i y) -
              ∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g, T.w i x =
            s * (∑ k ∈ Finset.Icc 1 (∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g, T.a i x),
                n g k -
              ∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g, n g (T.a i x)) ∧
          ∀ k ∈ Finset.Icc 1 (∑ i ∈ T.Aᶜ with T.Γ i = g, d i),
            s * n g k + 2 * ∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g, T.w i x =
              s * n g (∑ x ∈ (u i).punctures with T.σ i x = s ∧ T.C i x = g, T.a i x + k)) := by
  -- the rotation numbers of the orbits
  have hθ (g : Set M) : ∃ θ : ℝ, ∀ (k : ℕ) (l : ℤ), HasOrbitIndex α J ψ g k l →
      l = ⌊k * θ⌋ + ⌈k * θ⌉ := by
    by_cases hg : ∃ k l, HasOrbitIndex α J ψ g k l
    · obtain ⟨-, -, -, hψg, -, -, -, φ, γ, T, -, hγ, hg', -⟩ := hg
      exact exists_hasOrbitIndex_eq_floor_add_ceil hα hn hJ hψ hψα ⟨γ, T, hγ, hg'⟩ hψg
    · exact ⟨0, fun k l h => absurd ⟨k, l, h⟩ hg⟩
  choose θ hθ using hθ
  have hw : ∀ i ∈ T.A, ∀ x ∈ (u i).punctures,
      T.w i x ≤ ⌊T.a i x * (((T.σ i x : ℤ) : ℝ) * θ (T.C i x))⌋ := by
    intro i hi x hx
    have h1 := (T.hasEndWinding hi hx).two_mul_le hα hn hJ hψ hψα (T.isCurve i) (T.isEnd i hx)
      (T.hasOrbitIndex i hx)
    rw [hθ _ _ _ (T.hasOrbitIndex i hx)] at h1
    have h2 := Int.ceil_le_floor_add_one (T.a i x * θ (T.C i x))
    rcases Int.units_eq_one_or (T.σ i x) with h | h <;> rw [h] at h1 ⊢
    · simp only [Units.val_one, Int.cast_one, one_mul] at h1 ⊢
      lia
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        mul_neg, Int.floor_neg] at h1 ⊢
      lia
  -- the common points of components and translates
  let N (i j : ι) : ℤ := q i j + ∑ x ∈ (u i).punctures,
    ∑ y ∈ (u j).punctures with T.σ j y = T.σ i x ∧ T.C j y = T.C i x, T.turns i j x y
  have hcard (i j) (hij : i ∈ T.A ∨ j ∈ T.A) :=
    T.eventually_card_le hα hJ hn hψ hψα hij he (hq i j)
  have hN (i j) (hij : i ∈ T.A ∨ j ∈ T.A) : 0 ≤ N i j := by
    obtain ⟨c, hc⟩ := (hcard i j hij).exists
    exact_mod_cast hc ∅ (by simp)
  have hZ : ∀ i ∈ T.A, ∀ z ∈ T.Z i, z ∈ (u i).interior ∧ HasContactOrder α J (u i) z (T.μ i z) :=
    fun i hi z hz => ⟨((T.mem_iff hi).1 hz).1, T.hasContactOrder hi hz⟩
  refine (EmbeddedContact.card_le_indexValue (P := fun i => (u i).punctures) (N := N) hd
    (fun i _ x hx => (T.isEnd i hx).1) (fun i hi => T.eq_add hi)
    (fun i hi => (hc i).eq_zero hα hJ hψ hψα (T.isFrameOn hα hJ hi) (T.image_eq hi)) ?_ ?_ ?_
    (fun i hi j hj => (hq i j).eq_zero hα he (T.mem_reebOrbits hi) (T.mem_reebOrbits hj)
      (T.isFrameOn hα hJ hj) (T.image_eq hi) (T.image_eq hj))
    (fun g => (hp g).trans (T.sum_ends_eq hα hJ 1 g))
    (fun g => (hm g).trans (T.sum_ends_eq hα hJ (-1) g)) hw
    (fun g hg k hk => hθ g k _ (hpm g hg k hk)) hreg
    (fun i hi j => ⟨hN i j (Or.inl hi), hN j i (Or.inr hi)⟩)
    fun i hi => (T.isCurve i).sum_le (hcard i i (Or.inl hi)) hα hJ (hZ i hi)).imp_right
      fun h hI i hi => ?_
  · intro i hi j hj
    simp only [N, turns, if_pos hi, if_pos hj, add_sub_cancel_right]
  · intro i hi j hj
    simp only [N, (T.sum_turns_eq hα hJ hi hj).1, add_sub_cancel_right]
  · intro i hi j hj
    simp only [N, (T.sum_turns_eq hα hJ hi hj).2, add_sub_cancel_right]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h hI i hi
  refine ⟨h1, h2, h3, fun j hj => disjoint_left.2 fun r hr hr' => ?_,
    (hcard i i (Or.inl hi)).mono fun c hc S hS => (hc S hS).trans h4, h6⟩
  obtain ⟨z, hz, rfl⟩ := hr'
  obtain ⟨t, ht⟩ := (hcard i j (Or.inl hi)).exists
  obtain ⟨w, hw, hwz⟩ : ∃ w : (u j).Domain, w ∈ (u j).interior ∧
      ((u j).shift t).map w = (u i).map z :=
    (image_shift_eq (T.image_eq hj) t ▸ T.image_eq hj ▸ hr : (u i).map z ∈ ((u j).shift t).image)
  have h7 := (ht {(z, w)} fun r hr => by
    rw [Finset.mem_singleton.1 hr]
    exact ⟨⟨hz, hw⟩, hwz.symm⟩).trans (h5 j hj)
  rw [Finset.card_singleton] at h7
  exact absurd h7 (by decide)

end IndexTerms

end EmbeddedContact

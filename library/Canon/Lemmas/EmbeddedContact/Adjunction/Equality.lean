/-
The ends of holomorphic curves of index one.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.IndexFamily

/-!
# The ends of a curve of index one

In a holomorphic current of index one all estimates of the index are equalities.  So the ends of its
curve wind as often as the indices of the orbits allow, the cylinders over orbits beside it do not
change the index, and the curve does not meet its small translates at large heights.

## Main results

* `EmbeddedContact.HasECHIndex.exists_forall_ne_shift`: the curve and its translates.
* `EmbeddedContact.HasECHIndex.sum_max_sub_eq`: the windings of the ends.
* `EmbeddedContact.HasECHIndex.sub_eq_add`: the cylinders.
-/

open Filter Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
  {I : ℤ} {u : Parametrisation M} {C : Set M}

/-- The winding number of an end depends on the section near the orbit alone. -/
theorem HasEndWinding.congr [T2Space M] (hα : IsContactForm o α) {z : u.Domain} {w : ℤ} {s : ℤˣ}
    {a : ℕ} (h : HasEndWinding α J ψ u z w) (hz : u.IsEnd α z s C a)
    (hψ : ∀ᶠ x in 𝓝ˢ C, ψ' x = ψ x) : HasEndWinding α J ψ' u z w := by
  refine HasOrder.congr h ?_
  filter_upwards [(tendsto_chartAt_symm z).eventually ((hz.tendsToEnd hα).near hψ)] with ζ hζ
  have h1 := hζ 0 (left_mem_Icc.2 zero_le_one)
  simp only [contactDeriv, frameCoord]
  rw [show ψ' _ = ψ _ from h1]

section Equality

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
    HasCurveIndex α J u n → 1 ≤ n)
  (h𝒞 : HasECHIndex α J p m 𝒞 1) (hu : u.IsCurve α J) (hc : ¬ IsOrbitCylinder α u)
  (hu𝒞 : 𝒞 u.image ≠ 0)
include hα hn he hreg h𝒞 hu hc hu𝒞

/-- **The ends of a curve of index one** wind as often as possible, and the cylinders over the
orbits at its ends do not change the index. -/
theorem HasECHIndex.ends_eq
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {s : ℤˣ} {P : Finset u.Domain}
    (hP : ∀ z, z ∈ P ↔ z ∈ u.punctures ∧ ∃ a, u.IsEnd α z s C a) {a : u.Domain → ℕ}
    {w : u.Domain → ℤ} (ha : ∀ z ∈ P, u.IsEnd α z s C (a z) ∧ HasEndWinding α J ψ u z (w z))
    {n : ℕ → ℤ} (hi : ∀ k, 0 < k → HasOrbitIndex α J ψ C k (n k)) :
    ∑ z ∈ P, ∑ z' ∈ P, max (a z' * w z) (a z * w z') - ∑ z ∈ P, w z =
        s * (∑ k ∈ Finset.Icc 1 (∑ z ∈ P, a z), n k - ∑ z ∈ P, n (a z)) ∧
      ∀ k ∈ Finset.Icc 1 (𝒞 (univ ×ˢ C)),
        s * n k + 2 * ∑ z ∈ P, w z = s * n (∑ z ∈ P, a z + k) := by
  classical
  obtain ⟨-, hψC, -, -, -, φ, γ, T₀, -, hγ, hγC, -⟩ := hi 1 one_pos
  have hC : C ∈ reebOrbits α := ⟨γ, T₀, hγ, hγC⟩
  have hJ := h𝒞.1
  obtain ⟨i, hiu⟩ : ∃ i : ↥𝒞.support, u.image = i := ⟨⟨_, Finsupp.mem_support_iff.2 hu𝒞⟩, rfl⟩
  obtain ⟨ψ', u', rfl, hψψ', hψ', hψ'α, hu', c, q, n', hcc, hq, hn', hI⟩ :=
    h𝒞.exists_hasFamilyIndex hα hn he hu hiu hψ hψα hC hψC
  obtain ⟨T, hp, hm⟩ := hu'.exists_indexTerms hα hn hJ hψ' hψ'α hcc hn'
  have hiA : i ∈ T.A := by
    by_contra h
    exact hc ⟨_, T.mem_reebOrbits h, T.image_eq h⟩
  have hd (i : ↥𝒞.support) : 0 < 𝒞 (i : Set (ℝ × M)) :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 i.2)
  obtain ⟨hA, -, -, -, -, h1⟩ := (T.card_le_indexValue hα hJ hn he hψ' hψ'α
    (fun i hi => hreg _ (T.isCurve i) (T.not_isOrbitCylinder hi) _ (T.hasCurveIndex hi)) hd hcc hq
      hp hm hn').2 hI.ge i hiA
  -- the ends at the orbit
  have hPQ : P = {x ∈ (u' i).punctures | T.σ i x = s ∧ T.C i x = C} := Finset.ext fun z => by
    rw [hP, Finset.mem_filter]
    refine and_congr_right fun hz => ⟨fun ⟨b, hb⟩ => ?_, fun h =>
      ⟨T.a i z, h.1 ▸ h.2 ▸ T.isEnd i hz⟩⟩
    obtain ⟨h2, h3, -⟩ := (T.isEnd i hz).unique hb
    exact ⟨h2, h3⟩
  have haT : ∀ z ∈ P, T.a i z = a z ∧ T.w i z = w z := fun z hz => by
    have hz' := ((hP z).1 hz).1
    exact ⟨((T.isEnd i hz').unique (ha z hz).1).2.2, neg_injective (HasOrder.unique
      (T.hasEndWinding hiA hz') ((ha z hz).2.congr hα (ha z hz).1 hψψ'))⟩
  have ht : 𝒞 (univ ×ˢ C) ≤ ∑ j ∈ T.Aᶜ with T.Γ j = C, 𝒞 (j : Set (ℝ × M)) := by
    by_cases h : 𝒞 (univ ×ˢ C) = 0
    · simp [h]
    let j : ↥𝒞.support := ⟨univ ×ˢ C, Finsupp.mem_support_iff.2 h⟩
    have hj : j ∉ T.A := fun h => T.not_isOrbitCylinder h ⟨C, hC, hu'.image_eq j⟩
    have hΓ : T.Γ j = C := by
      have h2 : univ ×ˢ T.Γ j = (univ : Set ℝ) ×ˢ C := (T.image_eq hj).symm.trans (hu'.image_eq j)
      rw [← snd_image_prod (univ_nonempty (α := ℝ)) (T.Γ j), h2, snd_image_prod univ_nonempty]
    exact Finset.single_le_sum (f := fun j : ↥𝒞.support => 𝒞 (j : Set (ℝ × M)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hj, hΓ⟩)
  have hmax : ∑ z ∈ P, a z + ∑ j ∈ T.Aᶜ with T.Γ j = C, 𝒞 (j : Set (ℝ × M)) ≤
      max (p C) (m C) := by
    have h2 := T.sum_ends_eq hα hJ (d := fun i : ↥𝒞.support => 𝒞 (i : Set (ℝ × M))) s C
    have h3 : ∑ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × M)) *
        ∑ x ∈ (u' i).punctures with T.σ i x = s ∧ T.C i x = C, T.a i x ≤ max (p C) (m C) := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact (hp C).ge.trans (le_max_left _ _)
      · exact (hm C).ge.trans (le_max_right _ _)
    rw [h2, hA, Finset.sum_singleton, ← hPQ, Finset.sum_congr rfl fun z hz => (haT z hz).1] at h3
    refine le_trans ?_ h3
    rw [hA]
    exact add_le_add_left (Nat.le_mul_of_pos_left _ (hd i)) _
  by_cases hCS : C ∈ p.support ∪ m.support
  · have hnn : ∀ k ∈ Finset.Icc 1 (max (p C) (m C)), n' C k = n k := fun k hk =>
      (hi k (Finset.mem_Icc.1 hk).1).eq_of_eqOn hα hJ (hn' C hCS k hk) fun x hx =>
        hψψ'.self_of_nhdsSet x hx
    obtain ⟨h2, h3⟩ := h1 C hCS s
    rw [← hPQ] at h2 h3
    have e1 : ∑ z ∈ P, T.a i z = ∑ z ∈ P, a z := Finset.sum_congr rfl fun z hz => (haT z hz).1
    have e2 : ∑ z ∈ P, T.w i z = ∑ z ∈ P, w z := Finset.sum_congr rfl fun z hz => (haT z hz).2
    have e3 : ∑ x ∈ P, ∑ y ∈ P, max (T.a i y * T.w i x) (T.a i x * T.w i y) =
        ∑ x ∈ P, ∑ y ∈ P, max (a y * w x) (a x * w y) := Finset.sum_congr rfl fun x hx =>
      Finset.sum_congr rfl fun y hy => by
        rw [(haT x hx).1, (haT x hx).2, (haT y hy).1, (haT y hy).2]
    have e4 : ∑ z ∈ P, n' C (T.a i z) = ∑ z ∈ P, n (a z) := Finset.sum_congr rfl fun z hz => by
      rw [(haT z hz).1, hnn _ (Finset.mem_Icc.2 ⟨(ha z hz).1.1, ?_⟩)]
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz).trans (le_trans (by lia) hmax)
    rw [e1, e2, e3, e4] at h2
    refine ⟨h2.trans ?_, fun k hk => ?_⟩
    · rw [Finset.sum_congr rfl fun k hk => hnn k (Finset.Icc_subset_Icc_right (by lia) hk)]
    · have hk' := Finset.mem_Icc.1 hk
      have h4 := h3 k (Finset.Icc_subset_Icc_right ht hk)
      rwa [e1, e2, hnn k (Finset.mem_Icc.2 ⟨hk'.1, by lia⟩),
        hnn _ (Finset.mem_Icc.2 ⟨by lia, by lia⟩)] at h4
  · rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hCS
    have h3 : P = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      have h4 := (ha z hz).1.1
      have h5 := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hz
      lia
    have h4 : 𝒞 (univ ×ˢ C) = 0 := by lia
    simp [h3, h4]

omit hu in
/-- **A curve of index one and its small translates** do not meet at large heights. -/
theorem HasECHIndex.exists_forall_ne_shift : ∃ S : ℝ, ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ z ∈ u.interior,
    ∀ z' ∈ u.interior, S < |(u.map z).1| → u.map z ≠ (u.shift c).map z' := by
  classical
  obtain ⟨hJ, ψ, hψ, hψα, u', hu', c, q, n, hcc, hq, hn', hI⟩ := h𝒞
  obtain ⟨T, hp, hm⟩ := hu'.exists_indexTerms hα hn hJ hψ hψα hcc hn'
  let i : ↥𝒞.support := ⟨u.image, Finsupp.mem_support_iff.2 hu𝒞⟩
  have himage : (u' i).image = u.image := hu'.image_eq i
  have hi : i ∈ T.A := by
    by_contra h
    exact hc ⟨_, T.mem_reebOrbits h, himage.symm.trans (T.image_eq h)⟩
  obtain ⟨-, -, -, -, h1, -⟩ := (T.card_le_indexValue hα hJ hn he hψ hψα
    (d := fun i : ↥𝒞.support => 𝒞 (i : Set (ℝ × M)))
    (fun i hi => hreg _ (T.isCurve i) (T.not_isOrbitCylinder hi) _ (T.hasCurveIndex hi))
    (fun i => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 i.2)) hcc hq hp hm hn').2 hI.ge i hi
  obtain ⟨S, hS⟩ := (T.isCurve i).exists_forall_ne_shift h1 hα hJ (fun _ => T.mem_iff hi)
    fun _ => T.hasContactOrder hi
  refine ⟨S, hS.mono fun c h2 z hz z' hz' h3 h4 => ?_⟩
  obtain ⟨y, hy, hyz⟩ := (himage ▸ mem_image_of_mem u.map hz : u.map z ∈ (u' i).image)
  obtain ⟨y', hy', hyz'⟩ := (himage ▸ mem_image_of_mem u.map hz' : u.map z' ∈ (u' i).image)
  refine h2 y hy y' hy' (by rwa [hyz]) (hyz.trans (h4.trans ?_))
  exact congrArg (fun r : ℝ × M => (r.1 + c, r.2)) hyz'.symm

/-- **The ends of a curve of index one** wind as often as possible. -/
theorem HasECHIndex.sum_max_sub_eq
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {σ : ℤˣ} {P : Finset u.Domain}
    (hP : ∀ z, z ∈ P ↔ z ∈ u.punctures ∧ ∃ a, u.IsEnd α z σ C a) {a : u.Domain → ℕ}
    {w : u.Domain → ℤ} (ha : ∀ z ∈ P, u.IsEnd α z σ C (a z) ∧ HasEndWinding α J ψ u z (w z))
    {n : ℕ → ℤ} (hi : ∀ k, 0 < k → HasOrbitIndex α J ψ C k (n k)) :
    ∑ z ∈ P, ∑ z' ∈ P, max (a z' * w z) (a z * w z') - ∑ z ∈ P, w z =
      σ * (∑ k ∈ Finset.Icc 1 (∑ z ∈ P, a z), n k - ∑ z ∈ P, n (a z)) :=
  (h𝒞.ends_eq hα hn he hreg hu hc hu𝒞 hψ hψα hP ha hi).1

/-- **Curves of index one and cylinders**: their windings and the indices of the covers. -/
theorem HasECHIndex.sub_eq_add
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {k : ℕ} (hk : 0 < k)
    (hkC : k ≤ 𝒞 (univ ×ˢ C)) {P : ℤˣ → Finset u.Domain} {a : u.Domain → ℕ} {w : u.Domain → ℤ}
    (hP : ∀ σ z, z ∈ P σ ↔ z ∈ u.punctures ∧ ∃ a, u.IsEnd α z σ C a)
    (ha : ∀ σ, ∀ z ∈ P σ, u.IsEnd α z σ C (a z) ∧ HasEndWinding α J ψ u z (w z)) {n : ℤˣ → ℤ}
    (hi : ∀ σ, HasOrbitIndex α J ψ C (∑ z ∈ P σ, a z + k) (n σ)) :
    n 1 - 2 * ∑ z ∈ P 1, w z = n (-1) + 2 * ∑ z ∈ P (-1), w z := by
  obtain ⟨-, hψC, -, -, -, φ, γ, T₀, -, hγ, hγC, -⟩ := hi 1
  have h1 (k : ℕ) : ∃ l, 0 < k → HasOrbitIndex α J ψ C k l := by
    by_cases hk : 0 < k
    · exact (exists_hasOrbitIndex hα hn h𝒞.1 hψ ⟨γ, T₀, hγ, hγC⟩ hψC hk).imp fun l h _ => h
    · exact ⟨0, fun h => absurd h hk⟩
  choose l hl using h1
  have h2 (s : ℤˣ) := (h𝒞.ends_eq hα hn he hreg hu hc hu𝒞 hψ hψα (hP s) (ha s) hl).2 k
    (Finset.mem_Icc.2 ⟨hk, hkC⟩)
  have h3 (s : ℤˣ) : l (∑ z ∈ P s, a z + k) = n s :=
    (hi s).eq_of_eqOn hα h𝒞.1 (hl _ (by lia)) fun _ _ => rfl
  have h4 := h2 1
  have h5 := h2 (-1)
  rw [h3] at h4 h5
  simp only [Units.val_one, Units.val_neg, one_mul, neg_one_mul] at h4 h5
  linarith

end Equality

end EmbeddedContact

/-
Lemmas only: homogeneous classes in the regions of a full knot complex.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Canon.Lemmas.FloerAnalysis.ALG.Staircase

/-!
# Homogeneous classes in regions

A region `S` of the plane cuts out of a full knot complex a subquotient complex, graded by
`M x + 2 a` at the basis element `[x, a]`.  A class of degree `k` in `S` is a cycle of that degree
that is no boundary.  Classes are carried along the exact triangle of a region with an acyclic
part and along the translation by `(1, 1)`, which raises the degree by two.

## Main definitions and results

* `FarFloer.LensSpace.HasRegionClass`: a class of degree `k` in a region.
* `FarFloer.LensSpace.exists_hasRegionClass`, `FarFloer.LensSpace.hasRegionClass_unique`: a
  region of rank one has classes in exactly one degree.
* `FarFloer.LensSpace.hasRegionClass_union_of_lower`,
  `FarFloer.LensSpace.hasRegionClass_upper_of_union`,
  `FarFloer.LensSpace.hasRegionClass_lower_of_upper`: the three maps of the triangle.
* `FarFloer.LensSpace.hasRegionClass_translate_iff`: the translation.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module HeegaardFloer KnotFloer FloerAnalysis

variable {G : Type*}

/-- The region `S` of the complex `D` has a cycle of degree `k` that is no boundary. -/
def HasRegionClass (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (A M : G → ℤ)
    (S : Set (ℤ × ℤ)) (k : ℤ) : Prop :=
  ∃ v : G × ℤ →₀ ZMod 2, (∀ p, v p ≠ 0 → p ∈ regionBasis A S ∧ M p.1 + 2 * p.2 = k) ∧
    (∀ p ∈ regionBasis A S, D v p = 0) ∧
      ¬∃ w : G × ℤ →₀ ZMod 2, (∀ p, w p ≠ 0 → p ∈ regionBasis A S) ∧
        ∀ p ∈ regionBasis A S, D w p = v p

variable {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ} {S Q U : Set (ℤ × ℤ)}

/-- A class is no zero element, so an empty region has none. -/
theorem not_hasRegionClass_of_eq_empty (h : regionBasis A S = (∅ : Set (G × ℤ))) (k : ℤ) :
    ¬HasRegionClass D A M S k := by
  rintro ⟨v, -, -, hv⟩
  refine hv ⟨0, fun p hp => absurd rfl hp, fun p hp => ?_⟩
  rw [h] at hp
  exact absurd hp (Set.notMem_empty p)

/-- A chain on a set is the image of its restriction to it. -/
theorem mapDomain_subtypeDomain {P : Set (G × ℤ)} [DecidablePred (· ∈ P)] {v : G × ℤ →₀ ZMod 2}
    (hv : ∀ p, v p ≠ 0 → p ∈ P) :
    (v.subtypeDomain (· ∈ P)).mapDomain Subtype.val = v := by
  ext p
  by_cases hp : p ∈ P
  · exact mapDomain_apply Subtype.val_injective (v.subtypeDomain (· ∈ P)) ⟨p, hp⟩
  · rw [mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hp (hq ▸ q.2)]
    by_contra hne
    exact hp (hv p (Ne.symm hne))

/-- The block of a region on a chain there is the boundary read in the region. -/
theorem projection_subtypeDomain {P : Set (G × ℤ)} [DecidablePred (· ∈ P)]
    {v : G × ℤ →₀ ZMod 2} (hv : ∀ p, v p ≠ 0 → p ∈ P) (q : P) :
    projection D P P (v.subtypeDomain (· ∈ P)) q = D v q := by
  conv_rhs => rw [← mapDomain_subtypeDomain hv]
  rfl

/-- An acyclic region has every cycle as a boundary. -/
theorem exists_boundary_of_regionRank_eq_zero [Finite (regionBasis A S : Set (G × ℤ))]
    (h : regionRank D A S = 0) {v : G × ℤ →₀ ZMod 2}
    (hv : ∀ p, v p ≠ 0 → p ∈ regionBasis A S) (hd : ∀ p ∈ regionBasis A S, D v p = 0) :
    ∃ w : G × ℤ →₀ ZMod 2, (∀ p, w p ≠ 0 → p ∈ regionBasis A S) ∧
      ∀ p ∈ regionBasis A S, D w p = v p := by
  classical
  have := finite_differentialHomology (projection D (regionBasis A S) (regionBasis A S))
  have : Subsingleton (differentialHomology (projection D (regionBasis A S) (regionBasis A S))) :=
    Module.finrank_zero_iff.1 h
  have hc : v.subtypeDomain (· ∈ regionBasis A S) ∈
      LinearMap.ker (projection D (regionBasis A S) (regionBasis A S)) :=
    LinearMap.mem_ker.2 (Finsupp.ext fun q => by
      rw [projection_subtypeDomain hv, Finsupp.zero_apply]
      exact hd _ q.2)
  obtain ⟨u, hu⟩ := homologyMk_eq_zero_iff.1
    (Subsingleton.elim (homologyMk _ ⟨_, hc⟩) 0)
  refine ⟨u.mapDomain Subtype.val, fun p hp => ?_, fun p hp => ?_⟩
  · by_contra hne
    exact hp (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hne (hq ▸ q.2))
  · exact DFunLike.congr_fun hu ⟨p, hp⟩

/-- A region with a class is not acyclic. -/
theorem HasRegionClass.regionRank_ne_zero [Finite (regionBasis A S : Set (G × ℤ))] {k : ℤ}
    (h : HasRegionClass D A M S k) : regionRank D A S ≠ 0 := by
  obtain ⟨v, hv, hd, hnb⟩ := h
  exact fun h0 => hnb (exists_boundary_of_regionRank_eq_zero h0 (fun p hp => (hv p hp).1) hd)

section Degree

variable (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)

include hdeg

/-- The differential lowers the degree of a chain by one. -/
theorem degree_of_apply_ne_zero {v : G × ℤ →₀ ZMod 2} {k : ℤ}
    (hv : ∀ p, v p ≠ 0 → M p.1 + 2 * p.2 = k) {q : G × ℤ} (hq : D v q ≠ 0) :
    M q.1 + 2 * q.2 = k - 1 := by
  rw [Counts.apply_eq_sum_support] at hq
  obtain ⟨x, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [hdeg _ _ (right_ne_zero_of_mul hne), hv x (left_ne_zero_of_mul hne)]

/-- In degree `k - 1` the boundary is that of the part of degree `k`. -/
theorem apply_filter_degree (v : G × ℤ →₀ ZMod 2) {k : ℤ} {q : G × ℤ}
    (hq : M q.1 + 2 * q.2 = k - 1) :
    D (v.filter fun p => M p.1 + 2 * p.2 = k) q = D v q := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not v fun p => M p.1 + 2 * p.2 = k]
  rw [map_add, Finsupp.add_apply, eq_comm, add_eq_left, Counts.apply_eq_sum_support]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra hne
  rw [Finsupp.support_filter, Finset.mem_filter] at hx
  have := hdeg _ _ (right_ne_zero_of_mul hne)
  exact hx.2 (by omega)

/-- **A region of nonzero rank has a homogeneous class.** -/
theorem exists_hasRegionClass [Finite (regionBasis A S : Set (G × ℤ))]
    (h : regionRank D A S ≠ 0) : ∃ k, HasRegionClass D A M S k := by
  classical
  by_contra hno
  push Not at hno
  refine h ?_
  have := finite_differentialHomology (projection D (regionBasis A S) (regionBasis A S))
  have hsub : Subsingleton (differentialHomology
      (projection D (regionBasis A S) (regionBasis A S))) := by
    refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨⟨u, hu⟩, rfl⟩ := homologyMk_surjective _ a
    set v := u.mapDomain Subtype.val with hvdef
    have hv : ∀ p, v p ≠ 0 → p ∈ regionBasis A S := fun p hp => by
      by_contra hne
      exact hp (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hne (hq ▸ q.2))
    have hd : ∀ p ∈ regionBasis A S, D v p = 0 := fun p hp =>
      DFunLike.congr_fun (LinearMap.mem_ker.1 hu) ⟨p, hp⟩
    have hpart : ∀ k, ∃ w : G × ℤ →₀ ZMod 2, (∀ p, w p ≠ 0 → p ∈ regionBasis A S) ∧
        ∀ p ∈ regionBasis A S, D w p = v.filter (fun p => M p.1 + 2 * p.2 = k) p := fun k => by
      by_contra hw
      refine hno k ⟨v.filter fun p => M p.1 + 2 * p.2 = k, fun p hp => ?_, fun p hp => ?_, hw⟩
      · rw [Finsupp.filter_apply] at hp
        split_ifs at hp with h1
        · exact ⟨hv p hp, h1⟩
        · exact absurd rfl hp
      · by_contra hne
        have h1 := degree_of_apply_ne_zero hdeg (fun p hp => by
          rw [Finsupp.filter_apply] at hp
          split_ifs at hp with h1
          · exact h1
          · exact absurd rfl hp) hne
        rw [apply_filter_degree hdeg v h1] at hne
        exact hne (hd p hp)
    choose w hwS hw using hpart
    refine homologyMk_eq_zero_iff.2 ⟨(∑ k ∈ v.support.image (fun p => M p.1 + 2 * p.2),
      w k).subtypeDomain (· ∈ regionBasis A S), Finsupp.ext fun q => ?_⟩
    rw [projection_subtypeDomain fun p hp => by
      rw [Finsupp.finsetSum_apply] at hp
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      exact hwS k p hk]
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl fun k _ => hw k q q.2]
    simp only [Finsupp.filter_apply, Finset.sum_ite_eq, Finset.mem_image, Finsupp.mem_support_iff]
    have he : v (q : G × ℤ) = u q := mapDomain_apply Subtype.val_injective u q
    split_ifs with hq
    · exact he
    · by_contra h0
      exact hq ⟨q, fun h1 => h0 (by rw [← h1, he]), rfl⟩
  exact Module.finrank_zero_of_subsingleton

/-- **A region of rank at most one has classes in one degree only.** -/
theorem hasRegionClass_unique [Finite (regionBasis A S : Set (G × ℤ))]
    (h : regionRank D A S ≤ 1) {k k' : ℤ} (hk : HasRegionClass D A M S k)
    (hk' : HasRegionClass D A M S k') : k = k' := by
  classical
  obtain ⟨v, hv, hd, hnb⟩ := hk
  obtain ⟨v', hv', hd', hnb'⟩ := hk'
  by_contra hne
  have := finite_differentialHomology (projection D (regionBasis A S) (regionBasis A S))
  have cls : ∀ u : G × ℤ →₀ ZMod 2, (∀ p, u p ≠ 0 → p ∈ regionBasis A S) →
      (∀ p ∈ regionBasis A S, D u p = 0) →
      u.subtypeDomain (· ∈ regionBasis A S) ∈
        LinearMap.ker (projection D (regionBasis A S) (regionBasis A S)) := fun u hu hud =>
    LinearMap.mem_ker.2 (Finsupp.ext fun q => by
      rw [projection_subtypeDomain hu, Finsupp.zero_apply]
      exact hud _ q.2)
  have bd : ∀ (u : G × ℤ →₀ ZMod 2) (hu : ∀ p, u p ≠ 0 → p ∈ regionBasis A S)
      (hud : ∀ p ∈ regionBasis A S, D u p = 0),
      homologyMk _ ⟨_, cls u hu hud⟩ = 0 →
        ∃ w : G × ℤ →₀ ZMod 2, (∀ p, w p ≠ 0 → p ∈ regionBasis A S) ∧
          ∀ p ∈ regionBasis A S, D w p = u p := fun u hu hud h0 => by
    obtain ⟨w, hw⟩ := homologyMk_eq_zero_iff.1 h0
    refine ⟨w.mapDomain Subtype.val, fun p hp => ?_, fun p hp => ?_⟩
    · by_contra hne'
      exact hp (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hne' (hq ▸ q.2))
    · exact DFunLike.congr_fun hw ⟨p, hp⟩
  have hvS : ∀ p, v p ≠ 0 → p ∈ regionBasis A S := fun p hp => (hv p hp).1
  have hvS' : ∀ p, v' p ≠ 0 → p ∈ regionBasis A S := fun p hp => (hv' p hp).1
  obtain ⟨g, hg⟩ := finrank_le_one_iff.1 (show finrank (ZMod 2) (differentialHomology
    (projection D (regionBasis A S) (regionBasis A S))) ≤ 1 from h)
  have hline : ∀ a, a ≠ 0 → a = g := fun a ha => by
    obtain ⟨c, rfl⟩ := hg a
    obtain rfl | rfl : c = 0 ∨ c = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    · exact absurd (zero_smul _ g) ha
    · exact one_smul _ g
  have e : homologyMk _ ⟨_, cls v hvS hd⟩ = homologyMk _ ⟨_, cls v' hvS' hd'⟩ :=
    (hline _ fun h0 => hnb (bd v hvS hd h0)).trans
      (hline _ fun h0 => hnb' (bd v' hvS' hd' h0)).symm
  obtain ⟨w, hw⟩ := homologyMk_eq_iff.1 e
  set w' := w.mapDomain Subtype.val with hw'def
  refine hnb ⟨w'.filter fun p => M p.1 + 2 * p.2 = k + 1, fun p hp => ?_, fun p hp => ?_⟩
  · rw [Finsupp.filter_apply] at hp
    split_ifs at hp with h1
    · by_contra hne'
      exact hp (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hne' (hq ▸ q.2))
    · exact absurd rfl hp
  · have hwp : D w' p = v p - v' p := DFunLike.congr_fun hw ⟨p, hp⟩
    by_cases hdp : M p.1 + 2 * p.2 = k
    · rw [apply_filter_degree hdeg w' (by omega : M p.1 + 2 * p.2 = k + 1 - 1), hwp,
        show v' p = 0 by by_contra h0; exact hne (hdp.symm.trans (hv' p h0).2), sub_zero]
    · rw [show v p = 0 by by_contra h0; exact hdp (hv p h0).2]
      by_contra h0
      refine hdp ?_
      have := degree_of_apply_ne_zero hdeg (k := k + 1) (fun q hq => by
        rw [Finsupp.filter_apply] at hq
        split_ifs at hq with h1
        · exact h1
        · exact absurd rfl hq) h0
      omega

end Degree

section Union

variable (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)

include hD hfil in
/-- The square of the differential read in a convex region is zero. -/
theorem apply_filter_apply_eq_zero
    (hconv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 →
      t ∈ U)
    {v : G × ℤ →₀ ZMod 2} (hv : ∀ p, v p ≠ 0 → p ∈ regionBasis A U) {r : G × ℤ}
    (hr : r ∈ regionBasis A U) [DecidablePred (· ∈ regionBasis A U)] :
    D ((D v).filter (· ∈ regionBasis A U)) r = 0 := by
  have h0 : D (D v) r = 0 := by
    have h := LinearMap.congr_fun hD v
    rw [LinearMap.comp_apply] at h
    rw [h, LinearMap.zero_apply, Finsupp.zero_apply]
  rw [← Finsupp.filter_add_filter_not (D v) (· ∈ regionBasis A U), map_add,
    Finsupp.add_apply] at h0
  refine (add_eq_zero_iff_eq_neg.1 h0).trans (neg_eq_zero.2 ?_)
  rw [Counts.apply_eq_sum_support]
  refine Finset.sum_eq_zero fun y hy => ?_
  by_contra hne
  rw [Finsupp.support_filter, Finset.mem_filter, Finsupp.mem_support_iff,
    Counts.apply_eq_sum_support] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.1
  have h1 := hfil _ _ (right_ne_zero_of_mul hx)
  have h2 := hfil _ _ (right_ne_zero_of_mul hne)
  exact hy.2 (hconv _ (hv x (left_ne_zero_of_mul hx)) _ hr (y.2, y.2 + A y.1) h2.1 h2.2 h1.1 h1.2)

variable (hU : U = S ∪ Q) (hdis : Disjoint S Q)
  (hlow : ∀ s ∈ S, ∀ q ∈ Q, ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2))
  (hconv : ∀ p ∈ U, ∀ q ∈ U, ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 →
    t ∈ U)

include hfil hlow in
/-- The boundary of a chain of the lower part vanishes on the upper part. -/
theorem apply_eq_zero_of_lower {v : G × ℤ →₀ ZMod 2}
    (hv : ∀ p, v p ≠ 0 → p ∈ regionBasis A S) {q : G × ℤ} (hq : q ∈ regionBasis A Q) :
    D v q = 0 := by
  rw [Counts.apply_eq_sum_support]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_contra hne
  exact hlow _ (hv x (left_ne_zero_of_mul hne)) _ hq (hfil _ _ (right_ne_zero_of_mul hne))

include hU in
/-- Membership in the union. -/
theorem mem_regionBasis_union {p : G × ℤ} :
    p ∈ regionBasis A U ↔ p ∈ regionBasis A S ∨ p ∈ regionBasis A Q := by
  rw [hU]; rfl

include hD hfil hU hdis hlow hconv in
/-- **When the upper part is acyclic, a class of the lower part is one of the union.** -/
theorem hasRegionClass_union_of_lower [Finite (regionBasis A Q : Set (G × ℤ))]
    (hQ : regionRank D A Q = 0) {k : ℤ} (h : HasRegionClass D A M S k) :
    HasRegionClass D A M U k := by
  classical
  obtain ⟨v, hv, hd, hnb⟩ := h
  have hvS : ∀ p, v p ≠ 0 → p ∈ regionBasis A S := fun p hp => (hv p hp).1
  refine ⟨v, fun p hp => ⟨(mem_regionBasis_union hU).2 (Or.inl (hv p hp).1), (hv p hp).2⟩,
    fun p hp => ((mem_regionBasis_union hU).1 hp).elim (hd p)
      (apply_eq_zero_of_lower hfil hlow hvS), ?_⟩
  rintro ⟨w, hwU, hw⟩
  set wQ := w.filter (· ∈ regionBasis A Q) with hwQ
  have hQsupp : ∀ p, wQ p ≠ 0 → p ∈ regionBasis A Q := fun p hp => by
    rw [hwQ, Finsupp.filter_apply] at hp
    split_ifs at hp with h1
    · exact h1
    · exact absurd rfl hp
  have hrest : ∀ p, (w - wQ) p ≠ 0 → p ∈ regionBasis A S := fun p hp => by
    rw [hwQ, Finsupp.sub_apply, Finsupp.filter_apply] at hp
    split_ifs at hp with h1
    · exact absurd (sub_self _) hp
    · rw [sub_zero] at hp
      exact ((mem_regionBasis_union hU).1 (hwU p hp)).resolve_right h1
  have hcyc : ∀ p ∈ regionBasis A Q, D wQ p = 0 := fun p hp => by
    have h1 := apply_eq_zero_of_lower hfil hlow hrest hp
    rw [map_sub, Finsupp.sub_apply, hw p ((mem_regionBasis_union hU).2 (Or.inr hp))] at h1
    have hvp : v p = 0 := by
      by_contra h0
      exact Set.disjoint_left.1 hdis (hvS p h0) hp
    rwa [hvp, zero_sub, neg_eq_zero] at h1
  obtain ⟨u, huQ, hu⟩ := exists_boundary_of_regionRank_eq_zero hQ hQsupp hcyc
  refine hnb ⟨w - (D u).filter (· ∈ regionBasis A U), fun p hp => ?_, fun p hp => ?_⟩
  · rw [Finsupp.sub_apply, Finsupp.filter_apply] at hp
    by_contra hpS
    by_cases hpQ : p ∈ regionBasis A Q
    · rw [if_pos ((mem_regionBasis_union hU).2 (Or.inr hpQ)), hu p hpQ, hwQ,
        Finsupp.filter_apply_pos _ _ hpQ, sub_self] at hp
      exact hp rfl
    · have hpU : p ∉ regionBasis A U := fun h1 => ((mem_regionBasis_union hU).1 h1).elim hpS hpQ
      rw [if_neg hpU, sub_zero] at hp
      exact hpU (hwU p hp)
  · have hpU := (mem_regionBasis_union hU).2 (Or.inl hp)
    rw [map_sub, Finsupp.sub_apply, hw p hpU, apply_filter_apply_eq_zero hD hfil hconv
      (fun q hq => (mem_regionBasis_union hU).2 (Or.inr (huQ q hq))) hpU, sub_zero]

include hD hfil hU hlow hconv in
/-- **When the lower part is acyclic, a class of the union restricts to one of the upper part.** -/
theorem hasRegionClass_upper_of_union [Finite (regionBasis A S : Set (G × ℤ))]
    (hS : regionRank D A S = 0) {k : ℤ} (h : HasRegionClass D A M U k) :
    HasRegionClass D A M Q k := by
  classical
  obtain ⟨v, hv, hd, hnb⟩ := h
  set vQ := v.filter (· ∈ regionBasis A Q) with hvQdef
  have hrest : ∀ p, (v - vQ) p ≠ 0 → p ∈ regionBasis A S := fun p hp => by
    rw [hvQdef, Finsupp.sub_apply, Finsupp.filter_apply] at hp
    split_ifs at hp with h1
    · exact absurd (sub_self _) hp
    · rw [sub_zero] at hp
      exact ((mem_regionBasis_union hU).1 (hv p hp).1).resolve_right h1
  refine ⟨vQ, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [hvQdef, Finsupp.filter_apply] at hp
    split_ifs at hp with h1
    · exact ⟨h1, (hv p hp).2⟩
    · exact absurd rfl hp
  · have h1 := apply_eq_zero_of_lower hfil hlow hrest hp
    rwa [map_sub, Finsupp.sub_apply, hd p ((mem_regionBasis_union hU).2 (Or.inr hp)), zero_sub,
      neg_eq_zero] at h1
  rintro ⟨u, huQ, hu⟩
  set x := v - (D u).filter (· ∈ regionBasis A U) with hxdef
  have hxS : ∀ p, x p ≠ 0 → p ∈ regionBasis A S := fun p hp => by
    rw [hxdef, Finsupp.sub_apply, Finsupp.filter_apply] at hp
    by_contra hpS
    by_cases hpQ : p ∈ regionBasis A Q
    · rw [if_pos ((mem_regionBasis_union hU).2 (Or.inr hpQ)), hu p hpQ, hvQdef,
        Finsupp.filter_apply_pos _ _ hpQ, sub_self] at hp
      exact hp rfl
    · have hpU : p ∉ regionBasis A U := fun h1 => ((mem_regionBasis_union hU).1 h1).elim hpS hpQ
      rw [if_neg hpU, sub_zero] at hp
      exact hpU (hv p hp).1
  have huU : ∀ p, u p ≠ 0 → p ∈ regionBasis A U := fun p hp =>
    (mem_regionBasis_union hU).2 (Or.inr (huQ p hp))
  have hxd : ∀ p ∈ regionBasis A S, D x p = 0 := fun p hp => by
    have hpU := (mem_regionBasis_union hU).2 (Or.inl hp)
    rw [hxdef, map_sub, Finsupp.sub_apply, hd p hpU,
      apply_filter_apply_eq_zero hD hfil hconv huU hpU, sub_zero]
  obtain ⟨w, hwS, hw⟩ := exists_boundary_of_regionRank_eq_zero hS hxS hxd
  refine hnb ⟨u + w, fun p hp => ?_, fun p hp => ?_⟩
  · by_cases h1 : u p = 0
    · rw [Finsupp.add_apply, h1, zero_add] at hp
      exact (mem_regionBasis_union hU).2 (Or.inl (hwS p hp))
    · exact huU p h1
  · rw [map_add, Finsupp.add_apply]
    rcases (mem_regionBasis_union hU).1 hp with hpS | hpQ
    · rw [hw p hpS, hxdef, Finsupp.sub_apply, Finsupp.filter_apply_pos _ _ hp, add_sub_cancel]
    · rw [apply_eq_zero_of_lower hfil hlow hwS hpQ, add_zero, hu p hpQ, hvQdef,
        Finsupp.filter_apply_pos _ _ hpQ]

include hD hfil hU hdis hlow hconv in
/-- **When the union is acyclic, a class of the upper part comes from one of the lower part, one
degree below.** -/
theorem hasRegionClass_lower_of_upper [Finite (regionBasis A U : Set (G × ℤ))]
    (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
    (hU0 : regionRank D A U = 0) {k : ℤ} (h : HasRegionClass D A M Q k) :
    HasRegionClass D A M S (k - 1) := by
  classical
  obtain ⟨v, hv, hd, hnb⟩ := h
  have hvU : ∀ p, v p ≠ 0 → p ∈ regionBasis A U := fun p hp =>
    (mem_regionBasis_union hU).2 (Or.inr (hv p hp).1)
  refine ⟨(D v).filter (· ∈ regionBasis A U), fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [Finsupp.filter_apply] at hp
    split_ifs at hp with h1
    · exact ⟨((mem_regionBasis_union hU).1 h1).resolve_right fun h2 => hp (hd p h2),
        degree_of_apply_ne_zero hdeg (fun q hq => (hv q hq).2) hp⟩
    · exact absurd rfl hp
  · exact apply_filter_apply_eq_zero hD hfil hconv hvU ((mem_regionBasis_union hU).2 (Or.inl hp))
  rintro ⟨w, hwS, hw⟩
  have hzU : ∀ p, (v - w) p ≠ 0 → p ∈ regionBasis A U := fun p hp => by
    by_cases h1 : v p = 0
    · rw [Finsupp.sub_apply, h1, zero_sub, neg_ne_zero] at hp
      exact (mem_regionBasis_union hU).2 (Or.inl (hwS p hp))
    · exact hvU p h1
  have hzd : ∀ p ∈ regionBasis A U, D (v - w) p = 0 := fun p hp => by
    rw [map_sub, Finsupp.sub_apply]
    rcases (mem_regionBasis_union hU).1 hp with hpS | hpQ
    · rw [hw p hpS, Finsupp.filter_apply_pos _ _ hp, sub_self]
    · rw [hd p hpQ, apply_eq_zero_of_lower hfil hlow hwS hpQ, sub_zero]
  obtain ⟨z, hzs, hz⟩ := exists_boundary_of_regionRank_eq_zero hU0 hzU hzd
  refine hnb ⟨z.filter (· ∈ regionBasis A Q), fun p hp => ?_, fun p hp => ?_⟩
  · rw [Finsupp.filter_apply] at hp
    split_ifs at hp with h1
    · exact h1
    · exact absurd rfl hp
  · have hsplit := Finsupp.filter_add_filter_not z (· ∈ regionBasis A Q)
    have h0 : D (z.filter fun p => ¬p ∈ regionBasis A Q) p = 0 :=
      apply_eq_zero_of_lower hfil hlow (fun q hq => by
        rw [Finsupp.filter_apply] at hq
        split_ifs at hq with h1
        · exact absurd rfl hq
        · exact ((mem_regionBasis_union hU).1 (hzs q hq)).resolve_right h1) hp
    have h1 := hz p ((mem_regionBasis_union hU).2 (Or.inr hp))
    rw [← hsplit, map_add, Finsupp.add_apply, h0, add_zero, Finsupp.sub_apply] at h1
    have hwp : w p = 0 := by
      by_contra h2
      exact Set.disjoint_left.1 hdis (hwS p h2) hp
    rwa [hwp, sub_zero] at h1

end Union

section Translate

variable (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

include hU

/-- **The translation by `(1, 1)` raises the degree by two.** -/
theorem hasRegionClass_translate_iff (S : Set (ℤ × ℤ)) (k : ℤ) :
    HasRegionClass D A M {p | (p.1 + 1, p.2 + 1) ∈ S} k ↔ HasRegionClass D A M S (k + 2) := by
  set τ : G × ℤ ≃ G × ℤ := (Equiv.refl G).prodCongr (Equiv.addRight 1) with hτ
  have hD' : ∀ (v : G × ℤ →₀ ZMod 2) p, D (v.equivMapDomain τ) (τ p) = D v p := fun v p => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [Finsupp.equivMapDomain_eq_mapDomain, mapDomain_add, map_add,
        Finsupp.add_apply] at hf hg ⊢; rw [hf, hg]
    | single q c =>
      rw [equivMapDomain_single, ← mul_one c, ← smul_eq_mul, ← smul_single, ← smul_single,
        map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
      congr 1
      exact hU q.1 p.1 q.2 p.2
  have hbasis : ∀ p, p ∈ regionBasis A {p : ℤ × ℤ | (p.1 + 1, p.2 + 1) ∈ S} ↔
      τ p ∈ regionBasis A S := fun p => by
    change (p.2 + 1, p.2 + A p.1 + 1) ∈ S ↔ (p.2 + 1, p.2 + 1 + A p.1) ∈ S
    rw [add_right_comm]
  have hdeg : ∀ p, M (τ p).1 + 2 * (τ p).2 = M p.1 + 2 * p.2 + 2 := fun p => by
    change M p.1 + 2 * (p.2 + 1) = _
    ring
  constructor
  · rintro ⟨v, hv, hd, hnb⟩
    refine ⟨v.equivMapDomain τ, fun p hp => ?_, fun p hp => ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := τ.surjective p
      rw [equivMapDomain_apply, τ.symm_apply_apply] at hp
      exact ⟨(hbasis q).1 (hv q hp).1, by rw [hdeg, (hv q hp).2]⟩
    · obtain ⟨q, rfl⟩ := τ.surjective p
      rw [hD']
      exact hd q ((hbasis q).2 hp)
    · rintro ⟨w, hwS, hw⟩
      refine hnb ⟨w.equivMapDomain τ.symm, fun p hp => ?_, fun p hp => ?_⟩
      · rw [equivMapDomain_apply, Equiv.symm_symm] at hp
        exact (hbasis p).2 (hwS _ hp)
      · have h1 := hw (τ p) ((hbasis p).1 hp)
        rw [equivMapDomain_apply, τ.symm_apply_apply] at h1
        rw [← h1, ← hD' _ p, ← equivMapDomain_trans, Equiv.symm_trans_self, equivMapDomain_refl]
  · rintro ⟨v, hv, hd, hnb⟩
    have hback : (v.equivMapDomain τ.symm).equivMapDomain τ = v := by
      rw [← equivMapDomain_trans, Equiv.symm_trans_self, equivMapDomain_refl]
    refine ⟨v.equivMapDomain τ.symm, fun p hp => ?_, fun p hp => ?_, ?_⟩
    · rw [equivMapDomain_apply, Equiv.symm_symm] at hp
      refine ⟨(hbasis p).2 (hv _ hp).1, ?_⟩
      have := hdeg p
      have := (hv _ hp).2
      omega
    · rw [← hD', hback]
      exact hd _ ((hbasis p).1 hp)
    · rintro ⟨w, hwS, hw⟩
      refine hnb ⟨w.equivMapDomain τ, fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨q, rfl⟩ := τ.surjective p
        rw [equivMapDomain_apply, τ.symm_apply_apply] at hp
        exact (hbasis q).1 (hwS q hp)
      · obtain ⟨q, rfl⟩ := τ.surjective p
        rw [hD', hw q ((hbasis q).2 hp), equivMapDomain_apply, Equiv.symm_symm]

end Translate

end FarFloer.LensSpace

end

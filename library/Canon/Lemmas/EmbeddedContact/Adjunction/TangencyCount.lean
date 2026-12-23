/-
Tangencies, critical points and double points of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.CommonPoints
import Canon.Lemmas.EmbeddedContact.Adjunction.SelfTranslates

/-!
# Tangencies and double points of a holomorphic curve

If a holomorphic curve in a symplectisation has at most `B` common points with its small translates,
then the orders of its tangencies to the cylinders over the trajectories of the Reeb field add up to
at most `B`, and to less than `B` if the curve has a critical point or a double point.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.sum_le`: tangencies.
* `EmbeddedContact.Parametrisation.IsCurve.sum_add_one_le_of_critical`: critical points.
* `EmbeddedContact.Parametrisation.IsCurve.sum_add_one_le_of_double`: double points.
-/

open Filter Manifold3 Set Topology
open FarFloer.Taubes (curveDeriv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- Disjoint sets of points with a property, of which there are at most `B`. -/
theorem sum_le_of_forall_card_le {X Y : Type*} {P : X → Prop} {B : ℤ}
    (hB : ∀ S : Finset X, (∀ r ∈ S, P r) → (S.card : ℤ) ≤ B) {F : Finset Y} {U : Y → Set X}
    (hU : (F : Set Y).PairwiseDisjoint U) {k : Y → ℕ}
    (h : ∀ y ∈ F, ∃ S : Finset X, S.card = k y ∧ ∀ r ∈ S, r ∈ U y ∧ P r) :
    ∑ y ∈ F, (k y : ℤ) ≤ B := by
  classical
  choose! S hS hSU using h
  refine le_trans (le_of_eq ?_) (hB (F.biUnion S) fun r hr => ?_)
  · rw [Finset.card_biUnion fun y hy y' hy' hne => Finset.disjoint_left.2 fun r hr hr' =>
      disjoint_left.1 (hU hy hy' hne) (hSU y hy r hr).1 (hSU y' hy' r hr').1]
    push_cast
    exact Finset.sum_congr rfl fun y hy => by rw [hS y hy]
  · obtain ⟨y, hy, hr⟩ := Finset.mem_biUnion.1 hr
    exact (hSU y hy r hr).2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M}

namespace Parametrisation.IsCurve

variable (hu : u.IsCurve α J) {B : ℤ}
  (hB : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ S : Finset (u.Domain × u.Domain),
    (∀ r ∈ S, r ∈ u.interior ×ˢ u.interior ∧ u.map r.1 = (u.shift c).map r.2) → (S.card : ℤ) ≤ B)
include hu hB

/-- Common points of a curve and its translates near several pairs of points. -/
theorem sum_le_of_frequently {F : Finset (u.Domain × u.Domain)}
    (hF : ∀ r ∈ F, r ∈ u.interior ×ˢ u.interior) {k : u.Domain × u.Domain → ℕ}
    (h : ∀ N : u.Domain × u.Domain → Set (u.Domain × u.Domain), (∀ r ∈ F, N r ∈ 𝓝 r) →
      ∃ᶠ c in 𝓝[≠] (0 : ℝ), ∀ r ∈ F, ∃ S : Finset (u.Domain × u.Domain), S.card = k r ∧
        ∀ s ∈ S, s ∈ N r ∧ u.map s.1 = (u.shift c).map s.2) : ∑ r ∈ F, (k r : ℤ) ≤ B := by
  have := hu.2.1
  obtain ⟨U, hU, hUd⟩ := F.finite_toSet.t2_separation
  obtain ⟨c, h1, h2⟩ := ((h (fun r => U r ∩ u.interior ×ˢ u.interior) fun r hr =>
    inter_mem ((hU r).2.mem_nhds (hU r).1) ((hu.isOpen_interior.prod hu.isOpen_interior).mem_nhds
      (hF r hr))).and_eventually hB).exists
  refine sum_le_of_forall_card_le h2 hUd fun r hr => ?_
  obtain ⟨S, hS, hSU⟩ := h1 r hr
  exact ⟨S, hS, fun s hs => ⟨(hSU s hs).1.1, (hSU s hs).1.2, (hSU s hs).2⟩⟩

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  {Z : Finset u.Domain} {m : u.Domain → ℕ}
  (hZ : ∀ z ∈ Z, z ∈ u.interior ∧ HasContactOrder α J u z (m z))
include hα hJ hZ

/-- A curve and its translates have at least as many common points as the curve has tangencies. -/
theorem sum_le : ∑ z ∈ Z, (m z : ℤ) ≤ B := by
  classical
  have h1 := hu.sum_le_of_frequently hB (F := Z.image fun z => (z, z)) (k := fun r => m r.1)
    (Finset.forall_mem_image.2 fun z hz => ⟨(hZ z hz).1, (hZ z hz).1⟩) fun N hN =>
      ((Finset.eventually_all _).2 (Finset.forall_mem_image.2 fun z hz =>
        hu.eventually_exists_finset hα hJ (hZ z hz).1 (hZ z hz).2
          (hN _ (Finset.mem_image_of_mem _ hz)))).frequently
  rwa [Finset.sum_image fun z _ z' _ h => congrArg Prod.fst h] at h1

/-- There is one more common point if the curve has a critical point. -/
theorem sum_add_one_le_of_critical {z₀ : u.Domain} (hz₀ : z₀ ∈ Z) (hd : curveDeriv u z₀ = 0) :
    ∑ z ∈ Z, (m z : ℤ) + 1 ≤ B := by
  classical
  have h1 := hu.sum_le_of_frequently hB (F := Z.image fun z => (z, z))
    (k := fun r => m r.1 + if r.1 = z₀ then 1 else 0)
    (Finset.forall_mem_image.2 fun z hz => ⟨(hZ z hz).1, (hZ z hz).1⟩) fun N hN => by
      have h2 : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ z ∈ Z, ∃ S : Finset (u.Domain × u.Domain), S.card = m z ∧
          ∀ s ∈ S, s ∈ N (z, z) ∧ u.map s.1 = (u.shift c).map s.2 :=
        (Finset.eventually_all _).2 fun z hz => hu.eventually_exists_finset hα hJ (hZ z hz).1
          (hZ z hz).2 (hN _ (Finset.mem_image_of_mem _ hz))
      refine ((hu.frequently_exists_finset hα hJ (hZ z₀ hz₀).1 hd (hZ z₀ hz₀).2
        (hN _ (Finset.mem_image_of_mem _ hz₀))).and_eventually h2).mono ?_
      rintro c ⟨h3, h4⟩
      refine Finset.forall_mem_image.2 fun z hz => ?_
      by_cases h : z = z₀
      · subst h
        simpa using h3
      · simpa [h] using h4 z hz
  rw [Finset.sum_image fun z _ z' _ h => congrArg Prod.fst h] at h1
  push_cast at h1
  rwa [Finset.sum_add_distrib, Finset.sum_ite_eq' Z z₀, if_pos hz₀] at h1

/-- There is one more common point if the curve has a double point. -/
theorem sum_add_one_le_of_double
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {z₁ z₂ : u.Domain}
    (hz₁ : z₁ ∈ u.interior) (hz₂ : z₂ ∈ u.interior) (hne : z₁ ≠ z₂) (h : u.map z₁ = u.map z₂)
    (hd : curveDeriv u z₂ ≠ 0) : ∑ z ∈ Z, (m z : ℤ) + 1 ≤ B := by
  classical
  have hi := hu.eventually_map_ne_map_self hα hJ hz₁ hz₂ hne h hd
  obtain ⟨n, hn, hnΩ⟩ := hu.exists_hasIntersectionNumber hα hJ hu hz₁ hz₂ h hd hi
  have hr₀ : (z₁, z₂) ∉ Z.image fun z => (z, z) := fun h => by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 h
    exact hne ((congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz))
  have hk : ∀ r ∈ Z.image fun z => (z, z), (if r = (z₁, z₂) then 1 else m r.1) = m r.1 :=
    fun r hr => if_neg (ne_of_mem_of_not_mem hr hr₀)
  have h1 := hu.sum_le_of_frequently hB (F := insert (z₁, z₂) (Z.image fun z => (z, z)))
    (k := fun r => if r = (z₁, z₂) then 1 else m r.1)
    ((Finset.forall_mem_insert _ _ _).2 ⟨⟨hz₁, hz₂⟩, Finset.forall_mem_image.2 fun z hz =>
      ⟨(hZ z hz).1, (hZ z hz).1⟩⟩) fun N hN => by
      refine Eventually.frequently ((Finset.eventually_all _).2 ((Finset.forall_mem_insert _ _ _).2
        ⟨?_, fun r hr => ?_⟩))
      · filter_upwards [nhdsWithin_le_nhds (hu.eventually_exists_map_eq_shift hα he hu hz₁ hz₂ hi
          (by lia) hnΩ (hN _ (Finset.mem_insert_self _ _)))] with c ⟨r, hr⟩
        exact ⟨{r}, by simp, by simpa using hr⟩
      · rw [hk r hr]
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
        exact hu.eventually_exists_finset hα hJ (hZ z hz).1 (hZ z hz).2
          (hN _ (Finset.mem_insert_of_mem hr))
  rw [Finset.sum_insert hr₀, if_pos rfl,
    Finset.sum_congr rfl fun r hr => congrArg Nat.cast (hk r hr),
    Finset.sum_image fun z _ z' _ h => congrArg Prod.fst h, add_comm] at h1
  exact h1

end Parametrisation.IsCurve

end EmbeddedContact

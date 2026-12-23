/-
Regular points of holomorphic currents.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve

/-!
# Regular points of currents

Different components of a holomorphic current meet in few points, and each of them is regular at
most of its points. So near each point of the current there are points near which it is a disc with
a constant multiplicity. If sets tend to the current, then they come near all its points.

## Main results

* `EmbeddedContact.IsTamedCurrent.support_subset`: currents in a finite union of curves.
* `EmbeddedContact.IsTamedCurrent.exists_regular_point`: regular points are dense.
* `EmbeddedContact.IsTamedCurrent.eventually_exists_mem`: sets that tend to the current.
-/

open Filter Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} {p m : Set M →₀ ℕ}
  {𝒞 : Set (ℝ × M) →₀ ℕ} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

variable (hα : IsContactForm o α) (hX : IsTamedStructure α X)
include hα hX

/-- Near each of its points a curve has points on no curve of a finite family with other images. -/
theorem Parametrisation.IsTamedCurve.exists_forall_notMem_image (hu : u.IsTamedCurve α X)
    {ι : Type*} {v : ι → Parametrisation M} (s : Finset ι)
    (hv : ∀ i ∈ s, (v i).IsTamedCurve α X ∧ (v i).image ≠ u.image) {z : u.Domain}
    (hz : z ∈ u.interior) {O : Set u.Domain} (hO : O ∈ 𝓝 z) :
    ∃ y ∈ u.interior, O ∈ 𝓝 y ∧ ∀ i ∈ s, u.map y ∉ (v i).image := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z, hz, hO, by simp⟩
  | insert i s hi ih =>
    obtain ⟨y, hy, hyO, h1⟩ := ih fun j hj => hv j (Finset.mem_insert_of_mem hj)
    have h2 : ∃ᶠ x in 𝓝 y, u.map x ∉ (v i).image := fun h =>
      (hv i (Finset.mem_insert_self i s)).2 (hu.image_eq_of_eventually hX.toIsInvariantStructure
        (hv i (Finset.mem_insert_self i s)).1 hy (h.mono fun _ => not_not.1)).symm
    have h3 : ∀ᶠ x in 𝓝 y, ∀ j ∈ s, u.map x ∉ (v j).image :=
      (Filter.eventually_all_finset s).2 fun j hj => (hu.continuousAt hy).eventually_mem
        (((hv j (Finset.mem_insert_of_mem hj)).1.isClosed_image hα).isOpen_compl.mem_nhds (h1 j hj))
    obtain ⟨x, hx, h4, h5, h6⟩ := (h2.and_eventually ((hu.isOpen_interior.eventually_mem hy).and
      ((eventually_mem_nhds_iff.2 hyO).and h3))).exists
    exact ⟨x, h4, h5, Finset.forall_mem_insert .. |>.2 ⟨hx, h6⟩⟩

/-- **Currents in a finite union of curves** consist of some of these curves. -/
theorem IsTamedCurrent.support_subset (h : IsTamedCurrent α X p m 𝒞) {s : Finset (Set (ℝ × M))}
    (hs : ∀ S ∈ s, ∃ u : Parametrisation M, u.IsTamedCurve α X ∧ u.image = S)
    (h𝒞 : ∀ x, currentWeight 𝒞 x ≠ 0 → ∃ S ∈ s, x ∈ S) : 𝒞.support ⊆ s := fun S hS => by
  obtain ⟨u, _, _, hu, _⟩ := h
  obtain ⟨h1, h2, -⟩ := hu ⟨S, hS⟩
  have : Nonempty (Parametrisation M) := ⟨u ⟨S, hS⟩⟩
  choose! w hw hwi using hs
  by_contra hS'
  obtain ⟨z, hz, -⟩ := h1.2.2.2.2.2.2.2
  obtain ⟨y, hy, -, h3⟩ := h1.exists_forall_notMem_image hα hX (v := w) s
    (fun T hT => ⟨hw T hT, fun h => hS' ((show T = S from
      (hwi T hT).symm.trans (h.trans h2)) ▸ hT)⟩) hz univ_mem
  obtain ⟨T, hT, hyT⟩ := h𝒞 _ (currentWeight_ne_zero_iff.2
    ⟨S, hS, h2.subset (mem_image_of_mem (u ⟨S, hS⟩).map hy)⟩)
  exact h3 T hT ((hwi T hT).symm.subset hyT)

variable [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- **Regular points** are dense in a current. -/
theorem IsTamedCurrent.exists_regular_point (h : IsTamedCurrent α X p m 𝒞) {x : ℝ × M}
    (hx : currentWeight 𝒞 x ≠ 0) {W : Set (ℝ × M)} (hW : W ∈ 𝓝 x) :
    ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧
      curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0 ∧ W ∈ 𝓝 (φ 0) ∧ currentWeight 𝒞 (φ 0) ≠ 0 ∧
        ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), currentWeight 𝒞 q ≠ 0 →
          currentWeight 𝒞 q = currentWeight 𝒞 (φ 0) ∧ ∃ z ∈ U, φ z = q := by
  classical
  obtain ⟨v, _, _, hv, _⟩ := h
  obtain ⟨S, hS, hxS⟩ := currentWeight_ne_zero_iff.1 hx
  let k : ↥𝒞.support := ⟨S, hS⟩
  obtain ⟨z, hz, rfl⟩ : x ∈ (v k).image := (hv k).2.1.symm ▸ hxS
  -- a point off the other components
  obtain ⟨y, hy, hyW, h1⟩ := (hv k).1.exists_forall_notMem_image hα hX (v := v) {k}ᶜ
    (fun l hl => ⟨(hv l).1, fun h => Finset.mem_compl.1 hl (Finset.mem_singleton.2
      (Subtype.ext (by rw [← (hv l).2.1, h, (hv k).2.1])))⟩) hz
      (((hv k).1.continuousAt hz).preimage_mem_nhds (interior_mem_nhds.2 hW))
  have h2 : {q | q ∈ W ∧ ∀ l ≠ k, q ∉ (v l).image} ∈ 𝓝 ((v k).map y) := by
    refine inter_mem (mem_interior_iff_mem_nhds.1 (mem_preimage.1 (mem_of_mem_nhds hyW))) ?_
    have h2 : ∀ᶠ q in 𝓝 ((v k).map y), ∀ l, l ≠ k → q ∉ (v l).image :=
      eventually_all.2 fun l => by
        by_cases hl : l = k
        · exact .of_forall fun q h => absurd hl h
        · exact (((hv l).1.isClosed_image hα).isOpen_compl.eventually_mem
            (h1 l (by simpa using hl))).mono fun q h _ => h
    exact h2
  have h3 {q : ℝ × M} (hq : ∀ l ≠ k, q ∉ (v l).image) {S' : Set (ℝ × M)} (hS' : S' ∈ 𝒞.support)
      (hqS' : q ∈ S') : S' = S := by_contra fun h =>
    hq ⟨S', hS'⟩ (fun h' => h (congrArg Subtype.val h')) ((hv ⟨S', hS'⟩).2.1.symm ▸ hqS')
  have h4 {q : ℝ × M} (hq : ∀ l ≠ k, q ∉ (v l).image) (hqS : q ∈ S) : currentWeight 𝒞 q = 𝒞 S :=
    Finset.sum_eq_single_of_mem S (Finset.mem_filter.2 ⟨hS, hqS⟩) fun S' hS' h =>
      absurd (h3 hq (Finset.mem_filter.1 hS').1 (Finset.mem_filter.1 hS').2) h
  -- a regular point of this component
  obtain ⟨w, hw, hwi⟩ := (hv k).1.exists_isWeightedCurve hα he hX
  have h5 (q : ℝ × M) : w q ≠ 0 ↔ q ∈ S := Set.ext_iff.1 (hwi.trans (hv k).2.1) q
  obtain ⟨φ, hφ, hd, hφW, hφ0, hr⟩ := hw.exists_regular_point
    ((h5 _).2 ((hv k).2.1.le (mem_image_of_mem _ hy))) h2
  have h6 := h4 (mem_of_mem_nhds hφW).2 ((h5 _).1 hφ0)
  refine ⟨φ, hφ, hd, mem_of_superset hφW fun q hq => hq.1, h6 ▸ Finsupp.mem_support_iff.1 hS,
    fun U hU => ?_⟩
  filter_upwards [hφW, hr U hU] with q h7 h8 h9
  obtain ⟨S', hS', hqS'⟩ := currentWeight_ne_zero_iff.1 h9
  obtain rfl := h3 h7.2 hS' hqS'
  exact ⟨(h4 h7.2 hqS').trans h6.symm, (h8 ((h5 q).2 hqS')).2⟩

/-- **Points of the limit** are limits of points of the sets. -/
theorem IsTamedCurrent.eventually_exists_mem (h : IsTamedCurrent α X p m 𝒞)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hZ : TendstoCurve α X univ Z c a (currentWeight 𝒞))
    {x : ℝ × M} (hx : currentWeight 𝒞 x ≠ 0) {W : Set (ℝ × M)} (hW : W ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∃ y ∈ W, raise (a n) y ∈ Z n := by
  obtain ⟨φ, hφ, hd, hWφ, hmφ, hr⟩ := h.exists_regular_point hα hX he hx hW
  exact hZ.eventually_exists_mem_of_disc hX hc hφ hd hWφ hmφ hr

end EmbeddedContact
